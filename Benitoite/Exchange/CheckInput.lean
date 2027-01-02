import Benitoite.Exchange.BodyFormation
import Benitoite.Exchange.CanonicalOperators
import Benitoite.Exchange.ConstantProofSteps
import Benitoite.Exchange.CompletionAgreement
import Benitoite.Exchange.ReflectPrimCatalog
import Benitoite.Exchange.Observe
import Benitoite.Exchange.OpenRangeAdmission
import Benitoite.Exchange.StandardModel
import Benitoite.Exchange.StandardProofs
import Benitoite.Exchange.JoinGuides
import Benitoite.Release.Refinement.ExternalSignatureLeaves
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.AccessorCoverage
import Benitoite.Release.Refinement.Surface.CertificateScan
import Benitoite.Release.Refinement.SurfaceLibrary
import Benitoite.Release.Refinement.Surface.CheckSourcePreparation
import Benitoite.Release.Refinement.Surface.PredicateProjectionValues
import Benitoite.Release.Refinement.Surface.CheckBodyScoped
import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectionValidity
import Std.Data.HashSet

/-! 交換の入力から、表層の検査器の宣言材料・検査の入力・必須の判定の受理の入力を作る。
変換は入口で一度だけ行い、検査器と受理は同じ材料から作った表を読む（設計書 07-04「Properties proved」）。 -/
namespace Benitoite.Exchange.CheckInput
open Lean
open Benitoite.Release.Refinement.Surface.CheckTables (Materials ClassMaterial ImplMaterial MethodMaterial lookup)
open Benitoite.Exchange.CheckSupport

/-- 本体の案内の経路が重複せず、型が解放できることを確かめる。 -/
private def validateJoinGuides (input : Input) : Except String Unit := do
  for d in input.definitions do
    match d.scope with
    | .inScope s _ => JoinGuides.validateBlock s.body
    | _ => pure ()

private def rejectV19Collisions (table : Benitoite.Release.Refinement.StandardStatic.Catalog)
    (names : CanonicalNames.V19.Names) (input : Input) : Except String Unit := do
  let check := fun kind (keys : List String) => do
    if keys.eraseDups.length != keys.length then throw "duplicate input declaration key"
    let reserved := CanonicalNames.V19.catalogNames table kind
    for key in keys do
      if reserved.contains key || (names.find? kind key).isSome then
        throw s!"input declaration overlaps standard key: {key}"
  check .data (input.dataTypes.map (·.name))
  check .constructor (input.dataTypes.flatMap fun d => d.constructors.map Prod.fst)
  check .class (input.classes.map (·.name))
  check .method (input.classes.flatMap fun c => c.methods.map (·.name))
  check .implementation (input.impls.map (·.name))
  check .effect (input.effects.map (·.name))
  check .operation (input.ops.map (·.name))
  check .constant (input.constants.map (·.name))
  check .alias (input.aliases.map (·.name))
  let mut functions := []
  for d in input.definitions do
    match d.scope with
    | .inScope surface _ =>
      if surface.implementation.isNone then functions := functions ++ [← functionKey d.name]
    | .accessor key _ _ _ _ => functions := functions ++ [key]
    | .outOfScope _ => pure ()
  for kind in [.function, .accessor, .tester] do check kind functions
  check .tester (input.testers.map (·.function))

/-- 新版の本文と観測を、同じ標準参照表で正規化する。観測の定義名は元の定義を識別する。 -/
def normalizeV19 (table : Benitoite.Release.Refinement.StandardStatic.Catalog)
    (input : Input) (refs : V19.StdlibInput) : Except String Input := do
  if input.group != refs.group || input.name != refs.name then throw "sidecar input identity mismatch"
  let names ← refs.canonicalNames table
  rejectV19Collisions table names input
  let input ← (CanonicalNames.V19.normalizeOpaqueApplications table (toJson input)).bind fromJson?
  let normalized ← names.rewriteInput input
  let keys := normalized.handlerObservations.map fun row => (row.definition, row.path, row.effect)
  if keys.eraseDups.length != keys.length then throw "duplicate canonical handler observation"
  if normalized.issuerEffects.eraseDups.length != normalized.issuerEffects.length then
    throw "duplicate canonical issuer effect"
  for row in normalized.handlerObservations do
    let [d] := normalized.definitions.filter (·.name == row.definition)
      | throw s!"handler observation must identify one definition: {row.definition}"
    let .inScope _ _ := d.scope
      | throw s!"handler observation definition has no body: {row.definition}"
  return normalized

structure FunEntry where
  name : String
  bodyKey : String
  header : Header
  dictParams : List (String × Nat)
  deriving ToJson, FromJson

/-- 入力ごとの束縛番号と、合成表が保持する標準本体の鍵を一対一に対応させる。 -/
private def validateFunctionBindings (functions : List FunEntry) (allowBundled := true) : Except String Unit := do
  let names := functions.map (·.name)
  let bodyKeys := functions.map (·.bodyKey)
  if names.eraseDups.length != names.length then throw "duplicate standard function binding"
  if bodyKeys.eraseDups.length != bodyKeys.length then throw "duplicate standard function body key"
  for f in functions do
    let some index := (f.name.drop 3).toString.toNat? | throw s!"invalid standard function binding: {f.name}"
    unless f.name == s!"fn:{index}" do throw s!"invalid standard function binding: {f.name}"
    if (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup f.bodyKey).isNone then
      unless allowBundled do throw s!"unknown standard function body key: {f.bodyKey}"
      let _ ← StandardBodies.functionBody f.bodyKey

/-- 入力の実装・クラスと、各メンバーの本体の鍵を標準表に結び付ける。 -/
structure ImplBodyKeys where
  implementation : String
  cls : String
  methods : List (String × String)
  supers : List (String × String)
  deriving ToJson, FromJson

structure TrustedImpl where
  signature : ImplEntry
  methods : List String
  supers : List String
  bodyKeys : ImplBodyKeys
  deriving ToJson, FromJson

private structure StandardMethod where
  name : String
  bodyKey : String
  header : Header
  body : Block

private structure StandardSuper where
  cls : String
  bodyKey : String
  implementation : String

private structure StandardImpl where
  key : String
  cls : String
  target : Ty
  methods : List StandardMethod
  supers : List StandardSuper
  prims : List BuiltinEntry

private def methodHeader (names : List String) (params : List Ty) (ret : Ty) : Header :=
  { tparams := [], neffs := 0, effParams := [], names, params, ret, eff := [] }

private def standardPure (name : String) (names : List String) (params : List Ty) (ret : Ty) :
    BuiltinEntry :=
  { name, tparams := [], neffs := 0, effParams := [], names, params, ret, eff := []
    kind := "pure", opEff := none, classConstraints := [], unconvertibleTypes := []
    rkinds := [], shape := .untargeted }

private def showImpl (ty primParam : String) : StandardImpl :=
  let prim := ty ++ ".toString"
  let key := "Trait.Show." ++ ty
  let str := Ty.base "String"
  { key, cls := "Trait.Show", target := .base ty, supers := []
    methods := [{
      name := "Trait.Show.show", bodyKey := key ++ ".show"
      header := methodHeader ["x"] [.tvar 0] str
      body := .last (.call (.primName prim [] [] []) [some primParam] [0] [.local 0]) }]
    prims := [standardPure prim [primParam] [.base ty] str] }

private def semigroupString : StandardImpl :=
  let str := Ty.base "String"
  { key := "Trait.Semigroup.String", cls := "Trait.Semigroup", target := str, supers := []
    methods := [{
      name := "Trait.Semigroup.combine", bodyKey := "Trait.Semigroup.String.combine"
      header := methodHeader ["x", "y"] [.tvar 0, .tvar 0] (.tvar 0)
      body := .last (.call (.primName "%String.add" [] [] []) [some "left", some "right"] [0, 1]
        [.local 1, .local 0]) }]
    prims := [standardPure "%String.add" ["left", "right"] [str, str] str] }

private def monoidString : StandardImpl :=
  let str := Ty.base "String"
  { key := "Trait.Monoid.String", cls := "Trait.Monoid", target := str, prims := []
    methods := [{
      name := "Trait.Monoid.empty", bodyKey := "Trait.Monoid.String.empty"
      header := methodHeader [] [] (.tvar 0), body := .last (.literal (.string "")) }]
    supers := [⟨"Trait.Semigroup", "Trait.Monoid.String.super.Semigroup", semigroupString.key⟩] }

/-- 鍵で引いた標準実装の本体は、利用者の実装と同じ検査器で検査する。 -/
private def standardImpls : List StandardImpl :=
  ([("Integer", "n"), ("Float", "x"), ("Integer8", "n"), ("Integer16", "n"), ("Integer32", "n"),
    ("UnsignedInteger16", "n"), ("UnsignedInteger32", "n"), ("UnsignedInteger64", "n"),
    ("Float32", "n"), ("Decimal", "x"), ("Byte", "b")].map fun (ty, param) => showImpl ty param) ++
    [semigroupString, monoidString]

private def standardImpl (key : String) : Except String StandardImpl :=
  match standardImpls.find? (·.key == key) with
  | some entry => .ok entry
  | none => .error s!"unknown standard implementation body key: {key}"

private def implementationKeys (key : String) : Except String StandardBodies.ImplementationKey :=
  match standardImpls.find? (·.key == key) with
  | some entry => pure ⟨entry.key, entry.cls, entry.methods.map fun m => (m.name, m.bodyKey),
      entry.supers.map fun s => (s.cls, s.bodyKey)⟩
  | none => StandardBodies.implementationKeys key

private def validateImplBindings (impls : List TrustedImpl) : Except String Unit := do
  let names := impls.map (·.signature.name)
  let targets := impls.map (·.bodyKeys.implementation)
  let bodyKeys := impls.flatMap fun i => (i.bodyKeys.methods ++ i.bodyKeys.supers).map Prod.snd
  if names.eraseDups.length != names.length then throw "duplicate standard implementation binding"
  if targets.eraseDups.length != targets.length || bodyKeys.eraseDups.length != bodyKeys.length then
    throw "duplicate standard implementation body key"
  for i in impls do
    let n := i.signature.name
    let some index := (n.drop 5).toString.toNat? | throw s!"invalid standard implementation binding: {n}"
    unless n == s!"impl:{index}" do throw s!"invalid standard implementation binding: {n}"
    let target ← implementationKeys i.bodyKeys.implementation
    unless i.bodyKeys.cls == target.cls do throw s!"standard implementation class key mismatch: {n}"
    unless i.bodyKeys.methods.map Prod.fst == i.methods && i.bodyKeys.supers.map Prod.fst == i.supers &&
        i.methods.eraseDups == i.methods && i.supers.eraseDups == i.supers do
      throw s!"standard implementation member keys are incomplete or duplicate: {n}"
    unless i.bodyKeys.methods.map Prod.snd == target.methods.map Prod.snd &&
        i.bodyKeys.supers.map Prod.snd == target.supers.map Prod.snd do
      throw s!"standard implementation member body keys disagree with the standard table: {n}"

structure StdlibInput where
  group : String
  name : String
  functions : List FunEntry
  impls : List TrustedImpl
  /-- 標準参照で選んだ取得関数の正規名。旧形式の JSON は標準参照を表現できない。
  `canonicalDocuments` は宣言を写した後にこの欄を元の材料から明示的に引き継ぐ。
  これらの名前は標準の正規名であり、JSON を介した束縛番号の写しの対象外である。 -/
  accessorKeys : List String := []

instance : ToJson StdlibInput where
  toJson s := Json.mkObj [("group", toJson s.group), ("name", toJson s.name),
    ("functions", toJson s.functions), ("impls", toJson s.impls)]

private structure MemberNames where
  impls : List (String × String)
  classes : List (String × String)
  methods : List (String × String)

private def compatibleKeys (name : String) (entries : List (String × String)) :
    Except String (List (String × String)) := do
  let entries := entries.eraseDups
  unless (entries.map Prod.fst).eraseDups.length == entries.length &&
      (entries.map Prod.snd).eraseDups.length == entries.length do
    throw s!"inconsistent standard {name} keys"
  return entries

private def memberNames (impls : List TrustedImpl) : Except String MemberNames := do
  let rows ← impls.mapM fun i => do return (i, ← implementationKeys i.bodyKeys.implementation)
  let classes := rows.flatMap fun (i, row) =>
    (i.signature.cls, row.cls) :: (i.supers.zip (row.supers.map Prod.fst))
  let methods := rows.flatMap fun (i, row) => i.methods.zip (row.methods.map Prod.fst)
  return {
    impls := impls.map fun i => (i.signature.name, i.bodyKeys.implementation)
    classes := ← compatibleKeys "class" classes
    methods := ← compatibleKeys "method" methods }

instance : FromJson StdlibInput where
  fromJson? j := do
    let functions ← j.getObjValAs? (List FunEntry) "functions"
    validateFunctionBindings functions
    let impls ← j.getObjValAs? (List TrustedImpl) "impls"
    validateImplBindings impls
    let _ ← memberNames impls
    return {
      group := ← j.getObjValAs? String "group", name := ← j.getObjValAs? String "name",
      functions, impls }

private def writeKey (names : List (String × String)) : Json → Json
  | .str name =>
    match names.lookup name with
    | some key => .str key
    | none => .str name
  | value => value

/-- 宣言と表層・核の辞書参照で、同じ実装・クラス・メソッドの対応を使う。 -/
private partial def renameMemberReferences (names : MemberNames) (parent : String) : Json → Json
  | .arr xs => .arr (xs.map (renameMemberReferences names parent))
  | .obj xs => Json.mkObj (xs.toArray.toList.map fun (field, value) =>
    let rewritten :=
      if field == "annotations" then value
      else if field == "implementation" || (field == "name" && ["impls", "impl", "implRanges", "dict"].contains parent) then
        writeKey names.impls value
      else if field == "cls" || (field == "name" && parent == "classes") then
        writeKey names.classes value
      else if ["method", "showMethod"].contains field ||
          (field == "name" && ["methods", "meth", "methName"].contains parent) then
        writeKey names.methods value
      else if ["dictParams", "supers"].contains field then
        match value with
        | .arr entries => .arr (entries.map fun entry =>
          match entry with
          | .arr pair => .arr (pair.mapIdx fun i child =>
            if i == 0 then writeKey names.classes child else renameMemberReferences names "" child)
          | child => writeKey names.classes child)
        | child => renameMemberReferences names field child
      else renameMemberReferences names field value
    (field, rewritten))
  | value => value

/-- 関数を参照する構文の名前の欄にだけ、標準本体への対応を適用する。 -/
private partial def renameFunctionReferences (bindings : List (String × String)) (parent : String) : Json → Json
  | .arr xs => .arr (xs.map (renameFunctionReferences bindings parent))
  | .obj xs => Json.mkObj (xs.toArray.toList.map fun (field, value) =>
      if field == "annotations" then (field, value)
      else if field == "name" && ["funName", "funDicts", "fnRef"].contains parent then
        match value with
        | .str name =>
          match bindings.lookup name with
          | some key => (field, .str key)
          | none => (field, value)
        | _ => (field, value)
      else (field, renameFunctionReferences bindings field value))
  | value => value

private def resourceAliases (b : BuiltinInput) : Except String (List (String × String)) := do
  let known := [("Benitoite.IO.File.Reader", "File.Reader"), ("Benitoite.IO.File.Writer", "File.Writer"),
    ("Benitoite.Network.Http.Listener", "Http.Listener"), ("Benitoite.Network.Http.Exchange", "Http.Exchange")]
  let mut entries := []
  for (source, qualified) in b.opaqueNames do
    match known.lookup qualified with
    | none => pure ()
    | some target =>
      let [id, args] := source.splitOn ":" | throw s!"invalid standard resource name: {source}"
      let emptyArgs := match Json.parse args with
        | .ok (.arr args) => args.isEmpty
        | _ => false
      unless id.toNat?.isSome && emptyArgs && b.isResource source do
        throw s!"invalid standard resource declaration: {source}"
      entries := (source, target) :: entries
  compatibleKeys "resource" entries.reverse

/-- 照合と本体の標準名への写しに同じ文書の変換を使う。 -/
private def canonicalDocuments (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) :
    Except String (Input × BuiltinInput × StdlibInput × List OperatorEntry × List (String × String)) := do
  let names ← CanonicalNames.ofInputs input (toJson b)
  let resources ← resourceAliases b
  let opaques ← compatibleKeys "opaque type" (names.opaqueNames ++ resources)
  let names := { names with opaqueNames := opaques }
  let members ← memberNames s.impls
  let bindings := s.functions.map fun f => (f.name, f.bodyKey)
  let source := renameMemberReferences members ""
    (renameFunctionReferences bindings "" (names.json (toJson input)))
  let s' : StdlibInput ← fromJson? (names.json (toJson s))
  let functions ← s'.functions.mapM fun row => fromJson? (renameMemberReferences members "" (toJson row))
  return (← fromJson? source, ← fromJson? (names.json (toJson b)),
    { s' with functions, accessorKeys := s.accessorKeys },
    ← fromJson? (names.json (toJson operators)), resources)

private def validateImplDeclarations (input : Input) (impls : List TrustedImpl) :
    Except String Unit := do
  let names := input.impls.map (·.name)
  unless names.eraseDups.length == names.length do throw "duplicate implementation in corpus"
  for i in impls do
    let some original := input.impls.find? (fun x => x.name == i.signature.name)
      | throw s!"trusted implementation absent from corpus: {i.signature.name}"
    unless toJson original == toJson i.signature do throw "trusted implementation signature mismatch"
    let some cl := input.classes.find? (fun c => c.name == i.signature.cls)
      | throw "trusted implementation class missing"
    unless i.methods == cl.methods.map (·.name) && i.supers == cl.supers do
      throw "trusted implementation member set mismatch"

/-- super の証拠が参照する実装も、同じ台帳から供給する。 -/
private def standardImplClosure (impls : List TrustedImpl) : Except String (List StandardImpl) := do
  let roots := impls.map (·.bodyKeys.implementation)
  let keys := (List.range standardImpls.length).foldl (fun keys _ =>
    let supplied := standardImpls.filter fun row => keys.contains row.key
    (keys ++ supplied.flatMap (fun row => row.supers.map (·.implementation))).eraseDups) roots
  let rows ← keys.mapM standardImpl
  unless rows.all (fun row => row.supers.all (fun sup => keys.contains sup.implementation)) do
    throw "standard implementation dependencies are not closed"
  return rows

private def stdImplSignature (row : StandardImpl) : ImplEntry :=
  { name := row.key, tparams := [], dictParams := [], cls := row.cls, target := row.target }

private def stdClassSignature (row : StandardImpl) : ClassEntry :=
  { name := row.cls, supers := row.supers.map (·.cls)
    methods := row.methods.map fun m => ⟨m.name, m.header⟩ }

private def completeStandardClasses (input : Input) (bindings : List TrustedImpl)
    (rows : List StandardImpl) : Except String Input := do
  let mut classes := input.classes
  for row in rows do
    let cls := stdClassSignature row
    match classes.find? (·.name == row.cls) with
    | some actual =>
      unless toJson actual == toJson cls do throw s!"standard class signature mismatch: {row.cls}"
    | none => classes := classes ++ [cls]
    let bound := bindings.any (·.bodyKeys.implementation == row.key)
    match input.impls.find? (·.name == row.key) with
    | some signature =>
      unless bound && toJson signature == toJson (stdImplSignature row) do
        throw s!"standard implementation signature mismatch: {row.key}"
    | none =>
      if bound then throw s!"missing standard implementation binding after transport: {row.key}"
    for d in input.definitions do
      if let .inScope surface _ := d.scope then
        if surface.implementation == some row.key then
          throw s!"standard implementation overlaps a program body: {row.key}"
  return { input with classes }

private def completeImplPrimitives (b : BuiltinInput) (rows : List StandardImpl) : BuiltinInput :=
  let prims := (rows.flatMap (·.prims)).foldl (fun prims row =>
    if prims.any (·.name == row.name) then prims else prims ++ [row]) b.prims
  { b with prims }

open Benitoite.Release.Refinement in
/-- 交換に含まれる標準行の全欄を正規列と照合する。欄型は交換から復号して厳密に比較する。 -/
private def checkStandardData (entry : DataEntry) (row : StandardStatic.DataRow) : Except String Unit := do
  let reject : Except String Unit := throw s!"linked data declaration disagrees with the standard table: [{entry.name}]"
  unless entry.isRecord == row.isRecord && entry.extensible == row.extensible &&
      entry.ntys == row.metadata.arity && decide (entry.variances = row.metadata.variances) &&
      entry.ctors.map (·.name) == row.constructors.map Prod.fst do reject
  let atoms := Surface.StandardSupport.atoms
  let sameTy := Surface.CheckCompare.rawTyEq atoms
  let requirements ← FormationTypes.formedTys atoms entry.requirements
  let boundary ← entry.publicBoundary.mapM fun (p, ty) => do
    let formed ← FormationTypes.formedTy atoms ty
    pure (p, formed.val)
  unless requirements.val.isEqv row.metadata.requirements sameTy &&
      boundary.isEqv row.metadata.publicBoundary (fun x y => decide (x.1 = y.1) && sameTy x.2 y.2) do reject
  for (ctor, (_, expected)) in entry.ctors.zip row.constructors do
    let args ← FormationTypes.formedTys atoms ctor.args
    unless ctor.fields == expected.fields.map (List.map Prod.fst) &&
        args.val.isEqv expected.args sameTy do reject

open Benitoite.Release.Refinement in
private def standardDataFields : List (String × List String) :=
  StandardModel.dataRows.flatMap fun (_, row) => row.constructors.flatMap fun (name, c) =>
    match c.fields with
    | some fields => [(name, fields.map Prod.fst)]
    | none => []

open Benitoite.Release.Refinement in
/-- 標準の取得関数は、標準構成子の欄位置から既存の取得関数の規則で形成する。 -/
private def standardAccessors (keys : List String) :
    Except String (List (String × (String × Nat))) :=
  let rows := StandardModel.dataRows.flatMap fun (_, row) =>
    row.constructors.flatMap fun (ctor, c) =>
      c.accessors.map fun (index, key) => (key, (ctor, index))
  keys.mapM fun key => do
    let [row] := rows.filter (·.1 == key)
      | throw s!"standard accessor must identify one constructor field: {key}"
    return row

open Benitoite.Release.Refinement in
/-- 同じ形成済みの欄を、構成子の lookup と要約の計算へ渡す。 -/
private def formedData (atoms : List R.Atom) (d : DataEntry) :
    Except String {decl : StandardKeyTyping.DataDecl //
      ∀ c ∈ decl.entries, Benitoite.Release.Refinement.Ty.SupportList (· ∈ atoms) c.2.args} := do
  let ctors ← formedConstructors atoms d
  let decl : StandardKeyTyping.DataDecl := ⟨d.name, d.ntys, ctors.map fun c => (c.val.1, c.val.2.args)⟩
  return ⟨decl, by
    intro pair member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hc
    exact entry.property⟩

/-- 核の参照を集め、参照を保てない交換構文があれば閉包形成を断る。 -/
private partial def coreReferences : Json → Except String (List (String × String))
  | .arr xs => return (← xs.toList.mapM coreReferences).flatten
  | .obj xs => do
    let refs ← xs.toArray.toList.mapM fun (tag, value) => do
      if tag == "unsupported" then
        throw s!"cannot collect dependencies of standard syntax: {value.compress}"
      let nested ← coreReferences value
      if ["prim", "fnRef", "issuePathBases", "op", "user", "dict", "externalRef", "externalCall"].contains tag then
        return (tag, ← value.getObjValAs? String "name") :: nested
      return nested
    return refs.flatten
  | _ => return []

open Benitoite.Release.Refinement in
/-- 結合が保持する標準本体はすべて根とする。本体間の参照と合成側の組込みを有限の台帳で確かめる。 -/
private def standardBodyPrimitives : Except String (List String) := do
  let atoms := Surface.StandardSupport.atoms.map fromAtom
  let base := StandardModel.program []
  let refs ← StandardModel.Body.all.flatMapM fun (body : StandardModel.Body) => do
    -- 交換の user 節の辞書数は参照の抽出に使わない。user 節が現れた場合は下の照合で断る。
    let encoded ← fromComp atoms (fun _ => 0) body.definition.body
    coreReferences (toJson encoded)
  let mut prims := []
  for (tag, name) in refs.eraseDups do
    match tag with
    | "fnRef" =>
      unless (base.defs name).isSome do throw s!"standard definition missing from closure: {name}"
    | "prim" | "issuePathBases" =>
      unless (StandardModel.primitive name).isSome do throw s!"standard primitive missing from closure: {name}"
      prims := name :: prims
    | _ => throw s!"no standard declaration for {tag}: {name}"
  return prims.reverse.eraseDups

/-- 標準ライブラリの関数の宣言。本体を持たず、利用者の宣言の空欄を補う。引数・結果・効果は支持の証拠とともに
形成する。 -/
def FunEntry.convert (atoms : List Benitoite.Release.Refinement.Atom) (f : FunEntry) :
    Except String {d : Benitoite.Release.Refinement.Surface.FunDecl // SigSupport atoms d.params d.ret d.eff} := do
  f.header.validateNoFail
  checkNames f.header.names f.header.params.length
  let x ← formedHeader atoms f.header
  return ⟨{
    tparams := ← f.header.typeContext
    neffs := f.header.neffs, names := f.header.names, params := x.val.1, ret := x.val.2.1, eff := x.val.2.2
    dictParams := f.dictParams, rangeParams := f.header.rangeParams, proofSteps := f.header.proofSteps }, x.property⟩

/-- 実装の署名。対象の型は支持の証拠とともに形成する。 -/
def ImplEntry.convert (atoms : List Benitoite.Release.Refinement.Atom) (i : ImplEntry) :
    Except String {s : Benitoite.Release.Refinement.Surface.ImplSig // s.target.Support (· ∈ atoms)} := do
  -- 範囲パラメータを持たない実装は欄を省く形だけを受け、表現を一つにする（核の辞書の `ranges` と
  -- 表層の `implRanges` の空の列を断るのと同じ扱い。設計書 07-04「Exchange format versions」）。
  if let some [] := i.rparams? then throw "empty implementation range parameters"
  let t ← FormationTypes.formedTy atoms i.target
  return ⟨{ tparams := i.tparams.map (fun (e,k) => ⟨e,k⟩), dictParams := i.dictParams, cls := i.cls, target := t.val, rparams := i.rparams?.getD [] },
    t.property⟩

/-- 型クラスの宣言の材料。メソッドの署名は宣言順に保ち、引数・結果・効果を支持の証拠とともに形成する。 -/
def ClassEntry.convert (atoms : List Benitoite.Release.Refinement.Atom) (c : ClassEntry) :
    Except String {cm : ClassMaterial // ∀ x ∈ cm.methods, SigSupport atoms x.2.params x.2.ret x.2.eff} := do
  let methods ← c.methods.mapM fun m => do
    m.header.validateNoFail
    checkNames m.header.names m.header.params.length
    if m.header.proofSteps.isSome then
      throw "method cannot declare proof step limit"
    let x ← formedHeader atoms m.header
    let sg : Benitoite.Release.Refinement.MethSig := {
      tparams := ← m.header.typeContext, neffs := m.header.neffs
      names := m.header.names
      params := x.val.1, ret := x.val.2.1, eff := x.val.2.2, rkinds := m.header.rangeParams }
    return (⟨(m.name, sg), x.property⟩ :
      {y : String × Benitoite.Release.Refinement.MethSig // SigSupport atoms y.2.params y.2.ret y.2.eff})
  return ⟨{ argumentKind := c.argumentKind, supers := c.supers, methods := methods.map Subtype.val },
    fun _ hx => mem_val (xs := methods) hx⟩

/-- 独立材料で本体の上限を指定しないときに使う、論理の証明書の会計の既定値。 -/
def defaultProofSteps : Nat := 4096

/-! ## 標準表との一致の判定の対象 -/

/-- 標準表との一致の判定の対象（閉包）。`prims` はプログラムが参照する組込みの名前、`data` はプログラムが使う型と
`prims` の署名の型から、data の宣言の構成子の引数・制約・公開境界の型を通じて届く data の名前である。どちらも
組込みの表にある名前だけを持つ。 -/
structure Closure where
  prims : List String
  data : List String

/-- JSON に値として現れる文字列。欄の名前は含めない。 -/
partial def jsonStrings : Json → List String
  | .str s => [s]
  | .arr xs => xs.toList.flatMap jsonStrings
  | .obj xs => xs.toArray.toList.flatMap fun (_, v) => jsonStrings v
  | _ => []

/-- 入力の JSON の、期待の核（欄 `core`）と data の属性の一覧（欄 `dataTypes`。全ての data を並べる）を除いた部分に
現れる文字列と欄の名前。検査器は期待の核を読まないので、参照は表層の部分だけで数える。 -/
partial def surfaceWords (acc : Array String × Array String) : Json → Array String × Array String
  | .str s => (acc.1.push s, acc.2)
  | .arr xs => xs.foldl surfaceWords acc
  | .obj xs => xs.toArray.foldl (fun acc (key, x) =>
      if key == "core" || key == "dataTypes" then acc else surfaceWords (acc.1, acc.2.push key) x) acc
  | _ => acc

/-- 名前の集合に、名前か構成子の名前が含まれる data の宣言の名前。 -/
def dataNamed (b : BuiltinInput) (names : Std.HashSet String) : List String :=
  (b.dataDecls.filter fun d => names.contains d.name || d.ctors.any fun c => names.contains c.name).map (·.name)

/-- data の宣言のうち、検査器が読む型の欄（構成子の引数、変性の検査が読む制約 `requirements` と公開境界
`publicBoundary`。`CheckVariance.metadata`）に現れる文字列。 -/
def dataDeclStrings (d : DataEntry) : List String :=
  jsonStrings (toJson d.ctors) ++ jsonStrings (toJson d.requirements) ++ jsonStrings (toJson d.publicBoundary)

/-- data の名前の列に、その宣言の構成子の引数・制約・公開境界の型から届く data を一段加える。 -/
def dataStep (b : BuiltinInput) (names : List String) : List String :=
  let reached := (b.dataDecls.filter fun d => names.contains d.name).flatMap dataDeclStrings
  (names ++ dataNamed b (Std.HashSet.ofList reached)).eraseDups

private def closeData (b : BuiltinInput) (names : List String) : List String :=
  (List.range (b.dataDecls.length + 1)).foldl (fun names _ => dataStep b names) names.eraseDups

/-- 閉包を作る。参照は、入力の JSON の期待の核を除いた部分に値として現れる文字列で数える（組込み・data・構成子の
名前と一致する文字列）。実装の宣言は、利用者の実装を全て、標準ライブラリの信頼する実装を名前が入力に現れるときに数える。演算子の表の行は、その演算子の名前が同じ部分に値か欄の名前として現れるとき、その行の組込みを
参照する（単項の負号は欄の名前 `neg` だけに現れる）。標準ライブラリの関数は、名前が入力に現れるとき、その宣言の型を
プログラムが使う型に含める。data の段（`dataStep`）は、届いた data の宣言の構成子の引数・制約・公開境界の型
（変性の検査が読む欄）に現れる data を加え、data の宣言の数より一つ多く繰り返す（一段ごとに宣言を一つ以上加えるか、
変わらなくなる）。 -/
def closureOf (input : Input) (b : BuiltinInput) (s : StdlibInput) (operators : List OperatorEntry) : Closure :=
  -- 実装の表（`impls`）は標準ライブラリの全ての実装を並べるので、標準ライブラリの信頼する実装は名前が入力に現れる
  -- ものだけを数える。利用者の実装は、メソッドの本体がなく名前が現れなくても検査器が対象の型を読むので、全て数える。
  let (values0, keys) := surfaceWords (#[], #[]) (toJson { input with impls := [], handlerObservations := [] })
  let named := Std.HashSet.ofArray values0
  let trusted := Std.HashSet.ofList (s.impls.map (·.signature.name))
  let values := values0 ++ (jsonStrings (toJson (input.impls.filter fun i =>
    !trusted.contains i.name || named.contains i.name))).toArray
  let used := Std.HashSet.ofArray values
  let words := Std.HashSet.ofArray (values ++ keys)
  let funs := s.functions.filter fun f => used.contains f.name
  let opPrims := Std.HashSet.ofList ((operators.filter fun o => words.contains o.op).map (·.name))
  let prims := b.prims.filter fun p => used.contains p.name || opPrims.contains p.name
  let typed := Std.HashSet.ofList (values.toList ++ jsonStrings (toJson (funs.map (·.header))) ++
    jsonStrings (toJson prims))
  let data := closeData b (dataNamed b typed)
  { prims := (prims.map (·.name)).eraseDups, data }

open Benitoite.Release.Refinement.Surface in
/-- 本体のハンドラに組込みの節があるラベルでは、差し引きが読む所属を全件集める。 -/
private def handlerEffects (q : Check.Input) (p : Program) : Except String (List String) := do
  let heads := (CheckPreparation.sources q p).flatMap fun
    | .handleE _ clauses => clauses.skeleton.map Benitoite.Release.Refinement.Clause.op
    | _ => []
  let mut labels := []
  for head in heads do
    if let .prim name := head then
      let some sig := q.B.sig name | throw s!"missing primitive operation signature: {name}"
      let some label := sig.opEff | throw s!"missing primitive operation effect: {name}"
      labels := CanonicalNames.effectName label :: labels
  return labels.reverse.eraseDups

open Benitoite.Release.Refinement.Surface in
/-- 脱糖が生成した呼出しと、ハンドラが読む所属の全てを、型の宣言へ辿る前の参照に加える。 -/
private def checkedClosure (q : Check.Input) (p : Program) (canonical : BuiltinInput)
    (B : Benitoite.Release.Refinement.Builtins) (initial : Closure) :
    Except String Closure := do
  let labels ← handlerEffects q p
  let members ← labels.flatMapM fun label => do
    CompletionAgreement.checkEffect B label
    let some names := B.effects label | throw s!"missing builtin effect: {label}"
    return names
  let direct := (PredicateGeneratedNames.sourceNames q p).map CanonicalNames.primitiveName
  let prims := (initial.prims ++ direct ++ members).eraseDups
  let rows := canonical.prims.filter fun p => prims.contains p.name
  let typed := Std.HashSet.ofList (jsonStrings (toJson rows))
  return ⟨prims, closeData canonical (initial.data ++ dataNamed canonical typed)⟩

structure Prepared where
  materials : Materials
  input : Benitoite.Release.Refinement.Surface.Check.Input
  /-- data の名前が一意で、各構成子の所属がその data である。 -/
  constructors : Bool
  /-- 取得関数の record の宣言が、構成子の表の宣言と一致する。 -/
  records : Bool
  /-- 型クラスと実装のメソッド・上位の名前が、検査の名前の一覧に含まれる。 -/
  implNames : Bool
  /-- JSON に本体がない定義を成功扱いせず、準備の失敗として返す。 -/
  outside : List (String × List String)
  /-- 交換の原子の一覧（`atomsFor`）。検査器の原子の集合はこの一覧の像である。 -/
  atoms : Eff
  atoms_eq : input.formation.atoms = atoms.filterMap Atom.toRelease
  /-- 必須の判定の受理の入力。入力の `scopeAcceptance` から作る（`ScopeAcceptanceEntry.acceptInput`）。 -/
  accept : Benitoite.Release.Refinement.Surface.CheckAccept.AcceptInput
  /-- 検査器の組み込みの表の項目の名前（交換の名前のまま）。 -/
  builtinNames : List String
  /-- 標準表との照合に使った表の項目の名前（交換の内部名を標準の名前へ写した名前）。 -/
  canonicalNames : List String
  /-- 標準表との照合に使った表の署名（型パラメータの鍵の印を `BuiltinAgreement.normKeys` でそろえた）。
  検査器の表ではない。 -/
  canonicalSig : String → Option Benitoite.Release.Refinement.PrimSig
  /-- 鍵の印をそろえる前の、名前を写した表の署名。 -/
  canonicalRawSig : String → Option Benitoite.Release.Refinement.PrimSig
  /-- 名前を写した表の構成子の表。標準の data の宣言との照合に使う。 -/
  canonicalCons : List (String × Benitoite.Release.Refinement.ConDecl)
  /-- 標準表との照合に使った原子の一覧（写した入力の原子の一覧と標準の署名の原子の一覧の和）。 -/
  canonicalAtoms : List Benitoite.Release.Refinement.Atom
  /-- 標準表との一致の判定の対象（`closureOf`）。 -/
  closure : Closure
  /-- 閉包の data のうち、標準ライブラリの data（標準ライブラリの宣言か、Result・Option）の名前。標準の宣言と
  照らすのはこの data だけである（利用者の data の名前が標準の宣言の名前と同じでも照らさない）。 -/
  standardData : List String
  /-- 既存の報告欄。登録外の名前は準備で拒否する。 -/
  unknownBuiltins : List String

/-- rho の明示使用だけでなく、宣言された未使用の引数も含める。 -/
partial def maxEffArgs : Json → Nat
  | .arr xs => xs.foldl (fun n j => max n (maxEffArgs j)) 0
  | j@(.obj xs) =>
    let own := ((j.getObjVal? "neffs").bind (fromJson? · : Json → Except String Nat)).toOption.getD 0
    xs.toArray.foldl (fun n (_,v) => max n (maxEffArgs v)) own
  | _ => 0

/-- 祖先の節から現在の位置までの、連続する束縛数の末尾の和を引き継ぐ。 -/
partial def clauseRangeShiftsFrom (active : List Nat) : Json → List Nat
  | .arr xs => (xs.toList.flatMap (clauseRangeShiftsFrom active)).eraseDups
  | j@(.obj xs) =>
      let n := if (j.getObjVal? "op").isOk && (j.getObjVal? "arity").isOk &&
          (j.getObjVal? "ntys").isOk then
        (j.getObjValAs? Nat "nranges").toOption.getD 0
      else 0
      (xs.toArray.toList.flatMap (fun (k, v) =>
        if k == "body" && n != 0 then
          let entered := n :: active.map (· + n)
          entered ++ clauseRangeShiftsFrom entered v
        else clauseRangeShiftsFrom active v)).eraseDups
  | _ => []

/-- 節の入れ子で必要になる移動量を集める。各経路の連続する束縛数の和だけを作り、
束縛数そのものを長さとする列は作らない。 -/
def clauseRangeShifts (j : Json) : List Nat :=
  (0 :: clauseRangeShiftsFrom [] j).eraseDups

/-- 節へ入るときの外側の効果原子の像も、同じ有限な支持一覧に含める。 -/
def shiftedRangeAtoms (atoms : Eff) (shifts : List Nat) : Eff :=
  atoms.flatMap fun a => match a with
    | .name n (.rvar i) => shifts.map fun k => Atom.name n (.rvar (k + i))
    | _ => []

/-- 交換の原子の一覧。入力・組み込みの表（署名の範囲の変数の原子を含む）・標準ライブラリの宣言に現れる原子と、
組み込みの呼び出しの範囲の列で署名の原子を具体化した原子（`instAtoms`）を含める。 -/
def atomsFor (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) : Eff :=
  let source := toJson { input with handlerObservations := [] }
  let json := toJson [source, toJson b, toJson s, toJson operators]
  let instantiated := (collectPrimRanges source).flatMap fun (n, rs) =>
    match b.prims.find? (·.name == n) with
    | some p => instAtoms (collectAtoms (toJson p)) rs
    | none => []
  let base := (collectAtoms json) ++ [Atom.name "State" Benitoite.Release.Refinement.RangeIx.top] ++
    ((input.effects ++ b.effects).map fun e => Atom.name e.name e.declaredRange) ++
    (input.ops.map fun o => Atom.name o.eff o.declaredRange) ++ instantiated ++
    ((List.range (maxEffArgs json)).map Atom.rho)
  (base ++ shiftedRangeAtoms base (clauseRangeShifts source)).eraseDups

private partial def closedFunctionRanges : Json →
    Except String (List (List Benitoite.Release.Refinement.RangeExpr))
  | .arr xs => List.flatten <$> xs.toList.mapM closedFunctionRanges
  | .obj xs => do
    let rows ← xs.toArray.toList.mapM fun (tag, value) => do
      let nested ← closedFunctionRanges value
      -- 範囲で量化した実装の辞書（`implRanges`）の閉じた範囲の列も、実装の対象型と本体の原子を具体化する。
      if tag == "funName" || tag == "funDicts" || tag == "implRanges" then
        let ranges ← value.getObjValAs? (List Benitoite.Release.Refinement.RangeIx) "ranges"
        -- 空の範囲列は原子を変えない。開いた範囲列は別の範囲写像で検査する。
        match Benitoite.Release.Refinement.closedRanges ranges with
        | some (r :: rs) => return (r :: rs) :: nested
        | some [] | none => return nested
      else return nested
    return rows.flatten
  | _ => pure []

/-- 表層の本体・上位の辞書と展開する定数にある、閉じた関数と実装の辞書の範囲具体化を原子の列に反映する。 -/
private def canonicalAtomsFor (input : Input) (atoms : Eff) (linked : List StandardImpl) :
    Except String Eff := do
  let bodies := input.definitions.flatMap fun d => match d.scope with
    | .inScope source _ => [toJson source.body, toJson source.supers]
    | .accessor .. | .outOfScope _ => []
  let constants := input.constants.map (fun c => toJson c.body)
  let methods := linked.flatMap (fun i => i.methods.map (fun m => toJson m.body))
  let calls ← (bodies ++ constants ++ methods).flatMapM closedFunctionRanges
  let images := calls.eraseDups.flatMap fun rs => instAtoms atoms (rs.map .fixed)
  return (atoms ++ images).eraseDups

def uniqueKeys (xs : List (String × α)) : Bool :=
  let names := xs.map Prod.fst
  names.eraseDups.length == names.length

/-- 利用者の表による組込み表の隠蔽を拒否し、節の署名と発行の一覧を同じ組込み表で照合する。 -/
private def validateEffectTables (input : Input) (b : BuiltinInput)
    (B : Benitoite.Release.Refinement.Builtins) : Except String Unit := do
  for e in input.effects do
    if b.effects.any (fun row => CanonicalNames.effectName row.name == CanonicalNames.effectName e.name) then
      throw s!"user effect shadows builtin effect: {e.name}"
  for p in input.primOps do
    let some s := B.sig p.name | throw s!"missing primitive operation signature: {p.name}"
    let some label := s.opEff | throw s!"primitive has no operation effect: {p.name}"
    let some row := b.effects.find? (·.name == label)
      | throw s!"missing primitive operation effect: {label}"
    if !row.ops.contains p.name then throw s!"primitive is not an operation: {p.name}"
    if p.effectKind != "ordinary" || p.names != s.names || p.arity != s.params.length ||
        p.ntys != s.tparams.length then
      throw s!"primitive operation signature mismatch: {p.name}"
  let issuers := (b.effects.filter (fun e => B.issuesIn e.name)).map (·.name)
  if input.issuerEffects.eraseDups.length != input.issuerEffects.length then
    throw "duplicate issuer effect"
  if issuers.length != input.issuerEffects.length ||
      !issuers.all input.issuerEffects.contains then throw "issuerEffects membership mismatch"

/-- 書式化の頭は入力と同じ組み込み宣言表に存在しなければならない。 -/
partial def validateFormatHeads (b : BuiltinInput) : Json → Except String Unit
  | .arr xs => xs.toList.forM (validateFormatHeads b)
  | j@(.obj xs) => do
      for tag in ["ite", "elseIf"] do
        if let .ok payload := j.getObjVal? tag then
          let obj ← payload.getObj?
          if obj.contains "join" then
            let ty ← payload.getObjValAs? Benitoite.Exchange.Ty "join"
            let _ ← ty.toRelease
            pure ()
      if let .ok head := j.getObjVal? "primName" then
        let name ← head.getObjValAs? String "name"
        if name.startsWith "%Format." && !b.prims.any (·.name == name) then
          throw s!"missing format builtin: {name}"
      xs.toArray.toList.forM (fun (_, v) => validateFormatHeads b v)
  | _ => pure ()

/-- data の名前が一意で、各構成子の所属が宣言された data である。 -/
def constructorsOk (b : BuiltinInput) (m : Materials) : Bool :=
  let names := b.dataDecls.map (·.name)
  (names.eraseDups.length == names.length) && m.cons.all (fun (_, cd) => names.contains cd.data)

/-- 交換の record の宣言を構成子の表と照合する。表を上書きしない。 -/
def recordOk (atoms : List Benitoite.Release.Refinement.Atom) (m : Materials) (name : String)
    (cd : Benitoite.Release.Refinement.ConDecl) : Bool :=
  match lookup m.cons name with
  | none => false
  | some actual => (actual.data == cd.data) && (actual.ntys == cd.ntys) &&
      Benitoite.Release.Refinement.Surface.CheckArguments.tysEq atoms actual.args cd.args

/-- 型クラスと実装の名前が、検査の名前の一覧に含まれる。 -/
def implNamesOk (m : Materials) (methods supers : List String) : Bool :=
  (m.classes.flatMap fun (_,c) => c.methods.map Prod.fst).all methods.contains &&
  (m.impls.flatMap fun (_,i) => i.methods.map Prod.fst).all methods.contains &&
  (m.impls.flatMap fun (_,i) => i.supers.map Prod.fst).all supers.contains

/-- 交換の論理の証明書の表を、検査器が位置と番号で引く関数にする（鍵は交換の契約で一意である）。 -/
def certificateTable (entries : List LogicCertificateEntry) :
    List Nat → Nat → Option Benitoite.Release.Refinement.Surface.CheckSubtyping.ExchangeCertificate :=
  fun path index => (entries.find? fun e => e.path == path && e.index == index).map
    fun e => ⟨e.certificate, e.actions⟩

private structure BodyProofSteps where
  functions : List (String × Nat)
  methods : List ((String × String) × Nat)

/-- 追加の標準本体を含まない正規化済みの材料を、検査器と同じ本体の鍵で読む。照会の有無は見ない。
独立材料の未指定も重複の検査には含める。欄自体の欠落は版付きの読者で拒む。型付きの独立材料で
実効値を持たない従来の関数属性は、引き続き関数の本体の検査が読む（設計書 07-04「Exchange format versions」）。 -/
private def bodyProofSteps (input : Input) (fixedFunctions standardOwners : List String) :
    Except String BodyProofSteps := do
  let mut functions : List (String × Option Nat) := []
  let mut methods : List ((String × String) × Option Nat) := []
  for row in input.definitions do
    if let .inScope source _ := row.scope then
      let steps := source.effectiveProofSteps
      if let some n := steps then
        unless 0 < n && n ≤ 18446744073709551615 do
          throw s!"effective proof step limit must be in 1..u64::MAX: {row.name}"
        if source.implementation.isNone && source.method.isNone then
          if let some explicitSteps := source.header.proofSteps then
            unless explicitSteps == n do
              throw s!"header.proofSteps differs from effectiveProofSteps: {row.name}"
      match source.implementation, source.method with
      | none, none =>
        let key ← functionKey row.name
        if fixedFunctions.contains key then throw s!"function proof step key overlaps a fixed standard body: {key}"
        if functions.any (·.1 == key) then throw s!"duplicate function proof step key: {key}"
        functions := (key, steps) :: functions
      | some owner, some name =>
        if standardOwners.contains owner then
          throw s!"method proof step key overlaps a standard implementation: {owner}/{name}"
        let key := (owner, name)
        if methods.any (·.1 == key) then throw s!"duplicate method proof step key: {owner}/{name}"
        methods := (key, steps) :: methods
      | none, some name => throw s!"missing owner for method proof step key: {name}"
      | some owner, none =>
        if steps.isSome then throw s!"superclass unit has a selected proof step limit: {owner}"
  return ⟨functions.reverse.filterMap (fun (key, steps) => steps.map (fun n => (key, n))),
    methods.reverse.filterMap (fun (key, steps) => steps.map (fun n => (key, n)))⟩

/-- 準備の成果と、検査器の入力の健全性の材料。宣言材料の全署名と組み込みの署名の支持、判定と表の対応を持つ。 -/
structure Parts where
  materials : Materials
  base : Benitoite.Release.Refinement.Surface.Check.Input
  /-- 正規名の入口の表はカタログ全件から、交換名の入口の表は入力の交換から形成する。 -/
  table : Benitoite.Release.Refinement.Builtins
  rangeAdmission : Benitoite.Release.Refinement.Surface.Check.RangeAdmission table
  custom : base.builtinSource = .checkedCustom table rangeAdmission
  constructors : Bool
  records : Bool
  implNames : Bool
  outside : List (String × List String)
  atoms : Eff
  accept : Benitoite.Release.Refinement.Surface.CheckAccept.AcceptInput
  atoms_eq : base.formation.atoms = atoms.filterMap Atom.toRelease
  support : MaterialSupport base.formation.atoms materials
  prims : ∀ b s, base.B.sig b = some s → SigSupport base.formation.atoms s.params s.ret s.eff
  sat : Benitoite.Release.Refinement.Surface.CheckArguments.SatSound base.B base.satDec
  admits : Benitoite.Release.Refinement.Surface.CheckArguments.AdmitsSound base.formation.atoms base.B base.admitsDec
  ranges : Benitoite.Release.Refinement.Surface.CheckArguments.RangeAdmitsSound base.B base.admitsRDec
  operators : ∀ o t b ts, base.opPrim o t = some (b, ts) → t.Support (· ∈ base.formation.atoms) →
    Benitoite.Release.Refinement.Ty.SupportList (· ∈ base.formation.atoms) ts
  builtinNames : List String
  canonicalNames : List String
  canonicalSig : String → Option Benitoite.Release.Refinement.PrimSig
  canonicalRawSig : String → Option Benitoite.Release.Refinement.PrimSig
  canonical_eq : canonicalSig = fun n => (canonicalRawSig n).map BuiltinAgreement.normKeys
  canonicalCons : List (String × Benitoite.Release.Refinement.ConDecl)
  canonicalAtoms : List Benitoite.Release.Refinement.Atom
  closure : Closure
  standardData : List String
  /-- 名前を標準の名前へ写した表で、閉包の組込みの名前のうち標準表の合成済みの名前の署名の欄が、標準表の行と
  一致する。 -/
  agreement : BuiltinAgreement.Agrees (BuiltinAgreement.composedNames closure.prims) canonicalSig
    BuiltinAgreement.standardSig
  /-- 閉包の data のうち標準の宣言と同じ名前を持つものは、標準の宣言と一致する。 -/
  dataAgreement : BuiltinAgreement.DataListAgrees canonicalAtoms canonicalCons standardData
  unknownBuiltins : List String
  /-- 本体の検査だけで使う定数の上限。宣言の形成と述語行の収集には渡さない。 -/
  constantSteps : List Nat → Option (Option Nat) := fun _ => none
  /-- `.ite`・`.elseIf` の経路ごとの結合の型の案内（設計書 02-05「Connecting refinement obligations to decision」）。 -/
  joinGuides : List Nat → Option Benitoite.Release.Refinement.Ty := fun _ => none

open Benitoite.Release.Refinement.Surface in
/-- 交換表の名前も避けて、照合を終えた本体から内部の述語行を作る。 -/
private def predicateRows (x : Parts) : PredicateProjection.Table.Rows :=
  let q := x.materials.input x.base
  let p := x.materials.program
  PredicateRowCollection.collectAvoid p (CheckPreparation.sources q p)
    (PredicateGeneratedNames.forbidden q p ++ x.builtinNames)

open Benitoite.Release.Refinement.Surface in
/-- 述語の解決は、実装のメソッドの本体だけに適用する。 -/
private def resolveImpl
    (resolve : Benitoite.Release.Refinement.Surface.Block → Benitoite.Release.Refinement.Surface.Block)
    (i : ImplMaterial) : ImplMaterial :=
  { i with methods := i.methods.map fun (name, method) =>
    (name, {method with body := resolve method.body}) }

open Benitoite.Release.Refinement.Surface in
/-- 宣言と本体の名前・順を保ち、一つの収集表で本体を解決する。 -/
private def resolveMaterials (m : Materials) (rows : PredicateProjection.Table.Rows) : Materials :=
  let resolve := PredicateProjectionCalls.resolveBlock rows m.program
  { m with
    defs := m.defs.map fun (key, d) => (key, {d with body := resolve d.body})
    impls := m.impls.map fun (key, i) => (key, resolveImpl resolve i) }

open Benitoite.Release.Refinement.Surface in
/-- 検査器の入力は、同じ宣言材料から表と名前の一覧を作った入力である。 -/
def Parts.prepared (x : Parts) : Prepared :=
  let rows := predicateRows x
  let source := x.materials.input x.base
  let q := { source with constantSteps := x.constantSteps, joinGuides := x.joinGuides }
  let input := CheckPreparation.input q rows
  let atomsEq : input.formation.atoms = x.atoms.filterMap Atom.toRelease := by
    simpa only [input, q, source, CheckPreparation.input, Materials.input] using x.atoms_eq
  ⟨resolveMaterials x.materials rows, input,
    x.constructors, x.records, x.implNames, x.outside, x.atoms,
    atomsEq, x.accept, x.builtinNames ++ rows.map Prod.fst, x.canonicalNames,
    x.canonicalSig, x.canonicalRawSig, x.canonicalCons,
    x.canonicalAtoms, x.closure, x.standardData, x.unknownBuiltins⟩

open Benitoite.Release.Refinement.Surface in
/-- 準備で構成子の一覧・述語行・定数の上限を設定しても、原子の一覧は変えない。 -/
private theorem parts_prepared_atoms (x : Parts) :
    x.prepared.input.formation.atoms = x.base.formation.atoms := by
  simp only [Parts.prepared, CheckPreparation.input, Materials.input]

/-- 述語の行を重ねる前の検査器は、部品が保持する表を読む。 -/
private theorem parts_base_builtins (x : Parts) : x.base.B = x.table := by
  show x.base.builtinSource.builtins = x.table
  rw [x.custom]
  rfl

open Benitoite.Release.Refinement.Surface in
private theorem parts_prepared_builtins (x : Parts) :
    x.prepared.input.B = Check.predicateOverlay x.table (predicateRows x) := by
  change Check.predicateOverlay x.base.B (predicateRows x) = _
  rw [parts_base_builtins]

open Benitoite.Release.Refinement.Surface in
private theorem parts_transfer_names (x : Parts) :
    CheckTables.NamesComplete x.prepared.input x.prepared.materials.program ∧
      CheckAccept.NamesComplete x.prepared.input x.prepared.materials.program := by
  let m := resolveMaterials x.materials (predicateRows x)
  have h := m.names_complete x.base
  have ha := m.accept_names_complete x.base
  have defs : (m.input x.base).defs = x.prepared.input.defs := by
    simp [m, resolveMaterials, Parts.prepared, CheckPreparation.input, Materials.input, Function.comp_def]
  have impls : (m.input x.base).impls = x.prepared.input.impls := by
    simp [m, resolveMaterials, Parts.prepared, CheckPreparation.input, Materials.input, Function.comp_def]
  have methods : (m.input x.base).methods = x.prepared.input.methods := by
    simp [m, resolveMaterials, resolveImpl, Parts.prepared, CheckPreparation.input, Materials.input,
      Function.comp_def, List.flatMap_map]
  exact ⟨⟨fun n d hd => defs ▸ h.defs n d hd, fun n d hd => impls ▸ h.impls n d hd,
      h.effects, h.operations, h.dataNames, h.ctorNames⟩,
    ⟨fun n d hd => defs ▸ ha.1 n d hd, fun n d hd => impls ▸ ha.2.1 n d hd,
      fun i d hi n body hm => methods ▸ ha.2.2 i d hi n body hm⟩⟩

open Benitoite.Release.Refinement.Surface in
private theorem parts_transfer_impl_names (x : Parts) {i id}
    (hi : x.prepared.materials.program.impls i = some id) :
    CheckDeclarations.ImplNamesComplete x.prepared.input id := by
  let m := x.prepared.materials
  have complete := m.impl_names_complete (base := x.base) hi
  have methods : (m.input x.base).methods = x.prepared.input.methods := by
    simp [m, resolveMaterials, resolveImpl, Parts.prepared, CheckPreparation.input, Materials.input,
      Function.comp_def, List.flatMap_map]
  have supers : (m.input x.base).supers = x.prepared.input.supers := by
    simp [m, resolveMaterials, resolveImpl, Parts.prepared, CheckPreparation.input, Materials.input,
      Function.comp_def, List.flatMap_map]
  constructor
  · intro cd hc name hn
    rw [← methods]
    exact complete.methods cd hc name hn
  · intro s u hu
    rw [← supers]
    exact complete.supers s u hu

open Benitoite.Release.Refinement.Surface in
private theorem parts_def_signature_support (x : Parts) {n d}
    (h : x.prepared.materials.program.defs n = some d) :
    d.toFunDecl.tel.Support (· ∈ x.prepared.input.formation.atoms) := by
  let resolve := PredicateProjectionCalls.resolveBlock (predicateRows x) x.materials.program
  change lookup (x.materials.defs.map (fun (key, defn) =>
    (key, {defn with body := resolve defn.body}))) n = some d at h
  have mapped := CheckTables.lookup_map (fun defn : Def => {defn with body := resolve defn.body})
    x.materials.defs n
  rw [mapped] at h
  obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [parts_prepared_atoms x]
  exact (funDecl_support (d := original.toFunDecl)
    (x.support.defs _ (CheckTables.lookup_mem found))).2.2.2

open Benitoite.Release.Refinement.Surface in
private theorem parts_impl_lookup (x : Parts) {i id}
    (h : x.prepared.materials.program.impls i = some id) :
    ∃ original, lookup x.materials.impls i = some original ∧
      id = (resolveImpl (PredicateProjectionCalls.resolveBlock (predicateRows x)
        x.materials.program) original).decl := by
  change lookup ((x.materials.impls.map (fun (key, impl) =>
    (key, resolveImpl (PredicateProjectionCalls.resolveBlock (predicateRows x)
      x.materials.program) impl))).map (fun (key, impl) => (key, impl.decl))) i = some id at h
  rw [CheckTables.lookup_map, CheckTables.lookup_map] at h
  obtain ⟨resolved, hresolved, hid⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨original, horiginal, same⟩ := Option.map_eq_some_iff.mp hresolved
  exact ⟨original, horiginal, by rw [← hid, same]⟩

open Benitoite.Release.Refinement.Surface in
private theorem parts_impl_target_support (x : Parts) {i id}
    (h : x.prepared.materials.program.impls i = some id) :
    id.target.Support (· ∈ x.prepared.input.formation.atoms) := by
  obtain ⟨original, found, rfl⟩ := parts_impl_lookup x h
  rw [parts_prepared_atoms x]
  exact x.support.impls _ (CheckTables.lookup_mem found)

open Benitoite.Release.Refinement.Surface in
private theorem constantSteps_sound {q : Check.Input} (h : q.Sound)
    (steps : List Nat → Option (Option Nat)) : ({ q with constantSteps := steps } : Check.Input).Sound :=
  ⟨h.formation, h.tables, h.sat, h.admits, h.ranges, h.operators⟩

open Benitoite.Release.Refinement.Surface in
private theorem inputSettings_sound {q : Check.Input} (h : q.Sound)
    (steps : List Nat → Option (Option Nat))
    (guides : List Nat → Option Benitoite.Release.Refinement.Ty) :
    ({ q with constantSteps := steps, joinGuides := guides } : Check.Input).Sound :=
  ⟨h.formation, h.tables, h.sat, h.admits, h.ranges, h.operators⟩

open Benitoite.Release.Refinement.Surface in
/-- 準備の成果の検査器の入力は健全である（`Check.Input.Sound`）。 -/
theorem Parts.sound (x : Parts) : x.prepared.input.Sound :=
  CheckPreparation.input_sound (inputSettings_sound (Materials.input_sound x.materials x.base
    (Materials.fieldsSupport x.support) (Materials.headTableSupport x.support x.prims)
    x.sat x.admits x.ranges x.operators) x.constantSteps x.joinGuides) (predicateRows x)

section ExternalFormation
open Benitoite.Release (BaseTy ConName DataName stateEff)
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface

private abbrev ExternalPath := List ExternalPathStep × ExternalId

/-- 各要素を全件検査し、出現の一覧を連結する。 -/
private def collectExternal {m : Type → Type} [Monad m] {α β : Type}
    {valid : α → Prop} {occurs : α → β → Prop}
    (xs : List α)
    (check : ∀ x ∈ xs, m {ys : List β // valid x ∧ ∀ y, y ∈ ys ↔ occurs x y}) :
    m {ys : List β // (∀ x ∈ xs, valid x) ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ xs, occurs x y} :=
  match xs with
  | [] => pure ⟨[], by simp⟩
  | x :: rest => do
    let first ← check x List.mem_cons_self
    let tail ← collectExternal rest (fun a ha => check a (List.mem_cons_of_mem _ ha))
    return ⟨first.val ++ tail.val, by
      simp only [List.forall_mem_cons, List.mem_append]
      exact ⟨⟨first.property.1, tail.property.1⟩,
        fun y => (or_congr (first.property.2 y) (tail.property.2 y)).trans (by
          simp only [List.mem_cons]
          constructor
          · rintro (h | ⟨a, ha, h⟩)
            · exact ⟨x, Or.inl rfl, h⟩
            · exact ⟨a, Or.inr ha, h⟩
          · rintro ⟨a, rfl | ha, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨a, ha, h⟩)⟩⟩

private instance externalScalarDecidable (b : BaseTy) : Decidable (ExternalScalar b) := by
  cases b <;> unfold ExternalScalar <;> infer_instance

private def checkExternalKey (a : R.Ty) : Decidable (ExternalMapKey a) := by
  cases a with
  | base b => exact inferInstanceAs (Decidable (ExternalScalar b ∧ b ≠ .float ∧ b ≠ .float32))
  | refined a _ => exact checkExternalKey a
  | _ => exact isFalse id
termination_by sizeOf a

private instance externalMapKeyDecidable (a : R.Ty) : Decidable (ExternalMapKey a) := checkExternalKey a

private structure ExternalData (P : Benitoite.Release.Refinement.Program) (d : DataName) (n : Nat) where
  rows : List (ConName × R.ConDecl)
  arity : P.DataArity d n
  unique : (rows.map Prod.fst).Nodup
  mem : ∀ c cd, (c, cd) ∈ rows ↔ P.cons c = some cd ∧ cd.data = d

private theorem ExternalData.keys {P d n} (data : ExternalData P d n) (c : ConName) :
    c ∈ data.rows.map Prod.fst ↔ ∃ cd, P.cons c = some cd ∧ cd.data = d := by
  simp only [List.mem_map, Prod.exists]
  exact ⟨fun ⟨name, cd, hm, he⟩ => ⟨cd, (data.mem _ _).mp (he ▸ hm)⟩,
    fun ⟨cd, hcd⟩ => ⟨c, cd, (data.mem _ _).mpr hcd, rfl⟩⟩

private def externalData (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program) (hq : q.Sound P)
    (d : DataName) (n : Nat) : Except String (ExternalData P d n) := do
  let rows := CheckFormation.dataEntries q P d
  if h : CheckFormation.dataArity q P d = some n then
    if hu : (rows.map Prod.fst).Nodup then
      return ⟨rows, CheckFormation.dataArity_sound hq.ctors h, hu, fun c cd => by
        rw [CheckFormation.dataEntries_mem]
        exact ⟨And.right, fun hcd => ⟨hcd.2 ▸ hq.ctors c cd hcd.1, hcd⟩⟩⟩
    else throw s!"duplicate external data constructor: {d}"
  else throw s!"external data declaration missing or wrong arity: {d}"

private def ExternalPaths (P : Benitoite.Release.Refinement.Program) (component : ComponentId)
    (allowUnit : Bool) (a : R.Ty) :=
  {ps : List ExternalPath // ExternalValueType P component allowUnit a ∧
    ∀ p, p ∈ ps ↔ ExternalOccurrence P a p.1 p.2}

private theorem externalFieldIndex {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : ∃ j : Fin xs.length, j.val = i ∧ xs[j] = a := by
  have hi := List.getElem?_eq_some_iff.mp h
  exact ⟨⟨i, hi.choose⟩, rfl, hi.choose_spec⟩

/-- 資源の出現は具体化した構成子の全欄から求める。型展開の上限は外部宣言の照合と同じく各根で数える。 -/
private def externalPaths (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program) (hq : q.Sound P)
    (component : ComponentId) (allowUnit : Bool) :
    (depth : Nat) → (a : R.Ty) → a.Support (· ∈ q.atoms) →
      StateT Nat (Except String) (ExternalPaths P component allowUnit a)
  | 0, .base .unit, _ => do
    if h : allowUnit = true then
      return ⟨[], h.symm ▸ ExternalValueType.unit, fun p => ⟨by simp, by intro hp; cases hp⟩⟩
    else throw "unsupported external ABI type"
  | 0, _, _ => throw "external type expansion depth exceeded"
  | depth + 1, a, hs => do
    -- Result の省略された Unit の欄も導出には残る。展開の節点には数えない。
    unless (match a with | .base .unit => allowUnit | _ => false) do
      match ← get with
      | 0 => throw "external type expansion node limit exceeded"
      | remaining + 1 => set remaining
    match (dependent := true) a, hs with
    | .base b, _ => do
      if h : ExternalScalar b then
        return ⟨[], .scalar h, fun p => ⟨by simp, by intro hp; cases hp⟩⟩
      if h : allowUnit = true ∧ b = .unit then
        return ⟨[], h.1.symm ▸ h.2.symm ▸ ExternalValueType.unit, fun p => ⟨by simp, by intro hp; cases hp⟩⟩
      throw "unsupported external ABI type"
    | .bytes, _ =>
      pure ⟨[], .bytes, fun p => ⟨by simp, by intro hp; cases hp⟩⟩
    | .external (.mk index) args, _ =>
      match ht : P.externalType (.mk index) with
      | some td => do
        if hc : td.component = component then
          if hi : td.id = .mk index ∧ td.arity = 0 then
            if ha : args = [] then
              return ⟨[([], .mk index)], .handle ht hc hi.1 hi.2 ha, fun p => by
                obtain ⟨path, target⟩ := p
                constructor
                · intro hm
                  have he := List.mem_singleton.mp hm
                  cases he
                  exact .root
                · intro hp
                  cases hp
                  exact List.mem_singleton_self _⟩
            else throw s!"external type argument count mismatch: {index}"
          else throw s!"external type declaration mismatch: {index}"
        else throw s!"external type belongs to a different component: {index}"
      | none => throw s!"unknown external type ID: {index}"
    | .list a, hs => do
      let ps ← externalPaths q P hq component false depth a hs
      return ⟨ps.val.map (fun (path, id) => (.element :: path, id)), .list ps.property.1, fun p => by
        obtain ⟨path, id⟩ := p
        constructor
        · intro hm
          obtain ⟨⟨inner, target⟩, hi, he⟩ := List.mem_map.mp hm
          cases he
          exact .element ((ps.property.2 _).mp hi)
        · intro hp
          cases hp with
          | @element _ suffix _ hp =>
            exact List.mem_map.mpr ⟨(suffix, id), (ps.property.2 _).mpr hp, rfl⟩⟩
    | .map k a, hs => do
      if hk : ExternalMapKey k then
        let ps ← externalPaths q P hq component false depth a hs.2
        return ⟨ps.val.map (fun (path, id) => (.value :: path, id)), .map hk ps.property.1, fun p => by
          obtain ⟨path, id⟩ := p
          constructor
          · intro hm
            obtain ⟨⟨inner, target⟩, hi, he⟩ := List.mem_map.mp hm
            cases he
            exact .value ((ps.property.2 _).mp hi)
          · intro hp
            cases hp with
            | key hp => exact (ExternalSignatureLeaves.key_no_occurrence hk hp).elim
            | @value _ _ suffix _ hp =>
              exact List.mem_map.mpr ⟨(suffix, id), (ps.property.2 _).mpr hp, rfl⟩⟩
      else throw "invalid external map key type"
    | .set (.data d ts), _ => do
      let data ← liftM (externalData q P hq d ts.length)
      let cs := data.rows.map Prod.fst
      if hc : 1 ≤ cs.length ∧ cs.length ≤ 32 then
        if hf : data.rows.all (·.2.args.isEmpty) = true then
          return ⟨[], .flags cs data.unique hc.1 hc.2 data.keys data.arity (by
            intro c cd hcd hd
            simpa only [List.isEmpty_iff] using List.all_eq_true.mp hf (c, cd)
              ((data.mem _ _).mpr ⟨hcd, hd⟩)),
            fun p => ⟨by simp, by intro hp; cases hp⟩⟩
        else throw "external flags constructor has fields"
      else throw "external flags constructor count out of range"
    | .data d ts, hs => do
      let data ← liftM (externalData q P hq d ts.length)
      let cs := data.rows.map Prod.fst
      have nonempty : cs ≠ [] := by
        obtain ⟨c, cd, hcd, hd⟩ := data.arity.1
        intro he
        have hm := (data.keys c).mpr ⟨cd, hcd, hd⟩
        change c ∈ cs at hm
        rw [he] at hm
        cases hm
      let all ← collectExternal (valid := fun row : ConName × R.ConDecl =>
        ∀ a ∈ row.2.args, ExternalValueType P component true (a.subst ts []))
        (occurs := fun row p => ∃ i a path, row.2.args[i]? = some a ∧
          p.1 = .field row.1 i :: path ∧ ExternalOccurrence P (a.subst ts []) path p.2)
        data.rows (fun (c, cd) hm => do
          have hcd := ((data.mem c cd).mp hm).1
          let fields ← collectExternal (valid := fun i : Fin cd.args.length =>
            ExternalValueType P component true (cd.args[i].subst ts []))
            (occurs := fun i p => ∃ path, p.1 = .field c i.val :: path ∧
              ExternalOccurrence P (cd.args[i].subst ts []) path p.2)
            (List.finRange cd.args.length) (fun i _ => do
              let a := cd.args[i]
              have ha := (Benitoite.Release.Refinement.Ty.SupportList.iff.mp (hq.fields c cd hcd)) a
                (List.getElem_mem _)
              let part ← externalPaths q P hq component true depth (CheckFormation.substTy q ts [] a)
                (CheckFormation.substTy_support ha hs (by simp))
              have he := CheckFormation.substTy_eq (q := q) ha hs (es := []) (by simp)
              return ⟨part.val.map (fun (path, id) => (.field c i.val :: path, id)), by
                refine ⟨he ▸ part.property.1, fun p => ?_⟩
                rw [← he]
                constructor
                · intro h
                  obtain ⟨⟨path, id⟩, hi, rfl⟩ := List.mem_map.mp h
                  exact ⟨path, rfl, (part.property.2 _).mp hi⟩
                · rintro ⟨path, hp, ho⟩
                  apply List.mem_map.mpr
                  exact ⟨(path, p.2), (part.property.2 _).mpr ho, Prod.ext hp.symm rfl⟩⟩)
          return ⟨fields.val, by
            refine ⟨?_, fun p => ?_⟩
            · intro a ha
              obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
              exact he ▸ fields.property.1 ⟨i, hi⟩ (List.mem_finRange _)
            · rw [fields.property.2]
              constructor
              · rintro ⟨i, _, path, hp, ho⟩
                exact ⟨i.val, cd.args[i], path, List.getElem?_eq_getElem i.isLt, hp, ho⟩
              · rintro ⟨i, a, path, hi, hp, ho⟩
                obtain ⟨j, rfl, rfl⟩ := externalFieldIndex hi
                exact ⟨j, List.mem_finRange _, path, hp, ho⟩⟩)
      return ⟨all.val, .data cs data.unique nonempty data.keys data.arity
        (fun c cd hcd hd => all.property.1 (c, cd) ((data.mem _ _).mpr ⟨hcd, hd⟩)),
        fun p => by
          rw [all.property.2]
          constructor
          · rintro ⟨⟨c, cd⟩, hm, i, a, path, hi, he, ho⟩
            obtain ⟨hc, hd⟩ := (data.mem _ _).mp hm
            rw [he]
            exact .field hc hd (data.arity.2 _ _ hc hd) hi ho
          · obtain ⟨path, id⟩ := p
            intro hp
            cases hp with
            | field hc hd _ hi ho =>
              exact ⟨_, (data.mem _ _).mpr ⟨hc, hd⟩, _, _, _, hi, rfl, ho⟩⟩
    | .refined a _, hs => do
      let ps ← externalPaths q P hq component allowUnit depth a hs
      return ⟨ps.val, .refined ps.property.1, fun p =>
        ⟨fun hm => .refined ((ps.property.2 _).mp hm),
          fun hp => by cases hp with | refined ho => exact (ps.property.2 _).mpr ho⟩⟩
    | _, _ => throw "unsupported external ABI type"
termination_by depth a _ => (depth, sizeOf a)

/-- 依存列の位置と値の受渡しの向きから使用の行を作る。 -/
private def externalTel (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program) (hq : q.Sound P)
    (component : ComponentId) (effect : R.Eff) (he : effect.Support (· ∈ q.atoms)) :
    (n : Nat) → (t : R.Tel) → t.Support (· ∈ q.atoms) →
      Except String {us : List ExternalUse // ExternalTelWF P component effect t ∧
        ∀ u, u ∈ us ↔ ExternalUseAt P n t u}
  | _, .done a e, hs => do
    let (paths, _) ← (externalPaths q P hq component true 100 a hs.1).run 100000
    if h : CheckCompare.rawEffEq q.atoms e effect = true then
      return ⟨paths.val.map (fun (path, id) => ⟨.result, path, .own, id⟩),
        .done paths.property.1 ((CheckCompare.rawEffEq_spec hs.2 he).mp h), fun u => by
          constructor
          · intro hm
            obtain ⟨⟨path, id⟩, hp, rfl⟩ := List.mem_map.mp hm
            exact .result ((paths.property.2 _).mp hp)
          · intro hu
            cases hu with
            | @result _ _ _ path id hp =>
              exact List.mem_map.mpr ⟨(path, id), (paths.property.2 _).mpr hp, rfl⟩⟩
    else throw "external signature effect mismatch"
  | n, .param _ a rest, hs => do
    let (paths, _) ← (externalPaths q P hq component false 100 a hs.1).run 100000
    let tail ← externalTel q P hq component effect he (n + 1) rest hs.2
    return ⟨paths.val.map (fun (path, id) => ⟨.argument n, path, .borrow, id⟩) ++ tail.val,
      .param paths.property.1 tail.property.1, fun u => by
        rw [List.mem_append]
        constructor
        · rintro (hm | hm)
          · obtain ⟨⟨path, id⟩, hp, rfl⟩ := List.mem_map.mp hm
            exact .argument ((paths.property.2 _).mp hp)
          · exact .next ((tail.property.2 _).mp hm)
        · intro hu
          cases hu with
          | @argument _ _ _ _ path id hp =>
            exact Or.inl (List.mem_map.mpr ⟨(path, id), (paths.property.2 _).mpr hp, rfl⟩)
          | next hu => exact Or.inr ((tail.property.2 _).mpr hu)⟩

private def requireExternal (p : Prop) [Decidable p] (message : String) : Except String (PLift p) :=
  if h : p then pure ⟨h⟩ else throw message

private theorem externalState_support {atoms : List R.Atom}
    (hmem : Benitoite.Release.Refinement.Atom.nameTop stateEff ∈ atoms) :
    ExternalSignatureLeaves.stateEffect.Support (· ∈ atoms) := by
  refine ⟨?_, trivial⟩
  intro a ha
  change ((fun x : R.Atom => match x with
    | .name l (.fixed (.absolute .top)) => decide (l = stateEff)
    | _ => false) a) = true at ha
  dsimp only at ha
  split at ha
  · rename_i label
    have he : label = stateEff := of_decide_eq_true ha
    subst label
    exact hmem
  · cases ha

private def checkExternalSignature (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program)
    (hq : q.Sound P) (d : ExternalSignature) (hs : d.parameters.Support (· ∈ q.atoms)) :
    Except String (PLift (d.WF P)) := do
  let ts ← requireExternal (d.tparams.isEmpty = true) "external signature must be monomorphic"
  let ks ← requireExternal (d.kinds = []) "external signature must be monomorphic"
  let effect := if d.uses = [] then Benitoite.Release.Refinement.Eff.empty else ExternalSignatureLeaves.stateEffect
  let support : PLift (effect.Support (· ∈ q.atoms)) ← if h : d.uses = [] then
    pure ⟨by simpa only [effect, h, ite_true] using empty_support q.atoms⟩
    else do
      let state ← requireExternal (q.atoms.contains (Benitoite.Release.Refinement.Atom.nameTop stateEff) = true)
        "external State atom is not in the formation atom list"
      pure ⟨by simpa [effect, h] using externalState_support (List.contains_iff_mem.mp state.down)⟩
  let expected ← externalTel q P hq d.component effect support.down 0 d.parameters hs
  let unique ← requireExternal d.uses.Nodup "duplicate external resource use"
  let includes := fun (a b : List ExternalUse) => a.all (fun u => b.any (fun v => decide (u = v)))
  let forward ← requireExternal (includes d.uses expected.val = true) "external resource uses mismatch"
  let backward ← requireExternal (includes expected.val d.uses = true) "external resource uses mismatch"
  have included {a b : List ExternalUse} (h : includes a b = true) (u : ExternalUse) (hu : u ∈ a) : u ∈ b := by
    have found := List.all_eq_true.mp h u hu
    obtain ⟨v, hv, he⟩ := List.any_eq_true.mp found
    exact (of_decide_eq_true he : u = v).symm ▸ hv
  let annotation ← requireExternal (CheckFormation.annotation q P [] [] [] (.dependentFn d.parameters) = true)
    "invalid external signature annotation"
  let kind ← requireExternal (CheckFormation.kindTy q P [] (.dependentFn d.parameters) .value = true)
    "invalid external signature kind"
  let rows ← requireExternal (CheckAdmissible.rowsTelCheck q.atoms 0 d.parameters = true)
    "external signature contains an effect row variable"
  return ⟨{
    monomorphic := List.isEmpty_iff.mp ts.down
    kinds := ks.down
    annotation := CheckFormation.annotation_sound hq (by intro i t ht; cases ht) hs annotation.down
    kinded := CheckFormation.kindTy_sound hq.ctors kind.down
    uses_exact := fun u => (Iff.intro (included forward.down u) (included backward.down u)).trans
      (expected.property.2 u)
    uses_unique := unique.down
    shape := expected.property.1
    sourceTelRows := (CheckAdmissible.rowsTelCheck_spec 0 d.parameters hs).mp rows.down }⟩

private def ExternalRowWF (P : Benitoite.Release.Refinement.Program) :
    R.ExternalKey × R.ExternalDecl → Prop
  | (.type id, .type td) => td.id = id ∧ td.arity = 0
  | (.function f, .function g d) => f = g ∧ d.WF P
  | _ => False

private def checkExternalRow (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program)
    (hq : q.Sound P) : (row : R.ExternalKey × R.ExternalDecl) → ExternalSupport q.atoms row.2 →
      Except String (PLift (ExternalRowWF P row))
  | (.type id, .type td), _ =>
    requireExternal (td.id = id ∧ td.arity = 0) "external type declaration mismatch"
  | (.function f, .function g d), hs => do
    let key ← requireExternal (f = g) "external function declaration mismatch"
    let signature ← checkExternalSignature q P hq d hs
    return ⟨key.down, signature.down⟩
  | _, _ => throw "external declaration kind mismatch"

/-- 外部宣言の有限表を、型付けが実際に読む宣言表に対して検査する。 -/
private def checkExternals (q : CheckFormation.Input) (P : Benitoite.Release.Refinement.Program) (hq : q.Sound P)
    (support : ∀ x ∈ P.externals, ExternalSupport q.atoms x.2) : Except String (PLift P.ExternalWF) := do
  let unique ← requireExternal (P.externals.map Prod.fst).Nodup "duplicate external declaration ID"
  let rec go (rows : List (R.ExternalKey × R.ExternalDecl))
      (hs : ∀ row ∈ rows, ExternalSupport q.atoms row.2) :
      Except String (PLift (∀ row ∈ rows, ExternalRowWF P row)) :=
    match rows with
    | [] => pure ⟨by simp⟩
    | row :: rest => do
      let head ← checkExternalRow q P hq row (hs row List.mem_cons_self)
      let tail ← go rest (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      return ⟨List.forall_mem_cons.mpr ⟨head.down, tail.down⟩⟩
  let checked ← go P.externals support
  return ⟨unique.down, fun key decl h => by
    have hw := checked.down (key, decl) h
    cases key <;> cases decl <;> exact hw⟩

end ExternalFormation

/-! ## 標準の核との結合の証拠

正規名の準備は、交換の標準関数の宣言を保持した核の本体の署名と照合し、利用者の定義の鍵を核の本体の鍵・`%` で
始まる内部名・衝突 18 名の公開名から分ける。外部宣言は、利用者の data と標準の data を含む材料の宣言表の上で一度だけ
検査し（`checkExternals`）、その整形式を結合した核のプログラムへ移す。成功した準備から、結合した核のプログラムでの
宣言表の実現と標準の含有を導く（`prepareCanonical_realizes`、設計書 07-04「Correspondence with 01-12」）。 -/

set_option linter.unusedSimpArgs false in
/-- 保持した核の本体の依存列は、完成した標準表の署名の原子の一覧に支持を持つ。 -/
private theorem standardBody_tel_support (body : Benitoite.Release.Refinement.StandardModel.Body) :
    body.definition.tel.Support (· ∈ Benitoite.Release.Refinement.Surface.StandardSupport.atoms) := by
  cases body
  all_goals (repeat' constructor)
  all_goals (intro a h; cases a <;> simp_all [Benitoite.Release.Refinement.Eff.empty,
    Benitoite.Release.Refinement.Eff.row, Benitoite.Release.Refinement.Eff.single,
    Benitoite.Release.Refinement.Surface.StandardSupport.atoms])

/-- 保持した核の本体は、引数名と引数型の個数が等しい。 -/
private theorem standardBody_names (body : Benitoite.Release.Refinement.StandardModel.Body) :
    body.definition.names.length = body.definition.params.length := by
  cases body <;> rfl

/-- 核の本体の lookup の成功から、依存列の支持と引数名・引数型の個数の一致を得る。外部宣言の表は本体を変えない。 -/
private theorem standard_lookup_shape {externals : List (R.ExternalKey × R.ExternalDecl)} {f : String}
    {d : Benitoite.Release.Refinement.Def}
    (h : (Benitoite.Release.Refinement.StandardModel.program externals).defs f = some d) :
    d.tel.Support (· ∈ Benitoite.Release.Refinement.Surface.StandardSupport.atoms) ∧
      d.names.length = d.params.length := by
  obtain ⟨body, _, _, rfl⟩ := Benitoite.Release.Refinement.StandardModel.lookup_body h
  exact ⟨standardBody_tel_support body, standardBody_names body⟩

/-- 引数名と引数型の個数がそれぞれ等しければ、依存列の等式から名前・引数型・結果・効果の等式を得る。 -/
private theorem signatureTel_inj {r r' : R.Ty} {e e' : R.Eff} (ns : List String) :
    ∀ (ps : List R.Ty) (ns' : List String) (ps' : List R.Ty),
      ns.length = ps.length → ns'.length = ps'.length →
      R.signatureTel ns ps r e = R.signatureTel ns' ps' r' e' → ns = ns' ∧ ps = ps' ∧ r = r' ∧ e = e' := by
  induction ns with
  | nil =>
    intro ps ns' ps' hl hl' h
    cases ps with
    | cons _ _ => simp at hl
    | nil =>
      cases ns' with
      | nil =>
        cases ps' with
        | cons _ _ => simp at hl'
        | nil =>
          simp only [R.signatureTel, Benitoite.Release.Refinement.Tel.done.injEq] at h
          exact ⟨rfl, rfl, h.1, h.2⟩
      | cons _ _ =>
        cases ps' with
        | nil => simp at hl'
        | cons _ _ => simp [R.signatureTel] at h
  | cons n ns ih =>
    intro ps ns' ps' hl hl' h
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      cases ns' with
      | nil =>
        cases ps' with
        | cons _ _ => simp at hl'
        | nil => simp [R.signatureTel] at h
      | cons n' ns' =>
        cases ps' with
        | nil => simp at hl'
        | cons p' ps' =>
          simp only [R.signatureTel, Benitoite.Release.Refinement.Tel.param.injEq] at h
          obtain ⟨hn, hp, rest⟩ := h
          obtain ⟨h1, h2, h3, h4⟩ := ih ps ns' ps' (by simpa using hl) (by simpa using hl') rest
          exact ⟨by rw [hn, h1], by rw [hp, h2], h3, h4⟩

/-- 交換の標準関数の宣言が、同じ鍵の保持した核の本体の署名と全欄で一致する（`Surface.Declarations.Realizes` の
関数の欄と範囲の欄）。 -/
private def StandardAgrees (key : String) (fd : Benitoite.Release.Refinement.Surface.FunDecl) : Prop :=
  ∃ d, (Benitoite.Release.Refinement.StandardModel.program []).defs key = some d ∧
    d.tparams = fd.tparams ∧ d.neffs = fd.neffs ∧ d.names = fd.coreNames ∧ d.params = fd.coreParams ∧
    d.ret = fd.ret ∧ d.eff = fd.eff ∧ d.rkinds = fd.rangeParams

/-- 標準関数の宣言を、同じ鍵の核の本体の署名と照合する。判定は `CompletionAgreement.checkFunction` と同じで、
宣言の引数名と引数型の個数の一致を加える。宣言は形成した原子の一覧に、核の本体は標準表の原子の一覧に支持を持つ。 -/
private def checkStandardFunction (atoms : List R.Atom) (key : String)
    (fd : Benitoite.Release.Refinement.Surface.FunDecl) (hs : SigSupport atoms fd.params fd.ret fd.eff) :
    Except String (PLift (StandardAgrees key fd)) :=
  match found : (Benitoite.Release.Refinement.StandardModel.program []).defs key with
  | none => .error s!"unknown standard function body key: {key}"
  | some standard =>
    match checked : CompletionAgreement.checkFunction
        (atoms ++ Benitoite.Release.Refinement.Surface.StandardSupport.atoms) key fd with
    | .error e => .error e
    | .ok () =>
      if lengths : fd.coreNames.length = fd.coreParams.length then
        .ok ⟨by
          have target := standard_lookup_shape found
          have source : fd.tel.Support (· ∈ atoms ++ Benitoite.Release.Refinement.Surface.StandardSupport.atoms) :=
            Benitoite.Release.Refinement.Tel.support_mono _ (funDecl_support hs).2.2.2
              (fun _ ha => List.mem_append_left _ ha)
          obtain ⟨tparams, neffs, ranges, tel⟩ := CompletionAgreement.checkFunction_sound found source
            (Benitoite.Release.Refinement.Tel.support_mono _ target.1 (fun _ ha => List.mem_append_right _ ha))
            checked
          have same := signatureTel_inj fd.coreNames fd.coreParams standard.names standard.params
            lengths target.2 tel
          exact ⟨standard, found, tparams.symm, neffs.symm, same.1.symm, same.2.1.symm, same.2.2.1.symm,
            same.2.2.2.symm, ranges.symm⟩⟩
      else .error s!"standard function declaration names and parameters differ in number: {key}"

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 保持した本体が、指定した構成子から欄を一つだけ束縛して返すかを検査する。 -/
private def matchesAccessorBody (c : String) (arity field : Nat) :
    Benitoite.Release.Refinement.Comp → Bool
  | .match (.var 0) [.mk [⟨.con ctor fields, [0]⟩] none (.ret (.var 0))] =>
    ctor == c && fields.length == arity && (fields.zipIdx.all fun (p, i) =>
      match p with
      | .var => i == field
      | .wild => i != field
      | _ => false)
  | _ => false

private abbrev TrustedFunction (atoms : List R.Atom) (standardNames : Bool) :=
  {row : String × Benitoite.Release.Refinement.Surface.FunDecl //
    SigSupport atoms row.2.params row.2.ret row.2.eff ∧
    (standardNames = true → StandardAgrees row.1 row.2)}

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 重複する標準取得は、構成子・欄と署名を核の本体と照合し、宣言だけを供給する。保持表にない取得は生成に渡す。 -/
private def splitStandardAccessors (atoms : List R.Atom) (rows : List (String × (String × Nat))) :
    Except String (List (String × (String × Nat)) × List (TrustedFunction atoms true)) := do
  let mut generated := []
  let mut retained := []
  for (key, (c, k)) in rows do
    match (StandardModel.program []).defs key with
    | none => generated := (key, (c, k)) :: generated
    | some body =>
      match hc : (StandardModel.program []).cons c with
      | none => throw s!"standard accessor constructor missing: {key}"
      | some cd =>
        unless k < cd.args.length && matchesAccessorBody c cd.args.length k body.body do
          throw s!"standard accessor binding disagrees with its body: {key}"
        let ctors := fun d => (BuiltinAgreement.dataConstructors StandardModel.constructors d).map Prod.fst
        let fd := accessorDecl c cd k (accessorConstructors ctors cd k)
        let support : SigSupport atoms fd.params fd.ret fd.eff := by
          refine ⟨⟨?_, trivial⟩, ?_, empty_support atoms⟩
          · change Ty.SupportList (· ∈ atoms) ((List.range cd.ntys).map Benitoite.Release.Refinement.Ty.tvar)
            apply Ty.SupportList.iff.mpr
            intro a ha
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
            trivial
          · have hret : (accessorBase cd k).Support (· ∈ atoms) := by
              unfold accessorBase
              rw [Ty.support_shiftV_iff]
              cases field : cd.args[k]? with
              | none => trivial
              | some a =>
                exact (StandardModel.constructor_fields atoms _ (StandardModel.cons_mem hc)
                  a (List.mem_of_getElem? field)).1
            change (accessorRet c cd k (accessorConstructors ctors cd k)).Support (· ∈ atoms)
            unfold accessorRet
            split <;> exact hret
        let checked ← checkStandardFunction atoms key fd support
        retained := ⟨(key, fd), support, fun _ => checked.down⟩ :: retained
  return (generated.reverse, retained.reverse)

#guard
  let owner := "Benitoite.Range.CheckedInteger"
  let key := owner ++ ".minimum"
  match splitStandardAccessors [] [(key, (owner, 1))] with
  | .error e => e == s!"standard accessor binding disagrees with its body: {key}"
  | .ok _ => false

/-- 交換から読む宣言と、取得関数から形成した宣言を、同じ結合の証拠とともに集める。 -/
private def prepareTrustedFunctions (atoms : List R.Atom) (standardNames : Bool)
    (functions : List FunEntry) (accessorDeclarations : List (TrustedFunction atoms true)) :
    Except String (List (TrustedFunction atoms standardNames)) := do
  let trustedFuns ← functions.mapM fun f => do
    let d ← FunEntry.convert atoms f
    let key := if standardNames then f.bodyKey else f.name
    let agreed : PLift (standardNames = true → StandardAgrees key d.val) ←
      if hc : standardNames = true then do
        let checked ← checkStandardFunction atoms key d.val d.property
        pure ⟨fun _ => checked.down⟩
      else pure ⟨fun h => (hc h).elim⟩
    return (⟨(key, d.val), d.property, agreed.down⟩ : TrustedFunction atoms standardNames)
  return trustedFuns ++ accessorDeclarations.map fun row =>
    (⟨row.val, row.property.1, fun _ => row.property.2 rfl⟩ : TrustedFunction atoms standardNames)

/-- 利用者の定義の鍵は、保持した核の本体の鍵でも、`%` で始まる内部名でも、衝突 18 名の公開名でもない
（`StandardModel.Includes` の `extends_.defs`・`internal`・`publicCollisions`）。 -/
private def SeparateKey (key : String) : Prop :=
  ((Benitoite.Release.Refinement.StandardModel.program []).defs key).isNone = true ∧
    key.startsWith "%" = false ∧ key ∉ Benitoite.Release.Refinement.FunctionNames.collisionNames

/-- 脱糖したプログラムの定義の鍵になる、通常の定義・取得関数・判定関数の鍵の一覧。 -/
private def programKeys (m : Materials) : List String :=
  m.defs.map Prod.fst ++ m.accessors.map Prod.fst ++ m.testers.map Prod.fst

private def KeysSeparate (m : Materials) : Prop := ∀ key ∈ programKeys m, SeparateKey key

private instance (m : Materials) : Decidable (KeysSeparate m) := by
  unfold KeysSeparate SeparateKey
  infer_instance

private def overlappingProgramKeys (m : Materials) : List String :=
  (programKeys m).filter fun key =>
    let checked : Decidable (SeparateKey key) := by unfold SeparateKey; infer_instance
    !(@decide _ checked)

/-- 正規名の準備が、結合した核のプログラムのために照合した材料の性質。 -/
private structure LinkEvidence (m : Materials) : Prop where
  trusted : ∀ row ∈ m.trustedFuns, StandardAgrees row.1 row.2
  noTrustedImpls : m.trustedImpls = []
  keys : KeysSeparate m

open Benitoite.Release.Refinement in
/-- 結合で使う構成子と metadata の保存条件。関数と効果の条件は別の形成結果から得る。 -/
private def PreservesStandardData (p : Benitoite.Release.Refinement.Program) : Prop :=
  ∀ externals,
    (∀ c cd, (StandardModel.program externals).cons c = some cd → p.cons c = some cd) ∧
    (∀ c cd, p.cons c = some cd → (StandardModel.program externals).HasData cd.data →
      (StandardModel.program externals).cons c = some cd) ∧
    (∀ d, (StandardModel.program externals).HasData d →
      p.dataInfo d = (StandardModel.program externals).dataInfo d)

open Benitoite.Release.Refinement in
private theorem append_preserves_data (added : List StandardKeyTyping.DataDecl)
    (info : List (Benitoite.Release.DataName × DataVarianceDecl)) (p : Benitoite.Release.Refinement.Program)
    (hc : p.cons = fun c => (StandardModel.constructors ++ added.flatMap StandardKeyTyping.DataDecl.entries).lookup c)
    (hi : p.dataInfo = fun d => (StandardModel.metadata ++ info).lookup d)
    (fresh : ∀ d ∈ added, (StandardModel.metadata.lookup d.name).isNone = true) :
    PreservesStandardData p := by
  intro externals
  refine ⟨?_, ?_, ?_⟩
  · intro c cd old
    change StandardModel.constructors.lookup c = some cd at old
    simp [hc, List.lookup_append, old]
  · intro c cd h owner
    rw [hc] at h
    change (StandardModel.constructors ++ added.flatMap StandardKeyTyping.DataDecl.entries).lookup c = some cd at h
    rw [List.lookup_append] at h
    change StandardModel.constructors.lookup c = some cd
    cases old : StandardModel.constructors.lookup c with
    | some previous => simpa only [old, Option.some_or] using h
    | none =>
      simp only [old, Option.none_or] at h
      obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
      have member : (c, cd) ∈ added.flatMap StandardKeyTyping.DataDecl.entries := by
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨decl, hd, entry⟩ := List.mem_flatMap.mp member
      obtain ⟨_, _, shape⟩ := List.mem_map.mp entry
      cases shape
      have oldMetadata := StandardModel.metadata_of_hasData owner
      have noMetadata := fresh decl hd
      cases key : StandardModel.metadata.lookup decl.name with
      | none => simp [key] at oldMetadata
      | some _ => simp [key] at noMetadata
  · intro d owner
    have h := StandardModel.metadata_of_hasData owner
    change p.dataInfo d = StandardModel.metadata.lookup d
    rw [hi]
    change (StandardModel.metadata ++ info).lookup d = StandardModel.metadata.lookup d
    rw [List.lookup_append]
    cases old : StandardModel.metadata.lookup d with
    | some value => rfl
    | none => simp [old] at h

section
open Benitoite.Release.Refinement.Surface

mutual
  private def formedDictionary (atoms : List R.Atom) (d : Benitoite.Exchange.DictEv) :
      Except String {v : Benitoite.Release.Refinement.Surface.DictEv // CheckArguments.DictSupport atoms v} := do
    match d with
    | .local i => return ⟨.local i, trivial⟩
    | .clause outer arity count i depth => return ⟨.clause ⟨outer, arity, count⟩ i depth, trivial⟩
    | .impl key ts ds =>
      let ts ← FormationTypes.formedTys atoms ts
      let ds ← formedDictionaries atoms ds
      return ⟨.impl key ts.val ds.val, ts.property, ds.property⟩
    | .implRanges key ts ds rs =>
      if rs.isEmpty then throw "implementation dictionary ranges must be nonempty"
      let ts ← FormationTypes.formedTys atoms ts
      let ds ← formedDictionaries atoms ds
      return ⟨.impl key ts.val ds.val rs, ts.property, ds.property⟩
    | .super d cls =>
      let d ← formedDictionary atoms d
      return ⟨.super d.val cls, d.property⟩
  termination_by sizeOf d
  decreasing_by all_goals simp_wf <;> omega

  private def formedDictionaries (atoms : List R.Atom) (ds : List Benitoite.Exchange.DictEv) :
      Except String {vs : List Benitoite.Release.Refinement.Surface.DictEv // CheckArguments.DictsSupport atoms vs} := do
    match ds with
    | [] => return ⟨[], trivial⟩
    | d :: ds =>
      let d ← formedDictionary atoms d
      let ds ← formedDictionaries atoms ds
      return ⟨d.val :: ds.val, d.property, ds.property⟩
  termination_by sizeOf ds
  decreasing_by all_goals simp_wf <;> omega
end

private def formedSupers (canonical : Bool) (atoms : List R.Atom)
    (entries : List (String × Benitoite.Exchange.DictEv)) :
    Except String {xs : List (String × Benitoite.Release.Refinement.Surface.DictEv) //
      canonical = true → ∀ x ∈ xs, CheckArguments.DictSupport atoms x.2} := do
  if hc : canonical = true then
    let rows ← entries.mapM fun (name, ev) => do
      let ev ← formedDictionary atoms ev
      return (⟨(name, ev.val), ev.property⟩ :
        {x : String × Benitoite.Release.Refinement.Surface.DictEv // CheckArguments.DictSupport atoms x.2})
    return ⟨rows.map Subtype.val, fun _ _ hx => mem_val (xs := rows) hx⟩
  else
    let rows ← entries.mapM fun (name, ev) => do return (name, ← ev.toSurface)
    return ⟨rows, fun h => (hc h).elim⟩

private def ImplMaterialSupport (canonical : Bool) (atoms : List R.Atom) (i : ImplMaterial) : Prop :=
  i.signature.target.Support (· ∈ atoms) ∧
    (canonical = true → ∀ row ∈ i.supers, CheckArguments.DictSupport atoms row.2)
end

private def TesterNamesFree (m : Materials) : Prop :=
  ∀ f c, m.program.testers f = some c → m.program.defs f = none ∧ m.program.accessors f = none

open Benitoite.Release.Refinement.Surface in
/-- 判定関数の名前を、同じ材料にある定義名と取得関数名から分離する。 -/
private def checkTesterNames (canonical : Bool) (m : Materials) :
    Except String (PLift (canonical = true → TesterNamesFree m)) := do
  if hc : canonical = true then
    if checked : ∀ row ∈ m.testers,
        (lookup m.defs row.1).isNone = true ∧ (lookup m.accessors row.1).isNone = true then
      return ⟨fun _ f c h => by
        have names := checked (f, c) (CheckTables.lookup_mem h)
        exact ⟨Option.isNone_iff_eq_none.mp names.1, Option.isNone_iff_eq_none.mp names.2⟩⟩
    else throw "tester name overlaps a program definition or accessor"
  else
    return ⟨fun h => (hc h).elim⟩

open Benitoite.Release.Refinement.Surface in
private def checkClassScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m) :
    Except String (PLift (∀ c cd, m.program.classes c = some cd →
      cd.Scoped m.program.declarations.core)) := do
  let q := m.input base
  let valid := fun (cl : ClassMaterial) (sg : R.MethSig) =>
    decide (Benitoite.Release.Refinement.NamesWF sg.names sg.params) &&
      CheckDeclarations.signatureScopedCheck q.formation q.D.core sg.rkinds
        (sg.tparams ++ [⟨{}, cl.argumentKind⟩]) sg.neffs sg.tel
  if checked : ∀ row ∈ m.classes, ∀ method ∈ row.2.methods, valid row.2 method.2 = true then
    return ⟨fun c cd hc name sg hs => by
      change lookup (m.classes.map (fun (key, cl) => (key, cl.decl))) c = some cd at hc
      rw [CheckTables.lookup_map] at hc
      obtain ⟨cl, found, rfl⟩ := Option.map_eq_some_iff.mp hc
      have hm : (name, sg) ∈ cl.methods := CheckTables.lookup_mem hs
      have hcl := CheckTables.lookup_mem found
      have h := Bool.and_eq_true_iff.mp (checked (c, cl) hcl (name, sg) hm)
      exact ⟨of_decide_eq_true h.1, CheckDeclarations.signatureScopedCheck_sound formed
        (signatureTel_support sg.names sg.params sg.ret sg.eff (support.methods (c, cl) hcl _ hm)) h.2⟩⟩
  else throw "invalid class method signature"

open Benitoite.Release.Refinement.Surface in
private def checkConstructorScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m)
    (variance : (m.input base).D.core.VarianceValid) :
    Except String (PLift (∀ c cd, m.program.cons c = some cd →
      m.program.declarations.core.DataArity cd.data cd.ntys ∧ cd.Scoped m.program.declarations.core)) := do
  let q := m.input base
  let valid := fun (cd : R.ConDecl) =>
    decide (CheckFormation.dataArity q.formation q.D.core cd.data = some cd.ntys) &&
      cd.args.all (CheckDeclarations.typeScopedCheck q.formation 0 cd.ntys 0 0)
  if checked : ∀ row ∈ m.cons, valid row.2 = true then
    return ⟨fun c cd hc => by
      have hr := CheckTables.lookup_mem hc
      have h := Bool.and_eq_true_iff.mp (checked (c, cd) hr)
      refine ⟨CheckFormation.dataArity_sound formed.ctors (of_decide_eq_true h.1), ?_⟩
      intro a ha
      have hs := Benitoite.Release.Refinement.Ty.SupportList.iff.mp (support.cons (c, cd) hr) a ha
      have hf := (variance.2 c cd hc).2 a ha
      exact ⟨CheckDeclarations.typeScopedCheck_sound (q := q.formation) hs (List.all_eq_true.mp h.2 a ha),
        hf.1, hf.2.1⟩⟩
  else throw "invalid constructor declaration scope"

open Benitoite.Release.Refinement.Surface in
private def checkOperationScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m)
    (prims : ∀ b s, base.B.sig b = some s → SigSupport base.formation.atoms s.params s.ret s.eff) :
    Except String (PLift (∀ o d, m.program.ops o = some d → d.Scoped m.program.declarations.core)) := do
  let q := m.input base
  let asType := fun ps : List R.Ty => Benitoite.Release.Refinement.Ty.fn [] ps (.base .unit) Benitoite.Release.Refinement.Eff.empty
  let valid := fun (d : R.OpDecl) =>
    decide (Benitoite.Release.Refinement.NamesWF d.names d.params) &&
      decide (∀ p ∈ d.dictParams, p.2 < d.tparams.length) &&
      CheckCompare.rawTyEq q.formation.atoms (asType (d.params.take d.dictParams.length))
        (asType (d.dictParams.map (fun p => .dict p.1 (.tvar p.2)))) &&
      CheckDeclarations.signatureScopedCheck q.formation q.D.core d.rkinds (Benitoite.Release.Refinement.TypeCtx.values d.tparams) 0 d.tel
  if checked : ∀ row ∈ m.ops, valid row.2 = true then
    return ⟨fun o d ho => by
      have hm := CheckTables.lookup_mem ho
      have hs := (support.ops (o, d) hm).1
      have h := checked (o, d) hm
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
      have hd : Benitoite.Release.Refinement.Ty.SupportList (· ∈ q.formation.atoms) (d.dictParams.map (fun p => .dict p.1 (.tvar p.2))) := by
        apply Benitoite.Release.Refinement.Ty.SupportList.iff.mpr
        intro a ha
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
        trivial
      have hp : Benitoite.Release.Refinement.Ty.SupportList (· ∈ q.formation.atoms) (d.params.take d.dictParams.length) :=
        Benitoite.Release.Refinement.Ty.SupportList.iff.mpr fun a ha =>
          Benitoite.Release.Refinement.Ty.SupportList.iff.mp hs.1 a (List.mem_of_mem_take ha)
      have eq := (CheckCompare.rawTyEq_spec
        (a := asType (d.params.take d.dictParams.length))
        (b := asType (d.dictParams.map (fun p => .dict p.1 (.tvar p.2))))
        ⟨hp, trivial, empty_support _⟩ ⟨hd, trivial, empty_support _⟩).mp h.1.2
      exact ⟨h.1.1.1, h.1.1.2, (Benitoite.Release.Refinement.Ty.fn.inj eq).2.1,
        CheckDeclarations.signatureScopedCheck_sound formed ((Materials.headTableSupport support prims).ops o d ho).2.2.2 h.2⟩⟩
  else throw "invalid operation declaration scope"

open Benitoite.Release.Refinement.Surface in
/-- 利用者の関数の名前と署名の依存列の有効範囲を、本体と別に検査する。本体の検査（`CheckDeclarations.checkDef`）も
同じ名前・行・kind・注釈を照合する（設計書 07-04「Correspondence with 01-12」）。 -/
private def checkDefScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m) :
    Except String (PLift (∀ f d, m.program.defs f = some d →
      Benitoite.Release.Refinement.NamesWF d.coreNames d.coreParams ∧
        Benitoite.Release.Refinement.SignatureScopedR m.program.declarations.core d.rangeParams d.tparams d.neffs
          d.toFunDecl.tel)) := do
  let q := m.input base
  let valid := fun (d : Def) =>
    decide (Benitoite.Release.Refinement.NamesWF d.coreNames d.coreParams) &&
      CheckDeclarations.signatureScopedCheck q.formation q.D.core d.rangeParams d.tparams d.neffs d.toFunDecl.tel
  if checked : ∀ row ∈ m.defs, valid row.2 = true then
    return ⟨fun f d hd => by
      change lookup m.defs f = some d at hd
      have hm := CheckTables.lookup_mem hd
      have h := Bool.and_eq_true_iff.mp (checked (f, d) hm)
      exact ⟨of_decide_eq_true h.1, CheckDeclarations.signatureScopedCheck_sound formed
        (funDecl_support (d := d.toFunDecl) (support.defs (f, d) hm)).2.2.2 h.2⟩⟩
  else throw "invalid function declaration scope"

section
open Benitoite.Release.Refinement.Surface

mutual
  /-- 辞書の根拠の四名前空間の上限（`Surface.DictEv.Scoped`、範囲深さ 0）を有限に検査する。 -/
  private def dictScopedCheck (q : CheckFormation.Input) (nt ne nv : Nat) (nr : Nat := 0) :
      Benitoite.Release.Refinement.Surface.DictEv → Bool
    | .impl _ ts ds xs => ts.all (CheckDeclarations.typeScopedCheck q nr nt ne nv) &&
        (dictsScopedCheck q nt ne nv nr ds && CheckBodyScoped.ixs nr xs)
    | .local j => decide (j < nv)
    | .clause s i depth => decide (depth + s.slot i < nv)
    | .super d _ => dictScopedCheck q nt ne nv nr d
  private def dictsScopedCheck (q : CheckFormation.Input) (nt ne nv : Nat) (nr : Nat := 0) :
      List Benitoite.Release.Refinement.Surface.DictEv → Bool
    | [] => true
    | d :: ds => dictScopedCheck q nt ne nv nr d && dictsScopedCheck q nt ne nv nr ds
end

private theorem typesScopedCheck_sound {q : CheckFormation.Input} {nr nt ne nv : Nat} :
    ∀ {ts : List R.Ty}, Benitoite.Release.Refinement.Ty.SupportList (· ∈ q.atoms) ts →
      ts.all (CheckDeclarations.typeScopedCheck q nr nt ne nv) = true →
      Benitoite.Release.Refinement.scopedTypes nr nt ne nv ts
  | [], _, _ => trivial
  | _ :: _, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨CheckDeclarations.typeScopedCheck_sound hs.1 h.1, typesScopedCheck_sound hs.2 h.2⟩

mutual
  private theorem dictScopedCheck_sound {q : CheckFormation.Input} {nt ne nv nr : Nat} :
      ∀ {d : Benitoite.Release.Refinement.Surface.DictEv}, CheckArguments.DictSupport q.atoms d →
        dictScopedCheck q nt ne nv nr d = true → d.Scoped nt ne nv (nr := nr)
    | .impl _ _ ds _, hs, h => by
      simp only [dictScopedCheck, Bool.and_eq_true] at h
      exact ⟨typesScopedCheck_sound hs.1 h.1, dictsScopedCheck_sound (ds := ds) hs.2 h.2.1,
        CheckBodyScoped.ixs_sound h.2.2⟩
    | .local _, _, h => by
      simpa only [dictScopedCheck, decide_eq_true_eq, Benitoite.Release.Refinement.Surface.DictEv.Scoped] using h
    | .clause _ _ _, _, h => by
      simpa only [dictScopedCheck, decide_eq_true_eq, Benitoite.Release.Refinement.Surface.DictEv.Scoped] using h
    | .super d _, hs, h => dictScopedCheck_sound (d := d) hs h
  private theorem dictsScopedCheck_sound {q : CheckFormation.Input} {nt ne nv nr : Nat} :
      ∀ {ds : List Benitoite.Release.Refinement.Surface.DictEv}, CheckArguments.DictsSupport q.atoms ds →
        dictsScopedCheck q nt ne nv nr ds = true → Benitoite.Release.Refinement.Surface.DictEv.ScopedList nt ne nv ds (nr := nr)
    | [], _, _ => trivial
    | d :: ds, hs, h => by
      simp only [dictsScopedCheck, Bool.and_eq_true] at h
      exact ⟨dictScopedCheck_sound (d := d) hs.1 h.1, dictsScopedCheck_sound (ds := ds) hs.2 h.2⟩
end

/-- 実装の宣言の有効範囲（`ImplDecl.Scoped`）のうち、メソッドの本体を除く欄。 -/
private def ImplHeadScoped (D : Declarations) (id : ImplDecl) : Prop :=
  (∀ p ∈ id.dictParams, p.2 < id.tparams.length) ∧
    id.target.SourceScoped id.rparams.length id.tparams.length 0 0 ∧
    Benitoite.Release.Refinement.Ty.AnnotationR D.core id.rparams (Benitoite.Release.Refinement.TypeCtx.values id.tparams) [] id.target ∧
    Benitoite.Release.Refinement.TypeAnnotations D.core (Benitoite.Release.Refinement.TypeCtx.values id.tparams) [] id.dictTys ∧
    (∀ a ∈ id.dictTys, a.HasKind D.core (List.replicate id.tparams.length .value) .value) ∧
    (∀ s u, id.supers s = some u → u.Scoped id.tparams.length 0 id.dictTys.length (nr := id.rparams.length))

/-- 実装の型パラメータ・対象・辞書の型と上位の辞書の有効範囲を、メソッドの本体と別に検査する。実装の検査
（`CheckDeclarations.checkImpl`）も対象の kind・辞書の型の注釈・上位の辞書の型付けを照合する（設計書 07-04「Correspondence with 01-12」）。 -/
private def checkImplScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m)
    (supers : ∀ x ∈ m.impls, ∀ row ∈ x.2.supers, CheckArguments.DictSupport base.formation.atoms row.2) :
    Except String (PLift (∀ i id, m.program.impls i = some id → ImplHeadScoped m.program.declarations id)) := do
  let q := m.input base
  let valid := fun (x : ImplMaterial) =>
    let C := Benitoite.Release.Refinement.TypeCtx.values x.signature.tparams
    decide (∀ p ∈ x.signature.dictParams, p.2 < x.signature.tparams.length) &&
      (CheckDeclarations.typeScopedCheck q.formation x.signature.rparams.length x.signature.tparams.length 0 0 x.signature.target &&
        (CheckOpenFormation.annotation q.formation x.signature.rparams q.D.core C [] [] x.signature.target &&
          (x.signature.dictTys.all (fun a => CheckOpenFormation.annotation q.formation [] q.D.core C [] [] a &&
              CheckFormation.kindTy q.formation q.D.core (List.replicate x.signature.tparams.length .value) a .value) &&
            x.supers.all (fun row =>
              dictScopedCheck q.formation x.signature.tparams.length 0 x.signature.dictTys.length
                x.signature.rparams.length row.2))))
  if checked : ∀ row ∈ m.impls, valid row.2 = true then
    return ⟨fun i id hi => by
      change lookup (m.impls.map (fun (n, x) => (n, x.decl))) i = some id at hi
      rw [CheckTables.lookup_map] at hi
      obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp hi
      have hm := CheckTables.lookup_mem found
      have h := checked (i, x) hm
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have ht : x.signature.target.Support (· ∈ q.formation.atoms) := support.impls (i, x) hm
      have hd : Benitoite.Release.Refinement.Ty.SupportList (· ∈ q.formation.atoms) x.signature.dictTys :=
        dictTys_support _ _
      refine ⟨h.1, CheckDeclarations.typeScopedCheck_sound ht h.2.1,
          CheckOpenFormation.annotation_sound formed (Check.CtxSupport.empty _) ht h.2.2.1, ?_, ?_, ?_⟩
      · intro a ha
        exact Benitoite.Release.Refinement.Ty.annotationR_nil.mp
          (CheckOpenFormation.annotation_sound formed (Check.CtxSupport.empty _)
            (Benitoite.Release.Refinement.Ty.SupportList.iff.mp hd a ha) (h.2.2.2.1 a ha).1)
      · intro a ha
        exact CheckFormation.kindTy_sound formed.ctors (h.2.2.2.1 a ha).2
      · intro s u hs
        have hr := CheckTables.lookup_mem hs
        have hsup : CheckArguments.DictSupport q.formation.atoms u := supers (i, x) hm (s, u) hr
        exact dictScopedCheck_sound (q := q.formation) hsup (h.2.2.2.2 (s, u) hr)⟩
  else throw "invalid implementation declaration scope"
end

private def metadataTypes (info : Benitoite.Release.Refinement.DataVarianceDecl) : List R.Ty :=
  info.requirements ++ info.publicBoundary.map Prod.snd

private def formedMetadata (atoms : List R.Atom) (d : DataEntry) :
    Except String {row : String × Benitoite.Release.Refinement.DataVarianceDecl //
      Benitoite.Release.Refinement.Ty.SupportList (· ∈ atoms) (metadataTypes row.2)} := do
  let requirements ← FormationTypes.formedTys atoms d.requirements
  let boundary ← d.publicBoundary.mapM fun (polarity, a) => do
    let a ← FormationTypes.formedTy atoms a
    return (⟨(polarity, a.val), a.property⟩ :
      {x : Benitoite.Release.Refinement.Polarity × R.Ty // x.2.Support (· ∈ atoms)})
  return ⟨(d.name, ⟨d.ntys, d.variances, requirements.val, boundary.map Subtype.val⟩), by
    apply Benitoite.Release.Refinement.Ty.SupportList.iff.mpr
    intro a ha
    rw [metadataTypes, List.mem_append] at ha
    rcases ha with hr | hb
    · exact Benitoite.Release.Refinement.Ty.SupportList.iff.mp requirements.property a hr
    · simp only [List.map_map, List.mem_map] at hb
      obtain ⟨row, _, rfl⟩ := hb
      exact row.property⟩

open Benitoite.Release.Refinement.Surface in
private def checkMetadataScopes (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : ∀ row ∈ m.dataInfo, Benitoite.Release.Refinement.Ty.SupportList (· ∈ base.formation.atoms) (metadataTypes row.2))
    (valid : (m.input base).D.core.VarianceValid) :
    Except String (PLift m.program.declarations.core.MetadataScoped) := do
  let q := m.input base
  let okField := fun (n : Nat) (a : R.Ty) =>
    CheckDeclarations.typeScopedCheck q.formation 0 n 0 0 a &&
      CheckFormation.annotation q.formation q.D.core (List.replicate n Benitoite.Release.Refinement.TypeCtx.valueParam) [] [] a &&
      CheckFormation.kindTy q.formation q.D.core (List.replicate n .value) a .value
  let ok := fun (info : Benitoite.Release.Refinement.DataVarianceDecl) =>
    (metadataTypes info).all (okField info.arity)
  if checked : ∀ row ∈ m.dataInfo, ok row.2 = true then
    return ⟨fun d info hi => by
      have hm := CheckTables.lookup_mem hi
      refine ⟨(valid.1 d info hi).1, ?_, ?_⟩
      · intro c cd hc hd
        exact ((valid.2 c cd hc).1 info (hd.symm ▸ hi)).symm
      · intro a ha
        have hs := Benitoite.Release.Refinement.Ty.SupportList.iff.mp (support (d, info) hm) a ha
        have hf := List.all_eq_true.mp (checked (d, info) hm) a ha
        simp only [okField, Bool.and_eq_true] at hf
        exact ⟨CheckDeclarations.typeScopedCheck_sound (q := q.formation) hs hf.1.1,
          CheckFormation.annotation_sound formed (Check.CtxSupport.empty _) hs hf.1.2,
          CheckFormation.kindTy_sound formed.ctors hf.2⟩⟩
  else throw "invalid data metadata scope"

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
private theorem generatedDataSupport (atoms : List R.Atom) (cd : R.ConDecl) :
    (Benitoite.Release.Refinement.Ty.data cd.data ((List.range cd.ntys).map Benitoite.Release.Refinement.Ty.tvar)).Support (· ∈ atoms) := by
  apply Benitoite.Release.Refinement.Ty.SupportList.iff.mpr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  trivial

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
private def checkGeneratedSignature (q : CheckFormation.Input) (D : Declarations)
    (hq : q.Sound D.core) (fd : FunDecl)
    (hs : fd.tel.Support (· ∈ q.atoms)) :
    Except String (PLift (SignatureScoped D.core fd.tparams fd.neffs fd.tel)) :=
  if h : CheckDeclarations.signatureScopedCheck q D.core [] fd.tparams fd.neffs fd.tel = true then
    .ok ⟨by
      have ht := CheckDeclarations.signatureScopedCheck_sound hq hs h
      simpa only [SignatureScopedR, SignatureScoped, List.length_nil, Ty.annotationR_nil] using ht⟩
  else .error "invalid generated function signature"

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
private def checkTester (q : CheckFormation.Input) (D : Declarations) (hq : q.Sound D.core)
    (c : String) (cd : R.ConDecl)
    (hs : (testerDecl c cd).tel.Support (· ∈ q.atoms)) :
    Except String (PLift (TesterOk D c cd)) := do
  let a := Benitoite.Release.Refinement.Ty.data cd.data ((List.range cd.ntys).map Benitoite.Release.Refinement.Ty.tvar)
  let pattern : Benitoite.Release.Pat := .con c (List.replicate cd.args.length .wild)
  let signature ← checkGeneratedSignature q D hq (testerDecl c cd) hs
  match hp : CheckPatterns.patTy q D.core pattern a with
  | some [] =>
    return ⟨signature.down.2.2.1, signature.down.2.2.2, signature.down,
      CheckPatterns.patTy_sound hq (generatedDataSupport _ cd) hp⟩
  | _ => throw "invalid tester pattern"

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
private def checkAccessor (q : CheckFormation.Input) (D : Declarations) (hq : q.Sound D.core)
    (c : String) (cd : R.ConDecl) (k : Nat)
    (hs : (accessorDecl c cd k (accessorConstructors D.dataConstructors cd k)).tel.Support (· ∈ q.atoms))
    (hfields : Benitoite.Release.Refinement.Ty.SupportList (· ∈ q.atoms) cd.args) :
    Except String (PLift (AccessorOk D c cd k)) := do
  let cs := accessorConstructors D.dataConstructors cd k
  let fd := accessorDecl c cd k cs
  let a := Benitoite.Release.Refinement.Ty.data cd.data ((List.range cd.ntys).map Benitoite.Release.Refinement.Ty.tvar)
  let pattern := accessorPattern c cd.args.length k
  let signature ← checkGeneratedSignature q D hq fd hs
  match hp : CheckPatterns.patTy q D.core pattern a with
  | some [field] =>
    have ha := generatedDataSupport q.atoms cd
    have hf := (CheckPatterns.patTy_support hq ha hp).1
    have hbase : (accessorBase cd k).Support (· ∈ q.atoms) := by
      unfold accessorBase
      rw [Ty.support_shiftV_iff]
      cases selected : cd.args[k]? with
      | none => trivial
      | some t => exact Benitoite.Release.Refinement.Ty.SupportList.iff.mp hfields t (List.mem_of_getElem? selected)
    have hshift := (Ty.support_shiftV_iff _ field 1 0).2 hf
    let Γ := Ctx.extend [] a
    let facts := pathFacts (some (.var 0)) (matchedTests [accessorAlt c cd k] ++ excludedTests [accessorAlt c cd k])
    let fields := fieldFacts 1 (some (.var 0)) [accessorLink c cd k cs]
    if hw : CheckCompare.normTyEq q.atoms (field.shiftV 1 0) (accessorBase cd k) = true ∧
        Ordinary field ∧ CheckPatterns.exhaustiveWithView D q.ctors Benitoite.Release.closedView a [pattern] = true then
      let observed : PLift (accessorObserved cd k cs = true → k < cd.args.length ∧
          FactsWF D.core fd.tparams Γ facts ∧ FactsWF D.core fd.tparams (bindParams Γ [field.shiftV 1 0]) fields) ←
        if ho : accessorObserved cd k cs = true then
          if hg : k < cd.args.length ∧ CheckPatterns.factsWF q D.core fd.tparams Γ [] facts = true ∧
              CheckPatterns.factsWF q D.core fd.tparams (bindParams Γ [field.shiftV 1 0]) [] fields = true then
            have hΓ := (Check.CtxSupport.empty q.atoms).extend ha
            pure ⟨fun _ => ⟨hg.1, CheckPatterns.factsWF_sound hq hΓ hg.2.1,
              CheckPatterns.factsWF_sound hq (Check.CtxSupport.bind hΓ ⟨hshift, trivial⟩) hg.2.2⟩⟩
          else throw "invalid accessor observations"
        else pure ⟨fun h => (ho h).elim⟩
      return ⟨signature.down.2.2.1, signature.down.2.2.2, signature.down,
        CheckPatterns.accessor_singleCon hq.ctors hw.2.2, field,
        CheckPatterns.patTy_sound hq ha hp, (CheckCompare.normTyEq_spec hshift hbase).mp hw.1, hw.2.1,
        CheckPatterns.exhaustiveWithView_sound hq.ctors hw.2.2, observed.down⟩
    else throw "invalid accessor coverage or field"
  | _ => throw "invalid accessor pattern"

private def checkRows {α : Type} (P : α → Prop) :
    (rows : List α) → (∀ row ∈ rows, Except String (PLift (P row))) →
      Except String (PLift (∀ row ∈ rows, P row))
  | [], _ => pure ⟨by simp⟩
  | row :: rest, check => do
    let head ← check row List.mem_cons_self
    let tail ← checkRows P rest (fun x hx => check x (List.mem_cons_of_mem _ hx))
    return ⟨List.forall_mem_cons.mpr ⟨head.down, tail.down⟩⟩

open Benitoite.Release.Refinement.Surface in
private def checkGeneratedFunctions (m : Materials) (base : Check.Input)
    (formed : (m.input base).formation.Sound (m.input base).D.core)
    (support : MaterialSupport base.formation.atoms m)
    (prims : ∀ b s, base.B.sig b = some s → SigSupport base.formation.atoms s.params s.ret s.eff)
    (testerNames : TesterNamesFree m) :
    Except String (PLift
      (∀ f c k, m.program.accessors f = some (c, k) → m.program.defs f = none →
        ∀ cd, m.program.cons c = some cd → AccessorOk m.program.declarations c cd k) ×
      PLift (∀ f c, m.program.testers f = some c →
        ∀ cd, m.program.cons c = some cd → TesterOk m.program.declarations c cd)) := do
  let q := m.input base
  let accessors ← checkRows (fun (row : String × (String × Nat)) =>
    m.program.accessors row.1 = some row.2 → m.program.defs row.1 = none →
    ∀ cd, m.program.cons row.2.1 = some cd → AccessorOk m.program.declarations row.2.1 cd row.2.2)
    m.accessors fun (f, c, k) _ => do
      match hf : m.program.defs f with
      | some _ => pure ⟨fun _ absent => by rw [hf] at absent; cases absent⟩
      | none =>
        match hc : m.program.cons c with
        | none => pure ⟨fun _ _ _ found => by rw [hc] at found; cases found⟩
        | some cd =>
          let fd := accessorDecl c cd k (accessorConstructors m.program.dataConstructors cd k)
          let checked ← if ha : m.program.accessors f = some (c, k) then do
            have found : m.declarations.funs f = some fd := by
              change (m.program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl f).or
                (lookup m.trustedFuns f) = some fd
              simp only [Program.lookupFun, hf, ha, hc, Option.map_some, Option.some_or, fd]
            let hs := (Materials.headTableSupport support prims).funs f fd found
            let evidence ← checkAccessor q.formation m.program.declarations formed c cd k hs.2.2.2
              (support.cons (c, cd) (CheckTables.lookup_mem hc))
            pure (PLift.up (fun _ : m.program.accessors f = some (c, k) => evidence.down))
          else pure (PLift.up (fun h : m.program.accessors f = some (c, k) => (ha h).elim))
          pure ⟨fun ha _ _ h => by rw [hc] at h; cases h; exact checked.down ha⟩
  let testers ← checkRows (fun (row : String × String) => m.program.testers row.1 = some row.2 →
    ∀ cd, m.program.cons row.2 = some cd → TesterOk m.program.declarations row.2 cd)
    m.testers fun (f, c) _ => do
      if ht : m.program.testers f = some c then
        let fresh := testerNames f c ht
        match hc : m.program.cons c with
        | none => pure ⟨fun _ _ found => by rw [hc] at found; cases found⟩
        | some cd =>
          have found : m.declarations.funs f = some (testerDecl c cd) := by
            change (m.program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl f).or
              (lookup m.trustedFuns f) = some (testerDecl c cd)
            simp only [Program.lookupFun, fresh.1, fresh.2, ht, hc, Option.map_some, Option.some_or]
          let hs := (Materials.headTableSupport support prims).funs f _ found
          let evidence ← checkTester q.formation m.program.declarations formed c cd hs.2.2.2
          pure ⟨fun _ _ h => by rw [hc] at h; cases h; exact evidence.down⟩
      else pure ⟨fun h => (ht h).elim⟩
  return ⟨⟨fun f c k ha => accessors.down (f, c, k) (CheckTables.lookup_mem ha) ha⟩,
    ⟨fun f c ht => testers.down (f, c) (CheckTables.lookup_mem ht) ht⟩⟩

open Benitoite.Release.Refinement.Surface in
/-- 関数と実装のメソッドの本体の有効範囲（`Program.WellFormed` の本体の欄）。 -/
private def BodiesScoped (p : Program) : Prop :=
  (∀ f d, p.defs f = some d →
    d.body.Scoped d.tparams.length d.neffs d.coreParams.length (nr := d.rangeParams.length)) ∧
  ∀ i id, p.impls i = some id → ∀ cd m ms body,
    p.declarations.classes id.cls = some cd → cd.methods m = some ms → id.methods m = some body →
      body.Scoped (ms.tparams.length + id.tparams.length) ms.neffs (id.dictTys.length + ms.params.length)
        (nr := ms.rkinds.length + id.rparams.length)

open Benitoite.Release.Refinement.Surface in
private structure DeclarationFormation (p : Program) : Prop where
  types : p.declarations.core.WellFormed
  /-- 関数の名前と署名の有効範囲。本体の有効範囲は含めない。 -/
  defs : ∀ f d, p.defs f = some d → Benitoite.Release.Refinement.NamesWF d.coreNames d.coreParams ∧
    Benitoite.Release.Refinement.SignatureScopedR p.declarations.core d.rangeParams d.tparams d.neffs d.toFunDecl.tel
  /-- 実装の宣言の有効範囲のうち、メソッドの本体を除く欄。 -/
  impls : ∀ i id, p.impls i = some id → ImplHeadScoped p.declarations id
  accessors : ∀ f c k, p.accessors f = some (c, k) → p.defs f = none → ∀ cd,
    p.cons c = some cd → AccessorOk p.declarations c cd k
  testers : ∀ f c, p.testers f = some c → ∀ cd, p.cons c = some cd → TesterOk p.declarations c cd

open Benitoite.Release.Refinement.Surface in
/-- 述語の解決の前の定義と実装のメソッドの本体の、準備の検査器の表に対する支持。 -/
private def BodiesSupport (x : Parts) : Prop :=
  (∀ e ∈ x.materials.defs, CheckSource.BlockSupport x.base.formation x.base.B e.2.body) ∧
    ∀ i ∈ x.materials.impls, ∀ row ∈ i.2.methods, CheckSource.BlockSupport x.base.formation x.base.B row.2.body

open Benitoite.Release.Refinement.Surface in
/-- 交換した組込みの表の型の制約と署名の許容は、要約の表の骨格だけを読む。資源の印の差し替えはこれを変えない。 -/
private theorem builtinsOf_carriers (b : BuiltinInput) (S : Benitoite.Release.SummaryTable)
    (ms : List (BuiltinEntry × PrimMaterial)) (resource : String → Bool) :
    PredicateProjection.Table.CarrierTable { builtinsOf b S ms with isResource := resource } where
  summaries := ⟨S, rfl⟩
  admits := by
    intro name signature found
    cases selected : primLookup ms name with
    | none => simp [builtinsOf, selected] at found
    | some pm =>
      rcases pm with ⟨p, m⟩
      simp only [builtinsOf, selected, Option.map_some, Option.some.injEq] at found
      subst signature
      exact ⟨fun C carried => Benitoite.Release.admitsB S m.constraints C carried = true, fun _ _ => Iff.rfl⟩

/-- 交換した組込みの表が署名を返す名前は、材料の表の名前の一覧にある。 -/
private theorem builtinsOf_names (b : BuiltinInput) (S : Benitoite.Release.SummaryTable)
    (ms : List (BuiltinEntry × PrimMaterial)) (resource : String → Bool) :
    ∀ name signature,
      ({ builtinsOf b S ms with isResource := resource } : Benitoite.Release.Refinement.Builtins).sig name =
        some signature → name ∈ ms.map (·.1.name) := by
  intro name signature found
  cases selected : primLookup ms name with
  | none => simp [builtinsOf, selected] at found
  | some pm =>
    unfold primLookup at selected
    have same := List.find?_some selected
    simp only [beq_iff_eq] at same
    exact List.mem_map.mpr ⟨pm, List.mem_of_find?_eq_some selected, same⟩
/-- 準備した入力の表の署名は、検査器の表の署名か、原子を持たない内部の述語の行の署名である。 -/
private theorem parts_signatures (x : Parts) :
    ∀ b s, x.prepared.input.B.sig b = some s → x.base.B.sig b = some s ∨
      ∀ rs, (Benitoite.Release.Refinement.Tel.rawMapRanges (Benitoite.Release.Refinement.rangeAt 0 rs) s.tel).Support
        (· ∈ x.prepared.input.formation.atoms) := by
  intro name signature found
  change (match (predicateRows x).lookup name with
    | some row => some row.signature | none => x.base.B.sig name) = some signature at found
  cases selected : (predicateRows x).lookup name with
  | none => exact Or.inl (by simpa only [selected] using found)
  | some row =>
    simp only [selected, Option.some.injEq] at found
    subst signature
    refine Or.inr fun rs => ?_
    exact Benitoite.Release.Refinement.Tel.rawMapRanges_support (p := (· ∈ ([] : List R.Atom)))
      (fun _ absent => by cases absent) _ (Benitoite.Release.Refinement.Surface.CheckPreparation.row_support [] row).2.2.2

open Benitoite.Release.Refinement.Surface in
/-- 述語の解決の前の本体の支持は、解決した本体の、準備した入力に対する支持へ移る。 -/
private theorem parts_resolved_support (x : Parts) {body : Benitoite.Release.Refinement.Surface.Block}
    (h : CheckSource.BlockSupport x.base.formation x.base.B body) :
    Check.BlockSupport x.prepared.input
      (PredicateProjectionCalls.resolveBlock (predicateRows x) x.materials.program body) := by
  have moved : CheckSource.BlockSupport x.prepared.input.formation x.prepared.input.B body :=
    CheckSource.blockSupport_transport (q₁ := x.base.formation) (B₁ := x.base.B)
      (q₂ := x.prepared.input.formation) (B₂ := x.prepared.input.B)
      (parts_prepared_atoms x).symm (parts_signatures x) body h
  exact PredicateProjectionCalls.resolveBlock_support x.sound.tables body moved

open Benitoite.Release.Refinement.Surface in
/-- 述語を解決した後の関数と実装のメソッドの本体の有効範囲を検査する（`CheckBodyScoped`）。本体の支持は準備の
形成から得る（`parts_resolved_support`）。 -/
private def checkBodyScopes (x : Parts) (hb : BodiesSupport x) :
    Except String (PLift (BodiesScoped x.prepared.materials.program)) := do
  let q := x.prepared.input.formation
  let resolve := PredicateProjectionCalls.resolveBlock (predicateRows x) x.materials.program
  let defsOk : PLift (∀ f d, x.prepared.materials.program.defs f = some d →
      d.body.Scoped d.tparams.length d.neffs d.coreParams.length (nr := d.rangeParams.length)) ←
    if h : x.materials.defs.all (fun e => CheckBodyScoped.block q e.2.rangeParams.length e.2.tparams.length
        e.2.neffs e.2.coreParams.length (resolve e.2.body)) = true then
      pure ⟨fun f d hf => by
        change lookup (x.materials.defs.map (fun (key, defn) =>
          (key, {defn with body := resolve defn.body}))) f = some d at hf
        have mapped := CheckTables.lookup_map (fun defn : Def => {defn with body := resolve defn.body})
          x.materials.defs f
        rw [mapped] at hf
        obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp hf
        have mem := CheckTables.lookup_mem found
        exact CheckBodyScoped.block_sound (parts_resolved_support x (hb.1 _ mem)) (List.all_eq_true.mp h _ mem)⟩
    else throw "invalid function body scope"
  let implsOk : PLift (∀ i id, x.prepared.materials.program.impls i = some id → ∀ cd m ms body,
      x.prepared.materials.program.declarations.classes id.cls = some cd → cd.methods m = some ms →
        id.methods m = some body →
          body.Scoped (ms.tparams.length + id.tparams.length) ms.neffs (id.dictTys.length + ms.params.length)
            (nr := ms.rkinds.length + id.rparams.length)) ←
    if h : x.materials.impls.all (fun e => e.2.methods.all fun row =>
        match x.prepared.materials.program.declarations.classes e.2.signature.cls with
        | none => true
        | some cd => match cd.methods row.1 with
          | none => true
          | some ms => CheckBodyScoped.block q (ms.rkinds.length + e.2.signature.rparams.length)
              (ms.tparams.length + e.2.signature.tparams.length)
              ms.neffs (e.2.signature.dictTys.length + ms.params.length) (resolve row.2.body)) = true then
      pure ⟨fun i id hi cd m ms body hc hm hbody => by
        obtain ⟨original, found, rfl⟩ := parts_impl_lookup x hi
        have memImpl := CheckTables.lookup_mem found
        have mem := CheckTables.lookup_mem hbody
        simp only [resolveImpl, List.map_map, List.mem_map, Function.comp_def] at mem
        obtain ⟨row, hrow, same⟩ := mem
        cases same
        have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ memImpl) row hrow
        have hc' : x.prepared.materials.program.declarations.classes original.signature.cls = some cd := hc
        simp only [hc', hm] at ok
        exact CheckBodyScoped.block_sound (parts_resolved_support x (hb.2 _ memImpl row hrow)) ok⟩
    else throw "invalid implementation body scope"
  return ⟨⟨defsOk.down, implsOk.down⟩⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 完成表の仮定側と生成行を含む全署名について、同じ準備済みの宣言表で形成を検査する。 -/
private def checkPrimitiveScopes (x : Parts)
    (baseDomain : ∀ name s, x.base.B.sig name = some s → name ∈ x.builtinNames) :
    Except String (PLift (∀ name s, x.prepared.input.B.sig name = some s →
      s.Scoped x.prepared.input.D.core)) := do
  let q := x.prepared.input
  let check := fun name => match q.B.sig name with
    | some s => CheckOpenFormation.primScopedCheck q.formation q.D.core s
    | none => false
  let names := x.prepared.builtinNames
  if all : names.all check = true then
    return ⟨fun name s found => by
      have domain : name ∈ names := by
        change name ∈ x.builtinNames ++ (predicateRows x).map Prod.fst
        change (Check.predicateOverlay x.base.B (predicateRows x)).sig name = some s at found
        rw [PredicateProjection.Table.overlay_lookup] at found
        cases key : PredicateProjection.Table.lookup (predicateRows x) name with
        | some row =>
          exact List.mem_append_right _ (List.mem_map.mpr ⟨(name, row), ScopeSignatures.lookup_mem key, rfl⟩)
        | none =>
          rw [key] at found
          exact List.mem_append_left _ (baseDomain name s found)
      have passed := List.all_eq_true.mp all name domain
      have formed := x.sound
      have fs := formed.tables.prims name s found
      have selected : q.B.sig name = some s := found
      exact CheckOpenFormation.primScopedCheck_sound formed.formation fs.1 fs.2.1 fs.2.2.2
        (by simpa only [check, selected] using passed)⟩
  else throw s!"unformed builtin signature: {repr (names.filter fun name => !(check name))}"

open Benitoite.Release.Refinement in
private def checkAssumedSignatures (S : Benitoite.Release.SummaryTable)
    (b : BuiltinInput) (ms : List (BuiltinEntry × PrimMaterial))
    (B : Builtins) (atoms : List Benitoite.Release.Refinement.Atom)
    (support : ∀ name s, B.sig name = some s → s.eff.Support (· ∈ atoms))
    (source : ∀ name ∈ StandardModel.nameLists.assumed, B.sig name = (builtinsOf b S ms).sig name) :
    Except String (PLift (∀ name ∈ StandardModel.nameLists.assumed, ∀ s, B.sig name = some s →
      CompletionAgreement.AssumedRowShape B name s ∧ StandardModel.AdmitsSatWith S s)) := do
  let names := StandardModel.nameLists.assumed
  have check (name : String) (member : name ∈ names) :
      Except String (PLift (∀ s, B.sig name = some s →
        CompletionAgreement.AssumedRowShape B name s ∧ StandardModel.AdmitsSatWith S s)) := do
    match found : B.sig name with
    | none => throw s!"missing catalog signature: {name}"
    | some s =>
      let shape ← CompletionAgreement.checkAssumedRowShape B atoms name s (support name s found)
      have raw : (builtinsOf b S ms).sig name = some s := (source name member).symm.trans found
      match selected : primLookup ms name with
      | none => throw s!"missing catalog material: {name}"
      | some (entry, m) =>
        if arity : m.constraints.length = m.tparamKinds.length then
          if ordered : m.constraints.all (fun c => !c.ordered) = true then
            have same : primSignature S entry m = s := by
              simpa only [builtinsOf, selected, Option.map_some, Option.some.injEq] using raw
            have noOrder : ∀ c ∈ m.constraints, c.ordered = false := by
              intro c member
              have yes := List.all_eq_true.mp ordered c member
              cases eq : c.ordered <;> simp [eq] at yes ⊢
            have form := CompletionAgreement.catalogAdmits_form S entry m arity noOrder
            return ⟨fun t ht => Option.some.inj (found.symm.trans ht) ▸ ⟨shape.down, same ▸ form⟩⟩
          else throw s!"unexpected ordered condition in an assumed signature: {name}"
        else throw s!"assumed signature has wrong type parameter count: {name}"
  let rec checked : (keys : List String) → (∀ n ∈ keys, n ∈ names) →
      Except String (PLift (∀ name ∈ keys, ∀ s, B.sig name = some s →
        CompletionAgreement.AssumedRowShape B name s ∧ StandardModel.AdmitsSatWith S s))
    | [], _ => pure ⟨fun _ h => (List.not_mem_nil h).elim⟩
    | name :: rest, subset => do
      let row ← check name (subset name List.mem_cons_self)
      let remaining ← checked rest (fun n hn => subset n (List.mem_cons_of_mem _ hn))
      return ⟨fun n hn => by
        rcases List.mem_cons.mp hn with rfl | mem
        · exact row.down
        · exact remaining.down n mem⟩
  checked names (fun _ h => h)

open Benitoite.Release.Refinement.Surface in
private structure CheckedParts (standardNames : Bool) where
  val : Parts
  data : Benitoite.Release.Refinement.StandardModel.DataTable val.prepared.input.D.core
  sat : val.prepared.input.B.sat = data.sat
  standard : standardNames = true →
    (∃ added, data.declarations = Benitoite.Release.Refinement.StandardModel.declarations ++ added) ∧
      PreservesStandardData val.prepared.input.D.core
  supers : standardNames = true →
    ∀ i id, val.prepared.materials.program.impls i = some id →
      ∀ s ev, id.supers s = some ev → CheckArguments.DictSupport val.prepared.input.formation.atoms ev
  testerNames : standardNames = true → TesterNamesFree val.prepared.materials
  formation : standardNames = true → DeclarationFormation val.prepared.materials.program
  sourceFormation : standardNames = true → DeclarationFormation val.materials.program
  /-- 正規名の入口では、述語の解決の前の定義と実装のメソッドの本体が、検査器の表に対する支持を持つ。 -/
  bodies : standardNames = true → BodiesSupport val
  /-- 正規名の入口では、標準関数の宣言・利用者の定義の鍵を、保持した核との結合のために照合した。 -/
  linking : standardNames = true → LinkEvidence val.materials
  values : ∀ P, Benitoite.Release.Refinement.Builtins.ValueAssumptions P val.prepared.input.B
  assumed : CompletionAgreement.StaticAssumed
  catalog : assumed.Catalog
  static : standardNames = true → val.base.B.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] data)
  effectKinds : standardNames = true → ∀ rows,
    val.base.B.effKind = (CompletionAgreement.staticBuiltins assumed rows data).effKind
  /-- 検査器の表が署名を返す名前は、生成名が避ける名前の一覧（`builtinNames`）にある。 -/
  domain : ∀ name signature, val.base.B.sig name = some signature → name ∈ val.builtinNames
  /-- 正規名の入口では、述語の解決の後の関数と実装のメソッドの本体が有効範囲を満たす。 -/
  bodyScopes : standardNames = true → BodiesScoped val.prepared.materials.program
  primScopes : standardNames = true → ∀ name s, val.prepared.input.B.sig name = some s →
    s.Scoped val.prepared.input.D.core
  assumedRows : standardNames = true → ∀ name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed,
    ∀ s, val.base.B.sig name = some s → CompletionAgreement.AssumedRowShape val.base.B name s ∧
      Benitoite.Release.Refinement.StandardModel.AdmitsSatWith (Benitoite.Release.dataSummaries
        (data.declarations.map Benitoite.Release.Refinement.StandardKeyTyping.DataDecl.summaryInput)) s
  resourceQueries : standardNames = true → CompletionAgreement.ResourceQueryShapes val.prepared.input.B.sig
  /-- 正規名の入口では、演算子の表と述語の上書きの前の組込みの表は、本体の写しの演算子の対応を満たす。 -/
  ops : standardNames = true → ReflectOpTableAgree val.base.opPrim val.table
  /-- 正規名の入口では、演算子の表が写しの扱う演算子に選ぶ組込みの全ての署名は、結果の型の形の判定を通る。 -/
  opsRet : standardNames = true → ReflectOpRetAgree val.base.opPrim val.table
  /-- 正規名の入口では、演算子の表が加算に選ぶ組込みの署名は、文字列の連結の対応を満たす。 -/
  opsStrAdd : standardNames = true → ReflectStrAddAgree val.base.opPrim val.table

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備で本体を形成する文脈。検査器の表の原子の一覧と署名を読む。 -/
private def bodyContextOf (base : Check.Input)
    (h : ∀ name sig, base.B.sig name = some sig → sig.tel.Support (· ∈ base.formation.atoms)) :
    BodyFormation.Context :=
  ⟨base.formation, base.B, h⟩

/-- 準備が材料を作る前に施す写し。入力・組み込みの表・標準の束縛・演算子の列を標準表の名前へ写し（`canonicalDocuments`）、
`standardNames` が真なら標準の実装の閉包を求め（偽なら空）、写した入力の型クラスを閉包の実装で補う。
`prepareCheckedParts` と `canonicalInput` はこの同じ関数を使う。 -/
private def canonicalSource (standardNames : Bool) (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) :
    Except String (Input × BuiltinInput × StdlibInput × List OperatorEntry × List (String × String) ×
      List StandardImpl) := do
  let (inputC, bC, sC, operatorsC, resources) ← canonicalDocuments input b s operators
  let legacy := sC.impls.filter fun i => standardImpls.any (·.key == i.bodyKeys.implementation)
  let linkedImpls ← if standardNames then standardImplClosure legacy else pure []
  let inputC ← completeStandardClasses inputC legacy linkedImpls
  validateJoinGuides inputC
  return (inputC, bC, sC, operatorsC, resources, linkedImpls)

private def isCoreBinding (f : FunEntry) : Bool :=
  (Benitoite.Release.Refinement.StandardStatic.coreFunctions.lookup f.bodyKey).isSome

/-- 束の関数の束縛は、取り込む本体の見出しと辞書の列を照合する。核の関数の束縛は後で核の署名と照合する。 -/
private def checkBundleFunction (definitions : List Definition) (f : FunEntry) : Except String Unit := do
  let some row := definitions.find? (·.name == f.bodyKey)
    | throw s!"unknown standard function body key: {f.bodyKey}"
  let .inScope body _ := row.scope | throw s!"standard function has no surface body: {f.bodyKey}"
  unless body.header == f.header && body.dictParams == f.dictParams do
    throw s!"standard function signature disagrees with its body: {f.bodyKey}"

/-- 交換の束縛は正規名に写した後、同じ署名の被検査の本体に置く。核の依存にだけ信頼する宣言を使う。 -/
private def addBundledBodies (input : Input) (s : StdlibInput) (legacy : List StandardImpl) :
    Except String (Input × StdlibInput × List String) := do
  let newFunctions := s.functions.filter (!isCoreBinding ·)
  let legacyKeys := legacy.map (·.key)
  let newImpls := s.impls.filter fun i => !legacyKeys.contains i.bodyKeys.implementation
  if newFunctions.isEmpty && newImpls.isEmpty then return (input, s, [])
  let chosen ← StandardBodies.select (newFunctions.map (·.bodyKey))
    (newImpls.map (·.bodyKeys.implementation)) legacyKeys
  let keys := chosen.definitions.map (·.name)
  let bindings := newFunctions.map (·.name)
  for d in input.definitions do
    if keys.contains d.name then throw s!"input declaration overlaps standard body: {d.name}"
    match d.scope with
    | .inScope source _ =>
      match source.implementation with
      | some owner =>
        if chosen.impls.any (·.name == owner) then
          throw s!"standard implementation overlaps a program body: {owner}"
      | none =>
        let name ← functionKey d.name
        if bindings.contains name then throw s!"standard function binding overlaps a program definition: {name}"
    | .accessor name _ _ _ _ =>
      if bindings.contains name then throw s!"standard function binding overlaps a program definition: {name}"
    | .outOfScope _ => pure ()
  for row in input.testers do
    if bindings.contains row.function then
      throw s!"standard function binding overlaps a program definition: {row.function}"
  for f in newFunctions do checkBundleFunction chosen.definitions f
  let mut impls := input.impls
  for row in chosen.impls do
    let bound := newImpls.any (·.bodyKeys.implementation == row.name)
    match input.impls.find? (·.name == row.name) with
    | some actual =>
      unless bound && toJson actual == toJson row do
        throw s!"standard implementation signature mismatch: {row.name}"
    | none =>
      if bound then throw s!"missing standard implementation binding after transport: {row.name}"
      impls := impls ++ [row]
  let mut classes := input.classes
  for row in chosen.classes do
    match classes.find? (·.name == row.name) with
    | some actual =>
      unless toJson actual == toJson row do throw s!"standard class signature mismatch: {row.name}"
    | none => classes := classes ++ [row]
  let mut functions := s.functions.filter isCoreBinding
  for (name, body) in chosen.core do
    if let some old := functions.find? (·.bodyKey == name) then
      unless old.header == body.header && old.dictParams == body.dictParams do
        throw s!"standard function signature disagrees with its body: {name}"
    else functions := functions ++ [⟨name, name, body.header, body.dictParams⟩]
  let generated ← standardAccessors (chosen.accessors.map Prod.fst)
  unless generated == chosen.accessors do throw "standard accessor field disagrees with the bundle"
  let records := input.records ++ chosen.records
  unless (records.map (·.constructor)).eraseDups.length == records.length do
    throw "duplicate record declaration when importing standard bodies"
  let combined : Input := {input with
    impls, classes, definitions := input.definitions ++ chosen.definitions
    records}
  let combined ← StandardProofs.attach combined (keys.map fun key => (key, key))
  validateJoinGuides combined
  return (combined,
    { s with functions, accessorKeys := (s.accessorKeys ++ generated.map Prod.fst).eraseDups }, keys)

/-- 正規名の準備（`prepareCanonical`）が材料を読む入力。準備と同じ `canonicalSource` で標準表の名前へ写した入力であり、
標準表に載る data の構成子は標準の名前に変わる。準備の前の検査（識別と束縛の検査）は行わない。 -/
def canonicalInput (input : Input) (b : BuiltinInput) (s : StdlibInput) (operators : List OperatorEntry) :
    Except String Input :=
  (·.1) <$> canonicalSource true input b s operators

/-- 検査器の静的な組込みは、準備する入力の参照範囲にかかわらず、カタログから形成する。 -/
private def withStandardCatalog (b : BuiltinInput) (catalogText : String) : Except String BuiltinInput := do
  let catalog ← Json.parse catalogText
  let prims ← catalog.getObjValAs? (List BuiltinEntry) "primitives"
  let outside ← catalog.getObjValAs? (List String) "outside"
  let admitsR ← standardRangeRules prims (← catalog.getObjValAs? (List AdmitsEntry) "admitsR")
  let included := prims.filter fun row => !outside.contains row.name
  for row in included do
    unless row.unconvertibleTypes.isEmpty && row.classConstraints.isEmpty do
      throw s!"unsupported catalog primitive signature: {row.name}"
  let keys := included.map (·.name)
  let full : BuiltinInput := { b with
    prims := included
    effects := ← catalog.getObjValAs? (List EffectEntry) "effects"
    statePure := ← catalog.getObjValAs? (List String) "statePure"
    effKinds := ← catalog.getObjValAs? (List KindEntry) "effKinds"
    valKinds := ← catalog.getObjValAs? (List KindEntry) "valKinds"
    valContents := ← catalog.getObjValAs? (List ContentEntry) "valContents"
    admitsR := admitsR.filter fun row => keys.contains row.name }
  let formed : BuiltinInput ← fromJson? (CanonicalNames.json {} (toJson full))
  let names := formed.prims.map (·.name)
  unless names.eraseDups == names do throw "duplicate canonical catalog primitive"
  return formed

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備が照合する標準関数の宣言。準備と同じ写し（`canonicalSource`）と同じ原子の一覧で、標準の束縛の各行を
`FunEntry.convert` で形成し、核の鍵と組にして、形成に使った原子の一覧とともに返す。照合の差を行ごとに調べる診断に
使い、判定には使わない。 -/
def canonicalStandardFunctions (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) :
    Except String (List Benitoite.Release.Refinement.Atom ×
      List (String × Benitoite.Release.Refinement.Surface.FunDecl)) := do
  let (inputC, bC, sC, operatorsC, _, linkedImpls) ← canonicalSource true input b s operators
  let bc := completeImplPrimitives bC linkedImpls
  let checkerB ← withStandardCatalog bc V19.standardCatalogText
  let stdAtoms := StandardSupport.atoms.map fromAtom
  let inputAtoms ← canonicalAtomsFor inputC (atomsFor inputC checkerB sC operatorsC ++ stdAtoms) linkedImpls
  let atomsR := (inputAtoms ++ stdAtoms).filterMap Atom.toRelease
  return (atomsR, ← sC.functions.mapM fun f => do return (f.bodyKey, (← FunEntry.convert atomsR f).val))

open Benitoite.Release.Refinement in
/-- 整数演算の精密な内部行は、採取した宣言と区別して同じ合成署名から加える。 -/
private def internalArithmetic : List (String × StandardOperatorPrecision.Entry) :=
  (StandardOperatorPrecision.entries.filter fun
    | .order .. => false
    | .add _ | .subtract _ | .negate _ => true
    | .widen _ => false).map fun row => (row.name, row)

/-- 実入口では、標準表が既に持つ整数演算の署名から結果の関係を得る。
交換に載せる演算子の名前と、通常の行を照合するための名前は元のまま保つ。 -/
def checkedOperators (entries : List OperatorEntry) : List OperatorEntry :=
  entries.map fun entry =>
    match internalArithmetic.find? (fun (_, precise) => precise.original == entry.name) with
    | some (name, _) => { entry with name }
    | none => entry

open Benitoite.Release.Refinement in
/-- 閉包で使う精密な演算子は、通常の組込みの宣言と合成表の結果型から照合用の行を作る。 -/
private def bundledPrimitive (table : BuiltinInput) (atoms : Eff)
    (name : String) : Except String BuiltinEntry := do
  if let some row := table.prims.find? (·.name == name) then return row
  let some entry := internalArithmetic.lookup name
    | throw s!"missing catalog signature for a bundled body: {name}"
  let some ordinary := table.prims.find? (·.name == entry.original)
    | throw s!"missing catalog signature for the base of a bundled operator: {entry.original}"
  return {ordinary with name, ret := ← fromTy atoms entry.signature.ret}

open Benitoite.Release.Refinement.Surface in
private structure CheckerBuiltins (standardNames : Bool) (checkerB : BuiltinInput)
    (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial))
    (atoms : List Benitoite.Release.Refinement.Atom) where
  table : Benitoite.Release.Refinement.Builtins
  assumed : CompletionAgreement.StaticAssumed
  catalog : assumed.Catalog
  builtinNames : List String
  rangeAdmission : Check.RangeAdmission table
  rangeDec : CheckArguments.RangeAdmitsDec
  ranges : CheckArguments.RangeAdmitsSound table rangeDec
  admission : CheckArguments.AdmitsDec
  admits : CheckArguments.AdmitsSound atoms table admission
  sat : table.sat = Benitoite.Release.Refinement.ModelConstraints.sat S
  satSound : CheckArguments.SatSound table (satDecOf S)
  signatureSource : ∀ name signature, table.sig name = some signature →
    (builtinsOf checkerB S ms).sig name = some signature ∨
    ∃ row, standardNames = true ∧ name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.composed ∧
      Benitoite.Release.Refinement.StandardModel.primitive name = some row ∧
      signature = row.signatureWith (Benitoite.Release.Refinement.ModelConstraints.sat S)
  domain : ∀ name sig, table.sig name = some sig → name ∈ builtinNames
  static : standardNames = true → ∀ {P : Benitoite.Release.Refinement.Program}
    (T : Benitoite.Release.Refinement.StandardModel.DataTable P),
    Benitoite.Release.Refinement.ModelConstraints.sat S = T.sat →
      table.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] T)
  effectKinds : standardNames = true → ∀ {P : Benitoite.Release.Refinement.Program}
    (T : Benitoite.Release.Refinement.StandardModel.DataTable P) rows,
    table.effKind = (CompletionAgreement.staticBuiltins assumed rows T).effKind

open Benitoite.Release.Refinement.Surface in
private def checkerBuiltins (standardNames : Bool) (checkerB : BuiltinInput)
    (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial))
    (atomsR : List Benitoite.Release.Refinement.Atom) : CheckerBuiltins standardNames checkerB S ms atomsR := by
  let rawTable := builtinsOf checkerB S ms
  let model := Benitoite.Release.Refinement.StandardModel.nameLists
  let builtinNames := if standardNames then model.composed ++ model.assumed else ms.map (·.1.name)
  let assumed := CompletionAgreement.catalogAssumed rawTable
  let table := if standardNames then CompletionAgreement.catalogBuiltins S rawTable else rawTable
  have tableSat : table.sat = Benitoite.Release.Refinement.ModelConstraints.sat S := by
    by_cases standard : standardNames = true
    · rw [show table = _ from ite_eq_left standard]
      rfl
    · rw [show table = _ from ite_eq_right standard]
      rfl
  have tableSatSound : CheckArguments.SatSound table (satDecOf S) := by
    rw [CheckArguments.SatSound, tableSat]
    exact fun _ _ _ h => h
  have signatureSource : ∀ name signature, table.sig name = some signature →
      rawTable.sig name = some signature ∨
        ∃ row, standardNames = true ∧ name ∈ model.composed ∧ Benitoite.Release.Refinement.StandardModel.primitive name = some row ∧
          signature = row.signatureWith (Benitoite.Release.Refinement.ModelConstraints.sat S) := by
    intro name signature found
    by_cases standard : standardNames = true
    · simp only [table, standard, ite_true, CompletionAgreement.catalogBuiltins] at found
      split at found
      next composed =>
        obtain ⟨row, selected, rfl⟩ := Option.map_eq_some_iff.mp found
        exact .inr ⟨row, standard, composed, selected, rfl⟩
      next _ =>
        split at found
        next assumedName =>
          have member : name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed := assumedName
          change (if name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed then rawTable.sig name
              else none) = some signature at found
          rw [ite_eq_left member] at found
          exact .inl found
        next => cases found
    · exact .inl (by simpa only [table, ite_eq_right standard] using found)
  let oldRanges := openRangeAdmissionOf checkerB S ms
  let rangeAdmission : Check.RangeAdmission table := {
    check := if standardNames then CheckOpenArguments.standardRanges else oldRanges.check
    sound := by
      intro ks name sig args kinds accepted
      by_cases standard : standardNames = true
      · have sound := RangeStandard.ranges_of_check (P := Benitoite.Release.Refinement.StandardModel.program []) kinds
          (CheckOpenArguments.standardRanges_sound (by simpa only [standard, ite_true] using accepted))
        simp only [table, standard, ite_true]
        intro σ
        have range := sound σ
        exact ⟨range.1, range.2.1, range.2.2.1, range.2.2.2⟩
      · simpa only [table, ite_eq_right standard] using
          oldRanges.sound kinds (by simpa only [ite_eq_right standard] using accepted)
    sat := ⟨S, tableSat⟩
    primitive := by
      intro name signature found C ts rs h
      rcases signatureSource name signature found with old | ⟨row, _, _, _, rfl⟩
      · exact oldRanges.primitive old C ts rs h
      · exact PredicateRangeLeaves.standard_admits_instR S row h rs }
  let rangeDec := if standardNames then CompletionAgreement.standardRangeAdmits else admitsRDecOf checkerB
  have range_sound : CheckArguments.RangeAdmitsSound table rangeDec := by
    intro name args accepted
    by_cases standard : standardNames = true
    · simp only [table, rangeDec, standard, ite_true] at accepted ⊢
      exact CompletionAgreement.standardRangeAdmits_sound accepted
    · simpa only [table, ite_eq_right standard] using admitsRDecOf_sound checkerB S ms name args
        (by simpa only [rangeDec, ite_eq_right standard] using accepted)
  let admission : CheckArguments.AdmitsDec := fun name C ts =>
    if standardNames && model.composed.contains name then
      match Benitoite.Release.Refinement.StandardModel.primitive name with
      | some row => CompletionAgreement.composedAdmits atomsR S row C ts
      | none => false
    else admitsDecOf S ms name C ts
  have admission_sound : CheckArguments.AdmitsSound atomsR table admission := by
    intro name signature C ts found support accepted
    by_cases selected : (standardNames && model.composed.contains name) = true
    · have ⟨standard, composed⟩ := Bool.and_eq_true_iff.mp selected
      have member : name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.composed :=
        List.contains_iff_mem.mp composed
      simp only [table, standard, ite_true, CompletionAgreement.catalogBuiltins] at found
      rw [ite_eq_left member] at found
      obtain ⟨row, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
      exact (CompletionAgreement.composedAdmits_spec S row C support).mp
        (by simpa only [admission, selected, ite_true, lookup] using accepted)
    · rcases signatureSource name signature found with old | ⟨row, standard, composed, _, _⟩
      · exact admitsDecOf_sound checkerB S ms name signature C ts old
          (by simpa only [admission, ite_eq_right selected] using accepted)
      · exact (selected (Bool.and_eq_true_iff.mpr ⟨standard, List.contains_iff_mem.mpr composed⟩)).elim
  have domain : ∀ name sig, table.sig name = some sig → name ∈ builtinNames := by
    intro name sig found
    by_cases standard : standardNames = true
    · simp only [table, builtinNames, standard, ite_true, CompletionAgreement.catalogBuiltins, List.mem_append] at found ⊢
      split at found
      · exact .inl ‹_›
      · split at found
        · exact .inr ‹_›
        · cases found
    · have old : rawTable.sig name = some sig := by simpa only [table, ite_eq_right standard] using found
      simpa only [builtinNames, ite_eq_right standard] using
        builtinsOf_names checkerB S ms checkerB.isResource name sig old
  have static (standard : standardNames = true) {P : Benitoite.Release.Refinement.Program}
      (T : Benitoite.Release.Refinement.StandardModel.DataTable P)
      (sat : Benitoite.Release.Refinement.ModelConstraints.sat S = T.sat) :
      table.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] T) := by
    rw [show table = _ from ite_eq_left standard]
    exact CompletionAgreement.catalogBuiltins_fields S rawTable T sat
  have effectKinds (standard : standardNames = true) {P : Benitoite.Release.Refinement.Program}
      (T : Benitoite.Release.Refinement.StandardModel.DataTable P) rows :
      table.effKind = (CompletionAgreement.staticBuiltins assumed rows T).effKind := by
    rw [show table = _ from ite_eq_left standard]
    exact CompletionAgreement.catalogBuiltins_effectKinds S rawTable T rows
  exact ⟨table, assumed, CompletionAgreement.catalogAssumed_catalog rawTable, builtinNames, rangeAdmission, rangeDec, range_sound, admission, admission_sound,
    tableSat, tableSatSound, signatureSource, domain, @static, @effectKinds⟩

open Benitoite.Release.Refinement.Surface in
/-- 行を重ねた表でも、型引数の改名と値代入は許容条件を保つ。 -/
private theorem preparedAdmitsStable {standardNames checkerB S ms atoms}
    (checker : CheckerBuiltins standardNames checkerB S ms atoms)
    (rows : PredicateProjection.Table.Rows) {name sig}
    (found : (Check.predicateOverlay checker.table rows).sig name = some sig) :
      (∀ C ts ξ, sig.admits C ts → sig.admits C (ts.map (Benitoite.Release.Refinement.renameTy ξ))) ∧
      (∀ C ts ν, sig.admits C ts → sig.admits C (ts.map (Benitoite.Release.Refinement.substTyValues ν))) := by
  rw [PredicateProjection.Table.overlay_lookup] at found
  cases selected : PredicateProjection.Table.lookup rows name with
  | some row =>
    simp only [selected, Option.some.injEq] at found
    subst sig
    constructor
    · intro C ts ξ h
      simpa only [PredicateProjection.Table.row_admits_length, List.length_map] using h
    · intro C ts ν h
      simpa only [PredicateProjection.Table.row_admits_length, List.length_map] using h
  | none =>
    simp only [selected] at found
    rcases checker.signatureSource name sig found with old | ⟨row, _, _, _, rfl⟩
    · obtain ⟨admits, reads⟩ := (builtinsOf_carriers checkerB S ms checkerB.isResource).admits name sig old
      constructor
      · intro C ts ξ h
        simpa only [reads, PredicateProjection.Table.carriers_rename] using h
      · intro C ts ν h
        simpa only [reads, PredicateProjection.Table.carriers_values] using h
    · exact ⟨fun _ _ ξ => Benitoite.Release.Refinement.StandardModel.admits_rename_with S row ξ,
        fun _ _ ν => Benitoite.Release.Refinement.StandardModel.admits_values_with S row ν⟩

open Benitoite.Release.Refinement in
/-- 交換の本体の `.ite`・`.elseIf` の結合の型の案内を、検査器の経路の番号へ写す。 -/
private def joinGuideEntries (input : Input)
    (qDefs qImpls qMethods : List String)
    (bodyKey : String → String) :
    List Nat → Option Benitoite.Release.Refinement.Ty :=
  let release (guides : List (List Nat × Benitoite.Exchange.Ty)) :=
    guides.map fun (p, ty) => match ty.toRelease with
      | .ok ty => (p, ty)
      | .error _ => (p, .base .unit)
  let defGuideEntries := (input.definitions.filterMap fun d => match d.scope with
    | .inScope s _ => if s.implementation.isNone && s.method.isNone then some (d.name, s.body) else none
    | _ => none).map fun (name, body) => (bodyKey name, release (JoinGuides.block body))
  let methodGuideEntries := (input.definitions.filterMap fun d => match d.scope with
    | .inScope s _ => s.method.map fun mname => (s.implementation, mname, s.body)
    | _ => none).map fun (impl, mname, body) =>
      (impl, mname, release (JoinGuides.block body))
  let defGuides := defGuideEntries.flatMap fun (key, guides) =>
    match qDefs.idxOf? key with
    | some idx => guides.map fun (p, ty) => ([0, idx, 1] ++ p, ty)
    | none => []
  let methodGuides := methodGuideEntries.flatMap fun (impl, mname, guides) =>
    match impl with
    | some iname =>
        match qImpls.idxOf? iname, qMethods.idxOf? mname with
        | some ii, some mi => guides.map fun (p, ty) => ([1, ii, 1, mi] ++ p, ty)
        | _, _ => []
    | none => []
  let entries := defGuides ++ methodGuides
  let find (path : List Nat) := (entries.find? (fun entry => entry.1 == path)).map Prod.snd
  fun path =>
    match find path with
    | some ty => some ty
    | none =>
      let actual := BodyWalk.normalizePath path
      if actual == path then none else find actual

set_option maxHeartbeats 1200000 in
open Benitoite.Release.Refinement.Surface in
/-- 正規名の検査器はカタログ全件の表を使う。交換で指定した行は、参照と署名の照合に使う。
表の署名と型パラメータの判定は、有限の原子の一覧に対する支持の証拠とともに形成する。 -/
private def prepareCheckedParts (standardNames : Bool) (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) (catalogText : String := V19.standardCatalogText) :
    Except String (CheckedParts standardNames) := do
  if input.group != b.group || input.name != b.name || input.group != s.group || input.name != s.name then
    throw "sidecar input identity mismatch"
  if !input.dataTypes.isEmpty && input.dataTypes != b.dataDecls.map DataEntry.info then
    throw "corpus/builtin data type metadata mismatch"
  validateFunctionBindings s.functions standardNames
  validateImplBindings s.impls
  unless standardNames do
    for i in s.impls do
      let _ ← standardImpl i.bodyKeys.implementation
  validateImplDeclarations input s.impls
  let (originalC, bC, originalS, operatorsC, _, linkedImpls) ← canonicalSource standardNames input b s operators
  let (inputC, sC, bundledKeys) ←
    if standardNames then addBundledBodies originalC originalS linkedImpls else pure (originalC, originalS, [])
  let originalInput := if standardNames then originalC else input
  let bodyKey := fun name => if bundledKeys.contains name then pure name else functionKey name
  let bc := completeImplPrimitives bC linkedImpls
  let (input, b, s, operators) :=
    if standardNames then (inputC, bc, sC, operatorsC) else (input, b, s, operators)
  let bundleOwners := (input.definitions.drop originalInput.definitions.length).flatMap fun d =>
    match d.scope with
    | .inScope source _ => source.implementation.toList
    | _ => []
  let standardOwners := if standardNames then bundleOwners ++ linkedImpls.map (·.key)
    else s.impls.map (·.signature.name)
  let selected ← bodyProofSteps originalInput bundledKeys standardOwners
  let extraData ← if standardNames then do
    let names := b.dataDecls.map (·.name)
    unless decide names.Nodup do throw "duplicate data declaration name"
    for entry in b.dataDecls do
      if let some row := Benitoite.Release.Refinement.StandardModel.dataRows.lookup entry.name then
        checkStandardData entry row
    pure (b.dataDecls.filter fun row => (Benitoite.Release.Refinement.StandardModel.dataRows.lookup row.name).isNone)
  else pure b.dataDecls
  let operations ← originalInput.operationProgram
  -- 型付けへ変換すると使わなくなる交換専用の注釈も、境界で検査する。
  validateClauses operations originalInput.primOps (toJson originalInput)
  validateFormatHeads b (toJson originalInput)
  let checkerB ← if standardNames then withStandardCatalog b catalogText else pure b
  if !bundledKeys.isEmpty then
    let definitions := input.definitions.drop originalInput.definitions.length
    let primOps := (checkerB.prims.filter fun p => checkerB.effects.any (·.ops.contains p.name)).map
      fun p => (⟨"ordinary", p.names, p.name, p.params.length, p.tparams.length⟩ : PrimOpEntry)
    input.validateMethodRanges
    validateClauses operations primOps (toJson definitions)
    validateFormatHeads checkerB (toJson definitions)
  let sourceAtoms := atomsFor input checkerB s operators
  let inputAtoms ←
    if standardNames then canonicalAtomsFor input (sourceAtoms ++ StandardSupport.atoms.map fromAtom) linkedImpls
    else pure sourceAtoms
  let atoms := if standardNames then (inputAtoms ++ StandardSupport.atoms.map fromAtom) else inputAtoms
  let atomsR := atoms.filterMap Atom.toRelease
  have standardAtoms (standard : standardNames = true) :
      ∀ a ∈ StandardSupport.atoms, a ∈ atomsR := by
    intro a ha
    apply List.mem_filterMap.mpr
    refine ⟨fromAtom a, ?_, Atom.toRelease_fromAtom a⟩
    rw [show atoms = (inputAtoms ++ StandardSupport.atoms.map fromAtom) from ite_eq_left standard]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  let ownAccessors := input.definitions.filterMap fun d => match d.scope with
    | .accessor name con k _ _ => some (name, (con,k))
    | _ => none
  let importedAccessors ← if standardNames then standardAccessors s.accessorKeys else pure []
  let accessorSplit ← splitStandardAccessors atomsR importedAccessors
  let accessors := ownAccessors ++ accessorSplit.1
  let outside := input.definitions.filterMap fun d => match d.scope with
    | .outOfScope reasons => some (d.name, reasons)
    | _ => none
  let ownDecls ← extraData.mapM (formedData atomsR)
  let declared := ownDecls.map Subtype.val
  let fresh : PLift (standardNames = true → ∀ d ∈ declared,
      (Benitoite.Release.Refinement.StandardModel.metadata.lookup d.name).isNone = true) ←
    if hs : standardNames = true then
      if h : ∀ d ∈ declared, (Benitoite.Release.Refinement.StandardModel.metadata.lookup d.name).isNone = true then pure ⟨fun _ => h⟩
      else throw "input data overlaps the standard table"
    else pure ⟨fun h => (hs h).elim⟩
  let standardDecls := if standardNames then Benitoite.Release.Refinement.StandardModel.declarations else []
  let dataDecls := standardDecls ++ declared
  let cons := dataDecls.flatMap Benitoite.Release.Refinement.StandardKeyTyping.DataDecl.entries
  let ownInfo : {rows : List (String × Benitoite.Release.Refinement.DataVarianceDecl) // standardNames = true →
      ∀ row ∈ rows, Benitoite.Release.Refinement.Ty.SupportList (· ∈ atomsR) (metadataTypes row.2)} ←
    if hc : standardNames = true then do
      let rows ← extraData.mapM (formedMetadata atomsR)
      pure ⟨rows.map Subtype.val, fun _ _ hx => mem_val (xs := rows) hx⟩
    else do
      let rows ← extraData.mapM fun d => do return (d.name, ← d.varianceDecl)
      pure ⟨rows, fun h => (hc h).elim⟩
  let dataInfo := (if standardNames then Benitoite.Release.Refinement.StandardModel.metadata else []) ++ ownInfo.val
  -- 本体の形成は組み込みの表の署名を読むので、検査器の表を本体より先に作る。
  let summaryInput := dataDecls.map Benitoite.Release.Refinement.StandardKeyTyping.DataDecl.summaryInput
  let S := Benitoite.Release.dataSummaries summaryInput
  let converged ← if h : Benitoite.Release.summariesConverged summaryInput S = true then pure (PLift.up h)
    else throw "data summaries did not converge"
  let dataNames ← if h : (dataDecls.map Benitoite.Release.Refinement.StandardKeyTyping.DataDecl.name).Nodup then pure (PLift.up h)
    else throw "duplicate data declaration name"
  let ctorNames ← if h : (cons.map Prod.fst).Nodup then pure (PLift.up h)
    else throw "duplicate constructor name"
  let prims ← formedMaterials atomsR checkerB
  let ms := prims.map Subtype.val
  let checker := checkerBuiltins standardNames checkerB S ms atomsR
  let table := checker.table
  let assumed := checker.assumed
  let builtinNames := checker.builtinNames
  let rangeAdmission := checker.rangeAdmission
  if standardNames then
    -- 交換では Map.replaceValues を %Map.replaceValues に写す。合成表は両方の核の鍵を持つ。
    let expectedNames := ms.map (·.1.name) ++ internalArithmetic.map Prod.fst ++ ["Map.replaceValues"]
    unless expectedNames.eraseDups == expectedNames do throw "duplicate catalog or internal primitive"
    unless expectedNames.mergeSort (· ≤ ·) == builtinNames.mergeSort (· ≤ ·) do
      throw "catalog and completed primitive domains disagree"
    for name in builtinNames do
      CompletionAgreement.checkRegistration table name
    for effect in checkerB.effects do
      unless table.effects effect.name == some (CompletionAgreement.effectOrder (effect.ops ++ effect.issuers)) do
        throw s!"catalog and completed effect membership disagree: {effect.name}"
  let checkOperators := if standardNames then checkedOperators operators else operators
  let base : Benitoite.Release.Refinement.Surface.Check.Input := {
    D := { funs := fun _ => none, cons := fun _ => none }
    builtinSource := .checkedCustom table rangeAdmission
    -- 正規名の入口は、被演算子の型を全域の形成で写した項目から演算子の表を作る（照らしは末尾で行う）。
    opPrim := CanonicalOperators.table standardNames atomsR atoms checkOperators
    formation := { atoms := atomsR, ctors := fun _ => [] }
    satDec := satDecOf S
    admitsDec := checker.admission
    admitsRDec := checker.rangeDec
    proofSteps := defaultProofSteps
    functionSteps := fun n => if bundledKeys.contains n then StandardProofs.limit
      else (selected.functions.lookup n).getD defaultProofSteps
    -- 利用者の属性は operationProgram で照合済みである。組の鍵で値を保持し、
    -- 固定本体を除いて未指定の本体だけが継承する（設計書 07-04「Exchange format versions」）。
    methodSteps := fun i m => if bundleOwners.contains i then StandardProofs.limit
      else ((selected.methods.find? (·.1 == (i, m))).map Prod.snd).getD defaultProofSteps
    fixedProofFunctions := bundledKeys
    fixedProofImplementations := bundleOwners
    selectedProofFunctions := selected.functions.map Prod.fst
    selectedProofMethods := selected.methods.map Prod.fst
    logicCertificates := certificateTable input.logicCertificates }
  have primSupport : ∀ name sig, base.B.sig name = some sig →
      SigSupport base.formation.atoms sig.params sig.ret sig.eff := by
    intro name sig h
    rcases checker.signatureSource name sig h with old | ⟨row, standard, _, _, rfl⟩
    · exact builtinsOf_support checkerB S prims name sig old
    · have sig := StandardSupport.primitive (Benitoite.Release.Refinement.ModelConstraints.sat S) row
      exact BuiltinAgreement.sigSupport_mono (standardAtoms standard) ⟨sig.1, sig.2.1, sig.2.2.1⟩
  -- 正規名の入口は、本体・定数を支持の証拠とともに形成する（`BodyFormation`）。交換名の入口は従来の変換を使う。
  have primTel : ∀ name sig, base.B.sig name = some sig → sig.tel.Support (· ∈ base.formation.atoms) :=
    fun name sig h => (signatureSupport (names := sig.names) (primSupport name sig h)).2.2.2
  have contextFormation : (bodyContextOf base primTel).formation = base.formation := rfl
  have contextBuiltins : (bodyContextOf base primTel).builtins = base.B := rfl
  let formedBody : Benitoite.Exchange.Block → Except String {body : Benitoite.Release.Refinement.Surface.Block //
      standardNames = true → CheckSource.BlockSupport base.formation base.B body} ←
    if hc : standardNames = true then do
      let tables ← BodyFormation.constantTables (bodyContextOf base primTel) input
      pure fun body => do
        let formed ← BodyFormation.formedBlock (bodyContextOf base primTel) tables body
        return ⟨formed.val, fun _ => contextFormation ▸ contextBuiltins ▸ formed.property⟩
    else do
      let tables ← input.constantTables
      pure fun body => do return ⟨← body.toSurface tables, fun h => (hc h).elim⟩
  let ordinary := input.definitions.filterMap fun d => match d.scope with
    | .inScope surface _ => if surface.implementation.isNone then some (d.name, surface) else none
    | _ => none
  let defs ← ordinary.mapM fun (name,d) => do
    let key ← bodyKey name
    -- 見出しの検査は従来の変換と同じ。本体は最後に変換する（`SurfaceDef.toSurface` と同じ順）。
    let sd ← ({ d with body := .empty } : SurfaceDef).toSurface {}
    let x ← formedHeader atomsR d.header
    let body ← formedBody d.body
    return (⟨(key, { sd with params := x.val.1, ret := x.val.2.1, eff := x.val.2.2, body := body.val }),
        x.property, body.property⟩ :
      {y : String × Benitoite.Release.Refinement.Surface.Def // SigSupport atomsR y.2.params y.2.ret y.2.eff ∧
        (standardNames = true → CheckSource.BlockSupport base.formation base.B y.2.body)})
  let ops ← input.ops.mapM fun o => do
    let decl ← o.toRelease
    let x ← formedHeader atomsR o.header
    if hmem : atomsR.contains (Benitoite.Release.Refinement.Atom.nameTop o.eff) = true then
      return (⟨(o.name, { decl with eff := o.eff, params := x.val.1, ret := x.val.2.1 }),
        ⟨x.property.1, x.property.2.1, empty_support atomsR⟩, List.contains_iff_mem.mp hmem⟩ :
        {y : String × Benitoite.Release.Refinement.OpDecl //
          SigSupport atomsR y.2.params y.2.ret Benitoite.Release.Refinement.Eff.empty ∧
          Benitoite.Release.Refinement.Atom.nameTop y.2.eff ∈ atomsR})
    else throw "operation effect atom is not in the formation atom list"
  let classes ← input.classes.mapM fun c => do
    let cm ← ClassEntry.convert atomsR c
    return (⟨(c.name, cm.val), cm.property⟩ :
      {y : String × ClassMaterial // ∀ x ∈ y.2.methods, SigSupport atomsR x.2.params x.2.ret x.2.eff})
  -- 交換名の入口は照合した署名を使う。標準名の入口は本体の材料を組み立てて検査する。
  let trusted := if standardNames then [] else s.impls
  let trustedImpls ← trusted.mapM fun i => do
    let sg ← ImplEntry.convert atomsR i.signature
    return (⟨(i.signature.name, sg.val), sg.property⟩ :
      {y : String × Benitoite.Release.Refinement.Surface.ImplSig // y.2.target.Support (· ∈ atomsR)})
  let reserved := if standardNames then linkedImpls.map (·.key) else trusted.map (·.signature.name)
  let userImpls := input.impls.filter fun i => !reserved.contains i.name
  let impls ← userImpls.mapM fun i => do
    let bodies := input.definitions.filterMap fun d => match d.scope with
      | .inScope surface _ => if surface.implementation == some i.name then some surface else none
      | _ => none
    -- メソッド宣言は辞書込みの契約を持つ。実装自身の辞書数から内部名を作り、
    -- 利用者の実名を宣言から転記せずに比較する（設計書 01-12「Type classes」）。
    let methods ← (bodies.filterMap fun d => d.method.map (fun name =>
      (name, Benitoite.Release.Refinement.Surface.internalNames d.dictParams.length ++ d.header.names, d.body))).mapM
      fun (name,names,body) => do
        let body ← formedBody body
        return (⟨(name, ({ names, body := body.val } : MethodMaterial)), body.property⟩ :
          {row : Benitoite.Release.MethName × MethodMaterial //
            standardNames = true → CheckSource.BlockSupport base.formation base.B row.2.body})
    let supers ← formedSupers standardNames atomsR (bodies.flatMap (·.supers))
    let sg ← ImplEntry.convert atomsR i
    return (⟨(i.name, { signature := sg.val, methods := methods.map Subtype.val, supers := supers.val }),
        ⟨sg.property, supers.property⟩, fun hc _ hr => mem_val (xs := methods) hr hc⟩ :
      {y : String × ImplMaterial // ImplMaterialSupport standardNames atomsR y.2 ∧
        (standardNames = true → ∀ row ∈ y.2.methods, CheckSource.BlockSupport base.formation base.B row.2.body)})
  let standardMaterials ← linkedImpls.mapM fun i => do
    let sg ← ImplEntry.convert atomsR (stdImplSignature i)
    let methods ← i.methods.mapM fun m => do
      let body ← formedBody m.body
      return (⟨(m.name, ({ names := m.header.names, body := body.val } : MethodMaterial)), body.property⟩ :
        {row : Benitoite.Release.MethName × MethodMaterial //
          standardNames = true → CheckSource.BlockSupport base.formation base.B row.2.body})
    let supers := i.supers.map fun s =>
      (s.cls, Benitoite.Release.Refinement.Surface.DictEv.impl s.implementation [] [])
    have supported : ∀ row ∈ supers, CheckArguments.DictSupport atomsR row.2 := by
      intro row h
      obtain ⟨source, _, rfl⟩ := List.mem_map.mp h
      exact ⟨trivial, trivial⟩
    return (⟨(i.key, { signature := sg.val, methods := methods.map Subtype.val, supers }),
        ⟨sg.property, fun _ => supported⟩, fun hc _ hr => mem_val (xs := methods) hr hc⟩ :
      {y : String × ImplMaterial // ImplMaterialSupport standardNames atomsR y.2 ∧
        (standardNames = true → ∀ row ∈ y.2.methods, CheckSource.BlockSupport base.formation base.B row.2.body)})
  let impls := impls ++ standardMaterials
  -- 正規名の入口は、標準関数の宣言を同じ鍵の保持した核の本体の署名と照合し、宣言表の実現の証拠を残す。
  let trustedFuns ← prepareTrustedFunctions atomsR standardNames s.functions accessorSplit.2
  let aliases ← input.aliases.mapM fun a => do return (a.name, ← a.toSurface)
  let records ← input.records.mapM fun r => do return (r.constructor, ← r.toSurface)
  let externals ← input.externals.mapM (formedExternal atomsR)
  let testers := input.testers.map fun t => (t.function, t.constructor)
  let views ← (input.definitions.filterMap fun d => match d.scope with
    | .inScope s _ => if s.implementation.isNone || s.method.isSome then some (d.name,s) else none
    | _ => none).mapM fun (name,s) => do
      let view ← coverageView input.dataTypes s.package s.coverageView
      return (← bodyKey name, s.implementation, s.method, view)
  let functionKeys := views.filterMap fun (key,i,_,_) => if i.isNone then some key else none
  for (key, _) in importedAccessors do
    if functionKeys.contains key || testers.any (·.1 == key) then
      throw s!"standard accessor overlaps a program definition: {key}"
  let ownKeys := functionKeys ++ (ownAccessors ++ importedAccessors).map Prod.fst ++ testers.map Prod.fst
  for f in s.functions do
    if ownKeys.contains f.name || ownKeys.contains f.bodyKey then
      throw s!"standard function binding overlaps a program definition: {f.name}"
  let methodKeys := views.filterMap fun (_,i,m,_) => do return (← i, ← m)
  if functionKeys.eraseDups.length != functionKeys.length ||
      methodKeys.eraseDups.length != methodKeys.length then throw "duplicate body coverage view"
  let m : Materials := {
    functionViews := fun n => ((views.find? fun (key,i,_,_) => key == n && i.isNone).map
      fun (_,_,_,v) => v).getD Benitoite.Release.closedView
    methodViews := fun i n => ((views.find? fun (_,impl,m,_) => impl == some i && m == some n).map
      fun (_,_,_,v) => v).getD Benitoite.Release.closedView
    defs := defs.map Subtype.val, cons
    conFields := (if standardNames then standardDataFields else []) ++ extraData.flatMap fun d =>
      d.ctors.flatMap fun c => match c.fields with
      | some fields => [(c.name, fields)]
      | none => []
    ops := ops.map Subtype.val, effects := input.effects.map fun e => (e.name,e.ops)
    classes := classes.map Subtype.val, impls := impls.map Subtype.val, accessors, aliases, records, testers
    externals := externals.map Subtype.val, dataInfo, trustedFuns := trustedFuns.map Subtype.val
    trustedImpls := trustedImpls.map Subtype.val }
  if standardNames then
    let standard := Benitoite.Release.Refinement.StandardModel.declarations
    let gaps := BuiltinAgreement.dataDisagreements atomsR m.cons (standard.map (·.name))
    unless gaps.isEmpty do
      throw s!"linked data declaration disagrees with the standard table: {gaps}"
  have support : MaterialSupport atomsR m := {
    defs := fun _ hx => (mem_val (xs := defs) hx).1
    cons := fun pair hx => by
      obtain ⟨d, hd, hp⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp hd with standard | own
      · have hs : d ∈ Benitoite.Release.Refinement.StandardModel.declarations := by
          change d ∈ (if standardNames then Benitoite.Release.Refinement.StandardModel.declarations else []) at standard
          split at standard
          · exact standard
          · cases standard
        have hm : pair ∈ Benitoite.Release.Refinement.StandardModel.constructors := List.mem_flatMap.mpr ⟨d, hs, hp⟩
        exact Benitoite.Release.Refinement.Ty.SupportList.iff.mpr fun a ha => (Benitoite.Release.Refinement.StandardModel.constructor_fields atomsR _ hm a ha).1
      · obtain ⟨row, _, rfl⟩ := List.mem_map.mp own
        exact row.property pair hp
    ops := fun _ hx => mem_val (xs := ops) hx, methods := fun _ hx => mem_val (xs := classes) hx
    impls := fun _ hx => (mem_val (xs := impls) hx).1.1
    trustedFuns := fun _ hx => (mem_val (xs := trustedFuns) hx).1
    trustedImpls := fun _ hx => mem_val (xs := trustedImpls) hx
    externals := fun _ hx => mem_val (xs := externals) hx }
  if !uniqueKeys m.defs || !uniqueKeys m.cons || !uniqueKeys m.accessors || !uniqueKeys m.ops ||
      !uniqueKeys m.effects || !uniqueKeys m.classes || !uniqueKeys m.impls ||
      !uniqueKeys m.aliases || !uniqueKeys m.records || !uniqueKeys m.testers || !uniqueKeys m.dataInfo ||
      !uniqueKeys m.trustedFuns || !uniqueKeys m.trustedImpls ||
      m.impls.any (fun (_,i) => !uniqueKeys i.methods || !uniqueKeys i.supers) ||
      m.classes.any (fun (_,c) => !uniqueKeys c.methods) then
    throw "duplicate declaration name"
  let testerNames ← checkTesterNames standardNames m
  let recordChecks ← (input.definitions.filterMap fun d => match d.scope with
    | .accessor name con k decl _ => some (d.name,name,con,k,decl)
    | _ => none).mapM fun (display,name,con,k,decl) => do
      if (← functionKey display) != name then throw "accessor binding name mismatch"
      let cd : Benitoite.Release.Refinement.ConDecl := {
        data := decl.data, ntys := decl.ntys, args := ← decl.args.mapM Ty.toRelease }
      checkNames decl.fields decl.args.length
      if lookup m.conFields con != some decl.fields then throw "record fields mismatch"
      return (k < cd.args.length) && recordOk atomsR m con cd
  validateEffects b
  let q := m.input base
  validateEffectTables input b base.B
  -- 定義を一つずつ検査する読者にも、閉包の外を含む宣言表の形成と変性を要求する。
  have formed : q.formation.Sound q.D.core := ⟨m.constructors_complete, Materials.fieldsSupport support⟩
  let variance : PLift q.D.core.VarianceValid ←
    if h : CheckVariance.check q.formation q.D.core q.dataNames q.ctorNames = true then
      let complete := m.names_complete base
      pure ⟨CheckVariance.check_sound formed complete.dataNames complete.ctorNames h⟩
    else throw (CheckVariance.failureReason q.D.core q.ctorNames)
  let externalWF ← checkExternals q.formation q.D.core formed support.externals
  let declarationFormation : PLift (standardNames = true → DeclarationFormation m.program) ←
    if hc : standardNames = true then do
      have metaSupport : ∀ row ∈ m.dataInfo, Benitoite.Release.Refinement.Ty.SupportList (· ∈ atomsR) (metadataTypes row.2) := by
        intro row hm
        have h : row ∈ Benitoite.Release.Refinement.StandardModel.metadata ++ ownInfo.val := by
          simpa only [m, dataInfo, hc, ite_true] using hm
        rcases List.mem_append.mp h with old | own
        · have empty : ∀ x ∈ Benitoite.Release.Refinement.StandardModel.metadata, metadataTypes x.2 = [] := by
            have all : Benitoite.Release.Refinement.StandardModel.metadata.all
                (fun x => (metadataTypes x.2).isEmpty) = true := rfl
            exact fun x hx => List.isEmpty_iff.mp (List.all_eq_true.mp all x hx)
          simp [empty row old, Benitoite.Release.Refinement.Ty.SupportList]
        · exact ownInfo.property hc row own
      let classes ← checkClassScopes m base formed support
      let constructors ← checkConstructorScopes m base formed support variance.down
      let operations ← checkOperationScopes m base formed support primSupport
      let data ← checkMetadataScopes m base formed metaSupport variance.down
      let generated ← checkGeneratedFunctions m base formed support primSupport (testerNames.down hc)
      let defScopes ← checkDefScopes m base formed support
      let implScopes ← checkImplScopes m base formed support fun x hx row hr =>
        (mem_val (xs := impls) hx).1.2 hc row hr
      let types : m.program.declarations.core.WellFormed := {
        defs := by intro f d h; cases h
        cons := constructors.down
        ops := operations.down
        classes := classes.down
        impls := by intro i d h; cases h
        metadata := data.down
        external := externalWF.down }
      pure ⟨fun _ => ⟨types, defScopes.down, implScopes.down, generated.1.down, generated.2.down⟩⟩
    else pure ⟨fun h => (hc h).elim⟩
  -- 正規名の入口は、保持した核の本体と結合するプログラムの宣言表を照合する。外部宣言の整形式は、上の
  -- `checkExternals` が利用者の data を含む宣言表の上で検査した結果を結合先へ移す（主な定理は結合先の宣言表の上の
  -- 整形式を前提にする。`SurfaceLibrary.surface_guarantees`）。
  let linking : PLift (standardNames = true → LinkEvidence m) ←
    if hc : standardNames = true then do
      let noTrusted : PLift (m.trustedImpls = []) ←
        if h : m.trustedImpls.isEmpty = true then pure ⟨List.isEmpty_iff.mp h⟩
        else throw "trusted implementation signatures are not used with standard names"
      let keys : PLift (KeysSeparate m) ←
        if h : KeysSeparate m then pure ⟨h⟩
        else
          let keys := (toJson (overlappingProgramKeys m)).compress
          throw s!"program definition key overlaps a standard body key, an internal name or a public collision name: {keys}"
      pure ⟨fun _ => {
        trusted := fun _ hr => (mem_val (xs := trustedFuns) hr).2 hc
        noTrustedImpls := noTrusted.down, keys := keys.down }⟩
    else pure ⟨fun h => (hc h).elim⟩
  -- 標準表との照合には、どちらの入口でも標準の名前へ写した表を使う。写した後も署名の欄が
  -- 標準表の行と一致しない入力は断る（設計書 07-04「Scope of the formalization with refinements」）。
  let atomsC := if standardNames then atomsR else (atomsFor inputC bc sC operatorsC).filterMap Atom.toRelease
  let SC ← if standardNames then pure S else bc.summaryTable
  let bc ← if standardNames then do
    -- 精密な行は交換の参照に追加せず、交換が供給した元の登録と合成署名から作る。
    -- 閉包の照合は両方の行を読み、精密な結果も標準の署名と突き合わせる。
    let arithmetic := internalArithmetic.filter fun (_, entry) =>
      bc.prims.any fun row => row.name == entry.original
    let rows ← arithmetic.mapM fun (name, _) => bundledPrimitive bc atoms name
    pure { bc with prims := bc.prims ++ rows }
  else pure bc
  let supplied ← formedMaterials atomsC bc
  let canonicalNames := supplied.map fun p => p.val.1.name
  -- 型パラメータの制約は鍵の印をそろえて比べる（`BuiltinAgreement.admits_normKey`）。
  let suppliedB := builtinsOf bc SC (supplied.map Subtype.val)
  let canonicalCons ← if standardNames then pure m.cons
    else (List.map Subtype.val) <$> bc.dataDecls.flatMapM (formedConstructors atomsC)
  let canonicalAtoms := atomsC ++ Benitoite.Release.Refinement.Surface.StandardSupport.atoms
  for f in sC.functions do
    let signature ← FunEntry.convert atomsC f
    CompletionAgreement.checkFunction canonicalAtoms f.bodyKey signature.val
  -- 照合の対象は、プログラムが参照する組込みと、型を通じて届く data の閉包に限る。閉包の中の差は断る。
  let originalDecls := { originalS with functions := originalS.functions.map fun f => { f with name := f.bodyKey } }
  let source := closureOf originalC bc originalDecls operatorsC
  let initial ← if standardNames then do
    let linkedPrims ← standardBodyPrimitives
    -- 標準本体だけが使う行は合成側にある。交換にも行があるなら両者を照合する。
    let common := linkedPrims.filter canonicalNames.contains
    let implPrims := (linkedImpls.flatMap (·.prims)).map (·.name)
    pure {
      prims := (source.prims ++ common ++ implPrims).eraseDups
      data := (source.data ++ Benitoite.Release.Refinement.StandardModel.declarations.map (·.name)).eraseDups }
  else pure source
  let (bc, closure, primsC) ← if bundledKeys.isEmpty then do
    pure (bc, ← checkedClosure q m.program bc suppliedB initial, supplied)
  else do
    let program := m.program
    -- 元の入力に必要な行を、束のために補う前の表で照合する。
    let originalProgram := { program with
      defs := fun n => if bundledKeys.contains n then none else program.defs n
      impls := fun n => if bundleOwners.contains n then none else program.impls n }
    let own ← checkedClosure q originalProgram bc suppliedB initial
    for name in own.prims do
      CompletionAgreement.checkRegistration suppliedB name
      CompletionAgreement.checkRangeRule bc.admitsR name
    let added ← checkedClosure q program checkerB table (closureOf inputC checkerB originalDecls operatorsC)
    let requested := (own.prims ++ added.prims).eraseDups
    let additional ← (requested.filter (!canonicalNames.contains ·)).mapM (bundledPrimitive checkerB atoms)
    let additionalNames := additional.map (·.name)
    let complete := { bc with
      prims := bc.prims ++ additional
      admitsR := bc.admitsR ++ checkerB.admitsR.filter (additionalNames.contains ·.name) }
    pure (complete, ⟨requested, (own.data ++ added.data).eraseDups⟩, ← formedMaterials atomsC complete)
  let canonicalNames := primsC.map fun p => p.val.1.name
  let canonicalB := builtinsOf bc SC (primsC.map Subtype.val)
  let canonicalRawSig := canonicalB.sig
  let canonicalSig := fun n => (canonicalRawSig n).map BuiltinAgreement.normKeys
  for name in (canonicalNames ++ closure.prims).eraseDups do
    CompletionAgreement.checkRegistration canonicalB name
  for name in closure.prims do
    CompletionAgreement.checkRangeRule bc.admitsR name
  -- 閉包の組込みの署名、data の宣言、組込みの名前の三つの差を、それぞれの名前の一覧とともに一度に断る。
  let signatureGaps := (BuiltinAgreement.composedNames closure.prims).filter
    fun n => !BuiltinAgreement.standardCheck atomsC canonicalSig [n]
  let standardData := closure.data.filter fun n =>
    (bc.dataDecls.find? (·.name == n)).any fun d => d.package == "stdlib" || d.builtin != .ordinary
  let dataGaps := BuiltinAgreement.dataDisagreements canonicalAtoms canonicalCons standardData
  -- 標準の名前へ写らなかった標準ライブラリの data で、表示名が写されていない標準の宣言に対応するもの。
  let unmapped := (standardData.filterMap fun n => bc.dataDecls.find? (·.name == n)).flatMap fun d =>
    if (Benitoite.Release.Refinement.StandardModel.declarations.find? (·.name == d.name)).isSome then []
    else (CanonicalNames.displayCounterparts d.builtin d.package d.name d.typeName).filter
      fun c => !bc.dataDecls.any (·.name == c)
  let report := [("builtin signature disagrees with the standard table", signatureGaps),
    ("data declaration disagrees with the standard table", dataGaps ++ unmapped)].filter (!·.2.isEmpty)
  if !report.isEmpty then
    throw ("; ".intercalate (report.map fun (reason, ns) => s!"{reason}: {ns}"))
  let agreed : PLift (BuiltinAgreement.standardCheck atomsC canonicalSig closure.prims = true) ←
    if h : BuiltinAgreement.standardCheck atomsC canonicalSig closure.prims = true then pure ⟨h⟩
    else throw s!"builtin signature disagrees with the standard table: {signatureGaps}"
  let dataAgreed : PLift (dataGaps = []) ←
    if h : dataGaps = [] then pure ⟨h⟩ else throw s!"data declaration disagrees with the standard table: {dataGaps}"

  -- 必須の判定の受理の入力。null は規則のない受理の入力を表す。
  let scope : Option ScopeAcceptanceEntry ←
    if input.scopeAcceptance == Json.null then pure none else some <$> fromJson? input.scopeAcceptance
  -- 実装のメソッドの本体の鍵は、その本体の定義の名前（関数の鍵と同じ変換）とする。
  let methodNames ← (input.definitions.filterMap fun d => match d.scope with
    | .inScope s _ => do return (← s.implementation, ← s.method, d.name)
    | _ => none).mapM fun (i, mn, n) => do return (i, mn, ← bodyKey n)
  let methodNames := methodNames ++ linkedImpls.flatMap fun row =>
    row.methods.map fun m => (row.key, m.name, m.bodyKey)
  let accept := ScopeAcceptanceEntry.acceptInput scope
  let accept := { accept with methodKey := fun i mn =>
    ((methodNames.find? fun (a, b, _) => a == i && b == mn).map (·.2.2)).getD (accept.methodKey i mn) }
  let constantSteps ← ConstantProofSteps.collect input bodyKey q.defs q.impls q.methods
  let part : Parts := {
    materials := m, base, table, rangeAdmission, custom := rfl
    constructors := cons.all (fun (_, c) => (dataDecls.map (·.name)).contains c.data),
    records := recordChecks.all id
    implNames := implNamesOk m q.methods q.supers, outside, atoms, accept, atoms_eq := rfl, support
    prims := primSupport, sat := checker.satSound, admits := checker.admits
    ranges := checker.ranges
    operators := CanonicalOperators.table_support standardNames atomsR atoms checkOperators atomsR
    builtinNames
    canonicalNames, canonicalSig, canonicalRawSig, canonical_eq := rfl, canonicalCons, canonicalAtoms, closure,
    standardData
    agreement := BuiltinAgreement.standardCheck_sound
      (BuiltinAgreement.normKeys_support (builtinsOf_support bc SC primsC)) agreed.down
    dataAgreement := BuiltinAgreement.dataDisagreements_nil dataAgreed.down
    unknownBuiltins := []
    constantSteps := ConstantProofSteps.lookup constantSteps
    joinGuides := joinGuideEntries input
      (m.defs.map Prod.fst)
      (m.impls.map Prod.fst)
      (((m.classes.flatMap fun (_, c) => c.methods.map Prod.fst) ++
        (m.impls.flatMap fun (_, i) => i.methods.map Prod.fst)).eraseDups)
      (fun name => if bundledKeys.contains name then name
        else match functionKey name with | .ok key => key | .error _ => "") }
  let data : Benitoite.Release.Refinement.StandardModel.DataTable part.prepared.input.D.core :=
    ⟨dataDecls, ctorNames.down, dataNames.down,
      funext (Benitoite.Release.Refinement.Surface.CheckTables.lookup_eq_list cons), converged.down, variance.down⟩
  have sat : part.prepared.input.B.sat = data.sat := by
    change table.sat = Benitoite.Release.Refinement.ModelConstraints.sat S
    exact checker.sat
  have standard (h : standardNames = true) :
      (∃ added, data.declarations = Benitoite.Release.Refinement.StandardModel.declarations ++ added) ∧
        PreservesStandardData part.prepared.input.D.core := by
    refine ⟨⟨declared, ?_⟩, ?_⟩
    · simp [data, dataDecls, standardDecls, h]
    · apply append_preserves_data declared ownInfo.val part.prepared.input.D.core
      · change lookup cons = _
        funext name
        simp [cons, dataDecls, standardDecls, h, List.flatMap_append,
          Benitoite.Release.Refinement.StandardModel.constructors, Benitoite.Release.Refinement.Surface.CheckTables.lookup_eq_list]
      · change lookup dataInfo = _
        funext name
        simp [dataInfo, h, Benitoite.Release.Refinement.Surface.CheckTables.lookup_eq_list]
      · exact fresh.down h
  have supers (hc : standardNames = true) :
      ∀ i id, part.prepared.materials.program.impls i = some id →
        ∀ s ev, id.supers s = some ev → CheckArguments.DictSupport part.prepared.input.formation.atoms ev := by
    intro i id hi s ev he
    obtain ⟨original, found, rfl⟩ := parts_impl_lookup part hi
    rw [parts_prepared_atoms part]
    exact (mem_val (xs := impls) (CheckTables.lookup_mem found)).1.2 hc _ (CheckTables.lookup_mem he)
  have unshadowed (hc : standardNames = true) : TesterNamesFree part.prepared.materials := by
    intro f c ht
    have checked := testerNames.down hc f c ht
    refine ⟨?_, checked.2⟩
    let resolve := PredicateProjectionCalls.resolveBlock (predicateRows part) m.program
    change lookup (m.defs.map (fun (key, d) => (key, {d with body := resolve d.body}))) f = none
    have absent : lookup m.defs f = none := checked.1
    have mapped := CheckTables.lookup_map (fun d : Def => {d with body := resolve d.body}) m.defs f
    rw [mapped, absent]
    rfl
  have declarationFormationPrepared (hc : standardNames = true) :
      DeclarationFormation part.prepared.materials.program := by
    have original := declarationFormation.down hc
    refine ⟨original.types, ?_, ?_, ?_, original.testers⟩
    · intro f d hf
      let resolve := PredicateProjectionCalls.resolveBlock (predicateRows part) m.program
      have mapped := CheckTables.lookup_map (fun d : Def => {d with body := resolve d.body}) m.defs f
      change lookup (m.defs.map (fun (key, d) => (key, {d with body := resolve d.body}))) f = some d at hf
      rw [mapped] at hf
      obtain ⟨d0, found, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact original.defs f d0 found
    · -- 述語の解決はメソッドの本体だけを替えるので、見出しの欄はそのまま移る。
      intro i id hi
      obtain ⟨impl0, found, rfl⟩ := parts_impl_lookup part hi
      have found0 : lookup m.impls i = some impl0 := found
      have hm : m.program.impls i = some impl0.decl := by
        change lookup (m.impls.map (fun (n, x) => (n, x.decl))) i = some impl0.decl
        rw [CheckTables.lookup_map, found0]
        rfl
      exact original.impls i impl0.decl hm
    intro f c k ha hf cd hcd
    apply original.accessors f c k ha _ cd hcd
    let resolve := PredicateProjectionCalls.resolveBlock (predicateRows part) m.program
    have mapped := CheckTables.lookup_map (fun d : Def => {d with body := resolve d.body}) m.defs f
    change lookup (m.defs.map (fun (key, d) => (key, {d with body := resolve d.body}))) f = none at hf
    rw [mapped] at hf
    cases found : lookup m.defs f with
    | none => exact found
    | some d => rw [found] at hf; cases hf
  have bodies (hc : standardNames = true) : BodiesSupport part :=
    ⟨fun _ hx => (mem_val (xs := defs) hx).2 hc,
      fun _ hi _ hr => (mem_val (xs := impls) hi).2 hc _ hr⟩
  -- 本体の有効範囲は、述語を解決した後の本体について検査する（設計書 07-04「Correspondence with 01-12」）。
  let bodyScopes : PLift (standardNames = true → BodiesScoped part.prepared.materials.program) ←
    if hc : standardNames = true then do
      let bodyChecked ← checkBodyScopes part (bodies hc)
      pure ⟨fun _ => bodyChecked.down⟩
    else pure ⟨fun h => (hc h).elim⟩
  have static (standard : standardNames = true) :
      part.base.B.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] data) := by
    change table.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] data)
    exact checker.static standard data rfl
  have stable {name sig} (found : part.prepared.input.B.sig name = some sig) :=
    preparedAdmitsStable checker (predicateRows part) (name := name) (sig := sig)
      (by simpa only [parts_prepared_builtins] using found)
  have values (P : Benitoite.Release.Refinement.Program) : Benitoite.Release.Refinement.Builtins.ValueAssumptions P part.prepared.input.B := {
    sat_rename := by
      intro C Γ Δ a p ξ _ _ _ h
      rw [sat] at h ⊢
      exact (Benitoite.Release.Refinement.ModelConstraints.sat_rename S _ a p ξ).mpr h
    sat_values := by
      intro Ψ Q C Γ Δ Ξ ν a p _ _ h
      rw [sat] at h ⊢
      exact (Benitoite.Release.Refinement.ModelConstraints.sat_values S _ a p ν).mpr h
    admits_rename := fun _ _ _ _ _ ts ξ found _ _ _ h => (stable found).1 _ ts ξ h
    admits_values := fun _ _ _ _ _ _ _ _ ν ts found _ _ h => (stable found).2 _ ts ν h }
  have domain : ∀ name sig, part.base.B.sig name = some sig → name ∈ part.builtinNames := by
    simpa only [parts_base_builtins] using checker.domain
  let primScopes : PLift (standardNames = true → ∀ name s,
      part.prepared.input.B.sig name = some s → s.Scoped part.prepared.input.D.core) ←
    if standard : standardNames = true then do
      let scopes ← checkPrimitiveScopes part domain
      pure ⟨fun _ => scopes.down⟩
    else pure ⟨fun h => (standard h).elim⟩
  let assumedRows : PLift (standardNames = true → ∀ name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed,
      ∀ s, table.sig name = some s → CompletionAgreement.AssumedRowShape table name s ∧
        Benitoite.Release.Refinement.StandardModel.AdmitsSatWith S s) ←
    if standard : standardNames = true then do
      have lookup : ∀ name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed,
          table.sig name = (builtinsOf checkerB S ms).sig name := by
        intro name member
        have notComposed := fun h => Benitoite.Release.Refinement.StandardModel.nameLists_wf.disjoint name h member
        have same := checker.static standard data rfl
        have sig := congrFun same.sig name
        -- 静的な完成表の選択は、仮定側の鍵でカタログの署名を読む。
        rw [sig]
        change (if name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.composed then data.base.sig name
          else if name ∈ Benitoite.Release.Refinement.StandardModel.nameLists.assumed then
            (CompletionAgreement.catalogAssumed (builtinsOf checkerB S ms)).sig name else none) = _
        simp only [ite_eq_right notComposed, ite_eq_left member, CompletionAgreement.catalogAssumed]
      let rows ← checkAssumedSignatures S checkerB ms table atomsR
        (fun name sg found => (primSupport name sg found).2.2) lookup
      pure ⟨fun _ => rows.down⟩
    else pure ⟨fun h => (standard h).elim⟩
  let queries : PLift (standardNames = true → CompletionAgreement.ResourceQueryShapes part.prepared.input.B.sig) ←
    if standard : standardNames = true then do
      let shapes ← CompletionAgreement.checkResourceQueryShapes part.prepared.input.B.sig
      pure ⟨fun _ => shapes.down⟩
    else pure ⟨fun h => (standard h).elim⟩
  have effectKinds (h : standardNames = true) : ∀ rows,
      part.base.B.effKind = (CompletionAgreement.staticBuiltins assumed rows data).effKind := by
    simpa only [parts_base_builtins] using checker.effectKinds h data
  -- 正規名の入口は、写した全ての演算子の項目を述語の上書きの前の組込みの表に照らす。
  let opsChecked ← CanonicalOperators.check standardNames atomsR checkOperators table
  return ⟨part, data, sat, standard, supers, unshadowed, declarationFormationPrepared, declarationFormation.down,
    bodies, linking.down, values, assumed, checker.catalog, static, effectKinds, domain,
    bodyScopes.down, primScopes.down, assumedRows.down, queries.down,
    CanonicalOperators.table_agree opsChecked.down,
    CanonicalOperators.table_retAgree opsChecked.down,
    CanonicalOperators.table_strAdd opsChecked.down⟩

/-- 全表を支持の証拠とともに形成し、変性と外部宣言の整形式性を検査する。標準表との照合には参照の閉包を使う。 -/
def prepareParts (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) : Except String Parts :=
  CheckedParts.val <$> prepareCheckedParts false input b s operators

/-- 交換の入力の準備。成功した準備の検査器の入力は健全である（`prepare_sound`）。 -/
def prepare (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) : Except String Prepared :=
  Parts.prepared <$> prepareParts input b s operators

/-- 標準名へ写した文書から、実入口と同じ形成器で本体・宣言表を作る。 -/
def prepareCanonical (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) : Except String Prepared :=
  (fun x => x.val.prepared) <$> prepareCheckedParts true input b s operators

/-- 正規名で準備した表に、再検査の健全性定理と同じ継承上限を適用する。 -/
def prepareWithProofSteps (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) (proofSteps : Nat) : Except String Prepared := do
  unless 0 < proofSteps && proofSteps ≤ 18446744073709551615 do
    throw "inherited proof step limit must be in 1..u64::MAX"
  let prepared ← prepareCanonical input b s operators
  return {prepared with input :=
    Benitoite.Release.Refinement.Surface.CertificateScan.withInheritedLimit prepared.input proofSteps}

/-- 準備が成功すれば、検査器の入力は健全である。宣言材料と組み込みの表の全署名の支持は準備が形成した証拠から、
判定の健全性は同じ材料から作った表から得る。 -/
theorem prepare_sound {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepare input b s operators = .ok p) : p.input.Sound := by
  unfold prepare at h
  cases hp : prepareParts input b s operators with
  | error e => rw [hp] at h; cases h
  | ok x =>
    rw [hp] at h
    cases h
    exact x.sound

/-- 準備が成功すると、入力が読む全構成子の欄は形成・kind・変性を満たし、data の制約と公開境界も変性を満たす。 -/
theorem prepare_variance {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepare input b s operators = .ok p) : p.input.D.core.VarianceValid := by
  unfold prepare prepareParts at h
  cases hp : prepareCheckedParts false input b s operators with
  | error e => rw [hp] at h; cases h
  | ok x =>
    rw [hp] at h
    cases h
    exact x.data.valid

open Benitoite.Release.Refinement.Surface in
private theorem parts_entry (x : Parts) (program : Program) :
    CheckPreparation.prepare x.prepared.input program = ⟨x.prepared.input, program⟩ := by
  have inactive : CheckPreparation.enabled x.prepared.input.builtinSource = false := by
    simp [Parts.prepared, CheckPreparation.input, Materials.input, x.custom, CheckPreparation.enabled]
  simp [CheckPreparation.prepare, inactive]

/-- 交換の表は独自の表なので、実入口の準備（`CheckPreparation.prepare`）はどの本体も入力ごとそのまま返し、
準備後の入力も健全である。実入口の健全性（`CheckAccept.checkProgramAccepted_sound`）の前提の入力はこれで供給する。 -/
theorem prepare_entry {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepare input b s operators = .ok p)
    (program : Benitoite.Release.Refinement.Surface.Program) :
    Benitoite.Release.Refinement.Surface.CheckPreparation.prepare p.input program = ⟨p.input, program⟩ ∧
      (Benitoite.Release.Refinement.Surface.CheckPreparation.prepare p.input program).input.Sound := by
  unfold prepare at h
  cases hp : prepareParts input b s operators with
  | error e => rw [hp] at h; cases h
  | ok x =>
    rw [hp] at h
    cases h
    have same := parts_entry x program
    exact ⟨same, by rw [same]; exact x.sound⟩

open Benitoite.Release.Refinement.Surface in
theorem prepareCanonical_entry {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {p : Prepared}
    (h : prepareCanonical input b s operators = .ok p) :
    CheckPreparation.prepare p.input p.materials.program = ⟨p.input, p.materials.program⟩ ∧ p.input.Sound := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact ⟨parts_entry x.val x.val.prepared.materials.program, x.val.sound⟩

open Benitoite.Release.Refinement.Surface in
/-- 標準名へ写した交換表を使い、既存の実入口で全プログラムを検査する。 -/
def checkCanonical (input : Input) (b : BuiltinInput) (s : StdlibInput)
    (operators : List OperatorEntry) :
    Except String {p : Prepared // CheckAccept.checkProgramAccepted p.input p.accept p.materials.program = .ok () ∧
      CheckPreparation.prepare p.input p.materials.program = ⟨p.input, p.materials.program⟩ ∧ p.input.Sound} :=
  match hp : prepareCanonical input b s operators with
  | .error e => .error e
  | .ok p => match hc : CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error e => .error (reprStr e)
    | .ok () => .ok ⟨p, hc, prepareCanonical_entry hp⟩

private theorem prepareCanonical_parts {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    ∃ x : Parts, p = x.prepared := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact ⟨x.val, rfl⟩

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備で作った同じ材料が、宣言・本体・実装のメンバーの全名前を持つ。 -/
theorem prepareCanonical_names {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    CheckTables.NamesComplete p.input p.materials.program ∧
      CheckAccept.NamesComplete p.input p.materials.program ∧
      (∀ i id, p.materials.program.impls i = some id →
        CheckDeclarations.ImplNamesComplete p.input id) := by
  obtain ⟨x, rfl⟩ := prepareCanonical_parts h
  exact ⟨(parts_transfer_names x).1, (parts_transfer_names x).2,
    fun _ _ hi => parts_transfer_impl_names x hi⟩

open Benitoite.Release.Refinement.Surface in
/-- 本体の述語を解決した後の定義と実装にも、形成時の署名と実装対象型の支持が成り立つ。 -/
theorem prepareCanonical_signature_support {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    (∀ n d, p.materials.program.defs n = some d →
      d.toFunDecl.tel.Support (· ∈ p.input.formation.atoms)) ∧
    (∀ i id, p.materials.program.impls i = some id →
      id.target.Support (· ∈ p.input.formation.atoms) ∧
        ∀ s ev, id.supers s = some ev → CheckArguments.DictSupport p.input.formation.atoms ev) := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact ⟨fun _ _ found => parts_def_signature_support x.val found,
      fun i id found => ⟨parts_impl_target_support x.val found, x.supers rfl i id found⟩⟩

open Benitoite.Release.Refinement.Surface in
/-- 判定関数がある鍵では、利用者の定義と取得関数の lookup がともに空である。 -/
theorem prepareCanonical_tester_names {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    ∀ f c, p.materials.program.testers f = some c →
      p.materials.program.defs f = none ∧ p.materials.program.accessors f = none := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact x.testerNames rfl

open Benitoite.Release.Refinement.Surface in
/-- 正規名で準備した型・操作・クラス・外部の宣言は、核の宣言表の整形式を満たす。 -/
theorem prepareCanonical_types {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    p.materials.program.declarations.core.WellFormed := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact (x.formation rfl).types

open Benitoite.Release.Refinement.Surface in
/-- 準備した定義は、依存列と本体の支持を持つ。 -/
private theorem parts_def_support (x : Parts) (hb : BodiesSupport x) {n d}
    (h : x.prepared.materials.program.defs n = some d) : CheckDeclarations.DefSupport x.prepared.input d := by
  refine ⟨parts_def_signature_support x h, ?_⟩
  let resolve := PredicateProjectionCalls.resolveBlock (predicateRows x) x.materials.program
  change lookup (x.materials.defs.map (fun (key, defn) =>
    (key, {defn with body := resolve defn.body}))) n = some d at h
  have mapped := CheckTables.lookup_map (fun defn : Def => {defn with body := resolve defn.body})
    x.materials.defs n
  rw [mapped] at h
  obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp h
  exact parts_resolved_support x (hb.1 _ (CheckTables.lookup_mem found))

open Benitoite.Release.Refinement.Surface in
/-- 準備した実装のメソッドの本体は、準備した入力に対する支持を持つ。 -/
private theorem parts_impl_methods_support (x : Parts) (hb : BodiesSupport x) {i id}
    (h : x.prepared.materials.program.impls i = some id) :
    ∀ m body, id.methods m = some body → Check.BlockSupport x.prepared.input body := by
  obtain ⟨original, found, rfl⟩ := parts_impl_lookup x h
  intro m body hm
  have mem := CheckTables.lookup_mem hm
  simp only [resolveImpl, List.map_map, List.mem_map, Function.comp_def] at mem
  obtain ⟨row, hrow, same⟩ := mem
  cases same
  exact parts_resolved_support x (hb.2 _ (CheckTables.lookup_mem found) row hrow)

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備で作った同じ材料について、名前の全件性と、定義・実装の依存列・本体・辞書の支持が成り立つ。
本体の支持は、述語を解決した後の本体と、内部の述語の行を加えた入力の表について述べる。 -/
theorem prepareCanonical_support {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    CheckTables.NamesComplete p.input p.materials.program ∧
      CheckAccept.NamesComplete p.input p.materials.program ∧
      (∀ n d, p.materials.program.defs n = some d → CheckDeclarations.DefSupport p.input d) ∧
      (∀ i id, p.materials.program.impls i = some id →
        CheckDeclarations.ImplSupport p.input id ∧ CheckDeclarations.ImplNamesComplete p.input id) := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    have hb := x.bodies rfl
    exact ⟨(parts_transfer_names x.val).1, (parts_transfer_names x.val).2,
      fun _ _ found => parts_def_support x.val hb found,
      fun i id found => ⟨⟨parts_impl_target_support x.val found, parts_impl_methods_support x.val hb found,
        x.supers rfl i id found⟩, parts_transfer_impl_names x.val found⟩⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名で準備した表層のプログラムは整形式である。型・操作・クラス・外部の宣言表、関数の名前と署名、実装の見出しと
上位の辞書、取得関数、判定関数の欄と、関数と実装のメソッドの本体の有効範囲は、いずれも準備の検査から得る。 -/
theorem prepareCanonical_wellFormed {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    p.materials.program.WellFormed := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    have declared := x.formation rfl
    have bodyScoped := x.bodyScopes rfl
    refine ⟨declared.types, fun f d hf => ⟨(declared.defs f d hf).1, (declared.defs f d hf).2, bodyScoped.1 f d hf⟩,
      fun i id hi => ?_, declared.accessors, fun f c ht =>
      ⟨(x.testerNames rfl f c ht).1, (x.testerNames rfl f c ht).2, declared.testers f c ht⟩⟩
    have head := declared.impls i id hi
    exact ⟨head.1, head.2.1, head.2.2.1, head.2.2.2.1, head.2.2.2.2.1, head.2.2.2.2.2, bodyScoped.2 i id hi⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名での準備が成功すれば、同じ宣言列の完成表と標準 data の保存条件を得る。 -/
theorem prepareCanonical_data {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) (externals : List (ExternalKey × ExternalDecl)) :
    let P := linkProgram (StandardModel.program externals) p.input.opPrim p.materials.program
    (∃ T : StandardModel.DataTable P, p.input.B.sat = T.sat ∧
      ∃ added, T.declarations = StandardModel.declarations ++ added) ∧
      (∀ c cd, (StandardModel.program externals).cons c = some cd → P.cons c = some cd) ∧
      (∀ c cd, P.cons c = some cd → (StandardModel.program externals).HasData cd.data →
        (StandardModel.program externals).cons c = some cd) ∧
      (∀ d, (StandardModel.program externals).HasData d →
        P.dataInfo d = (StandardModel.program externals).dataInfo d) := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    let P := linkProgram (StandardModel.program externals) x.val.prepared.input.opPrim x.val.prepared.materials.program
    have same : x.val.prepared.input.D.core.SameTypes P := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    let T : StandardModel.DataTable P :=
      ⟨x.data.declarations, x.data.constructorNames, x.data.dataNames,
        same.cons.symm.trans x.data.cons_eq, x.data.converged, x.data.valid.sameTypes same⟩
    have hstandard := x.standard rfl
    exact ⟨⟨T, x.sat, hstandard.1⟩, hstandard.2 externals⟩

/-! ### 準備から結合と宣言の一致 -/

open Benitoite.Release.Refinement.Surface in
/-- 述語の解決は本体だけを替えるので、材料の宣言表（標準関数の宣言による補完を含む）を変えない。 -/
private theorem resolved_declarations (m : Materials) (rows : PredicateProjection.Table.Rows) :
    (resolveMaterials m rows).declarations = m.declarations := by
  let resolve := PredicateProjectionCalls.resolveBlock rows m.program
  have defs : (resolveMaterials m rows).program.defs =
      fun f => (m.program.defs f).map (fun d : Def => {d with body := resolve d.body}) := by
    funext f
    exact CheckTables.lookup_map (fun d : Def => {d with body := resolve d.body}) m.defs f
  have funs : (resolveMaterials m rows).program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl =
      m.program.lookupFun Def.toFunDecl (@accessorDecl) testerDecl := by
    funext f
    simp only [Program.lookupFun, defs]
    cases m.program.defs f <;> rfl
  have implSigs : (fun i => ((resolveMaterials m rows).program.impls i).map ImplDecl.toImplSig) =
      fun i => (m.program.impls i).map ImplDecl.toImplSig := by
    funext i
    change ((lookup ((m.impls.map (fun (key, impl) => (key, resolveImpl resolve impl))).map
      (fun (n, x) => (n, x.decl))) i).map ImplDecl.toImplSig) =
      (lookup (m.impls.map (fun (n, x) => (n, x.decl))) i).map ImplDecl.toImplSig
    rw [CheckTables.lookup_map, CheckTables.lookup_map, CheckTables.lookup_map]
    cases lookup m.impls i <;> rfl
  have program : (resolveMaterials m rows).program.declarations = m.program.declarations := by
    unfold Program.declarations Program.declarationsFor
    rw [funs, implSigs]
    all_goals rfl
  unfold Materials.declarations
  rw [program]
  all_goals rfl

open Benitoite.Release.Refinement.Surface in
/-- 宣言表に関数の宣言がない名前には、脱糖したプログラムの定義もない。 -/
private theorem desugar_defs_none {op} {p : Program} {f} (h : p.declarations.funs f = none) :
    (desugarProgram op p).defs f = none := by
  simp only [Program.declarations, Program.declarationsFor] at h
  simp only [desugarProgram]
  unfold Program.lookupFun at h ⊢
  cases hd : p.defs f with
  | some _ => simp [hd] at h
  | none =>
    cases ha : p.accessors f with
    | some ck =>
      obtain ⟨c, k⟩ := ck
      cases hc : p.cons c with
      | some _ => simp [hd, ha, hc] at h
      | none => simp [hc]
    | none =>
      cases ht : p.testers f with
      | none => simp
      | some c =>
        cases hc : p.cons c with
        | some _ => simp [hd, ha, ht, hc] at h
        | none => simp [hc]

open Benitoite.Release.Refinement.Surface in
/-- 脱糖したプログラムの定義の鍵は、通常の定義・取得関数・判定関数のいずれかの鍵である。 -/
private theorem desugar_defs_key {op} {p : Program} {f d} (h : (desugarProgram op p).defs f = some d) :
    (p.defs f).isSome = true ∨ (p.accessors f).isSome = true ∨ (p.testers f).isSome = true := by
  simp only [desugarProgram] at h
  unfold Program.lookupFun at h
  cases hd : p.defs f with
  | some _ => exact Or.inl rfl
  | none =>
    cases ha : p.accessors f with
    | some _ => exact Or.inr (Or.inl rfl)
    | none =>
      cases ht : p.testers f with
      | some _ => exact Or.inr (Or.inr rfl)
      | none => simp [hd, ha, ht] at h

open Benitoite.Release.Refinement.Surface in
private theorem isSome_lookup_key {α : Type} {xs : List (String × α)} {f : String}
    (h : (lookup xs f).isSome = true) : f ∈ xs.map Prod.fst := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact CheckTables.lookup_key hv

open Benitoite.Release.Refinement.Surface in
/-- 宣言表の関数の宣言は、脱糖したプログラムで同じ署名の定義を持つ（`declarationsFor_realizes` の関数の欄）。 -/
private theorem desugar_funs {op} {p : Program} {v : Benitoite.Release.CoverageView} {f fd}
    (hf : (p.declarationsFor v).funs f = some fd) :
    ∃ d, (desugarProgram op p).defs f = some d ∧ d.tparams = fd.tparams ∧
      d.neffs = fd.neffs ∧ d.names = fd.coreNames ∧ d.params = fd.coreParams ∧ d.ret = fd.ret ∧
      d.eff = fd.eff := by
  simp only [Program.declarationsFor, Program.lookupFun] at hf
  simp only [desugarProgram, Program.lookupFun]
  cases hd : p.defs f with
  | some d =>
    simp only [hd, Option.some.injEq] at hf ⊢
    subst hf
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [hd] at hf ⊢
    cases ha : p.accessors f with
    | none =>
      simp only [ha] at hf ⊢
      cases ht : p.testers f with
      | none => simp [ht] at hf
      | some c =>
        simp only [ht] at hf ⊢
        cases hc : p.cons c with
        | none => simp [hc] at hf
        | some cd =>
          simp only [hc, Option.map_some, Option.some.injEq] at hf ⊢
          subst hf
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some ck =>
      obtain ⟨c, k⟩ := ck
      simp only [ha] at hf ⊢
      cases hc : p.cons c with
      | none => simp [hc] at hf
      | some cd =>
        simp only [hc, Option.map_some, Option.some.injEq] at hf ⊢
        subst hf
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Benitoite.Release.Refinement.Surface in
/-- 外部宣言の整形式だけから、利用者自身の宣言が、核の本体と結合したプログラムで同じ署名を実現する。
`SurfaceLibrary.link_realizes` と同じ結論であり、本体の有効範囲を含む表層の整形式全体を前提にしない。 -/
theorem link_realizes_external {op} {p : Program} (base : Benitoite.Release.Refinement.Program)
    (he : p.declarations.core.ExternalWF) (v : Benitoite.Release.CoverageView) :
    (p.declarationsFor v).Realizes (linkProgram base op p) := by
  have types := declarationsFor_sameTypes op p v
  refine ⟨⟨types.cons, types.ops, types.effects, types.classes, types.externals, types.dataInfo⟩, ?_, ?_,
    (he.sameTypes (declarationsFor_sameTypes op p Benitoite.Release.closedView)).sameTypes
      (link_sameTypes base op p), ?_, ?_⟩
  · intro f fd hf
    obtain ⟨d, hd, rest⟩ := desugar_funs (op := op) hf
    exact ⟨d, link_lookup hd, rest⟩
  · intro i is hi
    simp only [Program.declarationsFor, Option.map_eq_some_iff] at hi
    obtain ⟨id, hid, rfl⟩ := hi
    exact ⟨desugarImpl op id, by simp [linkProgram, desugarProgram, hid], rfl, rfl, rfl, rfl⟩
  · intro f fd hf d hd
    obtain ⟨d0, hd0, _⟩ := desugar_funs (op := op) hf
    have same := link_lookup (base := base) hd0
    rw [hd] at same
    cases same
    exact desugarProgram_ranges hf hd0
  · intro i is hi id hid
    simp only [Program.declarationsFor, Option.map_eq_some_iff] at hi
    obtain ⟨id0, hid0, rfl⟩ := hi
    have hl : (linkProgram base op p).impls i = some (desugarImpl op id0) := by
      simp [linkProgram, desugarProgram, hid0]
    rw [hl] at hid
    cases hid
    rfl

open Benitoite.Release.Refinement.Surface in
/-- 準備した材料を脱糖したプログラムの定義の鍵は、照合した鍵の一覧にあり、核の本体の鍵・内部名・衝突名と分かれる。 -/
private theorem parts_separate (x : Parts) (link : LinkEvidence x.materials) {op f d}
    (h : (desugarProgram op x.prepared.materials.program).defs f = some d) : SeparateKey f := by
  apply link.keys
  simp only [programKeys, List.mem_append]
  rcases desugar_defs_key h with hd | ha | ht
  · have mem := isSome_lookup_key (xs := x.prepared.materials.defs) hd
    have same : x.prepared.materials.defs.map Prod.fst = x.materials.defs.map Prod.fst := by
      simp [Parts.prepared, resolveMaterials, List.map_map, Function.comp_def]
    exact Or.inl (Or.inl (same ▸ mem))
  · exact Or.inl (Or.inr (isSome_lookup_key (xs := x.materials.accessors) ha))
  · exact Or.inr (isSome_lookup_key (xs := x.materials.testers) ht)

open Benitoite.Release.Refinement in
private theorem standard_ops_none (externals : List (R.ExternalKey × R.ExternalDecl)) (o : String) :
    (StandardModel.program externals).ops o = none := rfl

open Benitoite.Release.Refinement in
private theorem standard_effects_none (externals : List (R.ExternalKey × R.ExternalDecl)) (l : String) :
    (StandardModel.program externals).effects l = none := rfl

open Benitoite.Release.Refinement in
private theorem standard_classes_none (externals : List (R.ExternalKey × R.ExternalDecl)) (c : String) :
    (StandardModel.program externals).classes c = none := rfl

open Benitoite.Release.Refinement in
private theorem standard_impls_none (externals : List (R.ExternalKey × R.ExternalDecl)) (i : String) :
    (StandardModel.program externals).impls i = none := rfl

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名の準備が成功すれば、準備した材料を保持した核の本体と結合したプログラム `P`（外部宣言の表は準備した材料の
表）について、次の三つが成り立つ。(1) 検査器の宣言表は材料の宣言表を拡張する（`CheckTables.Extends`）。(2) 検査器の
宣言表は `P` で実現する。利用者の宣言は脱糖した定義が、標準関数の宣言は同じ鍵の核の本体が実現する（`Realizes`）。
外部宣言は、利用者の data を含む `P` の宣言表の上で整形式である（`Realizes.externalWF`）。(3) `P` は合成プログラムを
含む（`StandardModel.Includes`）。 -/
theorem prepareCanonical_realizes {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    let externals := p.materials.program.externals
    let P := linkProgram (StandardModel.program externals) p.input.opPrim p.materials.program
    CheckTables.Extends p.input.D p.materials.program.declarations ∧ p.input.D.Realizes P ∧
      StandardModel.Includes externals P := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    intro externals P
    have link := x.linking rfl
    have declared := x.formation rfl
    have preserved := (x.standard rfl).2 externals
    -- 準備した入力の宣言表は、述語を解決した材料の宣言表である。
    have hD : x.val.prepared.input.D = x.val.prepared.materials.declarations :=
      (resolved_declarations x.val.materials (predicateRows x.val)).symm
    have own := link_realizes_external (op := x.val.prepared.input.opPrim) (StandardModel.program externals)
      declared.types.external Benitoite.Release.closedView
    have linked : ∀ f, P.defs f =
        ((desugarProgram x.val.prepared.input.opPrim x.val.prepared.materials.program).defs f).orElse
          (fun _ => (StandardModel.program externals).defs f) := fun _ => rfl
    have trustedImpls : x.val.prepared.materials.trustedImpls = [] := link.noTrustedImpls
    refine ⟨by rw [hD]; exact Materials.extends _ x.val.base, ?_, ?_⟩
    · rw [hD]
      refine ⟨own.types, ?_, ?_, own.externalWF, ?_, ?_⟩
      · intro f fd hf
        change (x.val.prepared.materials.program.declarations.funs f).or
          (lookup x.val.prepared.materials.trustedFuns f) = some fd at hf
        cases hu : x.val.prepared.materials.program.declarations.funs f with
        | some fd' =>
          rw [hu] at hf
          cases hf
          exact own.funs f _ hu
        | none =>
          rw [hu] at hf
          obtain ⟨d, found, h1, h2, h3, h4, h5, h6, _⟩ := link.trusted (f, fd) (CheckTables.lookup_mem hf)
          refine ⟨d, ?_, h1, h2, h3, h4, h5, h6⟩
          rw [linked, desugar_defs_none hu]
          exact found
      · intro i is hi
        change (x.val.prepared.materials.program.declarations.impls i).or
          (lookup x.val.prepared.materials.trustedImpls i) = some is at hi
        rw [trustedImpls] at hi
        cases hu : x.val.prepared.materials.program.declarations.impls i with
        | some is' =>
          rw [hu] at hi
          cases hi
          exact own.impls i _ hu
        | none =>
          rw [hu] at hi
          cases hi
      · intro f fd hf d hd
        change (x.val.prepared.materials.program.declarations.funs f).or
          (lookup x.val.prepared.materials.trustedFuns f) = some fd at hf
        cases hu : x.val.prepared.materials.program.declarations.funs f with
        | some fd' =>
          rw [hu] at hf
          cases hf
          exact own.ranges f _ hu d hd
        | none =>
          rw [hu] at hf
          obtain ⟨d', found, _, _, _, _, _, _, ranges⟩ := link.trusted (f, fd) (CheckTables.lookup_mem hf)
          rw [linked, desugar_defs_none hu] at hd
          have same : d = d' := Option.some.inj (hd.symm.trans found)
          subst same
          exact ranges
      · intro i is hi id hid
        change (x.val.prepared.materials.program.declarations.impls i).or
          (lookup x.val.prepared.materials.trustedImpls i) = some is at hi
        rw [trustedImpls] at hi
        cases hu : x.val.prepared.materials.program.declarations.impls i with
        | some is' =>
          rw [hu] at hi
          cases hi
          exact own.implRanges i _ hu id hid
        | none =>
          rw [hu] at hi
          cases hi
    · refine ⟨⟨?_, preserved.1, ?_, ?_, ?_, ?_, ?_, rfl, preserved.2.1, preserved.2.2, fun _ _ h => absurd h (by rw [show (StandardModel.program externals).logic = [] from rfl]; simp)⟩, ?_, ?_⟩
      · -- 核の本体の鍵には利用者の定義がないので、結合は核の本体を返す。
        intro f d hd
        rw [linked]
        cases hu : (desugarProgram x.val.prepared.input.opPrim x.val.prepared.materials.program).defs f with
        | none => exact hd
        | some d' =>
          have separate := (parts_separate x.val link hu).1
          have standard : (StandardModel.program []).defs f = some d := hd
          rw [standard] at separate
          cases separate
      · intro o od ho
        rw [standard_ops_none] at ho
        cases ho
      · intro l os hl
        rw [standard_effects_none] at hl
        cases hl
      · intro c cd hc
        rw [standard_classes_none] at hc
        cases hc
      · intro i id hi
        rw [standard_impls_none] at hi
        cases hi
      · intro d info hi
        have owner : (StandardModel.program externals).HasData d := Or.inr (by rw [hi]; rfl)
        exact (preserved.2.2 d owner).trans hi
      · intro f d hnone hd
        rw [linked] at hd
        cases hu : (desugarProgram x.val.prepared.input.opPrim x.val.prepared.materials.program).defs f with
        | none =>
          rw [hu] at hd
          change (StandardModel.program externals).defs f = some d at hd
          rw [hnone] at hd
          cases hd
        | some d' =>
          have separate := (parts_separate x.val link hu).2.1
          intro starts
          rw [separate] at starts
          cases starts
      · intro n hn
        rw [linked]
        cases hu : (desugarProgram x.val.prepared.input.opPrim x.val.prepared.materials.program).defs n with
        | none => exact (StandardModel.Includes.refl externals).publicCollisions n hn
        | some d' => exact absurd hn (parts_separate x.val link hu).2.2

private theorem checkCanonical_parts {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    ∃ x : Parts, entry.val = x.prepared := by
  unfold checkCanonical at h
  split at h
  · contradiction
  · rename_i p hp
    split at h
    · contradiction
    · cases h
      exact prepareCanonical_parts hp

/-- 正規名の準備の成功値は、形成の証拠（`CheckedParts`）を持つ部品から作った値である。 -/
private theorem prepareCanonical_checked {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    ∃ x : CheckedParts true, p = x.val.prepared := by
  unfold prepareCanonical at h
  cases formed : prepareCheckedParts true input b s operators with
  | error e => rw [formed] at h; cases h
  | ok x =>
    rw [formed] at h
    cases h
    exact ⟨x, rfl⟩

/-- 正規名の準備が成功すると、入力が読む全構成子の欄は形成・kind・変性を満たす（`prepare_variance` と同じ）。 -/
theorem prepareCanonical_variance {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : p.input.D.core.VarianceValid := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  exact x.data.valid

private theorem checkCanonical_checked {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    ∃ x : CheckedParts true, entry.val = x.val.prepared := by
  unfold checkCanonical at h
  split at h
  · contradiction
  · rename_i p hp
    split at h
    · contradiction
    · cases h
      exact prepareCanonical_checked hp

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、本体の写しが扱う組込み（`reflectPrimResultSlots`）の署名の結果の sort は、写しの結果の
sort と同じである。準備の前の検査器の表は静的な完成表と型付けの七射影が一致し、その表は写しの扱う名前（全て合成の
名前）で標準の署名を引く。準備が重ねる内部行は接頭辞 `%Predicate.` の名前だけである。 -/
theorem prepareCanonical_reflectPrim {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectPrimInputsAgree p.input := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  have hbase : ReflectPrimTableAgree x.val.base.B := by
    intro name slot sig hn hs
    rw [(x.static rfl).sig] at hs
    exact CompletionAgreement.staticBuiltins_reflectPrim x.assumed x.data name slot sig hn hs
  show ReflectPrimTableAgree x.val.prepared.input.B
  rw [parts_prepared_builtins, ← parts_base_builtins]
  refine ReflectPrimTableAgree.overlay hbase (List.all_eq_true.mpr fun pair member => ?_)
  simp only [predicateRows] at member
  exact PredicateRowCollection.collectAvoid_prefix member

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、本体の写しが扱う組込みの署名は、結果の型の形の判定（`reflectPrimRetOk`）を通る。準備の前の
検査器の表は静的な完成表と型付けの七射影が一致し、その表は写しの扱う名前（全て合成の名前）で標準の署名を引く。準備が
重ねる内部行は接頭辞 `%Predicate.` の名前だけである。 -/
theorem prepareCanonical_reflectPrimRet {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectPrimRetInputsAgree p.input := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  have hbase : ReflectPrimRetAgree x.val.base.B := by
    intro name slot sig hn hs
    rw [(x.static rfl).sig] at hs
    exact CompletionAgreement.staticBuiltins_reflectPrimRet x.assumed x.data name slot sig hn hs
  show ReflectPrimRetAgree x.val.prepared.input.B
  rw [parts_prepared_builtins, ← parts_base_builtins]
  refine ReflectPrimRetAgree.overlay hbase (List.all_eq_true.mpr fun pair member => ?_)
  simp only [predicateRows] at member
  exact PredicateRowCollection.collectAvoid_prefix member

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、演算子の表が本体の写しの扱う演算子に選ぶ組込みの署名の結果の sort は、写しの結果の sort と
同じである。準備は被演算子の型を形成した演算子の項目を、述語の上書きの前の組込みの表に照らした。準備が重ねる内部行は
接頭辞 `%Predicate.` の名前だけで、演算子の表は変えない。 -/
theorem prepareCanonical_reflectOp {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectOpInputsAgree p.input := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  show ReflectOpTableAgree x.val.base.opPrim x.val.prepared.input.B
  rw [parts_prepared_builtins]
  refine ReflectOpTableAgree.overlay (x.ops rfl) (List.all_eq_true.mpr fun pair member => ?_)
  simp only [predicateRows] at member
  exact PredicateRowCollection.collectAvoid_prefix member

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、演算子の表が本体の写しの扱う演算子に選ぶ組込みの全ての署名は、結果の型と仮引数の型の
sort の判定（`reflectOpRetOk`）を通る。準備は演算子の項目の署名を照らした。重ねる内部行は接頭辞 `%Predicate.` の名前だけで
ある。 -/
theorem prepareCanonical_reflectOpRet {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectOpRetInputsAgree p.input := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  show ReflectOpRetAgree x.val.base.opPrim x.val.prepared.input.B
  rw [parts_prepared_builtins]
  refine ReflectOpRetAgree.overlay (x.ops rfl) (x.opsRet rfl) (List.all_eq_true.mpr fun pair member => ?_)
  simp only [predicateRows] at member
  exact PredicateRowCollection.collectAvoid_prefix member

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、演算子の表と組込みの表は文字列の連結の対応を満たす。準備は加算の項目の署名を照らした。
重ねる内部行は接頭辞 `%Predicate.` の名前だけである。 -/
theorem prepareCanonical_strAdd {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectStrAddInputsAgree p.input := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  show ReflectStrAddAgree x.val.base.opPrim x.val.prepared.input.B
  rw [parts_prepared_builtins]
  refine ReflectStrAddAgree.overlay (x.opsStrAdd rfl) (List.all_eq_true.mpr fun pair member => ?_)
  simp only [predicateRows] at member
  exact PredicateRowCollection.collectAvoid_prefix member

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、組込みの表は本体の写しが扱う全ての組込みの名前に署名を持つ。準備の前の検査器の表は静的な
完成表と型付けの七射影が一致し、その表は写しの扱う名前（全て合成の名前）で標準の署名を引く。準備が重ねる内部行は署名を
置き換えるだけで、名前を表から除かない。 -/
theorem prepareCanonical_reflectPrim_sig {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    ∀ name ∈ reflectPrimNames, ∃ sg, p.input.B.sig name = some sg := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  intro name member
  have hall : ∀ b ∈ reflectPrimNames, (reflectPrimResultSlot b).isSome = true := by decide
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (hall name member)
  obtain ⟨sg, hsg⟩ := CompletionAgreement.staticBuiltins_reflectPrim_sig x.assumed x.data hslot
  show ∃ sg, x.val.prepared.input.B.sig name = some sg
  rw [parts_prepared_builtins, ← parts_base_builtins]
  change ∃ sg, (match (predicateRows x.val).lookup name with
    | some row => some row.signature | none => x.val.base.B.sig name) = some sg
  cases (predicateRows x.val).lookup name with
  | some row => exact ⟨_, rfl⟩
  | none =>
    rw [(x.static rfl).sig]
    exact ⟨sg, hsg⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、幅を広げる変換の名前の型付けの宣言は、結果の型が整数の sort を持つ。宣言の表は結合した
核のプログラムと対応し（`Declarations.Realizes`）、その核のプログラムは標準の本体を含む（`StandardModel.Includes`）ので、
宣言の結果の型は標準の本体（`reflectWideningNames_core`）の結果の型である。 -/
theorem prepareCanonical_widenings {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    ∀ f ∈ Benitoite.Release.Refinement.Surface.reflectWideningNames,
      ∀ d : Benitoite.Release.Refinement.Surface.FunDecl, p.input.D.funs f = some d →
        d.ret.reflectSlot = .fixed .integer := by
  have hr := prepareCanonical_realizes h
  dsimp only at hr
  obtain ⟨-, realizes, includes⟩ := hr
  intro f hf d hd
  simp only [Benitoite.Release.Refinement.Surface.reflectWideningNames, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  subst hf
  obtain ⟨d', hd', -, -, -, -, hret, -⟩ := realizes.funs _ d hd
  have hstd := includes.extends_.defs _ _ (StandardModel.body_lookup p.materials.program.externals .b068)
  have hkey : StandardModel.Body.b068.key = StandardAliasBodies.API.UnsignedInteger8_toInteger.name := rfl
  rw [hkey, hd'] at hstd
  cases hstd
  rw [← hret]
  rfl

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名の準備の入力では、幅を広げる変換の名前の型付けの宣言は、形の判定（`reflectWidenDeclOk`）を通る。宣言のコアの
仮引数の型と結果の型は標準の本体の仮引数の型と結果の型である（`prepareCanonical_widenings` と同じ道筋）。 -/
theorem prepareCanonical_widenDecls {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : ReflectWidenDeclsAgree p.input.D := by
  have hr := prepareCanonical_realizes h
  dsimp only at hr
  obtain ⟨-, realizes, includes⟩ := hr
  intro f hf d hd
  simp only [reflectWideningNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  obtain ⟨d', hd', -, -, -, hparams, hret, -⟩ := realizes.funs _ d hd
  have hstd := includes.extends_.defs _ _ (StandardModel.body_lookup p.materials.program.externals .b068)
  have hkey : StandardModel.Body.b068.key = StandardAliasBodies.API.UnsignedInteger8_toInteger.name := rfl
  rw [hkey, hd'] at hstd
  cases hstd
  unfold reflectWidenDeclOk
  rw [← hparams, ← hret]
  rfl

open Benitoite.Release.Refinement.Surface in
/-- 正規名の準備が成功すれば、準備した検査器の表は、どの核プログラムについても値の改名・置換の四条件
（`Builtins.ValueAssumptions`）を満たす。型の制約とカタログから形成した仮定側の許容は骨格を読む。合成側の許容の
保存には `StandardModel.admits_rename_with` と `StandardModel.admits_values_with` を使う。生成した内部行の許容は
型引数の個数を読む。 -/
theorem prepareCanonical_values {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) (P : Benitoite.Release.Refinement.Program) :
    Benitoite.Release.Refinement.Builtins.ValueAssumptions P p.input.B := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  exact x.values P

/-- 正規名の準備は、資源表から要求とポートを返す二つの照会の署名を照合する。 -/
theorem prepareCanonical_resource_queries {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) :
    CompletionAgreement.ResourceQueryShapes p.input.B.sig := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  exact x.resourceQueries rfl

/-- 実入口で受理した入力の検査器の表も、`prepareCanonical_values` の四条件を満たす。 -/
theorem checkCanonical_values {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) (P : Benitoite.Release.Refinement.Program) :
    Benitoite.Release.Refinement.Builtins.ValueAssumptions P entry.val.input.B := by
  obtain ⟨x, same⟩ := checkCanonical_checked h
  rw [same]
  exact x.values P

open Benitoite.Release.Refinement.Surface in
/-- 実入口で受理した入力の材料にも、`prepareCanonical_support` の名前の全件性と支持が成り立つ。 -/
theorem checkCanonical_support {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    CheckTables.NamesComplete entry.val.input entry.val.materials.program ∧
      CheckAccept.NamesComplete entry.val.input entry.val.materials.program ∧
      (∀ n d, entry.val.materials.program.defs n = some d → CheckDeclarations.DefSupport entry.val.input d) ∧
      (∀ i id, entry.val.materials.program.impls i = some id →
        CheckDeclarations.ImplSupport entry.val.input id ∧ CheckDeclarations.ImplNamesComplete entry.val.input id) := by
  unfold checkCanonical at h
  split at h
  · contradiction
  · rename_i p hp
    split at h
    · contradiction
    · cases h
      exact prepareCanonical_support hp

open Benitoite.Release.Refinement.Surface in
/-- 受理した入力から、内部の述語に割り当てた鍵と署名の同じ表を得る。
完成側の登録には `PredicateProjection.Table.names` と `lookup_signature` を使う。 -/
theorem checkCanonical_predicate_rows {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    ∃ base, ∃ rows : PredicateProjection.Table.Rows,
      entry.val.input.builtinSource = .resolved base rows ∧
      ∀ name row, PredicateProjection.Table.lookup rows name = some row →
        entry.val.input.B.sig name = some row.signature := by
  obtain ⟨x, same⟩ := checkCanonical_parts h
  rw [same]
  refine ⟨x.base.builtinSource, predicateRows x, rfl, ?_⟩
  intro name row found
  change (match (predicateRows x).lookup name with
    | some r => some r.signature | none => x.base.B.sig name) = some row.signature
  change (predicateRows x).lookup name = some row at found
  rw [found]

open Benitoite.Release.Refinement.Surface in
/-- 受理した入力の検査器の表は、交換の表 `base` に、本体から収集した内部行 `rows` を重ねた表である
（`Check.predicateOverlay`）。生成した鍵は標準の名前の一覧のどの区分とも交わらず（`Rows.Fresh`）、交換の表の名前とも
交わらない。したがって、行のある鍵では検査器の表と、同じ行を登録した完成側の表（`PredicateProjection.Table.builtins`）が
同じ署名を引き、行のない鍵では検査器の表が交換の表の署名をそのまま引く。完成側の名前の一覧の整形式は
`PredicateProjection.Table.names_wf_of_fresh` で得る。 -/
theorem checkCanonical_predicate_lookup {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    ∃ base : Benitoite.Release.Refinement.Builtins, ∃ ranges : Check.RangeAdmission base,
    ∃ rows : PredicateProjection.Table.Rows,
      entry.val.input.builtinSource = .resolved (.checkedCustom base ranges) rows ∧
      (∃ (q : Check.Input) (program : Benitoite.Release.Refinement.Surface.Program)
          (forbidden : List Benitoite.Release.PrimName),
        rows = PredicateRowCollection.collectAvoid program (CheckPreparation.sources q program) forbidden) ∧
      rows.Fresh ∧
      (∀ name row, PredicateProjection.Table.lookup rows name = some row →
        entry.val.input.B.sig name = some row.signature ∧ base.sig name = none ∧
        ∀ {P : Benitoite.Release.Refinement.Program} (T : Benitoite.Release.Refinement.StandardModel.DataTable P),
          (PredicateProjection.Table.builtins T rows).sig name = some row.signature) ∧
      (∀ name, PredicateProjection.Table.lookup rows name = none → entry.val.input.B.sig name = base.sig name) := by
  obtain ⟨x, same⟩ := checkCanonical_checked h
  rw [same]
  have fresh : (predicateRows x.val).Fresh := PredicateProjection.Table.collectAvoid_fresh _ _ _
  have baseB := parts_base_builtins x.val
  refine ⟨x.val.table, x.val.rangeAdmission, predicateRows x.val, ?_, ⟨_, _, _, rfl⟩, fresh, ?_, ?_⟩
  · show Check.BuiltinSource.resolved x.val.base.builtinSource (predicateRows x.val) = _
    rw [x.val.custom]
  · intro name row found
    refine ⟨?_, ?_, fun T => PredicateProjection.Table.lookup_signature_of_fresh T fresh found⟩
    · change (predicateRows x.val).lookup name = some row at found
      show (match (predicateRows x.val).lookup name with
        | some r => some r.signature | none => x.val.base.B.sig name) = some row.signature
      rw [found]
    · have member := Benitoite.Release.Refinement.ScopeSignatures.lookup_mem found
      simp only [predicateRows] at member
      have avoided := PredicateRowCollection.collectAvoid_fresh member
      rw [← baseB]
      cases signature : x.val.base.B.sig name with
      | none => rfl
      | some sg => exact absurd (List.mem_append.mpr (Or.inr (x.domain name sg signature))) avoided
  · intro name absent
    change (predicateRows x.val).lookup name = none at absent
    show (match (predicateRows x.val).lookup name with
      | some r => some r.signature | none => x.val.base.B.sig name) = x.val.table.sig name
    rw [absent, baseB]

open Benitoite.Release.Refinement.Surface in
/-- 標準名での実入口の受理と本体の支持から、補完を要しないプログラムを完成表の型付けへ移す。 -/
theorem checkCanonical_typed_complete {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {entry}
    (_accepted : checkCanonical input b s operators = .ok entry)
    (names : CheckTables.NamesComplete entry.val.input entry.val.materials.program)
    (defs : ∀ n d, entry.val.materials.program.defs n = some d →
      CheckDeclarations.DefSupport entry.val.input d)
    (impls : ∀ i d, entry.val.materials.program.impls i = some d →
      CheckDeclarations.ImplSupport entry.val.input d)
    (members : ∀ i d, entry.val.materials.program.impls i = some d →
      CheckDeclarations.ImplNamesComplete entry.val.input d)
    (acceptNames : CheckAccept.NamesComplete entry.val.input entry.val.materials.program)
    (decls : entry.val.input.D = entry.val.materials.program.declarations)
    (wellFormed : entry.val.materials.program.WellFormed)
    (values : Benitoite.Release.Refinement.Builtins.ValueAssumptions
      (desugarProgram entry.val.input.opPrim entry.val.materials.program) entry.val.input.B)
    (L : Benitoite.Release.Refinement.StandardModel.NameLists)
    (T : Benitoite.Release.Refinement.StandardModel.DataTable
      (desugarProgram entry.val.input.opPrim entry.val.materials.program))
    (A : Benitoite.Release.Refinement.StandardModel.AssumedTable)
    (reads : CompletionAgreement.Reads)
    (locality : reads.Local (desugarProgram entry.val.input.opPrim entry.val.materials.program))
    (agreement : reads.Agrees entry.val.input.B (Benitoite.Release.Refinement.StandardModel.complete L T A)) :
    (desugarProgram entry.val.input.opPrim entry.val.materials.program).WellTyped
      (Benitoite.Release.Refinement.StandardModel.complete L T A) ∧
      CheckAccept.Accepted entry.val.accept entry.val.input entry.val.materials.program := by
  have same := entry.property.2.1
  have sound := entry.property.2.2
  have accepted := CheckAccept.checkProgramAccepted_empty
    (q := entry.val.input) (p := entry.val.materials.program)
    (by simpa only [same] using sound) (by simpa only [same] using names)
    (by simpa only [same] using defs) (by simpa only [same] using impls)
    (by simpa only [same] using members) (by simpa only [same] using decls) acceptNames entry.property.1
  rw [same] at accepted
  exact ⟨CompletionAgreement.typed_complete L T A locality agreement
    (desugar_typed wellFormed accepted.1 values).2.1, accepted.2⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 標準名の実入口が受理した追加本体を、保持した標準本体と完成表の下で結合する。 -/
theorem checkCanonical_linked_complete {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {entry}
    (_accepted : checkCanonical input b s operators = .ok entry)
    (names : CheckTables.NamesComplete entry.val.input entry.val.materials.program)
    (defs : ∀ n d, entry.val.materials.program.defs n = some d → CheckDeclarations.DefSupport entry.val.input d)
    (impls : ∀ i d, entry.val.materials.program.impls i = some d → CheckDeclarations.ImplSupport entry.val.input d)
    (members : ∀ i d, entry.val.materials.program.impls i = some d →
      CheckDeclarations.ImplNamesComplete entry.val.input d)
    (acceptNames : CheckAccept.NamesComplete entry.val.input entry.val.materials.program)
    (extension : CheckTables.Extends entry.val.input.D entry.val.materials.program.declarations)
    (wellFormed : entry.val.materials.program.WellFormed)
    {externals} {P : Benitoite.Release.Refinement.Program}
    (linked : P = linkProgram (StandardModel.program externals) entry.val.input.opPrim entry.val.materials.program)
    (realizes : entry.val.input.D.Realizes P) (values : Builtins.ValueAssumptions P entry.val.input.B)
    {L : StandardModel.NameLists} (wf : L.WF) (T : StandardModel.DataTable P)
    {A : StandardModel.AssumedTable} (completion : StandardModel.Completion L T A)
    (includes : StandardModel.Includes externals P)
    {reads : CompletionAgreement.Reads}
    (sourceLocal : reads.LocalAdditions (StandardModel.program externals) P entry.val.input.B)
    (targetLocal : reads.LocalAdditions (StandardModel.program externals) P (StandardModel.complete L T A))
    (agreement : reads.Agrees entry.val.input.B (StandardModel.complete L T A)) :
    P.WellTyped (StandardModel.complete L T A) ∧
      CheckAccept.Accepted entry.val.accept entry.val.input entry.val.materials.program := by
  subst P
  have same := entry.property.2.1
  have sound := entry.property.2.2
  have accepted := CheckAccept.checkProgramAccepted_sound
    (q := entry.val.input) (p := entry.val.materials.program)
    (by simpa only [same] using sound) (by simpa only [same] using names)
    (by simpa only [same] using defs) (by simpa only [same] using impls)
    (by simpa only [same] using members) (by simpa only [same] using extension) acceptNames entry.property.1
  rw [same] at accepted
  have added := link_additions _ wellFormed accepted.1 realizes values
  have typed := CompletionAgreement.additions_complete L T A sourceLocal targetLocal agreement added
  exact ⟨(StandardModel.included_premises wf T includes completion realizes.externalWF typed).2.1, accepted.2⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 結合と弱化の前提を受け取る移送の補題。受理された本体の名前の全件性は準備から得る。閉包による移送には、
静的な欄の一致と両方の表の弱化を使う。 -/
theorem checkCanonical_linked_transfer {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (defs : ∀ n d, entry.val.materials.program.defs n = some d → CheckDeclarations.DefSupport entry.val.input d)
    (impls : ∀ i d, entry.val.materials.program.impls i = some d → CheckDeclarations.ImplSupport entry.val.input d)
    (members : ∀ i d, entry.val.materials.program.impls i = some d →
      CheckDeclarations.ImplNamesComplete entry.val.input d)
    (extension : CheckTables.Extends entry.val.input.D entry.val.materials.program.declarations)
    (wellFormed : entry.val.materials.program.WellFormed)
    {externals} {P : Benitoite.Release.Refinement.Program}
    (linked : P = linkProgram (StandardModel.program externals) entry.val.input.opPrim entry.val.materials.program)
    (realizes : entry.val.input.D.Realizes P) (values : Builtins.ValueAssumptions P entry.val.input.B)
    {L : StandardModel.NameLists} (wf : L.WF) (T : StandardModel.DataTable P)
    {A : StandardModel.AssumedTable} (completion : StandardModel.Completion L T A)
    (includes : StandardModel.Includes externals P)
    {reads : CompletionAgreement.Reads}
    (sourceLocal : reads.LocalAdditions (StandardModel.program externals) P entry.val.input.B)
    (targetLocal : reads.LocalAdditions (StandardModel.program externals) P (StandardModel.complete L T A))
    (agreement : reads.Agrees entry.val.input.B (StandardModel.complete L T A)) :
    P.WellTyped (StandardModel.complete L T A) ∧
      CheckAccept.Accepted entry.val.accept entry.val.input entry.val.materials.program := by
  obtain ⟨x, formed⟩ := checkCanonical_parts accepted
  have names := parts_transfer_names x
  rw [← formed] at names
  exact checkCanonical_linked_complete accepted names.1 defs impls members names.2 extension wellFormed
    linked realizes values wf T completion includes sourceLocal targetLocal agreement

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 実入口で受理した入力にも、`prepareCanonical_realizes` の三つの結論が成り立つ。 -/
theorem checkCanonical_realizes {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    let externals := entry.val.materials.program.externals
    let P := linkProgram (StandardModel.program externals) entry.val.input.opPrim entry.val.materials.program
    CheckTables.Extends entry.val.input.D entry.val.materials.program.declarations ∧ entry.val.input.D.Realizes P ∧
      StandardModel.Includes externals P := by
  unfold checkCanonical at h
  split at h
  · contradiction
  · rename_i p hp
    split at h
    · contradiction
    · cases h
      exact prepareCanonical_realizes hp

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 受理した入力の完成に使う宣言列、仮定側の静的な欄、内部行は準備で得たものを使う。 -/
structure CanonicalBasis (p : Prepared) where
  data : StandardModel.DataTable
    (linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program)
  assumed : CompletionAgreement.StaticAssumed
  catalog : assumed.Catalog
  rows : PredicateProjection.Table.Rows
  valid : rows.Valid
    (linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program)
  fields : p.input.B.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed rows data)
  effectKinds : p.input.B.effKind = (CompletionAgreement.staticBuiltins assumed rows data).effKind
  assumedRows : ∀ name ∈ StandardModel.nameLists.assumed, ∀ s, p.input.B.sig name = some s →
    CompletionAgreement.AssumedRowShape p.input.B name s ∧
      StandardModel.AdmitsSatWith
        (Benitoite.Release.dataSummaries (data.declarations.map StandardKeyTyping.DataDecl.summaryInput)) s
  signatureScopes : ∀ name s, p.input.B.sig name = some s →
    s.Scoped (linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program)
  source : ∃ base : Builtins, ∃ ranges : Check.RangeAdmission base,
    p.input.builtinSource = .resolved (.checkedCustom base ranges) rows ∧
    base.TypingFieldsEq (CompletionAgreement.staticBuiltins assumed [] data) ∧
    ∀ name row, PredicateProjection.Table.lookup rows name = some row → base.sig name = none

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 七射影は全ての名前と引数で一致する。型と効果の移送は入力が参照する名前に制限しない。 -/
noncomputable def checkCanonical_basis {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) : CanonicalBasis entry.val :=
  Classical.choice (by
    obtain ⟨x, same⟩ := checkCanonical_checked h
    rw [same]
    let ext := x.val.prepared.materials.program.externals
    let P := linkProgram (StandardModel.program ext) x.val.prepared.input.opPrim x.val.prepared.materials.program
    have types : x.val.prepared.input.D.core.SameTypes P := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    let data : StandardModel.DataTable P :=
      ⟨x.data.declarations, x.data.constructorNames, x.data.dataNames,
        types.cons.symm.trans x.data.cons_eq, x.data.converged, x.data.valid.sameTypes types⟩
    have fresh : (predicateRows x.val).Fresh := PredicateProjection.Table.collectAvoid_fresh _ _ _
    have fields := CompletionAgreement.overlay_fields x.assumed fresh x.data (x.static rfl)
    have signatureScope (name : String) (sg : PrimSig) (found : x.val.prepared.input.B.sig name = some sg) :
        sg.Scoped P := by
      have formed := x.primScopes rfl name sg found
      exact ⟨formed.names, formed.source, formed.kinds.sameTypes types, formed.sorted,
        formed.declared.sameTypes types, formed.operation⟩
    let source := x.val.materials.program
    let q := x.val.materials.input x.val.base
    let forbidden := PredicateGeneratedNames.forbidden q source ++ x.val.builtinNames
    have original := x.sourceFormation rfl
    have valid : (predicateRows x.val).Valid P :=
      PredicateSimulation.collected_valid_of_formation source q (CheckPreparation.sources q source)
        forbidden original.types original.accessors ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ signatureScope
    refine ⟨⟨data, x.assumed, x.catalog, predicateRows x.val, valid, ?_, ?_, ?_, signatureScope, ?_⟩⟩
    · exact ⟨fields.sig, fields.sat, fields.ranges, fields.resources, fields.kinds, fields.content, fields.effects⟩
    · exact x.effectKinds rfl (predicateRows x.val)
    · intro name member sg found
      have baseSig : x.val.base.B.sig name = some sg := by
        change (Check.predicateOverlay x.val.base.B (predicateRows x.val)).sig name = some sg at found
        rw [PredicateProjection.Table.overlay_lookup] at found
        cases selected : (predicateRows x.val).lookup name with
        | none =>
          change PredicateProjection.Table.lookup (predicateRows x.val) name = none at selected
          rw [selected] at found
          exact found
        | some row =>
          have separate := fresh name row (ScopeSignatures.lookup_mem selected)
          simp only [StandardModel.NameLists.assumed, List.mem_append, or_assoc] at member
          rcases member with delta | io | state
          · exact (separate.2.2.2.2 delta).elim
          · exact (separate.2.1 io).elim
          · exact (separate.2.2.1 state).elim
      have info := x.assumedRows rfl name member sg baseSig
      exact ⟨info.1.of_fields rfl rfl rfl, info.2⟩
    · refine ⟨x.val.table, x.val.rangeAdmission, ?_, ?_, ?_⟩
      · show Check.BuiltinSource.resolved x.val.base.builtinSource (predicateRows x.val) = _
        rw [x.val.custom]
      · rw [← parts_base_builtins x.val]
        have originalFields := x.static rfl
        exact ⟨originalFields.sig, originalFields.sat, originalFields.ranges, originalFields.resources,
          originalFields.kinds, originalFields.content, originalFields.effects⟩
      · intro name row found
        have member := ScopeSignatures.lookup_mem found
        simp only [predicateRows] at member
        have avoided := PredicateRowCollection.collectAvoid_fresh member
        rw [← parts_base_builtins x.val]
        cases signature : x.val.base.B.sig name with
        | none => rfl
        | some sg => exact absurd (List.mem_append.mpr (Or.inr (x.domain name sg signature))) avoided)

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 正規名での準備は、全域の七射影と同じ結合先の宣言列を持つ完成表の構成を与える。
受理で使う証明の上限は完成表の構成に関わらない。 -/
theorem prepareCanonical_basis_exists {input b s operators p}
    (h : prepareCanonical input b s operators = .ok p) : Nonempty (CanonicalBasis p) := by
  obtain ⟨x, rfl⟩ := prepareCanonical_checked h
  let ext := x.val.prepared.materials.program.externals
  let P := linkProgram (StandardModel.program ext) x.val.prepared.input.opPrim x.val.prepared.materials.program
  have types : x.val.prepared.input.D.core.SameTypes P := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let data : StandardModel.DataTable P :=
    ⟨x.data.declarations, x.data.constructorNames, x.data.dataNames,
      types.cons.symm.trans x.data.cons_eq, x.data.converged, x.data.valid.sameTypes types⟩
  have fresh : (predicateRows x.val).Fresh := PredicateProjection.Table.collectAvoid_fresh _ _ _
  have fields := CompletionAgreement.overlay_fields x.assumed fresh x.data (x.static rfl)
  have signatureScope (name : String) (sg : PrimSig) (found : x.val.prepared.input.B.sig name = some sg) :
      sg.Scoped P := by
    have formed := x.primScopes rfl name sg found
    exact ⟨formed.names, formed.source, formed.kinds.sameTypes types, formed.sorted,
      formed.declared.sameTypes types, formed.operation⟩
  let source := x.val.materials.program
  let q := x.val.materials.input x.val.base
  let forbidden := PredicateGeneratedNames.forbidden q source ++ x.val.builtinNames
  have original := x.sourceFormation rfl
  have valid : (predicateRows x.val).Valid P :=
    PredicateSimulation.collected_valid_of_formation source q (CheckPreparation.sources q source)
      forbidden original.types original.accessors ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ signatureScope
  refine ⟨⟨data, x.assumed, x.catalog, predicateRows x.val, valid, ?_, ?_, ?_, signatureScope, ?_⟩⟩
  · exact ⟨fields.sig, fields.sat, fields.ranges, fields.resources, fields.kinds, fields.content, fields.effects⟩
  · exact x.effectKinds rfl (predicateRows x.val)
  · intro name member sg found
    have baseSig : x.val.base.B.sig name = some sg := by
      change (Check.predicateOverlay x.val.base.B (predicateRows x.val)).sig name = some sg at found
      rw [PredicateProjection.Table.overlay_lookup] at found
      cases selected : (predicateRows x.val).lookup name with
      | none =>
        change PredicateProjection.Table.lookup (predicateRows x.val) name = none at selected
        rw [selected] at found
        exact found
      | some row =>
        have separate := fresh name row (ScopeSignatures.lookup_mem selected)
        simp only [StandardModel.NameLists.assumed, List.mem_append, or_assoc] at member
        rcases member with delta | io | state
        · exact (separate.2.2.2.2 delta).elim
        · exact (separate.2.1 io).elim
        · exact (separate.2.2.1 state).elim
    have info := x.assumedRows rfl name member sg baseSig
    exact ⟨info.1.of_fields rfl rfl rfl, info.2⟩
  · refine ⟨x.val.table, x.val.rangeAdmission, ?_, ?_, ?_⟩
    · show Check.BuiltinSource.resolved x.val.base.builtinSource (predicateRows x.val) = _
      rw [x.val.custom]
    · rw [← parts_base_builtins x.val]
      have originalFields := x.static rfl
      exact ⟨originalFields.sig, originalFields.sat, originalFields.ranges, originalFields.resources,
        originalFields.kinds, originalFields.content, originalFields.effects⟩
    · intro name row found
      have member := ScopeSignatures.lookup_mem found
      simp only [predicateRows] at member
      have avoided := PredicateRowCollection.collectAvoid_fresh member
      rw [← parts_base_builtins x.val]
      cases signature : x.val.base.B.sig name with
      | none => rfl
      | some sg => exact absurd (List.mem_append.mpr (Or.inr (x.domain name sg signature))) avoided

/-- 正規名の入口の成功が保持する準備の成功。 -/
theorem checkCanonical_prepared {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    prepareCanonical input b s operators = .ok entry.val := by
  unfold checkCanonical at h
  split at h
  · cases h
  · rename_i p prepared
    split at h
    · cases h
    · cases h; exact prepared

/-- 同じ準備の証拠から選んだ構成は、従来の入口の構成と一致する。 -/
theorem checkCanonical_basis_eq_prepared {input b s operators entry}
    (h : checkCanonical input b s operators = .ok entry) :
    checkCanonical_basis h =
      Classical.choice (prepareCanonical_basis_exists (checkCanonical_prepared h)) := rfl

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 受理した材料の定義と実装は、脱糖後も同じ鍵で結合先に残る。同じ結合先が保持済みの標準を含み、
検査器の表とその結合先の完成表の静的な七射影が一致する。 -/
theorem checkCanonical_body_material {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    let p := entry.val
    let m := p.materials.program
    let basis := checkCanonical_basis accepted
    let P := linkProgram (StandardModel.program m.externals) p.input.opPrim m
    StandardModel.Includes m.externals P ∧
      p.input.B.TypingFieldsEq (CompletionAgreement.staticBuiltins basis.assumed basis.rows basis.data) ∧
      (∀ name body, m.defs name = some body →
        P.defs name = some (desugarDef p.input.opPrim body)) ∧
      (∀ name body, m.impls name = some body →
        P.impls name = some (desugarImpl p.input.opPrim body)) := by
  intro p m basis P
  refine ⟨(checkCanonical_realizes accepted).2.2, basis.fields, ?_, ?_⟩
  · intro name body found
    apply link_lookup
    simp [desugarProgram, Program.lookupFun, found]
  · intro name body found
    simp [P, linkProgram, desugarProgram, found]

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 実入口が受理した追加宣言を、準備した静的な欄に応答を与えた同じ完成表の型付けに移す。 -/
theorem checkCanonical_additions {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let static := CompletionAgreement.completeStatic basis.assumed basis.rows
    let base := StandardModel.program p.materials.program.externals
    let P := linkProgram base p.input.opPrim p.materials.program
    ∀ (A : StandardModel.AssumedTable), CompletionAgreement.StaticAssumed.of A = static.2 →
      P.ExternalWF ∧ StandardModel.Includes p.materials.program.externals P ∧
        base.Additions P (StandardModel.complete static.1 basis.data A) ∧
        CheckAccept.Accepted p.accept p.input p.materials.program := by
  intro p basis static base P A sameStatic
  obtain ⟨extension, realizes, includes⟩ := checkCanonical_realizes accepted
  obtain ⟨names, acceptNames, defs, impls⟩ := checkCanonical_support accepted
  have wellFormed : entry.val.materials.program.WellFormed := by
    unfold checkCanonical at accepted
    split at accepted
    · contradiction
    · rename_i prepared preparedEq
      split at accepted
      · contradiction
      · cases accepted
        exact prepareCanonical_wellFormed preparedEq
  have same : CheckPreparation.prepare p.input p.materials.program =
      ⟨p.input, p.materials.program⟩ := entry.property.2.1
  have sound := entry.property.2.2
  have checked := CheckAccept.checkProgramAccepted_sound
    (q := p.input) (p := p.materials.program)
    (by simpa only [same] using sound) (by simpa only [same] using names)
    (by simpa only [same] using defs)
    (by simpa only [same] using fun i d hd => (impls i d hd).1)
    (by simpa only [same] using fun i d hd => (impls i d hd).2)
    (by simpa only [same] using extension) acceptNames entry.property.1
  rw [same] at checked
  have added := link_additions _ wellFormed checked.1 realizes (checkCanonical_values accepted _)
  have transfer := CompletionAgreement.static_premises (base := base) (P := P)
    basis.assumed basis.rows basis.data sameStatic basis.fields
  exact ⟨realizes.externalWF, includes,
    CompletionAgreement.additions_complete static.1 basis.data A transfer.1 transfer.2.1 transfer.2.2 added,
    checked.2⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 標準の本体と受理した本体を合わせた同じ核を、同じ完成表で型付ける。 -/
theorem checkCanonical_static_sound {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let static := CompletionAgreement.completeStatic basis.assumed basis.rows
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    ∀ (A : StandardModel.AssumedTable), CompletionAgreement.StaticAssumed.of A = static.2 →
      let B := StandardModel.complete static.1 basis.data A
      P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧
        CheckAccept.Accepted p.accept p.input p.materials.program := by
  intro p basis static P A sameStatic B
  obtain ⟨external, includes, additions, checked⟩ := checkCanonical_additions accepted A sameStatic
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  exact ⟨StandardModel.included_wellFormed includes external additions,
    StandardModel.included_typed names basis.data includes (StandardModel.complete_agree static.1 basis.data A)
      external additions, StandardModel.included_effectsOk includes additions, checked⟩

open Benitoite.Release.Refinement in
private theorem CanonicalBasis.catalogFormation {p : Prepared} (basis : CanonicalBasis p) :
    CompletionAgreement.CatalogFormation basis.assumed basis.rows basis.data := by
  refine ⟨basis.catalog, basis.valid, ?_, ?_⟩
  · intro b sg found
    exact basis.signatureScopes b sg (basis.fields.sig.symm ▸ found)
  · intro b member sg found
    obtain ⟨shape, admits⟩ := basis.assumedRows b member sg (basis.fields.sig.symm ▸ found)
    exact ⟨shape.of_fields basis.fields.effects basis.effectKinds basis.fields.kinds, admits⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 従来の入口が受理した入力の完成表について、同じ表の応答契約から移送に使う完成の条件を得る。 -/
theorem checkCanonical_completion {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    CompletedResponseContract P (StandardModel.complete L basis.data A) reply →
      StandardModel.Completion L basis.data A := by
  intro p basis L P A responses
  have formed := (checkCanonical_static_sound accepted A rfl).1
  exact CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply responses

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 準備と同じ表の下で検査を通った本体を完成表へ移す。応答契約があれば、同じ核と表について
資源付きの保証も得る。型付けには応答を使わない。 -/
theorem prepareCanonical_completed_sound {input b s operators p}
    (prepared : prepareCanonical input b s operators = .ok p)
    (checked : CheckTables.CheckedUnder p.materials.program p.input)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let basis := Classical.choice (prepareCanonical_basis_exists prepared)
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧
      (CompletedResponseContract P B reply →
        B.CoreAssumptions P ∧ B.TargetAgreement P ∧
          ∀ σ, ProgramGuarantees P B σ (StandardModel.completeResponses L basis.data A reply)) := by
  intro basis P L A B
  obtain ⟨_, realizes, includes⟩ := prepareCanonical_realizes prepared
  have values := prepareCanonical_values prepared P
  have fields :=
    CompletionAgreement.complete_fields_of_static basis.assumed basis.rows basis.data (A := A) rfl basis.fields
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  obtain ⟨formed, typed, effects⟩ := CompletionAgreement.linked_of_fields names basis.data A fields
    (prepareCanonical_wellFormed prepared) checked realizes includes values
  refine ⟨formed, typed, effects, ?_⟩
  intro responses
  have completion := CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply responses
  obtain ⟨core, targets⟩ := StandardModel.completion_core L p.materials.program.externals names P basis.data
    A includes formed.logic completion
  have stateful := StandardModel.completion_stateful_core names basis.data includes formed.logic completion rfl rfl rfl responses
  exact ⟨core, targets, fun σ => program_guarantees formed typed effects stateful.1 σ⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 実入口の受理と同じ完成表の応答契約から、核の三検査・Core・対象の条件と必須判定の受理を得る。 -/
theorem checkCanonical_complete_sound {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    CompletedResponseContract P B reply →
      P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧ B.CoreAssumptions P ∧ B.TargetAgreement P ∧
        CheckAccept.Accepted p.accept p.input p.materials.program := by
  intro p basis L P A B responses
  obtain ⟨formed, typed, effects, acceptedEntry⟩ := checkCanonical_static_sound accepted A rfl
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  have completion := CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply responses
  obtain ⟨core, targets⟩ := StandardModel.completion_core L p.materials.program.externals names P basis.data
    A includes formed.logic completion
  exact ⟨formed, typed, effects, core, targets, acceptedEntry⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 型の健全性の定理と同じ核・完成表で、資源を持つ構成の保証を得る。 -/
theorem checkCanonical_resource_sound {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) (σ : PathEnv) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    CompletedResponseContract P B reply →
      ProgramGuarantees P B σ (StandardModel.completeResponses L basis.data A reply) := by
  intro p basis L P A B responses
  obtain ⟨formed, typed, effects, _⟩ := checkCanonical_static_sound accepted A rfl
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  have completion := CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply responses
  have core := StandardModel.completion_stateful_core names basis.data includes formed.logic completion rfl rfl rfl responses
  exact program_guarantees formed typed effects core.1 σ

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
open Benitoite.Release.Refinement.Surface.PredicateSimulation in
/-- 正規名の実入口の同じ完成表で、内部行を追加する前後の純粋な応答を対応させる。 -/
theorem checkCanonical_pure_response {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    let B₀ := StandardModel.complete (CompletionAgreement.completeStatic basis.assumed []).1 basis.data
      (CompletionAgreement.assumeFromCatalog basis.assumed [] delta reply)
    CompletedSimulationResponseContract P B reply →
    ∀ {Ψ source keys name sg ts es rs xs ys a e},
      PredicateProjection.Table.lookup basis.rows name = none → B₀.sig name = some sg → sg.kind = .pure →
      BuiltinArgs P B Ψ name sg ts es rs ys a e → Values source basis.rows xs ys → ValuesAvoid keys xs →
      OptionalOutcomeRel source basis.rows (B₀.delta name ts es rs xs) (B.delta name ts es rs ys) ∧
      OptionalOutcomeAvoid keys (B₀.delta name ts es rs xs) := by
  intro p basis L P A B B₀ responses Ψ source keys name sg ts es rs xs ys a e absent found kind typed related avoid
  have parent := responses.toNamedCompletedResponseContract.toCompletedResponseContract
  obtain ⟨formed, _, _, core, _, _⟩ := checkCanonical_complete_sound accepted delta reply parent
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  have completion := CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply parent
  have env : StandardModel.RowEnv P B :=
    StandardModel.RowEnv.ofAgree names basis.data includes formed.logic (StandardModel.complete_agree L basis.data A)
  have same := CompletionAgreement.catalog_without_row basis.assumed basis.rows basis.data delta reply absent
  have response := CompletionAgreement.catalog_pure_response basis.assumed basis.rows basis.data basis.valid.2
    delta reply completion responses env core (same.1 ▸ found) kind typed related avoid
  have sameDelta : B₀.delta name = B.delta name := same.2
  rw [sameDelta]
  exact response

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
open Benitoite.Release.Refinement.Surface.PredicateSimulation in
/-- 実入口の資源付きの応答表で、資源の契約、応答の名前の不在、IO の結果と対象の対応を得る。 -/
theorem checkCanonical_io_responses {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    let responses := StandardModel.completeResponses L basis.data A reply
    CompletedSimulationResponseContract P B reply →
      B.StatefulCoreAssumptions P responses ∧ ReplyNamesPreserved responses ∧
        ReplyRespectsResolution (IOName B) responses := by
  intro p basis L P A B responses contract
  have parent := contract.toNamedCompletedResponseContract.toCompletedResponseContract
  obtain ⟨formed, _, _, _⟩ := checkCanonical_static_sound accepted A rfl
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  have names := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  have completion := CompletionAgreement.catalogCompletion basis.assumed basis.rows basis.data
    basis.catalogFormation formed delta reply parent
  exact ⟨(StandardModel.completion_stateful_core names basis.data includes formed.logic completion rfl rfl rfl parent).1,
    completeResponses_namesPreserved basis.data A rfl rfl contract.toNamedCompletedResponseContract,
    completeResponses_ioRespectsResolution basis.data A rfl rfl contract⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 実入口の受理から、名前の全件性・支持（`checkCanonical_support`）と、宣言表の拡張・実現（結合先の宣言表の上の外部宣言の
整形式を含む）・標準の含有（`checkCanonical_realizes`）・値の改名と置換の四条件（`checkCanonical_values`）を供給し、
`checkCanonical_linked_transfer` を準備した材料の外部宣言の表で結合したプログラムへ適用する。残る前提は、表層の整形式
（本体の有効範囲を含む）、完成表とその移送の三前提である。 -/
theorem checkCanonical_linked_realized {input : Input} {b : BuiltinInput} {s : StdlibInput}
    {operators : List OperatorEntry} {entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (wellFormed : entry.val.materials.program.WellFormed)
    {L : StandardModel.NameLists} (wf : L.WF)
    (T : StandardModel.DataTable (linkProgram (StandardModel.program entry.val.materials.program.externals)
      entry.val.input.opPrim entry.val.materials.program))
    {A : StandardModel.AssumedTable} (completion : StandardModel.Completion L T A)
    {reads : CompletionAgreement.Reads}
    (sourceLocal : reads.LocalAdditions (StandardModel.program entry.val.materials.program.externals)
      (linkProgram (StandardModel.program entry.val.materials.program.externals) entry.val.input.opPrim
        entry.val.materials.program) entry.val.input.B)
    (targetLocal : reads.LocalAdditions (StandardModel.program entry.val.materials.program.externals)
      (linkProgram (StandardModel.program entry.val.materials.program.externals) entry.val.input.opPrim
        entry.val.materials.program) (StandardModel.complete L T A))
    (agreement : reads.Agrees entry.val.input.B (StandardModel.complete L T A)) :
    (linkProgram (StandardModel.program entry.val.materials.program.externals) entry.val.input.opPrim
        entry.val.materials.program).WellTyped (StandardModel.complete L T A) ∧
      CheckAccept.Accepted entry.val.accept entry.val.input entry.val.materials.program := by
  obtain ⟨extension, realizes, includes⟩ := checkCanonical_realizes accepted
  obtain ⟨_, _, defs, impls⟩ := checkCanonical_support accepted
  exact checkCanonical_linked_transfer accepted defs (fun i d found => (impls i d found).1)
    (fun i d found => (impls i d found).2) extension wellFormed rfl realizes (checkCanonical_values accepted _) wf T
    completion includes sourceLocal targetLocal agreement

/-- 準備が成功すれば、次の二つが成り立つ。(1) 名前を標準の名前へ写した表の、閉包（`closureOf`）の組込みの名前のうち
標準表の合成済みの名前の署名は、整形式の名前の一覧で作ったどの完成表の署名とも欄が一致する（型パラメータの制約の
命題と仮定側の名前を除く）。写した表の型パラメータの制約は鍵の印をそろえてある（`prepare_constraints`）。(2) 閉包の
標準ライブラリの data（`Prepared.standardData`）のうち標準の宣言と同じ名前を持つものは、構成子の名前の集合・型引数の数・引数の型（原子の一覧での構造比較）が
標準の宣言と一致する。閉包の組込みのうち標準表の合成済みの名前でも名前の写しの仮定側の名前でもないもの
（`Prepared.unknownBuiltins`）は照らさない。検査器の表と写した表の対応（名前の写しと鍵の印のそろえ）と、検査器が閉包の外の行を読まないことは、この定理は
述べない。 -/
theorem prepare_agrees {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepare input b s operators = .ok p)
    {L : Benitoite.Release.Refinement.StandardModel.NameLists} (hL : L.WF)
    {P : Benitoite.Release.Refinement.Program} (T : Benitoite.Release.Refinement.StandardModel.DataTable P)
    (A : Benitoite.Release.Refinement.StandardModel.AssumedTable) :
    (∀ n ∈ BuiltinAgreement.composedNames p.closure.prims, ∃ s s', p.canonicalSig n = some s ∧
      (Benitoite.Release.Refinement.StandardModel.complete L T A).sig n = some s' ∧ BuiltinAgreement.ShapeEq s s') ∧
    BuiltinAgreement.DataListAgrees p.canonicalAtoms p.canonicalCons p.standardData := by
  unfold prepare at h
  cases hp : prepareParts input b s operators with
  | error e => rw [hp] at h; cases h
  | ok x =>
    rw [hp] at h
    cases h
    exact ⟨BuiltinAgreement.agrees_complete x.agreement hL T A, x.dataAgreement⟩

/-- 準備が成功すれば、照合に使った署名は、名前を写した表の署名の型パラメータの鍵の印をそろえたものであり、
そろえても型パラメータの制約の判定（`ModelConstraints.admits`）は変わらない（`BuiltinAgreement.admits_normKey`）。
`prepare_agrees` の (1) の一致は、この意味で名前を写した表の制約についても成り立つ。 -/
theorem prepare_constraints {input : Input} {b : BuiltinInput} {s : StdlibInput} {operators : List OperatorEntry}
    {p : Prepared} (h : prepare input b s operators = .ok p) {n : String} {sg : Benitoite.Release.Refinement.PrimSig}
    (hs : p.canonicalSig n = some sg) :
    ∃ raw, p.canonicalRawSig n = some raw ∧ sg = BuiltinAgreement.normKeys raw ∧
      ∀ S C ts, Benitoite.Release.Refinement.ModelConstraints.admits S (sg.tparams.map (·.constraints)) C ts ↔
        Benitoite.Release.Refinement.ModelConstraints.admits S (raw.tparams.map (·.constraints)) C ts := by
  unfold prepare at h
  cases hp : prepareParts input b s operators with
  | error e => rw [hp] at h; cases h
  | ok x =>
    rw [hp] at h
    cases h
    change x.canonicalSig n = some sg at hs
    rw [x.canonical_eq] at hs
    obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨raw, hraw, rfl, fun S C ts => ?_⟩
    have hmap : (BuiltinAgreement.normKeys raw).tparams.map (·.constraints) =
        (raw.tparams.map (·.constraints)).map BuiltinAgreement.normKey := by
      simp [BuiltinAgreement.normKeys, List.map_map, Function.comp_def]
    rw [hmap]
    exact BuiltinAgreement.admits_normKey S _ C ts

open Benitoite.Release.Refinement.Surface in
/-- 述語の解決は、材料の定義と実装のメソッドの本体だけを、同じ収集表で解決する。 -/
private theorem resolveMaterials_program (m : Materials) (rows : PredicateProjection.Table.Rows) :
    (resolveMaterials m rows).program = CheckPreparation.resolveProgram rows m.program := by
  let resolve := PredicateProjectionCalls.resolveBlock rows m.program
  have defs : (resolveMaterials m rows).program.defs = (CheckPreparation.resolveProgram rows m.program).defs := by
    funext f
    exact CheckTables.lookup_map (fun d : Def => {d with body := resolve d.body}) m.defs f
  have impls : (resolveMaterials m rows).program.impls =
      (CheckPreparation.resolveProgram rows m.program).impls := by
    funext i
    change lookup ((m.impls.map (fun (key, impl) => (key, resolveImpl resolve impl))).map
      (fun (n, x) => (n, x.decl))) i =
      (lookup (m.impls.map (fun (n, x) => (n, x.decl))) i).map fun id =>
        { id with methods := fun method => (id.methods method).map resolve }
    rw [CheckTables.lookup_map, CheckTables.lookup_map, CheckTables.lookup_map, Option.map_map, Option.map_map]
    congr 1
    funext impl
    simp only [Function.comp_def, ImplMaterial.decl, resolveImpl]
    congr 1
    funext method
    generalize impl.methods = ms
    induction ms with
    | nil => rfl
    | cons head rest ih =>
      obtain ⟨key, body⟩ := head
      simp only [List.map_cons, CheckTables.lookup]
      split <;> simp only [Option.map_some, ih]
  show ({ m.program with defs := (resolveMaterials m rows).program.defs, impls := (resolveMaterials m rows).program.impls } : Benitoite.Release.Refinement.Surface.Program) = _
  rw [defs, impls]
  rfl

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface in
/-- 実入口が受理した検査器の入力と本体は、述語の解決の前の材料から作った入力と本体を、一つの収集表で解決したものである。
収集表は、解決の前の本体から、元の名前と検査器の表の名前（`extra`）を避けて集める。 -/
theorem checkCanonical_source {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    ∃ (source : Benitoite.Release.Refinement.Surface.Program) (q : Check.Input) (extra : List String),
      entry.val.input = CheckPreparation.input q (checkCanonical_basis accepted).rows ∧
      entry.val.materials.program = CheckPreparation.resolveProgram (checkCanonical_basis accepted).rows source ∧
      (checkCanonical_basis accepted).rows = PredicateRowCollection.collectAvoid source
        (CheckPreparation.sources q source) (PredicateGeneratedNames.forbidden q source ++ extra) := by
  obtain ⟨x, same⟩ := checkCanonical_checked accepted
  obtain ⟨base, ranges, builtin, _, _⟩ := (checkCanonical_basis accepted).source
  let sourceInput := x.val.materials.input x.val.base
  let q := { sourceInput with constantSteps := x.val.constantSteps, joinGuides := x.val.joinGuides }
  have inputEq : entry.val.input = CheckPreparation.input q (predicateRows x.val) := by
    rw [same]; rfl
  have rowsEq : (checkCanonical_basis accepted).rows = predicateRows x.val := by
    rw [inputEq] at builtin
    change Check.BuiltinSource.resolved _ (predicateRows x.val) = _ at builtin
    exact (Check.BuiltinSource.resolved.inj builtin).2.symm
  refine ⟨x.val.materials.program, q, x.val.builtinNames, ?_, ?_, ?_⟩
  · rw [rowsEq]; exact inputEq
  · rw [rowsEq, same]
    exact resolveMaterials_program x.val.materials (predicateRows x.val)
  · have sources : CheckPreparation.sources q x.val.materials.program =
        CheckPreparation.sources sourceInput x.val.materials.program := rfl
    have forbidden : PredicateGeneratedNames.forbidden q x.val.materials.program =
        PredicateGeneratedNames.forbidden sourceInput x.val.materials.program := rfl
    rw [rowsEq, sources, forbidden] <;> rfl

section CompletionExamples
open Benitoite.Release.Refinement.Surface.CheckAccept (checkProgramAccepted)
open Benitoite.Release.Refinement.Surface.PredicateGeneratedNames (sourceNames)

private def exampleBuiltin (prims : List BuiltinEntry) (effects : List EffectEntry := []) : BuiltinInput :=
  { group := "closure", name := "probe", prims, effects, resources := [], dataDecls := [], summaries := [],
    statePure := [], supplementalData := [], supplementalPrims := [], effKinds := [], valKinds := [],
    admitsR := [], valContents := [] }

private def examplePrim (name : String) (parameters : List (String × Ty)) (ret : Ty)
    (effect : Option String := none) : BuiltinEntry :=
  { name, names := parameters.map Prod.fst, params := parameters.map Prod.snd, ret,
    kind := if effect.isSome then "io" else "pure", opEff := effect,
    eff := (effect.toList.map fun label => .name label .top),
    tparams := [], neffs := 0, effParams := [], classConstraints := [], unconvertibleTypes := [],
    rkinds := [], shape := .untargeted }

private def exampleInput (params : List (String × Ty)) (ret : Ty) (body : Block)
    (operations : List PrimOpEntry := []) (eff : Eff := []) : Input :=
  let header : Header := {
    tparams := [], neffs := 0, effParams := [], names := params.map Prod.fst,
    params := params.map Prod.snd, ret, eff }
  let surface : SurfaceDef := {
    package := "root", coverageView := [], header, body, dictParams := [],
    implementation := none, method := none, supers := [] }
  let core : CoreDef := { header, body := .ret (.const .unit), lambdaEffects := [], supers := [] }
  { group := "closure", name := "probe", excluded := [], dataTypes := [], constants := [],
    ops := [], effects := [], primOps := operations, classes := [], impls := [],
    scopeAcceptance := Json.null, issuerEffects := [], handlerObservations := [],
    definitions := [⟨"probe (fn:0)", Json.mkObj [], .inScope surface core⟩] }

private def examplePrepare (i : Input) (b : BuiltinInput) (ops : List OperatorEntry := []) :
    Except String Prepared :=
  prepare i b { group := i.group, name := i.name, functions := [], impls := [] } ops

private def exampleAccepted (p : Prepared) : Bool :=
  (checkProgramAccepted p.input p.accept p.materials.program).isOk

private def joined (available : Bool) (other : List BuiltinEntry := []) :
    Except String (List String × Bool) := do
  let string : Ty := .base "String"
  let add := examplePrim "%String.add" [("left", string), ("right", string)] string
  let i := exampleInput [] string (.last (.interpolation [.text "a", .stringExpr] [.literal (.string "b")] []))
  let b := exampleBuiltin ((if available then [add] else []) ++ other)
  let p ← examplePrepare i b [⟨"add", some string, "%String.add"⟩]
  return (p.closure.prims, exampleAccepted p)

#guard match joined true, joined true [examplePrim "%Boolean.toString" [("v", .base "Boolean")] (.base "String")] with
  | .ok (["%String.add"], true), .ok (["%String.add"], true) => true
  | _, _ => false

#guard match joined false with
  | .error e => e == "missing builtin signature: %String.add"
  | .ok _ => false

private def console (allRows allClauses : Bool) : Except String (List String × Bool) := do
  let label := "IO.Console.Write"
  let unit : Ty := .base "Unit"
  let string : Ty := .base "String"
  let write := examplePrim "Benitoite.IO.Console.writeLine" [("text", string)] unit (some label)
  let rows := if allRows then ["writeLine", "write", "writeError", "writeErrorLine"].map
    (fun name => examplePrim ("Benitoite.IO.Console." ++ name) [("text", string)] unit (some label))
    else [write]
  let handled := if allClauses then rows else [write]
  let call := Expr.call (.primName write.name [] [] []) [some "text"] [0] [.literal (.string "x")]
  let body := Block.last (.handleE (.last call)
    (handled.map fun row => .mk (.prim row.name) 1 0 (.last .unit) 0 none))
  let input := exampleInput [] unit body (handled.map fun row => ⟨"ordinary", row.names, row.name, 1, 0⟩)
  let p ← examplePrepare input (exampleBuiltin rows [⟨label, rows.map (·.name), [], .top⟩])
  return (p.closure.prims, exampleAccepted p)

#guard match console false true, console true false, console true true with
  | .error e, .ok (partialNames, false), .ok (fullNames, true) =>
    let expected := ["Console.write", "Console.writeLine", "Console.writeError", "Console.writeErrorLine"]
    e == "builtin effect membership disagrees with the standard table: Console.Write" &&
      partialNames.length == expected.length && expected.all partialNames.contains &&
      fullNames.length == expected.length && expected.all fullNames.contains
  | _, _, _ => false

#guard match examplePrepare (exampleInput [] (.base "Unit") (.last .unit))
    (exampleBuiltin [examplePrim "Example.Unregistered" [] (.base "Unit")]) with
  | .error e => e == "unknown builtin: Example.Unregistered"
  | .ok _ => false

private def finitePredicate : Except String (Bool × Bool) := do
  let float : Ty := .base "Float"
  let bool : Ty := .base "Boolean"
  let pred := examplePrim "Float.isFinite" [("x", float)] bool
  let input := exampleInput [("x", float)] bool
    (.last (.call (.primName pred.name [] [] []) [some "x"] [0] [.local 0]))
  let p ← examplePrepare input (exampleBuiltin [pred])
  let used := sourceNames p.input p.materials.program
  let internal := used.any fun name => name.startsWith "%Predicate." && (p.input.B.sig name).isSome
  return (internal, exampleAccepted p)

#guard match finitePredicate with
  | .ok (true, true) => true
  | _ => false

/-- 正規名の入口でも、利用者の判定の呼出しは内部行になり、検査器の表はその鍵で署名を引く。判定でない標準の呼出しは
内部行を作らない。 -/
private def canonicalPredicate (name : String) (ret : Ty) : Except String (List (String × Bool)) := do
  let float : Ty := .base "Float"
  let pred := examplePrim name [("x", float)] ret
  let input := exampleInput [("x", float)] ret
    (.last (.call (.primName pred.name [] [] []) [some "x"] [0] [.local 0]))
  let result ← checkCanonical input (exampleBuiltin [pred])
    { group := input.group, name := input.name, functions := [], impls := [] } []
  let p := result.val
  return (sourceNames p.input p.materials.program).filterMap fun key =>
    if key.startsWith "%Predicate." then some (key, (p.input.B.sig key).isSome) else none

#guard match canonicalPredicate "Float.isFinite" (.base "Boolean") with
  | .ok [("%Predicate.0", true)] => true
  | _ => false

#guard match canonicalPredicate "Float.absolute" (.base "Float") with
  | .ok [] => true
  | _ => false

private def canonicalIssuer : Except String (List String × List String) := do
  let name := "Benitoite.IO.Process.pathBases"
  let label := "IO.Process.Environment"
  let issuer := { examplePrim name [] .pathBases (some label) with kind := "pathBases" }
  let input := { exampleInput [] .pathBases (.last (.call (.primName name [] [] []) [] [] []))
    [] [.name label .top] with issuerEffects := [label] }
  let b := exampleBuiltin [issuer] [⟨label, [], [name], .top⟩]
  let result ← checkCanonical input b { group := input.group, name := input.name, functions := [], impls := [] } []
  let p := result.val
  return (p.closure.prims, sourceNames p.input p.materials.program)

#guard match canonicalIssuer with
  | .ok (["Example.pathBases"], ["Example.pathBases"]) => true
  | _ => false

private def absoluteEntry : FunEntry := {
  name := "fn:43", bodyKey := "Integer64.absolute", dictParams := [],
  header := {
    tparams := [], neffs := 0, effParams := [], names := ["n"],
    params := [.base "Integer"], ret := .base "Integer", eff := [] } }

private def absoluteInput : Input :=
  exampleInput [("n", .base "Integer")] (.base "Integer")
    (.last (.call (.funName "fn:43" [] [] []) [some "n"] [0] [.local 0]))

private def bindingSidecar (functions : List FunEntry) : StdlibInput :=
  { group := absoluteInput.group, name := absoluteInput.name, functions, impls := [] }

open Benitoite.Release.Refinement.Surface in
private def linkedAbsolute : Except String Bool := do
  let sidecar : StdlibInput ← fromJson? (toJson (bindingSidecar [absoluteEntry]))
  let raw ← prepare absoluteInput (exampleBuiltin []) sidecar []
  let result ← checkCanonical absoluteInput (exampleBuiltin []) sidecar []
  let p := result.val
  let linked := linkProgram (Benitoite.Release.Refinement.StandardModel.program []) p.input.opPrim p.materials.program
  let some d := linked.defs "fn:0" | throw "missing probe"
  let .app (.fnRef key [] [] []) [_] := d.body | throw "expected one direct call"
  return exampleAccepted raw && (raw.input.D.funs "fn:43").isSome &&
    key == "Integer64.absolute" && (p.input.D.funs key).isSome && (linked.defs key).isSome &&
    (p.input.D.funs "fn:43").isNone

#guard match linkedAbsolute with | .ok result => result | .error _ => false

private def rejectsBinding (rows : List FunEntry) (reason : String) : Bool :=
  match (fromJson? (toJson (bindingSidecar rows)) : Except String StdlibInput) with
  | .error e => e == reason
  | .ok _ => false

#guard rejectsBinding [absoluteEntry, { absoluteEntry with bodyKey := "Integer64.toFloat" }]
  "duplicate standard function binding"
#guard rejectsBinding [absoluteEntry, { absoluteEntry with name := "fn:44" }]
  "duplicate standard function body key"
#guard rejectsBinding [{ absoluteEntry with bodyKey := "Example.NoStandardBody" }]
  "unknown standard function body key: Example.NoStandardBody"
#guard rejectsBinding [{ absoluteEntry with name := "fn:043" }]
  "invalid standard function binding: fn:043"

#guard
  let row := Json.mkObj [("name", toJson absoluteEntry.name), ("header", toJson absoluteEntry.header),
    ("dictParams", toJson absoluteEntry.dictParams)]
  let document := Json.mkObj [("group", toJson absoluteInput.group), ("name", toJson absoluteInput.name),
    ("functions", Json.arr #[row]), ("impls", Json.arr #[])]
  match (fromJson? document : Except String StdlibInput) with
  | .error e => (e.splitOn "bodyKey").length > 1
  | .ok _ => false

#guard match prepare absoluteInput (exampleBuiltin [])
    (bindingSidecar [{absoluteEntry with bodyKey := "Integer64.toFloat"}]) [] with
  | .error e => e == "standard function signature disagrees with its body: Integer64.toFloat"
  | .ok _ => false

#guard match prepare absoluteInput (exampleBuiltin []) (bindingSidecar [{absoluteEntry with name := "fn:0"}]) [] with
  | .error e => e == "standard function binding overlaps a program definition: fn:0"
  | .ok _ => false

private def pairDeclaration (second : Ty) : DataEntry := {
  builtin := .ordinary, package := "stdlib", typeName := "Pair", isRecord := false
  extensible := false, name := "Pair", ntys := 2, variances := [.covariant, .covariant]
  ctors := [{ name := "Pair.Pair", fields := none, args := [.tvar 0, second] }] }

open Benitoite.Release.Refinement.Surface in
private def linkedPair (data : List DataEntry) : Except String Bool := do
  let checked ← checkCanonical absoluteInput { (exampleBuiltin []) with dataDecls := data }
    (bindingSidecar [absoluteEntry]) []
  let p := checked.val
  let P := linkProgram (Benitoite.Release.Refinement.StandardModel.program [])
    p.input.opPrim p.materials.program
  let some ctor := P.cons "Pair.Pair" | throw "missing Pair constructor"
  return ctor.data == "Pair" && ctor.ntys == 2 &&
    CheckArguments.tysEq p.input.formation.atoms ctor.args [.tvar 0, .tvar 1] &&
    (P.defs "Pair.first").isSome && (P.cons "Option.None").isSome &&
    decide (P.varianceFor "Pair" 2 = [.covariant, .covariant])

#guard match linkedPair [], linkedPair [pairDeclaration (.tvar 1)] with
  | .ok true, .ok true => true
  | _, _ => false

#guard match linkedPair [pairDeclaration (.base "Integer")] with
  | .error e => e == "linked data declaration disagrees with the standard table: [Pair]"
  | .ok _ => false

private def fixedOption : DataEntry := {
  builtin := .option, package := "stdlib", typeName := "Option", isRecord := false
  extensible := false, name := "Option", ntys := 1, variances := [.covariant]
  ctors := [{ name := "Option.Some", fields := none, args := [.tvar 0] },
            { name := "Option.None", fields := none, args := [] }] }

-- Rust の独立した採取順と変性を、標準表との照合を通る実入口に与える。
#guard (checkCanonical absoluteInput { (exampleBuiltin []) with dataDecls := [fixedOption] }
    (bindingSidecar [absoluteEntry]) []).isOk

#guard
  let changes := [{ fixedOption with ctors := fixedOption.ctors.reverse },
    { fixedOption with variances := [.invariant] },
    { fixedOption with requirements := [.tvar 0] },
    { fixedOption with publicBoundary := [(.negative, .tvar 0)] },
    { fixedOption with extensible := true }]
  changes.all fun row =>
    match prepareCanonical absoluteInput { (exampleBuiltin []) with dataDecls := [row] }
        (bindingSidecar [absoluteEntry]) [] with
    | .error e => e == "linked data declaration disagrees with the standard table: [Option]"
    | .ok _ => false

private def fixedResponse : DataEntry := {
  builtin := .ordinary, package := "stdlib", typeName := "Response", isRecord := true
  extensible := false, name := "Http.Response", ntys := 0
  ctors := [{
    name := "Http.Response", fields := some ["status", "headers", "body"]
    args := [.base "Integer", .list (.data "Pair" [.base "String", .base "String"]), .bytes] }] }

#guard
  let fieldChange := { fixedResponse with ctors := fixedResponse.ctors.map fun c =>
    { c with fields := some ["status", "body", "headers"] } }
  let prepare := fun row => prepareCanonical absoluteInput { (exampleBuiltin []) with dataDecls := [row] }
    (bindingSidecar [absoluteEntry]) []
  match prepare fixedResponse, prepare fieldChange with
  | .ok _, .error e => e == "linked data declaration disagrees with the standard table: [Http.Response]"
  | _, _ => false

private def linkedPrimitive (rows : List BuiltinEntry) : Bool :=
  (checkCanonical absoluteInput (exampleBuiltin rows) (bindingSidecar [absoluteEntry]) []).isOk

#guard
  let row := examplePrim "Integer.toString" [("n", .base "Integer")] (.base "String")
  linkedPrimitive [] && linkedPrimitive [row] && !linkedPrimitive [{ row with ret := .base "Integer" }]

private def showDictionary : TrustedImpl :=
  { signature := {
      name := "impl:0", cls := "class:0", target := .base "Integer"
      tparams := [], dictParams := [] }
    methods := ["meth:0"], supers := []
    bodyKeys := {
      implementation := "Trait.Show.Integer", cls := "Trait.Show"
      methods := [("meth:0", "Trait.Show.Integer.show")], supers := [] } }

private def dictSidecar (rows : List TrustedImpl) : StdlibInput :=
  { group := absoluteInput.group, name := absoluteInput.name, functions := [], impls := rows }

open Benitoite.Release.Refinement.Surface in
private def linkedShow (rows : List BuiltinEntry) : Except String Bool := do
  let int := Ty.base "Integer"
  let str := Ty.base "String"
  let cls : ClassEntry := {
    name := "class:0", supers := [], methods := [⟨"meth:0", methodHeader ["x"] [.tvar 0] str⟩] }
  let base := exampleInput [("x", int)] str (.last (.call
    (.methName (.impl "impl:0" [] []) "meth:0" [] [] [] ["x"] [int] str [])
    [some "x"] [0] [.local 0]))
  let input := { base with classes := [cls], impls := [showDictionary.signature] }
  let sidecar : StdlibInput ← fromJson? (toJson (dictSidecar [showDictionary]))
  let raw ← prepare input (exampleBuiltin rows) sidecar []
  let p := (← checkCanonical input (exampleBuiltin rows) sidecar []).val
  let P := linkProgram (Benitoite.Release.Refinement.StandardModel.program []) p.input.opPrim p.materials.program
  let some d := P.defs "fn:0" | throw "missing Show caller"
  let .meth (.dict "Trait.Show.Integer" [] []) "Trait.Show.show" [] [] [.var 0] [] := d.body
    | throw "wrong Show dictionary or method reference"
  let some impl := P.impls "Trait.Show.Integer" | throw "missing Show implementation"
  let some (.app (.prim "Integer.toString" [] [] []) [.var 0]) := impl.methods "Trait.Show.show"
    | throw "wrong Show method body"
  return exampleAccepted raw && impl.cls == "Trait.Show" && (P.impls "impl:0").isNone &&
    p.accept.methodKey "Trait.Show.Integer" "Trait.Show.show" == "Trait.Show.Integer.show"

#guard
  let string := Ty.base "String"
  let row := examplePrim "Integer.toString" [("n", .base "Integer")] string
  match linkedShow [], linkedShow [row] with
  | .ok true, .ok true => true
  | _, _ => false

private def rejectsImplBinding (rows : List TrustedImpl) (reason : String) : Bool :=
  match (fromJson? (toJson (dictSidecar rows)) : Except String StdlibInput) with
  | .error e => e == reason
  | .ok _ => false

#guard rejectsImplBinding [showDictionary, showDictionary] "duplicate standard implementation binding"
#guard rejectsImplBinding [showDictionary,
  { showDictionary with signature := { showDictionary.signature with name := "impl:1" } }]
  "duplicate standard implementation body key"
#guard rejectsImplBinding [
  { showDictionary with bodyKeys := { showDictionary.bodyKeys with implementation := "unknown" } }]
  "unknown standard implementation body key: unknown"
#guard rejectsImplBinding [
  { showDictionary with bodyKeys := { showDictionary.bodyKeys with methods := [("meth:0", "unknown")] } }]
  "standard implementation member body keys disagree with the standard table: impl:0"
#guard rejectsImplBinding [
  { showDictionary with bodyKeys := { showDictionary.bodyKeys with methods := [] } }]
  "standard implementation member keys are incomplete or duplicate: impl:0"
#guard
  let row := Json.mkObj [("signature", toJson showDictionary.signature),
    ("methods", toJson showDictionary.methods), ("supers", toJson showDictionary.supers)]
  let sidecar := Json.mkObj [("group", toJson absoluteInput.group), ("name", toJson absoluteInput.name),
    ("functions", Json.arr #[]), ("impls", Json.arr #[row])]
  match (fromJson? sidecar : Except String StdlibInput) with
  | .error e => (e.splitOn "bodyKeys").length > 1
  | .ok _ => false

private def monoidDictionary : TrustedImpl :=
  { signature := {
      name := "impl:0", cls := "class:0", target := .base "String"
      tparams := [], dictParams := [] }
    methods := ["meth:0"], supers := ["class:1"]
    bodyKeys := {
      implementation := "Trait.Monoid.String", cls := "Trait.Monoid"
      methods := [("meth:0", "Trait.Monoid.String.empty")]
      supers := [("class:1", "Trait.Monoid.String.super.Semigroup")] } }

private def semigroupDictionary : TrustedImpl :=
  { signature := { monoidDictionary.signature with name := "impl:1", cls := "class:1" }
    methods := ["meth:1"], supers := []
    bodyKeys := {
      implementation := "Trait.Semigroup.String", cls := "Trait.Semigroup"
      methods := [("meth:1", "Trait.Semigroup.String.combine")], supers := [] } }

open Benitoite.Release.Refinement.Surface in
private def linkedSuper (includeSuper : Bool) : Except String Bool := do
  let string := Ty.base "String"
  let cls : ClassEntry := {
    name := "class:0", supers := ["class:1"], methods := [⟨"meth:0", methodHeader [] [] (.tvar 0)⟩] }
  let clsSuper : ClassEntry := {
    name := "class:1", supers := []
    methods := [⟨"meth:1", methodHeader ["x", "y"] [.tvar 0, .tvar 0] (.tvar 0)⟩] }
  let base := exampleInput [] string (.last
    (.call (.methName (.impl "impl:0" [] []) "meth:0" [] [] [] [] [] string []) [] [] []))
  let classes := if includeSuper then [cls, clsSuper] else [cls]
  let rows := if includeSuper then [monoidDictionary, semigroupDictionary] else [monoidDictionary]
  let input := { base with classes, impls := rows.map (·.signature) }
  let p := (← checkCanonical input (exampleBuiltin []) (dictSidecar rows) []).val
  let P := linkProgram (Benitoite.Release.Refinement.StandardModel.program []) p.input.opPrim p.materials.program
  let some impl := P.impls "Trait.Monoid.String" | throw "missing Monoid implementation"
  let some (.dict "Trait.Semigroup.String" [] []) := impl.supers "Trait.Semigroup"
    | throw "wrong Monoid superclass evidence"
  let some s := P.impls "Trait.Semigroup.String" | throw "missing Semigroup implementation"
  return (s.methods "Trait.Semigroup.combine").isSome

#guard match linkedSuper false, linkedSuper true with
  | .ok true, .ok true => true
  | _, _ => false

#guard rejectsImplBinding [
  { monoidDictionary with bodyKeys := { monoidDictionary.bodyKeys with supers := [("class:1", "unknown")] } }]
  "standard implementation member body keys disagree with the standard table: impl:0"

open Benitoite.Release.Refinement.Surface in
private def linkedResource (id : Nat) : Except String Bool := do
  let name := s!"{id}:[]"
  let input := exampleInput [("r", .opaque name .top)] (.base "Unit") (.last .unit)
  let b := { (exampleBuiltin []) with
    resources := [id], opaqueNames := [(name, "Benitoite.IO.File.Reader")] }
  let p := (← checkCanonical input b (dictSidecar []) []).val
  let some defn := p.materials.program.defs "fn:0" | throw "missing resource probe"
  let [.opaque "File.Reader" _] := defn.params | throw "wrong resource type name"
  return ["File.Reader", "File.Writer", "Http.Listener", "Http.Exchange"].all p.input.B.isResource &&
    !p.input.B.isResource name && !p.input.B.isResource "IOError"

#guard match linkedResource 41, linkedResource 42 with
  | .ok true, .ok true => true
  | _, _ => false

/-! 正規名の入口は、利用者のレコードと data を使う外部宣言を受理する（設計書 03-10「Type correspondence」）。外部宣言は利用者の
data を含む宣言表の上で検査するので、未知の型と型の数の不一致は断る。 -/
private def userBox : DataEntry := {
  package := "root", typeName := "Box", name := "Box", ntys := 1, variances := [.covariant],
  isRecord := false, extensible := false, builtin := .ordinary,
  ctors := [⟨some "Empty", none, "Box.Empty", []⟩, ⟨some "Full", none, "Box.Full", [.base "Integer", .tvar 0]⟩] }

private def userPoint : DataEntry := {
  package := "root", typeName := "Point", name := "Point", ntys := 0,
  isRecord := true, extensible := false, builtin := .ordinary,
  ctors := [{ name := "Point", fields := some ["x", "y"], args := [.base "Integer", .base "Integer"] }] }

private def userExternal (param ret : Ty) : Except String Unit :=
  let header : Header := {
    tparams := [], neffs := 0, effParams := [], names := ["x"], params := [param], ret, eff := [] }
  let input := { exampleInput [] (.base "Unit") (.last .unit) with
    externals := [.function 0 4 "probe" header []] }
  (checkCanonical input { (exampleBuiltin []) with dataDecls := [userBox, userPoint] }
    (bindingSidecar []) []).map fun _ => ()

private def rejectsExternal (param ret : Ty) (name : String) : Bool :=
  match userExternal param ret with
  | .error e => e == s!"external data declaration missing or wrong arity: {name}"
  | .ok _ => false

#guard (userExternal (.base "Integer") (.data "Point" [])).isOk
#guard (userExternal (.data "Box" [.base "Integer"]) (.data "Option" [.data "Point" []])).isOk
#guard rejectsExternal (.data "Unknown" []) (.base "Integer") "Unknown"
#guard rejectsExternal (.data "Box" []) (.base "Integer") "Box"
#guard rejectsExternal (.base "Integer") (.data "Point" [.base "Integer"]) "Point"

end CompletionExamples

end Benitoite.Exchange.CheckInput
