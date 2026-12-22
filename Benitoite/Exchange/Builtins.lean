import Benitoite.Exchange.Convert
import Benitoite.Exchange.StandardSource
import Benitoite.Release.BuiltinTable
import Benitoite.Release.Refinement.VarianceSyntax
import Benitoite.Release.Refinement.StandardKeyTyping
import Benitoite.Release.Refinement.StandardModelCompletion
import Benitoite.Release.Refinement.Surface.CheckCompare

/-! 契約名とソース順を保持する独立した交換の入口。
設計書 07-04「Tools and locations」の検査対象と既存形式を区別する。 -/
namespace Benitoite.Exchange
open Lean
open Benitoite.Release.Refinement.StandardModel (ResourceClassification resourceClassifications)

deriving instance ToJson, FromJson for Benitoite.Release.Refinement.Variance, Benitoite.Release.Refinement.Polarity

structure PrimConstraint where
  equality : Bool
  key : Bool
  ordered : Bool
  deriving BEq, ToJson, FromJson

structure BuiltinEntry where
  name : String
  tparams : List PrimConstraint
  tparamKinds : List Benitoite.Release.Refinement.TyKind := tparams.map (fun _ => .value)
  neffs : Nat
  effParams : List EffParam
  names : List String
  params : List Ty
  ret : Ty
  eff : Eff
  kind : String
  opEff : Option String
  classConstraints : List (String × Nat)
  unconvertibleTypes : List String
  /-- 範囲の変数ごとの対象の種類（`PrimSig.rkinds`）と IO の形（`PrimSig.shape`）。 -/
  rkinds : List Scope.Domain.Kind
  shape : Scope.Signature.IOShape
  deriving ToJson, FromJson

structure DataCtorEntry where
  constructorName : Option String := none
  fields : Option (List String)
  name : String
  args : List Ty
  deriving ToJson, FromJson

structure DataEntry where
  builtin : Benitoite.Exchange.BuiltinData
  package : String
  typeName : String
  isRecord : Bool
  extensible : Bool
  name : String
  ntys : Nat
  ctors : List DataCtorEntry
  variances : List Benitoite.Release.Refinement.Variance := List.replicate ntys .invariant
  requirements : List Ty := []
  publicBoundary : List (Benitoite.Release.Refinement.Polarity × Ty) := []
  deriving ToJson, FromJson

/-- always は「等値でない型（鍵では Float）を型引数によらず含む」である。 -/
structure TypeSummary where
  always : Bool
  dependsOn : List Nat
  deriving BEq, ToJson, FromJson

structure DataSummary where
  name : String
  eq : TypeSummary
  key : TypeSummary
  deriving ToJson, FromJson

/-- 名前ごとの保持する要求の型（`valContent` の有限の表）。内容は交換の型（`Exchange.Ty`）であり、`Http.RequestIn` には
`Http.ClientRequest` のレコードの型（`{"data":{"name":…,"args":[]}}`）を書く。 -/
structure ContentEntry where
  name : String
  content : Ty
  deriving ToJson, FromJson

/-- 表の項目の内容の型を Release の型へ変換した有限の表。 -/
def ContentEntry.table (xs : List ContentEntry) : Except String (List (String × Benitoite.Release.Refinement.Ty)) :=
  xs.mapM fun e => return (e.name, ← e.content.toRelease)

/-- 有限の表の先頭の項目を引く。同じ名前の重複は `readBuiltins` が拒否し、変換できない内容は `readBuiltins` が拒否する
（変換に失敗した項目は、ここでは項目がないものとして読む）。 -/
def ContentEntry.lookup (xs : List ContentEntry) (n : String) : Option Benitoite.Release.Refinement.Ty :=
  (xs.find? (·.name == n)).bind fun e => e.content.toRelease.toOption

structure BuiltinInput where
  group : String
  name : String
  prims : List BuiltinEntry
  effects : List EffectEntry
  resources : List Nat
  opaqueNames : List (String × String) := []
  dataDecls : List DataEntry
  summaries : List DataSummary
  statePure : List String
  /-- 元の入力が import していない標準ライブラリの宣言。名前は入力の表へ移してある。 -/
  supplementalData : List (String × String)
  supplementalPrims : List String
  /-- 表のデータ（`Builtins.effKind`・`valKind`・`admitsR`・`valContent`）。欄は必須であり、空の表も明示する。
  正しさは信頼の対象である（設計書 07-04「Assumptions of the formalization」）。 -/
  effKinds : List KindEntry
  valKinds : List KindEntry
  admitsR : List AdmitsEntry
  valContents : List ContentEntry
  deriving ToJson, FromJson

structure BuiltinCorpus where
  version : Nat
  inputs : List BuiltinInput
  deriving ToJson, FromJson

def primKind : String → Except String Benitoite.Release.Refinement.PrimKind
  | "pure" => pure .pure | "io" => pure .io | "exit" => pure .exit
  | "refNew" => pure .refNew | "refGet" => pure .refGet | "refSet" => pure .refSet
  | "refUpdate" => pure .refUpdate | "force" => pure .force | "pathBases" => pure .pathBases
  | n => throw s!"unknown primitive kind: {n}"

/-- 旧表の宣言の印を静的に照合する。資源の実行規則はこの照合で選ばない。 -/
def resourceMatchesLegacyKind (expected : ResourceClassification)
    (kind : Benitoite.Release.Refinement.PrimKind) : Bool :=
  match expected.execution with
  | .existing k => kind == k
  | .resourceClose | .resourceRequest => kind == .pure

private def BuiltinEntry.validateResourceClassification (p : BuiltinEntry) : Except String Unit := do
  if let some expected := resourceClassifications.lookup (CanonicalNames.primitiveName p.name) then
    unless resourceMatchesLegacyKind expected (← primKind p.kind) do
      throw s!"builtin resource execution kind mismatch: {p.name}"
    let opEff := p.opEff.map CanonicalNames.effectName
    unless opEff == expected.opEff do
      throw s!"builtin resource operation effect mismatch: {p.name}"
    let effectMatches : Bool := match p.eff, expected.latent with
      | [], none => true
      | [.name label ix], some l => CanonicalNames.effectName label == l && ix == .top
      | _, _ => false
    unless effectMatches do throw s!"builtin resource latent effect mismatch: {p.name}"

namespace V19
open Benitoite.Release.Refinement.StandardStatic (Catalog)

/-- 静的な標準カタログの資源関連行を全件照合する。操作・発行の所属は効果表の側からも読む。 -/
def validateResourceCatalog (catalog : Catalog) : Except String Unit := do
  let state := Benitoite.Release.stateEff
  let [(_, stateRow)] := catalog.effects.filter (fun (l, _) => l == state)
    | throw "expected one State effect row"
  unless stateRow.members.isEmpty do throw "State must have no operations or issuers"
  unless stateRow.declaredRange == .top && stateRow.kind.isNone do
    throw "State must have an unscoped effect row"
  for (name, expected) in resourceClassifications do
    let [(_, row)] := catalog.primitives.filter (fun (key, _) => key == name)
      | throw s!"expected one builtin resource row: {name}"
    unless row.execution == expected.execution do
      throw s!"builtin resource execution kind mismatch: {name}"
    unless row.opEff == expected.opEff && row.issuerEff.isNone do
      throw s!"builtin resource operation effect mismatch: {name}"
    let .declared signature ordered := row.signature
      | throw s!"expected declared builtin resource signature: {name}"
    unless signature.tparams.isEmpty && signature.effParams.isEmpty &&
        signature.dictParams.isEmpty && signature.rangeParams.isEmpty && ordered.isEmpty do
      throw s!"builtin resource signature has parameters outside its value arguments: {name}"
    let effectMatches : Bool := match signature.eff, expected.latent with
      | [], none => true
      | [.atom (.name label ix)], some l => label == l && ix == .top
      | _, _ => false
    unless effectMatches do throw s!"builtin resource latent effect mismatch: {name}"
    let shape : Scope.Signature.IOShape :=
      match expected.opEff.bind Benitoite.Release.TargetTable.effKind with
      | some kind => .topTargeted kind
      | none => .untargeted
    unless row.shape == shape && row.admitsR.isNone do
      throw s!"builtin resource target shape mismatch: {name}"
    if let some label := expected.opEff then
      let [(_, effect)] := catalog.effects.filter (fun (l, _) => l == label)
        | throw s!"expected one builtin resource effect row: {label}"
      unless effect.declaredRange == .top &&
          effect.kind == Benitoite.Release.TargetTable.effKind label do
        throw s!"builtin resource effect range mismatch: {label}"
    let owners := catalog.effects.flatMap fun (label, effect) =>
      (effect.ops.filter (· == name)).map (fun _ => label)
    unless owners == expected.opEff.toList &&
        !catalog.effects.any (fun (_, effect) => effect.issuers.contains name) &&
        !catalog.operations.any (fun (key, _) => key == name) do
      throw s!"builtin resource effect membership mismatch: {name}"
  for (name, row) in catalog.primitives do
    match row.execution with
    | .resourceClose | .resourceRequest =>
      unless (resourceClassifications.lookup name).isSome do
        throw s!"unknown builtin resource key: {name}"
    | .existing .resourceClose | .existing .resourceRequest =>
      throw s!"builtin resource execution kind must use the dedicated classification: {name}"
    | .existing _ => pure ()

end V19

/-- ordered の位置は等値・鍵の制約とともに保持し、admits で検査する。 -/
structure PrimMaterial where
  constraints : List Benitoite.Release.BuiltinConstraint
  tparamKinds : List Benitoite.Release.Refinement.TyKind
  names : List String
  neffs : Nat
  params : List Benitoite.Release.Refinement.Ty
  ret : Benitoite.Release.Refinement.Ty
  eff : Benitoite.Release.Refinement.Eff
  kind : Benitoite.Release.Refinement.PrimKind
  opEff : Option String

def PrimMaterial.toPrimSig (m : PrimMaterial)
    (admits : List Benitoite.Release.TParam → List Benitoite.Release.Refinement.Ty → Prop) :
    Benitoite.Release.Refinement.PrimSig where
  tparams := m.constraints.zipWith (fun c k => ⟨⟨c.equality,c.key⟩,k⟩) m.tparamKinds
  neffs := m.neffs
  names := m.names
  params := m.params
  ret := m.ret
  eff := m.eff
  admits := admits
  kind := m.kind
  opEff := m.opEff

structure DataMaterial where
  name : String
  ntys : Nat
  ctors : List (String × Benitoite.Release.Refinement.ConDecl)

/-- opaque の型引数を文字列に埋め込む旧交換形式は、型の置き換えに対応しない。 -/
partial def Ty.hasOpaqueArguments : Ty → Except String Bool
  | .opaqueApp _ args _ => pure (!args.isEmpty)
  | .opaque n _ => do
      if !n.contains ':' then return false
      let pieces := n.splitOn ":"
      let some id := pieces.head? | throw s!"invalid opaque name: {n}"
      if id.toNat?.isNone then throw s!"invalid opaque type id: {n}"
      let args ← Json.parse (String.intercalate ":" pieces.tail)
      let ts ← (fromJson? args : Except String (List Ty))
      return !ts.isEmpty
  | .data _ ts | .tapp _ ts | .external _ ts => do
      return (← ts.mapM Ty.hasOpaqueArguments).any id
  | .fn _ ps r e | .dependentFn _ ps r e => do
      let fs := e.filterMap fun a => match a with | .fail t => some t | _ => none
      return (← r.hasOpaqueArguments) || (← (ps ++ fs).mapM Ty.hasOpaqueArguments).any id
  | .cont a r e => do
      let fs := e.filterMap fun x => match x with | .fail t => some t | _ => none
      return (← (a :: r :: fs).mapM Ty.hasOpaqueArguments).any id
  | .list t | .reference t | .lazyT t | .set t | .dict _ t | .refined t _ => t.hasOpaqueArguments
  | .map k v => do return (← k.hasOpaqueArguments) || (← v.hasOpaqueArguments)
  | _ => pure false

def BuiltinEntry.hasOpaqueArguments (b : BuiltinEntry) : Except String Bool := do
  return (← b.ret.hasOpaqueArguments) || (← b.params.mapM Ty.hasOpaqueArguments).any id

/-- 補った標準ライブラリの型も、同じ入力のデータ型の表を参照していることを確かめる。 -/
partial def Ty.checkDataNames (ds : List DataEntry) : Ty → Except String Unit
  | .data n ts => do
      let some d := ds.find? (fun d => d.name == n) | throw s!"missing data declaration: {n}"
      if d.ntys != ts.length then throw s!"data type arity mismatch: {n}"
      ts.forM (Ty.checkDataNames ds)
  | .ctor (.data n) =>
      if ds.any (fun d => d.name == n) then pure () else throw s!"missing data constructor type: {n}"
  | .tapp _ ts | .external _ ts | .opaqueApp _ ts _ => ts.forM (Ty.checkDataNames ds)
  | .fn _ ps r e | .dependentFn _ ps r e => do
      ps.forM (Ty.checkDataNames ds)
      r.checkDataNames ds
      (e.filterMap fun a => match a with | .fail t => some t | _ => none).forM (Ty.checkDataNames ds)
  | .cont a r e => do
      a.checkDataNames ds
      r.checkDataNames ds
      (e.filterMap fun x => match x with | .fail t => some t | _ => none).forM (Ty.checkDataNames ds)
  | .list t | .reference t | .lazyT t | .set t | .dict _ t | .refined t _ => t.checkDataNames ds
  | .map k v => do k.checkDataNames ds; v.checkDataNames ds
  | _ => pure ()

/-- 書式化の内部頭は名前で固定署名へ対応付け、δの算法を仮定へ追加しない。 -/
def BuiltinEntry.validateFormat (b : BuiltinEntry) : Except String Unit := do
  if !b.name.startsWith "%Format." then return
  let types : List Benitoite.Release.Refinement.Ty := [
    .base .integer, .base .integer8, .base .integer16, .base .integer32,
    .base .byte, .base .unsignedInteger16, .base .unsignedInteger32, .base .unsignedInteger64,
    .base .float, .base .float32, .base .decimal, .base .string, .base .character, .base .boolean]
  let names := ["Integer", "Integer8", "Integer16", "Integer32", "Byte", "UnsignedInteger16",
    "UnsignedInteger32", "UnsignedInteger64", "Float", "Float32", "Decimal", "String", "Character", "Boolean"]
  let some pair := (types.zip names).find? (fun (_, n) => "%Format." ++ n == b.name)
    | throw s!"unknown format builtin: {b.name}"
  let t := pair.1
  let actual : Benitoite.Release.Refinement.Ty := .fn b.names (← b.params.mapM Ty.toRelease)
    (← b.ret.toRelease) (← b.eff.toRelease)
  if !Benitoite.Release.Refinement.Surface.CheckCompare.rawTyEq [] actual (.fn ["value", "kind", "align", "sign", "alternate", "zero", "width", "precision"]
    [t,.base .integer,.base .integer,.base .integer,.base .boolean,.base .boolean,.base .integer,.base .integer]
    (.base .string) Benitoite.Release.Refinement.Eff.empty) ||
      !b.eff.isEmpty || !b.tparams.isEmpty ||
      b.neffs != 0 || !b.effParams.isEmpty || b.kind != "pure" || b.opEff.isSome ||
      !b.classConstraints.isEmpty || !b.unconvertibleTypes.isEmpty then
    throw s!"invalid format builtin signature: {b.name}"

/-- 対象外の印を信頼して、変換できない型を黙って通さない。 -/
def BuiltinEntry.toMaterial (b : BuiltinEntry) : Except String PrimMaterial := do
  b.validateFormat
  b.validateResourceClassification
  checkNames b.names b.params.length
  if b.tparamKinds.length != b.tparams.length then throw s!"type parameter kind count mismatch: {b.name}"
  let h : Header := {
    tparams := b.tparams.map (fun c => (c.equality,c.key)), tparamKinds := b.tparamKinds
    neffs := b.neffs, effParams := b.effParams, names := b.names
    params := b.params, ret := b.ret, eff := b.eff }
  h.validateNoFail
  if !b.classConstraints.isEmpty then throw s!"typeclass constraints: {b.name}"
  if (← b.hasOpaqueArguments) then throw s!"opaque type arguments: {b.name}"
  let kind ← match resourceClassifications.lookup (CanonicalNames.primitiveName b.name) with
    | some expected => do
      b.validateResourceClassification
      pure expected.execution.kind
    | none => primKind b.kind
  return {
    constraints := b.tparams.map (fun c => ⟨c.equality, c.key, c.ordered⟩)
    tparamKinds := b.tparamKinds
    names := b.names
    neffs := b.neffs
    params := ← b.params.mapM Ty.toRelease
    ret := ← b.ret.toRelease
    eff := ← b.eff.toRelease
    kind := kind
    opEff := b.opEff }

/-- 署名に範囲の変数の種類と IO の形を入れる（材料 `PrimMaterial` は持たないので、署名を作った後に入れる）。 -/
def BuiltinEntry.withRanges (b : BuiltinEntry) (sg : Benitoite.Release.Refinement.PrimSig) : Benitoite.Release.Refinement.PrimSig :=
  { sg with rkinds := b.rkinds, shape := b.shape }

def DataEntry.info (d : DataEntry) : DataTypeInfo :=
  ⟨d.builtin, d.package, d.name, d.typeName, d.isRecord, d.extensible,
    d.ctors.map (fun c => (c.name, c.constructorName.getD ""))⟩

/-- 効果表の二つの列と、署名から得た所属・発行・範囲を照合する。 -/
def validateEffects (b : BuiltinInput) : Except String Unit := do
  let unique := fun (ns : List String) => ns.eraseDups.length == ns.length
  if !unique (b.prims.map (fun p => CanonicalNames.primitiveName p.name)) then throw "duplicate primitive name"
  if !unique (b.effects.map (fun e => CanonicalNames.effectName e.name)) then throw "duplicate builtin effect name"
  if !unique (b.effKinds.map (·.name)) then throw "duplicate effect kind entry"
  let members := b.effects.flatMap fun e => e.ops ++ e.issuers
  if !unique members then throw "duplicate builtin effect member"
  for e in b.effects do
    let canonical := CanonicalNames.effectName e.name
    if ["IO.All", "Failure.Fail"].contains canonical then
      throw s!"builtin effect is not an ordinary named effect: {e.name}"
    let kind := KindEntry.lookup b.effKinds e.name
    if let some k := Benitoite.Release.TargetTable.effKind canonical then
      if kind != some k then throw s!"builtin effect kind mismatch: {e.name}"
    let .fixed declared := e.declaredRange
      | throw s!"builtin effect range must be fixed: {e.name}"
    checkRefinedRangeInput declared
    match kind with
    | some k =>
      if !(decide (declared.FitsKind k)) then throw s!"builtin effect range kind mismatch: {e.name}"
    | none =>
      if e.declaredRange != .top then throw s!"unscoped builtin effect range must be Top: {e.name}"
    let declaredPrims := b.prims.filter (fun p => p.opEff == some e.name)
    let (issuers, ops) := declaredPrims.partition (fun p => p.kind == "pathBases")
    if e.issuers.length != issuers.length || !issuers.all (fun p => e.issuers.contains p.name) then
      throw s!"builtin issuer membership mismatch: {e.name}"
    if e.ops.length != ops.length || !ops.all (fun p => e.ops.contains p.name) then
      throw s!"builtin operation membership mismatch: {e.name}"
    if canonical == "Process.Environment" &&
        e.issuers.map CanonicalNames.primitiveName != ["Example.pathBases"] then
      throw s!"missing Environment issuer: {e.name}"
    for p in declaredPrims do
      if !(p.kind == "io" || p.kind == "exit" || p.kind == "pathBases") then
        throw s!"invalid builtin effect member kind: {p.name}"
      let [.name label ix] := p.eff | throw s!"builtin signature effect mismatch: {p.name}"
      if label != e.name then throw s!"builtin signature effect mismatch: {p.name}"
      checkRefinedIxInput p.rkinds.length ix
      if p.kind == "pathBases" &&
          (canonical != "Process.Environment" || ix != .top ||
            !p.params.isEmpty || !p.tparams.isEmpty || p.neffs != 0 || !p.rkinds.isEmpty ||
            p.ret != .pathBases || p.shape != .untargeted ||
            !p.classConstraints.isEmpty || !p.unconvertibleTypes.isEmpty) then
        throw s!"invalid pathBases signature: {p.name}"
      match ix, kind with
      | .fixed r, some k =>
        if !(decide (r.FitsKind k ∧ declared.Covers r)) then
          throw s!"builtin signature effect range mismatch: {p.name}"
      | .rvar i, some k =>
        if p.rkinds[i]? != some k || e.declaredRange != .top then
          throw s!"builtin signature effect range mismatch: {p.name}"
      | _, none =>
        if ix != .top then throw s!"unscoped builtin signature effect range must be Top: {p.name}"
  for p in b.prims do
    p.validateResourceClassification
    if CanonicalNames.primitiveName p.name == "Example.pathBases" && p.kind != "pathBases" then
      throw s!"invalid pathBases kind: {p.name}"
    if (["io", "exit", "pathBases"].contains p.kind || p.opEff.isSome) && !members.contains p.name then
      throw s!"builtin effect member missing from effect table: {p.name}"
  for k in b.effKinds do
    if !b.effects.any (·.name == k.name) then throw s!"missing scoped builtin effect: {k.name}"

/-- data の宣言の形。標準の Result と Option の構成子の形と、record の印と構成子の欄の一致を照合する。
印と欄のどちらか一方を信用しない（corpus と表の両方の印が同じ誤りを持っても、構成子の欄で拒否する）。 -/
def DataEntry.validateShape (d : DataEntry) : Except String Unit := do
  validateBuiltinShape d.builtin d.ntys d.isRecord (d.ctors.map fun c =>
    (c.constructorName.getD "", c.args.map fun t => match t with | .tvar n => some n | _ => none))
  if d.isRecord != d.ctors.any (fun c => c.fields.isSome) ||
      (d.isRecord && d.ctors.length != 1) then throw "data isRecord/fields mismatch"

/-- 組込みの表の一つの行の、効果・表のデータ・要求の型・署名・data の宣言の検査。 -/
def BuiltinInput.validateMaterial (i : BuiltinInput) : Except String Unit := do
  validateEffects i
  -- 表のデータは名前ごとに一つ。同じ名前の二つの項目のどちらかを黙って選ばない。
  let unique := fun (ns : List String) => ns.eraseDups.length == ns.length
  if !unique (i.effKinds.map (·.name)) || !unique (i.valKinds.map (·.name)) ||
      !unique (i.admitsR.map (·.name)) || !unique (i.valContents.map (·.name)) then
    throw "duplicate table data entry"
  -- 保持する要求の型は Release の型へ変換できなければならない（変換できない項目を黙って欠かさない）。
  let _ ← ContentEntry.table i.valContents
  for p in i.prims do
    if p.tparams.length != p.tparamKinds.length then throw "type parameter kind count mismatch"
    p.validateFormat
  validateDataTypes (i.dataDecls.map DataEntry.info)
  i.dataDecls.forM DataEntry.validateShape

/-- 交換文書の外で組み立てた組込みの表の行（標準本体の採取資料と例）を、表の本文と同じ欄・範囲・整数の検査と
行の検査に通して読む。版と標準表の識別子を持たないので、外部から受け取る文書には使わない（外部の表は `readBuiltins`
が table 10 として読む）。Result の構成子の名前は篩付きの表層の名前へ写す（`CanonicalNames.resultJson`）。 -/
def readBuiltinMaterial (inputs : Json) : Except String (List BuiltinInput) := do
  let j := Json.mkObj [("inputs", inputs)]
  validateBody "builtins" j
  let rows ← (CanonicalNames.resultJson j).getObjVal? "inputs"
  let bs : List BuiltinInput ← fromJson? rows
  if toJson bs != rows then throw "unexpected builtin fields"
  bs.forM BuiltinInput.validateMaterial
  return bs

namespace V19

open Benitoite.Release.Refinement.StandardStatic (Catalog)

/-- 入力で使う組込みの鍵。操作と発行の所有者を表の外から推測しない。 -/
structure BuiltinRef where
  name : String
  kind : String
  owner : Option String

/-- 入力ごとに選ばれた参照と、その入力が宣言した data のみを読む。 -/
structure BuiltinInput where
  group : String
  name : String
  primitives : List BuiltinRef
  effects : List String
  dataDecls : List DataEntry

private def readBuiltinRef (prims : List (String × (String × Option String))) (j : Json) :
    Except String BuiltinRef := do
  exactFields ["name", "kind", "owner"] j
  let name ← j.getObjValAs? String "name"
  let kind ← j.getObjValAs? String "kind"
  let owner ← j.getObjValAs? (Option String) "owner"
  let some (expected, expectedOwner) := prims.lookup name | throw s!"unknown builtin catalog key: {name}"
  unless kind == expected do throw s!"builtin reference kind mismatch: {name}"
  unless owner == expectedOwner do throw s!"builtin reference owner mismatch: {name}"
  return ⟨name, kind, owner⟩

private def readBuiltinRows (identity : Benitoite.Release.Refinement.StandardStatic.Identity)
    (prims : List (String × (String × Option String))) (standardEffects : List (String × List String))
    (standardData : List String) (j : Json) : Except String (List BuiltinInput) := do
  let _ ← readHeader identity "builtins" j
  exactFields ["version", "standardTable", "inputs"] j
  rejectUnexchangedTypeArgs j
  let rows ← (← j.getObjValAs? (List Json) "inputs").mapM fun row => do
    exactFields ["group", "name", "primitives", "effects", "dataDecls"] row
    let primitives ← (← row.getObjValAs? (List Json) "primitives").mapM (readBuiltinRef prims)
    let effects ← row.getObjValAs? (List String) "effects"
    let primNames := primitives.map (·.name)
    unless primNames.eraseDups == primNames do throw "duplicate builtin reference"
    unless effects.eraseDups == effects do throw "duplicate standard effect reference"
    for e in effects do
      let some members := standardEffects.lookup e | throw s!"unknown standard effect key: {e}"
      unless members.all primNames.contains do throw s!"missing standard effect member: {e}"
    for primitive in primitives do
      if let some e := primitive.owner then
        unless effects.contains e do throw s!"builtin reference has inactive effect owner: {primitive.name}"
    let dataJson ← row.getObjVal? "dataDecls"
    let dataDecls ← (fromJson? dataJson : Except String (List DataEntry))
    unless toJson dataDecls == dataJson do throw "unexpected input data declaration fields"
    for d in dataDecls do
      if d.package == "stdlib" || standardData.contains d.name then
        throw s!"input data overlaps the standard table: {d.name}"
    validateDataTypes (dataDecls.map DataEntry.info)
    -- corpus の宣言の印は表の宣言の印と照合するので（`StandardDocument.materialize`）、ここで印と欄の一致を確かめる。
    dataDecls.forM DataEntry.validateShape
    return (⟨← row.getObjValAs? String "group", ← row.getObjValAs? String "name",
      primitives, effects, dataDecls⟩ : BuiltinInput)
  let keys := rows.map fun row => (row.group, row.name)
  unless keys.eraseDups == keys do throw "duplicate builtins input identity"
  return rows

/-- table 10 の版・識別子、必須欄、鍵と所有者を照合する。 -/
def readBuiltins (catalog : Catalog) (j : Json) : Except String (List BuiltinInput) :=
  let prims := catalog.primitives.map fun (key, row) =>
    let kind := if row.issuerEff.isSome then "issuer"
      else if row.opEff.isSome then "operation" else "primitive"
    (key, (kind, row.issuerEff.or row.opEff))
  readBuiltinRows catalog.identity prims
    (catalog.effects.map fun (key, row) => (key, row.members)) (catalog.dataTypes.map Prod.fst) j

private def materializeBuiltins (j : Json) : Except String BuiltinCorpus := do
  let data ← Json.parse standardCatalogText
  let identity : Benitoite.Release.Refinement.StandardStatic.Identity :=
    ⟨← data.getObjValAs? Nat "revision", ← data.getObjValAs? String "profile", standardCatalogDigest⟩
  let prims ← data.getObjValAs? (List BuiltinEntry) "primitives"
  let outside ← data.getObjValAs? (List String) "outside"
  let prims := prims.filter fun row => !outside.contains row.name
  let keys := prims.map fun row =>
    let kind := if row.kind == "pathBases" then "issuer"
      else if row.opEff.isSome then "operation" else "primitive"
    (row.name, (kind, row.opEff))
  let effects ← data.getObjValAs? (List EffectEntry) "effects"
  let decls ← data.getObjValAs? (List DataEntry) "data"
  let rows ← readBuiltinRows identity keys
    (effects.map fun e => (e.name, e.ops ++ e.issuers)) (decls.map (·.name)) j
  let statePure ← data.getObjValAs? (List String) "statePure"
  let resources ← (← data.getObjValAs? (List Json) "opaque").filterMapM fun o => do
    if ← o.getObjValAs? Bool "resource" then some <$> o.getObjValAs? Nat "id" else pure none
  let effKinds ← data.getObjValAs? (List KindEntry) "effKinds"
  let valKinds ← data.getObjValAs? (List KindEntry) "valKinds"
  let admitsR ← data.getObjValAs? (List AdmitsEntry) "admitsR"
  let valContents ← data.getObjValAs? (List ContentEntry) "valContents"
  return ⟨tableVersion, rows.map fun row =>
    let primNames := row.primitives.map (·.name)
    { group := row.group, name := row.name
      prims := prims.filter fun p => primNames.contains p.name
      effects := effects.filter fun e => row.effects.contains e.name
      resources, dataDecls := decls ++ row.dataDecls, summaries := []
      supplementalData := [], supplementalPrims := [], valKinds, valContents
      statePure := statePure.filter primNames.contains
      effKinds := effKinds.filter fun e => row.effects.contains e.name
      admitsR := admitsR.filter fun a => primNames.contains a.name }⟩

end V19

/-- table 10 を読み、標準表から入力ごとの組込みの表を作る。旧版の表 8・9 は版で拒否する（`V19.readHeader`）。 -/
def readBuiltins (j : Json) : Except String BuiltinCorpus :=
  V19.materializeBuiltins j

/-- 範囲引数を持つ行の規則を取り出す。範囲引数のない行には追加の制約を許さない。 -/
def standardRangeRules (prims : List BuiltinEntry) (entries : List AdmitsEntry) :
    Except String (List AdmitsEntry) := do
  entries.filterM fun entry => do
    let some p := prims.find? (·.name == entry.name)
      | throw s!"range rule without standard signature: {entry.name}"
    if p.rkinds.isEmpty then
      unless entry.rule == .any do throw s!"range constraint without range parameters: {entry.name}"
      return false
    return true

def DataEntry.toMaterial (d : DataEntry) : Except String DataMaterial := do
  return { name := d.name, ntys := d.ntys, ctors := ← d.ctors.mapM (fun c => do
    if let some fs := c.fields then checkNames fs c.args.length
    return (c.name, { data := d.name, ntys := d.ntys, args := ← c.args.mapM Ty.toRelease })) }

/-- data の宣言の変性と制約・公開境界。 -/
def DataEntry.varianceDecl (d : DataEntry) : Except String Benitoite.Release.Refinement.DataVarianceDecl := do
  return {
    arity := d.ntys, variances := d.variances
    requirements := ← d.requirements.mapM Ty.toRelease
    publicBoundary := ← d.publicBoundary.mapM fun (p, t) => do return (p, ← t.toRelease) }

/-- 宣言順を保存し、網羅性の型からの列挙と Program.cons の材料を同じ表から得る。 -/
def dataConstructors (ds : List DataMaterial) (name : String) :
    List String :=
  ((ds.find? (fun d => d.name == name)).map (fun d => d.ctors.map Prod.fst)).getD []

def constructorDecl (ds : List DataMaterial) (name : String) :
    Option Benitoite.Release.Refinement.ConDecl :=
  ((ds.flatMap (fun d => d.ctors)).find? (fun c => c.1 == name)).map Prod.snd

def BuiltinInput.effectOps (b : BuiltinInput) (name : String) :
    Option (List String) :=
  (b.effects.find? (fun e => e.name == name)).map (fun e => e.ops ++ e.issuers)

/-- リソースの識別子を opaque 名の先頭から読む。Task[T] の引数は判定に使わない。 -/
def BuiltinInput.isResource (b : BuiltinInput) (name : String) : Bool :=
  match (name.splitOn ":").head?.bind String.toNat? with
  | some id => b.resources.contains id
  | none => false

/-- JSON に依存しない要約の宣言へ、同じ入力の名前のままで移す。 -/
def toBuiltinDataDecl (d : DataMaterial) : Benitoite.Release.BuiltinDataDecl :=
  ⟨d.name, d.ntys, d.ctors.map (fun c => Benitoite.Release.Refinement.StandardKeyTyping.carriers c.2.args)⟩

/-- 書き出した summaries はここでは使わず、宣言の型を変換する。 -/
def BuiltinInput.summaryDecls (b : BuiltinInput) : Except String (List Benitoite.Release.BuiltinDataDecl) := do
  return (← b.dataDecls.mapM DataEntry.toMaterial).map toBuiltinDataDecl

/-- 宣言の検査でも直接使える、Lean で計算した要約の表。 -/
def BuiltinInput.summaryTable (b : BuiltinInput) : Except String Benitoite.Release.SummaryTable := do
  validateEffects b
  return Benitoite.Release.dataSummaries (← b.summaryDecls)

/-- ordered を失わずに純粋な判定へ渡す。 -/
def PrimConstraint.toBuiltinConstraint (c : PrimConstraint) : Benitoite.Release.BuiltinConstraint :=
  ⟨c.equality, c.key, c.ordered⟩

/-- 対象外の印のない prim の項目と、その材料の有限の表。対象外の印のある prim は表から除き、それ以外の変換の
失敗は返す。変換は表を作るときに一度だけ行う。 -/
def BuiltinInput.primMaterials (b : BuiltinInput) : Except String (List (BuiltinEntry × PrimMaterial)) :=
  (b.prims.filter fun p => p.unconvertibleTypes.isEmpty && p.classConstraints.isEmpty).mapM
    fun p => do return (p, ← p.toMaterial)

/-- 材料の表から名前で項目を引く。同じ名前が重なるときは先頭を使う。 -/
def primLookup (ms : List (BuiltinEntry × PrimMaterial)) (name : String) : Option (BuiltinEntry × PrimMaterial) :=
  ms.find? (fun p => p.1.name == name)

/-- 型パラメータの制約の判定。ordered を含む制約を、宣言の要約の表で判定する。 -/
def PrimMaterial.admitsDec (S : Benitoite.Release.SummaryTable) (m : PrimMaterial)
    (C : List Benitoite.Release.TParam) (ts : List Benitoite.Release.Refinement.Ty) : Bool :=
  Benitoite.Release.admitsB S m.constraints C (Benitoite.Release.Refinement.StandardKeyTyping.carriers ts)

/-- 項目の署名。制約の命題は同じ判定の真偽である。 -/
def primSignature (S : Benitoite.Release.SummaryTable) (p : BuiltinEntry) (m : PrimMaterial) :
    Benitoite.Release.Refinement.PrimSig :=
  p.withRanges (m.toPrimSig (fun C ts => m.admitsDec S C ts = true))

/-- 材料の表から作る入力ごとの組み込みの表。宣言の検査では実行の欄を使わない。
Reference.get/set は IO の操作ではないので、使われない入力では sig が none になりうる。 -/
def builtinsOf (b : BuiltinInput) (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial)) :
    Benitoite.Release.Refinement.Builtins where
  sig := fun name => (primLookup ms name).map fun (p, m) => primSignature S p m
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := b.isResource
  effects := b.effectOps
  sat := fun C t p => Benitoite.Release.satB S C (Benitoite.Release.Refinement.StandardKeyTyping.carrier t) p = true
  refGet := ((b.prims.find? (fun p => p.kind == "refGet")).map BuiltinEntry.name).getD "Reference.get"
  refSet := ((b.prims.find? (fun p => p.kind == "refSet")).map BuiltinEntry.name).getD "Reference.set"
  effKind := KindEntry.lookup b.effKinds
  valKind := KindEntry.lookup b.valKinds
  admitsR := AdmitsEntry.admitsR b.admitsR
  valContent := ContentEntry.lookup b.valContents

/-- 入力ごとの具体的な組み込みの表。 -/
def mkBuiltins (b : BuiltinInput) : Except String Benitoite.Release.Refinement.Builtins := do
  return builtinsOf b (← b.summaryTable) (← b.primMaterials)

/-- 検査器の型パラメータの制約の判定。表の署名と同じ項目の材料で判定する。 -/
def admitsDecOf (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial))
    (name : String) (C : List Benitoite.Release.TParam) (ts : List Benitoite.Release.Refinement.Ty) : Bool :=
  match primLookup ms name with
  | some (_, m) => m.admitsDec S C ts
  | none => false

/-- 検査器の型の制約の判定。表の `sat` の命題は同じ判定の真偽である。 -/
def satDecOf (S : Benitoite.Release.SummaryTable) (C : List Benitoite.Release.TParam)
    (t : Benitoite.Release.Refinement.Ty) (p : Benitoite.Release.TParam) : Bool :=
  Benitoite.Release.satB S C (Benitoite.Release.Refinement.StandardKeyTyping.carrier t) p

/-- 検査器の範囲の許容の判定。記号付き範囲を核と同じ被覆の規則で判定する。 -/
def admitsRDecOf (b : BuiltinInput) (name : String) (rs : List Benitoite.Release.Refinement.RangeExpr) : Bool :=
  AdmitsEntry.admitsRDec b.admitsR name rs

/-- 型の制約の判定は、表の型の制約と合う（`Check.Input.Sound` の欄 `sat`）。 -/
theorem satDecOf_sound (b : BuiltinInput) (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial)) :
    ∀ C t p, satDecOf S C t p = true → (builtinsOf b S ms).sat C t p :=
  fun _ _ _ h => h

/-- 型パラメータの制約の判定は、表の署名の制約と合う（`Check.Input.Sound` の欄 `admits`）。 -/
theorem admitsDecOf_sound (b : BuiltinInput) (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial)) :
    ∀ name s C ts, (builtinsOf b S ms).sig name = some s → admitsDecOf S ms name C ts = true → s.admits C ts := by
  intro name s C ts hs ha
  unfold admitsDecOf at ha
  cases hl : primLookup ms name with
  | none => simp [hl] at ha
  | some pm =>
    rcases pm with ⟨p, m⟩
    simp only [builtinsOf, hl, Option.map_some, Option.some.injEq] at hs
    subst s
    simp only [hl] at ha
    exact ha

/-- 範囲の許容の判定は、表の範囲の許容と合う（`Check.Input.Sound` の欄 `ranges`）。 -/
theorem admitsRDecOf_sound (b : BuiltinInput) (S : Benitoite.Release.SummaryTable) (ms : List (BuiltinEntry × PrimMaterial)) :
    ∀ name rs, admitsRDecOf b name rs = true → (builtinsOf b S ms).admitsR name rs := by
  intro name rs h
  exact AdmitsEntry.admitsRDec_sound h

end Benitoite.Exchange
