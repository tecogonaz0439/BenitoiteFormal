import Benitoite.Exchange.CheckInput

/-! Rust が採取した標準宣言を、交換の読者が使う静的な表にする。 -/
namespace Benitoite.Exchange.V19
open Lean Benitoite.Release.Refinement
open Benitoite.Release.Refinement.StandardStatic

structure OpaqueDecl where
  id : Nat
  name : String
  arity : Nat
  resource : Bool
  deriving FromJson

private structure BodyRow where
  key : String
  scope : Scope
  deriving FromJson

private structure ImplementationKey where
  key : String
  cls : String
  methods : List (String × String)
  supers : List (String × String)
  deriving FromJson

/-- 同じ資料の正規鍵と形成用の宣言を保持する。 -/
structure StandardDocument where
  catalog : Catalog
  prims : List BuiltinEntry
  effects : List EffectEntry
  data : List DataEntry
  opaques : List OpaqueDecl
  operators : List OperatorEntry
  statePure : List String
  effKinds : List KindEntry
  valKinds : List KindEntry
  admitsR : List AdmitsEntry
  valContents : List ContentEntry
  functions : List (String × SurfaceDef)
  classes : List ClassEntry
  implSignatures : List ImplEntry

private def signature (h : Header) (dictParams : List (String × Nat)) : Except String Signature := do
  h.validateNoFail
  checkNames h.names h.params.length
  let eff ← h.eff.mapM fun a => match a with
    | .name n ix => pure (EffectAtom.atom (.name n ix))
    | .rho i => pure (EffectAtom.atom (.rho i))
    | .fail ty => EffectAtom.failure <$> ty.toRelease
  return ⟨← h.typeContext, h.effParams.map (·.noFail), dictParams, h.names,
    ← h.params.mapM Ty.toRelease, ← h.ret.toRelease, eff, h.rangeParams, h.proofSteps⟩

private def primitiveRow (rules : List AdmitsEntry) (p : BuiltinEntry) :
    Except String (String × PrimitiveRow) := do
  let execution ← match StandardModel.resourceClassifications.lookup p.name with
    | some classification => pure classification.execution
    | none => Execution.existing <$> primKind p.kind
  let sig ← (match composedSignatures.lookup p.name with
    | some sig => pure sig
    | none => do
      let h : Header := ⟨p.tparams.map (fun c => (c.equality, c.key)), p.tparamKinds,
        p.neffs, p.effParams, p.names, p.params, p.ret, p.eff, p.rkinds, none⟩
      return .declared (← signature h p.classConstraints) (p.tparams.map (·.ordered)) : Except String PrimitiveSignature)
  let (op, issuer) := if p.kind == "pathBases" then (none, p.opEff) else (p.opEff, none)
  let rule := (rules.find? (·.name == p.name)).map fun r => match r.rule with
    | .any => RangeAdmission.any
    | .covers i j => .covers i j
  return (p.name, ⟨sig, execution, op, issuer, p.shape, rule⟩)

/-- 範囲を束縛しない署名に渡せる列は空だけであり、共通の Top の条件を満たす。 -/
theorem rangeAdmissible_without_params (B : Builtins) (name : String) (s : PrimSig)
    (h : s.rkinds = []) (rs : List RangeExpr) :
    B.RangeAdmissible name s rs ↔ rs = [] := by
  constructor
  · intro accepted
    have len := accepted.1
    simp [h] at len
    exact len
  · rintro rfl
    simp [Builtins.RangeAdmissible, h]

private def addFunction (rows : List (String × FunctionRow)) (row : BodyRow) :
    Except String (List (String × FunctionRow)) := do
  match row.scope with
  | .inScope body _ =>
    if body.implementation.isSome || (rows.lookup row.key).isSome then return rows
    let sig ← signature body.header body.dictParams
    return (row.key, .surface sig body.coverageView (← body.body.toSurface)) :: rows
  | .accessor _ ctor field _ _ =>
    if (rows.lookup row.key).isSome then return rows
    return (row.key, .accessor ctor field) :: rows
  | .outOfScope _ => return rows

private def implementationRow (decls : List ImplEntry) (bodies : List BodyRow) (i : ImplementationKey) :
    Except String (String × ImplementationRow) := do
  let some d := decls.find? (·.name == i.key) | throw s!"missing standard implementation: {i.key}"
  unless d.cls == i.cls do throw s!"standard implementation class mismatch: {i.key}"
  let sig : Benitoite.Release.Refinement.Surface.ImplSig :=
    ⟨d.tparams.map (fun (e,k) => ⟨e,k⟩), d.dictParams, d.cls, ← d.target.toRelease, []⟩
  let members ← i.methods.mapM fun (decl, key) => do
    let some row := bodies.find? (·.key == key) | throw s!"missing standard method body: {key}"
    let .inScope s _ := row.scope | throw s!"standard method has no body: {key}"
    unless s.implementation == some i.key && s.method == some decl do
      throw s!"wrong standard method owner: {key}"
    return (⟨decl, key, s.coverageView, ← s.body.toSurface⟩ : MethodBody)
  let supers ← i.supers.mapM fun (cls, key) => do
    let found := bodies.flatMap fun row => match row.scope with
      | .inScope s _ => if s.implementation == some i.key then s.supers else []
      | _ => []
    let rows := (found.filter (·.1 == cls)).map Prod.snd
    let some dictionary := rows.head? | throw s!"missing standard super: {key}"
    unless rows.all (fun other => toJson other == toJson dictionary) do
      throw s!"different bodies for standard super: {key}"
    return (⟨cls, key, ← dictionary.toSurface⟩ : SuperBody)
  return (i.key, ⟨sig, members, supers⟩)

private def standardDocument (digest : String) (j : Json) : Except String StandardDocument := do
  let identity : Identity := ⟨← j.getObjValAs? Nat "revision", ← j.getObjValAs? String "profile", digest⟩
  let data ← j.getObjValAs? (List DataEntry) "data"
  unless data.map (·.name) == StandardStatic.dataRows.map Prod.fst do
    throw "catalog data keys or declaration order disagree"
  let prims ← j.getObjValAs? (List BuiltinEntry) "primitives"
  let effects ← j.getObjValAs? (List EffectEntry) "effects"
  let opaques ← j.getObjValAs? (List OpaqueDecl) "opaque"
  let effKinds ← j.getObjValAs? (List KindEntry) "effKinds"
  let valKinds ← j.getObjValAs? (List KindEntry) "valKinds"
  let admitsR ← standardRangeRules prims (← j.getObjValAs? (List AdmitsEntry) "admitsR")
  let valContents ← j.getObjValAs? (List ContentEntry) "valContents"
  let contents ← ContentEntry.table valContents
  let operators ← j.getObjValAs? (List OperatorEntry) "operators"
  let bodies ← j.getObjValAs? (List BodyRow) "definitions"
  let classEntries ← j.getObjValAs? (List ClassEntry) "classes"
  let implSignatures ← j.getObjValAs? (List ImplEntry) "implSignatures"
  let implementationKeys ← j.getObjValAs? (List ImplementationKey) "implementations"
  let aliasEntries ← j.getObjValAs? (List AliasEntry) "aliases"
  let constEntries ← j.getObjValAs? (List ConstantEntry) "constants"
  let outside ← j.getObjValAs? (List String) "outside"
  unless outside == StandardModel.outsideNames do throw "different standard excluded primitives"
  let supportedPrims ← prims.filterM fun p => do
    if outside.contains p.name then return false
    unless p.unconvertibleTypes.isEmpty do throw s!"unsupported standard primitive signature: {p.name}"
    return true
  let catalog : Catalog := {
    identity
    primitives := ← supportedPrims.mapM (primitiveRow admitsR)
    operators := ← operators.mapM fun op => do
      let name := op.name ++ ".refined"
      return ⟨op.op, ← op.operand.mapM Ty.toRelease, op.name,
        if supportedPrims.any (·.name == name) then some name else none⟩
    operations := []
    effects := effects.map fun e => (e.name, ⟨e.ops, e.issuers, e.declaredRange, KindEntry.lookup effKinds e.name⟩)
    failure := ⟨"Failure.Fail", "Failure.raise"⟩
    effectAliases := ← j.getObjValAs? (List (String × List String)) "effectAliases"
    dataTypes := StandardStatic.dataRows
    opaqueTypes := opaques.map fun o => (o.name, ⟨o.arity, o.resource, KindEntry.lookup valKinds o.name,
      contents.lookup o.name⟩)
    aliases := ← aliasEntries.mapM fun a => do return (a.name, ← a.toSurface)
    constants := ← constEntries.mapM fun c => do return (c.name, ⟨← c.ty.toRelease, ← c.body.toSurface⟩)
    functions := ← bodies.foldlM addFunction coreFunctions
    classes := ← classEntries.mapM fun c => do
      let methods ← c.methods.mapM fun m => do return (m.name, ← signature m.header [])
      return (c.name, ⟨c.argumentKind, methods, c.supers⟩)
    implementations := ← implementationKeys.mapM (implementationRow implSignatures bodies)
    outside := (outside.map fun n => (⟨.primitive, n⟩, "outside the formalized execution rules")) ++
      bodies.filterMap fun row => match row.scope with
        | .outOfScope reasons => some (⟨.function, row.key⟩, String.intercalate "; " reasons)
        | _ => none }
  let functions := bodies.filterMap fun row => match row.scope with
    | .inScope b _ => if b.implementation.isNone then some (row.key,b) else none
    | _ => none
  return ⟨catalog, supportedPrims, effects, data, opaques, operators, ← j.getObjValAs? _ "statePure",
    effKinds, valKinds, admitsR, valContents, functions, classEntries, implSignatures⟩

/-- ビルド時にハッシュを照合した採取資料を復号する。 -/
def loadStandardDocument : IO StandardDocument := do
  IO.ofExcept (Json.parse standardCatalogText >>= standardDocument standardCatalogDigest)

/-- 三文書の版・標準表と、入力の同一性・順序を照合する。 -/
def StandardDocument.readInputs (doc : StandardDocument) (raw rawB rawS : Json) :
    Except String (CorpusDocument × List (Input × BuiltinInput × StdlibInput)) := do
  let corpus ← readCorpus doc.catalog.identity raw
  let bs ← readBuiltins doc.catalog rawB
  let ss ← readStdlib doc.catalog.identity rawS
  let keys := corpus.inputs.map fun i => (i.group, i.name)
  unless keys == bs.map (fun i => (i.group, i.name)) &&
      keys == ss.map (fun i => (i.group, i.name)) do
    throw "exchange input identities or order disagree"
  for input in corpus.inputs do
    let constants ← input.constantCache
    checkPatternConstants constants
      (input.patternConstants.map fun row => (row.inner, row.value))
  return (corpus, corpus.inputs.zip (bs.zip ss))

private partial def callRangeArguments : Json → Except String (List (List RangeIx))
  | .arr xs => return (← xs.toList.mapM callRangeArguments).flatten
  | .obj fields => do
    let rows ← fields.toArray.toList.mapM fun (key, value) => do
      if ["opName", "opDicts", "methName"].contains key then
        let ranges ← value.getObjValAs? (List RangeIx) "ranges"
        return [ranges]
      callRangeArguments value
    return rows.flatten
  | _ => pure []

/-- 形成器の表を、入力から選んだ鍵とカタログの宣言だけで構成する。 -/
def StandardDocument.materialize (doc : StandardDocument) (row : V19.BuiltinInput)
    (refs : V19.StdlibInput) (input : Input) :
    Except String (Input × Exchange.BuiltinInput × CheckInput.StdlibInput) := do
  unless input.dataTypes == row.dataDecls.map DataEntry.info do
    throw "corpus/builtin input data type metadata mismatch"
  let names ← refs.canonicalNames doc.catalog
  let carries ← row.dataDecls.mapM fun d => do
    let tmp ← names.rewriteInput { input with dataTypes := [d.info] }
    let [info] := tmp.dataTypes | throw "wrong input data declaration count"
    unless info.name == d.name do throw s!"input data overlaps a standard reference: {d.name}"
    -- 固有の宣言に現れる標準型の参照にも同じ名前の対応を使う。
    let value ← CanonicalNames.V19.normalizeOpaqueApplications doc.catalog (toJson d)
    let value ← names.rewriteDataDeclaration value
    fromJson? value
  let prims ← row.primitives.mapM fun r => do
    let some p := doc.prims.find? (·.name == r.name) | throw s!"catalog primitive not formed: {r.name}"
    return p
  let effects ← row.effects.mapM fun e => do
    let some r := doc.effects.find? (·.name == e) | throw s!"catalog effect not formed: {e}"
    return r
  let qualified (o : OpaqueDecl) := match o.name with
    | "File.Reader" => some "Benitoite.IO.File.Reader"
    | "File.Writer" => some "Benitoite.IO.File.Writer"
    | "Http.Listener" => some "Benitoite.Network.Http.Listener"
    | "Http.Exchange" => some "Benitoite.Network.Http.Exchange"
    | _ => none
  let builtin : Exchange.BuiltinInput := {
    group := row.group, name := row.name, prims, effects
    dataDecls := doc.data ++ carries, summaries := []
    resources := (doc.opaques.filter (·.resource)).map (·.id)
    opaqueNames := doc.opaques.filterMap fun o => (qualified o).map fun name => (s!"{o.id}:[]", name)
    statePure := doc.statePure.filter fun n => prims.any (·.name == n)
    supplementalData := [], supplementalPrims := []
    effKinds := doc.effKinds.filter fun k => row.effects.contains k.name
    valKinds := doc.valKinds, admitsR := doc.admitsR.filter fun r => prims.any (·.name == r.name)
    valContents := doc.valContents }
  let functions ← refs.functions.mapM fun f => do
    let some signature := doc.functions.lookup f.bodyKey | throw s!"missing standard function signature: {f.bodyKey}"
    return (⟨f.name, f.bodyKey, signature.header, signature.dictParams⟩ : CheckInput.FunEntry)
  let impls ← refs.impls.mapM fun i => do
    let some signature := doc.implSignatures.find? (·.name == i.bodyKeys.implementation)
      | throw s!"missing standard implementation signature: {i.bodyKeys.implementation}"
    let some implementation := doc.catalog.implementations.lookup i.bodyKeys.implementation
      | throw s!"missing standard implementation: {i.bodyKeys.implementation}"
    let methods := implementation.methods.map (·.member)
    let supers := implementation.supers.map (·.cls)
    return (⟨{ signature with name := i.name }, methods, supers,
      ⟨i.bodyKeys.implementation, i.bodyKeys.cls, methods.zip (i.bodyKeys.methods.map Prod.snd),
        supers.zip (i.bodyKeys.supers.map Prod.snd)⟩⟩ : CheckInput.TrustedImpl)
  let classKeys := refs.standardRefs.filterMap fun r => if r.kind == .class then some r.keys.2 else none
  let classes := doc.classes.filter fun c => classKeys.contains c.name
  let input := { input with
    dataTypes := builtin.dataDecls.map DataEntry.info
    classes := input.classes ++ classes
    impls := input.impls ++ impls.map (·.signature) }
  let accessorKeys := refs.standardRefs.filterMap fun r =>
    if r.kind == .accessor then some r.keys.2 else none
  let stdlib : CheckInput.StdlibInput := {
    group := refs.group, name := refs.name, functions, impls, accessorKeys }
  let ranges ← callRangeArguments (toJson input.definitions)
  -- 操作・メソッドの範囲引数で、入力が参照する宣言の原子の像を候補に加える。
  let base := CheckInput.atomsFor input builtin stdlib doc.operators
  let images := ranges.eraseDups.flatMap (instAtoms base)
  return ({input with candidates := (input.candidates ++ images).eraseDups}, builtin, stdlib)

/-- 旧入口と同じ view と参照の検査を、標準宣言を加えた後で行う。 -/
def StandardDocument.comparisonInput (doc : StandardDocument)
    (row : Input × BuiltinInput × StdlibInput) : Except String (Input × Exchange.BuiltinInput) := do
  let (input, b, s) := row
  let (input, builtins, _) ← doc.materialize b s (← CheckInput.normalizeV19 doc.catalog input s)
  input.validateViews
  for n in referencedData (toJson input) do
    unless input.dataTypes.any (·.name == n) do throw s!"missing data type metadata: {n}"
  return (input, builtins)

end Benitoite.Exchange.V19
