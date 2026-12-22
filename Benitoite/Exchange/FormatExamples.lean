import Benitoite.Exchange.CheckInput
import Benitoite.Release.Refinement.ExternalSignatureLeaves
import Benitoite.Release.Refinement.StandardModelResponse
import Benitoite.Release.Refinement.Surface.CheckOperationRangeExamples

/-! 交換時の省略と明示0を区別する例（設計書 01-12「String interpolation」、07-04「Exchange format for formatted interpolation」）。
脱糖後の定数列だけでは観測できない、表層JSONの書き戻しを確認する。 -/
namespace Benitoite.Exchange.FormatExamples
open Lean

private def roundtrip (precision : Json) : Bool := Id.run do
  let spec := Json.mkObj [("kind", toJson "f"), ("align", toJson "default"),
    ("sign", toJson "default"), ("alternate", toJson false), ("zero", toJson false),
    ("width", Json.null), ("precision", precision)]
  let raw := Json.mkObj [("formatted", Json.mkObj [
    ("ty", toJson (Ty.base "Float")), ("spec", spec)])]
  match (fromJson? raw : Except String InterpPart) with
  | .ok p => return toJson p == raw && (p.toSurface).isOk
  | .error _ => return false

#guard roundtrip Json.null
#guard roundtrip (toJson (0 : Nat))

/-! 外部表の復号・形成と整形式性。型と関数が同じ番号を使い、型の表示名も共有する。
型 0 と 1 は同じ資源、型 2 は同じ成分の別資源である。 -/

open Benitoite.Release.Refinement in
private def externalTypes : List ExternalTypeDecl :=
  [⟨⟨0⟩, ⟨4⟩, "Handle", 0, 7⟩, ⟨⟨1⟩, ⟨4⟩, "Handle", 0, 7⟩, ⟨⟨2⟩, ⟨4⟩, "Handle", 0, 8⟩]

private def externalJson : String := r#"[
  {"type":{"id":0,"component":4,"displayName":"Handle","arity":0,"resource":7}},
  {"type":{"id":1,"component":4,"displayName":"Handle","arity":0,"resource":7}},
  {"type":{"id":2,"component":4,"displayName":"Handle","arity":0,"resource":8}},
  {"function":{"id":0,"component":4,"displayName":"cloneHandle","header":{
    "tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],"names":["handle"],
    "params":[{"external":{"id":0,"args":[]}}],"ret":{"external":{"id":0,"args":[]}},
    "eff":[{"name":{"value":"State","ix":{"fixed":"top"}}}],"rangeParams":[],"proofSteps":null
  },"uses":[{"position":{"argument":{"index":0}},"path":[],"mode":"borrow","typeId":{"mk":{"declaration":0}}},
            {"position":"result","path":[],"mode":"own","typeId":{"mk":{"declaration":0}}}]}}
]"#

namespace ExternalTable
open Benitoite.Release.Refinement

private def signature (mode : ExternalMode) : ExternalSignature :=
  { ExternalSignatureLeaves.handleSignature ⟨4⟩ "cloneHandle" ⟨0⟩ with uses :=
    [⟨.argument 0, [], .borrow, ⟨0⟩⟩, ⟨.result, [], mode, ⟨0⟩⟩] }

private def entries (mode : ExternalMode) : List (ExternalKey × ExternalDecl) :=
  externalTypes.map (fun t => (.type t.id, .type t)) ++
    [(.function ⟨0⟩, .function ⟨0⟩ (signature mode))]

private theorem own_table_wf : (ExternalNominal.program (entries .own)).ExternalWF := by
  refine ⟨by decide, ?_⟩
  intro key decl mem
  simp only [ExternalNominal.program, entries, externalTypes, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact ⟨rfl, rfl⟩ |
    exact ⟨rfl, ExternalSignatureLeaves.handle_wf (td := ⟨⟨0⟩, ⟨4⟩, "Handle", 0, 7⟩) rfl rfl _⟩

private theorem borrow_table_not_wf : ¬ (ExternalNominal.program (entries .borrow)).ExternalWF := by
  intro h
  have wf := h.function_lookup (f := ⟨0⟩) (d := signature .borrow) (by rfl)
  let u : ExternalUse := ⟨.result, [], .borrow, ⟨0⟩⟩
  have own := (ExternalSignatureLeaves.declared_use wf (use := u) (by simp [signature, u])).2.1 rfl
  cases own

private def typeFields (t : ExternalTypeDecl) :=
  (t.id, t.component, t.displayName, t.arity, t.resource)

-- 復号した行の全欄を、整形式性を判定した表と照合する。
-- 形成の有限支持を使い、依存列の比較に State と Fail の列も含める。
private def checkTable (raw : String) (mode : ExternalMode) : Except String Unit := do
  let json ← Json.parse raw
  let decoded : List ExternalEntry ← fromJson? json
  if toJson decoded != json then throw "external JSON is not in the derived form"
  let atoms : List Benitoite.Release.Refinement.Atom := [.name "State" (.fixed .top)]
  let formed ← decoded.mapM (CheckSupport.formedExternal atoms)
  if formed.length != (entries mode).length then throw "external row count mismatch"
  for (actual, expected) in formed.zip (entries mode) do
    if actual.val.1 != expected.1 then throw "external key mismatch"
    match actual.val.2, expected.2 with
    | .type a, .type b =>
      if typeFields a != typeFields b then throw "external type identity mismatch"
    | .function i a, .function j b =>
      if i != j || a.component != b.component || a.displayName != b.displayName ||
          !a.tparams.isEmpty || !a.kinds.isEmpty || a.uses != b.uses ||
          telCompareWith atoms a.parameters b.parameters != .eq then
        throw "external function signature mismatch"
    | _, _ => throw "external row kind mismatch"

private def borrowedResult := externalJson.replace "\"mode\":\"own\"" "\"mode\":\"borrow\""
#guard (checkTable externalJson .own).isOk
#guard (checkTable borrowedResult .borrow).isOk
#guard (checkTable borrowedResult .own).toOption == none

#guard (do
  let j ← Json.parse r#"["element","key","value",{"field":{"constructor":"Wrapped","index":1}}]"#
  let path : List ExternalPathStep ← fromJson? j
  if toJson path != j then throw "unexpected external path JSON"
  return path : Except String (List ExternalPathStep)).toOption ==
    some [.element, .key, .value, .field "Wrapped" 1]

#print axioms own_table_wf
#print axioms borrow_table_not_wf

end ExternalTable

/-! 効果の所属・範囲と差し引きの、交換の形式の必須欄の例。操作宣言の範囲、型に束縛された範囲変数、
呼び出しで具体化する範囲をそれぞれ読む。 -/
namespace Effects
open Benitoite.Release.Refinement (RangeIx OpDecl)
open Benitoite.Release.Refinement.Surface

private def sourceEffect :=
  r#"{"name":"Source","ops":["fetch"],"issuers":[],"declaredRange":{"fixed":"top"}}"#

private def sourceOperation := r#"{
  "name":"fetch","eff":"Source","effectKind":"ordinary","dictParams":[],
  "header":{"tparams":[],"tparamKinds":[],"neffs":0,"effParams":[],
    "names":["path"],"params":[{"scoped":{"name":"Scope.PathIn","kind":"path","ix":{"rvar":0}}}],
    "ret":{"base":{"name":"Unit"}},"eff":[{"name":{"value":"Source","ix":{"fixed":"top"}}}],
    "rangeParams":["path"],"proofSteps":null},
  "declaredRange":{"fixed":"top"}
}"#

private def readEffect (raw : String) : Except String (EffectEntry × List String × RangeIx) := do
  let j ← Json.parse raw
  exactFields ["name", "ops", "issuers", "declaredRange"] j
  let row : EffectEntry ← fromJson? j
  let issuers ← j.getObjValAs? (List String) "issuers"
  if issuers.any row.ops.contains then throw "operation also declared as an issuer"
  let ix ← j.getObjValAs? RangeIx "declaredRange"
  checkRefinedIxInput 0 ix
  return (row, issuers, ix)

private def readOperation (raw : String) : Except String OpEntry := do
  let j ← Json.parse raw
  exactFields ["dictParams", "effectKind", "name", "eff", "header", "declaredRange"] j
  let row : OpEntry ← fromJson? j
  let ix ← j.getObjValAs? RangeIx "declaredRange"
  checkRefinedIxInput row.header.rangeParams.length ix
  validateRanges row.header.rangeParams.length (← j.getObjVal? "header")
  return row

private def callAtom :=
  r#"{"name":{"value":"Source","ix":{"fixed":{"path":{"tree":["data"]}}}}}"#

private def sourceRange (raw : String) : Except String RangeIx := do
  match ← decodeAtom (← Json.parse raw) with
  | .name "Source" ix =>
    checkRefinedIxInput 0 ix
    return ix
  | _ => throw "expected Source atom"

private def formedFetch (ranges : List RangeIx) : Except String (Option Bool) := do
  let (effect, issuers, effectRange) ← readEffect sourceEffect
  let row ← readOperation sourceOperation
  let operation ← row.toRelease
  if effect.name != "Source" || effect.ops != ["fetch"] || row.eff != effect.name ||
      row.name != "fetch" || !issuers.isEmpty || effectRange != .top || row.declaredRange != .top then
    throw "unexpected Source declaration"
  let q := CheckOperationRangeExamples.input
  let declarations := { q.D with ops := fun o => if o == row.name then some operation else none }
  let head := CheckOpenArguments.head q.formation declarations q.builtinSource q.satDec
    q.admitsDec q.admitsRDec [] [] [] [] (.opName row.name [] ranges) .plain
  let ix : RangeIx := .fixed (.absolute (.path (.tree ["data"])))
  return head.map fun (tel, dicts) =>
    dicts.isEmpty && Benitoite.Release.Refinement.telCompareWith q.formation.atoms tel
      (.param "path" (.scoped "Scope.PathIn" .path ix)
        (.done (.base .unit) (.mk (fun a => a == .name "Source" .top) []))) == .eq

#guard (do formedFetch [← sourceRange callAtom] : Except String (Option Bool)).toOption == some (some true)
#guard (formedFetch []).toOption == some none
#guard match readOperation (sourceOperation.replace ",\n  \"declaredRange\":{\"fixed\":\"top\"}" "") with
  | .error message => message == "missing exchange field: declaredRange"
  | .ok _ => false
#guard match readEffect (sourceEffect.replace "\"issuers\":[]," "") with
  | .error message => message == "missing exchange field: issuers"
  | .ok _ => false

-- 交換の位置には非 Top も書ける。Source の製品宣言の例は上の Top の行である。
#guard ((readEffect (sourceEffect.replace "{\"fixed\":\"top\"}"
    "{\"fixed\":{\"path\":{\"tree\":[\"data\"]}}}")).map (·.2.2)).toOption ==
  some (.fixed (.absolute (.path (.tree ["data"]))))
#guard ((readOperation (sourceOperation.replace "\"declaredRange\":{\"fixed\":\"top\"}"
    "\"declaredRange\":{\"rvar\":0}")).map (·.declaredRange)).toOption ==
  some (.rvar 0)
#guard match readOperation (sourceOperation.replace "\"declaredRange\":{\"fixed\":\"top\"}"
    "\"declaredRange\":{\"rvar\":1}") with
  | .error message => message == "range variable outside declaration"
  | .ok _ => false

private def environmentEffect := r#"{
  "name":"Process.Environment","declaredRange":{"fixed":"top"},
  "ops":["Process.arguments","Process.scriptDirectory","Process.environmentVariable","Process.workingDirectory"],
  "issuers":["Example.pathBases"]
}"#

private def environmentObservation := r#"{
  "issuerEffects":["Process.Environment"],
  "handlerObservations":[{"definition":"environment (fn:0)","path":[0,0],
    "effect":{"name":{"value":"Process.Environment","ix":{"fixed":"top"}}},
    "issuesSelected":true,"rustTypeckHandled":false,"rustIrHandled":false}]
}"#

open Benitoite.Release.Refinement
  (Builtins Clause handles issuesSelected handled)

private def environmentOps : List String :=
  ["Process.arguments", "Process.scriptDirectory", "Process.environmentVariable", "Process.workingDirectory"]

private def environmentIssuers : List String := ["Example.pathBases"]

private noncomputable abbrev baseBuiltins := Benitoite.Release.Refinement.StandardModel.baseBuiltins
private abbrev environmentProgram :=
  Benitoite.Release.Refinement.ExternalNominal.program []

-- 差し引きの例に必要な所属に、必須欄の例の通常操作4件と既存の発行を入れる。
private noncomputable def environmentBuiltins : Builtins :=
  { baseBuiltins with effects := fun label =>
    if label == "Process.Environment" then some (environmentOps ++ environmentIssuers)
    else baseBuiltins.effects label }

private def environmentClauses : List Clause := [
  .mk (.prim "Process.arguments") 0 0 (.ret (.const .unit)),
  .mk (.prim "Process.scriptDirectory") 0 0 (.ret (.const .unit)),
  .mk (.prim "Process.environmentVariable") 1 0 (.ret (.const .unit)),
  .mk (.prim "Process.workingDirectory") 0 0 (.ret (.const .unit))]

-- 宣言された全操作を扱う節でも、発行を含む効果は残る。
private theorem environment_facts :
    (environmentOps.all fun name => handles environmentClauses (.prim name)) = true ∧
    (environmentIssuers.all fun name =>
      (environmentBuiltins.sig name).any fun s => decide (s.kind = .pathBases)) = true ∧
    issuesSelected environmentProgram environmentBuiltins "Process.Environment" = true ∧
    (handled environmentProgram environmentBuiltins environmentClauses).atoms
      (.name "Process.Environment" .top) = false ∧
    (handled environmentProgram environmentBuiltins
      (.mk (.prim "Example.pathBases") 0 0 (.ret (.const .unit)) :: environmentClauses)).atoms
      (.name "Process.Environment" .top) = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 欄の完全さと、完成表から得た期待に対する一致を検査する。
private def checkEnvironment (table observation : String) : Except String Unit := do
  let (effect, issuers, declaredRange) ← readEffect table
  if effect.name != "Process.Environment" || effect.ops != environmentOps ||
      issuers != environmentIssuers || declaredRange != .top then
    throw "Environment membership mismatch"
  let j ← Json.parse observation
  exactFields ["issuerEffects", "handlerObservations"] j
  if (← j.getObjValAs? (List String) "issuerEffects") != [effect.name] then
    throw "issuerEffects does not identify Environment"
  let #[row] ← (← j.getObjVal? "handlerObservations").getArr? | throw "expected one handler observation"
  exactFields ["definition", "path", "effect", "issuesSelected", "rustTypeckHandled", "rustIrHandled"] row
  if (← row.getObjValAs? String "definition") != "environment (fn:0)" ||
      (← row.getObjValAs? (List Nat) "path") != [0, 0] then
    throw "unexpected handler position in the example"
  let .name name ix ← decodeAtom (← row.getObjVal? "effect") | throw "expected named effect"
  if name != effect.name || ix != declaredRange then throw "unexpected Environment atom"
  if !(← row.getObjValAs? Bool "issuesSelected") ||
      (← row.getObjValAs? Bool "rustTypeckHandled") ||
      (← row.getObjValAs? Bool "rustIrHandled") then
    throw "handler observation mismatch"

#guard (checkEnvironment environmentEffect environmentObservation).isOk
#guard match checkEnvironment (environmentEffect.replace "\"Example.pathBases\"" "") environmentObservation with
  | .error message => message == "Environment membership mismatch"
  | .ok _ => false
#guard match checkEnvironment environmentEffect
    (environmentObservation.replace "\"rustIrHandled\":false" "\"rustIrHandled\":true") with
  | .error message => message == "handler observation mismatch"
  | .ok _ => false

#print axioms environment_facts

private def header (names : List String) (params : List Ty) (ret : Ty) (eff : Eff := []) : Header :=
  { tparams := [], neffs := 0, effParams := [], names, params, ret, eff }

private def label (n : String) : Eff := [.name n .top]
private def unitTy : Ty := .base "Unit"
private def stringTy : Ty := .base "String"
private def ioError : Ty := .opaque "IOError" .top
private def result (t : Ty) : Ty := .data "Result" [t, ioError]

private def prim (name kind effect : String) (names : List String) (params : List Ty) (ret : Ty) : BuiltinEntry :=
  { name, tparams := [], neffs := 0, effParams := [], names, params, ret, eff := label effect,
    kind, opEff := some effect, classConstraints := [], unconvertibleTypes := [], rkinds := [],
    shape := .untargeted }

private def envLabel := "IO.Process.Environment"
private def envIssuer := "Benitoite.IO.Process.pathBases"
private def envPrims : List BuiltinEntry := [
  prim "Benitoite.IO.Process.arguments" "io" envLabel [] [] (.list stringTy),
  prim "Benitoite.IO.Process.scriptDirectory" "io" envLabel [] [] stringTy,
  prim "Benitoite.IO.Process.environmentVariable" "io" envLabel ["name"] [stringTy] (result (.data "Option" [stringTy])),
  prim "Benitoite.IO.Process.workingDirectory" "io" envLabel [] [] (result stringTy)]

private def writeIn : BuiltinEntry :=
  { prim "File.writeTextIn" "io" "File.Write" ["path", "text"]
      [.opaque "Scope.PathIn" (.rvar 0), stringTy] (result unitTy) with
    eff := [.name "File.Write" (.rvar 0)], rkinds := [.path], shape := .single .path 0 }

private def entryBuiltin (name : String) : BuiltinInput := {
  group := "effects", name
  prims := envPrims ++ [prim envIssuer "pathBases" envLabel [] [] .pathBases, writeIn]
  effects := [⟨envLabel, envPrims.map (·.name), [envIssuer], .top⟩,
    ⟨"File.Write", [writeIn.name], [], .top⟩]
  resources := [], summaries := [], statePure := [], supplementalData := [], supplementalPrims := []
  effKinds := [⟨"File.Write", .path⟩], valKinds := [⟨"Scope.PathIn", .path⟩]
  admitsR := [⟨writeIn.name, .any⟩], valContents := []
  dataDecls := [
    { builtin := .result, package := "stdlib", typeName := "Result", isRecord := false, extensible := false,
      name := "Result", ntys := 2, variances := [.covariant, .covariant],
      ctors := [⟨some "Ok", none, "Result.Ok", [.tvar 0]⟩,
        ⟨some "Error", none, "Result.Error", [.tvar 1]⟩] },
    { builtin := .option, package := "stdlib", typeName := "Option", isRecord := false, extensible := false,
      name := "Option", ntys := 1, variances := [.covariant],
      ctors := [⟨some "None", none, "Option.None", []⟩, ⟨some "Some", none, "Option.Some", [.tvar 0]⟩] }] }

private def stdlibInput (name : String) : CheckInput.StdlibInput :=
  { group := "effects", name, functions := [], impls := [] }

private def entryInput (name : String) (h : Header) (body : Block) (core : Comp) : Input :=
  { group := "effects", name, excluded := [], constants := [], ops := [], effects := [], primOps := [],
    classes := [], impls := [], dataTypes := (entryBuiltin name).dataDecls.map DataEntry.info,
    issuerEffects := [envLabel], handlerObservations := [],
    definitions := [⟨"probe (fn:0)", Json.mkObj [], .inScope
      { package := "root", coverageView := [], header := h, body, dictParams := [],
        implementation := none, method := none, supers := [] }
      { header := h, body := core, lambdaEffects := [], supers := [] }⟩],
    scopeAcceptance := toJson ({patterns := [], hosts := [], limits := ⟨⟨100,100⟩,⟨100,100⟩⟩} :
      ScopeAcceptanceEntry) }

private def observation (effect : String) (issuer removed : Bool) : HandlerObservation :=
  ⟨"probe (fn:0)", [0,0,1,0], .name effect .top, issuer, removed, removed⟩

private def handler (name : String) (body : Block) (core : Comp)
    (operations : List (OpRef × Nat)) (row : HandlerObservation) (eff : Eff) : Input :=
  let cs := operations.map (fun (op, arity) => SurfaceClause.mk op arity 0 (.last .unit) 0 none)
  let coreCs := operations.map (fun (op, arity) => CoreClause.mk op arity 0 (.ret (.const .unit)) 0 none)
  { entryInput name (header [] [] unitTy eff) (.last (.handleE body cs)) (.handle core coreCs) with
    handlerObservations := [row] }

private def environment (callsIssuer : Bool) : Input :=
  let name := if callsIssuer then "environment-complete" else "environment-unused-issuer"
  let target := if callsIssuer then envIssuer else "Benitoite.IO.Process.arguments"
  let core := if callsIssuer then Comp.issuePathBases target else .app (.prim target [] [] []) []
  { handler name (.discard (.call (.primName target [] [] []) [] [] []) (.last .unit))
      (.letIn core (.ret (.const .unit))) (envPrims.map (fun p => (.prim p.name, p.params.length)))
      (observation envLabel true false) (label envLabel) with
    primOps := envPrims.map (fun p => ⟨"ordinary", p.names, p.name, p.params.length, 0⟩) }

private def ordinary (complete : Bool) : Input :=
  let name := if complete then "ordinary-complete" else "ordinary-partial"
  let ops := ["read", "write"]
  let handledOps := if complete then ops else ["read"]
  { handler name (.last (.call (.opName "read" []) [] [] [])) (.app (.op "read" []) [])
      (handledOps.map (fun o => (.user o, 0))) (observation "Ordinary" false complete)
      (if complete then [] else label "Ordinary") with
    ops := ops.map (fun n => ⟨[], "ordinary", n, "Ordinary", header [] [] unitTy (label "Ordinary"), .top⟩),
    effects := [⟨"Ordinary", ops, [], .top⟩] }

private def pathRange : RangeIx := .fixed (.absolute (.path (.tree ["data"])))
private def pathTy (ix : RangeIx) : Ty := .scoped "Scope.PathIn" .path ix

private def ranged (name : String) (arg : RangeIx) : Input :=
  let h := header ["path"] [pathTy pathRange] unitTy (label "Source" ++ [.name "File.Write" pathRange])
  let fetch : Expr := .call (.opName "fetch" [] [arg]) [some "path"] [0] [.local 0]
  let write : Expr := .call (.primName writeIn.name [] [] [pathRange]) [some "path", some "text"] [0,1]
    [.local 0, .literal (.string "contents")]
  let core := Comp.letIn (.app (.op "fetch" [] [arg]) [.var 0])
    (.letIn (.app (.prim writeIn.name [] [] [pathRange]) [.var 1, .const (.string "contents")]) (.ret (.const .unit)))
  let fetchHeader := { header ["path"] [pathTy (.rvar 0)] unitTy (label "Source") with rangeParams := [.path] }
  { entryInput name h (.seq fetch (.discard write (.last .unit))) core with
    ops := [⟨[], "ordinary", "fetch", "Source", fetchHeader, .top⟩],
    effects := [⟨"Source", ["fetch"], [], .top⟩] }

private def validRange := ranged "ranged-valid" pathRange
private def wrongRange :=
  ranged "ranged-rejected" (.fixed (.absolute (.path (.tree ["other"]))))

private def sampleInputs : List Input :=
  [environment true, environment false, ordinary true, ordinary false, validRange, wrongRange]

-- 例の材料は交換文書ではないので、版を持たない材料の読者で本文と表の行を検査する。
private def corpusJson (inputs : List Input) : Json := toJson inputs

private def builtinsJson (tables : List BuiltinInput) : Json := toJson tables

private def preparedEntry (i : Input) : Except String CheckInput.Prepared := do
  let (operators, inputs) ← readCorpusMaterial (Json.arr #[]) (corpusJson [i])
  let tables ← readBuiltinMaterial (builtinsJson [entryBuiltin i.name])
  let [input] := inputs | throw "expected one corpus input"
  let [table] := tables | throw "expected one builtin input"
  CheckInput.prepare input table (stdlibInput i.name) operators

private def acceptedEntry (i : Input) : Except String (Except CheckAccept.EntryError Unit) := do
  let p ← preparedEntry i
  return CheckAccept.checkProgramAccepted p.input p.accept p.materials.program

#guard [environment true, environment false, ordinary true, ordinary false, validRange].all fun i =>
  match acceptedEntry i with | .ok (.ok ()) => true | _ => false
-- 交換から準備したプログラムは `@reflect` の関数の名前を持たず（`reflectNames` は空）、`@reflect` の定義の表も空である。
#guard [environment true, environment false, ordinary true, ordinary false, validRange, wrongRange].all fun i =>
  match preparedEntry i with
  | .ok p => p.materials.program.reflectNames.isEmpty && (p.materials.program.reflectDefs p.input).isEmpty
  | .error _ => false

#guard match acceptedEntry wrongRange with
  | .ok (.error (.typing e)) => e.kind == .rejected
  | _ => false

private def preparationError (i : Input) (expected : String) : Bool :=
  match preparedEntry i with | .error e => e == expected | .ok _ => false

#guard preparationError { validRange with effects := [⟨"Source", ["fetch"], [], pathRange⟩] }
  "user effect range must be Top: Source"
#guard preparationError { validRange with ops := validRange.ops.map (fun o => { o with declaredRange := .rvar 0 }) }
  "user operation range must be Top: fetch"
#guard preparationError { validRange with ops := validRange.ops.map (fun o => { o with header := { o.header with eff := [] } }) }
  "operation header effect mismatch: fetch"
#guard preparationError { validRange with issuerEffects := [] } "issuerEffects membership mismatch"
#guard preparationError { environment true with primOps := ⟨"ordinary", [], envIssuer, 0, 0⟩ :: (environment true).primOps }
  s!"primitive is not an operation: {envIssuer}"
#guard
  let i := environment true
  let primOps := i.primOps.map (fun p => if p.arity == 1 then { p with names := ["wrong"] } else p)
  preparationError { i with primOps }
  "primitive operation signature mismatch: Benitoite.IO.Process.environmentVariable"

private def builtinError (f : BuiltinInput → BuiltinInput) (expected : String) : Bool :=
  match readBuiltinMaterial (builtinsJson [f (entryBuiltin "effect-table")]) with
  | .error e => e == expected
  | .ok _ => false

private def alterEffect (name : String) (f : EffectEntry → EffectEntry) (b : BuiltinInput) : BuiltinInput :=
  { b with effects := b.effects.map (fun e => if e.name == name then f e else e) }

#guard builtinError (alterEffect envLabel (fun e => { e with issuers := [] }))
  s!"builtin issuer membership mismatch: {envLabel}"
#guard builtinError (alterEffect envLabel (fun e => { e with ops := e.ops ++ e.issuers, issuers := [] }))
  s!"builtin issuer membership mismatch: {envLabel}"
#guard builtinError (fun b => { b with effects := b.effects ++ b.effects })
  "duplicate builtin effect name"
#guard builtinError (fun b => { b with prims := b.prims ++ b.prims })
  "duplicate primitive name"
#guard builtinError (alterEffect envLabel (fun e => { e with ops := e.ops ++ e.ops }))
  "duplicate builtin effect member"
#guard builtinError (alterEffect "File.Write" (fun e => { e with declaredRange := pathRange }))
  "builtin signature effect range mismatch: File.writeTextIn"
#guard builtinError (fun b => { b with effKinds := [⟨"File.Write", .host⟩] })
  "builtin effect kind mismatch: File.Write"

-- record の印は構成子の欄と照合する。印を偽にして欄を残す宣言も、印を真にして欄を持たない宣言も拒否する
-- （`DataEntry.validateShape`。table 10 の入力の宣言は `readBuiltins` が、組み立てた表の行は `readBuiltinMaterial` が使う）。
private def pointDecl : DataEntry := {
  package := "root", typeName := "Point", name := "Point", ntys := 0, variances := [],
  isRecord := true, extensible := false, builtin := .ordinary,
  ctors := [⟨some "Point", some ["x"], "Point", [.base "Integer"]⟩] }

private def shapeError (d : DataEntry) : Bool :=
  match d.validateShape with | .error e => e == "data isRecord/fields mismatch" | .ok _ => false

#guard pointDecl.validateShape.isOk
#guard shapeError { pointDecl with isRecord := false }
#guard shapeError { pointDecl with ctors := pointDecl.ctors.map fun c => { c with fields := none } }
#guard shapeError { pointDecl with ctors := pointDecl.ctors ++ pointDecl.ctors.map fun c => { c with name := "Point2" } }
#guard builtinError (fun b => { b with dataDecls := b.dataDecls ++ [{ pointDecl with isRecord := false }] })
  "data isRecord/fields mismatch"

#print axioms Benitoite.Exchange.CheckInput.prepare
#print axioms Benitoite.Exchange.readBuiltinMaterial
#print axioms Benitoite.Exchange.readBuiltins
#print axioms Benitoite.Exchange.DataEntry.validateShape
#print axioms Benitoite.Exchange.Input.operationProgram
#print axioms Benitoite.Exchange.validateClauses

end Effects

namespace ExternalEntryCheck
open Benitoite.Release.Refinement (ExternalUse)
open Benitoite.Release.Refinement.Surface

private def intTy : Ty := .base "Integer"
private def handle (id : Nat) : Ty := .external id []
private def box (a : Ty) : Ty := .data "Box" [a]
private def nested (id : Nat) : Ty := .map intTy (.list (box (box (handle id))))
private def state : Eff := [.name "State" .top]

private def boxDecl : DataEntry := {
  package := "root", typeName := "Box", name := "Box", ntys := 1, variances := [.covariant],
  isRecord := false, extensible := false, builtin := .ordinary,
  ctors := [⟨some "Empty", none, "Box.Empty", []⟩,
    ⟨some "Full", none, "Box.Full", [intTy, .tvar 0]⟩] }

private def resourceRows : List ExternalEntry :=
  [.type 0 4 "Handle" 0 7, .type 1 4 "Handle" 0 7, .type 2 5 "OtherComponent" 0 7]

private def nestedUses : List ExternalUse :=
  let path := [.value, .element, .field "Box.Full" 1, .field "Box.Full" 1]
  [⟨.argument 0, path, .borrow, ⟨0⟩⟩, ⟨.result, path, .own, ⟨0⟩⟩]

private def nestedHeader := Effects.header ["x"] [nested 0] (nested 0) state
private def pureHeader := Effects.header ["x"] [intTy] intTy

private def rows (h : Header) (uses : List ExternalUse) : List ExternalEntry :=
  resourceRows ++ [.function 0 4 "transfer" h uses, .function 1 4 "scalar" pureHeader []]

private def builtins : BuiltinInput :=
  let b := Effects.entryBuiltin "externals"
  { b with dataDecls := boxDecl :: b.dataDecls }

private def input (bodyHeader : Header) (f : Nat) (externals : List ExternalEntry)
    (body : Block := .last (.call (.externalName f []) [some "x"] [0] [.local 0]))
    (core : Comp := .externalCall f [] [.var 0]) : Input :=
  { Effects.entryInput "externals" bodyHeader body core with
    dataTypes := builtins.dataDecls.map DataEntry.info, externals,
    aliases := [⟨"AliasA", [], [], [], [], handle 0⟩, ⟨"AliasB", [], [], [], [], handle 0⟩] }

private def prepare (i : Input) : Except String CheckInput.Prepared := do
  let (operators, inputs) ← readCorpusMaterial (Json.arr #[]) (Effects.corpusJson [i])
  let tables ← readBuiltinMaterial (Effects.builtinsJson [builtins])
  let [decoded] := inputs | throw "expected one external input"
  let [table] := tables | throw "expected one builtin input"
  CheckInput.prepare decoded table (Effects.stdlibInput "externals") operators

private def acceptedAliases (p : CheckInput.Prepared) : Bool :=
  ["AliasA", "AliasB"].all fun name =>
    match p.materials.program.aliases name with
    | some { body := .external (.mk 0) [], .. } => true
    | _ => false

private def accepted (i : Input) : Bool :=
  match prepare i with
  | .error _ => false
  | .ok p => p.outside.isEmpty && p.constructors && p.records && p.implNames && p.unknownBuiltins.isEmpty &&
      acceptedAliases p && (CheckAccept.checkProgramAccepted p.input p.accept p.materials.program).isOk

private def checked (h : Header) (f : Nat) (table : List ExternalEntry) : Bool :=
  accepted (input h f table)

#guard checked nestedHeader 0 (rows nestedHeader nestedUses)
#guard checked pureHeader 1 (rows nestedHeader nestedUses)

/-- 準備を通った入力を、型検査の打ち切りでない拒否で断る。理由を与えたときは理由も照合する。 -/
private def typingRejected (i : Input) (reason : Option String := none) : Bool :=
  match prepare i with
  | .ok p => match CheckAccept.checkProgramAccepted p.input p.accept p.materials.program with
    | .error (.typing e) => e.kind == .rejected && reason.all (· == e.reason)
    | _ => false
  | .error _ => false

#guard typingRejected (input pureHeader 99 (rows nestedHeader nestedUses))
#guard typingRejected (input { nestedHeader with params := [nested 1] } 0 (rows nestedHeader nestedUses))

-- 外部型の値は不透明であり、内部の data の構成子で照合できない（設計書 01-02「External function declarations」）。
-- 同じ側表と見出しのまま腕のパターンだけを変える。ワイルドカードの腕は受理し、Box の構成子を尽くす腕は
-- 準備を通った後の型検査で、腕のパターンの型付けの失敗として拒否する。
private def opaqueHeader := Effects.header ["x"] [handle 0] intTy

private def matchHandle (pats : List Pattern) : Input :=
  let zero : Const := .integer 0
  input opaqueHeader 0 (rows nestedHeader nestedUses)
    (.last (.matchE intTy (.local 0) (pats.map fun pat => Arm.mk [⟨pat, []⟩] none (.last (.literal zero)))))
    (.matchC (.var 0) (pats.map fun pat => CoreArm.mk [⟨pat, []⟩] none (.ret (.const zero))))

#guard accepted (matchHandle [.wild])
#guard typingRejected (matchHandle [.con "Box.Empty" [], .con "Box.Full" [.wild, .wild]])
  (some "pattern alternatives disagree")

private def preparationError (table : List ExternalEntry) (expected : String) : Bool :=
  match prepare (input pureHeader 1 table) with
  | .error e => e == expected
  | .ok _ => false

private def rejectsUses (uses : List ExternalUse) : Bool :=
  preparationError (rows nestedHeader uses) "external resource uses mismatch"

-- 同じ成分・資源でも別の宣言 ID は元の型の出現に対応しない。
#guard rejectsUses (nestedUses.map fun u => { u with typeId := ⟨1⟩ })
#guard rejectsUses (nestedUses.map fun u => { u with mode := .borrow })
#guard rejectsUses (nestedUses.map fun u => { u with mode := .own })
#guard rejectsUses (nestedUses.map fun u => { u with path := [.value, .element, .field "Box.Full" 1] })
#guard rejectsUses (nestedUses.take 1)
#guard preparationError (rows nestedHeader (nestedUses ++ nestedUses)) "duplicate external resource use"
#guard preparationError (rows { nestedHeader with ret := nested 99 } nestedUses) "unknown external type ID: 99"
#guard preparationError (rows { nestedHeader with ret := nested 2 } nestedUses) "external type belongs to a different component: 2"
#guard preparationError (rows { nestedHeader with ret := .external 0 [intTy] } nestedUses)
  "external type argument count mismatch: 0"
#guard preparationError (.type 3 4 "Generic" 1 7 :: rows nestedHeader nestedUses) "nonzero external type arity: 3"
#guard preparationError (.type 0 4 "AliasA" 0 7 :: rows nestedHeader nestedUses) "duplicate external declaration ID"
#guard preparationError ((rows nestedHeader nestedUses) ++ [.function 0 4 "other" pureHeader []])
  "duplicate external declaration ID"
#guard preparationError (rows { nestedHeader with eff := [] } nestedUses) "external signature effect mismatch"
#guard preparationError (rows { nestedHeader with eff := state ++ [.name "Other" .top] } nestedUses)
  "external signature effect mismatch"
#guard preparationError (rows { pureHeader with eff := state } []) "external signature effect mismatch"
#guard preparationError (rows { pureHeader with eff := state } [⟨.result, [], .own, ⟨0⟩⟩])
  "external resource uses mismatch"
#guard preparationError (rows { pureHeader with ret := box .pathBases } []) "unsupported external ABI type"

end ExternalEntryCheck
end Benitoite.Exchange.FormatExamples
