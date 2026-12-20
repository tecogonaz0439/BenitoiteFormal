import Benitoite.Exchange.ProofRecheck
import Benitoite.Exchange.StandardCatalog

/-! 版付きの本文から元の検査と比較の検査まで、同じ本体の上限を照合する。
枝の中と外の必須の引数の証明書は、同じ問いに対して操作数と証明書を別々に変える。
実装メソッドの属性は同名メソッドを持つ別の実装に適用せず、型クラスの宣言から継承しない
（設計書 07-04「Exchange format versions」、01-12「Refinement coefficients and primitive-operation accounting」）。 -/
namespace Benitoite.Exchange.BodyProofStepsExamples
open Lean
open CheckInput
open Benitoite.Release.Refinement (Certificate Pred predEq fieldRelation Linear NNF Refutation)
open Benitoite.Release.Refinement.Surface

private def maxSteps : Nat := 18446744073709551615
private def inherited : Nat := 53000
private def fixedKey : String := "Benitoite.List.at"
private def methodKey : String := "meth:0"
private def classKey : String := "class:0"

private def header (params : List (String × Ty)) (explicitSteps : Option Nat := none) : Header :=
  { tparams := [], neffs := 0, effParams := [], names := params.map Prod.fst,
    params := params.map Prod.snd, ret := .base "Unit", eff := [], proofSteps := explicitSteps }

private def definition (id : Nat) (h : Header) (body : Block) (steps : Option Nat)
    (pkg : String := "root") (owner : Option String := none) (meth : Option String := none) : Definition :=
  ⟨s!"probe (fn:{id})", Json.mkObj [], .inScope {
    package := pkg
    coverageView := ["Benitoite.String.PatternErrorReason", "Benitoite.String.PatternError",
      "Benitoite.IOErrorKind.IOErrorKind", "Benitoite.NetworkErrorKind.NetworkErrorKind",
      "Benitoite.Json.ParseError", "Benitoite.Csv.ParseError", "Benitoite.Json.Codec.ConversionError"]
    header := h, body, dictParams := [], implementation := owner, method := meth, supers := [],
    effectiveProofSteps := steps }
    { header := {h with proofSteps := none}, body := .ret (.const .unit), lambdaEffects := [], supers := [] }⟩

private def call (callee : Nat) : Block :=
  .last (.call (.funName s!"fn:{callee}" [] []) [some "n"] [0] [.literal (.integer 0)])

private def nonnegative : Ty := .refined (.base "Integer") (.le (.integer 0) (.var 0))
private def condition : Ty :=
  .refined (.base "Boolean") (.compare .boolean .eq (.var 0) (.boolean true))

private def methodBody (id : Nat) (steps : Nat) (pkg owner : String)
    (explicitSteps : Option Nat := none) : Definition :=
  definition id (header [] explicitSteps) (call 3) (some steps) pkg (some owner) (some methodKey)

private def methodClass (explicitSteps : Option Nat) : ClassEntry :=
  {name := classKey, supers := [], methods := [⟨methodKey, header [] explicitSteps⟩]}

private def fixture : Input :=
  let scopeEntry : ScopeAcceptanceEntry := {
    patterns := []
    hosts := []
    limits := {
      body := ⟨1000, 1000⟩
      whole := ⟨1000, 1000⟩ } }
  { group := "exchange-example", name := "body-proof-steps", dataTypes := [], excluded := [],
    definitions := [
      definition 0 (header [("n", nonnegative)]) (.last .unit) (some 22000),
      definition 1 (header [("flag", condition)] (some 9000))
        (.last (.ite (.local 0) (call 3) (.last .unit))) (some 9000),
      definition 2 (header []) (call 3) (some 17000),
      definition 3 (header [("n", nonnegative)]) (call 0) (some 100000) "dep",
      definition 4 (header []) (call 3) (some maxSteps),
      definition 5 (header []) (.last .unit) none,
      methodBody 6 9000 "root" "impl:0" (some 9000),
      methodBody 7 100000 "dep" "impl:1"],
    constants := [], ops := [], effects := [], primOps := [],
    classes := [methodClass none],
    impls := [
      {name := "impl:0", tparams := [], dictParams := [], cls := classKey, target := .base "Integer"},
      {name := "impl:1", tparams := [], dictParams := [], cls := classKey, target := .base "Boolean"}],
    scopeAcceptance := toJson scopeEntry,
    issuerEffects := [], handlerObservations := [] }

private def document (doc : V19.StandardDocument) (version : Nat) (row : Json) : Json :=
  Json.mkObj [("version", toJson version), ("standardTable", toJson doc.catalog.identity),
    ("inputs", Json.arr #[row])]

private def documents (doc : V19.StandardDocument) (row : Json)
    (dataDecls : List Benitoite.Exchange.DataEntry := []) : Json × Json × Json :=
  -- 整数の比較は分岐の条件を持つ例で使う。
  let primitive := fun (name : String) =>
    Json.mkObj [("name", .str name), ("kind", .str "primitive"), ("owner", .null)]
  let builtinRow := Json.mkObj [("group", toJson fixture.group), ("name", toJson fixture.name),
    ("primitives", Json.arr #[primitive "List.getFront", primitive "%Integer.less.refined"]),
    ("effects", Json.arr #[]), ("dataDecls", toJson dataDecls)]
  let refs : V19.StdlibInput := ⟨fixture.group, fixture.name, [⟨"fn:100", fixedKey⟩], [], []⟩
  let corpus := (document doc 29 row).setObjVal! "annotations" (Json.mkObj [("tailMatch", toJson [(0 : Nat), 0])])
  (corpus, document doc 10 builtinRow, document doc 10 (toJson refs))

private def materialized (doc : V19.StandardDocument) (row : Json)
    (dataDecls : List Benitoite.Exchange.DataEntry := []) :
    Except String (Input × Benitoite.Exchange.BuiltinInput × CheckInput.StdlibInput) := do
  let (corpus, builtins, stdlib) := documents doc row dataDecls
  let (_, rows) ← doc.readInputs corpus builtins stdlib
  let [(input, builtins, refs)] := rows | throw "expected one input in the example"
  let normalized ← normalizeV19 doc.catalog input refs
  doc.materialize builtins refs normalized

private def prepared (doc : V19.StandardDocument) (row : Json)
    (dataDecls : List Benitoite.Exchange.DataEntry := []) : Except String Prepared := do
  let (input, b, s) ← materialized doc row dataDecls
  prepareWithProofSteps input b s doc.operators inherited

private def missingSteps (row : Json) (name : String := "probe (fn:0)") : Except String Json := do
  let definitions ← row.getObjValAs? (List Json) "definitions"
  let definitions ← definitions.mapM fun definition => do
    if (← definition.getObjValAs? String "name") != name then return definition
    let scope ← definition.getObjVal? "scope"
    let body ← scope.getObjVal? "inScope"
    let surface ← (← body.getObjVal? "surface").getObj?
    let surface := Json.mkObj (surface.toArray.toList.filter (·.1 != "effectiveProofSteps"))
    return definition.setObjVal! "scope" (scope.setObjVal! "inScope" (body.setObjVal! "surface" surface))
  return row.setObjVal! "definitions" (toJson definitions)

private def mapMethod (owner : String) (f : SurfaceDef → SurfaceDef) : Input :=
  {fixture with definitions := fixture.definitions.map fun row =>
    match row.scope with
    | .inScope source core =>
      if source.implementation == some owner && source.method == some methodKey then
        {row with scope := .inScope (f source) core}
      else row
    | _ => row}

private inductive BodyKey where
  | definition (name : String)
  | method (owner name : String)

private def BodyKey.path (key : BodyKey) (q : Check.Input) : List Nat :=
  match key with
  | .definition name => [0, q.defs.idxOf name, 1]
  | .method owner name => [1, q.impls.idxOf owner, 1, q.methods.idxOf name]

private def BodyKey.limit (key : BodyKey) (q : Check.Input) : Nat :=
  match key with
  | .definition name => q.functionSteps name
  | .method owner name => q.methodSteps owner name

private structure Expected where
  name : String
  key : BodyKey
  original : Nat
  compared : Nat
  silent : Bool := false

private def expectations : List Expected := [
  ⟨"呼び出される本体に照会なし", .definition "fn:0", 22000, 220000, true⟩,
  ⟨"明示 9,000", .definition "fn:1", 9000, 90000, false⟩,
  ⟨"入口から継承", .definition "fn:2", 17000, 170000, false⟩,
  ⟨"依存から継承", .definition "fn:3", 100000, 1000000, false⟩,
  ⟨"u64 最大", .definition "fn:4", maxSteps, maxSteps, false⟩,
  ⟨"独立入力の null", .definition "fn:5", 53000, 530000, true⟩,
  ⟨"入口側のメソッドの明示 9,000", .method "impl:0" methodKey, 9000, 90000, false⟩,
  ⟨"依存側の同名メソッドの継承", .method "impl:1" methodKey, 100000, 1000000, false⟩,
  ⟨"標準の固定本体", .definition fixedKey, 40960, 40960, false⟩]

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)

private def scannedAt (scan : CertificateScan.ScanResult) (path : List Nat) :
    List CertificateScan.BodyOutcome :=
  scan.bodies.filter (·.path == path)

private def checkLimits (p : Prepared) (multiplier : Nat) : IO CertificateScan.ScanResult := do
  let q := p.input
  let program := p.materials.program
  let (compareQ, compareP) := CertificateScan.comparisonInput q program multiplier
  let scan ← IO.ofExcept ((CertificateScan.collect q program multiplier).mapError reprStr)
  require "formation errors in the body scan" scan.formationErrors.isEmpty
  for row in expectations do
    let expected := if multiplier == 1 then row.original else row.compared
    let before := row.key.limit q
    let after := row.key.limit compareQ
    require s!"{row.name}: expected {row.original} -> {expected}, got {before} -> {after}"
      (before == row.original && after == expected)
    let bodies := scannedAt scan (row.key.path q)
    require s!"body scan: {row.name}" (!bodies.isEmpty && bodies.all fun body =>
      body.productionLimit == row.original &&
      (match body.outcome with
        | .ok draft =>
          (!row.silent || draft.observations.isEmpty) &&
          draft.observations.all (fun observation => observation.query.limit == expected)
        | .error _ => false))
    -- 標準本体は固定の照会を使う。利用者の比較では呼び出しを持つ各本体の照会を必ず観測する。
    let fixed := match row.key with
      | .definition name => name == fixedKey
      | .method .. => false
    unless row.silent || fixed do
      require s!"required query: {row.name}" (bodies.any fun body =>
        match body.outcome with
        | .ok draft => draft.obligations.any (·.2 == .required)
        | .error _ => false)
    IO.println s!"{row.name}: {row.original} -> {expected} (x{multiplier})"
  require "comparison keeps the function attribute in agreement with the selected value"
    ((compareP.defs "fn:1").bind (·.proofSteps) == some (if multiplier == 1 then 9000 else 90000))
  return scan

private def queriesOf (scan : CertificateScan.ScanResult) (role : CertificateScan.Obligation) :
    List CertificateScan.Query :=
  scan.bodies.flatMap fun body => match body.outcome with
    | .ok draft => draft.observations.filterMap fun row =>
        if draft.obligations.contains (row.query.key, role) then some row.query else none
    | .error _ => []

private def queryAt (scan : CertificateScan.ScanResult) (path : List Nat) (index : Nat)
    (role : CertificateScan.Obligation) : Except String CertificateScan.Query := do
  let some query := (queriesOf scan role).find? (fun q => q.key.path == path && q.key.index == index)
    | throw s!"missing proof query: {path}, {index}"
  return query

/-- 本体の位置 `body` の下で最初の照会。 -/
private def queryUnder (scan : CertificateScan.ScanResult) (body : List Nat)
    (role : CertificateScan.Obligation) : Except String CertificateScan.Query := do
  let some query := (queriesOf scan role).find? (fun q => body.isPrefixOf q.key.path)
    | throw s!"missing proof query under: {body}"
  return query

private def strict (p : Prepared) (entries : List LogicCertificateEntry) : ProofRecheck.Verdict :=
  CheckAccept.checkProgramAccepted {p.input with logicCertificates := ProofRecheck.withCertificates p.input entries}
    p.accept p.materials.program

private def proofFailure (expected : Check.ErrorKind) (path : List Nat) : ProofRecheck.Verdict → Bool
  | .error (.typing e) => decide (e.kind = expected) && e.path == path &&
      e.reason == (if expected == .unknown then "proof accounting stopped" else "type or certificate check failed")
  | _ => false

private def checkCertificate (p : Prepared) (query : CertificateScan.Query) (path : List Nat) (label : String)
    (budget : Nat) (rejectInvalid : Bool) (comparisonBudget : Option Nat := none) : IO Unit := do
  let proof := CheckPropositional.automatic 1000 query.premises query.goal
  require s!"valid ordinary certificate: {label}" (proof.result 1000 query.premises query.goal).isProved
  let entry (certificate : Certificate) (n : Nat) : LogicCertificateEntry :=
    ⟨query.key.path, query.key.index, certificate, List.replicate n (.work .search .node)⟩
  let within := entry proof.certificate budget
  let over := entry proof.certificate (budget + 1)
  let productionWithin := strict p [within]
  let productionOver := strict p [over]
  require s!"production exactly at limit: {label}: {reprStr productionWithin}" productionWithin.isOk
  require s!"production one step over limit: {label}: {reprStr productionOver}"
    (proofFailure .unknown path productionOver)
  let compare (row : LogicCertificateEntry) := ProofRecheck.checkTable p.input p.accept p.materials.program 10 [row]
  let comparisonOver := compare over
  require s!"comparison accepts the same certificate: {label}: {reprStr comparisonOver}" comparisonOver.isOk
  if rejectInvalid then
    let invalid := entry (.use 99999) 0
    require s!"invalid mandatory certificate at both limits: {label}"
      (proofFailure .rejected path (strict p [invalid]) && proofFailure .rejected path (compare invalid))
  IO.println s!"{label}: {budget} accepted; {budget + 1} stopped at x1, accepted at x10"
  if let some limit := comparisonBudget then
    let withinComparison := compare (entry proof.certificate limit)
    let overComparison := compare (entry proof.certificate (limit + 1))
    require s!"comparison exactly at limit: {label}: {reprStr withinComparison}" withinComparison.isOk
    require s!"comparison one step over limit: {label}: {reprStr overComparison}"
      (proofFailure .unknown path overComparison)
    IO.println s!"{label}: {limit} accepted; {limit + 1} stopped at x10"

private def preparationError {α : Type} (expected : String) : Except String α → Bool
  | .error message => message == expected
  | .ok _ => false

private def checkPreparationError (expected : String) (result : Except String Prepared) : IO Unit := do
  match result with
  | .error actual =>
    require s!"typed preparation: expected {expected}, got {actual}" (actual == expected)
    IO.println s!"typed preparation: {actual}"
  | .ok _ => throw (IO.userError s!"typed preparation: expected {expected}, got success")

/-- 版付きの読者と正規名への正規化を通らない入口でも、上限の割当前に不正な材料を拒否する
（設計書 07-04「Exchange format versions」）。 -/
private def checkTypedPreparation : IO Unit := do
  let body : Definition := definition 0 (header [] (some 9000)) (.last .unit) (some 9000)
  let input : Input := {fixture with definitions := [body], classes := [], impls := []}
  let builtins : Benitoite.Exchange.BuiltinInput := {
    group := input.group, name := input.name, prims := [], effects := [], resources := [],
    dataDecls := [], summaries := [], statePure := [], supplementalData := [],
    supplementalPrims := [], effKinds := [], valKinds := [], admitsR := [], valContents := [] }
  let stdlib : CheckInput.StdlibInput := {
    group := input.group, name := input.name, functions := [], impls := [] }
  let duplicate : Definition :=
    { (definition 0 (header []) (.last .unit) none) with name := "other (fn:0)" }
  let mismatch : Definition := definition 0 (header [] (some 9000)) (.last .unit) (some 9001)
  let standard : CheckInput.TrustedImpl := {
    signature := {
      name := "impl:0", cls := classKey, target := .base "Integer", tparams := [], dictParams := [] }
    methods := [methodKey], supers := []
    bodyKeys := {
      implementation := "Trait.Show.Integer", cls := "Trait.Show"
      methods := [(methodKey, "Trait.Show.Integer.show")], supers := [] } }
  let showSig : Header := { (header [("x", .tvar 0)]) with ret := .base "String" }
  let cls : ClassEntry := { name := classKey, supers := [], methods := [⟨methodKey, showSig⟩] }
  let member : Definition :=
    definition 1 showSig (.last (.literal (.string ""))) (some 17000) "root" (some "impl:0") (some methodKey)
  let cases : List (String × Input × CheckInput.StdlibInput) := [
    ("duplicate function proof step key: fn:0",
      {input with definitions := [body, duplicate]}, stdlib),
    ("header.proofSteps differs from effectiveProofSteps: probe (fn:0)",
      {input with definitions := [mismatch]}, stdlib),
    ("method proof step key overlaps a standard implementation: impl:0/meth:0",
      {input with definitions := [body, member], classes := [cls], impls := [standard.signature]},
      {stdlib with impls := [standard]}) ]
  for (expected, source, refs) in cases do
    checkPreparationError expected (CheckInput.prepare source builtins refs [])

private def writeMethodCases (doc : V19.StandardDocument) (row : Json)
    (cases : List (String × Json × String)) : IO Unit := do
  let output ← IO.getEnv "BENITOITE_METHOD_PROOF_STEPS_OUTPUT"
  if let some output := output then
    let directory : System.FilePath := output
    IO.FS.createDirAll directory
    let (corpus, builtins, stdlib) := documents doc row
    IO.FS.writeFile (directory / "ok.json") (corpus.pretty ++ "\n")
    IO.FS.writeFile (directory / "builtins.json") (builtins.pretty ++ "\n")
    IO.FS.writeFile (directory / "stdlib.json") (stdlib.pretty ++ "\n")
    for (name, input, _) in cases do
      let (corpus, _, _) := documents doc input
      IO.FS.writeFile (directory / s!"{name}.json") (corpus.pretty ++ "\n")

#eval do
  let doc ← V19.loadStandardDocument
  let row := toJson fixture
  let withExplicitMethod := mapMethod "impl:0"
  let nullSteps := withExplicitMethod fun source => {source with effectiveProofSteps := none}
  let mismatched := withExplicitMethod fun source => {source with effectiveProofSteps := some 9001}
  let withoutAttribute := withExplicitMethod fun source => {source with header := {source.header with proofSteps := none}}
  let superclassUnit := withExplicitMethod fun source => {source with method := none}
  let declaration := methodClass (some 9000)
  let missing ← IO.ofExcept (missingSteps row "probe (fn:6)")
  let disagreement := "header.proofSteps differs from effectiveProofSteps"
  let incomplete := "proofSteps requires both implementation and method keys for an implementation member"
  let methodCases : List (String × Json × String) := [
    ("missing-steps", missing, "missing exchange field: effectiveProofSteps"),
    ("null-steps", toJson nullSteps, disagreement),
    ("mismatched-steps", toJson mismatched, disagreement),
    ("class-declaration", toJson {withoutAttribute with classes := [declaration]}, "method cannot declare proof step limit"),
    ("superclass-unit", toJson superclassUnit, incomplete),
    ("missing-implementation", toJson (withExplicitMethod fun source => {source with implementation := some "impl:2"}),
      "missing implementation: impl:2"),
    ("missing-method", toJson (withExplicitMethod fun source => {source with method := some "meth:1"}),
      "missing implementation method: meth:1"),
    ("mismatched-range", toJson (withExplicitMethod fun source =>
      {source with header := {source.header with rangeParams := [.host]}}),
      "implementation method range parameters mismatch: impl:0/meth:0")]
  writeMethodCases doc row methodCases
  let materials : Input × Benitoite.Exchange.BuiltinInput × CheckInput.StdlibInput ←
    IO.ofExcept (materialized doc row)
  let (typedInput, typedBuiltins, typedStdlib) := materials
  let canonical : Prepared ← IO.ofExcept (prepareCanonical typedInput typedBuiltins typedStdlib doc.operators)
  for expected in expectations do
    let before := match expected.key with
      | .definition "fn:5" => 4096
      | _ => expected.original
    require s!"without inheritance override: {expected.name}" (expected.key.limit canonical.input == before)
  let p ← IO.ofExcept (prepared doc row)
  let production := strict p []
  require s!"original entry without supplied user certificates: {reprStr production}" production.isOk
  let original ← checkLimits p 1
  let _ ← checkLimits p 10
  let (maxQ, _) := CertificateScan.comparisonInput p.input p.materials.program maxSteps
  require "scaling up to u64::MAX retains the cap and the fixed standard value"
    (maxQ.functionSteps "fn:2" == maxSteps && maxQ.methodSteps "impl:1" methodKey == maxSteps &&
      maxQ.functionSteps fixedKey == 40960)
  let branchPath := (BodyKey.definition "fn:1").path p.input
  let argumentPath := (BodyKey.definition "fn:2").path p.input
  let methodPath := (BodyKey.method "impl:0" methodKey).path p.input
  -- 枝の真の事実（`flag` の篩を真で開いた事実）は、推論が構造的な証明書で示し、照会にならない。
  -- 明示 9,000 の本体の上限は、枝の中の必須の引数の照会で確かめる。構造的な証明書は会計を持たないので、
  -- 上限を一つ越える証明書は、枝の外と同じく手数の打ち切り（`proof accounting stopped`）として報告される。
  require "the branch fact is proved by a structural certificate without a query"
    ((queryAt original (branchPath ++ [0]) 1 .branchFact) matches .error _)
  let branch ← IO.ofExcept (queryUnder original branchPath .required)
  let argument ← IO.ofExcept (queryAt original (argumentPath ++ [0, 1]) 0 .required)
  let methodArgument ← IO.ofExcept (queryAt original (methodPath ++ [0, 1]) 0 .required)
  checkCertificate p branch branchPath "枝の中の必須の引数" 9000 true
  checkCertificate p argument argumentPath "依存関数を呼ぶ入口の必須の引数" 17000 true
  checkCertificate p methodArgument methodPath "明示属性を持つメソッドの必須の引数" 9000 false (some 90000)
  -- 条件が篩付きの真偽値の `and`・`or` なら、版の事実と版の部分型も構造的な証明書で示し、照会にならない。
  -- そうした関数でも、枝の中の必須の引数の手数の打ち切りは `proof accounting stopped`、不正な証明書は拒否である。
  let versionDef (id : Nat) (cond : Expr) :=
    definition id (header [("flag", condition), ("other", condition)] (some 9000))
      (.last (.ite cond (call 3) (.last .unit))) (some 9000)
  let versioned ← IO.ofExcept (prepared doc (toJson {fixture with definitions := fixture.definitions ++
    [versionDef 9 (.and (.local 1) (.local 0)), versionDef 10 (.or (.local 1) (.local 0))]}))
  let versionScan ← IO.ofExcept ((CertificateScan.collect versioned.input versioned.materials.program 1).mapError reprStr)
  for (name, label) in [("fn:9", "and の条件の枝の中の必須の引数"), ("fn:10", "or の条件の枝の中の必須の引数")] do
    let path := (BodyKey.definition name).path versioned.input
    require s!"{label}: the version facts and subtypes are proved without queries"
      ([CertificateScan.Obligation.branchFact, .andSubtype, .andFalse, .join].all fun role =>
        !((queriesOf versionScan role).any fun (q : CertificateScan.Query) => path.isPrefixOf q.key.path))
    let query ← IO.ofExcept (queryUnder versionScan path .required)
    checkCertificate versioned query path label 9000 true
  let _ ← IO.ofExcept (prepared doc (toJson withoutAttribute))
  for (name, input, reason) in methodCases do
    require s!"{name}: expected {reason}" (preparationError reason (prepared doc input))
    IO.println s!"{name}: {reason}"
  let independent := mapMethod "impl:1" fun source => {source with effectiveProofSteps := none}
  let inheritedOnly ← IO.ofExcept (prepared doc (toJson independent))
  require "only an unannotated method with null inherits the entry limit"
    (inheritedOnly.input.methodSteps "impl:0" methodKey == 9000 &&
      inheritedOnly.input.methodSteps "impl:1" methodKey == inherited)
  require "typed input also rejects invalid effective values and misplaced attributes"
    (preparationError disagreement nullSteps.operationProgram &&
      preparationError disagreement mismatched.operationProgram && preparationError incomplete superclassUnit.operationProgram)
  require "the class converter also rejects a declaration-side limit"
    (preparationError "method cannot declare proof step limit" (CheckInput.ClassEntry.convert [] declaration))
  let sources : List SurfaceDef := fixture.definitions.filterMap fun (d : Definition) =>
    match d.scope with
    | Scope.inScope source _ =>
      if source.implementation == some "impl:0" && source.method == some methodKey then
        some source
      else none
    | _ => none
  let [source] := sources
    | throw (IO.userError "the example needs one explicitly annotated method")
  let surface : Benitoite.Release.Refinement.Surface.Def ← IO.ofExcept (SurfaceDef.toSurface source)
  require "the def for desugaring does not carry the method attribute" surface.proofSteps.isNone
  let missing ← IO.ofExcept (missingSteps row)
  require "missing effectiveProofSteps" (preparationError "missing exchange field: effectiveProofSteps" (prepared doc missing))
  let ownerless := definition 8 (header []) (call 3) (some 17000) "root" none (some methodKey)
  require "missing method owner"
    (preparationError "missing owner for method proof step key: meth:0"
      (prepared doc (toJson {fixture with definitions := fixture.definitions ++ [ownerless]})))
  let duplicateFunction := definition 2 (header []) (call 3) (some 100000) "dep"
  require "duplicate function key"
    (preparationError "duplicate input declaration key"
      (prepared doc (toJson {fixture with definitions := fixture.definitions ++ [duplicateFunction]})))
  let duplicate := methodBody 8 100000 "dep" "impl:0"
  require "duplicate method key"
    (preparationError "duplicate method proof step key: impl:0/meth:0"
      (prepared doc (toJson {fixture with definitions := fixture.definitions ++ [duplicate]})))
  let collision := definition 100 (header []) (.last .unit) (some 17000)
  require "collision with fixed standard binding"
    (preparationError "input declaration overlaps standard key: fn:100"
      (prepared doc (toJson {fixture with definitions := fixture.definitions ++ [collision]})))
  IO.println "欄・所有者の欠落、関数・メソッド鍵の重複、標準の固定束縛との衝突を拒否"
  checkTypedPreparation
  -- 型付き入力を直接準備しても、標準本体の追加時に束縛の衝突を拒否する
  -- （設計書 07-04「Exchange format versions」）。
  let typedCollision : Input := {typedInput with definitions := typedInput.definitions ++ [collision]}
  checkPreparationError "standard function binding overlaps a program definition: fn:100"
    (prepareCanonical typedCollision typedBuiltins typedStdlib doc.operators)

private def above (n : Int) : Ty := .refined (.base "Integer") (.lt (.integer n) (.var 0))

private def constantFixture (constants : List ConstantEntry) (key : String) (ret : Ty)
    (explicit : Bool) : Input :=
  let h : Header := { (header [] (if explicit then some 1 else none)) with ret }
  { fixture with
    constants
    definitions := [definition 0 h (.last (.constName key)) (some 1)]
    classes := []
    impls := [] }

/-- 型クラス `classKey` の実装 `impl:0` のメソッドの本体から定数を参照する。照会の位置は実装の番号と
メソッドの番号で数える。 -/
private def methodConstantFixture (constants : List ConstantEntry) (key : String) (ret : Ty) : Input :=
  let h : Header := { (header []) with ret }
  { fixture with
    constants
    definitions := [definition 0 h (.last (.constName key)) (some 1) "root" (some "impl:0") (some methodKey)]
    classes := [{name := classKey, supers := [], methods := [⟨methodKey, h⟩]}]
    impls := [{name := "impl:0", tparams := [], dictParams := [], cls := classKey, target := .base "Integer"}] }

/-- 下限の事実から弱い下限を導く応答を作る。命題論理の候補は整数の不等式を扱わないので、
`下限 < v ⊢ 目標 < v` は事実と目標の否定を足して反証する。残りの前提は整数の範囲の二つである。 -/
private def answer (premises : List Pred) (goal : Pred) : Certificate :=
  match premises, goal with
  | .lt (.integer lower) (.var _) :: _, .lt (.integer bound) (.var _) =>
    .refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume
      (.derive (.combine [(0, 1), (3, 1)] ⟨[0, 0, 0, 0], bound - lower - 1⟩)
        (.closeLinear 4)))))))))
  | _, _ => (CheckPropositional.automatic 100000 premises goal).certificate

/-- 実入口と照会の報告を同じ入力で確かめる。外部応答の操作数を境界の値とその次にして、
宣言元と使用側の取り違え、倍率の重複を採否で区別する。 -/
private def checkConstants (doc : V19.StandardDocument) : IO Unit := do
  let localBase : ConstantEntry := ⟨"root", "const:0", above 10, .literal (.integer 20), some 3⟩
  let depBase := {localBase with package := "dep", effectiveProofSteps := some 4}
  let outer : ConstantEntry := ⟨"root", "const:1", above 1, .constName "const:0", some 5⟩
  -- 上限の集合だけでは義務の間の入れ替わりを区別できないので、上限ごとの目標も照合する。
  let initializer : Pred := .lt (.integer 10) (.integer 20)
  let nested : List (Nat × Pred) :=
    [(4, initializer), (5, .lt (.integer 1) (.var 0)), (1, .lt (.integer 0) (.var 0))]
  let entry := BodyKey.definition "fn:0"
  let cases : List (String × Input × BodyKey × List (Nat × Pred)) := [
    ("単一ファイルの本体の属性", constantFixture [localBase] "const:0" (.base "Integer") true, entry,
      [(3, initializer)]),
    ("依存の定数と入口の本体", constantFixture [depBase] "const:0" (.base "Integer") false, entry,
      [(4, initializer)]),
    ("依存の定数を参照する定数と使用側の変換",
      constantFixture [depBase, outer] "const:1" (above 0) false, entry, nested),
    ("実装メソッドから参照する定数",
      methodConstantFixture [depBase, outer] "const:1" (above 0), .method "impl:0" methodKey, nested)]
  for (label, source, key, obligations) in cases do
    let expected := obligations.map Prod.fst
    let p ← IO.ofExcept (prepared doc (toJson source))
    let path := key.path p.input
    let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 10).mapError reprStr)
    let report ← IO.ofExcept (ProofQueries.report scan 10)
    let rows := report.seen.toList.filter (fun entry => entry.key.path.take path.length == path)
    let actual ← IO.ofExcept <| rows.mapM (fun entry => do
      let steps ← entry.query.getObjValAs? Nat "productionLimit"
      let compared ← entry.query.getObjValAs? Nat "comparisonLimit"
      unless compared == steps * 10 do
        throw s!"{label} の照会 {entry.key.path}, {entry.key.index}: productionLimit={steps}, comparisonLimit={compared}"
      return steps)
    require s!"{label} の照会の上限: expected {expected}, got {actual.eraseDups}"
      (actual.eraseDups.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·))
    let answers ← obligations.mapM fun (steps, goal) => do
      let some entry := rows.find? (fun entry =>
          (entry.query.getObjValAs? Nat "productionLimit").toOption == some steps)
        | throw (IO.userError s!"{label} の上限 {steps} の照会がない")
      let some query := entry.original | throw (IO.userError "元の照会がない")
      require s!"{label} の上限 {steps} の照会の目標: {reprStr query.goal}" (predEq query.goal goal)
      let certificate := answer query.premises query.goal
      require s!"{label} の照会を証明できない" (certificate.check [] .empty [] query.premises query.goal)
      pure (steps, (⟨entry.key.path, entry.key.index, certificate, []⟩ : LogicCertificateEntry))
    let checkBounds (multiplier : Nat) (check : List LogicCertificateEntry → ProofRecheck.Verdict) : IO Unit := do
      let atLimit := answers.map fun (steps, answer) =>
        {answer with actions := List.replicate (steps * multiplier) (.work .search .node)}
      let within := check atLimit
      require s!"{label} の上限ちょうどでの再検査 (x{multiplier}): {reprStr within}" within.isOk
      for answer in atLimit do
        let over := check (atLimit.map fun a =>
          if a.path == answer.path && a.index == answer.index then
            {a with actions := a.actions ++ [.work .search .node]} else a)
        require s!"{label} の照会 {answer.path} が上限を一手超えた (x{multiplier}): {reprStr over}"
          (proofFailure .unknown path over)
    checkBounds 1 (strict p)
    checkBounds 10 (ProofRecheck.checkTable p.input p.accept p.materials.program 10)
    IO.println label

private def bindingFixture (params : List (String × Ty)) (rhs : Expr) (target : Ty) (steps : Nat) : Input :=
  {fixture with
    definitions := [definition 0 (header params) (.bind false target rhs (.last .unit)) (some steps)],
    classes := [], impls := []}

private def checkBindingRefl (doc : V19.StandardDocument) : IO Unit := do
  let string : Ty := .base "String"
  let relation := Ty.refined string (fieldRelation .string [] none (.var 0) (.var 1))
  let valid := bindingFixture [("x", string)] (.local 0) relation 1
  let p ← IO.ofExcept (prepared doc (toJson valid))
  let path := (BodyKey.definition "fn:0").path p.input
  let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 1).mapError reprStr)
  let bodies := scannedAt scan path
  require "束縛の関係は上限 1 でも照会なしに走査できる"
    (!bodies.isEmpty && bodies.all fun body => match body.outcome with
      | .ok draft => draft.progress == .checked && draft.observations.isEmpty
      | .error _ => false)
  require "束縛の関係は上限 1 でも実入口で受理する" (strict p []).isOk
  let unrelated := Ty.refined (.base "Integer") (.eq (.var 0) (.integer 2))
  let forged ← IO.ofExcept (prepared doc
    (toJson (bindingFixture [] (.literal (.integer 1)) unrelated 100000)))
  require "右辺と一致しない等値は反射性で受理しない"
    (proofFailure .rejected ((BodyKey.definition "fn:0").path forged.input) (strict forged []))
  let user ← IO.ofExcept (prepared doc
    (toJson (bindingFixture [] (.literal (.integer 1)) (above 0) 1)))
  let userPath := (BodyKey.definition "fn:0").path user.input
  let userScan ← IO.ofExcept ((CertificateScan.collect user.input user.materials.program 1).mapError reprStr)
  let query ← IO.ofExcept (queryAt userScan (userPath ++ [0]) 0 .required)
  let proof := CheckPropositional.automatic 100000 query.premises query.goal
  require "利用者の篩は証明できる" (proof.result 100000 query.premises query.goal).isProved
  let response : LogicCertificateEntry :=
    ⟨query.key.path, query.key.index, proof.certificate, List.replicate 2 (.work .search .node)⟩
  require "利用者の篩の証明は上限 1 で停止する" (proofFailure .unknown userPath (strict user [response]))
  require "同じ証明を比較用の上限 10 で受理する"
    (ProofRecheck.checkTable user.input user.accept user.materials.program 10 [response]).isOk
  IO.println "束縛の反射性の受理、不一致の拒否、利用者の証明の打ち切り"

/-- 名前の束縛の二つの形。`bind` は後続を持ち、`lastBind` はブロックの末尾に置く。 -/
private def bindingForms (target : Ty) (rhs : Expr) : List (String × Block) :=
  [("bind", .bind false target rhs (.last .unit)), ("lastBind", .lastBind false target rhs)]

private def blockFixture (params : List (String × Ty)) (body : Block) (steps : Nat)
    (dataDecls : List Benitoite.Exchange.DataEntry := []) (ret : Ty := .base "Unit") : Input :=
  {fixture with
    definitions := [definition 0 {header params with ret} body (some steps)],
    dataTypes := dataDecls.map (·.info),
    classes := [], impls := []}

/-- 事実の列の中の矛盾。原子の肯定と否定、偽の閉じた原子、一つか二つの一次の事実の和を調べる。 -/
private def conflict? (facts : List NNF) : Option Refutation :=
  let indexed := facts.zipIdx
  let zero := fun (l : Linear) => l.coefficients.all (· == 0) && decide (l.bound < 0)
  indexed.findSome? fun (fact, i) => match fact with
    | .literal atom negative =>
      let truth : Pred := if negative then atom else .not atom
      if truth.closedTrue then
        some (.builtin ⟨truth, .closed, [], []⟩ (.consume
          (if negative then .closeAtom facts.length i else .closeAtom i facts.length)))
      else if negative then none
      else (indexed.find? fun (other, _) => match other with
        | .literal q true => predEq atom q
        | _ => false).map fun (_, j) => .closeAtom i j
    | .linear a =>
      if zero a then some (.closeLinear i)
      else indexed.findSome? fun (other, j) => match other with
        | .linear b =>
          let sum : Linear := ⟨List.zipWith (· + ·) a.coefficients b.coefficients, a.bound + b.bound⟩
          if zero sum then some (.derive (.combine [(i, 1), (j, 1)] sum) (.closeLinear facts.length))
          else none
        | _ => none
    | _ => none

/-- 場合分けの各枝で矛盾を探す。命題論理の候補は二つの一次の事実を組み合わせないので、分岐の事実と
目標の否定から矛盾を導く応答をここで作る。応答は証明書の検査器が改めて検査する。 -/
private partial def refutation? (todo facts : List NNF) : Option Refutation :=
  match conflict? facts with
  | some r => some r
  | none => match todo with
    | [] => none
    | .falsity :: _ => some (.consume (.closeAtom 0 0))
    | .truth :: rest => (refutation? rest facts).map .consume
    | .and a b :: rest => (refutation? (a :: b :: rest) facts).map .consume
    | .or a b :: rest => do
      return .cases (← refutation? (a :: rest) facts) (← refutation? (b :: rest) facts)
    | fact :: rest => (refutation? rest (facts ++ [fact])).map .consume

private def refuted (premises : List Pred) (goal : Pred) : Certificate :=
  let premise := Pred.ofConjuncts (Pred.ofConjuncts premises).conjuncts
  let todo := Benitoite.Release.Refinement.normalize (premise.linearKeys ++ goal.linearKeys)
    (.and premise (.not goal)) false
  match todo.bind fun nnf => refutation? [nnf] [] with
  | some r => .refute r
  | none => (CheckPropositional.automatic 100000 premises goal).certificate

/-- 右辺の関係で終わる利用者の篩は、残りの型が右辺の型と一致しないとき、右辺の値を代入して利用者の
上限で証明して受理する。分岐の事実は、値を代入した証明の前提に使う（設計書 01-12「Finite guides and independent checking」）。
束縛に限らず、括弧の中の値と戻り値の位置も同じ順序で検査する。 -/
private def checkBindingUserRelation (doc : V19.StandardDocument) : IO Unit := do
  let integer : Ty := .base "Integer"
  let refined (p : Pred) : Ty := .refined integer p
  let five : Pred := .eq (.integer 5) (.var 0)
  let isFive : Pred := .eq (.var 0) (.integer 5)
  let value : Expr := .literal (.integer 5)
  let positiveAndSelf := refined (.and (.lt (.integer 0) (.var 0)) (.eq (.var 0) (.var 1)))
  let condition : Expr := .binary "lt" integer (.literal (.integer 0)) (.local 0)
  let smallAndSelf := refined (.and (.lt (.var 0) (.integer 10)) (.eq (.var 0) (.var 1)))
  let small : Expr := .binary "lt" integer (.local 0) (.literal (.integer 10))
  let branches : List (String × Ty × Expr × Ty) := [
    ("分岐の事実に頼る束縛", integer, condition, positiveAndSelf),
    ("篩を持つ引数と分岐の事実に頼る束縛", above 0, small, smallAndSelf)]
  let literalCases : List (String × Ty × Expr) := [
    ("5 = v and v = 5", refined (.and five isFive), value),
    ("5 = v and v = 5 と括弧の右辺", refined (.and five isFive), .paren value),
    ("v = 5 and 5 = v", refined (.and isFive five), value),
    ("5 = v", refined five, value)]
  let unit : Ty := .base "Unit"
  -- 右辺は引数そのもの、それを括弧で包んだもの、枝の末尾で返す if 式。括弧の中の値と枝の末尾の値は
  -- 束縛の位置として扱われない。
  let always : Expr := .binary "lt" integer (.literal (.integer 1)) (.literal (.integer 2))
  let operands : List (String × Expr) := [("", .local 0), ("と括弧の右辺", .paren (.local 0)),
    ("と if 式の右辺", .ite always (.last (.local 0)) (.last (.paren (.local 0))))]
  -- 戻り値は分岐の中で返し、ほかの枝は同じ関数を呼んで同じ型の値を返す。
  let recurse : Expr := .call (.funName "fn:0" [] []) [some "x"] [0] [.local 0]
  let returned (ret : Ty) (rhs : Expr) : Block :=
    .last (.ite condition (.last (.returnE ret rhs)) (.last (.returnE ret recurse)))
  let cases : List (String × List (String × Ty) × Ty × Block) :=
    (literalCases.flatMap fun (label, target, rhs) =>
      (bindingForms target rhs).map fun (form, body) => (s!"{label}: {form}", [], unit, body)) ++
    (branches.flatMap fun (label, parameter, test, target) =>
      operands.flatMap fun (suffix, rhs) =>
        (bindingForms target rhs).map fun (form, body) =>
          (s!"{label}{suffix}: {form}", [("x", parameter)], unit, .last (.ite test body (.last .unit)))) ++
    operands.map fun (suffix, rhs) =>
      (s!"分岐の事実に頼る戻り値{suffix}", [("x", integer)], positiveAndSelf, returned positiveAndSelf rhs)
  for (label, params, ret, body) in cases do
    let p ← IO.ofExcept (prepared doc (toJson (blockFixture params body 100000 [] ret)))
    -- 分岐の事実は外部の応答で示すので、走査した照会のうち反証を作れるものに応答を渡す。
    let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 1).mapError reprStr)
    let answers : List LogicCertificateEntry := scan.bodies.flatMap fun body => match body.outcome with
      | .ok draft => draft.observations.filterMap fun row =>
          let query := row.query
          let certificate := refuted query.premises query.goal
          if certificate.check [] .empty [] query.premises query.goal then
            some ⟨query.key.path, query.key.index, certificate, []⟩
          else none
      | .error _ => []
    let production := strict p answers
    require s!"{label} を実入口で受理する: {reprStr production}" production.isOk
    let compared := ProofRecheck.checkTable p.input p.accept p.materials.program 10 answers
    require s!"{label} を比較の入口で受理する: {reprStr compared}" compared.isOk
    IO.println label
  let falseConjunction := refined (.and (.lt (.integer 5) (.var 0)) (.eq (.var 0) (.integer 1)))
  for (suffix, rhs) in [("", Expr.literal (.integer 1)), ("と括弧の右辺", .paren (.literal (.integer 1)))] do
    for (form, body) in bindingForms falseConjunction rhs do
      let p ← IO.ofExcept (prepared doc (toJson (blockFixture [] body 100000)))
      require s!"偽の連言は受理しない{suffix}: {form}"
        (proofFailure .rejected ((BodyKey.definition "fn:0").path p.input) (strict p []))
  -- 分岐の事実がなければ、戻り値の篩は値を代入しても示せない。
  for (suffix, rhs) in operands.take 2 do
    let body : Block := .last (.returnE positiveAndSelf rhs)
    let p ← IO.ofExcept (prepared doc
      (toJson (blockFixture [("x", integer)] body 100000 [] positiveAndSelf)))
    let path := (BodyKey.definition "fn:0").path p.input
    let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 1).mapError reprStr)
    let answers : List LogicCertificateEntry := scan.bodies.flatMap fun body => match body.outcome with
      | .ok draft => draft.observations.filterMap fun row =>
          let certificate := refuted row.query.premises row.query.goal
          if certificate.check [] .empty [] row.query.premises row.query.goal then
            some ⟨row.query.key.path, row.query.key.index, certificate, []⟩
          else none
      | .error _ => []
    -- 検査を通る応答を全て渡しても受理しない。上限 100,000 の打ち切りでなく、本体の位置での拒否で終わる。
    let verdict := strict p answers
    require s!"分岐の事実のない戻り値{suffix}は受理しない: {reprStr verdict}"
      (proofFailure .rejected path verdict)

private def colorData : Benitoite.Exchange.DataEntry :=
  { builtin := .ordinary, package := "root", typeName := "Color", name := "data:0"
    isRecord := false, extensible := false, ntys := 0
    ctors := (List.range 8).map fun i =>
      { name := s!"con:0:{i}", constructorName := some s!"C{i}", fields := none, args := [] } }

/-- 注釈なしの束縛は、交換で型に右辺の関係を足した形になる。関係を除いた型が右辺の型と一致するので、
上限 1 でも照会なしに受理する。 -/
private def checkUnannotatedBindings (doc : V19.StandardDocument) : IO Unit := do
  let related (base : Ty) (s : Benitoite.Release.Refinement.«Sort») (cs : List String := []) : Ty :=
    .refined base (fieldRelation s cs none (.var 0) (.var 1))
  let float : Ty := .base "Float"
  let string : Ty := .base "String"
  let color : Ty := .data "data:0" []
  let alias : Ty := .refined (.base "Integer") (.lt (.integer 0) (.var 0))
  let cases : List (String × Ty × Ty × List Benitoite.Exchange.DataEntry) := [
    ("Float", float, related float .float64, []),
    ("String", string, related string .string, []),
    ("構成子の多い data", color, related color .data (colorData.ctors.map (·.name)), [colorData]),
    ("篩付きの別名", alias,
      .refined (.base "Integer") (.and (.lt (.integer 0) (.var 0)) (.eq (.var 0) (.var 1))), [])]
  for (label, source, target, dataDecls) in cases do
    for (form, body) in bindingForms target (.local 0) do
      let input := blockFixture [("x", source)] body 1 dataDecls
      let p ← IO.ofExcept (prepared doc (toJson input) dataDecls)
      let path := (BodyKey.definition "fn:0").path p.input
      let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 1).mapError reprStr)
      let bodies := scannedAt scan path
      require s!"注釈なしの束縛は照会なしに走査できる: {label}: {form}"
        (!bodies.isEmpty && bodies.all fun body => match body.outcome with
          | .ok draft => draft.progress == .checked && draft.observations.isEmpty
          | .error _ => false)
      let production := strict p []
      require s!"注釈なしの束縛を上限 1 で受理する: {label}: {form}: {reprStr production}" production.isOk
      IO.println s!"注釈なしの束縛: {label}: {form}"

/-- 利用者が書いた篩が右辺から復元する関係と同じ形なら、注釈なしの束縛と区別せず反射性で導入し、
利用者の上限に計上しない（設計者の決定で残す例外）。Rust はこの照会を利用者の上限で数えるので、
上限 1 では Rust が停止し、Lean は受理する。受理の側が Lean なので受理の原則には反しない。 -/
private def checkSameShapeException (doc : V19.StandardDocument) : IO Unit := do
  let isOne : Ty := .refined (.base "Integer") (.eq (.var 0) (.integer 1))
  for (suffix, rhs) in [("", Expr.literal (.integer 1)), ("と括弧の右辺", .paren (.literal (.integer 1)))] do
    for (form, body) in bindingForms isOne rhs do
      let p ← IO.ofExcept (prepared doc (toJson (blockFixture [] body 1)))
      let path := (BodyKey.definition "fn:0").path p.input
      let scan ← IO.ofExcept ((CertificateScan.collect p.input p.materials.program 1).mapError reprStr)
      let bodies := scannedAt scan path
      require s!"右辺と同じ形の篩{suffix}は照会なしに走査できる: {form}"
        (!bodies.isEmpty && bodies.all fun body => match body.outcome with
          | .ok draft => draft.progress == .checked && draft.observations.isEmpty
          | .error _ => false)
      let production := strict p []
      require s!"右辺と同じ形の篩{suffix}を上限 1 で受理する: {form}: {reprStr production}" production.isOk
      IO.println s!"右辺と同じ形の篩{suffix}: {form}"

#eval do
  let doc ← V19.loadStandardDocument
  checkConstants doc
  checkBindingRefl doc
  checkBindingUserRelation doc
  checkUnannotatedBindings doc
  checkSameShapeException doc

end Benitoite.Exchange.BodyProofStepsExamples
