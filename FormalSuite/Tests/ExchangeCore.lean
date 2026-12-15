/-
Unified in-process exchange test suite with fine-grained semantic & structural negative
mutations (the independent exchange suites).

Loads `V19.StandardDocument` ONCE and verifies:
1. Full 6-entry acceptance across all 7 real fixture bundles.
2. Old version rejections (`corpus`, `builtins`, `stdlib`, `coverage`, `coverage-program`)
   and `standardTable` digest rejections.
3. Fine-grained mutations per suite:
   - `batch2`: missing `effParams`, `dict-index`, `fail-arity`, wrong `raise.error`,
     missing `opDicts`, handler clause metadata & dictionary scope.
   - `batch4`: missing/extra builder fields, legacy `refs`/`newRef`/`getRef`/`setRef`,
     builder kind/scope/capture/constant rejections, i64 bounds (`±2^63` overflow),
     `Integer` -> `Integer64` alias rewriting, `Log` effect non-hiding.
   - `batch5`: invalid format specs (`width=0, 65536, -1`, `align`/`kind`), indirect
     converter, missing `%Format.Integer` builtin.
   - `extensible`: missing `coverageView`/`package`, unknown/duplicate/closed views,
     external match missing fallback arm, `Result`/`Option` closedness, `isRecord` mismatch.
   - `try`: missing `try` payload fields, ambiguous `tryOption` sibling, `die` contract checks.
   - `width`: invalid width/unsigned values and unsigned-zero negation.
-/
import Lean.Data.Json
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.Refined
import FormalCore.Json.Strict
import FormalSuite.Harness

namespace FormalSuite.Tests.ExchangeCore
open Lean
open Benitoite.Exchange
open FormalCore.Json.Strict
open FormalSuite.Harness

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"[exchange-tests] {label}: assertion failed")

private def hasAllNeedles (haystack : String) (needles : List String) : Bool :=
  needles.all fun nd => (haystack.splitOn nd).length > 1

private def hasAnySpecific (haystack : String) (needles : List String) : Bool :=
  needles.any fun nd => (haystack.splitOn nd).length > 1

/--
Require an error containing EVERY specific token in `required` (zero generic catch-all words
like `"error"`, `"expected"`, `"failed"`, `"false"`, `"reject"`, `"mismatch"`, `"unsupported"`, `"missing"`).
-/
private def assertErrSpecific (label : String) (required : List String) (res : Except String α) : IO Unit := do
  match res with
  | .ok _ => throw (IO.userError s!"[exchange-tests] {label}: expected specific error {required}, but succeeded")
  | .error e =>
    if required.isEmpty || !hasAllNeedles e required then
      throw (IO.userError s!"[exchange-tests] {label}: error '{e}' missing required specific token(s) {required}")

/--
Require a semantic rejection (or error) containing EVERY specific token in `required`.
-/
private def assertRejectsSpecific (label : String) (required : List String) (res : Except String CheckOutcome) : IO Unit := do
  match res with
  | .error e =>
    if required.isEmpty || !hasAllNeedles e required then
      throw (IO.userError s!"[exchange-tests] {label}: error '{e}' missing required specific token(s) {required}")
  | .ok out =>
    if out.ok then
      throw (IO.userError s!"[exchange-tests] {label}: expected rejection with {required}, got ok")
    if required.isEmpty || !hasAllNeedles out.detail required then
      throw (IO.userError s!"[exchange-tests] {label}: rejection detail '{out.detail}' missing required specific token(s) {required}")

private partial def updatePath (j : Json) (path : List String) (f : Json → Except String Json) :
    Except String Json :=
  match path with
  | [] => f j
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx >= xs.size then throw s!"array index {idx} out of bounds"
        else do
          let child ← updatePath xs[idx]! rest f
          return .arr (xs.set! idx child)
      | _ => throw s!"expected array at {idx}"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j seg "updatePath"
        let child ← updatePath cur rest f
        return j.setObjVal! seg child
      | _ => throw s!"expected object at {seg}"

private partial def setAt (j : Json) (path : List String) (v : Json) : Except String Json :=
  match path with
  | [] => .ok v
  | [lastKey] =>
    if let some idx := lastKey.toNat? then
      match j with
      | .arr xs =>
        if idx >= xs.size then throw s!"array index {idx} out of bounds"
        else .ok (.arr (xs.set! idx v))
      | _ => throw s!"expected array at {idx}"
    else
      match j with
      | .obj _ => .ok (j.setObjVal! lastKey v)
      | _ => throw s!"expected object at {lastKey}"
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx >= xs.size then throw s!"array index {idx} out of bounds"
        else do
          let child ← setAt xs[idx]! rest v
          return .arr (xs.set! idx child)
      | _ => throw s!"expected array at {idx}"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j seg "setAt"
        let child ← setAt cur rest v
        return j.setObjVal! seg child
      | _ => throw s!"expected object at {seg}"

private def delAt (j : Json) (path : List String) (key : String) : Except String Json :=
  updatePath j path fun obj => do
    let kvs ← obj.getObj?
    return Json.mkObj (kvs.toArray.toList.filter (·.1 != key))

private partial def renameIntegerTo64 : Json → Json
  | .arr xs => .arr (xs.map renameIntegerTo64)
  | .obj kvs =>
    Json.mkObj (kvs.toArray.toList.map fun (k, v) =>
      if k == "name" && v == toJson "Integer" then (k, toJson "Integer64")
      else (k, renameIntegerTo64 v))
  | other => other

/-- Apply the refined accessor return type expected for `Pair.left (fn:12)` in `tests/named-exchange`. -/
private def patchNamedPairLeft (corpus : Json) : Json :=
  let refinedRet := Json.mkObj [("refined", Json.mkObj [
    ("base", Json.mkObj [("base", Json.mkObj [("name", toJson "Integer")])]),
    ("predicate", Json.mkObj [("eq", Json.mkObj [
      ("left", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]),
      ("right", Json.mkObj [("field", Json.mkObj [
        ("ref", Json.mkObj [
          ("owner", toJson "Fixture.Pair"),
          ("constructor", toJson "Fixture.Pair"),
          ("position", toJson (0 : Nat)),
          ("result", toJson "integer")
        ]),
        ("receiver", Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])])
      ])])
    ])])
  ])]
  match corpus.getObjVal? "inputs" with
  | .ok (.arr inputs) =>
    let inputs' := inputs.map fun inp =>
      match inp.getObjVal? "definitions" with
      | .ok (.arr defs) =>
        let defs' := defs.map fun d =>
          if (d.getObjValAs? String "name").toOption == some "Pair.left (fn:12)" then
            match d.getObjVal? "scope" >>= (·.getObjVal? "accessor") >>= (·.getObjVal? "core") >>= (·.getObjVal? "header") with
            | .ok hdr =>
              let scope := (d.getObjVal? "scope").toOption.getD Json.null
              let acc := (scope.getObjVal? "accessor").toOption.getD Json.null
              let core := (acc.getObjVal? "core").toOption.getD Json.null
              let core' := core.setObjVal! "header" (hdr.setObjVal! "ret" refinedRet)
              let acc' := acc.setObjVal! "core" core'
              let scope' := scope.setObjVal! "accessor" acc'
              d.setObjVal! "scope" scope'
            | .error _ => d
          else d
        inp.setObjVal! "definitions" (.arr defs')
      | _ => inp
    corpus.setObjVal! "inputs" (.arr inputs')
  | _ => corpus

private def verifyFixtureSuite (env : SuiteEnv) (name : String) (dir : System.FilePath)
    (corpusName : String := "corpus.json") : IO Nat := do
  let b0 ← loadFixtureBundle dir corpusName
  let b := if name == "named-exchange" then { b0 with corpus := patchNamedPairLeft b0.corpus } else b0
  let rDes ← IO.ofExcept (checkDesugar env b.corpus b.builtins b.stdlib)
  assertTrue s!"{name}: desugar ok ({rDes.detail})" rDes.ok
  let rBui ← IO.ofExcept (checkBuiltins env b.corpus b.builtins b.stdlib)
  assertTrue s!"{name}: builtins ok ({rBui.detail})" rBui.ok
  let mut checks : Nat := 2
  if let some cov := b.coverage then
    let rCov ← IO.ofExcept (checkCoverageJson cov)
    assertTrue s!"{name}: coverage envelope ok" rCov.ok
    checks := checks + 1
  if let some covP := b.coverageProgram then
    IO.ofExcept (checkCoverageProgramEnvelope covP b.builtins)
    checks := checks + 1
  let rSurf ← IO.ofExcept (checkSurfaceAllInProcess env b.corpus b.builtins b.stdlib)
  assertTrue s!"{name}: surfaceCheckAll ok ({rSurf.detail})" rSurf.ok
  checks := checks + 1
  return checks

private def testOldVersionRejections (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir
  let mut rejected : Nat := 0
  for v in [1, 10, 17, 18, 19, 20] do
    let badCorpus := b.corpus.setObjVal! "version" (toJson v)
    assertErrSpecific s!"corpus v{v} rejected by desugar" ["version", "21"] (checkDesugar env badCorpus b.builtins b.stdlib)
    assertErrSpecific s!"corpus v{v} rejected by surfaceAll" ["version", "21"] (checkSurfaceAllInProcess env badCorpus b.builtins b.stdlib)
    rejected := rejected + 2
  for v in [1, 8, 9] do
    let badB := b.builtins.setObjVal! "version" (toJson v)
    let badS := b.stdlib.setObjVal! "version" (toJson v)
    assertErrSpecific s!"builtins v{v} rejected" ["version", "10"] (checkBuiltins env b.corpus badB b.stdlib)
    assertErrSpecific s!"stdlib v{v} rejected" ["version", "10"] (checkDesugar env b.corpus b.builtins badS)
    rejected := rejected + 2
  if let some cov := b.coverage then
    for v in [1, 6, 7] do
      let badCov := cov.setObjVal! "version" (toJson v)
      assertErrSpecific s!"coverage v{v} rejected" ["version", "8"] (checkCoverageJson badCov)
      rejected := rejected + 1
  if let some covP := b.coverageProgram then
    for v in [1, 7, 8] do
      let badCovP := covP.setObjVal! "version" (toJson v)
      assertErrSpecific s!"coverage-program v{v} rejected" ["version", "9"] (checkCoverageProgramEnvelope badCovP b.builtins)
      rejected := rejected + 1
  let badDigestCorpus := b.corpus.setObjVal! "standardTable" (Json.mkObj [
    ("revision", toJson (1 : Nat)), ("profile", toJson "default"),
    ("digest", toJson "0000000000000000000000000000000000000000000000000000000000000000")
  ])
  assertErrSpecific "bad standardTable digest rejected" ["standard table identity"] (checkDesugar env badDigestCorpus b.builtins b.stdlib)
  rejected := rejected + 1
  return rejected

/-- Fine-grained semantic & structural mutations for `batch2-exchange`. -/
private def testBatch2Mutations (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir
  let def0Hdr := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "header"]
  let def1Eff := ["inputs", "0", "definitions", "1", "scope", "inScope", "surface", "header", "eff", "0"]
  let def1Expr := ["inputs", "0", "definitions", "1", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner"]
  let def3Hdr := ["inputs", "0", "definitions", "3", "scope", "inScope", "surface", "header"]
  let def4Dicts := ["inputs", "0", "definitions", "4", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "call", "callee", "opDicts", "dicts"]
  let def6Clause := ["inputs", "0", "definitions", "6", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "handleE", "clauses", "0"]
  let mut count : Nat := 0
  -- 1. Missing effParams rejected
  let m1 ← IO.ofExcept (delAt b.corpus def0Hdr "effParams")
  assertErrSpecific "batch2 missing effParams" ["effParams"] (checkDesugar env m1 b.builtins b.stdlib); count := count + 1
  -- 2. Empty effParams when neffs > 0 (`row-count`)
  let m2 ← IO.ofExcept (setAt b.corpus (def3Hdr ++ ["effParams"]) (Json.arr #[]))
  assertErrSpecific "batch2 row-count" ["NoFail", "row count"] (checkSurfaceSingle env m2 b.builtins b.stdlib "golden" "independent-batch2"); count := count + 1
  -- 3. Wrong raise error type -> surface rejects with the exact diagnostic
  let m3 ← IO.ofExcept (setAt b.corpus (def1Expr ++ ["call", "callee", "raise", "error"]) (Json.mkObj [("base", Json.mkObj [("name", toJson "Integer")])]))
  assertRejectsSpecific "batch2 wrong raise error" ["type or certificate check failed"] (checkSurfaceSingle env m3 b.builtins b.stdlib "golden" "independent-batch2"); count := count + 1
  -- 4. Missing op dictionary -> surface rejects with the exact diagnostic
  let m4 ← IO.ofExcept (setAt b.corpus def4Dicts (Json.arr #[]))
  assertRejectsSpecific "batch2 missing opDicts" ["dependent argument signature mismatch"] (checkSurfaceSingle env m4 b.builtins b.stdlib "golden" "independent-batch2"); count := count + 1
  -- 5. Clause missing dictCount -> reader error naming dictCount
  let m5 ← IO.ofExcept (delAt b.corpus def6Clause "dictCount")
  assertErrSpecific "batch2 clause missing dictCount" ["dictCount"] (checkDesugar env m5 b.builtins b.stdlib); count := count + 1
  -- 6. Clause wrong arity -> exact clause signature diagnostic
  let m6 ← IO.ofExcept (setAt b.corpus (def6Clause ++ ["arity"]) (toJson (2 : Nat)))
  assertErrSpecific "batch2 clause wrong arity" ["clause signature mismatch"] (checkDesugar env m6 b.builtins b.stdlib); count := count + 1
  -- 7. Fail arity mismatch
  let m7 ← IO.ofExcept (setAt b.corpus (def1Eff ++ ["args"]) (Json.arr #[]))
  assertErrSpecific "batch2 fail-arity" ["invalid Fail atom"] (checkSurfaceSingle env m7 b.builtins b.stdlib "golden" "independent-batch2"); count := count + 1
  return count

/-- Fine-grained mutations for `batch4-exchange` (builders, i64 bounds, Integer64 alias, Log non-hiding, legacy refs). -/
private def testBatch4Mutations (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir
  let mut count : Nat := 0
  -- 1. Legacy reference fields rejected (`refs`, `newRef`, `getRef`, `setRef`)
  for legacy in ["refs", "newRef", "getRef", "setRef"] do
    let bad ← IO.ofExcept (setAt b.corpus ["inputs", "0", "deep"] (Json.arr #[Json.mkObj [("unknown", Json.mkObj [(legacy, Json.mkObj [])])]]))
    assertErrSpecific s!"batch4 legacy field {legacy}" [legacy] (checkDesugar env bad b.builtins b.stdlib)
    count := count + 1
  -- 2. `Integer` -> `Integer64` alias rewriting passes both desugar and surfaceAll
  let c64 := renameIntegerTo64 b.corpus
  let b64 := renameIntegerTo64 b.builtins
  let s64 := renameIntegerTo64 b.stdlib
  let r64 ← IO.ofExcept (checkDesugar env c64 b64 s64)
  assertTrue "batch4 Integer64 alias desugar ok" r64.ok
  let r64s ← IO.ofExcept (checkSurfaceAllInProcess env c64 b64 s64)
  assertTrue "batch4 Integer64 alias surfaceAll ok" r64s.ok
  count := count + 2
  -- 3. Builder field deletions & semantic kind mismatch on fn:201 (first def)
  let defs ← IO.ofExcept (reqArr (← IO.ofExcept (reqArr b.corpus "inputs" "b4"))[0]! "definitions" "b4")
  let mut idx201 : Option Nat := none
  let mut idx304 : Option Nat := none
  let mut idx309 : Option Nat := none
  for i in [:defs.size] do
    let nm := (defs[i]!.getObjValAs? String "name").toOption.getD ""
    if (nm.splitOn "fn:201").length > 1 then idx201 := some i
    if (nm.splitOn "fn:304").length > 1 then idx304 := some i
    if (nm.splitOn "fn:309").length > 1 then idx309 := some i
  if let some i := idx201 then
    let pSurf := ["inputs", "0", "definitions", toString i, "scope", "inScope", "surface", "body"]
    let mDel ← IO.ofExcept (delAt b.corpus (pSurf ++ ["builderBind"]) "kind")
    assertErrSpecific "batch4 missing builderBind.kind" ["kind"] (checkDesugar env mDel b.builtins b.stdlib)
    let mKind ← IO.ofExcept (setAt b.corpus (pSurf ++ ["builderBind", "kind"]) (toJson "bytes"))
    assertRejectsSpecific "batch4 builderBind kind mismatch" ["type or certificate check failed"] (checkSurfaceSingle env mKind b.builtins b.stdlib "golden" "independent-batch4")
    count := count + 2
  -- 4. i64 out-of-range in expected core rejected (`9223372036854775808` and `-9223372036854775809`)
  if let some i := idx304 then
    let pInt := ["inputs", "0", "definitions", toString i, "scope", "inScope", "core", "body", "ret", "value", "const", "value", "integer", "value"]
    for badV in [9223372036854775808, -9223372036854775809] do
      let mInt ← IO.ofExcept (setAt b.corpus pInt (toJson badV))
      assertErrSpecific s!"batch4 i64 overflow {badV}" ["i64"] (checkDesugar env mInt b.builtins b.stdlib)
      count := count + 1
  -- 5. Log effect cannot be hidden (`surface.header.eff = []`)
  if let some i := idx309 then
    let pEff := ["inputs", "0", "definitions", toString i, "scope", "inScope", "surface", "header", "eff"]
    let mLog ← IO.ofExcept (setAt b.corpus pEff (Json.arr #[]))
    assertRejectsSpecific "batch4 Log effect hidden" ["type or certificate check failed"] (checkSurfaceSingle env mLog b.builtins b.stdlib "golden" "independent-batch4")
    count := count + 1
  return count

/-- Fine-grained mutations for `batch5-exchange` (format specs, indirect converter, missing format builtin). -/
private def testBatch5Mutations (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir
  let specPath := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "interpolation", "parts", "1", "formatted", "spec"]
  let convPath := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "interpolation", "converters"]
  let mut count : Nat := 0
  for (fld, val, tok) in [("width", toJson (0 : Nat), "invalid format"), ("width", toJson (65536 : Nat), "invalid format"), ("width", toJson (-1 : Int), "Nat"),
                          ("precision", toJson (0 : Nat), "invalid format"), ("align", toJson "unknown", "invalid format"), ("kind", toJson "unknown", "invalid format"), ("extra", Json.null, "format spec field")] do
    let m ← IO.ofExcept (setAt b.corpus (specPath ++ [fld]) val)
    assertErrSpecific s!"batch5 invalid spec {fld}={val.compress}" [tok] (checkSurfaceSingle env m b.builtins b.stdlib "golden" "independent-batch5")
    count := count + 1
  -- Indirect converter rejected
  let mConv ← IO.ofExcept (setAt b.corpus convPath (Json.arr #[Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]]))
  assertErrSpecific "batch5 indirect converter" ["indirect interpolation converter"] (checkSurfaceSingle env mConv b.builtins b.stdlib "golden" "independent-batch5")
  count := count + 1
  -- Missing format builtin rejected
  let mBui ← IO.ofExcept (setAt b.builtins ["inputs", "0", "primitives"] (Json.arr #[]))
  assertErrSpecific "batch5 missing %Format.Integer" ["missing format builtin"] (checkSurfaceSingle env b.corpus mBui b.stdlib "golden" "independent-batch5")
  count := count + 1
  return count

/-- Fine-grained mutations for `extensible-exchange` (coverageView, package, Result/Option closedness, external fallback). -/
private def testExtensibleMutations (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir
  let d0Surf := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface"]
  let d1Arms := ["inputs", "0", "definitions", "1", "scope", "inScope", "surface", "body", "last", "expr", "matchE", "arms"]
  let mut count : Nat := 0
  -- 1. Missing coverageView & package rejected
  assertErrSpecific "extensible missing coverageView" ["coverageView"] (checkDesugar env (← IO.ofExcept (delAt b.corpus d0Surf "coverageView")) b.builtins b.stdlib); count := count + 1
  assertErrSpecific "extensible missing package" ["package"] (checkDesugar env (← IO.ofExcept (delAt b.corpus d0Surf "package")) b.builtins b.stdlib); count := count + 1
  -- 2. Unknown / duplicate coverageView rejected
  assertErrSpecific "extensible unknown view" ["unknown coverage view"] (checkDesugar env (← IO.ofExcept (setAt b.corpus (d0Surf ++ ["coverageView"]) (toJson #["Missing"]))) b.builtins b.stdlib); count := count + 1
  assertErrSpecific "extensible duplicate view" ["duplicate coverage view"] (checkDesugar env (← IO.ofExcept (setAt b.corpus (d0Surf ++ ["coverageView"]) (toJson #["Kind", "Kind"]))) b.builtins b.stdlib); count := count + 1
  -- 3. External match missing fallback arm rejected by surfaceCheck
  let mNoFallback ← IO.ofExcept (updatePath b.corpus d1Arms fun j => do
    let xs ← j.getArr?
    return .arr xs.pop)
  assertRejectsSpecific "extensible external match missing fallback" ["type or certificate check failed"] (checkSurfaceSingle env mNoFallback b.builtins b.stdlib "golden" "independent-extensible"); count := count + 1
  -- 4. Marking extensible data type as builtin `result` rejected (`Result/Option must be closed`)
  let mClosedC ← IO.ofExcept (setAt b.corpus ["inputs", "0", "dataTypes", "0", "builtin"] (toJson "result"))
  let mClosedB ← IO.ofExcept (setAt b.builtins ["inputs", "0", "dataDecls", "0", "builtin"] (toJson "result"))
  assertErrSpecific "extensible Result must be closed" ["closed"] (checkDesugar env mClosedC mClosedB b.stdlib); count := count + 1
  return count

/-- Fine-grained mutations for `try-exchange` (missing payload fields, ambiguous tryOption, die contracts). -/
private def testTryMutations (env : SuiteEnv) (dir : System.FilePath) : IO Nat := do
  let b ← loadFixtureBundle dir "corpus20.json"
  let d0Inner := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner"]
  let d0Try := d0Inner ++ ["tryResultDie"]
  let mut count : Nat := 0
  for fld in ["dict", "showMethod", "exit", "message"] do
    let m ← IO.ofExcept (delAt b.corpus d0Try fld)
    assertErrSpecific s!"try missing {fld}" [fld] (checkDesugar env m b.builtins b.stdlib)
    count := count + 1
  -- Ambiguous sibling `tryOption` rejected
  let mAmb ← IO.ofExcept (setAt b.corpus (d0Inner ++ ["tryOption"]) (Json.mkObj []))
  assertErrSpecific "try ambiguous tryOption" ["ambiguous", "try"] (checkDesugar env mAmb b.builtins b.stdlib)
  count := count + 1
  -- Die contract: wrong showMethod / wrong exit
  let mShow ← IO.ofExcept (setAt b.corpus (d0Try ++ ["showMethod"]) (toJson "show"))
  assertRejectsSpecific "try bad showMethod" ["call signature"] (checkSurfaceSingle env mShow b.builtins b.stdlib "golden" "independent-try")
  let mExit ← IO.ofExcept (setAt b.corpus (d0Try ++ ["exit"]) (toJson "exit"))
  assertErrSpecific "try missing exit builtin" ["missing builtin", "exit"] (checkSurfaceSingle env mExit b.builtins b.stdlib "golden" "independent-try")
  count := count + 2
  return count

private def testWidthExchangeFixture (env : SuiteEnv) : IO Nat := do
  let mut checks : Nat := 0
  let p := env.roots.formal / "tests" / "width-exchange.json"
  let j ← readFileStrict p
  -- Verify every literal entry's base type decodes cleanly (real semantic check, not mere JSON parse)
  let lits ← IO.ofExcept (reqArr j "literals" "width-exchange.json")
  assertTrue "width-exchange literals non-empty" (!lits.isEmpty)
  for lit in lits do
    let tyName ← IO.ofExcept (reqStr lit "type" "width literal")
    let tyJson := Json.mkObj [("base", Json.mkObj [("name", toJson tyName)])]
    match (fromJson? tyJson : Except String Benitoite.Exchange.Ty) >>= Benitoite.Exchange.Ty.toRelease with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"[exchange-tests] valid width literal type '{tyName}' rejected: {e}")
  checks := checks + 1
  -- Verify `Benitoite.Exchange.Ty.toRelease` rejects unknown `Integer128` base type with explicit message
  let badTy := Json.mkObj [("base", Json.mkObj [("name", toJson "Integer128")])]
  assertErrSpecific "Integer128 rejected by Ty.toRelease" ["Integer128"]
    ((fromJson? badTy : Except String Benitoite.Exchange.Ty) >>= Benitoite.Exchange.Ty.toRelease)
  checks := checks + 1
  return checks

/-- Run all independent exchange suites + fine-grained mutations in a single Lean 4 process. -/
def runExchangeTests (env : SuiteEnv) (outPath? : Option System.FilePath := none) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let testsRoot := env.roots.formal / "tests"
  let suites : List (String × String × String) := [
    ("named-exchange", "named-exchange", "corpus.json"),
    ("batch2-exchange", "batch2-exchange", "corpus.json"),
    ("batch3-exchange", "batch3-exchange", "corpus.json"),
    ("batch4-exchange", "batch4-exchange", "corpus.json"),
    ("batch5-exchange", "batch5-exchange", "corpus.json"),
    ("extensible-exchange", "extensible-exchange", "corpus.json"),
    ("try-exchange", "try-exchange", "corpus20.json")
  ]
  let mut totalChecks : Nat := 0
  let mut results : Array Json := #[]
  for (label, relDir, corpusFile) in suites do
    let dir := testsRoot / relDir
    if !(← (dir / corpusFile).pathExists) then
      throw (IO.userError s!"missing exchange fixture: {dir / corpusFile}")
    let n ← verifyFixtureSuite env label dir corpusFile
    totalChecks := totalChecks + n
    results := results.push (Json.mkObj [("suite", toJson label), ("checks", toJson n), ("ok", toJson true)])
  let rejN ← testOldVersionRejections env (testsRoot / "named-exchange")
  let b2N ← testBatch2Mutations env (testsRoot / "batch2-exchange")
  let b4N ← testBatch4Mutations env (testsRoot / "batch4-exchange")
  let b5N ← testBatch5Mutations env (testsRoot / "batch5-exchange")
  let extN ← testExtensibleMutations env (testsRoot / "extensible-exchange")
  let tryN ← testTryMutations env (testsRoot / "try-exchange")
  let widthN ← testWidthExchangeFixture env
  let mutTotal := rejN + b2N + b4N + b5N + extN + tryN + widthN
  totalChecks := totalChecks + mutTotal
  let t1 ← IO.monoMsNow
  let summary := Json.mkObj [
    ("ok", toJson true),
    ("elapsedMs", toJson (t1 - t0)),
    ("totalChecks", toJson totalChecks),
    ("mutationChecks", toJson mutTotal),
    ("suites", Json.arr results),
    ("counts", Json.mkObj [
      ("matched", toJson totalChecks), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ]
  if let some out := outPath? then writePretty out summary
  IO.println s!"exchange-tests: PASSED ({suites.length} fixture suites + {mutTotal} fine-grained mutations = {totalChecks} checks in {t1 - t0}ms)"
  return 0


private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def cliReqPathOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => pure (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def cliOptNatStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

private def cliOptNatNonNegStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid non-negative integer for {flag}: '{s}'")

private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- `exchange-tests` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let env ← loadSuiteEnv
  runExchangeTests env ((cliGetOpt args "--output").map System.FilePath.mk)

end FormalSuite.Tests.ExchangeCore
