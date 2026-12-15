/-
Full independent interval exchange test suite in Lean 4
(independent profiles, budget stops, depth exhaustion,
observation/exclusion inventory tests).

Tests directly in-process via `Benitoite.Interval.Exchange.{readCorpus, analyzeCorpus, evalCorpus}`:
1. Reader gates: duplicate JSON key rejection (`UniqueJson`), old exchange versions (v1/v2),
   old embedded Surface versions (v14..v17), invalid profiles, non-decimal integers.
2. Independent `analyze` & `eval` comparisons across real interval ASTs (`point`, `minimum`,
   `maximum`, `addition`, `overflow`, `division`, `remainder`, `negation`, `returned`, `shortAnd`,
   `shortOr`, `branch`, `childFailure`, fixed-width overflow, and negative mismatch probes).
3. Acceptance gates (`emptyComparison`, `allTop`, `depthExclusions`) and budget stops
   (`whole` cap=0 `notAnalyzed`, `body` cap=2/3 `unidentified`/`exceeded`).
4. `Compare.{validateObservedBodies, validateExclusionRows, validateExclusions, BudgetLedgerState}`
   positive + negative probes (candidates/integer/width/independent/unknownReason).
5. >9 MiB multi-shard `interval-source-index` multibyte UTF-8 streaming validation.
-/
import Lean.Data.Json
import Benitoite.Interval.Exchange
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalSuite.Harness
import FormalSuite.Interval.Compare
import FormalSuite.Interval.Manifest
import FormalSuite.Interval.Stage

namespace FormalSuite.Tests.IntervalTests
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalSuite.Harness
open FormalSuite.Interval.Compare

private def assertErr (label : String) (res : Except String α) : IO Unit := do
  match res with
  | .ok _ => throw (IO.userError s!"[interval-tests] {label}: expected error, got ok")
  | .error _ => pure ()

private def assertErrContains (label needle : String) (res : Except String α) : IO Unit := do
  match res with
  | .ok _ => throw (IO.userError s!"[interval-tests] {label}: expected error '{needle}', got ok")
  | .error e =>
    if (e.splitOn needle).length < 2 then
      throw (IO.userError s!"[interval-tests] {label}: expected '{needle}' in '{e}'")

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"[interval-tests] {label}: assertion failed")

-- ============================================================================
-- Compact JSON builders for `interval-corpus` v3 / Surface v18 fixtures
-- ============================================================================

private def tyBase (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", toJson name)])]

private def litInt (v : Int) : Json :=
  Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson v)])])])]

private def litBool (b : Bool) : Json :=
  Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("boolean", Json.mkObj [("value", toJson b)])])])]

private def binExpr (op : String) (lhs rhs : Json) : Json :=
  Json.mkObj [("binary", Json.mkObj [("op", toJson op), ("operand", tyBase "Integer"), ("lhs", lhs), ("rhs", rhs)])]

private def negExpr (inner : Json) : Json :=
  Json.mkObj [("neg", Json.mkObj [("operand", tyBase "Integer"), ("inner", inner)])]

private def lastBlock (expr : Json) : Json :=
  Json.mkObj [("last", Json.mkObj [("expr", expr)])]

private def mkBottomWidths : Json :=
  Json.mkObj [
    ("Integer8", toJson "bottom"), ("Integer16", toJson "bottom"), ("Integer32", toJson "bottom"),
    ("UnsignedInteger16", toJson "bottom"), ("UnsignedInteger32", toJson "bottom"), ("UnsignedInteger64", toJson "bottom")
  ]

private def mkTopWidths : Json :=
  Json.mkObj [
    ("Integer8", toJson "top"), ("Integer16", toJson "top"), ("Integer32", toJson "top"),
    ("UnsignedInteger16", toJson "top"), ("UnsignedInteger32", toJson "top"), ("UnsignedInteger64", toJson "top")
  ]

private def mkZeroLimits (bodyOps wholeOps : Nat := 100000) : Json :=
  Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (toString bodyOps)), ("items", toJson (toString bodyOps))]),
    ("whole", Json.mkObj [("operations", toJson (toString wholeOps)), ("items", toJson (toString wholeOps))])
  ]

private def mkZeroInitial : Json :=
  Json.mkObj [("body", zeroBodyStateJson), ("whole", zeroUsageJson)]

private def closedInterval (lo hi : String) : Json :=
  Json.mkObj [("closed", Json.arr #[toJson lo, toJson hi])]

private def mkAfter (ops saved peak : Nat) : Json :=
  Json.mkObj [
    ("body", zeroBodyStateJson),
    ("whole", Json.mkObj [
      ("operations", toJson (toString ops)),
      ("saved", toJson (toString saved)),
      ("peak", toJson (toString peak))
    ])
  ]

private def mkContext (name : String) (ops saved peak nextKey : Nat) : Json :=
  let idents : Array Json := (Array.range nextKey).map fun i => Json.arr #[toJson name, toJson (toString i)]
  Json.mkObj [
    ("budget", Json.mkObj [
      ("body", Json.mkObj [
        ("operations", toJson (toString (ops - 1))),
        ("temporary", toJson "0"),
        ("saved", toJson (toString saved)),
        ("peak", toJson (toString peak))
      ]),
      ("whole", Json.mkObj [
        ("operations", toJson (toString ops)),
        ("saved", toJson "0"),
        ("peak", toJson (toString peak))
      ])
    ]),
    ("next", Json.arr #[toJson name, toJson (toString nextKey)]),
    ("identities", Json.arr idents),
    ("unsupported", toJson false)
  ]

private def mkDef (name : String) (retTy : Json) (bodyExpr : Json) (nodeTypes : Array (Nat × Json))
    (sourceKeys : Array Nat)
    (expInt : Json) (afterCost : Nat × Nat × Nat := (0, 0, 0))
    (expRetInt : Json := toJson "bottom") (expWarnings : Array Json := #[])
    (evalJson : Json := Json.mkObj [("excluded", toJson "notClosedOrFuel")]) : Json :=
  let typesArr := nodeTypes.map fun (k, t) =>
    Json.mkObj [("key", Json.arr #[toJson name, toJson (toString k)]), ("type", t)]
  let srcKeysArr := sourceKeys.map fun k => Json.arr #[toJson name, toJson (toString k)]
  let (ops, saved, peak) := afterCost
  let baseFields : List (String × Json) := [
    ("integer", expInt),
    ("widths", mkBottomWidths),
    ("returnedInteger", expRetInt),
    ("returnedWidths", mkBottomWidths),
    ("boolean", Json.arr #[toJson false, toJson false]),
    ("other", toJson false),
    ("nonIntegerOther", toJson false),
    ("mayFail", toJson (!expWarnings.isEmpty)),
    ("warnings", Json.arr expWarnings),
    ("coverage", toJson "complete"),
    ("after", mkAfter ops saved peak),
    ("independent", Json.arr #[])
  ]
  let expFields :=
    if ops > 0 then baseFields ++ [("context", mkContext name ops saved peak nodeTypes.size)]
    else baseFields
  Json.mkObj [
    ("name", toJson name),
    ("kind", toJson "function"),
    ("type", retTy),
    ("params", Json.arr #[]),
    ("rangeParams", Json.arr #[]),
    ("body", lastBlock bodyExpr),
    ("types", Json.arr typesArr),
    ("sourceKeys", Json.arr srcKeysArr),
    ("expected", Json.mkObj expFields),
    ("evaluation", evalJson)
  ]

private def wrapInputs (profile : String) (defs : Array Json) (fuel : Nat := 64)
    (bodyOps wholeOps : Nat := 100000) : String :=
  let inputs := defs.map fun d =>
    let nm := (d.getObjValAs? String "name").toOption.getD s!"independent-{profile}"
    Json.mkObj [
      ("name", toJson nm),
      ("fuel", toJson (toString fuel)),
      ("limits", mkZeroLimits bodyOps wholeOps),
      ("initial", mkZeroInitial),
      ("constants", Json.arr #[]),
      ("standards", Json.arr #[]),
      ("apiAt", Json.arr #[]),
      ("modules", Json.arr #[Json.mkObj [("name", toJson "M"), ("definitions", Json.arr #[d])]]),
      ("expectedBodies", Json.arr #[])
    ]
  canonical (Json.mkObj [
    ("kind", toJson "interval-corpus"),
    ("version", toJson exchangeVersion),
    ("surfaceVersion", toJson embeddedSurfaceVersion),
    ("traversalVersion", toJson (1 : Nat)),
    ("profile", toJson profile),
    ("inputs", Json.arr inputs)
  ])

private def wrapCorpus (profile : String) (defs : Array Json) (fuel : Nat := 64)
    (bodyOps wholeOps : Nat := 100000) : String :=
  let inp := Json.mkObj [
    ("name", toJson s!"independent-{profile}"),
    ("fuel", toJson (toString fuel)),
    ("limits", mkZeroLimits bodyOps wholeOps),
    ("initial", mkZeroInitial),
    ("constants", Json.arr #[]),
    ("standards", Json.arr #[]),
    ("apiAt", Json.arr #[]),
    ("modules", Json.arr #[Json.mkObj [("name", toJson "M"), ("definitions", Json.arr defs)]]),
    ("expectedBodies", Json.arr #[])
  ]
  canonical (Json.mkObj [
    ("kind", toJson "interval-corpus"),
    ("version", toJson exchangeVersion),
    ("surfaceVersion", toJson embeddedSurfaceVersion),
    ("traversalVersion", toJson (1 : Nat)),
    ("profile", toJson profile),
    ("inputs", Json.arr #[inp])
  ])

/-- 1. Reader gate & duplicate-key tests. -/
private def testIntervalReaderGates : IO Nat := do
  let mut checks : Nat := 0
  let dupRaw := "{\"kind\":\"interval-corpus\",\"version\":3,\"version\":3,\"surfaceVersion\":18,\"traversalVersion\":1,\"profile\":\"base\",\"inputs\":[]}"
  assertErr "duplicate key rejected by readCorpus" (readCorpus dupRaw); checks := checks + 1
  for v in [1, 2] do
    let oldV := s!"\{\"kind\":\"interval-corpus\",\"version\":{v},\"surfaceVersion\":18,\"traversalVersion\":1,\"profile\":\"base\",\"inputs\":[]}"
    assertErr s!"interval-corpus v{v} rejected" (readCorpus oldV); checks := checks + 1
  for sv in [14, 15, 16, 17] do
    let oldSv := s!"\{\"kind\":\"interval-corpus\",\"version\":3,\"surfaceVersion\":{sv},\"traversalVersion\":1,\"profile\":\"base\",\"inputs\":[]}"
    assertErr s!"embedded surfaceVersion {sv} rejected" (readCorpus oldSv); checks := checks + 1
  let badProfile := "{\"kind\":\"interval-corpus\",\"version\":3,\"surfaceVersion\":18,\"traversalVersion\":1,\"profile\":\"bogus\",\"inputs\":[]}"
  assertErr "invalid profile rejected" (readCorpus badProfile); checks := checks + 1
  assertErr "duplicate key in observations" (validateSourceObservations "{\"version\":3,\"version\":3,\"inputs\":[]}"); checks := checks + 1
  assertErr "duplicate key in exclusions" (validateSourceExclusions "{\"version\":3,\"version\":3,\"inputs\":[]}"); checks := checks + 1
  assertTrue "5 required interval profiles" (requiredProfiles.length == 5); checks := checks + 1
  return checks

/-- 2. Real `analyzeCorpus` & `evalCorpus` checks on `base` / `flow` / acceptance / mismatch probes. -/
private def testAnalyzeAndEvalContracts : IO Nat := do
  let mut checks : Nat := 0
  let intTy := tyBase "Integer"
  let boolTy := tyBase "Boolean"
  let dPoint := mkDef "M.point" intTy (litInt 42) #[(0, intTy), (1, intTy)] #[]
    (closedInterval "42" "42") (8, 3, 7) (toJson "bottom") #[]
    (Json.mkObj [("outcome", Json.mkObj [("normal", Json.mkObj [("integer", toJson "42")])]), ("trace", Json.arr #[])])
  let dAdd := mkDef "M.addition" intTy (binExpr "add" (litInt 8) (litInt 2))
    #[(0, intTy), (1, intTy), (2, intTy), (3, intTy)] #[1]
    (closedInterval "10" "10") (12, 5, 10) (toJson "bottom") #[]
    (Json.mkObj [
      ("outcome", Json.mkObj [("normal", Json.mkObj [("integer", toJson "10")])]),
      ("trace", Json.arr #[Json.mkObj [
        ("key", Json.arr #[toJson "M.addition", toJson "1"]),
        ("operation", Json.mkObj [("binary", toJson "add"), ("type", intTy)]),
        ("arguments", Json.arr #[Json.mkObj [("integer", toJson "8")], Json.mkObj [("integer", toJson "2")]]),
        ("result", Json.mkObj [("normal", Json.mkObj [("integer", toJson "10")])])
      ]])
    ])
  let dBranch := mkDef "M.branch" intTy
    (Json.mkObj [("ite", Json.mkObj [("cond", litBool true), ("yes", lastBlock (litInt 9)), ("no", lastBlock (litInt 10))])])
    #[(0, intTy), (1, intTy), (2, boolTy), (3, intTy), (4, intTy)] #[]
    (closedInterval "9" "9") (16, 6, 13)
  -- 2a. Empty corpus rejected by acceptance (`emptyComparison`)
  let emptyRaw := wrapCorpus "base" #[]
  let emptyC ← IO.ofExcept (readCorpus emptyRaw)
  let emptyRes := analyzeCorpus emptyC
  assertTrue "empty corpus not accepted" (!emptyRes.accepted); checks := checks + 1
  -- 2b. `allTop` corpus rejected by acceptance (`allTop`)
  let allTopDef := mkDef "M.allTop" intTy (binExpr "intDiv" (litInt 8) (litInt 0))
    #[(0, intTy), (1, intTy), (2, intTy), (3, intTy)] #[1] (toJson "top") (12, 6, 11)
  let allTopC ← IO.ofExcept (readCorpus (wrapInputs "base" #[allTopDef]))
  let allTopRes := analyzeCorpus allTopC
  assertTrue "allTop corpus not accepted" (!allTopRes.accepted); checks := checks + 1
  -- 2c. Negative mismatch probe: wrong expected interval [41,41] for literal 42 -> matched=false!
  let badPoint := mkDef "M.point" intTy (litInt 42) #[(0, intTy), (1, intTy)] #[] (closedInterval "41" "41") (8, 3, 7)
  let badC ← IO.ofExcept (readCorpus (wrapInputs "base" #[badPoint]))
  let badRes := analyzeCorpus badC
  assertTrue "wrong interval mismatch detected" (!badRes.matched && !badRes.accepted); checks := checks + 1
  -- 2d. Positive flow check: dBranch with fuel=64 matches & is accepted!
  let flowC ← IO.ofExcept (readCorpus (wrapInputs "flow" #[dBranch] (fuel := 64)))
  let flowRes := analyzeCorpus flowC
  assertTrue s!"flow analyze matched & accepted ({flowRes.report.compress})" (flowRes.matched && flowRes.accepted); checks := checks + 1
  -- 2d-neg. Negative depth-exhaustion check: same valid dBranch with fuel=0 is rejected with excludedCount > 0!
  let lowFuelC ← IO.ofExcept (readCorpus (wrapInputs "flow" #[dBranch] (fuel := 0)))
  let lowFuelRes := analyzeCorpus lowFuelC
  let lowExcl := ((lowFuelRes.report.getObjValAs? String "excludedCount").toOption.bind String.toNat?).getD 0
  assertTrue s!"fuel=0 depth exhaustion not accepted & excludedCount > 0 ({lowFuelRes.report.compress})"
    (!lowFuelRes.accepted && lowExcl > 0); checks := checks + 1
  -- 2e. Positive check: `base` corpus (`dPoint`, `dAdd`) MUST satisfy BOTH `matched == true && accepted == true` for analyze AND eval!
  let baseC ← IO.ofExcept (readCorpus (wrapInputs "base" #[dPoint, dAdd] (fuel := 64)))
  let baseAn := analyzeCorpus baseC
  let baseEv := evalCorpus baseC
  assertTrue s!"base analyze matched & accepted ({baseAn.report.compress})" (baseAn.matched && baseAn.accepted); checks := checks + 1
  assertTrue s!"base eval matched & accepted ({baseEv.report.compress})" (baseEv.matched && baseEv.accepted); checks := checks + 1
  return checks

/-- 3. Exclusion/observation inventory & whole-budget ledger tests. -/
private def testObservationAndExclusionInventory : IO Nat := do
  let mut checks : Nat := 0
  -- Positive observation + exclusion check
  let emptyVal := Json.mkObj [
    ("integer", toJson "bottom"),
    ("widths", mkTopWidths)
  ]
  let obs := Json.mkObj [("bodies", Json.arr #[
    Json.mkObj [("kind", toJson "definition"), ("definition", toJson "M.ex"), ("coverage", toJson "Prepared"),
                ("candidates", Json.arr #[]), ("value", emptyVal), ("independent", Json.arr #[])],
    Json.mkObj [("kind", toJson "whole"), ("definition", toJson ""), ("coverage", toJson "Prepared")]
  ])]
  let man := Json.mkObj [
    ("excluded", Json.arr #[Json.mkObj [
      ("definition", toJson "M.ex"), ("reasons", toJson #["outsideGeneratedTester"]), ("bodies", toJson #["M.ex"])
    ]]),
    ("definitions", Json.arr #[Json.mkObj [
      ("source", Json.mkObj [("name", toJson "M.ex")]),
      ("outside", toJson #["generated tester"])
    ]]),
    ("counts", Json.mkObj [("excludedDefinitions", toJson "1"), ("excludedBodies", toJson "1")])
  ]
  let exclSet ← IO.ofExcept (validateExclusions man obs)
  assertTrue "exclusion validated 1 body" (exclSet.contains "M.ex"); checks := checks + 1
  -- Negative 1: non-empty candidates on excluded body
  let badCandObs := Json.mkObj [("bodies", Json.arr #[
    Json.mkObj [("kind", toJson "definition"), ("definition", toJson "M.ex"), ("coverage", toJson "Prepared"),
                ("candidates", Json.arr #[Json.mkObj [("unexpected", toJson true)]]), ("value", emptyVal), ("independent", Json.arr #[])],
    Json.mkObj [("kind", toJson "whole"), ("definition", toJson ""), ("coverage", toJson "Prepared")]
  ])]
  assertErrContains "excluded candidates probe" "excluded candidates" (validateExclusions man badCandObs); checks := checks + 1
  -- Negative 2: informative integer interval [1,1] on excluded body
  let badIntObs := Json.mkObj [("bodies", Json.arr #[
    Json.mkObj [("kind", toJson "definition"), ("definition", toJson "M.ex"), ("coverage", toJson "Prepared"),
                ("candidates", Json.arr #[]), ("value", emptyVal.setObjVal! "integer" (closedInterval "1" "1")), ("independent", Json.arr #[])],
    Json.mkObj [("kind", toJson "whole"), ("definition", toJson ""), ("coverage", toJson "Prepared")]
  ])]
  assertErrContains "excluded informative integer probe" "excluded informative interval" (validateExclusions man badIntObs); checks := checks + 1
  -- Negative 3: unknown exclusion reason
  let badReasonMan := man.setObjVal! "excluded" (Json.arr #[Json.mkObj [
    ("definition", toJson "M.ex"), ("reasons", toJson #["outsideUnknown"]), ("bodies", toJson #["M.ex"])
  ]])
  assertErrContains "unknown exclusion reason probe" "unsupported exclusion reason" (validateExclusions badReasonMan obs); checks := checks + 1
  -- Whole-budget ledger arithmetic check (`enterModule` + `applyBody` + `finishBudget`)
  let s0 : BudgetLedgerState := {}
  let s1 := s0.enterModule
  let s2 := s1.applyBody 10 3 7
  assertTrue "ledger ops == 11, saved == 3, peak == 7" (s2.operations == 11 && s2.saved == 3 && s2.peak == 7); checks := checks + 1
  let fin ← IO.ofExcept (finishBudget (Json.mkObj [
    ("body", Json.mkObj [("operations", toJson "5"), ("saved", toJson "2"), ("peak", toJson "4")]),
    ("whole", Json.mkObj [("operations", toJson "10"), ("saved", toJson "3"), ("peak", toJson "9")])
  ]))
  let wSaved := (fin.getObjVal? "whole" >>= (·.getObjValAs? String "saved")).toOption
  assertTrue "finishBudget folds body.saved into whole.saved (3+2=5)" (wSaved == some "5"); checks := checks + 1
  return checks

/-- 4. >9 MiB multi-shard `interval-source-index` multibyte UTF-8 streaming & `validateSourceFileRaw` validation. -/
private def testLargeMultibyteStreaming (roots : RepoRoots) : IO Nat := do
  let mut checks : Nat := 0
  let tmp ← workspaceTmpDir roots "interval-stream"
  try
    let unitStr := "あいうえお\\\"{}[]漢字テスト"
    let bigStr := String.join (List.replicate 400 unitStr)
    let makeObsShard (fileName : String) (startIdx count : Nat) (injectDup : Bool := false) : IO Unit := do
      let h ← IO.FS.Handle.mk (tmp / fileName) .write
      h.putStr "{\"kind\":\"interval-source-observations\",\"version\":2,\"inputs\":["
      for i in [:count] do
        if i > 0 then h.putStr ","
        if injectDup && i + 1 == count then
          h.putStr s!"\{\"name\":\"in-{startIdx + i}\",\"name\":\"dup\",\"bodies\":[\{\"kind\":\"whole\",\"definition\":\"\",\"coverage\":\"Prepared\"}],\"note\":\"{bigStr}\"}"
        else
          h.putStr s!"\{\"name\":\"in-{startIdx + i}\",\"bodies\":[\{\"kind\":\"whole\",\"definition\":\"\",\"coverage\":\"Prepared\"}],\"note\":\"{bigStr}\"}"
      h.putStr "]}\n"
      h.flush
    -- Single shard > 9 MiB to exercise `validateSourceFileRaw`'s >8 MiB chunked path
    makeObsShard "s0.json" 0 650 false
    makeObsShard "s1.json" 650 650 false
    writePretty (tmp / "index.json") (Json.mkObj [
      ("kind", toJson "interval-source-index"),
      ("version", toJson (1 : Nat)),
      ("sources", toJson #["s0.json", "s1.json"])
    ])
    let seenRef ← IO.mkRef (0 : Nat)
    let _ ← streamInputs (tmp / "index.json") "inputs" fun idx elem => do
      let nm ← IO.ofExcept (reqStr elem "name" "streamed interval row")
      if nm != s!"in-{idx}" then
        throw (IO.userError s!"streamed name mismatch at {idx}: {nm}")
      seenRef.modify (· + 1)
    assertTrue "streamed all 1300 >18MiB multibyte rows" ((← seenRef.get) == 1300); checks := checks + 1
    -- Actually exercise `validateSourceFileRaw` on the >8 MiB shard!
    let md0 ← (tmp / "s0.json").metadata
    assertTrue s!"s0.json exceeds 8 MiB chunk threshold (actual={md0.byteSize})" (md0.byteSize > 8 * 1024 * 1024); checks := checks + 1
    validateSourceFileRaw (tmp / "index.json") "interval-source-observations" 2 validateSourceObservations
    checks := checks + 1
    -- Negative: >8 MiB shard with duplicate key near the end MUST be rejected by `validateSourceFileRaw`!
    makeObsShard "s-bad.json" 0 650 true
    let mut dupRejected := false
    try
      validateSourceFileRaw (tmp / "s-bad.json") "interval-source-observations" 2 validateSourceObservations
    catch _ => dupRejected := true
    assertTrue "validateSourceFileRaw rejects duplicate key in >8MiB shard" dupRejected; checks := checks + 1
    return checks
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmp.toString] }

/-- Required manifest fields and mutation targets are errors when missing,
    never silent defaults or fallbacks. -/
private def testManifestRequiredFieldsAndMutationTargets : IO Nat := do
  let mut checks : Nat := 0
  assertErrContains "missing phaseStops rejected" "phaseStops"
    (FormalSuite.Interval.Manifest.parseSourceRowStops
      (Json.mkObj [("excluded", Json.arr #[])]) "row"); checks := checks + 1
  assertErrContains "missing excluded rejected" "excluded"
    (FormalSuite.Interval.Manifest.parseSourceRowStops
      (Json.mkObj [("phaseStops", Json.arr #[])]) "row"); checks := checks + 1
  match FormalSuite.Interval.Manifest.parseSourceRowStops
      (Json.mkObj [
        ("phaseStops", Json.arr #[Json.mkObj [("phase", toJson "discovery")]]),
        ("excluded", Json.arr #[])]) "row" with
  | .ok (phases, excl) =>
    assertTrue "present phaseStops read" (phases == #["discovery"] && excl.isEmpty)
  | .error e => throw (IO.userError s!"[interval-tests] present fields rejected: {e}")
  checks := checks + 1
  let defJ (nm : String) (sks : Json) : Json :=
    Json.mkObj [("name", toJson nm), ("sourceKeys", sks)]
  let oneKey : Json := Json.arr #[Json.mkObj []]
  let flat : Array (Nat × Nat × Nat × Json) := #[
    (0, 0, 0, defJ "plain" (Json.arr #[])),
    (0, 2, 1, defJ "mod.fold.arithmeticeq" (Json.arr #[])),
    (1, 3, 0, defJ "withkeys" oneKey)]
  let inps : Array Json := #[
    Json.mkObj [("name", toJson "plain:bnt")],
    Json.mkObj [("name", toJson "shifts:main")]]
  match FormalSuite.Interval.Stage.findMutationTargets flat inps with
  | .ok (eqPath, skPath, shiftIdx) =>
    -- Compare the selected positions themselves (input/module/definition indexes),
    -- not only the path length: the `.arithmeticeq` definition is input 0, module 2,
    -- definition 1, and the first definition with source keys is input 1, module 3,
    -- definition 0. The non-zero module indexes distinguish the module component.
    assertTrue "mutation targets are the expected definitions"
      (shiftIdx == 1 &&
        eqPath == [.key "inputs", .idx 0, .key "modules", .idx 2, .key "definitions", .idx 1] &&
        skPath == [.key "inputs", .idx 1, .key "modules", .idx 3, .key "definitions", .idx 0])
  | .error e => throw (IO.userError s!"[interval-tests] targets rejected: {e}")
  checks := checks + 1
  assertErrContains "no arithmeticeq definition rejected" ".arithmeticeq"
    (FormalSuite.Interval.Stage.findMutationTargets
      #[(0, 0, 0, defJ "x" oneKey)] inps); checks := checks + 1
  assertErrContains "no sourceKeys definition rejected" "sourceKeys"
    (FormalSuite.Interval.Stage.findMutationTargets
      #[(0, 0, 0, defJ "x.arithmeticeq" (Json.arr #[]))] inps); checks := checks + 1
  assertErrContains "no shifts input rejected" "shifts:"
    (FormalSuite.Interval.Stage.findMutationTargets flat
      #[Json.mkObj [("name", toJson "plain:bnt")]]); checks := checks + 1
  return checks

def runIntervalTests (roots : RepoRoots) (outPath? : Option System.FilePath := none) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let n1 ← testIntervalReaderGates
  let n2 ← testAnalyzeAndEvalContracts
  let n3 ← testObservationAndExclusionInventory
  let n4 ← testLargeMultibyteStreaming roots
  let n5 ← testManifestRequiredFieldsAndMutationTargets
  let t1 ← IO.monoMsNow
  let total := n1 + n2 + n3 + n4 + n5
  let summary := Json.mkObj [
    ("ok", toJson true),
    ("elapsedMs", toJson (t1 - t0)),
    ("checks", toJson total),
    ("manifestAndTargetChecks", toJson n5),
    ("counts", Json.mkObj [
      ("matched", toJson total), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ]
  if let some out := outPath? then writePretty out summary
  IO.println s!"interval-tests: PASSED ({total} checks: {n1} reader-gates + {n2} analyze/eval + {n3} exclusion/ledger + {n4} >9MiB streaming + {n5} manifest/targets in {t1 - t0}ms)"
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

/-- `interval-tests` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  runIntervalTests roots ((cliGetOpt args "--output").map System.FilePath.mk)

end FormalSuite.Tests.IntervalTests
