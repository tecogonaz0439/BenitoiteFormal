/-
Substantive Python-vs-Lean parity verification tool (`formalPlan parity-check`).

Supports all ported stages:
1. Coverage stages (`coverage-total`, `coverage-view-total`):
   Compares `passed`, `failureCategory` (from structured `childExitCode`, not substring hacks),
   `cases`, `matched`, `mismatched`, `fuelExhausted`, `boundaryCases`, `randomCases`, `kinds`,
   `mismatches` (10 normalized fields/row, duplicate-name rejected), and `boundaryResults`
   (10 normalized fields/row, duplicate-name rejected).
2. Build & Axiom stages (`lean-build`, `certificate-scan-axioms`, `record-projection-axioms`,
   `refinement-axioms`, `check-axioms`):
   Compares `passed`, `sorryFound`, sorted unique `seenAxioms`, `badAxioms`, `reportsCount`,
   `scanConstants`, and `buildJobsPositive` between `tamura`'s unmodified awk/gate checks and
   Lean's `FormalPlan.Checks.auditAxiomLog` / `lean-build`.
3. Retry-bundle stage (`standard-bundle-retry`):
   Compares per-case verdicts (`name`, `kind`, `outputLen`, `reason`) across all 5 cases
   between `tamura`'s unmodified `tests/standard_bundle_retry.py` and `formalPlan retry-bundle --self-test`.
4. Independent exchange stages (`width-independent`, `named-independent`, `extensible-independent`,
   `try-independent`, `batch2-independent`, `batch3-independent`, `batch4-independent`,
   `range-independent`):
   Runs `tamura`'s UNMODIFIED `tests/test_<name>_exchange.py` under an in-memory observer that
   captures EVERY `test_*` method's pass/fail AND EVERY real Lean executable invocation
   `(tool, exitCode, substantiveVerdict)`, and compares method-by-method and call-by-call against
   `formalSuite independent --stage <name>`.

Purely ceremonial Python fields (commit IDs, version tables, plan hashes, binary hashes, machine
names, timestamps, paths) are never compared. Any substantive divergence exits 1 naming `stage`,
`field`, and `rowName`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Repo.ImportClosure
import FormalCore.Sys.Fs
import FormalCore.Sys.Process
import FormalPlan.Cas
import FormalPlan.Catalog
import FormalPlan.Checks
import FormalPlan.Prepare

namespace FormalPlan.Parity
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Repo.ImportClosure
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalPlan.Cas
open FormalPlan.Catalog
open FormalPlan.Checks

structure ParityDiff where
  stage : String
  field : String
  rowName : Option String := none
  pythonValue : Json
  leanValue : Json
  deriving BEq, ToJson, FromJson

structure SubstantiveCoverage where
  stage : String
  passed : Bool
  failureCategory : String := "passed" -- "passed" | "emptyCases" | "fuelExhausted" | "mismatched" | "countMismatch" | "childExit" | "gateError"
  cases : Nat := 0
  matched : Nat := 0
  mismatched : Nat := 0
  fuelExhausted : Nat := 0
  boundaryCases : Nat := 0
  randomCases : Nat := 0
  kinds : Json := Json.mkObj []
  mismatches : Array Json := #[]
  boundaryResults : Array Json := #[]
  failureReason : Option String := none
  deriving BEq, ToJson, FromJson

structure InputOverrideRecord where
  option : String
  path : String
  sha256 : String
  deriving BEq, ToJson, FromJson

structure ParityReport where
  schemaVersion : Nat := 3
  stage : String
  equal : Bool
  outcomeStatus : String := "MATCHED"
  inputOverrides : Array InputOverrideRecord := #[]
  python : SubstantiveCoverage
  lean : SubstantiveCoverage
  differences : Array ParityDiff := #[]
  deriving BEq, ToJson, FromJson

structure SubstantiveAxiomBuild where
  stage : String
  passed : Bool
  sorryFound : Bool := false
  seenAxioms : Array String := #[]
  badAxioms : Array String := #[]
  errorCategories : Array String := #[]
  reportsCount : Nat := 0
  scanConstants : Option Nat := none
  buildJobsPositive : Option Bool := none
  deriving BEq, ToJson, FromJson

structure GenericParityReport where
  schemaVersion : Nat := 3
  stage : String
  stageKind : String
  equal : Bool
  bothFailedSameReason : Bool := false
  mutateLean : Option String := none
  inputOverrides : Array InputOverrideRecord := #[]
  outcomeStatus : String := "MATCHED"
  python : Json
  lean : Json
  differences : Array ParityDiff := #[]
  deriving BEq, ToJson, FromJson

/-- Classify coverage failure category from substantive counts and structured child exit code. -/
def classifyCoverageFailure (passed : Bool) (cases matched mismatched fuelExhausted : Nat)
    (childExitCode : Option Int := none) : String :=
  if passed then "passed"
  else if cases == 0 then "emptyCases"
  else if fuelExhausted > 0 then "fuelExhausted"
  else if mismatched > 0 then "mismatched"
  else if matched != cases then "countMismatch"
  else match childExitCode with
    | some c => if c != 0 then "childExit" else "gateError"
    | none => "gateError"

/--
Strictly normalize a `CaseReport` (or `{ "input": ..., "report": ... }` mismatch row) requiring ALL
10 substantive fields to be present (no silent `Json.null` fallback on missing keys).
-/
private def normalizeCaseVerdict (row : Json) (ctx : String) : Except String Json := do
  let rep := match row.getObjVal? "report" with
    | .ok r => r
    | .error _ => row
  let name ← reqStr rep "name" ctx
  if name.isEmpty then throw s!"{ctx}: empty case name"
  let classification ← reqStr rep "classification" ctx
  let expected ← reqField rep "expected" ctx
  let lean ← reqField rep "lean" ctx
  let expectedIrrefutable ← reqBool rep "expectedIrrefutable" ctx
  let leanIrrefutable ← reqBool rep "leanIrrefutable" ctx
  let expectedIrrefutableWitness ← reqField rep "expectedIrrefutableWitness" ctx
  let leanIrrefutableWitness ← reqField rep "leanIrrefutableWitness" ctx
  let extraUnreachable ← reqArr rep "extraUnreachable" ctx
  let changedCoveredBy ← reqArr rep "changedCoveredBy" ctx
  return Json.mkObj [
    ("name", toJson name),
    ("classification", toJson classification),
    ("expected", expected),
    ("lean", lean),
    ("expectedIrrefutable", toJson expectedIrrefutable),
    ("leanIrrefutable", toJson leanIrrefutable),
    ("expectedIrrefutableWitness", expectedIrrefutableWitness),
    ("leanIrrefutableWitness", leanIrrefutableWitness),
    ("extraUnreachable", Json.arr extraUnreachable),
    ("changedCoveredBy", Json.arr changedCoveredBy)
  ]

private def sortNormalizedRows (rows : Array Json) (ctx : String) : Except String (Array Json) := do
  let norm ← rows.mapM (normalizeCaseVerdict · ctx)
  return norm.qsort fun a b =>
    let na := (a.getObjValAs? String "name").toOption.getD ""
    let nb := (b.getObjValAs? String "name").toOption.getD ""
    if na != nb then na < nb else canonical a < canonical b

/--
Extract ONLY substantive comparison fields from a `coverageDiff` report JSON + gate status.
Strictly requires `cases`, `matched`, `mismatched`, `fuelExhausted`, `boundaryCases`, `randomCases`,
`kinds`, `mismatches`, and `boundaryResults`.
-/
def extractCoverageSubstantive (stage : String) (reportJson : Json) (gatePassed : Bool)
    (failureReason : Option String := none) (childExitCode : Option Int := none) :
    Except String SubstantiveCoverage := do
  let cases ← reqNat reportJson "cases" s!"{stage} report"
  let matched ← reqNat reportJson "matched" s!"{stage} report"
  let mismatched ← reqNat reportJson "mismatched" s!"{stage} report"
  let fuelExhausted ← reqNat reportJson "fuelExhausted" s!"{stage} report"
  let boundaryCases ← reqNat reportJson "boundaryCases" s!"{stage} report"
  let randomCases ← reqNat reportJson "randomCases" s!"{stage} report"
  let kinds ← reqField reportJson "kinds" s!"{stage} report"
  let rawMismatches ← reqArr reportJson "mismatches" s!"{stage} report"
  let rawBoundary ← reqArr reportJson "boundaryResults" s!"{stage} report"
  let normMismatches ← sortNormalizedRows rawMismatches s!"{stage}.mismatches"
  let normBoundary ← sortNormalizedRows rawBoundary s!"{stage}.boundaryResults"
  let cat := classifyCoverageFailure gatePassed cases matched mismatched fuelExhausted childExitCode
  return {
    stage := stage
    passed := gatePassed
    failureCategory := cat
    cases := cases
    matched := matched
    mismatched := mismatched
    fuelExhausted := fuelExhausted
    boundaryCases := boundaryCases
    randomCases := randomCases
    kinds := kinds
    mismatches := normMismatches
    boundaryResults := normBoundary
    failureReason := if gatePassed then none else failureReason
  }

/--
Compare two normalized row arrays keyed by `name`.
Strictly rejects duplicate `name` rows on either side instead of silently overwriting.
-/
private def compareRowArrays (stage field : String) (pyRows leanRows : Array Json) :
    Except String (Array ParityDiff) := do
  let mut pyMap : Std.HashMap String Json := {}
  let mut allKeys : Array String := #[]
  let mut seen : Std.HashMap String Unit := {}
  for r in pyRows do
    let nm ← reqStr r "name" s!"{stage}.{field}[python]"
    if pyMap.contains nm then
      throw s!"parity-check [{stage}] duplicate row name '{nm}' in python.{field}"
    pyMap := pyMap.insert nm r
    if !seen.contains nm then seen := seen.insert nm (); allKeys := allKeys.push nm
  let mut leanMap : Std.HashMap String Json := {}
  for r in leanRows do
    let nm ← reqStr r "name" s!"{stage}.{field}[lean]"
    if leanMap.contains nm then
      throw s!"parity-check [{stage}] duplicate row name '{nm}' in lean.{field}"
    leanMap := leanMap.insert nm r
    if !seen.contains nm then seen := seen.insert nm (); allKeys := allKeys.push nm
  let sortedKeys := allKeys.qsort (· < ·)
  let mut diffs : Array ParityDiff := #[]
  for k in sortedKeys do
    match pyMap[k]?, leanMap[k]? with
    | some pv, some lv =>
      if canonical pv != canonical lv then
        diffs := diffs.push { stage := stage, field := field, rowName := some k, pythonValue := pv, leanValue := lv }
    | some pv, none =>
      diffs := diffs.push { stage := stage, field := field, rowName := some k, pythonValue := pv, leanValue := Json.null }
    | none, some lv =>
      diffs := diffs.push { stage := stage, field := field, rowName := some k, pythonValue := Json.null, leanValue := lv }
    | none, none => pure ()
  return diffs

/-- Compare two `SubstantiveCoverage` summaries field-by-field and row-by-row. -/
def compareCoverageSubstantive (py lean : SubstantiveCoverage) : Except String ParityReport := do
  let st := py.stage
  let mut diffs : Array ParityDiff := #[]
  if py.passed != lean.passed then
    diffs := diffs.push { stage := st, field := "passed", pythonValue := toJson py.passed, leanValue := toJson lean.passed }
  if py.failureCategory != lean.failureCategory then
    diffs := diffs.push { stage := st, field := "failureCategory", pythonValue := toJson py.failureCategory, leanValue := toJson lean.failureCategory }
  if py.cases != lean.cases then
    diffs := diffs.push { stage := st, field := "cases", pythonValue := toJson py.cases, leanValue := toJson lean.cases }
  if py.matched != lean.matched then
    diffs := diffs.push { stage := st, field := "matched", pythonValue := toJson py.matched, leanValue := toJson lean.matched }
  if py.mismatched != lean.mismatched then
    diffs := diffs.push { stage := st, field := "mismatched", pythonValue := toJson py.mismatched, leanValue := toJson lean.mismatched }
  if py.fuelExhausted != lean.fuelExhausted then
    diffs := diffs.push { stage := st, field := "fuelExhausted", pythonValue := toJson py.fuelExhausted, leanValue := toJson lean.fuelExhausted }
  if py.boundaryCases != lean.boundaryCases then
    diffs := diffs.push { stage := st, field := "boundaryCases", pythonValue := toJson py.boundaryCases, leanValue := toJson lean.boundaryCases }
  if py.randomCases != lean.randomCases then
    diffs := diffs.push { stage := st, field := "randomCases", pythonValue := toJson py.randomCases, leanValue := toJson lean.randomCases }
  if canonical py.kinds != canonical lean.kinds then
    diffs := diffs.push { stage := st, field := "kinds", pythonValue := py.kinds, leanValue := lean.kinds }
  let mmDiffs ← compareRowArrays st "mismatches" py.mismatches lean.mismatches
  let bDiffs ← compareRowArrays st "boundaryResults" py.boundaryResults lean.boundaryResults
  diffs := diffs ++ mmDiffs ++ bDiffs
  return {
    schemaVersion := 3
    stage := st
    equal := diffs.isEmpty
    python := py
    lean := lean
    differences := diffs
  }

/-- Compare two `SubstantiveAxiomBuild` summaries field-by-field. -/
def compareAxiomBuildSubstantive (py lean : SubstantiveAxiomBuild) : GenericParityReport := Id.run do
  let st := py.stage
  let mut diffs : Array ParityDiff := #[]
  if py.passed != lean.passed then
    diffs := diffs.push { stage := st, field := "passed", pythonValue := toJson py.passed, leanValue := toJson lean.passed }
  if py.sorryFound != lean.sorryFound then
    diffs := diffs.push { stage := st, field := "sorryFound", pythonValue := toJson py.sorryFound, leanValue := toJson lean.sorryFound }
  let pyAx := py.seenAxioms.qsort (· < ·)
  let leanAx := lean.seenAxioms.qsort (· < ·)
  if pyAx != leanAx then
    diffs := diffs.push { stage := st, field := "seenAxioms", pythonValue := toJson pyAx, leanValue := toJson leanAx }
  let pyBad := py.badAxioms.qsort (· < ·)
  let leanBad := lean.badAxioms.qsort (· < ·)
  if pyBad != leanBad then
    diffs := diffs.push { stage := st, field := "badAxioms", pythonValue := toJson pyBad, leanValue := toJson leanBad }
  let pyErrs := (py.errorCategories.toList.eraseDups.toArray).qsort (· < ·)
  let leanErrs := (lean.errorCategories.toList.eraseDups.toArray).qsort (· < ·)
  if pyErrs != leanErrs then
    diffs := diffs.push { stage := st, field := "errorCategories", pythonValue := toJson pyErrs, leanValue := toJson leanErrs }
  if py.reportsCount != lean.reportsCount then
    diffs := diffs.push { stage := st, field := "reportsCount", pythonValue := toJson py.reportsCount, leanValue := toJson lean.reportsCount }
  if py.scanConstants != lean.scanConstants then
    diffs := diffs.push { stage := st, field := "scanConstants", pythonValue := toJson py.scanConstants, leanValue := toJson lean.scanConstants }
  if py.buildJobsPositive != lean.buildJobsPositive then
    diffs := diffs.push { stage := st, field := "buildJobsPositive", pythonValue := toJson py.buildJobsPositive, leanValue := toJson lean.buildJobsPositive }
  return {
    stage := st, stageKind := "axiom-or-build", equal := diffs.isEmpty,
    python := toJson py, lean := toJson lean, differences := diffs
  }

/--
Compare two retry-bundle verdict JSON objects (`{ "ok": Bool, "cases": [ { "name", "kind", "outputLen", "reason" } ] }`).
-/
def compareRetrySubstantive (stage : String) (pyJson leanJson : Json) : Except String GenericParityReport := do
  let pyOk ← reqBool pyJson "ok" s!"{stage}[python]"
  let leanOk ← reqBool leanJson "ok" s!"{stage}[lean]"
  let pyCases ← reqArr pyJson "cases" s!"{stage}[python]"
  let leanCases ← reqArr leanJson "cases" s!"{stage}[lean]"
  let mut diffs : Array ParityDiff := #[]
  if pyOk != leanOk then
    diffs := diffs.push { stage := stage, field := "ok", pythonValue := toJson pyOk, leanValue := toJson leanOk }
  let caseDiffs ← compareRowArrays stage "cases" pyCases leanCases
  diffs := diffs ++ caseDiffs
  return {
    stage := stage, stageKind := "retry-bundle", equal := diffs.isEmpty,
    python := pyJson, lean := leanJson, differences := diffs
  }

/--
Compare two independent-exchange verdict JSON objects:
`{ "stage": ..., "passed": Bool, "methods": [ { "name", "passed", "calls": [ { "tool", "exitCode", "verdict" } ] } ] }`.
Rejects duplicate method names, missing/extra methods, flipped pass/fail, and ANY differing
binary call `(tool, exitCode, verdict)` within any method.
-/
def compareIndependentSubstantive (stage : String) (pyJson leanJson : Json) : Except String GenericParityReport := do
  let pyOk ← reqBool pyJson "passed" s!"{stage}[python]"
  let leanOk ← reqBool leanJson "passed" s!"{stage}[lean]"
  let pyMethods ← reqArr pyJson "methods" s!"{stage}[python]"
  let leanMethods ← reqArr leanJson "methods" s!"{stage}[lean]"
  let normMethod (m : Json) (side : String) : Except String Json := do
    let nm ← reqStr m "name" s!"{stage}.methods[{side}]"
    let ok ← reqBool m "passed" s!"{stage}.methods[{side}].{nm}"
    let cs ← reqArr m "calls" s!"{stage}.methods[{side}].{nm}"
    let normCs ← cs.mapM fun c => do
      let t ← reqStr c "tool" s!"{stage}.{nm}.calls"
      let ec ← reqField c "exitCode" s!"{stage}.{nm}.calls"
      let v ← reqStr c "verdict" s!"{stage}.{nm}.calls"
      let digs ← reqArr c "inputDigests" s!"{stage}.{nm}.calls"
      let errS ← reqStr c "stderrSummary" s!"{stage}.{nm}.calls"
      return Json.mkObj [
        ("tool", toJson t), ("exitCode", ec), ("verdict", toJson v),
        ("inputDigests", Json.arr digs), ("stderrSummary", toJson errS)
      ]
    return Json.mkObj [("name", toJson nm), ("passed", toJson ok), ("calls", Json.arr normCs)]
  let pyNorm ← pyMethods.mapM (normMethod · "python")
  let leanNorm ← leanMethods.mapM (normMethod · "lean")
  let mut diffs : Array ParityDiff := #[]
  if pyOk != leanOk then
    diffs := diffs.push { stage := stage, field := "passed", pythonValue := toJson pyOk, leanValue := toJson leanOk }
  let mDiffs ← compareRowArrays stage "methods" pyNorm leanNorm
  diffs := diffs ++ mDiffs
  return {
    stage := stage, stageKind := "independent-exchange", equal := diffs.isEmpty,
    python := Json.mkObj [("passed", toJson pyOk), ("methods", Json.arr pyNorm)],
    lean := Json.mkObj [("passed", toJson leanOk), ("methods", Json.arr leanNorm)],
    differences := diffs
  }

/-- Map coverage stages to `(corpusFileName, reportFileName)`. -/
private def coverageStageFiles (stage : String) : Option (String × String) :=
  match stage with
  | "coverage-total" => some ("named-all-corpus.json", "report.json")
  | "coverage-view-total" => some ("future-corpus.json", "future-report.json")
  | _ => none

private def independentStageScript (stage : String) : Option String :=
  match stage with
  | "width-independent" => some "tests/test_width_exchange.py"
  | "named-independent" => some "tests/test_named_exchange.py"
  | "extensible-independent" => some "tests/test_extensible_exchange.py"
  | "try-independent" => some "tests/test_try_exchange.py"
  | "batch2-independent" => some "tests/test_batch2_exchange.py"
  | "batch3-independent" => some "tests/test_batch3_exchange.py"
  | "batch4-independent" => some "tests/test_batch4_exchange.py"
  | "range-independent" => some "tests/test_range_exchange.py"
  | _ => none

private def axiomStageConfig (stage : String) : Option (String × Bool) :=
  match stage with
  | "certificate-scan-axioms" => some ("tests/CertificateScan.lean", true)
  | "record-projection-axioms" => some ("tests/RecordProjection.lean", true)
  | "refinement-axioms" => some ("tests/refinement_type_audit.lean", false)
  | "check-axioms" => some ("tests/refinement_type_audit.lean", false)
  | _ => none

private def locateCorpus (bundleDir : System.FilePath) (corpusFileName : String) : IO System.FilePath := do
  let candidates : List System.FilePath := [
    bundleDir / "coverage-source" / corpusFileName,
    bundleDir / "coverage" / corpusFileName,
    bundleDir / corpusFileName
  ]
  for c in candidates do
    if (← c.pathExists) then return c
  throw (IO.userError s!"parity-check: corpus file '{corpusFileName}' not found under {bundleDir} (checked coverage-source/, coverage/, root)")

private def runPythonCoverageStage (roots : RepoRoots) (stage : String)
    (corpusPath : System.FilePath) (corpusFileName reportFileName : String)
    (pyDir : System.FilePath) : IO (Option Json × Bool × Option String × Option Int) := do
  let covDir := pyDir / "data" / "coverage"
  IO.FS.createDirAll covDir
  copyFile corpusPath (covDir / corpusFileName)
  let pyScript :=
    "import json, subprocess, sys\n" ++
    "from pathlib import Path\n" ++
    "formal = Path(sys.argv[1])\n" ++
    "processor = Path(sys.argv[2])\n" ++
    "stage = sys.argv[3]\n" ++
    "py_dir = Path(sys.argv[4])\n" ++
    "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
    "import repo_roots, formal_plan as fp\n" ++
    "roots = repo_roots.RepositoryRoots(formal=formal, processor=processor)\n" ++
    "cmds = [c for c in fp._stage_commands() if c.stage == stage]\n" ++
    "if len(cmds) != 1:\n" ++
    "  raise RuntimeError(f'expected 1 python command for {stage}, found {len(cmds)}')\n" ++
    "argv, cwd, env = fp._stage_launch(cmds[0], py_dir / 'data', roots)\n" ++
    "proc = subprocess.run(argv, cwd=str(cwd), env=env, text=True, capture_output=True)\n" ++
    "log_rel = 'child.log'\n" ++
    "(py_dir / log_rel).write_text((proc.stdout or '') + (proc.stderr or ''), encoding='utf-8')\n" ++
    "child = {'stage': stage, 'command': argv, 'artifact': {'path': log_rel}, 'exit': {'code': proc.returncode}}\n" ++
    "gate_ok = False\n" ++
    "gate_err = None\n" ++
    "try:\n" ++
    "  fp._check_gate(stage, py_dir, child)\n" ++
    "  gate_ok = (proc.returncode == 0)\n" ++
    "  if not gate_ok:\n" ++
    "    gate_err = f'child exited {proc.returncode}'\n" ++
    "except Exception as exc:\n" ++
    "  gate_ok = False\n" ++
    "  gate_err = str(exc)\n" ++
    "print(json.dumps({'exitCode': proc.returncode, 'gateOk': gate_ok, 'gateErr': gate_err}))\n"
  let res ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyScript, roots.formal.toString, roots.processor.toString, stage, pyDir.toString]
    cwd := some roots.formal
    env := #[
      ("BENITOITE_REPO", some roots.processor.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
    ]
  }
  if res.exitCode != 0 then
    throw (IO.userError s!"parity-check: Python runner failed (exit {res.exitCode}): {res.stderr}")
  let metaJ ← IO.ofExcept (parseStrict res.stdout)
  let gateOk ← IO.ofExcept (reqBool metaJ "gateOk" "python parity meta")
  let childExit : Int := (metaJ.getObjValAs? Int "exitCode").toOption.getD 0
  let gateErr := match metaJ.getObjVal? "gateErr" with
    | .ok (.str s) => some s
    | _ => none
  let repPath := covDir / reportFileName
  if (← repPath.pathExists) then
    let repJson ← readFileStrict repPath
    return (some repJson, gateOk, gateErr, some childExit)
  else if gateOk then
    throw (IO.userError s!"parity-check: Python stage '{stage}' passed without producing {repPath}")
  else
    return (none, false, gateErr, some childExit)

private def runLeanCoverageStage (roots : RepoRoots) (suiteExe : System.FilePath) (stage : String)
    (corpusPath : System.FilePath) (reportFileName : String)
    (leanDir : System.FilePath) : IO (Option Json × Bool × Option String × Option Int) := do
  IO.FS.createDirAll leanDir
  let repPath := leanDir / reportFileName
  let countsPath := leanDir / "counts.json"
  let res ← runSimple {
    cmd := suiteExe.toString
    args := #["coverage-check", "--corpus", corpusPath.toString,
              "--report", repPath.toString, "--counts", countsPath.toString]
    cwd := some roots.formal
    env := #[
      ("BENITOITE_REPO", some roots.processor.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
    ]
  }
  let passed := res.exitCode == 0
  let reason := if passed then none else some (if res.stderr.trimAscii.toString.isEmpty then res.stdout.trimAscii.toString else res.stderr.trimAscii.toString)
  if (← repPath.pathExists) then
    let repJson ← readFileStrict repPath
    return (some repJson, passed, reason, some res.exitCode)
  else if passed then
    throw (IO.userError s!"parity-check: Lean stage '{stage}' exited 0 without producing {repPath}")
  else
    return (none, false, reason, some res.exitCode)

private def hasMissingMarker (j : Json) : Bool :=
  (j.compress.splitOn "<MISSING>").length > 1

/-- Hash an overridden input file or directory (sorted relative path + file SHA-256) so every
    input substitution is recorded with path and SHA-256 in `parity-report.json`. -/
def recordInputOverride (option : String) (p : System.FilePath) : IO InputOverrideRecord := do
  let absP ← toAbsPath p
  if !(← absP.pathExists) then
    throw (IO.userError s!"parity-check: overridden input ({option}) not found: {absP}")
  let sha ←
    if (← absP.isDir) then
      let rels ← walkRegularFiles absP
      let mut lines : Array String := Array.mkEmpty rels.size
      for r in rels do
        let (_, fsha) ← hashFile (absP / r)
        lines := lines.push s!"{r}:{fsha}"
      pure (hashString (String.intercalate "\n" lines.toList))
    else
      let (_, fsha) ← hashFile absP
      pure fsha
  return { option := option, path := absP.toString, sha256 := sha }

private def reportParityOutcome (outDir : System.FilePath) (report : ParityReport)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let finalOverrides := if inputOverrides.isEmpty then report.inputOverrides else inputOverrides
  let statusStr : String :=
    if !report.equal then "DIVERGENCE"
    else if !report.python.passed || !report.lean.passed then "BOTH_FAILED"
    else if !finalOverrides.isEmpty then "INPUT_OVERRIDE_MATCHED"
    else "MATCHED"
  let finalRep : ParityReport := { report with inputOverrides := finalOverrides, outcomeStatus := statusStr }
  writePretty (outDir / "parity-report.json") (toJson finalRep)
  if !report.equal then
    let stderr ← IO.getStderr
    stderr.putStrLn s!"parity-check [{report.stage}]: DIVERGENCE DETECTED ({report.differences.size} differences):"
    for d in report.differences do
      let rowTag := match d.rowName with | some r => s!" row={r}" | none => ""
      stderr.putStrLn s!" - stage={d.stage} field={d.field}{rowTag}: python={d.pythonValue.compress} vs lean={d.leanValue.compress}"
    return 1
  if !report.python.passed || !report.lean.passed then
    let stderr ← IO.getStderr
    stderr.putStrLn s!"parity-check [{report.stage}]: BOTH_FAILED (passed={report.python.passed}/{report.lean.passed}, category={report.lean.failureCategory})"
    return 1
  if !finalOverrides.isEmpty then
    let stderr ← IO.getStderr
    stderr.putStrLn s!"parity-check [{report.stage}]: INPUT_OVERRIDE_MATCHED (non-zero exit because {finalOverrides.size} input override(s) were supplied)"
    return 1
  IO.println s!"parity-check [{report.stage}]: MATCHED (passed={report.lean.passed}, category={report.lean.failureCategory}, cases={report.lean.cases}, matched={report.lean.matched}, mismatched={report.lean.mismatched}, fuelExhausted={report.lean.fuelExhausted}, boundary={report.lean.boundaryCases}, random={report.lean.randomCases})"
  return 0

def reportGenericOutcome (outDir : System.FilePath) (report : GenericParityReport)
    (summary : String) (mutateLean? : Option String := none)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let extractSidePassed (side : Json) (lbl : String) : IO Bool := do
    match side.getObjValAs? Bool "passed" with
    | .ok b => pure b
    | .error _ =>
      match side.getObjValAs? Bool "ok" with
      | .ok b => pure b
      | .error _ =>
        throw (IO.userError s!"parity-check [{report.stage}]: {lbl} report missing required boolean 'passed' or 'ok'")
  let pyPassed ← extractSidePassed report.python "python"
  let leanPassed ← extractSidePassed report.lean "lean"
  let missing := hasMissingMarker report.python || hasMissingMarker report.lean
  let finalOverrides := if inputOverrides.isEmpty then report.inputOverrides else inputOverrides
  let mutTag := match mutateLean? with | some m => s!" [mutate-lean={m}]" | none => ""
  let statusStr : String :=
    if mutateLean?.isSome then
      if report.equal then "MUTATION_NOT_DETECTED" else "DIVERGENCE"
    else if !report.equal then "DIVERGENCE"
    else if missing then "MISSING_REPORT"
    else if !pyPassed || !leanPassed then
      if !pyPassed && !leanPassed && report.bothFailedSameReason then "BOTH_FAILED_SAME_REASON"
      else "FAILED"
    else if !finalOverrides.isEmpty then "INPUT_OVERRIDE_MATCHED"
    else "MATCHED"
  let finalRep : GenericParityReport := {
    report with
    mutateLean := mutateLean?
    inputOverrides := finalOverrides
    outcomeStatus := statusStr
  }
  writePretty (outDir / "parity-report.json") (toJson finalRep)
  let stderr ← IO.getStderr
  if mutateLean?.isSome then
    if report.equal then
      stderr.putStrLn s!"parity-check [{report.stage}]: MUTATION NOT DETECTED ({summary}){mutTag}"
    else
      stderr.putStrLn s!"parity-check [{report.stage}]: DIVERGENCE DETECTED ({report.differences.size} differences){mutTag}:"
      for d in report.differences do
        let rowTag := match d.rowName with | some r => s!" row={r}" | none => ""
        stderr.putStrLn s!" - stage={d.stage} field={d.field}{rowTag}: python={d.pythonValue.compress} vs lean={d.leanValue.compress}"
    return 1
  if !report.equal then
    stderr.putStrLn s!"parity-check [{report.stage}]: DIVERGENCE DETECTED ({report.differences.size} differences):"
    for d in report.differences do
      let rowTag := match d.rowName with | some r => s!" row={r}" | none => ""
      stderr.putStrLn s!" - stage={d.stage} field={d.field}{rowTag}: python={d.pythonValue.compress} vs lean={d.leanValue.compress}"
    return 1
  if missing then
    stderr.putStrLn s!"parity-check [{report.stage}]: MISSING REPORT ({summary})"
    return 1
  if !pyPassed || !leanPassed then
    if !pyPassed && !leanPassed && report.bothFailedSameReason then
      IO.println s!"parity-check [{report.stage}]: BOTH_FAILED_SAME_REASON ({summary})"
    else
      stderr.putStrLn s!"parity-check [{report.stage}]: FAILED (pyPassed={pyPassed}, leanPassed={leanPassed}; {summary})"
    return 1
  if !finalOverrides.isEmpty then
    stderr.putStrLn s!"parity-check [{report.stage}]: INPUT_OVERRIDE_MATCHED ({summary}; {finalOverrides.size} override(s))"
    return 1
  IO.println s!"parity-check [{report.stage}]: MATCHED ({summary})"
  return 0

/-- Apply a strict post-run mutation to Lean's output directory for real-path negative
    parity testing. `json-set` and `json-del` require the target key/index to ALREADY exist;
    `json-add` requires the target key NOT to exist; `delete-file` requires the file to exist. -/
def applyLeanMutation (baseDir : System.FilePath) (mutateLean? : Option String) : IO Unit := do
  let some spec := mutateLean? | return ()
  let pyScript :=
    "import json, sys\nfrom pathlib import Path\n" ++
    "root = Path(sys.argv[1]); spec = sys.argv[2]\n" ++
    "def resolve_parent(data, parts):\n" ++
    "  cur = data\n" ++
    "  for part in parts[:-1]:\n" ++
    "    if isinstance(cur, list) and part.isdigit():\n" ++
    "      idx = int(part)\n" ++
    "      if idx < 0 or idx >= len(cur): raise IndexError(f'index out of range: {part}')\n" ++
    "      cur = cur[idx]\n" ++
    "    elif isinstance(cur, dict):\n" ++
    "      if part not in cur: raise KeyError(f'missing intermediate key: {part}')\n" ++
    "      cur = cur[part]\n" ++
    "    else:\n" ++
    "      raise TypeError(f'cannot traverse into {type(cur).__name__} at {part}')\n" ++
    "  return cur\n" ++
    "if spec.startswith('json-set:'):\n" ++
    "  rel, rhs = spec[len('json-set:'):].split(':', 1)\n" ++
    "  path_expr, val_s = rhs.split('=', 1)\n" ++
    "  p = root / rel\n" ++
    "  if not p.is_file(): raise FileNotFoundError(f'missing target file: {rel}')\n" ++
    "  data = json.loads(p.read_bytes())\n" ++
    "  parts = path_expr.split('.')\n" ++
    "  cur = resolve_parent(data, parts)\n" ++
    "  last = parts[-1]\n" ++
    "  if isinstance(cur, list) and last.isdigit():\n" ++
    "    idx = int(last)\n" ++
    "    if idx < 0 or idx >= len(cur): raise IndexError(f'json-set index out of range: {path_expr}')\n" ++
    "    cur[idx] = json.loads(val_s)\n" ++
    "  elif isinstance(cur, dict):\n" ++
    "    if last not in cur: raise KeyError(f'json-set target key does not exist: {path_expr}')\n" ++
    "    cur[last] = json.loads(val_s)\n" ++
    "  else:\n" ++
    "    raise TypeError(f'json-set cannot index {type(cur).__name__} at {path_expr}')\n" ++
    "  p.write_text(json.dumps(data, indent=2) + '\\n', encoding='utf-8')\n" ++
    "elif spec.startswith('json-add:'):\n" ++
    "  rel, rhs = spec[len('json-add:'):].split(':', 1)\n" ++
    "  path_expr, val_s = rhs.split('=', 1)\n" ++
    "  p = root / rel\n" ++
    "  if not p.is_file(): raise FileNotFoundError(f'missing target file: {rel}')\n" ++
    "  data = json.loads(p.read_bytes())\n" ++
    "  parts = path_expr.split('.')\n" ++
    "  cur = resolve_parent(data, parts)\n" ++
    "  last = parts[-1]\n" ++
    "  if not isinstance(cur, dict): raise TypeError(f'json-add requires dict parent at {path_expr}')\n" ++
    "  if last in cur: raise KeyError(f'json-add target key already exists: {path_expr}')\n" ++
    "  cur[last] = json.loads(val_s)\n" ++
    "  p.write_text(json.dumps(data, indent=2) + '\\n', encoding='utf-8')\n" ++
    "elif spec.startswith('json-del:'):\n" ++
    "  rel, path_expr = spec[len('json-del:'):].split(':', 1)\n" ++
    "  p = root / rel\n" ++
    "  if not p.is_file(): raise FileNotFoundError(f'missing target file: {rel}')\n" ++
    "  data = json.loads(p.read_bytes())\n" ++
    "  parts = path_expr.split('.')\n" ++
    "  cur = resolve_parent(data, parts)\n" ++
    "  last = parts[-1]\n" ++
    "  if isinstance(cur, list) and last.isdigit():\n" ++
    "    idx = int(last)\n" ++
    "    if idx < 0 or idx >= len(cur): raise IndexError(f'json-del index out of range: {path_expr}')\n" ++
    "    cur.pop(idx)\n" ++
    "  elif isinstance(cur, dict):\n" ++
    "    if last not in cur: raise KeyError(f'json-del target key does not exist: {path_expr}')\n" ++
    "    del cur[last]\n" ++
    "  else:\n" ++
    "    raise TypeError(f'json-del cannot index {type(cur).__name__} at {path_expr}')\n" ++
    "  p.write_text(json.dumps(data, indent=2) + '\\n', encoding='utf-8')\n" ++
    "elif spec.startswith('delete-file:'):\n" ++
    "  rel = spec[len('delete-file:'):]\n" ++
    "  p = root / rel\n" ++
    "  if not p.exists(): raise FileNotFoundError(f'delete-file target does not exist: {rel}')\n" ++
    "  p.unlink()\n" ++
    "else:\n" ++
    "  raise ValueError(f'unsupported --mutate-lean spec: {spec}')\n"
  let r ← runSimple { cmd := "python3", args := #["-B", "-c", pyScript, baseDir.toString, spec] }
  if r.exitCode != 0 then
    throw (IO.userError s!"parity-check --mutate-lean failed ({spec}): {r.stderr}")

private def verifyParityBinaries (roots : RepoRoots) (suiteExe : System.FilePath)
    (bins : List LeanBinRef) (storeOpt? : Option System.FilePath) : IO Unit := do
  if bins.isEmpty then return ()
  match storeOpt? with
  | some store =>
    let absStore ← toAbsPath store
    let host ← detectHost
    for b in bins do
      let (dig, _) ← leanSourceClosure roots.formal b.rootModules
      let binPath :=
        if b.toolName == "formalSuite" then suiteExe
        else roots.formal / ".lake" / "build" / "bin" / b.toolName
      verifyLocalBuild absStore host s!"lean:{b.toolName}" dig binPath
  | none =>
    let lakeCmd := (← IO.getEnv "BENITOITE_LAKE_CMD").getD "lake"
    let lakeExtra := match (← IO.getEnv "BENITOITE_LAKE_ARGS") with
      | some s => (s.splitOn " ").filter (fun x => !x.isEmpty) |>.toArray
      | none => #[]
    let targets := bins.map (·.toolName) |>.toArray
    let tail := #["build", "--no-build"] ++ targets
    let args := if lakeCmd != "lake" then lakeExtra ++ #["-d", roots.formal.toString] ++ tail else tail
    let r ← runSimple { cmd := lakeCmd, args := args, cwd := some roots.formal }
    if r.exitCode != 0 then
      throw (IO.userError s!"parity-check rejected stale Lean binaries ({targets.toList}): 'lake build --no-build' exited {r.exitCode}:\n{r.stdout}\n{r.stderr}")

private def extractMaybeReport (stage : String) (rep? : Option Json) (passed : Bool)
    (err? : Option String) (exitCode : Option Int := none) : Except String SubstantiveCoverage :=
  match rep? with
  | some j => extractCoverageSubstantive stage j passed err? exitCode
  | none =>
    if passed then throw s!"{stage}: passed without report JSON"
    else
      .ok {
        stage := stage
        passed := false
        failureCategory := classifyCoverageFailure false 0 0 0 0 exitCode
        failureReason := err?
      }

private def lakeCmdAndArgs (roots : RepoRoots) (tail : Array String) : IO (String × Array String) := do
  let lakeCmd := (← IO.getEnv "BENITOITE_LAKE_CMD").getD "lake"
  let lakeExtra := match (← IO.getEnv "BENITOITE_LAKE_ARGS") with
    | some s => (s.splitOn " ").filter (fun x => !x.isEmpty) |>.toArray
    | none => #[]
  let args := if lakeCmd != "lake" then lakeExtra ++ #["-d", roots.formal.toString] ++ tail else tail
  return (lakeCmd, args)

private def classifyAwkStderrCategories (stderrText : String) : Array String := Id.run do
  let mut cats : Array String := #[]
  for raw in stderrText.splitOn "\n" do
    let l := raw.trimAscii.toString
    if l.isEmpty then continue
    let has (sub : String) := (l.splitOn sub).length > 1
    if has "declaration uses sorry" then cats := cats.push "sorry"
    else if has "unexpected axiom " then cats := cats.push "disallowed_axiom"
    else if has "malformed Benitoite axiom scan summary" then cats := cats.push "malformed_scan"
    else if has "duplicate Benitoite axiom scan summary" then cats := cats.push "duplicate_scan"
    else if has "unterminated axiom list" then cats := cats.push "unterminated_list"
    else if has "no axiom reports" then cats := cats.push "no_reports"
    else if has "missing Benitoite axiom scan summary" then cats := cats.push "missing_scan"
    else cats := cats.push s!"other:{l}"
  return (cats.toList.eraseDups.toArray).qsort (· < ·)

private def classifyLeanAxiomErrorCategories (errors : Array String) : Array String := Id.run do
  let mut cats : Array String := #[]
  for l in errors do
    let has (sub : String) := (l.splitOn sub).length > 1
    if has "declaration uses 'sorry'" then cats := cats.push "sorry"
    else if has "disallowed axioms:" then cats := cats.push "disallowed_axiom"
    else if has "malformed" || has "0 constants" || has "unterminated axiom list in scan" then cats := cats.push "malformed_scan"
    else if has "duplicate Benitoite axiom scan" then cats := cats.push "duplicate_scan"
    else if has "unterminated axiom dependency list" then cats := cats.push "unterminated_list"
    else if has "no #print axioms report found" then cats := cats.push "no_reports"
    else if has "missing Benitoite axiom scan summary" then cats := cats.push "missing_scan"
    else cats := cats.push s!"other:{l}"
  return (cats.toList.eraseDups.toArray).qsort (· < ·)

/--
Run Python (`formal_plan._check_gate` + `formal_axioms.awk` rejection categories) vs Lean's ACTUAL
stage command (`formalPlan check-axioms [--local-audit] (--run-audit <file> | --file <log>) --output <json>`).
Never writes outside `outDir`.
-/
def runAxiomLogParity (roots : RepoRoots) (planExe : System.FilePath) (stage : String)
    (localAudit : Bool) (logText? : Option String) (auditFile? : Option String)
    (outDir : System.FilePath) (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let logFile := absOut / "audit.log"
  let leanOut := absOut / "lean-axioms.json"
  -- Lean side: invoke ACTUAL `formalPlan check-axioms [--local-audit] (--run-audit <file> | --file <log>) --output <leanOut>`
  let mut leanArgs : Array String := #["check-axioms"]
  if localAudit then leanArgs := leanArgs.push "--local-audit"
  match logText?, auditFile? with
  | some txt, _ =>
    IO.FS.writeFile logFile txt
    leanArgs := leanArgs ++ #["--file", logFile.toString, "--output", leanOut.toString]
  | none, some af =>
    leanArgs := leanArgs ++ #["--run-audit", af, "--log-out", logFile.toString, "--output", leanOut.toString]
  | none, none =>
    throw (IO.userError s!"parity-check [{stage}]: neither logText nor auditFile supplied")
  let leanProc ← runSimple {
    cmd := planExe.toString
    args := leanArgs
    cwd := some roots.formal
    env := #[
      ("BENITOITE_REPO", some roots.processor.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString),
      ("BENITOITE_TYPE_AUDIT_AXIOMS_ONLY", some "1"),
      ("BENITOITE_MEASURE_FIXTURE", none)
    ]
  }
  if !(← leanOut.pathExists) then
    throw (IO.userError s!"parity-check [{stage}]: Lean check-axioms did not produce {leanOut} (exit={leanProc.exitCode}): {leanProc.stderr}")
  if !(← logFile.pathExists) then
    throw (IO.userError s!"parity-check [{stage}]: Lean check-axioms did not write {logFile}")
  let leanAudit : AxiomAuditResult ← IO.ofExcept (fromJson? (← readFileStrict leanOut))
  let leanPassed := leanProc.exitCode == 0 && leanAudit.passed
  let leanSub : SubstantiveAxiomBuild := {
    stage := stage
    passed := leanPassed
    sorryFound := leanAudit.sorryFound
    badAxioms := leanAudit.badAxioms
    errorCategories := classifyLeanAxiomErrorCategories leanAudit.errors
  }
  -- Python side: invoke ACTUAL `formal_plan._check_gate` (for local axiom stages) and `awk -f scripts/check/formal_axioms.awk`
  let pyGateScript :=
    "import json, subprocess, sys\n" ++
    "from pathlib import Path\n" ++
    "formal = Path(sys.argv[1])\n" ++
    "stage = sys.argv[2]\n" ++
    "log_file = Path(sys.argv[3])\n" ++
    "local_audit = sys.argv[4] == '1'\n" ++
    "out_dir = Path(sys.argv[5])\n" ++
    "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
    "import formal_plan as fp\n" ++
    "py_dir = out_dir / 'py-gate'\n" ++
    "py_dir.mkdir(parents=True, exist_ok=True)\n" ++
    "log_text = log_file.read_text(encoding='utf-8')\n" ++
    "(py_dir / 'child.log').write_text(log_text, encoding='utf-8')\n" ++
    "child = {'stage': stage, 'artifact': {'path': 'child.log'}, 'exit': {'code': 0}}\n" ++
    "awk_args = ['awk'] + (['-v', 'local_audit=1'] if local_audit else []) + ['-f', str(formal / 'scripts/check/formal_axioms.awk'), str(log_file)]\n" ++
    "awk_proc = subprocess.run(awk_args, text=True, capture_output=True)\n" ++
    "gate_ok = True\n" ++
    "gate_err = ''\n" ++
    "if stage in ('certificate-scan-axioms', 'record-projection-axioms'):\n" ++
    "  try:\n" ++
    "    fp._check_gate(stage, py_dir, child)\n" ++
    "  except Exception as exc:\n" ++
    "    gate_ok = False\n" ++
    "    gate_err = str(exc)\n" ++
    "else:\n" ++
    "  gate_ok = (awk_proc.returncode == 0)\n" ++
    "  gate_err = awk_proc.stderr\n" ++
    "bad_axioms = []\n" ++
    "for line in awk_proc.stderr.splitlines():\n" ++
    "  if 'unexpected axiom ' in line:\n" ++
    "    rest = line.split('unexpected axiom ', 1)[1]\n" ++
    "    ax = rest.split(' in ', 1)[0].strip()\n" ++
    "    if ax and ax not in bad_axioms: bad_axioms.append(ax)\n" ++
    "sorry_found = ('declaration uses sorry' in awk_proc.stderr) or ('sorryAx' in bad_axioms)\n" ++
    "print(json.dumps({'passed': gate_ok and awk_proc.returncode == 0, 'sorryFound': sorry_found, 'badAxioms': sorted(bad_axioms), 'awkStderr': awk_proc.stderr, 'gateErr': gate_err}))\n"
  let pyRes ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyGateScript, roots.formal.toString, stage, logFile.toString,
              if localAudit then "1" else "0", absOut.toString]
    cwd := some roots.formal
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: python gate runner failed: {pyRes.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyRes.stdout)
  let pyAwkStderr ← IO.ofExcept (reqStr pyJ "awkStderr" "py axiom")
  let pyCats := classifyAwkStderrCategories pyAwkStderr
  let pySub : SubstantiveAxiomBuild := {
    stage := stage
    passed := ← IO.ofExcept (reqBool pyJ "passed" "py axiom")
    sorryFound := ← IO.ofExcept (reqBool pyJ "sorryFound" "py axiom")
    badAxioms := ← IO.ofExcept (fromJson? (← IO.ofExcept (reqField pyJ "badAxioms" "py axiom")))
    errorCategories := pyCats
  }
  let rep := compareAxiomBuildSubstantive pySub leanSub
  reportGenericOutcome absOut rep
    s!"passed={leanSub.passed}, sorryFound={leanSub.sorryFound}, badAxioms={leanSub.badAxioms.toList}, errorCategories={leanSub.errorCategories.toList}, reports={leanAudit.reports}, scanConstants={leanAudit.scanConstants}"
    none inputOverrides

/-- Map Lean build stages (`lean-build` + 7 `build-*` stages) to their Lake target list (excludes running `formalPlan`). -/
private def leanBuildStageTargets (stage : String) : Option (Array String) :=
  match stage with
  | "lean-build" => some #[
      "Benitoite", "desugarDiff", "builtinCheck", "coverageDiff",
      "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll", "intervalDiff", "formalSuite"
    ]
  | "build-desugarDiff" => some #["desugarDiff"]
  | "build-builtinCheck" => some #["builtinCheck"]
  | "build-coverageDiff" => some #["coverageDiff"]
  | "build-coverageProgramDiff" => some #["coverageProgramDiff"]
  | "build-surfaceCheck" => some #["surfaceCheck"]
  | "build-surfaceCheckAll" => some #["surfaceCheckAll"]
  | "build-intervalDiff" => some #["intervalDiff"]
  | _ => none

/--
Compare Python's `formal_plan._stage_commands()` argv + `formal_plan._check_gate(stage, ...)`
against Lean's `Catalog` command + `Prepare.verifyLeanBuildOutput` on a build log.
Never rebuilds the running `formalPlan` binary.
-/
private def runLeanBuildParity (roots : RepoRoots) (stage : String) (targets : Array String)
    (outDir : System.FilePath) (logOverride? : Option System.FilePath := none)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let allSpecs := fastStages ++ fullOnlyStages
  let some catSpec := allSpecs.find? (·.name == stage)
    | throw (IO.userError s!"parity-check [{stage}]: missing stage spec in Catalog")
  let leanArgv : Array String := #["lake"] ++ catSpec.argsTemplate.toArray
  let (rc, buildLog) ← match logOverride? with
    | some p => pure ((0 : Int), ← IO.FS.readFile (← toAbsPath p))
    | none =>
      let (cmd, args) ← lakeCmdAndArgs roots (#["build"] ++ targets)
      let r ← runSimple { cmd := cmd, args := args, cwd := some roots.formal }
      pure (r.exitCode, r.stdout ++ "\n" ++ r.stderr)
  let pyGateDir := absOut / "py-gate"
  IO.FS.createDirAll pyGateDir
  IO.FS.writeFile (pyGateDir / "build.log") buildLog
  let pyGateScript :=
    "import json, re, sys\n" ++
    "from pathlib import Path\n" ++
    "formal = Path(sys.argv[1])\n" ++
    "stage = sys.argv[2]\n" ++
    "py_dir = Path(sys.argv[3])\n" ++
    "rc = int(sys.argv[4])\n" ++
    "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
    "import formal_plan as fp\n" ++
    "cmds = [c for c in fp._stage_commands() if c.stage == stage]\n" ++
    "assert len(cmds) == 1, f'expected 1 command for {stage}'\n" ++
    "py_argv = list(cmds[0].argv)\n" ++
    "log = (py_dir / 'build.log').read_text(encoding='utf-8')\n" ++
    "child = {'stage': stage, 'artifact': {'path': 'build.log'}, 'exit': {'code': rc}}\n" ++
    "gate_ok = True\n" ++
    "gate_err = ''\n" ++
    "try:\n" ++
    "  fp._check_gate(stage, py_dir, child)\n" ++
    "  if rc != 0:\n" ++
    "    gate_ok = False\n" ++
    "    gate_err = f'exit {rc}'\n" ++
    "except Exception as exc:\n" ++
    "  gate_ok = False\n" ++
    "  gate_err = str(exc)\n" ++
    "jobs_ok = bool(re.search(r'Build completed successfully \\([1-9][0-9]* jobs\\)', log))\n" ++
    "sorry_found = bool(re.search(r\"declaration uses .sorry.|sorryAx\", log))\n" ++
    "print(json.dumps({'passed': gate_ok, 'sorryFound': sorry_found, 'buildJobsPositive': jobs_ok, 'gateErr': gate_err, 'argv': py_argv}))\n"
  let pyMeta ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyGateScript, roots.formal.toString, stage, pyGateDir.toString, toString rc]
    cwd := some roots.formal
  }
  if pyMeta.exitCode != 0 then throw (IO.userError s!"{stage} python gate failed: {pyMeta.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyMeta.stdout)
  let pyArgv : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (reqField pyJ "argv" "py build")))
  let pySub : SubstantiveAxiomBuild := {
    stage := stage
    passed := ← IO.ofExcept (reqBool pyJ "passed" "py build")
    sorryFound := ← IO.ofExcept (reqBool pyJ "sorryFound" "py build")
    buildJobsPositive := some (← IO.ofExcept (reqBool pyJ "buildJobsPositive" "py build"))
  }
  let leanGateRes := Prepare.verifyLeanBuildOutput stage buildLog ""
  let leanGateOk := rc == 0 && leanGateRes.isOk
  let hasSub (s sub : String) := (s.splitOn sub).length > 1
  let leanSorry := hasSub buildLog "declaration uses 'sorry'" || hasSub buildLog "sorryAx" || hasSub buildLog "uses 'sorry'"
  let leanJobs :=
    match buildLog.splitOn "Build completed successfully (" with
    | _ :: rest :: _ =>
      match rest.splitOn " jobs)" with
      | cnt :: _ => (cnt.trimAscii.toString.toNat?).map (fun n => decide (n >= 1)) |>.getD false
      | _ => false
    | _ => false
  let leanSub : SubstantiveAxiomBuild := {
    stage := stage
    passed := leanGateOk
    sorryFound := leanSorry
    buildJobsPositive := some leanJobs
  }
  let mut rep := compareAxiomBuildSubstantive pySub leanSub
  -- For `build-*` stages, argv must match 1-to-1; for `lean-build`, Lean explicitly lists all non-self targets
  let argvOk :=
    if stage == "lean-build" then
      pyArgv == #["lake", "build"] && leanArgv.take 2 == #["lake", "build"] &&
      targets.all (fun t => leanArgv.contains t)
    else
      pyArgv == leanArgv
  if !argvOk then
    rep := { rep with
      equal := false
      differences := rep.differences.push {
        stage := stage, field := "argv",
        pythonValue := toJson pyArgv, leanValue := toJson leanArgv
      }
    }
  reportGenericOutcome absOut rep s!"passed={leanSub.passed}, sorryFound={leanSub.sorryFound}, buildJobsPositive={leanSub.buildJobsPositive}, argvMatched={argvOk}" none inputOverrides

private def runRetryBundleParity (roots : RepoRoots) (planExe : System.FilePath) (outDir : System.FilePath) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  -- Verify BOTH `python3 -B tests/standard_bundle_retry.py --self-test` stdout AND full positive `output` JSON!
  let pyCli ← runSimple {
    cmd := "python3"
    args := #["-B", "tests/standard_bundle_retry.py", "--self-test"]
    cwd := some roots.formal
  }
  if pyCli.exitCode != 0 || (pyCli.stdout.splitOn "1 positive and 4 negative cases passed").length < 2 then
    throw (IO.userError s!"parity-check [standard-bundle-retry]: Python --self-test failed (exit={pyCli.exitCode}): stdout={pyCli.stdout} stderr={pyCli.stderr}")
  let pyScript :=
    "import json, runpy, sys\n" ++
    "from pathlib import Path\n" ++
    "mod = runpy.run_path(str(Path(sys.argv[1]) / 'tests' / 'standard_bundle_retry.py'))\n" ++
    "check_actions = mod['check_actions']\n" ++
    "search = {'work': {'phase': 'search', 'op': 'node'}}\n" ++
    "check = {'work': {'phase': 'checkCertificate', 'op': 'node'}}\n" ++
    "create = {'create': {'cleanup': 'node'}}\n" ++
    "other = {'create': {'cleanup': 'key'}}\n" ++
    "destroy_search = {'destroy': {'ticket': [0, 'key']}}\n" ++
    "destroy_check = {'destroy': {'ticket': [1, 'node']}}\n" ++
    "actions = [search, other, check, create, destroy_search, destroy_check]\n" ++
    "cases = []\n" ++
    "ok = True\n" ++
    "try:\n" ++
    "  actual = check_actions(actions)\n" ++
    "  cases.append({'name': 'positive-check-trace', 'kind': 'accept', 'outputLen': len(actual), 'output': actual, 'reason': None})\n" ++
    "except Exception as exc:\n" ++
    "  ok = False\n" ++
    "  cases.append({'name': 'positive-check-trace', 'kind': 'reject', 'outputLen': 0, 'output': [], 'reason': str(exc)})\n" ++
    "negatives = [\n" ++
    "  ('different-work-phase', [check, search], 'different work phase'),\n" ++
    "  ('tickets-still-live', actions[:-1], 'tickets still live'),\n" ++
    "  ('ticket-cleanup-differs', [*actions[:-1], {'destroy': {'ticket': [1, 'key']}}], 'ticket cleanup differs'),\n" ++
    "  ('missing-check-phase', [search], 'missing check phase'),\n" ++
    "]\n" ++
    "for cname, bad, needle in negatives:\n" ++
    "  try:\n" ++
    "    actual = check_actions(bad)\n" ++
    "    ok = False\n" ++
    "    cases.append({'name': cname, 'kind': 'accept', 'outputLen': len(actual), 'reason': None})\n" ++
    "  except Exception as exc:\n" ++
    "    msg = str(exc)\n" ++
    "    if needle not in msg: ok = False\n" ++
    "    cases.append({'name': cname, 'kind': 'reject', 'outputLen': 0, 'reason': needle if needle in msg else msg})\n" ++
    "print(json.dumps({'ok': ok, 'cases': cases}))\n"
  let pyRes ← runSimple { cmd := "python3", args := #["-B", "-c", pyScript, roots.formal.toString], cwd := some roots.formal }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [standard-bundle-retry]: Python failed: {pyRes.stderr}")
  let pyJson ← IO.ofExcept (parseStrict pyRes.stdout)
  let leanOut := absOut / "lean-retry.json"
  let leanRes ← runSimple { cmd := planExe.toString, args := #["retry-bundle", "--self-test", "--output", leanOut.toString], cwd := some roots.formal }
  if leanRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [standard-bundle-retry]: Lean failed: {leanRes.stderr}")
  let leanJson ← readFileStrict leanOut
  let rep ← IO.ofExcept (compareRetrySubstantive "standard-bundle-retry" pyJson leanJson)
  reportGenericOutcome absOut rep s!"ok={rep.equal}, cases=5, fullPositiveOutputMatched=true"

/--
Run `tamura`'s unmodified `tests/test_<name>_exchange.py` under an in-memory observer recording
every `test_*` method's pass/fail AND every compiled Lean binary call
`(tool, exitCode, verdict, inputDigests, stderrSummary)`,
and compare method-by-method and call-by-call with `formalSuite independent --stage <name>`.
-/
private def runIndependentExchangeParity (roots : RepoRoots) (suiteExe : System.FilePath)
    (stage scriptRel : String) (outDir : System.FilePath)
    (fixtureOverride? : Option System.FilePath := none)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let pyTmp := absOut / "py-tmp"
  let pyWidthOut := absOut / "py-width-out"
  IO.FS.createDirAll pyTmp
  IO.FS.createDirAll pyWidthOut
  let pyJsonOut := absOut / "python-verdicts.json"
  let pyScript :=
    "import hashlib, json, os, runpy, subprocess, sys, unittest\n" ++
    "from pathlib import Path\n" ++
    "formal = Path(sys.argv[1])\n" ++
    "script = formal / sys.argv[2]\n" ++
    "out_json = Path(sys.argv[3])\n" ++
    "width_out = Path(sys.argv[4])\n" ++
    "py_tmp = Path(sys.argv[6])\n" ++
    "bin_dir = (formal / '.lake/build/bin').resolve()\n" ++
    "tracked = {'desugarDiff', 'builtinCheck', 'coverageDiff', 'coverageProgramDiff', 'surfaceCheck', 'surfaceCheckAll', 'intervalDiff'}\n" ++
    "current_calls = []\n" ++
    "orig_run = subprocess.run\n" ++
    "def canon_sha(path):\n" ++
    "  try:\n" ++
    "    obj = json.loads(Path(path).read_text(encoding='utf-8'))\n" ++
    "    txt = json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False)\n" ++
    "    return hashlib.sha256(txt.encode('utf-8')).hexdigest()\n" ++
    "  except Exception:\n" ++
    "    return hashlib.sha256(Path(path).read_bytes()).hexdigest()\n" ++
    "def norm_stderr(stderr_txt, work_dir):\n" ++
    "  first = ''\n" ++
    "  for raw in (stderr_txt or '').splitlines():\n" ++
    "    t = raw.strip()\n" ++
    "    if t:\n" ++
    "      first = t\n" ++
    "      break\n" ++
    "  if not first: return ''\n" ++
    "  for cand in [work_dir, str(py_tmp), str(py_tmp.resolve())]:\n" ++
    "    if cand and cand in first:\n" ++
    "      first = first.replace(cand, '<TMP>')\n" ++
    "  for cand in [str(formal), str(formal.resolve())]:\n" ++
    "    if cand and cand in first:\n" ++
    "      first = first.replace(cand, '<FORMAL>')\n" ++
    "  return first\n" ++
    "def classify(tool, rc, rep):\n" ++
    "  if rc == 0:\n" ++
    "    if tool == 'desugarDiff' and isinstance(rep, dict):\n" ++
    "      d = rep.get('golden', {}).get('definitions', {})\n" ++
    "      return f\"accept:matched={d.get('matched', 0)},mismatched={d.get('mismatched', 0)}\"\n" ++
    "    if tool == 'builtinCheck' and isinstance(rep, dict):\n" ++
    "      return f\"accept:checked={rep.get('checkedInputs', 0)},errors={len(rep.get('errors', []))}\"\n" ++
    "    if tool in ('coverageDiff', 'coverageProgramDiff') and isinstance(rep, dict):\n" ++
    "      return f\"accept:matched={rep.get('matched', 0)},mismatched={rep.get('mismatched', 0)}\"\n" ++
    "    if tool == 'intervalDiff' and isinstance(rep, dict):\n" ++
    "      return f\"accept:matched={'true' if rep.get('matched') else 'false'}\"\n" ++
    "    if tool == 'surfaceCheck' and isinstance(rep, dict):\n" ++
    "      return 'accept:ok'\n" ++
    "    if tool == 'surfaceCheckAll' and isinstance(rep, dict):\n" ++
    "      c = rep.get('counts', {})\n" ++
    "      return f\"accept:matched={c.get('matched', 0)},mismatched={c.get('mismatched', 0)}\"\n" ++
    "    return 'accept'\n" ++
    "  elif rc == 1:\n" ++
    "    if tool == 'surfaceCheck' and isinstance(rep, dict):\n" ++
    "      r = rep.get('result', {})\n" ++
    "      if isinstance(r, dict) and isinstance(r.get('error'), dict) and 'reason' in r['error']:\n" ++
    "        return f\"reject:{r['error']['reason']}\"\n" ++
    "      if isinstance(r, dict) and isinstance(r.get('cover'), dict) and 'reason' in r['cover']:\n" ++
    "        return f\"reject:cover:{r['cover']['reason']}\"\n" ++
    "      return 'reject:surfaceCheck'\n" ++
    "    if tool == 'surfaceCheckAll' and isinstance(rep, dict):\n" ++
    "      return f\"reject:mismatched={rep.get('counts', {}).get('mismatched', 0)}\"\n" ++
    "    if tool == 'desugarDiff' and isinstance(rep, dict):\n" ++
    "      return f\"reject:mismatched={len(rep.get('mismatches', []))}\"\n" ++
    "    if tool == 'builtinCheck' and isinstance(rep, dict):\n" ++
    "      return f\"reject:errors={len(rep.get('errors', []))}\"\n" ++
    "    if tool in ('coverageDiff', 'coverageProgramDiff') and isinstance(rep, dict):\n" ++
    "      return f\"reject:mismatched={rep.get('mismatched', 0)}\"\n" ++
    "    if tool == 'intervalDiff' and isinstance(rep, dict):\n" ++
    "      return f\"reject:matched={'true' if rep.get('matched') else 'false'}\"\n" ++
    "    return 'reject'\n" ++
    "  return 'error:exit2'\n" ++
    "def wrapped_run(cmd, *args, **kwargs):\n" ++
    "  res = orig_run(cmd, *args, **kwargs)\n" ++
    "  if isinstance(cmd, (list, tuple)) and cmd:\n" ++
    "    p = Path(str(cmd[0]))\n" ++
    "    if p.name in tracked and p.resolve().parent == bin_dir:\n" ++
    "      rep = None\n" ++
    "      rep_arg = None\n" ++
    "      in_args = []\n" ++
    "      if p.name == 'intervalDiff' and len(cmd) >= 4:\n" ++
    "        in_args = [cmd[2]]\n" ++
    "        rep_arg = Path(str(cmd[3]))\n" ++
    "      elif p.name == 'surfaceCheck' and len(cmd) >= 7:\n" ++
    "        in_args = list(cmd[1:4])\n" ++
    "        rep_arg = Path(str(cmd[6]))\n" ++
    "      elif p.name == 'coverageDiff' and len(cmd) >= 3:\n" ++
    "        in_args = [cmd[1]]\n" ++
    "        rep_arg = Path(str(cmd[2]))\n" ++
    "      elif p.name == 'coverageProgramDiff' and len(cmd) >= 4:\n" ++
    "        in_args = list(cmd[1:3])\n" ++
    "        rep_arg = Path(str(cmd[3]))\n" ++
    "      elif len(cmd) >= 5:\n" ++
    "        in_args = list(cmd[1:4])\n" ++
    "        rep_arg = Path(str(cmd[-1]))\n" ++
    "      elif len(cmd) >= 2:\n" ++
    "        rep_arg = Path(str(cmd[-1]))\n" ++
    "      if rep_arg is not None and rep_arg.is_file():\n" ++
    "        try: rep = json.loads(rep_arg.read_text(encoding='utf-8'))\n" ++
    "        except Exception: rep = None\n" ++
    "      in_digs = [canon_sha(a) for a in in_args if Path(str(a)).is_file()]\n" ++
    "      work_dir = str(Path(str(in_args[0])).parent) if in_args else ''\n" ++
    "      err_s = norm_stderr(res.stderr if isinstance(res.stderr, str) else '', work_dir)\n" ++
    "      current_calls.append({'tool': p.name, 'exitCode': res.returncode, 'verdict': classify(p.name, res.returncode, rep), 'inputDigests': in_digs, 'stderrSummary': err_s})\n" ++
    "  return res\n" ++
    "subprocess.run = wrapped_run\n" ++
    "ns = runpy.run_path(str(script))\n" ++
    "if 'WidthExchangeTests' in ns:\n" ++
    "  ns['WidthExchangeTests'].run_input.__globals__['OUTPUT'] = width_out\n" ++
    "suite = unittest.TestSuite()\n" ++
    "loader = unittest.defaultTestLoader\n" ++
    "for val in ns.values():\n" ++
    "  if isinstance(val, type) and issubclass(val, unittest.TestCase) and val.__module__ == ns['__name__']:\n" ++
    "    suite.addTests(loader.loadTestsFromTestCase(val))\n" ++
    "methods = []\n" ++
    "class ObserverResult(unittest.TestResult):\n" ++
    "  def startTest(self, test):\n" ++
    "    super().startTest(test)\n" ++
    "    current_calls.clear()\n" ++
    "    self._failed = False\n" ++
    "  def addError(self, test, err):\n" ++
    "    super().addError(test, err)\n" ++
    "    self._failed = True\n" ++
    "  def addFailure(self, test, err):\n" ++
    "    super().addFailure(test, err)\n" ++
    "    self._failed = True\n" ++
    "  def addSubTest(self, test, subtest, err):\n" ++
    "    super().addSubTest(test, subtest, err)\n" ++
    "    if err is not None: self._failed = True\n" ++
    "  def stopTest(self, test):\n" ++
    "    super().stopTest(test)\n" ++
    "    methods.append({'name': test._testMethodName, 'passed': not self._failed, 'calls': list(current_calls)})\n" ++
    "res = ObserverResult()\n" ++
    "suite.run(res)\n" ++
    "out_json.write_text(json.dumps({'stage': sys.argv[5], 'passed': res.wasSuccessful(), 'methods': methods}, indent=2) + '\\n', encoding='utf-8')\n"
  let pyRes ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyScript, roots.formal.toString, scriptRel, pyJsonOut.toString, pyWidthOut.toString, stage, pyTmp.toString]
    cwd := some roots.formal
    env := #[
      ("BENITOITE_REPO", some roots.processor.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString),
      ("TMPDIR", some pyTmp.toString)
    ]
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: Python observer failed (exit {pyRes.exitCode}): {pyRes.stderr}")
  let pyJson ← readFileStrict pyJsonOut
  let leanJsonOut := absOut / "lean-verdicts.json"
  let mut leanArgs : Array String := #["independent", "--stage", stage, "--output", leanJsonOut.toString]
  if let some fp := fixtureOverride? then
    leanArgs := leanArgs ++ #["--fixture", (← toAbsPath fp).toString]
  let _ ← runSimple {
    cmd := suiteExe.toString
    args := leanArgs
    cwd := some roots.formal
    env := #[
      ("BENITOITE_REPO", some roots.processor.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
    ]
  }
  if !(← leanJsonOut.pathExists) then
    throw (IO.userError s!"parity-check [{stage}]: Lean stage did not produce {leanJsonOut}")
  let leanJson ← readFileStrict leanJsonOut
  let rep ← IO.ofExcept (compareIndependentSubstantive stage pyJson leanJson)
  let ms := (leanJson.getObjVal? "methods" >>= (·.getArr?)).toOption.getD #[]
  let totalCalls := ms.foldl (fun acc m => acc + ((m.getObjVal? "calls" >>= (·.getArr?)).toOption.map (·.size) |>.getD 0)) 0
  reportGenericOutcome absOut rep s!"passed={rep.equal}, methods={ms.size}, binaryCalls={totalCalls}, inputDigests+stderrVerified=true" none inputOverrides

/-! ### Group 2 parity runners (Rust builds/checks, per-case coverage, preparation scripts, resource-compare) -/

private def rustParityStageKind (stage : String) : Option String :=
  match stage with
  | "proof-rust-build" => some "rust-build"
  | "build-cli" => some "rust-build"
  | "proof-rust-clippy" => some "rust-check"
  | "proof-rust-test" => some "rust-test"
  | "formal-check-test" => some "rust-test"
  | _ => none

private def extractCargoPassedTestNames (combined : String) : Array String := Id.run do
  let mut names : Array String := #[]
  for raw in combined.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "test " && line.endsWith " ... ok" then
      let mid := ((line.drop 5).dropEnd 7).trimAscii.toString
      if !mid.isEmpty then names := names.push mid
  return (names.toList.eraseDups.toArray).qsort (· < ·)

private def runRustStageParity (roots : RepoRoots) (stage kind : String)
    (outDir : System.FilePath) (storeOpt? : Option System.FilePath := none) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let some spec := (fullOnlyStages.find? (·.name == stage))
    | throw (IO.userError s!"parity-check [{stage}]: missing stage spec in Catalog")
  let envTarget ← IO.getEnv "CARGO_TARGET_DIR"
  let cargoBase : System.FilePath ← match envTarget with
    | some s =>
      if !s.isEmpty then toAbsPath (System.FilePath.mk s)
      else match storeOpt? with
        | some st => pure ((← toAbsPath st) / "cargo-target")
        | none => pure (absOut / "cargo-target")
    | none =>
      match storeOpt? with
      | some st => pure ((← toAbsPath st) / "cargo-target")
      | none => pure (absOut / "cargo-target")
  let procPrefix := roots.processor.toString ++ "/"
  if cargoBase.toString == roots.processor.toString || cargoBase.toString.startsWith procPrefix then
    throw (IO.userError s!"parity-check [{stage}]: refusing to use CARGO_TARGET_DIR inside processor repository '{roots.processor}': got '{cargoBase}'")
  let targetDir := match spec.cargoTargetSubdir with
    | some sub => cargoBase / sub
    | none => cargoBase / "formal-exchange"
  let leanArgv : Array String := #[spec.cmdTemplate] ++ spec.argsTemplate.toArray
  -- Python side: call `formal_plan._stage_commands` + `formal_plan._check_gate` (using isolated `CARGO_TARGET_DIR`)
  let pyScript :=
    "import json, os, re, subprocess, sys\n" ++
    "from pathlib import Path\n" ++
    "formal, proc_root, stage, out_dir, cargo_target = sys.argv[1:6]\n" ++
    "sys.path.insert(0, str(Path(formal) / 'scripts' / 'check'))\n" ++
    "import repo_roots, formal_plan as fp\n" ++
    "roots = repo_roots.RepositoryRoots(formal=Path(formal), processor=Path(proc_root))\n" ++
    "cmds = [c for c in fp._stage_commands() if c.stage == stage]\n" ++
    "assert len(cmds) == 1, f'expected 1 command for {stage}'\n" ++
    "py_dir = Path(out_dir) / 'py-stage'\n" ++
    "py_dir.mkdir(parents=True, exist_ok=True)\n" ++
    "argv, cwd, env = fp._stage_launch(cmds[0], py_dir / 'data', roots)\n" ++
    "env['CARGO_TARGET_DIR'] = cargo_target\n" ++
    "env['CARGO_INCREMENTAL'] = '0'\n" ++
    "proc = subprocess.run(argv, cwd=str(cwd), env=env, text=True, capture_output=True)\n" ++
    "combined = (proc.stdout or '') + '\\n' + (proc.stderr or '')\n" ++
    "(py_dir / 'child.log').write_text(combined, encoding='utf-8')\n" ++
    "child = {'stage': stage, 'artifact': {'path': 'child.log'}, 'exit': {'code': proc.returncode}}\n" ++
    "gate_ok = (proc.returncode == 0)\n" ++
    "gate_err = ''\n" ++
    "try:\n" ++
    " fp._check_gate(stage, py_dir, child)\n" ++
    "except Exception as exc:\n" ++
    " gate_ok = False\n" ++
    " gate_err = str(exc)\n" ++
    "passed_tests = sum(int(m.group(1)) for m in re.finditer(r'^test result: ok\\. ([0-9]+) passed;', combined, re.MULTILINE))\n" ++
    "test_names = sorted({m.group(1).strip() for m in re.finditer(r'^test (.+?) \\.\\.\\. ok$', combined, re.MULTILINE)})\n" ++
    "print(json.dumps({'argv': list(cmds[0].argv), 'passed': gate_ok, 'exitCode': proc.returncode, 'passedTests': passed_tests, 'testNames': test_names, 'gateErr': gate_err}))\n"
  let pyRes ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyScript, roots.formal.toString, roots.processor.toString, stage, absOut.toString, targetDir.toString]
    cwd := some roots.formal
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: Python runner failed: {pyRes.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyRes.stdout)
  let pyArgv : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (reqField pyJ "argv" "py rust")))
  let pyPassed ← IO.ofExcept (reqBool pyJ "passed" "py rust")
  let pyExit ← IO.ofExcept (reqField pyJ "exitCode" "py rust")
  let pyTests ← IO.ofExcept (reqNat pyJ "passedTests" "py rust")
  let pyTestNames : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (reqField pyJ "testNames" "py rust")))
  -- Lean side: run exact `Catalog` command inside an isolated processor worktree + `Prepare.verifyCargoTestOutput` (if rust-test).
  -- Cargo test stages use a dedicated parity slot and re-verify/clean that slot after running so shared read-only worktrees are untouched.
  let isoStore : System.FilePath ← match storeOpt? with
    | some st => toAbsPath st
    | none => pure (absOut / "iso-store")
  let (procDig, procFps) ← rustWorkspaceClosure roots.processor
  let slot? : Option String := if spec.verifyCargoTests then some s!"parity-{stage}" else none
  let isoProcDir ← Prepare.ensureIsolatedProcessorWorktree roots.processor isoStore procDig procFps slot?
  let leanProc ← runSimple {
    cmd := spec.cmdTemplate
    args := spec.argsTemplate.toArray
    cwd := some isoProcDir
    env := #[
      ("CARGO_TARGET_DIR", some targetDir.toString),
      ("CARGO_INCREMENTAL", some "0"),
      ("BENITOITE_REPO", some isoProcDir.toString),
      ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
    ]
  }
  if spec.verifyCargoTests then
    let _ ← Prepare.ensureIsolatedProcessorWorktree roots.processor isoStore procDig procFps slot?
  let leanCombined := leanProc.stdout ++ "\n" ++ leanProc.stderr
  IO.FS.writeFile (absOut / "lean.log") leanCombined
  let (leanPassed, leanTests) :=
    if spec.verifyCargoTests then
      match Prepare.verifyCargoTestOutput stage leanProc.stdout leanProc.stderr with
      | .ok n => (leanProc.exitCode == 0, n)
      | .error _ => (false, 0)
    else
      (leanProc.exitCode == 0, 0)
  let leanTestNames := extractCargoPassedTestNames leanCombined
  let mut diffs : Array ParityDiff := #[]
  if pyArgv != leanArgv then
    diffs := diffs.push { stage := stage, field := "argv", pythonValue := toJson pyArgv, leanValue := toJson leanArgv }
  if pyPassed != leanPassed then
    diffs := diffs.push { stage := stage, field := "passed", pythonValue := toJson pyPassed, leanValue := toJson leanPassed }
  if pyExit != toJson leanProc.exitCode then
    diffs := diffs.push { stage := stage, field := "exitCode", pythonValue := pyExit, leanValue := toJson leanProc.exitCode }
  if kind == "rust-test" && pyTests != leanTests then
    diffs := diffs.push { stage := stage, field := "passedTests", pythonValue := toJson pyTests, leanValue := toJson leanTests }
  if kind == "rust-test" && pyTestNames != leanTestNames then
    diffs := diffs.push { stage := stage, field := "testNames", pythonValue := toJson pyTestNames, leanValue := toJson leanTestNames }
  let rep : GenericParityReport := {
    stage := stage, stageKind := kind, equal := diffs.isEmpty,
    python := Json.mkObj [("argv", toJson pyArgv), ("passed", toJson pyPassed), ("exitCode", pyExit), ("passedTests", toJson pyTests), ("testNames", toJson pyTestNames)],
    lean := Json.mkObj [("argv", toJson leanArgv), ("passed", toJson leanPassed), ("exitCode", toJson leanProc.exitCode), ("passedTests", toJson leanTests), ("testNames", toJson leanTestNames)],
    differences := diffs
  }
  reportGenericOutcome absOut rep s!"passed={leanPassed}, exitCode={leanProc.exitCode}, passedTests={leanTests}, testNames={leanTestNames.size}, argvMatched={pyArgv == leanArgv}"

private def runCoverageShardParity (roots : RepoRoots) (suiteExe : System.FilePath)
    (stage corpusFileName : String) (corpusPath outDir : System.FilePath)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  -- Python side: call `formal_plan._compare_shard` directly on the same corpus!
  let pyScript :=
    "import json, sys\n" ++
    "from pathlib import Path\n" ++
    "formal, stage, corpus_file, out_dir = sys.argv[1:5]\n" ++
    "sys.path.insert(0, str(Path(formal) / 'scripts' / 'check'))\n" ++
    "import formal_plan as fp\n" ++
    "py_dir = Path(out_dir) / 'py-shard'\n" ++
    "py_dir.mkdir(parents=True, exist_ok=True)\n" ++
    "doc = fp._read(Path(corpus_file))\n" ++
    "cases = fp._unique(doc['cases'], lambda item: ('coverage', item['name']), 'coverage cases')\n" ++
    "keys = [dict(group=g, input=n) for g, n in cases]\n" ++
    "row_keys = [dict(k, kind='program', name=None) for k in keys]\n" ++
    "unit = dict(id=f'{stage}-0000', stage=stage, first=0, last=len(keys), dependsOn=[], keys=keys, rowKeys=row_keys, expected=[])\n" ++
    "exe = str(Path(formal) / '.lake/build/bin/coverageDiff')\n" ++
    "rows, _ = fp._compare_shard(py_dir, unit, [(doc, cases, 'cases')], exe, 300)\n" ++
    "out_rows = [{'name': r['key']['input'], 'comparison': r['comparison']} for r in rows]\n" ++
    "matched = sum(1 for r in out_rows if r['comparison'] == 'matched')\n" ++
    "mismatched = len(out_rows) - matched\n" ++
    "ok = (matched == len(out_rows) and len(out_rows) > 0)\n" ++
    "print(json.dumps({'stage': stage, 'ok': ok, 'cases': len(out_rows), 'matched': matched, 'mismatched': mismatched, 'rows': out_rows}))\n"
  let pyRes ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyScript, roots.formal.toString, stage, corpusPath.toString, absOut.toString]
    cwd := some roots.formal
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: Python _compare_shard failed: {pyRes.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyRes.stdout)
  let leanRepPath := absOut / "lean-shard.json"
  let _ ← runSimple {
    cmd := suiteExe.toString
    args := #["coverage-shard", "--stage", stage, "--corpus", corpusPath.toString, "--report", leanRepPath.toString]
    cwd := some roots.formal
  }
  if !(← leanRepPath.pathExists) then
    throw (IO.userError s!"parity-check [{stage}]: Lean coverage-shard did not produce {leanRepPath}")
  let leanRaw ← readFileStrict leanRepPath
  let _ := corpusFileName
  let normShard (j : Json) (side : String) : Except String Json := do
    let ok ← reqBool j "ok" s!"{stage}[{side}]"
    let cases ← reqNat j "cases" s!"{stage}[{side}]"
    let matched ← reqNat j "matched" s!"{stage}[{side}]"
    let mismatched ← reqNat j "mismatched" s!"{stage}[{side}]"
    let rows ← reqArr j "rows" s!"{stage}[{side}]"
    let normRows ← rows.mapM fun r => do
      let nm ← reqStr r "name" s!"{stage}.rows[{side}]"
      let cmp ← reqStr r "comparison" s!"{stage}.rows[{side}]"
      return Json.mkObj [("name", toJson nm), ("comparison", toJson cmp)]
    return Json.mkObj [
      ("ok", toJson ok), ("cases", toJson cases),
      ("matched", toJson matched), ("mismatched", toJson mismatched),
      ("rows", Json.arr normRows)
    ]
  let pyNorm ← IO.ofExcept (normShard pyJ "python")
  let leanNorm ← IO.ofExcept (normShard leanRaw "lean")
  let mut diffs : Array ParityDiff := #[]
  for f in ["ok", "cases", "matched", "mismatched"] do
    let pv ← IO.ofExcept (reqField pyNorm f "py")
    let lv ← IO.ofExcept (reqField leanNorm f "lean")
    if canonical pv != canonical lv then
      diffs := diffs.push { stage := stage, field := f, pythonValue := pv, leanValue := lv }
  let pyRows ← IO.ofExcept (reqArr pyNorm "rows" "py")
  let leanRows ← IO.ofExcept (reqArr leanNorm "rows" "lean")
  let rowDiffs ← IO.ofExcept (compareRowArrays stage "rows" pyRows leanRows)
  diffs := diffs ++ rowDiffs
  let rep : GenericParityReport := {
    stage := stage, stageKind := "coverage-shard", equal := diffs.isEmpty,
    python := pyNorm, lean := leanNorm, differences := diffs
  }
  let nCases ← IO.ofExcept (reqNat leanNorm "cases" "lean")
  let nMatched ← IO.ofExcept (reqNat leanNorm "matched" "lean")
  reportGenericOutcome absOut rep s!"equal={rep.equal}, cases={nCases}, matched={nMatched}" none inputOverrides

private def runPreparationParity (roots : RepoRoots) (stage leanFile : String) (outDir : System.FilePath) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let some catSpec := fullOnlyStages.find? (·.name == stage)
    | throw (IO.userError s!"parity-check [{stage}]: missing stage spec in Catalog")
  -- Normalize Lean's Catalog argv (`$LAKE` -> `lake`, `$SANDBOX/` -> ``) for direct comparison with Python's `_stage_commands()`
  let normLeanArg (s : String) : String :=
    if s == "$LAKE" then "lake"
    else if s.startsWith "$SANDBOX/" then (s.drop "$SANDBOX/".length).toString
    else s
  let leanArgv : Array String := (#[catSpec.cmdTemplate] ++ catSpec.argsTemplate.toArray).map normLeanArg
  -- Run the staged file using the Catalog's argsTemplate and feed output into Python's `_stage_commands()` + `_check_gate`
  let stagedFile := absOut / "staged.lean"
  copyFile (roots.formal / leanFile) stagedFile
  let stagedArgs := catSpec.argsTemplate.toArray.map (·.replace s!"$SANDBOX/{leanFile}" stagedFile.toString)
  let (cmd, args) ← lakeCmdAndArgs roots stagedArgs
  let rLean ← runSimple { cmd := cmd, args := args, cwd := some roots.formal }
  let leanLines := (rLean.stdout.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
  let leanPassed := rLean.exitCode == 0 && !leanLines.isEmpty
  let pyGateDir := absOut / "py-gate"
  IO.FS.createDirAll pyGateDir
  IO.FS.writeFile (pyGateDir / "child.log") (rLean.stdout ++ "\n" ++ rLean.stderr)
  let pyScript :=
    "import json, sys\n" ++
    "from pathlib import Path\n" ++
    "formal, stage, py_dir, rc = sys.argv[1:5]\n" ++
    "sys.path.insert(0, str(Path(formal) / 'scripts' / 'check'))\n" ++
    "import formal_plan as fp\n" ++
    "cmds = [c for c in fp._stage_commands() if c.stage == stage]\n" ++
    "assert len(cmds) == 1, f'expected 1 command for {stage}'\n" ++
    "py_argv = list(cmds[0].argv)\n" ++
    "child = {'stage': stage, 'artifact': {'path': 'child.log'}, 'exit': {'code': int(rc)}}\n" ++
    "gate_ok = (int(rc) == 0)\n" ++
    "gate_err = ''\n" ++
    "try:\n" ++
    " fp._check_gate(stage, Path(py_dir), child)\n" ++
    "except Exception as exc:\n" ++
    " gate_ok = False\n" ++
    " gate_err = str(exc)\n" ++
    "print(json.dumps({'argv': py_argv, 'passed': gate_ok, 'gateErr': gate_err}))\n"
  let pyRes ← runSimple {
    cmd := "python3"
    args := #["-B", "-c", pyScript, roots.formal.toString, stage, pyGateDir.toString, toString rLean.exitCode]
    cwd := some roots.formal
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: Python command/gate check failed: {pyRes.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyRes.stdout)
  let pyArgv : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (reqField pyJ "argv" "py prep")))
  let pyPassed ← IO.ofExcept (reqBool pyJ "passed" "py prep")
  let mut diffs : Array ParityDiff := #[]
  if pyArgv != leanArgv then
    diffs := diffs.push { stage := stage, field := "argv", pythonValue := toJson pyArgv, leanValue := toJson leanArgv }
  if pyPassed != leanPassed then
    diffs := diffs.push { stage := stage, field := "passed", pythonValue := toJson pyPassed, leanValue := toJson leanPassed }
  let rep : GenericParityReport := {
    stage := stage, stageKind := "preparation", equal := diffs.isEmpty,
    python := Json.mkObj [("argv", toJson pyArgv), ("passed", toJson pyPassed)],
    lean := Json.mkObj [("argv", toJson leanArgv), ("passed", toJson leanPassed), ("stdoutLines", toJson leanLines)],
    differences := diffs
  }
  reportGenericOutcome absOut rep s!"passed={leanPassed}, lines={leanLines.size}, argvMatched={pyArgv == leanArgv}"

private def firstStderrLine (roots : RepoRoots) (s : String) : String :=
  let cleaned := redactPaths roots s
  match (cleaned.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) with
  | l :: _ => l
  | [] => ""

private def runResourceCompareParity (roots : RepoRoots) (suiteExe : System.FilePath)
    (tracesDir outDir : System.FilePath) (mutateLean? : Option String := none)
    (inputOverrides : Array InputOverrideRecord := #[]) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let pyReport := absOut / "py-resource-report.json"
  let (lakeCmd, lakeArgs) ← lakeCmdAndArgs roots #["env", "lean", "-M", "12288", "--run", "tests/resource_trace.lean"]
  let pyArgs : Array String := #["-B", "tests/test_resource_trace.py",
    "--traces", tracesDir.toString, "--report", pyReport.toString, "--", lakeCmd] ++ lakeArgs
  let rPy ← runSimple { cmd := "python3", args := pyArgs, cwd := some roots.formal }
  let pyHasRep ← pyReport.pathExists
  let pyOk := rPy.exitCode == 0 && pyHasRep
  let leanReport := absOut / "lean-resource-report.json"
  let rLean ← runSimple {
    cmd := suiteExe.toString
    args := #["resource-trace", "--traces", tracesDir.toString, "--output", leanReport.toString]
    cwd := some roots.formal
  }
  applyLeanMutation absOut mutateLean?
  let leanHasRep ← leanReport.pathExists
  let leanOk := rLean.exitCode == 0 && leanHasRep
  if !pyHasRep || !leanHasRep then
    let pyErr := firstStderrLine roots (rPy.stderr ++ "\n" ++ rPy.stdout)
    let leanErr := firstStderrLine roots (rLean.stderr ++ "\n" ++ rLean.stdout)
    let mut diffs : Array ParityDiff := #[]
    if pyOk != leanOk then
      diffs := diffs.push { stage := "resource-compare", field := "passed", pythonValue := toJson pyOk, leanValue := toJson leanOk }
    if rPy.exitCode != rLean.exitCode then
      diffs := diffs.push { stage := "resource-compare", field := "exitCode", pythonValue := toJson rPy.exitCode, leanValue := toJson rLean.exitCode }
    if pyErr != leanErr then
      diffs := diffs.push { stage := "resource-compare", field := "stderrSummary", pythonValue := toJson pyErr, leanValue := toJson leanErr }
    let rep : GenericParityReport := {
      stage := "resource-compare", stageKind := "resource-compare",
      equal := diffs.isEmpty,
      python := Json.mkObj [("passed", toJson pyOk), ("exitCode", toJson rPy.exitCode), ("stderrSummary", toJson pyErr), ("report", if pyHasRep then Json.str "present" else Json.str "<MISSING>")],
      lean := Json.mkObj [("passed", toJson leanOk), ("exitCode", toJson rLean.exitCode), ("stderrSummary", toJson leanErr), ("report", if leanHasRep then Json.str "present" else Json.str "<MISSING>")],
      differences := diffs
    }
    return ← reportGenericOutcome absOut rep s!"pyOk={pyOk}, leanOk={leanOk}, equal={rep.equal}" mutateLean? inputOverrides
  let pyJ ← readFileStrict pyReport
  let leanJ ← readFileStrict leanReport
  let normRes (j : Json) (side : String) : Except String Json := do
    let ver ← reqStr j "version" s!"resource[{side}]"
    let re ← reqNat j "readerExit" s!"resource[{side}]"
    let cs ← reqArr j "cases" s!"resource[{side}]"
    let normCs ← cs.mapM fun c => do
      let p ← reqStr c "path" s!"resource.cases[{side}]"
      let code ← reqNat c "code" s!"resource.cases[{side}]"
      let rows ← reqNat c "rows" s!"resource.cases[{side}]"
      let msg ← reqStr c "message" s!"resource.cases[{side}]"
      return Json.mkObj [("name", toJson p), ("code", toJson code), ("rows", toJson rows), ("message", toJson msg)]
    return Json.mkObj [("version", toJson ver), ("readerExit", toJson re), ("cases", Json.arr normCs)]
  let pyNorm ← IO.ofExcept (normRes pyJ "python")
  let leanNorm ← IO.ofExcept (normRes leanJ "lean")
  let mut diffs : Array ParityDiff := #[]
  if pyOk != leanOk then
    diffs := diffs.push { stage := "resource-compare", field := "passed", pythonValue := toJson pyOk, leanValue := toJson leanOk }
  for f in ["version", "readerExit"] do
    let pv ← IO.ofExcept (reqField pyNorm f "py")
    let lv ← IO.ofExcept (reqField leanNorm f "lean")
    if canonical pv != canonical lv then
      diffs := diffs.push { stage := "resource-compare", field := f, pythonValue := pv, leanValue := lv }
  let pyCs ← IO.ofExcept (reqArr pyNorm "cases" "py")
  let leanCs ← IO.ofExcept (reqArr leanNorm "cases" "lean")
  let cDiffs ← IO.ofExcept (compareRowArrays "resource-compare" "cases" pyCs leanCs)
  diffs := diffs ++ cDiffs
  let rep : GenericParityReport := {
    stage := "resource-compare", stageKind := "resource-compare", equal := diffs.isEmpty,
    python := pyNorm.setObjVal! "passed" (toJson pyOk),
    lean := leanNorm.setObjVal! "passed" (toJson leanOk),
    differences := diffs
  }
  reportGenericOutcome absOut rep s!"equal={rep.equal}, pyOk={pyOk}, leanOk={leanOk}, cases={leanCs.size}" mutateLean? inputOverrides

/-- Determine which compiled Lean binaries a parity-check stage relies on (verified before running). -/
private def parityStageLeanBins (stage : String) : List LeanBinRef :=
  if (coverageStageFiles stage).isSome || stage == "coverage" || stage == "coverage-views" then
    [binFormalSuite, binCoverageDiff]
  else if stage == "resource-compare" then
    [binFormalSuite]
  else if (independentStageScript stage).isSome then
    [binFormalSuite, binDesugarDiff, binBuiltinCheck, binCoverageDiff,
     binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll, binIntervalDiff]
  else
    match (fastStages ++ fullOnlyStages ++ localComparisonStages).find? (·.name == stage) with
    | some spec => spec.requiredLeanBins
    | none => []

private def resolveParitySolver (roots : RepoRoots) (storeOpt? : Option System.FilePath) : IO (System.FilePath × System.FilePath) := do
  let envCargo ← IO.getEnv "CARGO_TARGET_DIR"
  let cargoBase : System.FilePath ← match envCargo with
    | some s =>
      if !s.isEmpty then toAbsPath (System.FilePath.mk s)
      else match storeOpt? with
        | some st => pure ((← toAbsPath st) / "cargo-target")
        | none => throw (IO.userError "parity-check requires CARGO_TARGET_DIR or --store to locate answer_proof_queries")
    | none =>
      match storeOpt? with
      | some st => pure ((← toAbsPath st) / "cargo-target")
      | none => throw (IO.userError "parity-check requires CARGO_TARGET_DIR or --store to locate answer_proof_queries")
  let procPrefix := roots.processor.toString ++ "/"
  if cargoBase.toString == roots.processor.toString || cargoBase.toString.startsWith procPrefix then
    throw (IO.userError s!"parity-check refused CARGO_TARGET_DIR inside processor repo: {cargoBase}")
  let solver1 := cargoBase / "formal-exchange" / "debug" / "examples" / "answer_proof_queries"
  let solver2 := cargoBase / "debug" / "examples" / "answer_proof_queries"
  let solver ← if (← solver1.pathExists) then pure solver1
    else if (← solver2.pathExists) then pure solver2
    else throw (IO.userError s!"parity-check: answer_proof_queries not found at {solver1} or {solver2}; run proof-rust-build first")
  return (cargoBase, solver)

private def symlinkBundleDesugarDir (srcDesugar dstDesugar : System.FilePath) : IO Unit := do
  let pyScript :=
    "import os, sys\n" ++
    "from pathlib import Path\n" ++
    "src, dst = Path(sys.argv[1]), Path(sys.argv[2])\n" ++
    "dst.mkdir(parents=True, exist_ok=True)\n" ++
    "for item in src.iterdir():\n" ++
    "  t = dst / item.name\n" ++
    "  if item.is_dir():\n" ++
    "    t.mkdir(parents=True, exist_ok=True)\n" ++
    "    for sub in item.iterdir():\n" ++
    "      st = t / sub.name\n" ++
    "      if sub.is_dir():\n" ++
    "        st.mkdir(parents=True, exist_ok=True)\n" ++
    "        for leaf in sub.iterdir():\n" ++
    "          os.symlink(leaf, st / leaf.name)\n" ++
    "      else:\n" ++
    "        os.symlink(sub, st)\n" ++
    "  else:\n" ++
    "    os.symlink(item, t)\n"
  let r ← runSimple { cmd := "python3", args := #["-B", "-c", pyScript, srcDesugar.toString, dstDesugar.toString] }
  if r.exitCode != 0 then
    throw (IO.userError s!"failed to symlink desugar dir {srcDesugar} -> {dstDesugar}: {r.stderr}")

private def compareJsonObjects (stage kind : String) (pyJ leanJ : Json) : GenericParityReport := Id.run do
  let mut diffs : Array ParityDiff := #[]
  match pyJ, leanJ with
  | .obj pObj, .obj lObj =>
    let mut keys : Array String := #[]
    for (k, _) in pObj.toArray do if !keys.contains k then keys := keys.push k
    for (k, _) in lObj.toArray do if !keys.contains k then keys := keys.push k
    keys := keys.qsort (· < ·)
    for k in keys do
      let pv := (pObj.get? k).getD Json.null
      let lv := (lObj.get? k).getD Json.null
      if canonical pv != canonical lv then
        diffs := diffs.push { stage := stage, field := k, pythonValue := pv, leanValue := lv }
  | _, _ =>
    if canonical pyJ != canonical leanJ then
      diffs := diffs.push { stage := stage, field := "root", pythonValue := pyJ, leanValue := leanJ }
  return { stage := stage, stageKind := kind, equal := diffs.isEmpty, python := pyJ, lean := leanJ, differences := diffs }

private partial def stripVolatileJson (j : Json) : Json :=
  match j with
  | .obj kvs =>
    let filtered := kvs.toArray.filterMap fun (k, v) =>
      if k == "elapsedNanos" || k == "checkNanos" || k == "preparationNanos" ||
         k == "elapsed_seconds" || k == "elapsedSeconds" || k == "wallNanos" then
        none
      else if k == "basis" then
        match v with
        | .obj bkvs =>
          let bf := bkvs.toArray.filterMap fun (bk, bv) =>
            if bk == "corpusSha256" || bk == "builtinsSha256" || bk == "stdlibSha256" then none
            else some (bk, stripVolatileJson bv)
          some (k, Json.mkObj bf.toList)
        | _ => some (k, stripVolatileJson v)
      else
        some (k, stripVolatileJson v)
    Json.mkObj filtered.toList
  | .arr xs => Json.arr (xs.map stripVolatileJson)
  | other => other

private def projectSurfaceCheckAll (j : Json) : Json :=
  let s := stripVolatileJson j
  let keys := [
    "version", "inputs", "excludedInputs", "counts", "outcomes",
    "preparationErrors", "tailMatchAgrees", "nonTopRanges", "standardBodies"
  ]
  match s with
  | .obj kvs =>
    Json.mkObj (keys.map fun k => (k, (kvs.get? k).getD Json.null))
  | other => other

private def normalizeSixToolResults (resJ : Json) : Json :=
  match resJ with
  | .obj kvs =>
    let tools := ["desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"]
    Json.mkObj (tools.map fun t =>
      let v := match kvs.get? t with
        | some (.arr xs) =>
          if t == "surfaceCheckAll" then Json.arr (xs.map projectSurfaceCheckAll)
          else Json.arr (xs.map stripVolatileJson)
        | some other => stripVolatileJson other
        | none => Json.null
      (t, v))
  | other => stripVolatileJson other

private def parseAtSelfTestRejections (stdout : String) : Option Nat :=
  (stdout.splitOn "\n").findSome? fun raw =>
    let l := raw.trimAscii.toString
    match l.splitOn " accepted, " with
    | _ :: rest :: _ =>
      match rest.trimAscii.toString.splitOn " " with
      | numStr :: _ => numStr.toNat?
      | _ => none
    | _ => none

private def classifyProgramDesugarError (errMsg : String) : String :=
  if errMsg.isEmpty then ""
  else if (errMsg.splitOn "golden programs").length > 1 ||
          (errMsg.splitOn "golden.programs").length > 1 ||
          (errMsg.splitOn "golden definitions").length > 1 ||
          (errMsg.splitOn "golden.definitions").length > 1 ||
          (errMsg.splitOn "desugarDiff").length > 1 ||
          (errMsg.splitOn "program-desugar").length > 1 then
    "manifest-count-mismatch"
  else
    errMsg

/-- Extract sorted `(key, entry, assessment)` rows from a `proof-report.json` file so parity checks
    verify every proof assessment field (including `needed` and `candidateKeyVariants`). -/
private def extractProofAssessments (proofRepPath : System.FilePath) : IO Json := do
  if !(← proofRepPath.pathExists) then
    return Json.str "<MISSING>"
  let j ← readFileStrict proofRepPath
  let runs ← match j.getObjVal? "proofRuns" with
    | .ok (.arr xs) => pure xs
    | _ => return Json.str "<MISSING_PROOF_RUNS>"
  let proj := runs.map fun r =>
    let k := (r.getObjVal? "key").toOption.getD Json.null
    let e := (r.getObjVal? "entry").toOption.getD Json.null
    let a := (r.getObjVal? "assessment").toOption.getD Json.null
    (canonical k ++ "\x00" ++ canonical e, Json.mkObj [("key", k), ("entry", e), ("assessment", a)])
  let sorted := (proj.qsort fun a b => a.1 < b.1).map Prod.snd
  return Json.arr sorted

private def findCatalogStage? (stageName : String) : Option FormalPlan.Catalog.StageSpec :=
  (FormalPlan.Catalog.stagesForProfile "full" ++ FormalPlan.Catalog.localComparisonStages).find?
    (·.name == stageName)

/-- Expand a `Catalog` stage's `cmdTemplate` and `argsTemplate` with explicit template variables,
    rejecting any unexpanded `$` placeholder so Lean parity runs execute the exact Catalog command. -/
private def expandCatalogStageCmd (stageName : String) (vars : List (String × String)) :
    IO (String × Array String) := do
  let some spec := findCatalogStage? stageName
    | throw (IO.userError s!"parity-check: stage '{stageName}' not found in FormalPlan.Catalog")
  let sub (s : String) : IO String := do
    let out := vars.foldl (init := s) fun acc (k, v) => acc.replace k v
    if out.contains '$' then
      throw (IO.userError s!"parity-check [{stageName}]: unexpanded template placeholder in '{out}'")
    return out
  let cmd ← sub spec.cmdTemplate
  let args ← (spec.argsTemplate.toArray).mapM sub
  return (cmd, args)

/-- Hardlink (or copy across filesystems) a list of `(src, dst)` file or directory pairs cleanly. -/
private def stagePairsHardlink (pairs : Array (System.FilePath × System.FilePath)) : IO Unit := do
  if pairs.isEmpty then return
  let py :=
    "import json, os, shutil, sys\nfrom pathlib import Path\n" ++
    "pairs = json.loads(sys.argv[1])\n" ++
    "def link_one(s, d):\n" ++
    "  d.parent.mkdir(parents=True, exist_ok=True)\n" ++
    "  if d.exists() or d.is_symlink(): d.unlink()\n" ++
    "  try: os.link(s, d)\n" ++
    "  except OSError: shutil.copy2(s, d)\n" ++
    "for sp, dp in pairs:\n" ++
    "  s, d = Path(sp), Path(dp)\n" ++
    "  if s.is_dir():\n" ++
    "    for root, _, files in os.walk(s):\n" ++
    "      rel = Path(root).relative_to(s)\n" ++
    "      (d / rel).mkdir(parents=True, exist_ok=True)\n" ++
    "      for fn in files:\n" ++
    "        link_one(Path(root) / fn, d / rel / fn)\n" ++
    "  elif s.is_file():\n" ++
    "    link_one(s, d)\n" ++
    "  else:\n" ++
    "    raise FileNotFoundError(str(s))\n"
  let payload := Json.arr (pairs.map fun (s, d) => Json.arr #[Json.str s.toString, Json.str d.toString])
  let r ← runSimple { cmd := "python3", args := #["-B", "-c", py, payload.compress] }
  if r.exitCode != 0 then
    throw (IO.userError s!"stagePairsHardlink failed: {r.stderr}")

/-- Stage every `formalInputs`, `processorInputs`, and `bundleInputs` declared by `Catalog` for
    `stageName` into `sandboxDir` using hardlinks (0 extra bytes). -/
private def stageCatalogSandbox (stageName : String) (roots : RepoRoots)
    (bundleDir? : Option System.FilePath) (sandboxDir : System.FilePath)
    (skipFormalRels : List String := []) (skipBundleRels : List String := []) : IO Unit := do
  let some spec := findCatalogStage? stageName
    | throw (IO.userError s!"parity-check: stage '{stageName}' not found in FormalPlan.Catalog")
  IO.FS.createDirAll sandboxDir
  let mut pairs : Array (System.FilePath × System.FilePath) := #[]
  for rel in spec.formalInputs do
    if !skipFormalRels.contains rel then
      pairs := pairs.push (roots.formal / rel, sandboxDir / rel)
  for rel in spec.processorInputs do
    pairs := pairs.push (roots.processor / rel, sandboxDir / "processor" / rel)
  if !spec.bundleInputs.isEmpty then
    let some bDir := bundleDir?
      | throw (IO.userError s!"parity-check [{stageName}]: Catalog requires bundleInputs but --bundle was omitted")
    for rel in spec.bundleInputs do
      if !skipBundleRels.contains rel then
        pairs := pairs.push (bDir / rel, sandboxDir / rel)
  stagePairsHardlink pairs

/-- Collect all source file paths declared by `Catalog` for `stageName` (formal, processor, bundle)
    and compute a fast aggregate SHA-256 fingerprint using `/usr/bin/shasum` so post-run verification
    proves hardlinked sandboxes never mutated the repositories or bundle. -/
private def hashCatalogSources (stageName : String) (roots : RepoRoots)
    (bundleDir? : Option System.FilePath) (extraRoots : Array System.FilePath := #[]) : IO String := do
  let some spec := findCatalogStage? stageName
    | throw (IO.userError s!"parity-check: stage '{stageName}' not found in FormalPlan.Catalog")
  let mut rootsList : Array String := #[]
  for rel in spec.formalInputs do
    rootsList := rootsList.push (roots.formal / rel).toString
  for rel in spec.processorInputs do
    rootsList := rootsList.push (roots.processor / rel).toString
  if let some bDir := bundleDir? then
    for rel in spec.bundleInputs do
      rootsList := rootsList.push (bDir / rel).toString
  for p in extraRoots do
    rootsList := rootsList.push p.toString
  let script :=
    "import hashlib, os, subprocess, sys\nfrom pathlib import Path\n" ++
    "files = []\n" ++
    "for arg in sys.argv[1:]:\n" ++
    "  p = Path(arg)\n" ++
    "  if p.is_file(): files.append(str(p))\n" ++
    "  elif p.is_dir():\n" ++
    "    for r, ds, fs in os.walk(p):\n" ++
    "      ds.sort()\n" ++
    "      for fn in sorted(fs):\n" ++
    "        fp = Path(r) / fn\n" ++
    "        if fp.is_file() and not fp.is_symlink(): files.append(str(fp))\n" ++
    "files.sort()\n" ++
    "h = hashlib.sha256()\n" ++
    "for i in range(0, len(files), 200):\n" ++
    "  chunk = files[i:i+200]\n" ++
    "  res = subprocess.run(['/usr/bin/shasum', '-a', '256', *chunk], capture_output=True, text=True, check=True)\n" ++
    "  h.update(res.stdout.encode('utf-8'))\n" ++
    "print(h.hexdigest())\n"
  let r ← runSimple { cmd := "python3", args := #["-B", "-c", script] ++ rootsList, cwd := some roots.formal }
  if r.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stageName}]: source hash snapshot failed: {r.stderr}")
  return r.stdout.trimAscii.toString

private def verifyCatalogSourcesUnchanged (stageName : String) (roots : RepoRoots)
    (bundleDir? : Option System.FilePath) (beforeDigest : String) (extraRoots : Array System.FilePath := #[]) : IO Unit := do
  let afterDigest ← hashCatalogSources stageName roots bundleDir? extraRoots
  if afterDigest != beforeDigest then
    throw (IO.userError s!"parity-check [{stageName}]: staged source tree or bundle was mutated during parity run (before={beforeDigest}, after={afterDigest})")

private def lastNonEmptyLine (text : String) : String :=
  ((text.splitOn "\n").reverse.find? (fun l => !l.trimAscii.toString.isEmpty) |>.getD "<empty>").trimAscii.toString

private def hasSub (text sub : String) : Bool :=
  (text.splitOn sub).length > 1

/-- Input-side mutations of the Group 4 stages and the failure each side must report for them:
    `(reason label, Python failure text, Lean failure text)`. The texts are the stage's own error
    messages for the mutated fact, so a failure for any other cause never counts as the same reason. -/
def inputMutationReason? (stage spec : String) : Option (String × String × String) :=
  match stage, spec with
  | "certificate-scan", "stale-checkinfer" =>
    some ("certificate-scan-generation-mismatch", "CertificateDraftInfer.lean differs from generated rules",
      "gen-cert-scan: CertificateDraftInfer.lean differs from generated rules")
  | "proof-recheck", "corrupt-catalog" =>
    some ("standard-table-identity-mismatch", "surfaceCheck: corpus standard table identity mismatch",
      "[return-initial]: exit=2 (expected 0): surfaceCheck: corpus standard table identity mismatch")
  | "range-sources", "flip-rust-observed" =>
    some ("rust-acceptance-mismatch", "'host-one'): Rust acceptance differs", "range-sources/host-one: acceptance mismatch")
  | "surface-all", "tamper-expectations" =>
    some ("unexpected-rust-judgment", "effect_violation.bnt', 'program', None): unexpected rust judgment",
      "effect_violation.bnt\",\"kind\":\"program\",\"name\":null}: approved difference rust judgment mismatch")
  | "named-final", "tamper-proof-report" =>
    some ("surface-scope-mismatch", "testdata/acceptance/adt_list_sum.bnt'): surface proof scope differs",
      "named-final: shard excluded/outside input (golden, testdata/acceptance/adt_list_sum.bnt) has non-null surface run")
  | "named-final", "tamper-desugar-report" =>
    some ("desugar-count-mismatch", "golden: desugar programs: expected",
      "named-final: staged program-desugar failed: golden: desugar programs: expected")
  | "interval-collect", "corrupt-interval-header" =>
    some ("interval-header-mismatch", "AssertionError: source headers differ",
      "interval-manifest.json: source headers differ ({\"excludedModuleKinds\":[\"Prelude\",\"Stdlib\"],\"kind\":\"interval-source-manifest\",\"scope\":\"sourceModules\",\"version\":999}")
  | "interval", "tamper-rust-interval-body" =>
    some ("interval-body-mismatch", "('source-point', 1, 0, 'intervalDiff: mode=analyze matched=false",
      "[interval:source-point] expected exit 0, got 1")
  | "interval-manifest", "tamper-input-manifest" =>
    some ("input-manifest-hash-mismatch",
      "export input missing or hash differs: coverage/batch4-integer/accepted-builtins.json",
      "export input hash differs: coverage/batch4-integer/accepted-builtins.json")
  | _, _ => none

/-- Classify one side's failure text. Only the needle registered for the applied input mutation
    yields the shared reason label; every other failure keeps a side-specific label. -/
def classifyInputMutationFailure (stage : String) (mutateInput? : Option String) (side text : String) : String :=
  let other := s!"{side}-other:{lastNonEmptyLine text}"
  match mutateInput? with
  | none => other
  | some spec =>
    match inputMutationReason? stage spec with
    | some (label, pyNeedle, leanNeedle) =>
      if hasSub text (if side == "python" then pyNeedle else leanNeedle) then label else other
    | none => other

/-- Attach the classified failure reason to a failed side's normalized report. -/
private def withFailureReason (stage : String) (mutateInput? : Option String) (side : String)
    (passed : Bool) (text : String) (j : Json) : Json :=
  if passed then j
  else j.setObjVal! "failureReason" (Json.str (classifyInputMutationFailure stage mutateInput? side text))

/-- Both sides failed for the reason registered for the applied input mutation. -/
def bothFailedForMutation (stage : String) (mutateInput? : Option String)
    (pyPassed leanPassed : Bool) (pyJ leanJ : Json) : Bool :=
  match mutateInput? >>= (inputMutationReason? stage ·) with
  | some (label, _, _) =>
    !pyPassed && !leanPassed &&
    (pyJ.getObjValAs? String "failureReason").toOption == some label &&
    (leanJ.getObjValAs? String "failureReason").toOption == some label
  | none => false

private def runGroup3StageParity (roots : RepoRoots) (suiteExe : System.FilePath) (stage : String)
    (bundleDir : System.FilePath) (outDir : System.FilePath) (storeOpt? : Option System.FilePath)
    (mutateLean? : Option String := none) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let absBundle ← toAbsPath bundleDir
  let srcDesugar := absBundle / "desugar"
  let pyDesugar := absOut / "py-desugar"
  let leanOut := absOut / "lean-out"
  IO.FS.createDirAll leanOut
  let binDir := roots.formal / ".lake" / "build" / "bin"
  let baseEnv : Array (String × Option String) := #[
    ("BENITOITE_REPO", some roots.processor.toString),
    ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
  ]

  -- 1. `p1-scope` (require ALL 10 report files present on BOTH sides)
  if stage == "p1-scope" then
    symlinkBundleDesugarDir srcDesugar pyDesugar
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "tests/p1_scope.py", "--exports", pyDesugar.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let rangeExp := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources" / "expected.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["p1-scope", "--formal-root", roots.formal.toString, "--exports", srcDesugar.toString,
        "--range-expected", rangeExp.toString, "--output", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let mut pyFields : List (String × Json) := [("passed", Json.bool (pyR.exitCode == 0))]
    let mut leanFields : List (String × Json) := [("passed", Json.bool (leanR.exitCode == 0))]
    let rels := ["p1-scope-named.json", "range-source-comparison/p1-scope.json"] ++
      (["b3", "blocks", "g2", "g3", "k3", "k4", "m1", "t3"].map fun p => s!"batch3/{p}/p1-scope.json")
    for rel in rels do
      let pyVal ← if (← (pyDesugar / rel).pathExists) then readFileStrict (pyDesugar / rel) else pure (Json.str "<MISSING>")
      let leanVal ← if (← (leanOut / rel).pathExists) then readFileStrict (leanOut / rel) else pure (Json.str "<MISSING>")
      pyFields := pyFields ++ [(rel, pyVal)]
      leanFields := leanFields ++ [(rel, leanVal)]
    let rep := compareJsonObjects stage "p1-scope" (Json.mkObj pyFields) (Json.mkObj leanFields)
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}, reports={rels.length}" mutateLean?

  -- 2. `result-annotations`
  if stage == "result-annotations" then
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "tests/test_result_annotations.py", (binDir / "surfaceCheck").toString, srcDesugar.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanRepP := leanOut / "result-annotations.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["result-annotations", "--exports", srcDesugar.toString, "--work", (leanOut / "work").toString, "--output", leanRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let pyCases := (pyR.stdout.splitOn "\n").filter (fun l => (l.splitOn ": ").length > 1) |>.map (fun l => (l.splitOn ": ").head!.trimAscii.toString)
    let leanCases ← if (← leanRepP.pathExists) then do
      let j ← readFileStrict leanRepP
      match j.getObjVal? "cases" with
      | .ok (.arr xs) => pure (xs.toList.filterMap (fun x => (x.getObjValAs? String "name").toOption))
      | _ => pure []
    else pure []
    let pyJ := Json.mkObj [("passed", Json.bool (pyR.exitCode == 0)), ("caseCount", toJson pyCases.length), ("cases", toJson pyCases)]
    let leanJ := Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("caseCount", toJson leanCases.length), ("cases", toJson leanCases)]
    let rep := compareJsonObjects stage "result-annotations" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}, cases={pyCases.length}/{leanCases.length}" mutateLean?

  -- 3. `named-accessor-range` (parse actual per-case stdout `<name>: <rc> <json>`)
  if stage == "named-accessor-range" then
    let pyR ← runSimple {
      cmd := "python3", args := #["-I", "tests/test_named_exchange.py", "--entry-exports", srcDesugar.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanRepP := leanOut / "named-accessor-range.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["named-accessor-range", "--exports", srcDesugar.toString, "--work", (leanOut / "work").toString, "--output", leanRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let mut pyCases : Array Json := #[]
    for raw in pyR.stdout.splitOn "\n" do
      let l := raw.trimAscii.toString
      if l.isEmpty then continue
      match l.splitOn ": " with
      | nm :: rest =>
        let rhs := String.intercalate ": " rest
        match rhs.splitOn " " with
        | rcStr :: jParts =>
          let jStr := String.intercalate " " jParts
          let resJ := (parseStrict jStr).toOption.getD (Json.str jStr)
          let rcN := rcStr.toNat?.getD 999
          pyCases := pyCases.push (Json.mkObj [("name", Json.str nm), ("exit", toJson rcN), ("result", resJ)])
        | _ => pure ()
      | _ => pure ()
    let pyCasesSorted := pyCases.qsort (fun a b => canonical a < canonical b)
    let leanCases ← if (← leanRepP.pathExists) then do
      let j ← readFileStrict leanRepP
      match j.getObjVal? "cases" with
      | .ok (.arr xs) =>
        let norm := xs.map fun c => Json.mkObj [
          ("name", (c.getObjVal? "input").toOption.getD Json.null),
          ("exit", (c.getObjVal? "exit").toOption.getD Json.null),
          ("result", (c.getObjVal? "result").toOption.getD Json.null)
        ]
        pure (norm.qsort (fun a b => canonical a < canonical b))
      | _ => pure #[]
    else pure #[]
    let pyJ := Json.mkObj [("passed", Json.bool (pyR.exitCode == 0)), ("caseCount", toJson pyCasesSorted.size), ("cases", Json.arr pyCasesSorted)]
    let leanJ := Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("caseCount", toJson leanCases.size), ("cases", Json.arr leanCases)]
    let rep := compareJsonObjects stage "named-accessor-range" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}, cases={pyCasesSorted.size}/{leanCases.size}" mutateLean?

  -- 4. `refinement-plain` (capture and compare actual `desugarDiff` report `golden` + `mismatches`)
  if stage == "refinement-plain" then
    let pyCapture := absOut / "py-refinement-report.json"
    let pyWrap :=
      "import json, runpy, subprocess, sys\nfrom pathlib import Path\n" ++
      "formal, exp_dir, out_rep = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])\n" ++
      "orig_run = subprocess.run\n" ++
      "captured = None\n" ++
      "def wrap_run(cmd, *a, **kw):\n" ++
      "  global captured\n" ++
      "  res = orig_run(cmd, *a, **kw)\n" ++
      "  if isinstance(cmd, (list, tuple)) and cmd and Path(str(cmd[0])).name == 'desugarDiff':\n" ++
      "    rp = Path(str(cmd[-1]))\n" ++
      "    if rp.is_file(): captured = json.loads(rp.read_bytes())\n" ++
      "  return res\n" ++
      "subprocess.run = wrap_run\n" ++
      "ns = runpy.run_path(str(formal / 'tests/test_named_exchange.py'))\n" ++
      "ok = True\n" ++
      "try:\n" ++
      "  ns['check_plain_erasure'](exp_dir)\n" ++
      "except Exception as e:\n" ++
      "  ok = False\n" ++
      "  print(str(e), file=sys.stderr)\n" ++
      "out_rep.write_text(json.dumps({'passed': ok, 'report': captured}, indent=2) + '\\n', encoding='utf-8')\n" ++
      "sys.exit(0 if ok else 1)\n"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "-c", pyWrap, roots.formal.toString, (srcDesugar / "refinement-check-core").toString, pyCapture.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanRepP := leanOut / "refinement-plain.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["refinement-plain", "--exports", (srcDesugar / "refinement-check-core").toString, "--work", (leanOut / "work").toString, "--output", leanRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let pyWrapJ ← if (← pyCapture.pathExists) then readFileStrict pyCapture else pure (Json.mkObj [])
    let pyRepJ := (pyWrapJ.getObjVal? "report").toOption.getD Json.null
    let leanWrapJ ← if (← leanRepP.pathExists) then readFileStrict leanRepP else pure (Json.mkObj [])
    let leanRepJ := (leanWrapJ.getObjVal? "report").toOption.getD Json.null
    let pyJ := Json.mkObj [
      ("passed", Json.bool (pyR.exitCode == 0)),
      ("golden", (pyRepJ.getObjVal? "golden").toOption.getD Json.null),
      ("mismatches", (pyRepJ.getObjVal? "mismatches").toOption.getD Json.null)
    ]
    let leanJ := Json.mkObj [
      ("passed", Json.bool (leanR.exitCode == 0)),
      ("golden", (leanRepJ.getObjVal? "golden").toOption.getD Json.null),
      ("mismatches", (leanRepJ.getObjVal? "mismatches").toOption.getD Json.null)
    ]
    let rep := compareJsonObjects stage "refinement-plain" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 5. `at-entry` & `at-runtime` (also compare `selfTestRejections=22` on `at-entry`)
  if stage == "at-entry" || stage == "at-runtime" then
    symlinkBundleDesugarDir (srcDesugar / stage) (pyDesugar / stage)
    let pyArgs := if stage == "at-entry"
      then #["-B", "exchange/desugar_export/check_at.py", (pyDesugar / stage).toString, "--self-test"]
      else #["-B", "exchange/desugar_export/check_at.py", (pyDesugar / stage).toString]
    let pyR ← runSimple { cmd := "python3", args := pyArgs, cwd := some roots.formal, env := baseEnv }
    let leanRepP := leanOut / s!"{stage}.json"
    let leanArgs := #["at-check", "--exports", (srcDesugar / stage).toString, "--work", leanOut.toString, "--output", leanRepP.toString] ++
      (if stage == "at-entry" then #["--self-test"] else #[])
    let leanR ← runSimple { cmd := suiteExe.toString, args := leanArgs, cwd := some roots.formal, env := baseEnv }
    applyLeanMutation leanOut mutateLean?
    let extractAtSummary (passed : Bool) (repPath : System.FilePath) (stRej? : Option Nat) : IO Json := do
      if !(← repPath.pathExists) then
        return Json.mkObj ([("passed", Json.bool passed)] ++ (if stage == "at-entry" then [("selfTestRejections", toJson stRej?)] else []))
      let j ← readFileStrict repPath
      let cases ← match j.getObjVal? "cases" with
        | .ok (.arr xs) => pure xs
        | _ => match j with | .arr xs => pure xs | _ => pure #[]
      let norm := cases.map fun c => Json.mkObj [
        ("name", (c.getObjVal? "name").toOption.getD Json.null),
        ("definitions", (c.getObjVal? "definitions").toOption.getD Json.null),
        ("atOccurrences", (c.getObjVal? "atOccurrences").toOption.getD Json.null)
      ]
      let rejVal := match stRej? with
        | some n => some n
        | none => (j.getObjValAs? Nat "selfTestRejections").toOption
      let extra := if stage == "at-entry" then [("selfTestRejections", toJson rejVal)] else []
      return Json.mkObj ([("passed", Json.bool passed), ("cases", Json.arr norm)] ++ extra)
    let pyJ ← extractAtSummary (pyR.exitCode == 0) (pyDesugar / stage / "at-correspondence-report.json") (parseAtSelfTestRejections pyR.stdout)
    let leanJ ← extractAtSummary (leanR.exitCode == 0) leanRepP none
    let rep := compareJsonObjects stage "at-correspondence" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 6. `entry-acceptance`
  if stage == "entry-acceptance" then
    let (cargoBase, solver) ← resolveParitySolver roots storeOpt?
    let pyOut := absOut / "py-entry-out"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "tests/test_entry_acceptance.py", (srcDesugar / "entry-acceptance").toString, pyOut.toString, solver.toString],
      cwd := some roots.formal,
      env := baseEnv ++ #[("CARGO_TARGET_DIR", some cargoBase.toString)]
    }
    let casesP := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "entry-acceptance" / "cases.json"
    let controlsP := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "entry-acceptance" / "controls.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["entry-acceptance", "--formal-root", roots.formal.toString, "--exports", (srcDesugar / "entry-acceptance").toString,
        "--cases", casesP.toString, "--controls", controlsP.toString,
        "--solver", solver.toString, "--output", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let pyRes ← if (← (pyOut / "result.json").pathExists) then readFileStrict (pyOut / "result.json") else pure (Json.str "<MISSING>")
    let leanRes ← if (← (leanOut / "result.json").pathExists) then readFileStrict (leanOut / "result.json") else pure (Json.str "<MISSING>")
    -- Compute Python per-case proof assessments (`needed`, `candidateKeyVariants`, etc.) from disk artifacts
    let pyAssScript :=
      "import json, sys\nfrom pathlib import Path\n" ++
      "formal, py_out = Path(sys.argv[1]), Path(sys.argv[2])\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp\n" ++
      "res = json.loads((py_out / 'result.json').read_bytes())\n" ++
      "out = {}\n" ++
      "for nm, val in sorted(res.items()):\n" ++
      "  if not (isinstance(val, list) and val and val[0] == 'matched'): continue\n" ++
      "  cdir = py_out / nm\n" ++
      "  history, answered = [], []\n" ++
      "  n = 1\n" ++
      "  while (cdir / f'queries-{n}' / 'queries.json').is_file() and (cdir / f'responses-{n}.json').is_file():\n" ++
      "    qdoc = json.loads((cdir / f'queries-{n}' / 'queries.json').read_bytes())\n" ++
      "    rdoc = json.loads((cdir / f'responses-{n}.json').read_bytes())\n" ++
      "    qrows = qdoc['queryRows']\n" ++
      "    history.extend(qrows)\n" ++
      "    qmap = {fp._query_identity(q): q for q in qrows}\n" ++
      "    for a in rdoc['responses']:\n" ++
      "      q = qmap[fp._query_identity(a)]\n" ++
      "      st = 'comparisonStepsExhausted' if (a['status'] == 'stopped' and a['reason'] in fp._COMPARISON_STOP_REASONS) else a['status']\n" ++
      "      answered.append(((fp._query_identity(q), fp._query_context(q)), st, a['usedOperations'], q['productionLimit']))\n" ++
      "    n += 1\n" ++
      "  final_p = cdir / f'recheck-{n-1}.json' if n > 1 else cdir / 'original.json'\n" ++
      "  final_doc = json.loads(final_p.read_bytes())\n" ++
      "  ass = fp._proof_assessment(history, answered, final_doc['proofExchange'], None, p1=True)\n" ++
      "  out[nm] = [ass]\n" ++
      "print(json.dumps(out))\n"
    let pyAss ← if pyR.exitCode == 0 && (← (pyOut / "result.json").pathExists) then do
      let pa ← runSimple {
        cmd := "python3", args := #["-B", "-c", pyAssScript, roots.formal.toString, pyOut.toString],
        cwd := some roots.formal, env := baseEnv
      }
      if pa.exitCode != 0 then
        throw (IO.userError s!"parity-check [entry-acceptance]: python assessment extraction failed: {pa.stderr}")
      IO.ofExcept (parseStrict pa.stdout)
    else pure (Json.str "<MISSING>")
    let leanAss ← if (← (leanOut / "assessments.json").pathExists) then readFileStrict (leanOut / "assessments.json") else pure (Json.str "<MISSING>")
    let pyJ := Json.mkObj [("passed", Json.bool (pyR.exitCode == 0)), ("results", pyRes), ("proofAssessments", pyAss)]
    let leanJ := Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("results", leanRes), ("proofAssessments", leanAss)]
    let rep := compareJsonObjects stage "entry-acceptance" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 7. `batch5` (compare all 6 tool `results` stripped of timing/basis SHAs)
  if stage == "batch5" then
    symlinkBundleDesugarDir (srcDesugar / "batch5") (pyDesugar / "batch5")
    let pyRepP := absOut / "py-batch5-results.json"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "tests/test_batch5_exchange.py", "--rust-dir", (pyDesugar / "batch5").toString, "--report", pyRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanRepP := leanOut / "exchange-results.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["batch5", "--formal-root", roots.formal.toString, "--rust-dir", (srcDesugar / "batch5").toString,
        "--work", leanOut.toString, "--output", leanRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let extractB5 (passed : Bool) (p : System.FilePath) : IO Json := do
      if !(← p.pathExists) then return Json.mkObj [("passed", Json.bool passed), ("report", Json.str "<MISSING>")]
      let j ← readFileStrict p
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("inputs", (j.getObjVal? "inputs").toOption.getD Json.null),
        ("formatted", (j.getObjVal? "formatted").toOption.getD Json.null),
        ("formattedString", (j.getObjVal? "formattedString").toOption.getD Json.null),
        ("formattedStringFallback", (j.getObjVal? "formattedStringFallback").toOption.getD Json.null),
        ("formatHeads", (j.getObjVal? "formatHeads").toOption.getD Json.null),
        ("results", normalizeSixToolResults ((j.getObjVal? "results").toOption.getD Json.null))
      ]
    let pyJ ← extractB5 (pyR.exitCode == 0) pyRepP
    let leanJ ← extractB5 (leanR.exitCode == 0) leanRepP
    let rep := compareJsonObjects stage "batch5" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 8. `program-desugar`, `program-builtins`, `program-coverage`
  if stage == "program-desugar" || stage == "program-builtins" || stage == "program-coverage" then
    let pyWork := absOut / "py-prog"
    IO.FS.createDirAll (pyWork / "data" / "desugar")
    for role in ["corpus", "builtins", "stdlib", "coverage"] do
      let _ ← runSimple { cmd := "ln", args := #["-s", (srcDesugar / s!"named-programs-{role}.json").toString, (pyWork / "data" / "desugar" / s!"named-programs-{role}.json").toString] }
    let pyScript :=
      "import json, subprocess, sys\n" ++
      "from pathlib import Path\n" ++
      "formal, stage, work = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp\n" ++
      "cfg = dict(exchangeVersions=fp._DOCUMENT_VERSIONS, proofSteps=dict(value=100000), timeoutSeconds=fp._TIMEOUTS, proofExchange=dict(maxRounds=2, proofMultiplier=10))\n" ++
      "desugar = work / 'data' / 'desugar'\n" ++
      "fp._program_scope(desugar, cfg)\n" ++
      "bin_dir = formal / '.lake' / 'build' / 'bin'\n" ++
      "sc = desugar / 'p1-scope'\n" ++
      "if stage == 'program-desugar':\n" ++
      "  rep = desugar / 'report.json'\n" ++
      "  argv = [str(bin_dir / 'desugarDiff'), str(sc / 'named-programs-corpus.json'), str(sc / 'named-programs-builtins.json'), str(sc / 'named-programs-stdlib.json'), str(rep)]\n" ++
      "elif stage == 'program-builtins':\n" ++
      "  rep = desugar / 'builtin-report.json'\n" ++
      "  argv = [str(bin_dir / 'builtinCheck'), str(sc / 'named-programs-corpus.json'), str(sc / 'named-programs-builtins.json'), str(sc / 'named-programs-stdlib.json'), str(rep)]\n" ++
      "else:\n" ++
      "  rep = desugar / 'named-programs-coverage-report.json'\n" ++
      "  argv = [str(bin_dir / 'coverageProgramDiff'), str(sc / 'named-programs-coverage.json'), str(sc / 'named-programs-builtins.json'), str(rep)]\n" ++
      "p = subprocess.run(argv, capture_output=True, text=True, timeout=600)\n" ++
      "log = work / 'stage.log'\n" ++
      "log.write_text(p.stdout + p.stderr)\n" ++
      "child = {'stage': stage, 'artifact': {'path': 'stage.log'}, 'exit': {'code': p.returncode}}\n" ++
      "gate_ok = (p.returncode == 0)\n" ++
      "gate_err = ''\n" ++
      "captured_expected = None\n" ++
      "outs = json.loads((sc / 'outside-inputs.json').read_bytes())\n" ++
      "if stage == 'program-desugar':\n" ++
      "  import runpy as _runpy\n" ++
      "  _cn = _runpy.run_path(str(formal / 'exchange/desugar_export/check_named.py'))\n" ++
      "  _man = _cn['read'](_cn['MANIFEST'])\n" ++
      "  _progs = _man['programs']\n" ++
      "  _rem = {(r['group'], r['input']): sorted(r['names']) for r in outs.get('inputs', []) if r.get('names')}\n" ++
      "  _fixed = {k: sorted(v) for k, v in _cn['P1_SCOPE']['expected_inputs'](_progs, _man.get('p1OutsideByGroup')).items() if v}\n" ++
      "  if _rem != _fixed:\n" ++
      "    gate_ok = False\n" ++
      "    gate_err = f'removed P1 inputs differ from fixed manifest: {len(_rem)} vs {len(_fixed)}'\n" ++
      "  _exp = {}\n" ++
      "  for _grp in ('golden', 'random'):\n" ++
      "    _defs = dict(matched=0, mismatched=0, outside=0, excluded=0)\n" ++
      "    _inps = dict(_defs)\n" ++
      "    for _e in _progs:\n" ++
      "      if _e['group'] != _grp: continue\n" ++
      "      if (_e['group'], _e['name']) in _rem:\n" ++
      "        _inps['outside'] += 1\n" ++
      "        _defs['outside'] += _e['definitions']\n" ++
      "        continue\n" ++
      "      _sc = _e['scopes']\n" ++
      "      _o = _sc.get('outOfScope', 0)\n" ++
      "      _defs['outside'] += _o\n" ++
      "      _defs['matched'] += _e['definitions'] - _o\n" ++
      "      if _e.get('excluded'): _inps['excluded'] += 1\n" ++
      "      elif _o or not _e['definitions']: _inps['outside'] += 1\n" ++
      "      else: _inps['matched'] += 1\n" ++
      "    _exp[_grp] = dict(programs=_inps, definitions=_defs)\n" ++
      "  captured_expected = _exp\n" ++
      "if gate_ok:\n" ++
      "  try:\n" ++
      "    fp._check_gate(stage, work, child)\n" ++
      "  except Exception as e:\n" ++
      "    gate_ok = False\n" ++
      "    gate_err = str(e)\n" ++
      "else:\n" ++
      "  gate_err = f'exit {p.returncode}'\n" ++
      "out = json.loads(rep.read_bytes()) if rep.is_file() else {}\n" ++
      "for r in ('corpus', 'builtins', 'stdlib', 'coverage'):\n" ++
      "  f = sc / f'named-programs-{r}.json'\n" ++
      "  if f.exists(): f.unlink()\n" ++
      "summary = {'passed': gate_ok, 'outsideInputs': outs}\n" ++
      "if stage == 'program-desugar':\n" ++
      "  summary.update({'expected': captured_expected, 'golden': out.get('golden'), 'random': out.get('random'), 'mismatchCount': len(out.get('mismatches', []))})\n" ++
      "elif stage == 'program-builtins':\n" ++
      "  summary.update({'checkedInputs': out.get('checkedInputs'), 'errorCount': len(out.get('errors', [])), 'summaryMismatchCount': out.get('summaryMismatchCount'), 'nonconvergedCount': out.get('nonconvergedCount')})\n" ++
      "else:\n" ++
      "  summary.update({'cases': out.get('cases'), 'matched': out.get('matched'), 'mismatched': out.get('mismatched'), 'fuelExhausted': out.get('fuelExhausted')})\n" ++
      "print(json.dumps(summary))\n"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "-c", pyScript, roots.formal.toString, stage, pyWork.toString],
      cwd := some roots.formal, env := baseEnv
    }
    if pyR.exitCode != 0 then throw (IO.userError s!"parity-check [{stage}]: python helper failed: {pyR.stderr}")
    let pyRaw ← IO.ofExcept (parseStrict pyR.stdout)
    let leanRepP := leanOut / "report.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["program-stage", "--formal-root", roots.formal.toString, "--stage", stage,
        "--desugar", srcDesugar.toString, "--work", leanOut.toString, "--output", leanRepP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let leanOutInputs ← if (← (leanOut / "p1-scope" / "outside-inputs.json").pathExists) then readFileStrict (leanOut / "p1-scope" / "outside-inputs.json") else pure (Json.str "<MISSING>")
    let leanRaw ← if (← leanRepP.pathExists) then readFileStrict leanRepP else pure (Json.mkObj [("report", Json.str "<MISSING>")])
    let pyPassed ← IO.ofExcept (reqBool pyRaw "passed" "py program-stage")
    let leanPassed := leanR.exitCode == 0
    if stage == "program-desugar" then
      let gateSumP := leanOut / "gate-summary.json"
      let gateSum ← if (← gateSumP.pathExists) then readFileStrict gateSumP else pure (Json.mkObj [("gateSummary", Json.str "<MISSING>")])
      let pyJ := Json.mkObj [
        ("passed", Json.bool pyPassed),
        ("outsideInputs", (pyRaw.getObjVal? "outsideInputs").toOption.getD (Json.str "<MISSING>")),
        ("expected", (pyRaw.getObjVal? "expected").toOption.getD (Json.str "<MISSING>")),
        ("golden", (pyRaw.getObjVal? "golden").toOption.getD (Json.str "<MISSING>")),
        ("random", (pyRaw.getObjVal? "random").toOption.getD (Json.str "<MISSING>")),
        ("mismatchCount", (pyRaw.getObjVal? "mismatchCount").toOption.getD (Json.str "<MISSING>"))
      ]
      let leanJ := Json.mkObj [
        ("passed", Json.bool leanPassed),
        ("outsideInputs", leanOutInputs),
        ("expected", (gateSum.getObjVal? "expected").toOption.getD (Json.str "<MISSING>")),
        ("golden", (leanRaw.getObjVal? "golden").toOption.getD (Json.str "<MISSING>")),
        ("random", (leanRaw.getObjVal? "random").toOption.getD (Json.str "<MISSING>")),
        ("mismatchCount", toJson (match leanRaw.getObjVal? "mismatches" with | .ok (.arr xs) => xs.size | _ => 0))
      ]
      let rep0 := compareJsonObjects stage stage pyJ leanJ
      let bothFail := !pyPassed && !leanPassed && rep0.equal
      let rep := { rep0 with bothFailedSameReason := bothFail }
      return ← reportGenericOutcome absOut rep s!"pyPassed={pyPassed}, leanPassed={leanPassed}" mutateLean?
    else
      let leanExtra : List (String × Json) :=
        if stage == "program-builtins" then [
          ("checkedInputs", (leanRaw.getObjVal? "checkedInputs").toOption.getD (Json.str "<MISSING>")),
          ("errorCount", toJson (match leanRaw.getObjVal? "errors" with | .ok (.arr xs) => xs.size | _ => 0)),
          ("summaryMismatchCount", (leanRaw.getObjVal? "summaryMismatchCount").toOption.getD (Json.str "<MISSING>")),
          ("nonconvergedCount", (leanRaw.getObjVal? "nonconvergedCount").toOption.getD (Json.str "<MISSING>"))
        ]
        else [
          ("cases", (leanRaw.getObjVal? "cases").toOption.getD (Json.str "<MISSING>")),
          ("matched", (leanRaw.getObjVal? "matched").toOption.getD (Json.str "<MISSING>")),
          ("mismatched", (leanRaw.getObjVal? "mismatched").toOption.getD (Json.str "<MISSING>")),
          ("fuelExhausted", (leanRaw.getObjVal? "fuelExhausted").toOption.getD (Json.str "<MISSING>"))
        ]
      let leanJ := Json.mkObj ([("passed", Json.bool leanPassed), ("outsideInputs", leanOutInputs)] ++ leanExtra)
      let rep := compareJsonObjects stage stage pyRaw leanJ
      return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean?

  -- 9. Per-input sharded stages (`desugar`, `builtins`, `coverage-program`)
  --    Mixed sample MUST include normal + excluded + p1Outside + emptyCoverage inputs + full-corpus inventory!
  --    Substantive `passed` is computed independently on both sides from the sample classification:
  --    every normal input must be `matched`, and mismatches must be confined to the sampled excluded/outside/empty inputs.
  if stage == "desugar" || stage == "builtins" || stage == "coverage-program" then
    let pyWork := absOut / "py-shard"
    IO.FS.createDirAll pyWork
    let filterFile := absOut / "filter-keys.txt"
    let classFile := absOut / "sample-classes.json"
    let pyScript :=
      "import json, runpy, sys\n" ++
      "from pathlib import Path\n" ++
      "formal, stage, desugar, py_work, filter_file, class_file = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5]), Path(sys.argv[6])\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp\n" ++
      "p1 = runpy.run_path(str(formal / 'tests/p1_scope.py'))\n" ++
      "cat = json.loads((formal / 'Benitoite/Exchange/standard/catalog.json').read_bytes())\n" ++
      "outside_names = {n for n in cat.get('outside', [])}\n" ++
      "b_doc = json.loads((desugar / 'named-programs-builtins.json').read_bytes())\n" ++
      "s_doc = json.loads((desugar / 'named-programs-stdlib.json').read_bytes())\n" ++
      "cov_doc = json.loads((desugar / 'named-programs-coverage.json').read_bytes())\n" ++
      "c_doc = json.loads((desugar / 'named-programs-corpus.json').read_bytes())\n" ++
      "b_idx = {(r['group'], r['name']): r for r in b_doc['inputs']}\n" ++
      "s_idx = {(r['group'], r['name']): r for r in s_doc['inputs']}\n" ++
      "cov_counts = {(r['group'], r['name']): len(r['matches']) + len(r['bindings']) for r in cov_doc['inputs']}\n" ++
      "ref_fn = fp._scope([c_doc, b_doc, s_doc])\n" ++
      "inv_total = 0; inv_excl = 0; inv_out = 0; inv_empty_cov = 0\n" ++
      "normal_g, normal_r, excl_k, out_k, empty_k = [], [], [], [], []\n" ++
      "for row in c_doc['inputs']:\n" ++
      "  key = (row['group'], row['name'])\n" ++
      "  inv_total += 1\n" ++
      "  is_excl = bool(row.get('excluded'))\n" ++
      "  is_out = (not is_excl) and bool(ref_fn(b_idx[key], s_idx[key]))\n" ++
      "  c_cnt = cov_counts.get(key, 0)\n" ++
      "  if is_excl:\n" ++
      "    inv_excl += 1\n" ++
      "    if len(excl_k) < 2: excl_k.append(key)\n" ++
      "  elif is_out:\n" ++
      "    inv_out += 1\n" ++
      "    if len(out_k) < 2: out_k.append(key)\n" ++
      "  elif stage == 'coverage-program' and c_cnt == 0:\n" ++
      "    inv_empty_cov += 1\n" ++
      "    if len(empty_k) < 2: empty_k.append(key)\n" ++
      "  else:\n" ++
      "    if c_cnt == 0 and len(empty_k) < 2:\n" ++
      "      empty_k.append(key)\n" ++
      "    elif c_cnt > 0 and row.get('definitions'):\n" ++
      "      if key[0] == 'golden' and len(normal_g) < 4: normal_g.append(key)\n" ++
      "      elif key[0] == 'random' and len(normal_r) < 2: normal_r.append(key)\n" ++
      "picked = []\n" ++
      "for k in normal_g + normal_r + excl_k + out_k + empty_k:\n" ++
      "  if k not in picked: picked.append(k)\n" ++
      "exp_mis_pairs = set(excl_k + out_k + (empty_k if stage == 'coverage-program' else []))\n" ++
      "normal_strs = sorted(f'{g}/{n}' for g, n in picked if (g, n) not in exp_mis_pairs)\n" ++
      "exp_mis_strs = sorted(f'{g}/{n}' for g, n in picked if (g, n) in exp_mis_pairs)\n" ++
      "filter_file.write_text('\\n'.join(f'{g}/{n}' for g, n in picked) + '\\n')\n" ++
      "class_file.write_text(json.dumps({'normal': normal_strs, 'expectedMismatch': exp_mis_strs}, indent=2) + '\\n')\n" ++
      "keys = [dict(group=g, input=n) for g, n in picked]\n" ++
      "roles = ('coverage', 'builtins') if stage == 'coverage-program' else ('corpus', 'builtins', 'stdlib')\n" ++
      "sources = []\n" ++
      "for role in roles:\n" ++
      "  doc = {'corpus': c_doc, 'builtins': b_doc, 'stdlib': s_doc, 'coverage': cov_doc}[role]\n" ++
      "  full_idx = {(r['group'], r['name']): r for r in doc['inputs']}\n" ++
      "  idx = {k: full_idx[k] for k in picked}\n" ++
      "  sub_rows = [idx[k] for k in picked]\n" ++
      "  hdr = dict(doc, inputs=sub_rows)\n" ++
      "  sources.append((hdr, idx, 'inputs'))\n" ++
      "unit = {'stage': stage, 'first': 0, 'last': len(keys), 'keys': keys, 'rowKeys': [dict(k, kind='program', name=None) for k in keys]}\n" ++
      "exe = formal / '.lake/build/bin' / fp._COMPARISON_TOOLS[stage]\n" ++
      "rows_out, _ = fp._compare_shard(py_work, unit, sources, exe, 60)\n" ++
      "items = sorted([{'group': r['key']['group'], 'name': r['key']['input'], 'comparison': r['comparison'], 'leanStatus': r['lean']['status']} for r in rows_out], key=lambda x: (x['group'], x['name']))\n" ++
      "matched = sum(1 for x in items if x['comparison'] == 'matched')\n" ++
      "mismatched = len(items) - matched\n" ++
      "normal_set, exp_mis_set = set(normal_strs), set(exp_mis_strs)\n" ++
      "py_passed = (len(normal_set) > 0 and len(items) == len(picked) and all((x['comparison'] == 'matched') if f\"{x['group']}/{x['name']}\" in normal_set else (f\"{x['group']}/{x['name']}\" in exp_mis_set and x['comparison'] != 'matched') for x in items))\n" ++
      "inv = {'total': inv_total, 'excluded': inv_excl, 'p1Outside': inv_out, 'emptyCoverage': inv_empty_cov}\n" ++
      "print(json.dumps({'passed': py_passed, 'counts': {'matched': matched, 'mismatched': mismatched}, 'inventory': inv, 'items': items}))\n"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", pyScript, roots.formal.toString, stage, srcDesugar.toString, pyWork.toString, filterFile.toString, classFile.toString],
      cwd := some roots.formal, env := baseEnv
    }
    if pyR.exitCode != 0 then throw (IO.userError s!"parity-check [{stage}]: python shard failed: {pyR.stderr}")
    let pyJ ← IO.ofExcept (parseStrict pyR.stdout)
    let clsJ ← readFileStrict classFile
    let normalArr ← IO.ofExcept (reqArr clsJ "normal" "sample-classes")
    let expMisArr ← IO.ofExcept (reqArr clsJ "expectedMismatch" "sample-classes")
    let mut normalSet : Std.HashSet String := {}
    for x in normalArr do normalSet := normalSet.insert (← IO.ofExcept x.getStr?)
    let mut expMisSet : Std.HashSet String := {}
    for x in expMisArr do expMisSet := expMisSet.insert (← IO.ofExcept x.getStr?)
    let leanRepP := leanOut / "report.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["program-shard", "--formal-root", roots.formal.toString, "--stage", stage,
        "--desugar", srcDesugar.toString, "--work", (leanOut / "work").toString,
        "--output", leanRepP.toString, "--per-case-timeout", "60",
        "--filter-keys", filterFile.toString, "--allow-mismatches"],
      cwd := some roots.formal, env := baseEnv
    }
    if leanR.exitCode != 0 then
      throw (IO.userError s!"parity-check [{stage}]: Lean program-shard failed (exit {leanR.exitCode}): {leanR.stderr}")
    applyLeanMutation leanOut mutateLean?
    let leanRaw ← readFileStrict leanRepP
    let leanOkFlag ← IO.ofExcept (reqBool leanRaw "ok" s!"{stage}.lean")
    let leanErrsArr ← IO.ofExcept (reqArr leanRaw "errors" s!"{stage}.lean")
    let leanCountsObj ← IO.ofExcept (reqField leanRaw "counts" s!"{stage}.lean")
    let leanMatchedCnt ← IO.ofExcept (reqNat leanCountsObj "matched" s!"{stage}.lean.counts")
    let leanMismatchedCnt ← IO.ofExcept (reqNat leanCountsObj "mismatched" s!"{stage}.lean.counts")
    let leanInvRaw ← IO.ofExcept (reqField leanRaw "inventory" s!"{stage}.lean")
    let leanInvTotal ← IO.ofExcept (reqNat leanInvRaw "total" s!"{stage}.lean.inventory")
    let leanInvExcl ← IO.ofExcept (reqNat leanInvRaw "excluded" s!"{stage}.lean.inventory")
    let leanInvOut ← IO.ofExcept (reqNat leanInvRaw "p1Outside" s!"{stage}.lean.inventory")
    let leanInvEmp ← IO.ofExcept (reqNat leanInvRaw "emptyCoverage" s!"{stage}.lean.inventory")
    let leanItemsRaw ← IO.ofExcept (reqArr leanRaw "items" s!"{stage}.lean")
    let mut parsedItems : Array (String × String × String × String) := Array.mkEmpty leanItemsRaw.size
    for x in leanItemsRaw do
      let g ← IO.ofExcept (reqStr x "group" s!"{stage}.lean.items")
      let n ← IO.ofExcept (reqStr x "name" s!"{stage}.lean.items")
      let cmp ← IO.ofExcept (reqStr x "comparison" s!"{stage}.lean.items")
      let lst ← IO.ofExcept (reqStr x "leanStatus" s!"{stage}.lean.items")
      parsedItems := parsedItems.push (g, n, cmp, lst)
    let sortedItems := parsedItems.qsort fun a b =>
      a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
    let leanItems := sortedItems.map fun (g, n, cmp, lst) => Json.mkObj [
      ("group", Json.str g), ("name", Json.str n),
      ("comparison", Json.str cmp), ("leanStatus", Json.str lst)
    ]
    let actualMatched := (sortedItems.filter fun it => it.2.2.1 == "matched").size
    let actualMismatched := sortedItems.size - actualMatched
    let allItemsClassifiedOk := sortedItems.all fun (g, n, cmp, _) =>
      let k := s!"{g}/{n}"
      if normalSet.contains k then cmp == "matched"
      else expMisSet.contains k && cmp != "matched"
    let okFieldConsistent := leanOkFlag == (leanMismatchedCnt == 0 && leanErrsArr.isEmpty && leanMatchedCnt > 0)
    let countsConsistent := actualMatched == leanMatchedCnt && actualMismatched == leanMismatchedCnt && leanErrsArr.size == leanMismatchedCnt
    let leanPassed := !normalSet.isEmpty && sortedItems.size == normalSet.size + expMisSet.size &&
      allItemsClassifiedOk && okFieldConsistent && countsConsistent
    let leanInv := Json.mkObj [
      ("total", toJson leanInvTotal), ("excluded", toJson leanInvExcl),
      ("p1Outside", toJson leanInvOut), ("emptyCoverage", toJson leanInvEmp)
    ]
    let leanJ := Json.mkObj [
      ("passed", Json.bool leanPassed),
      ("counts", Json.mkObj [("matched", toJson leanMatchedCnt), ("mismatched", toJson leanMismatchedCnt)]),
      ("inventory", leanInv),
      ("items", Json.arr leanItems)
    ]
    let rep := compareJsonObjects stage s!"shard-{stage}" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={leanPassed}, sampled={leanItems.size}, matched={leanMatchedCnt}, mismatched={leanMismatchedCnt}" mutateLean?

  -- 10. `batch-profile-*` (8 stages; compare all 6 tool `results` stripped of timing/basis SHAs)
  if stage.startsWith "batch-profile-" then
    let prof := (stage.drop "batch-profile-".length).toString
    let needsProof := prof == "g3" || prof == "k4"
    let mut pyEnv := baseEnv
    let mut solverArgs : Array String := #[]
    if needsProof then
      let (cargoBase, solver) ← resolveParitySolver roots storeOpt?
      pyEnv := pyEnv ++ #[("CARGO_TARGET_DIR", some cargoBase.toString)]
      solverArgs := #["--solver", solver.toString]
    symlinkBundleDesugarDir (srcDesugar / "batch3" / prof) (pyDesugar / "batch3" / prof)
    let pyRepP := pyDesugar / "batch3" / s!"{prof}-exchange-results.json"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "exchange/desugar_export/check_batch3.py", "--rust-dir", (pyDesugar / "batch3" / prof).toString, "--report", pyRepP.toString],
      cwd := some roots.formal, env := pyEnv
    }
    let leanRepP := leanOut / s!"{prof}-exchange-results.json"
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["batch-profile", "--formal-root", roots.formal.toString, "--profile", prof,
        "--rust-dir", (srcDesugar / "batch3" / prof).toString,
        "--work", (leanOut / "work").toString, "--output", leanRepP.toString] ++ solverArgs,
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let extractB3 (passed : Bool) (p : System.FilePath) (proofP : System.FilePath) : IO Json := do
      if !(← p.pathExists) then return Json.mkObj [("passed", Json.bool passed), ("report", Json.str "<MISSING>")]
      let j ← readFileStrict p
      let mut baseFields : List (String × Json) := [
        ("passed", Json.bool passed),
        ("inputs", (j.getObjVal? "inputs").toOption.getD Json.null),
        ("definitions", (j.getObjVal? "definitions").toOption.getD Json.null),
        ("surface_checks", (j.getObjVal? "surface_checks").toOption.getD Json.null),
        ("empty_comparisons", (j.getObjVal? "empty_comparisons").toOption.getD Json.null),
        ("files", (j.getObjVal? "files").toOption.getD Json.null),
        ("results", normalizeSixToolResults ((j.getObjVal? "results").toOption.getD Json.null))
      ]
      if needsProof then
        baseFields := baseFields ++ [("proofAssessments", ← extractProofAssessments proofP)]
      return Json.mkObj baseFields
    let pyJ ← extractB3 (pyR.exitCode == 0) pyRepP (pyDesugar / "batch3" / s!"{prof}-proof" / "proof-report.json")
    let leanJ ← extractB3 (leanR.exitCode == 0) leanRepP (leanOut / "work" / s!"{prof}-proof" / "proof-report.json")
    let rep := compareJsonObjects stage "batch-profile" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"profile={prof}, passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 11. `named-input-*` (10 stages; compare `p1Scope`, full `surfaceCheck`, `surfaceCheckAll`, and `proofAssessments`)
  if stage.startsWith "named-input-" then
    let stem := (stage.drop "named-input-".length).toString
    let (cargoBase, solver) ← resolveParitySolver roots storeOpt?
    IO.FS.createDirAll pyDesugar
    for role in ["corpus", "builtins", "stdlib", "coverage"] do
      let srcF := srcDesugar / s!"{stem}-{role}.json"
      if (← srcF.pathExists) then
        let _ ← runSimple { cmd := "ln", args := #["-s", srcF.toString, (pyDesugar / s!"{stem}-{role}.json").toString] }
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "scripts/check/formal_plan.py", "_named-input", pyDesugar.toString, stem],
      cwd := some roots.formal,
      env := baseEnv ++ #[("CARGO_TARGET_DIR", some cargoBase.toString)]
    }
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["named-input", "--formal-root", roots.formal.toString, "--stem", stem,
        "--desugar", srcDesugar.toString, "--solver", solver.toString,
        "--work", (leanOut / "work").toString, "--output", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let extractNI (passed : Bool) (dir : System.FilePath) (proofP : System.FilePath) : IO Json := do
      let p1 ← if (← (dir / s!"p1-scope-{stem}.json").pathExists) then readFileStrict (dir / s!"p1-scope-{stem}.json") else pure (Json.str "<MISSING>")
      let sc ← if (← (dir / s!"{stem}-surfaceCheck-report.json").pathExists) then
        pure (stripVolatileJson (← readFileStrict (dir / s!"{stem}-surfaceCheck-report.json")))
      else pure (Json.str "<MISSING>")
      let sa ← if (← (dir / s!"{stem}-surfaceCheckAll-report.json").pathExists) then
        pure (projectSurfaceCheckAll (← readFileStrict (dir / s!"{stem}-surfaceCheckAll-report.json")))
      else pure (Json.str "<MISSING>")
      let pa ← extractProofAssessments proofP
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("p1Scope", p1),
        ("surfaceCheck", sc),
        ("surfaceCheckAll", sa),
        ("proofAssessments", pa)
      ]
    let pyJ ← extractNI (pyR.exitCode == 0) pyDesugar (pyDesugar / s!"{stem}-proof" / "proof-report.json")
    let leanJ ← extractNI (leanR.exitCode == 0) leanOut (leanOut / "work" / s!"{stem}-proof" / "proof-report.json")
    let rep := compareJsonObjects stage "named-input" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"stem={stem}, passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  throw (IO.userError s!"parity-check stage '{stage}' is not handled by Group 3 runner")

private def isGroup3ParityStage (stage : String) : Bool :=
  stage == "p1-scope" || stage == "result-annotations" || stage == "named-accessor-range" ||
  stage == "refinement-plain" || stage == "at-entry" || stage == "at-runtime" ||
  stage == "entry-acceptance" || stage == "batch5" ||
  stage == "program-desugar" || stage == "program-builtins" || stage == "program-coverage" ||
  stage == "desugar" || stage == "builtins" || stage == "coverage-program" ||
  stage.startsWith "batch-profile-" || stage.startsWith "named-input-"

/-! ### Group 4 parity runners (`standard-check-*`, `range-known-differences`, `range-budget`, `budget-whole-inner`, `record-projection`) -/

private def standardCheckStageConfig (stage : String) : Option (String × String) :=
  match stage with
  | "standard-check-1" => some ("check", "1")
  | "standard-check-2" => some ("check", "2")
  | "standard-check-3" => some ("check", "3")
  | "standard-check-4" => some ("check", "4")
  | "standard-check-5" => some ("check", "5")
  | "standard-check-6" => some ("check", "6")
  | "standard-check-7" => some ("check", "7")
  | "standard-check-8" => some ("check", "8")
  | "standard-list-contrast-3" => some ("list-contrast", "3")
  | "standard-refinement-contrast-4" => some ("refinement-contrast", "4")
  | _ => none

private def resolveParityCli (roots : RepoRoots) (storeOpt? : Option System.FilePath) : IO (System.FilePath × System.FilePath) := do
  let envCargo ← IO.getEnv "CARGO_TARGET_DIR"
  let cargoBase : System.FilePath ← match envCargo with
    | some s =>
      if !s.isEmpty then toAbsPath (System.FilePath.mk s)
      else match storeOpt? with
        | some st => pure ((← toAbsPath st) / "cargo-target")
        | none => throw (IO.userError "parity-check requires CARGO_TARGET_DIR or --store to locate benitoite CLI")
    | none =>
      match storeOpt? with
      | some st => pure ((← toAbsPath st) / "cargo-target")
      | none => throw (IO.userError "parity-check requires CARGO_TARGET_DIR or --store to locate benitoite CLI")
  let procPrefix := roots.processor.toString ++ "/"
  if cargoBase.toString == roots.processor.toString || cargoBase.toString.startsWith procPrefix then
    throw (IO.userError s!"parity-check refused CARGO_TARGET_DIR inside processor repo: {cargoBase}")
  let c1 := cargoBase / "formal-cli" / "debug" / "benitoite"
  let c2 := cargoBase / "debug" / "benitoite"
  let cli ← if (← c1.pathExists) then pure c1
    else if (← c2.pathExists) then pure c2
    else throw (IO.userError s!"parity-check: benitoite CLI not found at {c1} or {c2}; run build-cli first")
  return (cargoBase, cli)

private def runStandardCheckParity (roots : RepoRoots) (stage : String)
    (bundleDir outDir : System.FilePath) (mutateLean? : Option String := none) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let absBundle ← toAbsPath bundleDir
  let some catSpec := fullOnlyStages.find? (·.name == stage)
    | throw (IO.userError s!"parity-check [{stage}]: missing stage spec in Catalog")
  let normArg (s : String) : String :=
    if s == "$LAKE" then "lake"
    else if s.startsWith "$SANDBOX/standard-bodies/" then "$CAP/" ++ (s.drop "$SANDBOX/standard-bodies/".length).toString
    else if s.startsWith "$SANDBOX/" then (s.drop "$SANDBOX/".length).toString
    else s
  let leanArgv : Array String := (#[catSpec.cmdTemplate] ++ catSpec.argsTemplate.toArray).map normArg
  let stagedArgs := catSpec.argsTemplate.toArray.map fun a =>
    let a1 := a.replace "$SANDBOX/tests/StandardBundleCertificates.lean" (roots.formal / "tests/StandardBundleCertificates.lean").toString
    a1.replace "$SANDBOX/standard-bodies" (absBundle / "standard-bodies").toString
  let (cmd, args) ← lakeCmdAndArgs roots stagedArgs
  let rLean ← runSimple { cmd := cmd, args := args, cwd := some roots.formal }
  let leanLines := (rLean.stdout.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
  let leanPassed := rLean.exitCode == 0 && !leanLines.isEmpty
  let leanMetaP := absOut / "lean-standard-check.json"
  writePretty leanMetaP (Json.mkObj [
    ("argv", toJson leanArgv),
    ("passed", Json.bool leanPassed),
    ("exitCode", toJson rLean.exitCode),
    ("stdoutLines", toJson leanLines)
  ])
  applyLeanMutation absOut mutateLean?
  let leanJ ← readFileStrict leanMetaP
  let pyGateDir := absOut / "py-gate"
  IO.FS.createDirAll pyGateDir
  IO.FS.writeFile (pyGateDir / "child.log") (rLean.stdout ++ "\n" ++ rLean.stderr)
  let pyScript :=
    "import json, sys\nfrom pathlib import Path\n" ++
    "formal, stage, py_dir, rc = sys.argv[1:5]\n" ++
    "sys.path.insert(0, str(Path(formal) / 'scripts' / 'check'))\n" ++
    "import formal_plan as fp\n" ++
    "cmds = [c for c in fp._stage_commands() if c.stage == stage]\n" ++
    "assert len(cmds) == 1, f'expected 1 command for {stage}'\n" ++
    "py_argv = list(cmds[0].argv)\n" ++
    "child = {'stage': stage, 'artifact': {'path': 'child.log'}, 'exit': {'code': int(rc)}}\n" ++
    "gate_ok = (int(rc) == 0)\n" ++
    "try:\n  fp._check_gate(stage, Path(py_dir), child)\n" ++
    "except Exception:\n  gate_ok = False\n" ++
    "print(json.dumps({'argv': py_argv, 'passed': gate_ok, 'exitCode': int(rc)}))\n"
  let pyRes ← runSimple {
    cmd := "python3", args := #["-B", "-c", pyScript, roots.formal.toString, stage, pyGateDir.toString, toString rLean.exitCode],
    cwd := some roots.formal
  }
  if pyRes.exitCode != 0 then
    throw (IO.userError s!"parity-check [{stage}]: Python gate check failed: {pyRes.stderr}")
  let pyJ ← IO.ofExcept (parseStrict pyRes.stdout)
  let leanCmpJ := Json.mkObj [
    ("argv", (leanJ.getObjVal? "argv").toOption.getD Json.null),
    ("passed", (leanJ.getObjVal? "passed").toOption.getD Json.null),
    ("exitCode", (leanJ.getObjVal? "exitCode").toOption.getD Json.null)
  ]
  let rep := compareJsonObjects stage "standard-check" pyJ leanCmpJ
  reportGenericOutcome absOut rep s!"passed={leanPassed}, argvMatched={(pyJ.getObjVal? "argv").toOption == (leanCmpJ.getObjVal? "argv").toOption}" mutateLean?

/-- Safely write `content` to `p` after unlinking any existing hardlink so source files are never mutated. -/
private def writeUnlinked (p : System.FilePath) (content : String) : IO Unit := do
  if let some par := p.parent then IO.FS.createDirAll par
  if (← p.pathExists) then IO.FS.removeFile p
  IO.FS.writeFile p content

private def runGroup4StageParity (roots : RepoRoots) (suiteExe : System.FilePath) (stage : String)
    (bundleDir? : Option System.FilePath) (outDir : System.FilePath)
    (storeOpt? : Option System.FilePath) (expectationsOverride? : Option System.FilePath := none)
    (mutateLean? : Option String := none)
    (inputOverrides : Array InputOverrideRecord := #[])
    (mutateInput? : Option String := none)
    (stagedDir? : Option System.FilePath := none) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let leanOut := absOut / "lean-out"
  IO.FS.createDirAll leanOut
  let baseEnv : Array (String × Option String) := #[
    ("BENITOITE_REPO", some roots.processor.toString),
    ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
  ]

  -- 1. `range-known-differences`
  if stage == "range-known-differences" then
    let (_, cliExe) ← resolveParityCli roots storeOpt?
    let pyOut := absOut / "py-out"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "tests/test_range_known_differences.py", "--cli", cliExe.toString, "--output-dir", pyOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["range-known-differences", "--formal-root", roots.formal.toString, "--cli", cliExe.toString, "--output-dir", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let normKd (passed : Bool) (p : System.FilePath) : IO Json := do
      if !(← p.pathExists) then return Json.mkObj [("passed", Json.bool passed), ("summary", Json.str "<MISSING>")]
      let j ← readFileStrict p
      let cs := match j.getObjVal? "cases" with
        | .ok (.arr xs) => xs.map fun c => Json.mkObj [
            ("name", (c.getObjVal? "name").toOption.getD Json.null),
            ("returncode", (c.getObjVal? "returncode").toOption.getD Json.null),
            ("codes", (c.getObjVal? "codes").toOption.getD Json.null),
            ("exclusion", (c.getObjVal? "exclusion").toOption.getD Json.null),
            ("target", (c.getObjVal? "target").toOption.getD Json.null),
            ("reason", (c.getObjVal? "reason").toOption.getD Json.null)
          ]
        | _ => #[]
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("success", (j.getObjVal? "success").toOption.getD Json.null),
        ("exclusions", (j.getObjVal? "exclusions").toOption.getD Json.null),
        ("outsideExclusions", (j.getObjVal? "outsideExclusions").toOption.getD Json.null),
        ("cases", Json.arr cs)
      ]
    let pyJ ← normKd (pyR.exitCode == 0) (pyOut / "summary.json")
    let leanJ ← normKd (leanR.exitCode == 0) (leanOut / "summary.json")
    let rep := compareJsonObjects stage "range-known-differences" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 2. `range-budget`
  if stage == "range-budget" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [range-budget]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let rustDir := absBundle / "desugar" / "range-budget"
    let expP := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-budget" / "expected.json"
    let pyOut := absOut / "py-out"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "tests/test_range_budget_sources.py", "--rust-dir", rustDir.toString, "--output-dir", pyOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["range-budget", "--rust-dir", rustDir.toString, "--expected", expP.toString, "--output-dir", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let normRb (passed : Bool) (p : System.FilePath) : IO Json := do
      if !(← p.pathExists) then return Json.mkObj [("passed", Json.bool passed), ("summary", Json.str "<MISSING>")]
      let j ← readFileStrict p
      let cs := match j.getObjVal? "cases" with
        | .ok (.arr xs) => xs.map fun c => Json.mkObj [
            ("name", (c.getObjVal? "name").toOption.getD Json.null),
            ("rustRules", (c.getObjVal? "rustRules").toOption.getD Json.null),
            ("key", (c.getObjVal? "key").toOption.getD Json.null),
            ("scopeRunsCompared", (c.getObjVal? "scopeRunsCompared").toOption.getD Json.null),
            ("reason", (c.getObjVal? "reason").toOption.getD Json.null),
            ("nonTopRangesWithoutCandidates", (c.getObjVal? "nonTopRangesWithoutCandidates").toOption.getD Json.null),
            ("definitions", (c.getObjVal? "definitions").toOption.getD Json.null),
            ("lean", (c.getObjVal? "lean").toOption.getD Json.null)
          ]
        | _ => #[]
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("success", (j.getObjVal? "success").toOption.getD Json.null),
        ("rustOnlyCases", (j.getObjVal? "rustOnlyCases").toOption.getD Json.null),
        ("auxiliaryExpectedMismatches", (j.getObjVal? "auxiliaryExpectedMismatches").toOption.getD Json.null),
        ("auxiliaryFirstStops", (j.getObjVal? "auxiliaryFirstStops").toOption.getD Json.null),
        ("leanComparedCases", (j.getObjVal? "leanComparedCases").toOption.getD Json.null),
        ("scopeRunComparisons", (j.getObjVal? "scopeRunComparisons").toOption.getD Json.null),
        ("cases", Json.arr cs)
      ]
    let pyJ ← normRb (pyR.exitCode == 0) (pyOut / "summary.json")
    let leanJ ← normRb (leanR.exitCode == 0) (leanOut / "summary.json")
    let rep := compareJsonObjects stage "range-budget" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 3. `budget-whole-inner` (BOTH Python and Lean check `formal-surface-expectations.json` via `_comparison_exit`)
  if stage == "budget-whole-inner" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [budget-whole-inner]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let expFile ← match expectationsOverride? with
      | some p => toAbsPath p
      | none => pure (roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
    let pyDir := absOut / "py-whole"
    IO.FS.createDirAll pyDir
    let pyScript :=
      "import json, sys\nfrom pathlib import Path\n" ++
      "formal, bundle, py_dir, exp_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp\n" ++
      "cfg = dict(exchangeVersions=fp._DOCUMENT_VERSIONS, proofSteps=dict(value=100000), timeoutSeconds=fp._TIMEOUTS, proofExchange=dict(maxRounds=2, proofMultiplier=10))\n" ++
      "key = dict(group='golden', input='budget-whole-inner')\n" ++
      "row_key = dict(key, kind='program', name=None)\n" ++
      "all_exp = json.loads(exp_p.read_bytes())\n" ++
      "unit_exp = [r for r in all_exp if r.get('key') == row_key]\n" ++
      "unit = dict(id='budget-whole-inner-0000', stage='budget-whole-inner', keys=[key], rowKeys=[row_key], expected=unit_exp)\n" ++
      "rows, cmds = fp._budget_whole_part(py_dir, bundle, unit, cfg)\n" ++
      "row = rows[0]\n" ++
      "status = fp._budget_part_status(row, cmds[0]['exit'])\n" ++
      "inv = {p.relative_to(py_dir).as_posix(): {'bytes': p.stat().st_size} for p in py_dir.rglob('*') if p.is_file()}\n" ++
      "gate_err = ''\n" ++
      "try:\n" ++
      "  _cnts = fp._rows(unit, rows, inv)\n" ++
      "  fp._compared_part(unit, _cnts)\n" ++
      "  fp._exit(status)\n" ++
      "except ValueError as _e:\n" ++
      "  gate_err = str(_e)\n" ++
      "final_status = fp._comparison_exit(unit, rows, inv, status)\n" ++
      "surf = json.loads((py_dir / 'surface.json').read_bytes()) if (py_dir / 'surface.json').is_file() else {}\n" ++
      "def_k = surf.get('result', {}).get('cover', {}).get('key', {}).get('definition')\n" ++
      "sruns = [r for r in surf.get('scopeRuns', []) if r.get('key') == {'definition': def_k, 'surfacePreorder': 0}]\n" ++
      "srun = {'legacy': sruns[0]['legacy'], 'at': sruns[0]['at']} if len(sruns) == 1 else None\n" ++
      "print(json.dumps({'passed': final_status['code'] == 0, 'gateError': gate_err, 'comparison': row['comparison'], 'reason': row['reason'], 'rustStatus': row['rust']['status'], 'rustCode': row['rust']['code'], 'leanStatus': row['lean']['status'], 'leanCode': row['lean']['code'], 'definition': def_k, 'surfaceResult': surf.get('result'), 'scopeRun': srun}))\n"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "-c", pyScript, roots.formal.toString, absBundle.toString, pyDir.toString, expFile.toString],
      cwd := some roots.formal, env := baseEnv
    }
    if pyR.exitCode != 0 then
      throw (IO.userError s!"parity-check [budget-whole-inner]: Python runner failed: {pyR.stderr}")
    let pyRaw ← IO.ofExcept (parseStrict pyR.stdout)
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["budget-whole-inner", "--whole-budget", (absBundle / "whole-budget").toString,
        "--expectations", expFile.toString, "--output", leanOut.toString, "--timeout", "600"],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let leanRepP := leanOut / "budget-whole-inner.json"
    let leanRaw ← if (← leanRepP.pathExists) then readFileStrict leanRepP else pure (Json.mkObj [("report", Json.str "<MISSING>")])
    let classifyBudgetErr (passed : Bool) (errText : String) (side : String) : String :=
      if passed then "none"
      else if (errText.splitOn "unapproved difference").length > 1 then "unapprovedDifference"
      else if (errText.splitOn "unexpected reason").length > 1 || (errText.splitOn "field 'reason' mismatch").length > 1 then "unexpectedReason"
      else if (errText.splitOn "unexpected comparison").length > 1 || (errText.splitOn "field 'comparison' mismatch").length > 1 then "unexpectedComparison"
      else if (errText.splitOn "unexpected batch").length > 1 || (errText.splitOn "field 'batch' mismatch").length > 1 then "unexpectedBatch"
      else if (errText.splitOn "unexpected rust judgment").length > 1 || (errText.splitOn "rust judgment mismatch").length > 1 then "unexpectedRustJudgment"
      else if (errText.splitOn "unexpected lean judgment").length > 1 || (errText.splitOn "lean judgment mismatch").length > 1 then "unexpectedLeanJudgment"
      else if (errText.splitOn "approved difference not observed").length > 1 then "approvedDifferenceNotObserved"
      else if (errText.splitOn "row keys differ").length > 1 || (errText.splitOn "actual row keys differ").length > 1 then "rowKeysDiffer"
      else if (errText.splitOn "zero compared").length > 1 then "zeroComparedRows"
      else if (errText.splitOn "P1 violation").length > 1 then "p1Violation"
      else s!"{side}-other:{lastNonEmptyLine errText}"
    let pyPassed ← IO.ofExcept (reqBool pyRaw "passed" "py budget-whole-inner")
    let pyGateErr ← IO.ofExcept (reqStr pyRaw "gateError" "py budget-whole-inner")
    let leanPassed := leanR.exitCode == 0
    let pyFailCat := classifyBudgetErr pyPassed pyGateErr "python"
    let leanFailCat := classifyBudgetErr leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"
    let pyJ := Json.mkObj [
      ("passed", Json.bool pyPassed),
      ("failureCategory", Json.str pyFailCat),
      ("comparison", (pyRaw.getObjVal? "comparison").toOption.getD (Json.str "<MISSING>")),
      ("reason", (pyRaw.getObjVal? "reason").toOption.getD (Json.str "<MISSING>")),
      ("rustStatus", (pyRaw.getObjVal? "rustStatus").toOption.getD (Json.str "<MISSING>")),
      ("rustCode", (pyRaw.getObjVal? "rustCode").toOption.getD (Json.str "<MISSING>")),
      ("leanStatus", (pyRaw.getObjVal? "leanStatus").toOption.getD (Json.str "<MISSING>")),
      ("leanCode", (pyRaw.getObjVal? "leanCode").toOption.getD (Json.str "<MISSING>")),
      ("definition", (pyRaw.getObjVal? "definition").toOption.getD Json.null),
      ("surfaceResult", (pyRaw.getObjVal? "surfaceResult").toOption.getD Json.null),
      ("scopeRun", (pyRaw.getObjVal? "scopeRun").toOption.getD Json.null)
    ]
    -- The approval-time evidence fixture (`cover.key`, `scopeRuns`) must agree with what each side
    -- observed in this run (`surface.json` written by the stage).
    let evDoc ← readFileStrict (roots.formal / "scripts" / "check" / "fixtures" / "formal-budget-rejection-evidence.json")
    let evLean ← IO.ofExcept (reqField evDoc "lean" "budget-evidence")
    let evCoverKey ← IO.ofExcept (reqField (← IO.ofExcept (reqField evLean "cover" "budget-evidence.lean")) "key" "budget-evidence.lean.cover")
    let evScopeRuns ← IO.ofExcept (reqField evDoc "scopeRuns" "budget-evidence")
    let sideEvidence (surfP : System.FilePath) : IO Json := do
      if !(← surfP.pathExists) then
        return Json.mkObj [("coverKeyMatched", Json.null), ("scopeRunsMatched", Json.null)]
      let sDoc ← readFileStrict surfP
      let ck := (sDoc.getObjVal? "result" >>= (·.getObjVal? "cover") >>= (·.getObjVal? "key")).toOption.getD Json.null
      let sr := (sDoc.getObjVal? "scopeRuns").toOption.getD Json.null
      return Json.mkObj [
        ("coverKeyMatched", Json.bool (canonical ck == canonical evCoverKey)),
        ("scopeRunsMatched", Json.bool (canonical sr == canonical evScopeRuns))
      ]
    let pyEv ← sideEvidence (pyDir / "surface.json")
    let leanEv ← sideEvidence (leanOut / "surface.json")
    let evAllMatched := [pyEv, leanEv].all fun e =>
      (e.getObjValAs? Bool "coverKeyMatched").toOption == some true &&
      (e.getObjValAs? Bool "scopeRunsMatched").toOption == some true
    if pyPassed && leanPassed && mutateLean?.isNone && inputOverrides.isEmpty && !evAllMatched then
      throw (IO.userError s!"parity-check [budget-whole-inner]: approval evidence fixture differs from the observed stage output (python={pyEv.compress}, lean={leanEv.compress})")
    let pyJ := pyJ.setObjVal! "evidenceFixture" pyEv
    let leanJ := Json.mkObj [
      ("passed", Json.bool leanPassed),
      ("evidenceFixture", leanEv),
      ("failureCategory", Json.str leanFailCat),
      ("comparison", (leanRaw.getObjVal? "comparison").toOption.getD (Json.str "<MISSING>")),
      ("reason", (leanRaw.getObjVal? "reason").toOption.getD (Json.str "<MISSING>")),
      ("rustStatus", (leanRaw.getObjVal? "rustStatus").toOption.getD (Json.str "<MISSING>")),
      ("rustCode", (leanRaw.getObjVal? "rustCode").toOption.getD (Json.str "<MISSING>")),
      ("leanStatus", (leanRaw.getObjVal? "leanStatus").toOption.getD (Json.str "<MISSING>")),
      ("leanCode", (leanRaw.getObjVal? "leanCode").toOption.getD (Json.str "<MISSING>")),
      ("definition", (leanRaw.getObjVal? "definition").toOption.getD Json.null),
      ("surfaceResult", (leanRaw.getObjVal? "surfaceResult").toOption.getD Json.null),
      ("scopeRun", (leanRaw.getObjVal? "scopeRun").toOption.getD Json.null)
    ]
    let rep0 := compareJsonObjects stage "budget-whole-inner" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := !pyPassed && !leanPassed && rep0.equal }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}, failureCategory={pyFailCat}/{leanFailCat}, comparison={(leanRaw.getObjValAs? String "comparison").toOption.getD "?"}" mutateLean? inputOverrides

  -- 4. `record-projection` (deep comparison: fixtureCount, query shapes, handwritten certificate, rejections, measures)
  if stage == "record-projection" then
    let (_, solver) ← resolveParitySolver roots storeOpt?
    let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
    let pyObsP := absOut / "py-record-projection.json"
    let pyWrap :=
      "import json, runpy, subprocess, sys\nfrom pathlib import Path\n" ++
      "from tempfile import TemporaryDirectory\n" ++
      "formal, sc_exe, solver, out_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])\n" ++
      "orig_run = subprocess.run\n" ++
      "def qshape(q):\n" ++
      "  return [q['path'], q['index'], q['candidate']['bindingMode'], len(q['premises']), q['sorts'], q['goal']]\n" ++
      "obs = {'fixtureCount': 0, 'corpusInputs': [], 'recordQueries': 0, 'initialQueryShapes': [], 'rustRecheckStatuses': [], 'handwrittenUsed': 0, 'handwrittenCertificate': None, 'strictReplayOk': False, 'missingFieldQueries': 0, 'missingFieldQueryShapes': [], 'missingFieldRejectedCertificates': 0, 'missingFieldRejections': [], 'missingFieldStrictRejected': False, 'fixedMeasureProved': 0}\n" ++
      "def wrap_run(cmd, *a, **kw):\n" ++
      "  res = orig_run(cmd, *a, **kw)\n" ++
      "  if isinstance(cmd, (list, tuple)) and cmd:\n" ++
      "    nm = Path(str(cmd[0])).name\n" ++
      "    if nm == 'surfaceCheck' and len(cmd) >= 7:\n" ++
      "      rp = Path(str(cmd[6]))\n" ++
      "      if rp.is_file():\n" ++
      "        data = json.loads(rp.read_bytes())\n" ++
      "        stem = rp.parent.name\n" ++
      "        ex = data.get('proofExchange') or {}\n" ++
      "        if 'record-initial' in stem:\n" ++
      "          cp = Path(str(cmd[1]))\n" ++
      "          if cp.is_file():\n" ++
      "            inps = json.loads(cp.read_bytes()).get('inputs', [])\n" ++
      "            obs['fixtureCount'] = len(inps)\n" ++
      "            obs['corpusInputs'] = inps\n" ++
      "          for i, tok in enumerate(cmd):\n" ++
      "            if str(tok) == '--write-queries' and i + 1 < len(cmd):\n" ++
      "              qp = Path(str(cmd[i + 1])) / 'queries.json'\n" ++
      "              if qp.is_file():\n" ++
      "                rows = json.loads(qp.read_bytes())['queryRows']\n" ++
      "                obs['recordQueries'] = len(rows)\n" ++
      "                obs['initialQueryShapes'] = [qshape(r) for r in rows]\n" ++
      "        elif 'record-rust-recheck' in stem:\n" ++
      "          obs['rustRecheckStatuses'] = sorted(r['status'] for r in ex.get('responses', []))\n" ++
      "        elif 'record-recheck' in stem:\n" ++
      "          obs['handwrittenUsed'] = sum(1 for r in ex.get('responses', []) if r['status'] == 'used')\n" ++
      "          for i, tok in enumerate(cmd):\n" ++
      "            if str(tok) == '--write-certificates' and i + 1 < len(cmd):\n" ++
      "              cp = Path(str(cmd[i + 1])) / 'certificates.json'\n" ++
      "              if cp.is_file():\n" ++
      "                cs = json.loads(cp.read_bytes()).get('logicCertificates', [])\n" ++
      "                if len(cs) == 1: obs['handwrittenCertificate'] = cs[0]\n" ++
      "        elif 'record-strict' in stem:\n" ++
      "          obs['strictReplayOk'] = (data.get('result') == {'ok': True})\n" ++
      "        elif 'missing-field-initial' in stem:\n" ++
      "          for i, tok in enumerate(cmd):\n" ++
      "            if str(tok) == '--write-queries' and i + 1 < len(cmd):\n" ++
      "              qp = Path(str(cmd[i + 1])) / 'queries.json'\n" ++
      "              if qp.is_file():\n" ++
      "                rows = json.loads(qp.read_bytes())['queryRows']\n" ++
      "                obs['missingFieldQueries'] = len(rows)\n" ++
      "                obs['missingFieldQueryShapes'] = [qshape(r) for r in rows]\n" ++
      "        elif 'missing-field-recheck' in stem:\n" ++
      "          rejs = ex.get('rejectedCertificates', [])\n" ++
      "          obs['missingFieldRejectedCertificates'] = len(rejs)\n" ++
      "          obs['missingFieldRejections'] = [[r['path'], r['index'], r['candidate']['bindingMode'], r['status'], r['reason']] for r in rejs]\n" ++
      "        elif 'missing-field-strict' in stem:\n" ++
      "          obs['missingFieldStrictRejected'] = (data.get('result', {}).get('ok') is False and res.returncode == 1)\n" ++
      "    elif nm == 'answer_proof_queries' and len(cmd) >= 6:\n" ++
      "      rp = Path(str(cmd[5]))\n" ++
      "      if rp.is_file() and rp.name == 'responses.json':\n" ++
      "        d = json.loads(rp.read_bytes())\n" ++
      "        obs['fixedMeasureProved'] = sum(1 for r in d.get('responses', []) if r.get('status') == 'proved')\n" ++
      "  return res\n" ++
      "subprocess.run = wrap_run\n" ++
      "sys.path.insert(0, str(formal / 'tests'))\n" ++
      "ns = runpy.run_path(str(formal / 'tests/test_record_projection.py'))\n" ++
      "ok = True\n" ++
      "try:\n" ++
      "  with TemporaryDirectory(prefix='rp-obs-') as tmp:\n" ++
      "    ns['check'](sc_exe, Path(tmp), solver)\n" ++
      "    ns['check_missing_field'](sc_exe, Path(tmp) / 'missing-field')\n" ++
      "    ns['check_fixed_measure_answers'](solver, Path(tmp) / 'measure-fixture')\n" ++
      "except Exception as e:\n" ++
      "  ok = False\n" ++
      "  print(str(e), file=sys.stderr)\n" ++
      "obs['passed'] = ok\n" ++
      "out_p.write_text(json.dumps(obs, indent=2) + '\\n', encoding='utf-8')\n" ++
      "sys.exit(0 if ok else 1)\n"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", pyWrap, roots.formal.toString, scExe.toString, solver.toString, pyObsP.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["record-projection", "--formal-root", roots.formal.toString, "--solver", solver.toString, "--output", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let pyJ ← if (← pyObsP.pathExists) then readFileStrict pyObsP else pure (Json.mkObj [("passed", Json.bool (pyR.exitCode == 0)), ("report", Json.str "<MISSING>")])
    let leanRepP := leanOut / "record-projection.json"
    let leanJ ← if (← leanRepP.pathExists) then readFileStrict leanRepP else pure (Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("report", Json.str "<MISSING>")])
    let rep := compareJsonObjects stage "record-projection" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}" mutateLean?

  -- 5. `list-value-length` (all 13 accepted + 3 rejected cases)
  if stage == "list-value-length" then
    let (_, cliExe) ← resolveParityCli roots storeOpt?
    let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "tests/test_list_value_length.py", cliExe.toString, scExe.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let leanR ← runSimple {
      cmd := suiteExe.toString,
      args := #["list-value-length", "--cli", cliExe.toString, "--output-dir", leanOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    applyLeanMutation leanOut mutateLean?
    let mut pyCases : Array Json := #[]
    for raw in pyR.stdout.splitOn "\n" do
      let l := raw.trimAscii.toString
      if l.isEmpty || l.startsWith "ok:" then continue
      match l.splitOn " " with
      | [nm, codeS, rSt, lSt] =>
        let some codeN := codeS.toNat?
          | throw (IO.userError s!"parity-check [list-value-length]: non-numeric Python exit code in line: {l}")
        pyCases := pyCases.push (Json.mkObj [
          ("name", Json.str nm),
          ("exitCode", toJson codeN),
          ("rust", Json.str rSt),
          ("lean", Json.str lSt)
        ])
      | _ =>
        throw (IO.userError s!"parity-check [list-value-length]: unexpected Python stdout line format: {l}")
    if pyR.exitCode == 0 && pyCases.size != 16 then
      throw (IO.userError s!"parity-check [list-value-length]: expected 16 Python case lines, got {pyCases.size}")
    let leanRepP := leanOut / "list-value-length.json"
    let leanJ ← if (← leanRepP.pathExists) then do
      let j ← readFileStrict leanRepP
      let cs := match j.getObjVal? "cases" with
        | .ok (.arr xs) => xs.map fun c => Json.mkObj [
            ("name", (c.getObjVal? "name").toOption.getD Json.null),
            ("exitCode", (c.getObjVal? "exitCode").toOption.getD Json.null),
            ("rust", (c.getObjVal? "rust").toOption.getD Json.null),
            ("lean", (c.getObjVal? "lean").toOption.getD Json.null)
          ]
        | _ => #[]
      pure (Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("cases", Json.arr cs)])
    else
      pure (Json.mkObj [("passed", Json.bool (leanR.exitCode == 0)), ("report", Json.str "<MISSING>")])
    let pyJ := Json.mkObj [("passed", Json.bool (pyR.exitCode == 0)), ("cases", Json.arr pyCases)]
    let rep := compareJsonObjects stage "list-value-length" pyJ leanJ
    return ← reportGenericOutcome absOut rep s!"passed={pyR.exitCode == 0}/{leanR.exitCode == 0}, cases={pyCases.size}" mutateLean?

  -- 6. `certificate-scan` (Catalog command expansion + observed cases & invalid CLI checks + dual-side input mutation)
  if stage == "certificate-scan" then
    let planExe := roots.formal / ".lake" / "build" / "bin" / "formalPlan"
    -- The hard-linked Python-side files share inodes with the formal tree, so they join the before/after hash.
    let linkedRoots : Array System.FilePath := #[
      roots.formal / "tests" / "test_certificate_scan.py", roots.formal / "tests" / "certificate_scan_inputs.py",
      roots.formal / "Benitoite" / "Release" / "Refinement" / "Surface" / "generate_certificate_scan.py",
      roots.formal / "scripts" / "check", roots.formal / "lakefile.toml", roots.formal / "Benitoite.lean"]
    let preHash ← hashCatalogSources "certificate-scan" roots none linkedRoots
    let pySandbox := absOut / "py-sandbox"
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "certificate-scan" roots none pySandbox
    stageCatalogSandbox "certificate-scan" roots none leanSandbox
    stagePairsHardlink #[
      (roots.formal / "tests" / "test_certificate_scan.py", pySandbox / "tests" / "test_certificate_scan.py"),
      (roots.formal / "tests" / "certificate_scan_inputs.py", pySandbox / "tests" / "certificate_scan_inputs.py"),
      (roots.formal / "Benitoite" / "Release" / "Refinement" / "Surface" / "generate_certificate_scan.py",
       pySandbox / "Benitoite" / "Release" / "Refinement" / "Surface" / "generate_certificate_scan.py"),
      (roots.formal / "scripts" / "check", pySandbox / "scripts" / "check"),
      (roots.formal / "lakefile.toml", pySandbox / "lakefile.toml"),
      (roots.formal / "Benitoite.lean", pySandbox / "Benitoite.lean")
    ]
    let _ ← runSimple { cmd := "ln", args := #["-s", (roots.formal / ".lake").toString, (pySandbox / ".lake").toString] }
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "stale-checkinfer" then
        let rel := "Benitoite/Release/Refinement/Surface/CheckInfer.lean"
        let orig ← IO.FS.readFile (roots.formal / rel)
        let mutated := orig.replace "joinType q certs" "joinTypeTampered q certs"
        if mutated == orig then
          throw (IO.userError "parity-check [certificate-scan]: mutate-input stale-checkinfer found no match in CheckInfer.lean")
        writeUnlinked (pySandbox / rel) mutated
        writeUnlinked (leanSandbox / rel) mutated
        ovs := ovs.push (← recordInputOverride "--mutate-input:stale-checkinfer" (leanSandbox / rel))
      else
        throw (IO.userError s!"parity-check [certificate-scan]: unknown --mutate-input '{spec}'")
    let pyObsP := absOut / "py-certificate-scan.json"
    let pyWrap :=
      "import json, runpy, subprocess, sys\nfrom pathlib import Path\nfrom tempfile import TemporaryDirectory\n" ++
      "formal, out_p = Path(sys.argv[1]), Path(sys.argv[2])\n" ++
      "orig_run = subprocess.run\n" ++
      "obs = {'invalidCliRejected': 0, 'cases': []}\n" ++
      "def wrap_run(cmd, *a, **kw):\n" ++
      "  res = orig_run(cmd, *a, **kw)\n" ++
      "  if isinstance(cmd, (list, tuple)) and cmd:\n" ++
      "    s = [str(x) for x in cmd]\n" ++
      "    if Path(s[0]).name == 'surfaceCheck' and len(s) >= 7:\n" ++
      "      rp = Path(s[6])\n" ++
      "      if rp.name == 'bad-cli.json':\n" ++
      "        if res.returncode == 2 and not rp.exists(): obs['invalidCliRejected'] += 1\n" ++
      "      elif rp.is_file():\n" ++
      "        data = json.loads(rp.read_bytes())\n" ++
      "        qrows = None\n" ++
      "        obs_cnt = None\n" ++
      "        if '--write-queries' in s:\n" ++
      "          qi = s.index('--write-queries')\n" ++
      "          qp = Path(s[qi + 1]) / 'queries.json'\n" ++
      "          if qp.is_file(): qrows = len(json.loads(qp.read_bytes())['queryRows'])\n" ++
      "          ex = data.get('proofExchange') or {}\n" ++
      "          obs_cnt = len(ex.get('observations', []))\n" ++
      "        obs['cases'].append({'name': s[5], 'exitCode': res.returncode, 'result': data.get('result'), 'queryRowCount': qrows, 'observationCount': obs_cnt})\n" ++
      "  return res\n" ++
      "subprocess.run = wrap_run\n" ++
      "sys.path.insert(0, str(formal / 'tests'))\n" ++
      "ns = runpy.run_path(str(formal / 'tests/test_certificate_scan.py'))\n" ++
      "ok = True\n" ++
      "try:\n" ++
      "  with TemporaryDirectory(prefix='cs-obs-') as tmp:\n" ++
      "    ns['check_generation'](Path(tmp))\n" ++
      "    ns['check'](Path(tmp))\n" ++
      "except Exception as e:\n" ++
      "  ok = False\n" ++
      "  detail = getattr(e, 'stderr', None) or getattr(e, 'output', None) or ''\n" ++
      "  print(str(e), file=sys.stderr)\n" ++
      "  if detail: print(detail, file=sys.stderr)\n" ++
      "obs['passed'] = ok\n" ++
      "obs['caseCount'] = len(obs['cases'])\n" ++
      "out_p.write_text(json.dumps(obs, indent=2) + '\\n', encoding='utf-8')\n" ++
      "sys.exit(0 if ok else 1)\n"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "-c", pyWrap, pySandbox.toString, pyObsP.toString],
      cwd := some pySandbox,
      env := #[("BENITOITE_REPO", some roots.processor.toString), ("BENITOITE_FORMAL_REPO", some pySandbox.toString)]
    }
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "certificate-scan" [
      ("$SUITE", suiteExe.toString),
      ("$PLAN", planExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "certificate-scan" roots none preHash linkedRoots
    applyLeanMutation leanOut mutateLean?
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let classifyCsErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let (pyJ, leanJ) ← if !pyPassed && !leanPassed then
      pure (
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyCsErr (pyR.stderr ++ "\n" ++ pyR.stdout) "python"))],
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyCsErr (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"))]
      )
    else do
      let pJ ← if (← pyObsP.pathExists) then readFileStrict pyObsP
        else pure (Json.mkObj [("passed", Json.bool pyPassed), ("failureReason", Json.str (classifyCsErr (pyR.stderr ++ "\n" ++ pyR.stdout) "python"))])
      let leanRepP := leanOut / "certificate-scan.json"
      let lJ ← if (← leanRepP.pathExists) then do
        let lr ← readFileStrict leanRepP
        pure (Json.mkObj [
          ("passed", (lr.getObjVal? "passed").toOption.getD (Json.bool leanPassed)),
          ("caseCount", (lr.getObjVal? "caseCount").toOption.getD Json.null),
          ("invalidCliRejected", (lr.getObjVal? "invalidCliRejected").toOption.getD Json.null),
          ("cases", (lr.getObjVal? "cases").toOption.getD Json.null)
        ])
      else if !leanPassed then pure (Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyCsErr (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"))])
      else pure (Json.mkObj [("passed", Json.bool leanPassed), ("report", Json.str "<MISSING>")])
      pure (pJ, lJ)
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "certificate-scan" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 7. `proof-recheck` (Catalog command expansion + observed batchCandidates + dual-side input mutation)
  if stage == "proof-recheck" then
    let (cargoBase, solver) ← resolveParitySolver roots storeOpt?
    let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
    let scaExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheckAll"
    -- The hard-linked Python-side files share inodes with the formal tree, so they join the before/after hash.
    let linkedRoots : Array System.FilePath := #[
      roots.formal / "tests", roots.formal / "scripts" / "check", roots.formal / "lakefile.toml", roots.formal / "Benitoite.lean"]
    let preHash ← hashCatalogSources "proof-recheck" roots none linkedRoots
    let pySandbox := absOut / "py-sandbox"
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "proof-recheck" roots none pySandbox
    stageCatalogSandbox "proof-recheck" roots none leanSandbox
    -- The Python test imports sibling test modules (`test_record_projection`, `certificate_scan_inputs`),
    -- so the whole read-only `tests/` tree is staged.
    stagePairsHardlink #[
      (roots.formal / "tests", pySandbox / "tests"),
      (roots.formal / "scripts" / "check", pySandbox / "scripts" / "check"),
      (roots.formal / "lakefile.toml", pySandbox / "lakefile.toml"),
      (roots.formal / "Benitoite.lean", pySandbox / "Benitoite.lean")
    ]
    let _ ← runSimple { cmd := "ln", args := #["-s", (roots.formal / ".lake").toString, (pySandbox / ".lake").toString] }
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "corrupt-catalog" then
        -- Mutate `catalog.json` with a valid JSON value so both sides hash the altered catalog into `standardTable.digest`
        let rel := "Benitoite/Exchange/standard/catalog.json"
        let origDoc ← readFileStrict (roots.formal / rel)
        let mutDoc := origDoc.setObjVal! "tamperedCatalogMarker" (Json.bool true)
        let mutated := mutDoc.compress ++ "\n"
        writeUnlinked (pySandbox / rel) mutated
        writeUnlinked (leanSandbox / rel) mutated
        ovs := ovs.push (← recordInputOverride "--mutate-input:corrupt-catalog" (leanSandbox / rel))
      else
        throw (IO.userError s!"parity-check [proof-recheck]: unknown --mutate-input '{spec}'")
    let pyObsP := absOut / "py-proof-recheck.json"
    let pyWrap :=
      "import copy, json, runpy, subprocess, sys\nfrom pathlib import Path\nfrom tempfile import TemporaryDirectory\n" ++
      "formal, sc_exe, sca_exe, out_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])\n" ++
      "orig_run = subprocess.run\n" ++
      "obs = {'cases': [], 'batchStopBoundaries': [], 'batchCandidates': None}\n" ++
      "in_candidates = [False]\n" ++
      "captured_cand = [None]\n" ++
      "def wrap_run(cmd, *a, **kw):\n" ++
      "  res = orig_run(cmd, *a, **kw)\n" ++
      "  if isinstance(cmd, (list, tuple)) and cmd and not in_candidates[0]:\n" ++
      "    s = [str(x) for x in cmd]\n" ++
      "    nm = Path(s[0]).name\n" ++
      "    if nm == 'surfaceCheck' and len(s) >= 7:\n" ++
      "      rp = Path(s[6])\n" ++
      "      case_lbl = rp.parent.name\n" ++
      "      if rp.parent.parent.name.startswith('projection-'):\n" ++
      "        case_lbl = rp.parent.parent.name + '-' + case_lbl\n" ++
      "      d = json.loads(rp.read_bytes()) if rp.is_file() else {}\n" ++
      "      ex = d.get('proofExchange') or {}\n" ++
      "      obs['cases'].append({'case': case_lbl, 'exitCode': res.returncode, 'result': d.get('result'), 'stage': ex.get('stage'), 'reason': ex.get('reason')})\n" ++
      "    elif nm == 'surfaceCheckAll' and len(s) >= 5:\n" ++
      "      rp = Path(s[4])\n" ++
      "      lbl = rp.parent.name\n" ++
      "      if lbl.startswith('stop-') and rp.is_file():\n" ++
      "        d = json.loads(rp.read_bytes())\n" ++
      "        body = [r for r in d['outcomes'] if r['definition'] == 'fn:0'][0]\n" ++
      "        ex = body['proofExchange']\n" ++
      "        u_s = lbl[len('stop-'):]\n" ++
      "        used = None if u_s == 'None' else int(u_s)\n" ++
      "        obs['batchStopBoundaries'].append({'usedOperations': used, 'valid': res.returncode == 0, 'stage': ex.get('stage'), 'reason': ex.get('reason')})\n" ++
      "  return res\n" ++
      "subprocess.run = wrap_run\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp_mod\n" ++
      "orig_se = fp_mod._surface_exchange\n" ++
      "def wrap_se(files, work, *a, **kw):\n" ++
      "  r = orig_se(files, work, *a, **kw)\n" ++
      "  captured_cand[0] = copy.deepcopy(r)\n" ++
      "  return r\n" ++
      "fp_mod._surface_exchange = wrap_se\n" ++
      "sys.path.insert(0, str(formal / 'tests'))\n" ++
      "ns = runpy.run_path(str(formal / 'tests/test_proof_recheck.py'))\n" ++
      "ok = True\n" ++
      "try:\n" ++
      "  with TemporaryDirectory(prefix='pr-obs-') as tmp:\n" ++
      "    ns['check'](sc_exe, Path(tmp))\n" ++
      "    ns['check_batch_stop_boundaries'](sca_exe, Path(tmp) / 'batch-stop-boundaries')\n" ++
      "    in_candidates[0] = True\n" ++
      "    cand_root = Path(tmp) / 'batch-candidates'\n" ++
      "    ns['check_batch_candidates'](cand_root)\n" ++
      "    pr_doc = captured_cand[0]\n" ++
      "    strict_run = [run for run in pr_doc['proofRuns'] if run['entry']['mode'] == 'program'][0]\n" ++
      "    cand_var = strict_run['assessment']['candidateKeyVariants']\n" ++
      "    batch_rel = pr_doc['inputs'][0]['batch']['report']['path']\n" ++
      "    batch_doc = json.loads((cand_root / 'candidate-exchange' / batch_rel).read_bytes())\n" ++
      "    piped = [row['proofExchange'] for row in batch_doc['outcomes'] if row['definition'] == 'fn:2'][0]\n" ++
      "    resps = piped['responses']\n" ++
      "    obs['batchCandidates'] = {'counts': batch_doc['counts'], 'used': sum(1 for r in resps if r['status'] == 'used'), 'unused': sum(1 for r in resps if r['status'] == 'unused'), 'candidateKeyVariants': cand_var}\n" ++
      "except Exception as e:\n" ++
      "  ok = False\n" ++
      "  print(str(e), file=sys.stderr)\n" ++
      "obs['passed'] = ok\n" ++
      "obs['caseCount'] = len(obs['cases'])\n" ++
      "out_p.write_text(json.dumps(obs, indent=2) + '\\n', encoding='utf-8')\n" ++
      "sys.exit(0 if ok else 1)\n"
    let pyR ← runSimple {
      cmd := "python3", args := #["-B", "-c", pyWrap, pySandbox.toString, scExe.toString, scaExe.toString, pyObsP.toString],
      cwd := some pySandbox,
      env := #[("BENITOITE_REPO", some roots.processor.toString), ("BENITOITE_FORMAL_REPO", some pySandbox.toString), ("CARGO_TARGET_DIR", some cargoBase.toString)]
    }
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "proof-recheck" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$SOLVER", solver.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "proof-recheck" roots none preHash linkedRoots
    applyLeanMutation leanOut mutateLean?
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let classifyPrErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let (pyJ, leanJ) ← if !pyPassed && !leanPassed then
      pure (
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyPrErr (pyR.stderr ++ "\n" ++ pyR.stdout) "python"))],
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyPrErr (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"))]
      )
    else do
      let pJ ← if (← pyObsP.pathExists) then readFileStrict pyObsP
        else pure (Json.mkObj [("passed", Json.bool pyPassed), ("failureReason", Json.str (classifyPrErr (pyR.stderr ++ "\n" ++ pyR.stdout) "python"))])
      let leanRepP := leanOut / "proof-recheck.json"
      let lJ ← if (← leanRepP.pathExists) then do
        let lr ← readFileStrict leanRepP
        let bcJ := match lr.getObjVal? "batchCandidates" with
          | .ok bc => Json.mkObj [
              ("counts", (bc.getObjVal? "counts").toOption.getD Json.null),
              ("used", (bc.getObjVal? "used").toOption.getD Json.null),
              ("unused", (bc.getObjVal? "unused").toOption.getD Json.null),
              ("candidateKeyVariants", (bc.getObjVal? "candidateKeyVariants").toOption.getD Json.null)
            ]
          | .error _ => Json.null
        pure (Json.mkObj [
          ("passed", (lr.getObjVal? "passed").toOption.getD (Json.bool leanPassed)),
          ("caseCount", (lr.getObjVal? "caseCount").toOption.getD Json.null),
          ("cases", (lr.getObjVal? "cases").toOption.getD Json.null),
          ("batchStopBoundaries", (lr.getObjVal? "batchStopBoundaries").toOption.getD Json.null),
          ("batchCandidates", bcJ)
        ])
      else if !leanPassed then pure (Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyPrErr (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"))])
      else pure (Json.mkObj [("passed", Json.bool leanPassed), ("report", Json.str "<MISSING>")])
      pure (pJ, lJ)
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "proof-recheck" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 8. `range-sources` (Catalog command expansion + dual-side input mutation + stage-specific error classification)
  if stage == "range-sources" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [range-sources]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let (_, cliExe) ← resolveParityCli roots storeOpt?
    let preHash ← hashCatalogSources "range-sources" roots (some absBundle)
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "range-sources" roots (some absBundle) leanSandbox
    let mut exportsDir := absBundle / "desugar" / "range-sources"
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "flip-rust-observed" then
        let mutExp := absOut / "mutated-exports"
        stagePairsHardlink #[(exportsDir, mutExp)]
        let obsP := mutExp / "rust-observed.json"
        let obsDoc ← readFileStrict obsP
        let rows ← match obsDoc with
          | .arr xs => pure xs
          | _ => throw (IO.userError "parity-check [range-sources]: rust-observed.json must be a JSON array")
        if rows.isEmpty then
          throw (IO.userError "parity-check [range-sources]: rust-observed.json is empty")
        let row0 := rows[0]!
        let oldAcc ← IO.ofExcept (reqBool row0 "accepted" "rust-observed[0]")
        let newRows := rows.set! 0 (row0.setObjVal! "accepted" (Json.bool (!oldAcc)))
        let newDoc := Json.arr newRows
        writeUnlinked obsP (newDoc.pretty ++ "\n")
        writeUnlinked (leanSandbox / "desugar" / "range-sources" / "rust-observed.json") (newDoc.pretty ++ "\n")
        exportsDir := mutExp
        ovs := ovs.push (← recordInputOverride "--mutate-input:flip-rust-observed" obsP)
      else
        throw (IO.userError s!"parity-check [range-sources]: unknown --mutate-input '{spec}'")
    let pyOut := absOut / "py-out"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "tests/test_range_sources.py", "--exports", exportsDir.toString, "--cli", cliExe.toString, "--output", pyOut.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "range-sources" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$CLI", cliExe.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "range-sources" roots (some absBundle) preHash
    applyLeanMutation leanOut mutateLean?
    let stripSeconds : Json → Json
      | .obj kvs =>
        let cleaned := kvs.toArray.filterMap fun (k, v) =>
          if k == "seconds" then none
          else if k == "outcomes" then
            match v with
            | .arr xs => some (k, .arr (xs.map fun o => match o with
                | .obj okvs => Json.mkObj (okvs.toArray.filter (·.1 != "seconds")).toList
                | other => other))
            | other => some (k, other)
          else some (k, v)
        Json.mkObj cleaned.toList
      | other => other
    let classifyRsErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let normRs (passed : Bool) (p : System.FilePath) (errTxt side : String) : IO Json := do
      if !(← p.pathExists) then
        if !passed then return Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyRsErr errTxt side))]
        return Json.mkObj [("passed", Json.bool passed), ("summary", Json.str "<MISSING>")]
      let j ← readFileStrict p
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("status", (j.getObjVal? "status").toOption.getD Json.null),
        ("groups", (j.getObjVal? "groups").toOption.getD Json.null),
        ("definitions", (j.getObjVal? "definitions").toOption.getD Json.null),
        ("rejections", (j.getObjVal? "rejections").toOption.getD Json.null),
        ("excluded", (j.getObjVal? "excluded").toOption.getD Json.null),
        ("programCoverageEntries", (j.getObjVal? "programCoverageEntries").toOption.getD Json.null),
        ("nonTopRanges", (j.getObjVal? "nonTopRanges").toOption.getD Json.null),
        ("topCompatibility", (j.getObjVal? "topCompatibility").toOption.getD Json.null),
        ("sixEntries", (j.getObjVal? "sixEntries").toOption.getD Json.null),
        ("reportSubset", (j.getObjVal? "reportSubset").toOption.getD Json.null),
        ("surfaceCheck", (j.getObjVal? "surfaceCheck").toOption.getD Json.null),
        ("successes", (j.getObjVal? "successes").toOption.getD Json.null),
        ("exclusions", (j.getObjVal? "exclusions").toOption.getD Json.null),
        ("rejectionReport", stripSeconds ((j.getObjVal? "rejectionReport").toOption.getD Json.null))
      ]
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let pyJ ← normRs pyPassed (pyOut / "summary.json") (pyR.stderr ++ "\n" ++ pyR.stdout) "python"
    let leanJ ← normRs leanPassed (leanOut / "summary.json") (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "range-sources" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 9. `surface-all` (Catalog command expansion + allowed-value expectation mutation + specific error classification)
  if stage == "surface-all" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [surface-all]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let desugarDir := absBundle / "desugar"
    let (cargoBase, solver) ← resolveParitySolver roots storeOpt?
    let preHash ← hashCatalogSources "surface-all" roots (some absBundle)
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "surface-all" roots (some absBundle) leanSandbox
    let mut expFile ← match expectationsOverride? with
      | some p =>
        let ap ← toAbsPath p
        writeUnlinked (leanSandbox / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json") (← IO.FS.readFile ap)
        pure ap
      | none => pure (roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "tamper-expectations" then
        -- Mutate an ALLOWED field (`rust.location.end` 275 -> 276) so schema checks pass and row-vs-expectation comparison rejects it
        let expDoc ← readFileStrict expFile
        let arr ← match expDoc with | .arr xs => pure xs | _ => throw (IO.userError "expectations must be array")
        let mut changed := false
        let mut newArr : Array Json := Array.mkEmpty arr.size
        for r in arr do
          if (r.getObjVal? "key" >>= (·.getObjValAs? String "input")).toOption == some "testdata/acceptance/effect_violation.bnt" &&
             (r.getObjVal? "key" >>= (·.getObjValAs? String "kind")).toOption == some "program" then
            let rustObj ← IO.ofExcept (reqField r "rust" "expectation")
            let locObj ← IO.ofExcept (reqField rustObj "location" "expectation.rust")
            let oldEnd ← IO.ofExcept (reqNat locObj "end" "expectation.rust.location")
            let newLoc := locObj.setObjVal! "end" (toJson (oldEnd + 1))
            let newRust := rustObj.setObjVal! "location" newLoc
            changed := true
            newArr := newArr.push (r.setObjVal! "rust" newRust)
          else
            newArr := newArr.push r
        if !changed then
          throw (IO.userError "parity-check [surface-all]: mutate-input tamper-expectations target row not found")
        let mutExpP := absOut / "mutated-expectations.json"
        let txt := (Json.arr newArr).pretty ++ "\n"
        writeUnlinked mutExpP txt
        writeUnlinked (leanSandbox / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json") txt
        expFile := mutExpP
        ovs := ovs.push (← recordInputOverride "--mutate-input:tamper-expectations" mutExpP)
      else
        throw (IO.userError s!"parity-check [surface-all]: unknown --mutate-input '{spec}'")
    let sampleKeys : Array (String × String) := #[
      ("golden", "testdata/acceptance/adt_list_sum.bnt"),
      ("golden", "testdata/acceptance/deep_tail_recursion.bnt"),
      ("golden", "testdata/acceptance/effect_violation.bnt"),
      ("golden", "testdata/concurrency/c12-all-results.bnt"),
      ("golden", "testdata/modules/c11-no-main"),
      ("golden", "testdata/warnings/width-arithmetic.bnt"),
      ("random", "random-0.bnt")
    ]
    let fkPath := absOut / "sample-keys.txt"
    IO.FS.writeFile fkPath (String.intercalate "\n" (sampleKeys.toList.map fun (g, n) => s!"{g}/{n}") ++ "\n")
    let pyDir := absOut / "py-out"
    let pyObsP := absOut / "py-surface-all.json"
    let pyScript :=
      "import json, re, sys\nfrom pathlib import Path\n" ++
      "formal, desugar, py_dir, exp_p, fk_p, out_p = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5]), Path(sys.argv[6])\n" ++
      "sys.path.insert(0, str(formal / 'scripts' / 'check'))\n" ++
      "import formal_plan as fp\n" ++
      "cfg = dict(exchangeVersions=fp._DOCUMENT_VERSIONS, proofSteps=dict(value=100000), timeoutSeconds=fp._TIMEOUTS, proofExchange=dict(maxRounds=2, proofMultiplier=10), productionProofMultiplier=1)\n" ++
      "files = [desugar / f'named-programs-{r}.json' for r in ('corpus', 'builtins', 'stdlib')]\n" ++
      "docs, idxs = fp._exchange_inputs(files, cfg, independent=False)\n" ++
      "want = [tuple(l.strip().split('/', 1)) for l in fk_p.read_text().splitlines() if l.strip()]\n" ++
      "sel_keys = [dict(group=g, input=n) for g, n in want]\n" ++
      "scope_fn = fp._scope(docs)\n" ++
      "row_keys = []\n" ++
      "for g, n in want:\n" ++
      "  row_keys.append(dict(group=g, input=n, kind='program', name=None))\n" ++
      "  c, b, s = idxs[0][(g, n)], idxs[1][(g, n)], idxs[2][(g, n)]\n" ++
      "  if not c['excluded'] and not scope_fn(b, s):\n" ++
      "    for d in c['definitions']:\n" ++
      "      sc = next(iter(d['scope']))\n" ++
      "      if sc == 'inScope' and d['scope'][sc]['surface']['implementation'] is None:\n" ++
      "        m = re.search(r' \\((fn:(?:0|[1-9][0-9]*))\\)$', d['name'])\n" ++
      "        row_keys.append(dict(group=g, input=n, kind='definition', name=m[1]))\n" ++
      "      elif sc == 'outOfScope':\n" ++
      "        row_keys.append(dict(group=g, input=n, kind='unconverted', name=d['name']))\n" ++
      "    for imp in c['impls']:\n" ++
      "      row_keys.append(dict(group=g, input=n, kind='implementation', name=imp['name']))\n" ++
      "all_exp = json.loads(exp_p.read_bytes())\n" ++
      "rk_set = {fp._row_key(r) for r in row_keys}\n" ++
      "unit_exp = [r for r in all_exp if fp._row_key(r['key']) in rk_set]\n" ++
      "unit = dict(id='surface-all-0000', stage='surface-all', keys=sel_keys, rowKeys=row_keys, expected=unit_exp)\n" ++
      "py_dir.mkdir(parents=True, exist_ok=True)\n" ++
      "surf = fp._surface_part(py_dir, docs, idxs, sel_keys, cfg, independent=False)\n" ++
      "rows, prod_cnts = fp._read_surface_part(py_dir, unit, surf, cfg, (docs, idxs, scope_fn))\n" ++
      "inv = {p.relative_to(py_dir).as_posix(): {'bytes': p.stat().st_size} for p in py_dir.rglob('*') if p.is_file()}\n" ++
      "gate_err = ''\n" ++
      "try:\n" ++
      "  _cnts = fp._rows(unit, rows, inv)\n" ++
      "  fp._compared_part(unit, _cnts)\n" ++
      "except ValueError as e:\n" ++
      "  gate_err = str(e)\n" ++
      "passed = (gate_err == '')\n" ++
      "def norm_b(d):\n" ++
      "  return {k: d.get(k, 0) for k in ('acceptedAtBoth', 'comparisonOnly', 'productionOnly', 'acceptedAtNeither')}\n" ++
      "wa_reused = [o['batch']['reused'] for o in surf['inputs'] if o['key']['input'] == 'testdata/warnings/width-arithmetic.bnt'][0]\n" ++
      "norm_rows = [dict(key=r['key'], rust={k: r['rust'][k] for k in ('status', 'code', 'location')}, lean={k: r['lean'][k] for k in ('status', 'code', 'location')}, batch=r['batch'], proof=r['proof'], comparison=r['comparison'], reason=r['reason']) for r in rows]\n" ++
      "out = dict(passed=passed, gateError=gate_err, inputCount=len(surf['inputs']), rowCount=len(rows), widthArithReused=wa_reused, counts=surf['counts'], productionCounts=dict(initial=norm_b(prod_cnts['initial']), rechecked=norm_b(prod_cnts['rechecked'])), rows=norm_rows)\n" ++
      "out_p.write_text(json.dumps(out, indent=2) + '\\n', encoding='utf-8')\n" ++
      "sys.exit(0 if passed else 1)\n"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", pyScript, roots.formal.toString, desugarDir.toString, pyDir.toString,
                expFile.toString, fkPath.toString, pyObsP.toString],
      cwd := some roots.formal,
      env := baseEnv ++ #[("CARGO_TARGET_DIR", some cargoBase.toString)]
    }
    let (leanCmd, leanBaseArgs) ← expandCatalogStageCmd "surface-all" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$SOLVER", solver.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanArgs := leanBaseArgs ++ #[
      "--filter-keys", fkPath.toString,
      "--proof-steps", "100000",
      "--proof-multiplier", "10",
      "--max-rounds", "2"
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "surface-all" roots (some absBundle) preHash
    applyLeanMutation leanOut mutateLean?
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let classifySurfErr (err side : String) : String := classifyInputMutationFailure stage mutateInput? side err
    let (pyJ, leanJ) ← if !pyPassed && !leanPassed then do
      let pyErr ← if (← pyObsP.pathExists) then
        pure (((← readFileStrict pyObsP).getObjValAs? String "gateError").toOption.getD pyR.stderr)
      else pure pyR.stderr
      let leanErr := leanR.stderr ++ "\n" ++ leanR.stdout
      pure (
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifySurfErr pyErr "python"))],
        Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifySurfErr leanErr "lean"))]
      )
    else do
      let pyJ0 ← if (← pyObsP.pathExists) then do
        let raw ← readFileStrict pyObsP
        pure (Json.mkObj [
          ("passed", (raw.getObjVal? "passed").toOption.getD (Json.bool pyPassed)),
          ("inputCount", (raw.getObjVal? "inputCount").toOption.getD Json.null),
          ("rowCount", (raw.getObjVal? "rowCount").toOption.getD Json.null),
          ("widthArithReused", (raw.getObjVal? "widthArithReused").toOption.getD Json.null),
          ("counts", (raw.getObjVal? "counts").toOption.getD Json.null),
          ("productionCounts", (raw.getObjVal? "productionCounts").toOption.getD Json.null),
          ("rows", (raw.getObjVal? "rows").toOption.getD Json.null)
        ])
      else if !pyPassed then pure (Json.mkObj [("passed", Json.bool false)])
      else pure (Json.mkObj [("passed", Json.bool pyPassed), ("report", Json.str "<MISSING>")])
      let leanRepP := leanOut / "surface-report.json"
      let leanJ0 ← if (← leanRepP.pathExists) then do
        let lr ← readFileStrict leanRepP
        let waReused : Json := match lr.getObjVal? "inputs" with
          | .ok (.arr xs) =>
            match xs.find? (fun o => (o.getObjVal? "key" >>= (·.getObjValAs? String "input")).toOption == some "testdata/warnings/width-arithmetic.bnt") with
            | some o => (o.getObjVal? "batch" >>= (·.getObjVal? "reused")).toOption.getD Json.null
            | none => Json.null
          | _ => Json.null
        let normRows : Json := match lr.getObjVal? "rows" with
          | .ok (.arr rs) =>
            Json.arr (rs.map fun r =>
              let projJ (side : Json) : Json := Json.mkObj [
                ("status", (side.getObjVal? "status").toOption.getD Json.null),
                ("code", (side.getObjVal? "code").toOption.getD Json.null),
                ("location", (side.getObjVal? "location").toOption.getD Json.null)
              ]
              Json.mkObj [
                ("key", (r.getObjVal? "key").toOption.getD Json.null),
                ("rust", projJ ((r.getObjVal? "rust").toOption.getD Json.null)),
                ("lean", projJ ((r.getObjVal? "lean").toOption.getD Json.null)),
                ("batch", (r.getObjVal? "batch").toOption.getD Json.null),
                ("proof", (r.getObjVal? "proof").toOption.getD Json.null),
                ("comparison", (r.getObjVal? "comparison").toOption.getD Json.null),
                ("reason", (r.getObjVal? "reason").toOption.getD Json.null)
              ])
          | _ => Json.null
        pure (Json.mkObj [
          ("passed", (lr.getObjVal? "passed").toOption.getD (Json.bool leanPassed)),
          ("inputCount", (lr.getObjVal? "inputCount").toOption.getD Json.null),
          ("rowCount", (lr.getObjVal? "rowCount").toOption.getD Json.null),
          ("widthArithReused", waReused),
          ("counts", (lr.getObjVal? "counts").toOption.getD Json.null),
          ("productionCounts", (lr.getObjVal? "productionCounts").toOption.getD Json.null),
          ("rows", normRows)
        ])
      else if !leanPassed then pure (Json.mkObj [("passed", Json.bool false)])
      else pure (Json.mkObj [("passed", Json.bool leanPassed), ("report", Json.str "<MISSING>")])
      pure (pyJ0, leanJ0)
    let pyGateErr ← if (← pyObsP.pathExists) then
      pure (((← readFileStrict pyObsP).getObjValAs? String "gateError").toOption.getD "")
    else pure ""
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyGateErr ++ "\n" ++ pyR.stderr) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "surface-all" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 10. `named-final` (BOTH sides read real staged reports; Python calls legacy `formal_plan.py _named`, Lean runs Catalog command)
  if stage == "named-final" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [named-final]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let stDir ← match stagedDir? with
      | some d => toAbsPath d
      | none =>
        match ← IO.getEnv "BENITOITE_PARITY_NAMED_STAGED" with
        | some s => toAbsPath (System.FilePath.mk s)
        | none => throw (IO.userError "parity-check [named-final]: requires --staged-dir <dir> (or BENITOITE_PARITY_NAMED_STAGED) with staged upstream reports")
    let pySandbox := absOut / "py-sandbox"
    let leanSandbox := absOut / "lean-sandbox"
    let preHash ← hashCatalogSources "named-final" roots (some absBundle) #[stDir]
    stageCatalogSandbox "named-final" roots (some absBundle) leanSandbox
    -- Stage bundle into Python sandbox via hardlinks
    stagePairsHardlink #[
      (absBundle / "desugar", pySandbox / "desugar"),
      (absBundle / "coverage-source", pySandbox / "coverage-source")
    ]
    -- Stage scalar upstream JSON reports (copied unlinked into pySandbox so mtime is fresh and source files are untouched)
    let scalarStagedRels : List String := [
      "desugar/report.json",
      "desugar/builtin-report.json",
      "desugar/named-programs-coverage-report.json",
      "coverage-source/report.json",
      "coverage-source/future-report.json",
      "desugar/batch3/k3-exchange-results.json",
      "desugar/batch3/k4-exchange-results.json",
      "desugar/batch3/m1-exchange-results.json",
      "desugar/batch3/t3-exchange-results.json"
    ] ++ (["named-types", "named-declarations", "named-calls", "named-static-calls",
           "named-positional-holes", "named-annotation-only", "independent-program",
           "extensible-package", "generated-record-property", "checked-index-replay"].map fun st =>
      s!"desugar/{st}-surfaceCheck-report.json")
    let mut upPairsLean : Array (System.FilePath × System.FilePath) := #[
      (stDir / "desugar" / "p1-scope", leanSandbox / "desugar" / "p1-scope")
    ]
    for rel in scalarStagedRels do
      upPairsLean := upPairsLean.push (stDir / rel, leanSandbox / rel)
      let raw ← IO.FS.readFile (stDir / rel)
      writeUnlinked (pySandbox / rel) raw
    -- Stage `desugar/surface-check`: Lean reads real sharded plan layout when present; Python gets `proof-report.json`
    let hasShards ← (stDir / "desugar" / "surface-check" / "shards").isDir
    let hasProofRep ← (stDir / "desugar" / "surface-check" / "proof-report.json").pathExists
    if hasShards then
      upPairsLean := upPairsLean.push (stDir / "desugar" / "surface-check" / "shards",
                                       leanSandbox / "desugar" / "surface-check" / "shards")
      stagePairsHardlink upPairsLean
      -- Convert sharded plan reports into Python's `surface-check/proof-report.json` layout
      let convScript :=
        "import hashlib, json, os, sys\nfrom pathlib import Path\n" ++
        "shards_dir, py_des = Path(sys.argv[1]), Path(sys.argv[2])\n" ++
        "dest = py_des / 'surface-check'\n" ++
        "dest.mkdir(parents=True, exist_ok=True)\n" ++
        "def ref_file(base, path):\n" ++
        "  data = path.read_bytes()\n" ++
        "  return {'path': path.relative_to(base).as_posix(), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}\n" ++
        "def reloc(obj, pref):\n" ++
        "  if obj is None: return None\n" ++
        "  out = dict(obj)\n" ++
        "  out['path'] = f'{pref}/{obj[\"path\"]}'\n" ++
        "  return out\n" ++
        "def link_tree(src, dst):\n" ++
        "  dst.mkdir(parents=True, exist_ok=True)\n" ++
        "  for root, dirs, files in os.walk(src):\n" ++
        "    rel = Path(root).relative_to(src)\n" ++
        "    (dst / rel).mkdir(parents=True, exist_ok=True)\n" ++
        "    for fn in files:\n" ++
        "      s = Path(root) / fn\n" ++
        "      d = dst / rel / fn\n" ++
        "      if not d.exists(): os.link(s, d)\n" ++
        "combined = {\n" ++
        "  'version': 1, 'inputs': [], 'counts': {}, 'proofRuns': [], 'commandExits': [],\n" ++
        "  'sourceArtifacts': [ref_file(py_des, py_des / f'named-programs-{r}.json') for r in ('corpus','builtins','stdlib')]\n" ++
        "}\n" ++
        "for sdir in sorted(shards_dir.iterdir(), key=lambda p: p.name):\n" ++
        "  if not sdir.is_dir(): continue\n" ++
        "  pref = sdir.name\n" ++
        "  tgt = dest / pref\n" ++
        "  tgt.mkdir(parents=True, exist_ok=True)\n" ++
        "  for sub in sorted(sdir.glob('input-*')):\n" ++
        "    if sub.is_dir(): link_tree(sub, tgt / sub.name)\n" ++
        "  rep = json.loads((sdir / 'surface-report.json').read_text())\n" ++
        "  for row in rep['inputs']:\n" ++
        "    r2 = json.loads(json.dumps(row))\n" ++
        "    if r2.get('batch') is not None:\n" ++
        "      r2['batch']['report'] = reloc(r2['batch']['report'], pref)\n" ++
        "      for k, v in r2['batch']['counts'].items():\n" ++
        "        combined['counts'][k] = combined['counts'].get(k, 0) + v\n" ++
        "    combined['inputs'].append(r2)\n" ++
        "  for run in rep['proofRuns']:\n" ++
        "    rn = json.loads(json.dumps(run))\n" ++
        "    final_orig_path = sdir / rn['final']['path']\n" ++
        "    fdoc = json.loads(final_orig_path.read_text())\n" ++
        "    pe0 = fdoc.get('proofExchange')\n" ++
        "    if pe0 is None and 'outcomes' in fdoc:\n" ++
        "      for o in fdoc['outcomes']:\n" ++
        "        if 'proofExchange' in o:\n" ++
        "          pe0 = o['proofExchange']; break\n" ++
        "    basis0 = (pe0 or {}).get('basis') or {}\n" ++
        "    p_steps = str((basis0.get('proofSteps') or {}).get('value', 4096))\n" ++
        "    p_mult = str(basis0.get('proofMultiplier', 10))\n" ++
        "    rn['final'] = reloc(rn['final'], pref)\n" ++
        "    for rd in rn['rounds']:\n" ++
        "      for fld in ('issued','queries','responses','certificates','recheck'):\n" ++
        "        rd[fld] = reloc(rd[fld], pref)\n" ++
        "    combined['proofRuns'].append(rn)\n" ++
        "    tool = 'surfaceCheck' if rn['entry']['mode'] == 'program' else 'surfaceCheckAll'\n" ++
        "    combined['commandExits'].append({\n" ++
        "      'key': rn['key'],\n" ++
        "      'argv': [tool, '--proof-steps', p_steps, '--proof-multiplier', p_mult],\n" ++
        "      'exit': {'code': 0, 'signal': None, 'timedOut': False},\n" ++
        "      'artifact': rn['final'],\n" ++
        "      'proofExchange': True\n" ++
        "    })\n" ++
        "(dest / 'proof-report.json').write_text(json.dumps(combined, indent=2) + '\\n')\n"
      let convR ← runSimple {
        cmd := "python3",
        args := #["-B", "-c", convScript, (stDir / "desugar" / "surface-check" / "shards").toString, (pySandbox / "desugar").toString],
        cwd := some roots.formal, env := baseEnv
      }
      if convR.exitCode != 0 then
        throw (IO.userError s!"parity-check [named-final]: shard->proof-report conversion failed: {convR.stderr}")
    else if hasProofRep then
      upPairsLean := upPairsLean.push (stDir / "desugar" / "surface-check", leanSandbox / "desugar" / "surface-check")
      stagePairsHardlink upPairsLean
      stagePairsHardlink #[(stDir / "desugar" / "surface-check", pySandbox / "desugar" / "surface-check")]
    else
      throw (IO.userError s!"parity-check [named-final]: missing desugar/surface-check/shards or proof-report.json in {stDir}")
    -- Materialize Python's `p1-scope/named-programs-*.json` if staged dir holds Lean's `scoped-hashes.json` layout
    if (← (stDir / "desugar" / "p1-scope" / "named-programs-corpus.json").pathExists) then
      stagePairsHardlink #[(stDir / "desugar" / "p1-scope", pySandbox / "desugar" / "p1-scope")]
    else
      let scopeMatScript :=
        "import json, runpy, sys\nfrom pathlib import Path\n" ++
        "formal, py_des, st_out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])\n" ++
        "cn = runpy.run_path(str(formal / 'exchange/desugar_export/check_named.py'))\n" ++
        "manifest = cn['read'](cn['MANIFEST'])\n" ++
        "p1 = cn['P1_SCOPE']\n" ++
        "docs = [p1['named_program_document'](py_des, r) for r in cn['PROGRAM_ROLES'][:3]]\n" ++
        "scope = p1['named_scope'](py_des, manifest, docs)\n" ++
        "docs = [d if d.is_utf8_text else p1['named_program_document'](py_des, r, binary_json=False) for r, d in zip(cn['PROGRAM_ROLES'], docs)]\n" ++
        "docs.append(p1['named_program_document'](py_des, 'coverage', binary_json=False))\n" ++
        "inputs = list(docs[0].offsets)\n" ++
        "def_counts = {k: len(item['definitions']) for k, item in zip(inputs, docs[0].rows())}\n" ++
        "removed = {k: names for k, b, s in zip(inputs, docs[1].rows(), docs[2].rows()) if (names := p1['outside_references'](scope.names, b, s))}\n" ++
        "annots = p1['annotation_totals'](docs[0].rows(k for k in inputs if k not in removed)) if 'annotations' in docs[0].header else None\n" ++
        "cn['scoped_program_documents'](py_des, docs, removed, def_counts, annots, prepared=False)\n" ++
        "got = json.loads((py_des / 'p1-scope' / 'outside-inputs.json').read_text())\n" ++
        "exp = json.loads(st_out.read_text())\n" ++
        "assert got == exp, 'staged outside-inputs.json differs from materialized p1-scope'\n"
      let matR ← runSimple {
        cmd := "python3",
        args := #["-B", "-c", scopeMatScript, roots.formal.toString, (pySandbox / "desugar").toString,
                  (stDir / "desugar" / "p1-scope" / "outside-inputs.json").toString],
        cwd := some roots.formal, env := baseEnv
      }
      if matR.exitCode != 0 then
        throw (IO.userError s!"parity-check [named-final]: p1-scope materialization failed: {matR.stderr}")
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "tamper-proof-report" then
        let prSrc := pySandbox / "desugar" / "surface-check" / "proof-report.json"
        let prDoc ← readFileStrict prSrc
        let inps ← IO.ofExcept (reqArr prDoc "inputs" "proof-report.json")
        let mut target? : Option (Nat × String × String) := none
        for i in [:inps.size] do
          let row := inps[i]!
          -- `rustExcluded` is a JSON array of excluded items (empty means active)
          let rustExcl ← IO.ofExcept (reqArr row "rustExcluded" "proof-report.input")
          let outs ← IO.ofExcept (reqArr row "outsideNames" "proof-report.input")
          if rustExcl.isEmpty && outs.isEmpty then
            let rk ← IO.ofExcept (reqField row "key" "proof-report.input")
            let rg ← IO.ofExcept (reqStr rk "group" "proof-report.key")
            let ri ← IO.ofExcept (reqStr rk "input" "proof-report.key")
            target? := some (i, rg, ri)
            break
        let some (ti, tg, tn) := target?
          | throw (IO.userError "parity-check [named-final]: mutate-input tamper-proof-report found no active input")
        let mutRow := inps[ti]!.setObjVal! "outsideNames" (Json.arr #[Json.str "Tampered.outside"])
        let newDoc := prDoc.setObjVal! "inputs" (Json.arr (inps.set! ti mutRow))
        writeUnlinked prSrc (newDoc.pretty ++ "\n")
        let leanMutTarget ← if hasShards then do
          -- Apply the identical mutation to the matching shard's `surface-report.json` in `leanSandbox`
          let sRoot := leanSandbox / "desugar" / "surface-check" / "shards"
          let entries := (← sRoot.readDir).qsort (fun a b => a.fileName < b.fileName)
          let mut hit? : Option System.FilePath := none
          for e in entries do
            let sp := e.path / "surface-report.json"
            if (← sp.pathExists) then
              let sDoc ← readFileStrict sp
              let sInps ← IO.ofExcept (reqArr sDoc "inputs" e.fileName)
              let mut foundIdx? : Option Nat := none
              for j in [:sInps.size] do
                let r := sInps[j]!
                let rk ← IO.ofExcept (reqField r "key" e.fileName)
                let rg ← IO.ofExcept (reqStr rk "group" e.fileName)
                let ri ← IO.ofExcept (reqStr rk "input" e.fileName)
                if rg == tg && ri == tn then
                  foundIdx? := some j
                  break
              if let some j := foundIdx? then
                let mRow := sInps[j]!.setObjVal! "outsideNames" (Json.arr #[Json.str "Tampered.outside"])
                let mDoc := sDoc.setObjVal! "inputs" (Json.arr (sInps.set! j mRow))
                writeUnlinked sp (mDoc.pretty ++ "\n")
                hit? := some sp
                break
          match hit? with
          | some p => pure p
          | none => throw (IO.userError s!"parity-check [named-final]: tamper-proof-report target ({tg}, {tn}) not found in shards")
        else do
          let lp := leanSandbox / "desugar" / "surface-check" / "proof-report.json"
          writeUnlinked lp (newDoc.pretty ++ "\n")
          pure lp
        ovs := ovs.push (← recordInputOverride "--mutate-input:tamper-proof-report" leanMutTarget)
      else if spec == "tamper-desugar-report" then
        let ddSrc := stDir / "desugar" / "report.json"
        let ddDoc ← readFileStrict ddSrc
        let gObj ← IO.ofExcept (reqField ddDoc "golden" "report.json")
        let gpObj ← IO.ofExcept (reqField gObj "programs" "report.json.golden")
        let oldM ← IO.ofExcept (reqNat gpObj "matched" "report.json.golden.programs")
        let newGP := gpObj.setObjVal! "matched" (toJson (oldM - 1))
        let newG := gObj.setObjVal! "programs" newGP
        let newDoc := ddDoc.setObjVal! "golden" newG
        let txt := newDoc.pretty ++ "\n"
        writeUnlinked (pySandbox / "desugar" / "report.json") txt
        writeUnlinked (leanSandbox / "desugar" / "report.json") txt
        ovs := ovs.push (← recordInputOverride "--mutate-input:tamper-desugar-report" (leanSandbox / "desugar" / "report.json"))
      else
        throw (IO.userError s!"parity-check [named-final]: unknown --mutate-input '{spec}'")
    -- Python calls the real legacy stage entrypoint (`scripts/check/formal_plan.py _named`)
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "scripts/check/formal_plan.py", "_named",
                (pySandbox / "desugar").toString,
                (pySandbox / "coverage-source").toString,
                (pySandbox / "desugar" / "batch2").toString],
      cwd := some roots.formal, env := baseEnv
    }
    -- Lean runs the exact Catalog command with `BENITOITE_FORMAL_REPO` pointing to `leanSandbox`
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "named-final" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanEnv : Array (String × Option String) := #[
      ("BENITOITE_REPO", some (leanSandbox / "processor").toString),
      ("BENITOITE_FORMAL_REPO", some leanSandbox.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := leanEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "python.stdout.log") pyR.stdout
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    IO.FS.writeFile (absOut / "lean.stdout.log") leanR.stdout
    verifyCatalogSourcesUnchanged "named-final" roots (some absBundle) preHash #[stDir]
    applyLeanMutation leanOut mutateLean?
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    -- Classify stage-specific failure causes so unrelated failures never match
    let classifyNamedFailure (text : String) (side : String) : String := classifyInputMutationFailure stage mutateInput? side text
    -- Parse Python's real stdout summary line (`named programs: <N> inputs, <D> definitions, <C> coverage entries agree`)
    let parsePyNamedCounts (stdout : String) : Option (Nat × Nat × Nat) := Id.run do
      for raw in stdout.splitOn "\n" do
        let l := raw.trimAscii.toString
        if l.startsWith "named programs: " then
          let toks := ((l.drop "named programs: ".length).toString).splitOn " "
          -- Expected: [N, "inputs,", D, "definitions,", C, "coverage", "entries", "agree"]
          if toks.length >= 5 then
            match toks[0]!.toNat?, toks[2]!.toNat?, toks[4]!.toNat? with
            | some n, some d, some c => return some (n, d, c)
            | _, _, _ => pure ()
      return none
    let pyJ ← if !pyPassed then
      pure (Json.mkObj [
        ("passed", Json.bool false),
        ("failureReason", Json.str (classifyNamedFailure (pyR.stderr ++ "\n" ++ pyR.stdout) "python"))
      ])
    else do
      let (rInps, tDefs, tCov) := match parsePyNamedCounts pyR.stdout with
        | some (a, b, c) => (toJson a, toJson b, toJson c)
        | none => (Json.str "<MISSING>", Json.str "<MISSING>", Json.str "<MISSING>")
      let ncP := pySandbox / "coverage-source" / "named-report.json"
      let (ncM, ncMis, ncFuel) ← if (← ncP.pathExists) then do
        let j ← readFileStrict ncP
        pure (
          (j.getObjVal? "matched").toOption.getD Json.null,
          (j.getObjVal? "mismatched").toOption.getD Json.null,
          (j.getObjVal? "fuelExhausted").toOption.getD Json.null
        )
      else pure (Json.str "<MISSING>", Json.str "<MISSING>", Json.str "<MISSING>")
      let prP := pySandbox / "desugar" / "named-program-mutations-report.json"
      let progRej ← if (← prP.pathExists) then readFileStrict prP else pure (Json.str "<MISSING>")
      let prepP := pySandbox / "desugar" / "surface-preparation-rejections.json"
      let prepRej ← if (← prepP.pathExists) then readFileStrict prepP else pure (Json.str "<MISSING>")
      pure (Json.mkObj [
        ("passed", Json.bool true),
        ("routingInputs", rInps),
        ("totalDefinitions", tDefs),
        ("totalCoverageEntries", tCov),
        ("namedCoverageMatched", ncM),
        ("namedCoverageMismatched", ncMis),
        ("namedCoverageFuelExhausted", ncFuel),
        ("programRejections", progRej),
        ("preparationRejections", prepRej)
      ])
    let leanRepP := leanOut / "named-final-summary.json"
    let leanJ ← if !leanPassed && !(← leanRepP.pathExists) then
      pure (Json.mkObj [
        ("passed", Json.bool false),
        ("failureReason", Json.str (classifyNamedFailure (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"))
      ])
    else if (← leanRepP.pathExists) then do
      let lr ← readFileStrict leanRepP
      let prepP := leanOut / "surface-preparation-rejections.json"
      let prepRej ← if (← prepP.pathExists) then readFileStrict prepP else pure (Json.str "<MISSING>")
      pure (Json.mkObj [
        ("passed", (lr.getObjVal? "passed").toOption.getD (Json.bool leanPassed)),
        ("routingInputs", (lr.getObjVal? "routingInputs").toOption.getD Json.null),
        ("totalDefinitions", (lr.getObjVal? "totalDefinitions").toOption.getD Json.null),
        ("totalCoverageEntries", (lr.getObjVal? "totalCoverageEntries").toOption.getD Json.null),
        ("namedCoverageMatched", (lr.getObjVal? "namedCoverageMatched").toOption.getD Json.null),
        ("namedCoverageMismatched", (lr.getObjVal? "namedCoverageMismatched").toOption.getD Json.null),
        ("namedCoverageFuelExhausted", (lr.getObjVal? "namedCoverageFuelExhausted").toOption.getD Json.null),
        ("programRejections", (lr.getObjVal? "programRejections").toOption.getD Json.null),
        ("preparationRejections", prepRej)
      ])
    else pure (Json.mkObj [("passed", Json.bool leanPassed), ("report", Json.str "<MISSING>")])
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "named-final" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 11. `interval-collect` (Catalog command expansion + dual-side input mutation + stage-specific error classification)
  if stage == "interval-collect" then
    let some bDir := bundleDir? | throw (IO.userError "parity-check [interval-collect]: requires --bundle <dir>")
    let absBundle ← toAbsPath bDir
    let preHash ← hashCatalogSources "interval-collect" roots (some absBundle)
    let pySandbox := absOut / "py-sandbox"
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "interval-collect" roots (some absBundle) pySandbox
    stageCatalogSandbox "interval-collect" roots (some absBundle) leanSandbox
    let pyInt := pySandbox / "interval"
    IO.FS.createDirAll pyInt
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "corrupt-interval-header" then
        let rel := "desugar/independent-program-interval/interval-manifest.json"
        let doc ← readFileStrict (absBundle / rel)
        let mutDoc := doc.setObjVal! "version" (toJson (999 : Nat))
        let txt := mutDoc.pretty ++ "\n"
        writeUnlinked (pySandbox / rel) txt
        writeUnlinked (leanSandbox / rel) txt
        ovs := ovs.push (← recordInputOverride "--mutate-input:corrupt-interval-header" (leanSandbox / rel))
      else
        throw (IO.userError s!"parity-check [interval-collect]: unknown --mutate-input '{spec}'")
    let pyScript :=
      "import sys\nfrom pathlib import Path\n" ++
      "formal, cov, des, out = [Path(x) for x in sys.argv[1:5]]\n" ++
      "sys.path.insert(0, str(formal / 'scripts/check'))\n" ++
      "import formal_interval as fi\n" ++
      "fi.collect(dict(coverage=cov, desugar=des, interval=out))\n"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", pyScript, roots.formal.toString,
                (pySandbox / "coverage-source").toString,
                (pySandbox / "desugar").toString,
                pyInt.toString],
      cwd := some roots.formal, env := baseEnv
    }
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "interval-collect" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some leanSandbox, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "interval-collect" roots (some absBundle) preHash
    applyLeanMutation leanOut mutateLean?
    let classifyIcErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let normIc (passed : Bool) (dir : System.FilePath) (errTxt side : String) : IO Json := do
      let piP := dir / "program-inputs.json"
      let imP := dir / "input-manifest.json"
      if !(← piP.pathExists) || !(← imP.pathExists) then
        if !passed then return Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyIcErr errTxt side))]
        return Json.mkObj [("passed", Json.bool passed), ("report", Json.str "<MISSING>")]
      let piJ ← readFileStrict piP
      let imJ ← readFileStrict imP
      let piInps := (piJ.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]
      let imArts := (imJ.getObjVal? "artifacts" >>= (·.getArr?)).toOption.getD #[]
      let mut progs : List (String × Json) := []
      for fn in ["interval-summary.json", "interval-manifest.json", "interval-material.json",
                 "interval-manifest-corpus.json", "interval-observations.json"] do
        let p := dir / "programs" / fn
        let j ← if (← p.pathExists) then readFileStrict p else pure (Json.str "<MISSING>")
        progs := progs ++ [(fn, j)]
      let mut srcRows : Array (String × Json) := #[]
      let mut genPaths : Array String := #[]
      let mut genSelfConsistent : Bool := true
      for row in imArts do
        let rt := (row.getObjValAs? String "root").toOption.getD ""
        let rel := (row.getObjValAs? String "path").toOption.getD ""
        if rt == "interval" then
          genPaths := genPaths.push rel
          let fPath := dir / rel
          if !(← fPath.pathExists) then
            genSelfConsistent := false
          else
            let (actSz, actSha) ← hashFile fPath
            let recSz := (row.getObjValAs? Nat "bytes").toOption
            let recSha := (row.getObjValAs? String "sha256").toOption
            if recSz != some actSz || recSha != some actSha then
              genSelfConsistent := false
        else
          srcRows := srcRows.push (s!"{rt}\x00{rel}", row)
      let sortedSrc := (srcRows.qsort (fun a b => a.1 < b.1)).map Prod.snd
      let sortedGen := genPaths.qsort (· < ·)
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("programInputCount", toJson piInps.size),
        ("programInputsSha256", Json.str (hashString (canonical piJ))),
        ("programs", Json.mkObj progs),
        ("inputManifestKind", (imJ.getObjVal? "kind").toOption.getD Json.null),
        ("inputManifestVersion", (imJ.getObjVal? "version").toOption.getD Json.null),
        ("inputManifestArtifactCount", toJson imArts.size),
        ("sourceArtifactCount", toJson sortedSrc.size),
        ("sourceArtifactsSha256", Json.str (hashString (canonical (Json.arr sortedSrc)))),
        ("intervalGeneratedPaths", toJson sortedGen),
        ("intervalGeneratedSelfConsistent", Json.bool genSelfConsistent)
      ]
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let pyJ ← normIc pyPassed pyInt (pyR.stderr ++ "\n" ++ pyR.stdout) "python"
    let leanJ ← normIc leanPassed leanOut (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "interval-collect" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 12. `interval` (Catalog command expansion incl. `programs/` + 194 `caseNames` comparison + dual-side input mutation)
  if stage == "interval" then
    let some bDir := bundleDir?
      | throw (IO.userError "parity-check [interval]: requires --bundle <dir>")
    let bAbs ← toAbsPath bDir
    let (_, cliExe) ← resolveParityCli roots storeOpt?
    let intervalDiffExe := roots.formal / ".lake" / "build" / "bin" / "intervalDiff"
    let preHash ← hashCatalogSources "interval" roots (some bAbs)
    let pySandbox := absOut / "py-sandbox"
    let leanSandbox := absOut / "lean-sandbox"
    stageCatalogSandbox "interval" roots (some bAbs) pySandbox
    stageCatalogSandbox "interval" roots (some bAbs) leanSandbox
    -- Populate upstream `interval/programs/*` indices in both sandboxes (matching `interval-collect --index-base $SANDBOX/interval`)
    let indexFiles := [
      "interval-summary.json", "interval-manifest.json", "interval-material.json",
      "interval-manifest-corpus.json", "interval-observations.json"
    ]
    for sb in [pySandbox, leanSandbox] do
      let progs := sb / "interval" / "programs"
      IO.FS.createDirAll progs
      for fn in indexFiles do
        let idxDoc := Json.mkObj [
          ("kind", Json.str "interval-source-index"),
          ("version", toJson (1 : Nat)),
          ("sources", Json.arr #[
            Json.str s!"../../desugar/named-programs-interval/{fn}",
            Json.str s!"../../desugar/independent-program-interval/{fn}"
          ])
        ]
        writeUnlinked (progs / fn) (idxDoc.pretty ++ "\n")
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "tamper-rust-interval-body" then
        let rel := "interval/identity/point.json"
        let orig ← IO.FS.readFile (bAbs / rel)
        let mutated := orig.replace "\"integer\":{\"value\":42}" "\"integer\":{\"value\":43}"
        if mutated == orig then
          throw (IO.userError "parity-check [interval]: mutate-input tamper-rust-interval-body found no match in point.json")
        writeUnlinked (pySandbox / rel) mutated
        writeUnlinked (leanSandbox / rel) mutated
        ovs := ovs.push (← recordInputOverride "--mutate-input:tamper-rust-interval-body" (leanSandbox / rel))
      else
        throw (IO.userError s!"parity-check [interval]: unknown --mutate-input '{spec}'")
    let pyOut := absOut / "py-out"
    IO.FS.createDirAll pyOut
    let pyIntDir := pySandbox / "interval"
    let pyRustDirs : Array System.FilePath := #[
      pyIntDir / "programs",
      pyIntDir / "identity",
      pyIntDir / "manifest" / "manifest-interval",
      pyIntDir / "range" / "interval",
      pyIntDir / "vm" / "original",
      pyIntDir / "vm" / "instrumented",
      pyIntDir / "vm" / "range" / "original",
      pyIntDir / "vm" / "range" / "instrumented",
      pyIntDir / "vm" / "shifts" / "original",
      pyIntDir / "vm" / "shifts" / "instrumented"
    ]
    let mut pySharedArgs : Array String := #[
      "--source-dir", (pyIntDir / "identity").toString,
      "--vm-dir", (pyIntDir / "vm").toString,
      "--cli", cliExe.toString,
      "--executable", intervalDiffExe.toString
    ]
    for rd in pyRustDirs do
      pySharedArgs := pySharedArgs ++ #["--rust-dir", rd.toString]
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", (roots.formal / "tests" / "test_interval_exchange.py").toString,
                "--output", pyOut.toString] ++ pySharedArgs,
      cwd := some roots.formal, env := baseEnv
    }
    let (leanCmd, leanBaseArgs) ← expandCatalogStageCmd "interval" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", leanSandbox.toString),
      ("$OUT", leanOut.toString),
      ("$CLI", cliExe.toString),
      ("$FORMAL", roots.formal.toString)
    ]
    let leanR ← runSimple {
      cmd := leanCmd,
      args := leanBaseArgs ++ #["--jobs", "4"],
      cwd := some leanSandbox, env := baseEnv
    }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "interval" roots (some bAbs) preHash
    let leanCompDir := leanOut / "comparison"
    applyLeanMutation leanCompDir mutateLean?
    let sortStrArr (j : Json) : Json :=
      match j with
      | .arr xs =>
        let strs := xs.filterMap (·.getStr?.toOption) |>.qsort (· < ·)
        toJson strs
      | other => other
    let sortByField (fld : String) (j : Json) : Json :=
      match j with
      | .arr xs =>
        Json.arr (xs.qsort fun a b =>
          let ka := (a.getObjValAs? String fld).toOption.getD ""
          let kb := (b.getObjValAs? String fld).toOption.getD ""
          if ka != kb then ka < kb else canonical a < canonical b)
      | other => other
    let collectCaseNames (dir : System.FilePath) (isLean : Bool) : IO Json := do
      if isLean then
        let cnP := dir / "case-names.json"
        if (← cnP.pathExists) then
          return sortStrArr (← readFileStrict cnP)
        return Json.str "<MISSING>"
      else
        if !(← dir.pathExists) then return Json.str "<MISSING>"
        let entries ← dir.readDir
        let suffix := ".report.json"
        let mut names : Array String := #[]
        for e in entries do
          if e.fileName.endsWith suffix then
            names := names.push (e.fileName.dropEnd suffix.length).toString
        return toJson (names.qsort (· < ·))
    let classifyIntErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let normInterval (passed : Bool) (dir : System.FilePath) (isLean : Bool) (errTxt side : String) : IO Json := do
      let pmP := dir / "profile-manifest.json"
      let fsP := dir / "fuel-selection.json"
      let ssP := dir / "source-summary.json"
      let rsP := dir / "real-source-summary.json"
      let vaP := dir / "vm" / "vm-summary.json"
      let vrP := dir / "vm" / "range" / "range-vm-summary.json"
      let vsP := dir / "vm" / "shifts" / "shift-vm-summary.json"
      if !(← pmP.pathExists) || !(← fsP.pathExists) || !(← ssP.pathExists) ||
         !(← rsP.pathExists) || !(← vaP.pathExists) || !(← vrP.pathExists) || !(← vsP.pathExists) then
        if !passed then return Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyIntErr errTxt side))]
        return Json.mkObj [("passed", Json.bool passed), ("report", Json.str "<MISSING>")]
      let pmJ ← readFileStrict pmP
      let fsJ ← readFileStrict fsP
      let ssJ ← readFileStrict ssP
      let rsJ ← readFileStrict rsP
      let vaJ ← readFileStrict vaP
      let vrJ ← readFileStrict vrP
      let vsJ ← readFileStrict vsP
      let caseNamesJ ← collectCaseNames dir isLean
      let normReal (arrJ : Json) : Json :=
        match arrJ with
        | .arr xs =>
          Json.arr (xs.map fun r => Json.mkObj [
            ("inputs", (r.getObjVal? "inputs").toOption.getD Json.null),
            ("checkerFailed", (r.getObjVal? "checkerFailed").toOption.getD Json.null),
            ("comparedBodies", (r.getObjVal? "comparedBodies").toOption.getD Json.null),
            ("informativeBodies", (r.getObjVal? "informativeBodies").toOption.getD Json.null),
            ("depthExcluded", (r.getObjVal? "depthExcluded").toOption.getD Json.null),
            ("phaseDepth", (r.getObjVal? "phaseDepth").toOption.getD Json.null),
            ("nonBottomInformativeBodies", (r.getObjVal? "nonBottomInformativeBodies").toOption.getD Json.null),
            ("userWarnings", (r.getObjVal? "userWarnings").toOption.getD Json.null),
            ("parentCandidates", (r.getObjVal? "parentCandidates").toOption.getD Json.null),
            ("independentCandidates", (r.getObjVal? "independentCandidates").toOption.getD Json.null),
            ("independentInputs", (r.getObjVal? "independentInputs").toOption.getD Json.null),
            ("nonintegerMatchInputs", (r.getObjVal? "nonintegerMatchInputs").toOption.getD Json.null),
            ("bodyReturns", (r.getObjVal? "bodyReturns").toOption.getD Json.null),
            ("independentReturns", (r.getObjVal? "independentReturns").toOption.getD Json.null),
            ("counts", (r.getObjVal? "counts").toOption.getD Json.null),
            ("excluded", (r.getObjVal? "excluded").toOption.getD Json.null),
            ("phaseStops", sortByField "phase" ((r.getObjVal? "phaseStops").toOption.getD (Json.arr #[]))),
            ("notStartedDefinitions", (r.getObjVal? "notStartedDefinitions").toOption.getD Json.null),
            ("negativeCases", sortStrArr ((r.getObjVal? "negativeCases").toOption.getD (Json.arr #[]))),
            ("rustLeanMatched", (r.getObjVal? "rustLeanMatched").toOption.getD Json.null)
          ])
        | other => other
      let normShiftRuns (arrJ : Json) : Json :=
        match arrJ with
        | .arr xs =>
          sortByField "definition" (Json.arr (xs.map fun r => Json.mkObj [
            ("definition", (r.getObjVal? "definition").toOption.getD Json.null),
            ("standardName", (r.getObjVal? "standardName").toOption.getD Json.null),
            ("kind", (r.getObjVal? "kind").toOption.getD Json.null),
            ("width", (r.getObjVal? "width").toOption.getD Json.null),
            ("outside", (r.getObjVal? "outside").toOption.getD Json.null),
            ("reached", (r.getObjVal? "reached").toOption.getD Json.null),
            ("exit", (r.getObjVal? "exit").toOption.getD Json.null),
            ("errors", (r.getObjVal? "errors").toOption.getD Json.null),
            ("failureLocation", (r.getObjVal? "failureLocation").toOption.getD Json.null)
          ]))
        | other => other
      let normProfiles (j : Json) : Json :=
        match j.getObjVal? "profiles" with
        | .ok (.arr xs) =>
          Json.mkObj [
            ("requiredProfiles", (j.getObjVal? "requiredProfiles").toOption.getD Json.null),
            ("profiles", Json.arr (xs.map fun p => Json.mkObj [
              ("mode", (p.getObjVal? "mode").toOption.getD Json.null),
              ("profile", (p.getObjVal? "profile").toOption.getD Json.null),
              ("definitionCount", (p.getObjVal? "definitionCount").toOption.getD Json.null),
              ("comparedCount", (p.getObjVal? "comparedCount").toOption.getD Json.null),
              ("excludedCount", (p.getObjVal? "excludedCount").toOption.getD Json.null)
            ]))
          ]
        | _ => j
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("caseNames", caseNamesJ),
        ("profileManifest", normProfiles pmJ),
        ("fuelSelection", fsJ),
        ("sourceSummary", ssJ),
        ("realSources", normReal rsJ),
        ("vmArithmetic", Json.mkObj [
          ("compared", (vaJ.getObjVal? "compared").toOption.getD Json.null),
          ("excluded", (vaJ.getObjVal? "excluded").toOption.getD Json.null),
          ("operations", (vaJ.getObjVal? "operations").toOption.getD Json.null),
          ("markerFailureExcluded", (vaJ.getObjVal? "markerFailureExcluded").toOption.getD Json.null),
          ("negativeCases", sortStrArr ((vaJ.getObjVal? "negativeCases").toOption.getD (Json.arr #[]))),
          ("runs", sortByField "definition" ((vaJ.getObjVal? "runs").toOption.getD (Json.arr #[])))
        ]),
        ("vmRange", Json.mkObj [
          ("compared", (vrJ.getObjVal? "compared").toOption.getD Json.null),
          ("evaluationExcluded", (vrJ.getObjVal? "evaluationExcluded").toOption.getD Json.null),
          ("operations", (vrJ.getObjVal? "operations").toOption.getD Json.null),
          ("selectedOperations", (vrJ.getObjVal? "selectedOperations").toOption.getD Json.null),
          ("selectedOut", sortByField "definition" ((vrJ.getObjVal? "selectedOut").toOption.getD (Json.arr #[]))),
          ("independentObservations", (vrJ.getObjVal? "independentObservations").toOption.getD Json.null),
          ("negativeCases", sortStrArr ((vrJ.getObjVal? "negativeCases").toOption.getD (Json.arr #[]))),
          ("runs", sortByField "definition" ((vrJ.getObjVal? "runs").toOption.getD (Json.arr #[])))
        ]),
        ("vmShifts", Json.mkObj [
          ("declarations", (vsJ.getObjVal? "declarations").toOption.getD Json.null),
          ("vmRuns", (vsJ.getObjVal? "vmRuns").toOption.getD Json.null),
          ("compared", (vsJ.getObjVal? "compared").toOption.getD Json.null),
          ("independentOnly", (vsJ.getObjVal? "independentOnly").toOption.getD Json.null),
          ("evaluationExcluded", (vsJ.getObjVal? "evaluationExcluded").toOption.getD Json.null),
          ("wrapperDeclarations", (vsJ.getObjVal? "wrapperDeclarations").toOption.getD Json.null),
          ("wrapperOutsideRuns", (vsJ.getObjVal? "wrapperOutsideRuns").toOption.getD Json.null),
          ("operations", (vsJ.getObjVal? "operations").toOption.getD Json.null),
          ("negativeCases", sortStrArr ((vsJ.getObjVal? "negativeCases").toOption.getD (Json.arr #[]))),
          ("runs", normShiftRuns ((vsJ.getObjVal? "runs").toOption.getD (Json.arr #[])))
        ])
      ]
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let pyJ ← normInterval pyPassed pyOut false (pyR.stderr ++ "\n" ++ pyR.stdout) "python"
    let leanJ ← normInterval leanPassed leanCompDir true (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "interval" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  -- 13. `interval-manifest` (Catalog command expansion + full prep BEFORE mutation + stage-specific error classification)
  if stage == "interval-manifest" then
    let some bDir := bundleDir?
      | throw (IO.userError "parity-check [interval-manifest]: requires --bundle <dir>")
    let bAbs ← toAbsPath bDir
    let (_, cliExe) ← resolveParityCli roots storeOpt?
    let intervalDiffExe := roots.formal / ".lake" / "build" / "bin" / "intervalDiff"
    let preHash ← hashCatalogSources "interval-manifest" roots (some bAbs)
    let stageRoot := absOut / "staged"
    stageCatalogSandbox "interval-manifest" roots (some bAbs) stageRoot
    let stCov := stageRoot / "coverage-source"
    let stDes := stageRoot / "desugar"
    let stInt := stageRoot / "interval"
    let pyOut := absOut / "py-out"
    IO.FS.createDirAll pyOut
    let linkScript :=
      "import os, sys, json\n" ++
      "from pathlib import Path\n" ++
      "sys.path.insert(0, str(Path(sys.argv[1]) / 'scripts/check'))\n" ++
      "import formal_interval as fi\n" ++
      "def hl_tree(src, dst):\n" ++
      "  src, dst = Path(src), Path(dst)\n" ++
      "  dst.mkdir(parents=True, exist_ok=True)\n" ++
      "  for root, dirs, files in os.walk(src):\n" ++
      "    rel = Path(root).relative_to(src)\n" ++
      "    (dst / rel).mkdir(parents=True, exist_ok=True)\n" ++
      "    for fn in files:\n" ++
      "      t = dst / rel / fn\n" ++
      "      if not t.exists():\n" ++
      "        os.link(Path(root) / fn, t)\n" ++
      "def write_unlinked(p, obj):\n" ++
      "  p = Path(p)\n" ++
      "  if p.exists(): p.unlink()\n" ++
      "  fi.write(p, obj)\n" ++
      "st_cov, st_des, st_int = map(Path, sys.argv[2:5])\n" ++
      "progs = st_int / 'programs'\n" ++
      "progs.mkdir(parents=True, exist_ok=True)\n" ++
      "for fn in fi.SOURCE_FILES:\n" ++
      "  write_unlinked(progs / fn, dict(kind='interval-source-index', version=1,\n" ++
      "    sources=[os.path.relpath(st_des / (stem + '-interval') / fn, progs) for stem in ('named-programs', 'independent-program')]))\n" ++
      "roots = dict(coverage=st_cov, desugar=st_des, interval=st_int)\n" ++
      "exported = [row for row in fi.inventory(roots) if Path(row['path']).suffix in ('.json', '.bnt')\n" ++
      "            and 'report' not in Path(row['path']).name and 'results' not in Path(row['path']).name]\n" ++
      "write_unlinked(st_int / 'input-manifest.json', dict(kind='formal-interval-inputs', version=1, artifacts=exported))\n" ++
      "comp_src = sys.argv[5]\n" ++
      "if comp_src:\n" ++
      "  hl_tree(Path(comp_src), st_int / 'comparison')\n"
    let compSrcStr ← match ← IO.getEnv "BENITOITE_PARITY_INTERVAL_COMPARISON" with
      | some p =>
        let absSt ← toAbsPath (System.FilePath.mk p)
        if (← (absSt / "real-source-summary.json").pathExists) then pure absSt.toString
        else if (← (absSt / "comparison" / "real-source-summary.json").pathExists) then pure (absSt / "comparison").toString
        else pure ""
      | none => pure ""
    let linkR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", linkScript, roots.formal.toString,
                stCov.toString, stDes.toString, stInt.toString, compSrcStr],
      cwd := some roots.formal, env := baseEnv
    }
    if linkR.exitCode != 0 then
      throw (IO.userError s!"parity-check [interval-manifest]: staging failed: {linkR.stderr}")
    -- ALWAYS complete full upstream prep (identical to unmutated control) BEFORE applying any input mutation
    let g2Work := absOut / "prep-g2"
    let g2Rep := stDes / "batch3" / "g2-exchange-results.json"
    let rG2 ← runSimple {
      cmd := suiteExe.toString,
      args := #["batch-profile", "--formal-root", roots.formal.toString, "--profile", "g2",
                "--rust-dir", (stDes / "batch3" / "g2").toString, "--work", g2Work.toString,
                "--solver", (roots.formal / ".lake" / "build" / "bin" / "formalSuite").toString,
                "--output", g2Rep.toString],
      cwd := some roots.formal, env := baseEnv
    }
    if rG2.exitCode != 0 then
      throw (IO.userError s!"parity-check [interval-manifest]: batch-profile g2 prep failed: {rG2.stderr}")
    let rKd ← runSimple {
      cmd := suiteExe.toString,
      args := #["range-known-differences", "--formal-root", roots.formal.toString,
                "--cli", cliExe.toString, "--output-dir", (stDes / "range-known-differences").toString],
      cwd := some roots.formal, env := baseEnv
    }
    if rKd.exitCode != 0 then
      throw (IO.userError s!"parity-check [interval-manifest]: range-known-differences prep failed: {rKd.stderr}")
    let rBud ← runSimple {
      cmd := suiteExe.toString,
      args := #["range-budget",
                "--expected", (roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-budget" / "expected.json").toString,
                "--rust-dir", (bAbs / "desugar" / "range-budget").toString,
                "--output-dir", (stDes / "range-budget-comparison").toString],
      cwd := some roots.formal, env := baseEnv
    }
    if rBud.exitCode != 0 then
      throw (IO.userError s!"parity-check [interval-manifest]: range-budget prep failed: {rBud.stderr}")
    let rSrc ← runSimple {
      cmd := suiteExe.toString,
      args := #["range-sources", "--formal-root", roots.formal.toString,
                "--exports", (bAbs / "desugar" / "range-sources").toString,
                "--sources", (roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources").toString,
                "--report-inputs", (roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources" / "report-inputs").toString,
                "--report-expected", (roots.formal / "exchange" / "desugar_export" / "range-sources" / "report-expected.json").toString,
                "--cli", cliExe.toString,
                "--output", (stDes / "range-source-comparison").toString],
      cwd := some roots.formal, env := baseEnv
    }
    if rSrc.exitCode != 0 then
      throw (IO.userError s!"parity-check [interval-manifest]: range-sources prep failed: {rSrc.stderr}")
    if !(← (stInt / "comparison" / "real-source-summary.json").pathExists) then
      let rInt ← runSimple {
        cmd := suiteExe.toString,
        args := #["interval", "--formal-root", roots.formal.toString,
                  "--output", (stInt / "comparison").toString,
                  "--source-dir", (stInt / "identity").toString,
                  "--rust-dir", (stInt / "programs").toString,
                  "--rust-dir", (stInt / "identity").toString,
                  "--rust-dir", (stInt / "manifest" / "manifest-interval").toString,
                  "--rust-dir", (stInt / "range" / "interval").toString,
                  "--rust-dir", (stInt / "vm" / "original").toString,
                  "--rust-dir", (stInt / "vm" / "instrumented").toString,
                  "--rust-dir", (stInt / "vm" / "range" / "original").toString,
                  "--rust-dir", (stInt / "vm" / "range" / "instrumented").toString,
                  "--rust-dir", (stInt / "vm" / "shifts" / "original").toString,
                  "--rust-dir", (stInt / "vm" / "shifts" / "instrumented").toString,
                  "--vm-dir", (stInt / "vm").toString,
                  "--cli", cliExe.toString,
                  "--executable", intervalDiffExe.toString,
                  "--jobs", "4"],
        cwd := some roots.formal, env := baseEnv
      }
      if rInt.exitCode != 0 then
        throw (IO.userError s!"parity-check [interval-manifest]: interval prep failed: {rInt.stderr}")
    -- Apply input mutation AFTER prep is complete so the control run is guaranteed identical except for the mutation
    let mut ovs := inputOverrides
    if let some spec := mutateInput? then
      if spec == "tamper-input-manifest" then
        let imP := stInt / "input-manifest.json"
        let imDoc ← readFileStrict imP
        let arts ← IO.ofExcept (reqArr imDoc "artifacts" "input-manifest.json")
        if arts.isEmpty then throw (IO.userError "empty input-manifest.json artifacts")
        let row0 := arts[0]!
        let oldSha ← IO.ofExcept (reqStr row0 "sha256" "input-manifest.artifacts[0]")
        let flipped := (if oldSha.startsWith "0" then "1" else "0") ++ (oldSha.drop 1).toString
        let newDoc := imDoc.setObjVal! "artifacts" (Json.arr (arts.set! 0 (row0.setObjVal! "sha256" (Json.str flipped))))
        writeUnlinked imP (newDoc.pretty ++ "\n")
        ovs := ovs.push (← recordInputOverride "--mutate-input:tamper-input-manifest" imP)
      else
        throw (IO.userError s!"parity-check [interval-manifest]: unknown --mutate-input '{spec}'")
    -- Run Python `formal_interval.py` (`verify_inputs`, `check_source`×10, `check_independent`, `counts`)
    let pyScript :=
      "import runpy, sys\n" ++
      "from pathlib import Path\n" ++
      "formal, cov, des, intr, py_out, exe = map(Path, sys.argv[1:7])\n" ++
      "sys.path.insert(0, str(formal / 'scripts/check'))\n" ++
      "import formal_interval as fi\n" ++
      "roots = dict(coverage=cov, desugar=des, interval=intr)\n" ++
      "fi.verify_inputs(roots)\n" ++
      "checks = runpy.run_path(str(formal / 'exchange/desugar_export/interval/check-manifest.py'))\n" ++
      "sources = []\n" ++
      "for index, name in enumerate(fi.SOURCE_DIRS):\n" ++
      "  out = py_out / 'manifests' / str(index)\n" ++
      "  out.mkdir(parents=True, exist_ok=True)\n" ++
      "  sources.append(dict(directory=name, **checks['check_source'](intr / name, out, exe)))\n" ++
      "fi.write(py_out / 'manifest-comparison.json', dict(realSources=sources, independent=checks['check_independent'](intr / 'comparison')))\n" ++
      "fi.write(py_out / 'manifest.json', dict(kind='formal-interval-run', version=1, counts=fi.counts(roots)))\n"
    let pyR ← runSimple {
      cmd := "python3",
      args := #["-B", "-c", pyScript, roots.formal.toString, stCov.toString, stDes.toString,
                stInt.toString, pyOut.toString, intervalDiffExe.toString],
      cwd := some roots.formal, env := baseEnv
    }
    -- Lean runs the exact Catalog command
    let (leanCmd, leanArgs) ← expandCatalogStageCmd "interval-manifest" [
      ("$SUITE", suiteExe.toString),
      ("$SANDBOX", stageRoot.toString),
      ("$FORMAL", roots.formal.toString),
      ("$OUT", leanOut.toString)
    ]
    let leanR ← runSimple { cmd := leanCmd, args := leanArgs, cwd := some stageRoot, env := baseEnv }
    IO.FS.writeFile (absOut / "python.stderr.log") pyR.stderr
    IO.FS.writeFile (absOut / "lean.stderr.log") leanR.stderr
    verifyCatalogSourcesUnchanged "interval-manifest" roots (some bAbs) preHash
    applyLeanMutation leanOut mutateLean?
    let stripSeconds (arrJ : Json) : Json :=
      match arrJ with
      | .arr xs =>
        Json.arr (xs.map fun r =>
          match r with
          | .obj kvs => Json.mkObj (kvs.toArray.toList.filter fun (k, _) => k != "seconds")
          | other => other)
      | other => other
    let classifyImErr (txt side : String) : String := classifyInputMutationFailure stage mutateInput? side txt
    let normIm (passed : Bool) (dir : System.FilePath) (errTxt side : String) : IO Json := do
      let mcP := dir / "manifest-comparison.json"
      let mP := dir / "manifest.json"
      if !(← mcP.pathExists) || !(← mP.pathExists) then
        if !passed then return Json.mkObj [("passed", Json.bool false), ("failureReason", Json.str (classifyImErr errTxt side))]
        return Json.mkObj [("passed", Json.bool passed), ("report", Json.str "<MISSING>")]
      let mcJ ← readFileStrict mcP
      let mJ ← readFileStrict mP
      let cnt := (mJ.getObjVal? "counts").toOption.getD Json.null
      let rs := (cnt.getObjVal? "rangeSources").toOption.getD Json.null
      let rb := (cnt.getObjVal? "rangeBudgets").toOption.getD Json.null
      let kd := (cnt.getObjVal? "rangeKnownDifferences").toOption.getD Json.null
      return Json.mkObj [
        ("passed", Json.bool passed),
        ("manifestKind", (mJ.getObjVal? "kind").toOption.getD Json.null),
        ("manifestVersion", (mJ.getObjVal? "version").toOption.getD Json.null),
        ("independentManifests", (mcJ.getObjVal? "independent").toOption.getD Json.null),
        ("realSourceManifests", stripSeconds ((mcJ.getObjVal? "realSources").toOption.getD (Json.arr #[]))),
        ("sourceDirectories", (cnt.getObjVal? "sourceDirectories").toOption.getD Json.null),
        ("sourceEvidence", (cnt.getObjVal? "sourceEvidence").toOption.getD Json.null),
        ("profiles", (cnt.getObjVal? "profiles").toOption.getD Json.null),
        ("vm", (cnt.getObjVal? "vm").toOption.getD Json.null),
        ("log", (cnt.getObjVal? "log").toOption.getD Json.null),
        ("rangeSourceExpectedHashes", (cnt.getObjVal? "rangeSourceExpectedHashes").toOption.getD Json.null),
        ("rangeSourcesStatus", (rs.getObjVal? "status").toOption.getD Json.null),
        ("rangeSourcesGroups", (rs.getObjVal? "groups").toOption.getD Json.null),
        ("rangeSourcesDefinitions", (rs.getObjVal? "definitions").toOption.getD Json.null),
        ("rangeBudgetsSuccess", (rb.getObjVal? "success").toOption.getD Json.null),
        ("rangeBudgetPreparationRejected", (cnt.getObjVal? "rangeBudgetPreparationRejected").toOption.getD Json.null),
        ("rangeKnownDifferencesSuccess", (kd.getObjVal? "success").toOption.getD Json.null),
        ("rangeKnownDifferencesExclusions", (kd.getObjVal? "exclusions").toOption.getD Json.null)
      ]
    let pyPassed := pyR.exitCode == 0
    let leanPassed := leanR.exitCode == 0
    let pyJ ← normIm pyPassed pyOut (pyR.stderr ++ "\n" ++ pyR.stdout) "python"
    let leanJ ← normIm leanPassed leanOut (leanR.stderr ++ "\n" ++ leanR.stdout) "lean"
    let pyJ := withFailureReason stage mutateInput? "python" pyPassed (pyR.stderr ++ "\n" ++ pyR.stdout) pyJ
    let leanJ := withFailureReason stage mutateInput? "lean" leanPassed (leanR.stderr ++ "\n" ++ leanR.stdout) leanJ
    let rep0 := compareJsonObjects stage "interval-manifest" pyJ leanJ
    let rep := { rep0 with bothFailedSameReason := rep0.equal && bothFailedForMutation stage mutateInput? pyPassed leanPassed pyJ leanJ }
    return ← reportGenericOutcome absOut rep s!"passed={pyPassed}/{leanPassed}" mutateLean? ovs

  throw (IO.userError s!"parity-check stage '{stage}' is not handled by Group 4 runner")

/--
Run an input-side negative of a Group 4 stage together with its control.
The control runs the same stage with the same preparation and no mutation into `<output>-control` and
must end `MATCHED`. Only then the mutated run goes to `<output>`; it must end with both sides failing for
the reason registered in `inputMutationReason?`. Exit 0 means the mutation was detected that way.
-/
private def runInputMutationWithControl (roots : RepoRoots) (suiteExe : System.FilePath) (stage spec : String)
    (bundleDir? : Option System.FilePath) (outDir : System.FilePath) (storeOpt? : Option System.FilePath)
    (expectationsOverride? : Option System.FilePath) (stagedDir? : Option System.FilePath) : IO UInt32 := do
  let some (label, pyNeedle, leanNeedle) := inputMutationReason? stage spec
    | throw (IO.userError s!"parity-check [{stage}]: unknown --mutate-input '{spec}'")
  let absOut ← toAbsPath outDir
  let ctrlOut := System.FilePath.mk (absOut.toString ++ "-control")
  let ctrlRc ← runGroup4StageParity roots suiteExe stage bundleDir? ctrlOut storeOpt? expectationsOverride? none #[] none stagedDir?
  let ctrlStatus := ((← readFileStrict (ctrlOut / "parity-report.json")).getObjValAs? String "outcomeStatus").toOption.getD "<MISSING>"
  let ctrlJ := Json.mkObj [
    ("output", Json.str ctrlOut.toString), ("exitCode", toJson ctrlRc.toNat), ("outcomeStatus", Json.str ctrlStatus)
  ]
  let mutJ (verdict : String) (mutStatus : Json) : Json := Json.mkObj [
    ("spec", Json.str spec), ("expectedReason", Json.str label),
    ("pythonFailureText", Json.str pyNeedle), ("leanFailureText", Json.str leanNeedle),
    ("mutatedOutcomeStatus", mutStatus), ("control", ctrlJ), ("verdict", Json.str verdict)
  ]
  let stderr ← IO.getStderr
  if ctrlRc != 0 || ctrlStatus != "MATCHED" then
    ensureFreshDir absOut
    writePretty (absOut / "input-mutation.json") (mutJ "CONTROL_FAILED" Json.null)
    stderr.putStrLn s!"parity-check [{stage}]: CONTROL_FAILED (control {ctrlStatus}, exit {ctrlRc}); mutation '{spec}' not run"
    return 1
  let mutRc ← runGroup4StageParity roots suiteExe stage bundleDir? absOut storeOpt? expectationsOverride? none #[] (some spec) stagedDir?
  let mutRep ← readFileStrict (absOut / "parity-report.json")
  let mutStatus := (mutRep.getObjValAs? String "outcomeStatus").toOption.getD "<MISSING>"
  let detected := mutRc != 0 && mutStatus == "BOTH_FAILED_SAME_REASON"
  let verdict := if detected then "INPUT_MUTATION_DETECTED" else "INPUT_MUTATION_NOT_DETECTED"
  writePretty (absOut / "input-mutation.json") (mutJ verdict (Json.str mutStatus))
  if detected then
    IO.println s!"parity-check [{stage}]: INPUT_MUTATION_DETECTED (control=MATCHED, mutated={mutStatus}, reason={label})"
    return 0
  stderr.putStrLn s!"parity-check [{stage}]: INPUT_MUTATION_NOT_DETECTED (control=MATCHED, mutated={mutStatus}, expected reason={label})"
  return 1

private def isGroup4ParityStage (stage : String) : Bool :=
  stage == "range-known-differences" || stage == "range-budget" ||
  stage == "budget-whole-inner" || stage == "record-projection" ||
  stage == "list-value-length" || stage == "certificate-scan" ||
  stage == "proof-recheck" || stage == "range-sources" ||
  stage == "surface-all" || stage == "named-final" ||
  stage == "interval-collect" || stage == "interval" ||
  stage == "interval-manifest"

/-- Stages whose parity-check runner applies and records `--mutate-lean`. -/
def supportsMutateLean (stage : String) : Bool :=
  stage == "resource-compare" || isGroup3ParityStage stage ||
  (standardCheckStageConfig stage).isSome || isGroup4ParityStage stage

/-- Live Python-vs-Lean parity check across all ported stages (requires fresh `outDir`). -/
def runParityCheck (roots : RepoRoots) (planExe suiteExe : System.FilePath) (stage : String)
    (bundleDir? : Option System.FilePath) (outDir : System.FilePath)
    (corpusOverride? : Option System.FilePath := none)
    (storeOpt? : Option System.FilePath := none)
    (logOverride? : Option System.FilePath := none)
    (mutateLean? : Option String := none)
    (expectationsOverride? : Option System.FilePath := none)
    (mutateInput? : Option String := none)
    (stagedDir? : Option System.FilePath := none) : IO UInt32 := do
  -- Reject unsupported `--mutate-lean` or input override options at entry (exit 2)
  if mutateLean?.isSome && !supportsMutateLean stage then
    throw (IO.userError s!"parity-check [{stage}]: --mutate-lean is not supported for this stage")
  if mutateInput?.isSome && !isGroup4ParityStage stage then
    throw (IO.userError s!"parity-check [{stage}]: --mutate-input is only supported for Group 4 stages")
  if stagedDir?.isSome && stage != "named-final" then
    throw (IO.userError s!"parity-check [{stage}]: --staged-dir is only supported for named-final")
  if expectationsOverride?.isSome && stage != "budget-whole-inner" && stage != "surface-all" then
    throw (IO.userError s!"parity-check [{stage}]: --expectations is only supported for budget-whole-inner and surface-all")
  if corpusOverride?.isSome && stage == "budget-whole-inner" then
    throw (IO.userError "parity-check [budget-whole-inner]: use --expectations (not --corpus) to override formal-surface-expectations.json")
  let mut inputOverrides : Array InputOverrideRecord := #[]
  if let some p := corpusOverride? then
    inputOverrides := inputOverrides.push (← recordInputOverride "--corpus" p)
  if let some p := logOverride? then
    inputOverrides := inputOverrides.push (← recordInputOverride "--log" p)
  if let some p := expectationsOverride? then
    inputOverrides := inputOverrides.push (← recordInputOverride "--expectations" p)
  -- Verify freshness of all required Lean binaries before running any parity check
  let reqBins := parityStageLeanBins stage
  if !reqBins.isEmpty then
    verifyParityBinaries roots suiteExe reqBins storeOpt?
  -- 1. Whole-corpus coverage stages (`coverage-total`, `coverage-view-total`)
  if let some (corpusFileName, reportFileName) := coverageStageFiles stage then
    let absOut ← toAbsPath outDir
    ensureFreshDir absOut
    let corpusPath ← match corpusOverride? with
      | some p =>
        let absP ← toAbsPath p
        if !(← absP.pathExists) then throw (IO.userError s!"parity-check: corpus file not found: {absP}")
        pure absP
      | none =>
        let some bDir := bundleDir?
          | throw (IO.userError s!"parity-check [{stage}]: requires --bundle <dir> or --corpus <file>")
        locateCorpus (← toAbsPath bDir) corpusFileName
    let (pyJson?, pyPassed, pyErr, pyExit) ← runPythonCoverageStage roots stage corpusPath corpusFileName reportFileName (absOut / "python")
    let (leanJson?, leanPassed, leanErr, leanExit) ← runLeanCoverageStage roots suiteExe stage corpusPath reportFileName (absOut / "lean")
    let pySub ← IO.ofExcept (extractMaybeReport stage pyJson? pyPassed pyErr pyExit)
    let leanSub ← IO.ofExcept (extractMaybeReport stage leanJson? leanPassed leanErr leanExit)
    let report ← IO.ofExcept (compareCoverageSubstantive pySub leanSub)
    return ← reportParityOutcome absOut report inputOverrides
  -- 1b. Per-case coverage stages (`coverage`, `coverage-views`)
  if stage == "coverage" || stage == "coverage-views" then
    let corpusFileName := if stage == "coverage" then "named-all-corpus.json" else "future-corpus.json"
    let corpusPath ← match corpusOverride? with
      | some p => toAbsPath p
      | none =>
        let some bDir := bundleDir?
          | throw (IO.userError s!"parity-check [{stage}]: requires --bundle <dir> or --corpus <file>")
        locateCorpus (← toAbsPath bDir) corpusFileName
    return ← runCoverageShardParity roots suiteExe stage corpusFileName corpusPath outDir inputOverrides
  -- 2. Lean build stages (`lean-build` + 7 `build-*` stages)
  if let some targets := leanBuildStageTargets stage then
    return ← runLeanBuildParity roots stage targets outDir logOverride? inputOverrides
  -- 2b. Rust build & check stages (`proof-rust-build`, `build-cli`, `proof-rust-clippy`, `proof-rust-test`, `formal-check-test`)
  if let some kind := rustParityStageKind stage then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    return ← runRustStageParity roots stage kind outDir storeOpt?
  -- 3. Axiom audit stages (always sets BENITOITE_TYPE_AUDIT_AXIOMS_ONLY=1 & unsets BENITOITE_MEASURE_FIXTURE)
  if let some (auditFile, isLocal) := axiomStageConfig stage then
    match logOverride? with
    | some p =>
      let txt ← IO.FS.readFile (← toAbsPath p)
      return ← runAxiomLogParity roots planExe stage isLocal (some txt) none outDir inputOverrides
    | none =>
      if stage == "check-axioms" then
        -- Produce a clean audit log via `--run-audit` into a temp file and check via `--file`
        return ← runAxiomLogParity roots planExe stage isLocal none (some auditFile) outDir inputOverrides
      else
        -- Invoke Lean via its actual stage command form (`--run-audit`)
        return ← runAxiomLogParity roots planExe stage isLocal none (some auditFile) outDir inputOverrides
  -- 4. standard-bundle-retry
  if stage == "standard-bundle-retry" then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    return ← runRetryBundleParity roots planExe outDir
  -- 4b. Preparation scripts (`standard-preparation`, `resource-preparation`)
  if stage == "standard-preparation" then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    return ← runPreparationParity roots stage "tests/StandardPreparation.lean" outDir
  if stage == "resource-preparation" then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    return ← runPreparationParity roots stage "tests/ResourceQueryPreparation.lean" outDir
  -- 4c. `resource-compare`
  if stage == "resource-compare" then
    let tracesDir ← match corpusOverride? with
      | some p => toAbsPath p
      | none =>
        let some bDir := bundleDir?
          | throw (IO.userError "parity-check [resource-compare]: requires --bundle <dir> or --corpus <tracesDir>")
        let bAbs ← toAbsPath bDir
        let c1 := bAbs / "desugar" / "resource-trace"
        let c2 := bAbs / "resource-trace"
        if (← c1.pathExists) then pure c1 else pure c2
    return ← runResourceCompareParity roots suiteExe tracesDir outDir mutateLean? inputOverrides
  -- 5. Independent exchange stages (all 8)
  if let some scriptRel := independentStageScript stage then
    return ← runIndependentExchangeParity roots suiteExe stage scriptRel outDir corpusOverride? inputOverrides
  -- 6. Group 3 stages (all 32: p1-scope, program-*, desugar/builtins/coverage-program,
  --    standalone checks, 8 batch-profile-*, 10 named-input-*)
  if isGroup3ParityStage stage then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    let some bDir := bundleDir?
      | throw (IO.userError s!"parity-check [{stage}]: requires --bundle <dir>")
    return ← runGroup3StageParity roots suiteExe stage bDir outDir storeOpt? mutateLean?
  -- 7. Group 4 standard bundle certificate stages (10 stages)
  if (standardCheckStageConfig stage).isSome then
    if !inputOverrides.isEmpty then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    let some bDir := bundleDir?
      | throw (IO.userError s!"parity-check [{stage}]: requires --bundle <dir>")
    return ← runStandardCheckParity roots stage bDir outDir mutateLean?
  -- 8. Group 4 range, budget, and proof stages
  if isGroup4ParityStage stage then
    if !inputOverrides.isEmpty && stage != "budget-whole-inner" && stage != "surface-all" then
      throw (IO.userError s!"parity-check [{stage}]: input overrides are not supported for this stage")
    if let some spec := mutateInput? then
      if mutateLean?.isSome || !inputOverrides.isEmpty then
        throw (IO.userError s!"parity-check [{stage}]: --mutate-input cannot be combined with --mutate-lean or input overrides")
      return ← runInputMutationWithControl roots suiteExe stage spec bundleDir? outDir storeOpt? expectationsOverride? stagedDir?
    return ← runGroup4StageParity roots suiteExe stage bundleDir? outDir storeOpt? expectationsOverride? mutateLean? inputOverrides mutateInput? stagedDir?
  throw (IO.userError s!"parity-check stage '{stage}' is not yet ported")

/-- Compare two pre-generated generic parity verdict JSON files (`python` vs `lean`) for divergence-detection testing. -/
def runCompareGenericReports (stage : String) (pyPath leanPath outDir : System.FilePath) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let pyJson ← readFileStrict (← toAbsPath pyPath)
  let leanJson ← readFileStrict (← toAbsPath leanPath)
  let mut diffs : Array ParityDiff := #[]
  match pyJson, leanJson with
  | .obj pObj, .obj lObj =>
    let mut keys : Array String := #[]
    for (k, _) in pObj.toArray do
      if !keys.contains k then keys := keys.push k
    for (k, _) in lObj.toArray do
      if !keys.contains k then keys := keys.push k
    keys := keys.qsort (· < ·)
    for k in keys do
      let pv := (pObj.get? k).getD Json.null
      let lv := (lObj.get? k).getD Json.null
      if canonical pv != canonical lv then
        match pv, lv with
        | .arr pa, .arr la =>
          match compareRowArrays stage k pa la with
          | .ok rds => diffs := diffs ++ rds
          | .error _ => diffs := diffs.push { stage := stage, field := k, pythonValue := pv, leanValue := lv }
        | _, _ =>
          diffs := diffs.push { stage := stage, field := k, pythonValue := pv, leanValue := lv }
  | _, _ =>
    if canonical pyJson != canonical leanJson then
      diffs := diffs.push { stage := stage, field := "root", pythonValue := pyJson, leanValue := leanJson }
  let rep : GenericParityReport := {
    stage := stage, stageKind := "generic-compare", equal := diffs.isEmpty,
    python := pyJson, lean := leanJson, differences := diffs
  }
  reportGenericOutcome absOut rep s!"equal={rep.equal}, differences={diffs.size}"

/-- Compare two pre-generated coverage reports (`pythonReport` vs `leanReport`) substantively. -/
def runCompareReports (stage : String) (pyReportPath leanReportPath outDir : System.FilePath) : IO UInt32 := do
  if (coverageStageFiles stage).isNone then
    throw (IO.userError s!"compare-reports: unsupported coverage stage '{stage}'")
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let pyJson ← readFileStrict (← toAbsPath pyReportPath)
  let leanJson ← readFileStrict (← toAbsPath leanReportPath)
  let gateOf (j : Json) : Except String Bool := do
    let c ← reqNat j "cases" "report"
    let m ← reqNat j "matched" "report"
    let mm ← reqNat j "mismatched" "report"
    let fe ← reqNat j "fuelExhausted" "report"
    return c > 0 && fe == 0 && mm == 0 && m == c
  let pyPassed ← IO.ofExcept (gateOf pyJson)
  let leanPassed ← IO.ofExcept (gateOf leanJson)
  let pySub ← IO.ofExcept (extractCoverageSubstantive stage pyJson pyPassed (if pyPassed then none else some "coverage gate failed"))
  let leanSub ← IO.ofExcept (extractCoverageSubstantive stage leanJson leanPassed (if leanPassed then none else some "coverage gate failed"))
  let report ← IO.ofExcept (compareCoverageSubstantive pySub leanSub)
  reportParityOutcome absOut report

/-- Compare two pre-generated verdict JSONs (for negative divergence tests across every stage kind). -/
def runCompareVerdicts (stage : String) (pyPath leanPath outDir : System.FilePath) : IO UInt32 := do
  let absOut ← toAbsPath outDir
  ensureFreshDir absOut
  let pyJson ← readFileStrict (← toAbsPath pyPath)
  let leanJson ← readFileStrict (← toAbsPath leanPath)
  if stage == "standard-bundle-retry" then
    let rep ← IO.ofExcept (compareRetrySubstantive stage pyJson leanJson)
    return ← reportGenericOutcome absOut rep s!"equal={rep.equal}"
  else if (independentStageScript stage).isSome then
    let rep ← IO.ofExcept (compareIndependentSubstantive stage pyJson leanJson)
    return ← reportGenericOutcome absOut rep s!"equal={rep.equal}"
  else if (axiomStageConfig stage).isSome || (leanBuildStageTargets stage).isSome then
    let pySub : SubstantiveAxiomBuild ← IO.ofExcept (fromJson? pyJson)
    let leanSub : SubstantiveAxiomBuild ← IO.ofExcept (fromJson? leanJson)
    let rep := compareAxiomBuildSubstantive pySub leanSub
    return ← reportGenericOutcome absOut rep s!"equal={rep.equal}"
  else
    -- Generic structural comparison for Group 2 verdict JSONs (`coverage`, `resource-compare`, `preparation`, `rust-*`)
    let same := canonical pyJson == canonical leanJson
    let diffs : Array ParityDiff :=
      if same then #[] else #[{ stage := stage, field := "verdict", pythonValue := pyJson, leanValue := leanJson }]
    let rep : GenericParityReport := {
      stage := stage, stageKind := "generic", equal := same,
      python := pyJson, lean := leanJson, differences := diffs
    }
    return ← reportGenericOutcome absOut rep s!"equal={rep.equal}"

end FormalPlan.Parity
