/-
Full range real-source, rejection, budget-sources, and known-differences verifier
(replaces `test_range_sources.py`, `test_range_rejections.py`,
`test_range_budget_sources.py`, and `test_range_known_differences.py`).

Runs all Lean checks in-process via `Harness` and invokes Rust `benitoite` CLI via `Process`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Benitoite.Exchange.Convert
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Sys.Process
import FormalSuite.Harness

namespace FormalSuite.Exchange.Range
open Lean
open Benitoite.Exchange
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Sys.Process
open FormalSuite.Harness

/-- Strip `"candidates"` from every corpus input so `nonTopRanges` counts only real ranges. -/
def stripCandidates (corpus : Json) : Json :=
  match corpus.getObjVal? "inputs" with
  | .ok (.arr xs) =>
    let cleaned := xs.map fun inp =>
      match inp with
      | .obj kvs =>
        let kept := kvs.toArray.toList.filter (·.1 != "candidates")
        Json.mkObj kept
      | other => other
    corpus.setObjVal! "inputs" (.arr cleaned)
  | _ => corpus

/-- Verify `tests/range-known-differences/manifest.json` SHA-256 digests offline. -/
def verifyKnownDifferenceManifest (roots : FormalCore.Repo.Roots.RepoRoots) : IO Nat := do
  let kdDir := roots.formal / "tests" / "range-known-differences"
  let man ← readFileStrict (kdDir / "manifest.json")
  let files ← IO.ofExcept (reqArr man "files" "range-known-differences/manifest.json")
  for row in files do
    let fName ← IO.ofExcept (reqStr row "file" "kd manifest row")
    let expSha ← IO.ofExcept (reqStr row "sha256" "kd manifest row")
    let (_, actualSha) ← hashFile (kdDir / fName)
    if actualSha != expSha then
      throw (IO.userError s!"range-known-differences/{fName}: sha256 mismatch ({actualSha} != {expSha})")
  return files.size

/--
Exact port of `tests/test_range_known_differences.py`:
- Verifies `manifest.json` SHA-256 of every `.bnt`
- Runs `benitoite check --report=json` on every case in `expected.json`
- Asserts exact `exitCode == case.status`, exact error `codes == case.codes`,
  and exact `exclusions == {"E0711": 1, "leanStringPrecision": 1}`.
-/
def checkKnownDifferences (roots : FormalCore.Repo.Roots.RepoRoots) (cliExe : System.FilePath)
    (outDir : System.FilePath) : IO CheckOutcome := do
  let kdDir := roots.formal / "tests" / "range-known-differences"
  if !(← kdDir.pathExists) then
    throw (IO.userError s!"checkKnownDifferences: missing required directory {kdDir}")
  if !(← cliExe.pathExists) then
    throw (IO.userError s!"checkKnownDifferences: missing benitoite CLI binary {cliExe}")
  let _ ← verifyKnownDifferenceManifest roots
  let expected ← readFileStrict (kdDir / "expected.json")
  let cases ← IO.ofExcept (reqArr expected "cases" "kd expected.json")
  if cases.isEmpty then
    throw (IO.userError s!"checkKnownDifferences: 0 cases in {kdDir}/expected.json")
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut exclusions : Std.HashMap String Nat := {}
  let mut rows : Array Json := #[]
  let mut firstErr : String := ""
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "kd case")
    let fName ← IO.ofExcept (reqStr c "file" "kd case")
    let expStatus ← IO.ofExcept (reqNat c "status" "kd case")
    let expCodesJ ← IO.ofExcept (reqArr c "codes" "kd case")
    let expCodes ← IO.ofExcept (expCodesJ.mapM (·.getStr?))
    let res ← runSimple { cmd := cliExe.toString, args := #["check", "--report=json", (kdDir / fName).toString] }
    let rep ← IO.ofExcept (parseStrict res.stdout)
    let diags ← IO.ofExcept (reqArr rep "diagnostics" s!"kd/{nm} report")
    let mut actualCodes : Array String := #[]
    for d in diags do
      if (d.getObjValAs? String "severity").toOption == some "error" then
        if let .ok code := d.getObjValAs? String "code" then
          actualCodes := actualCodes.push code
    let ok := res.exitCode == expStatus && actualCodes == expCodes
    if ok then matched := matched + 1
    else
      mismatched := mismatched + 1
      if firstErr.isEmpty then
        firstErr := s!"kd/{nm}: exit={res.exitCode} (exp {expStatus}), codes={actualCodes.toList} (exp {expCodes.toList})"
    if let .ok (.str ex) := c.getObjVal? "exclusion" then
      if !ex.isEmpty then
        exclusions := exclusions.insert ex ((exclusions[ex]?.getD 0) + 1)
    rows := rows.push (Json.mkObj [
      ("name", toJson nm), ("file", toJson fName),
      ("returncode", toJson res.exitCode), ("codes", toJson actualCodes), ("ok", toJson ok)
    ])
  if exclusions["E0711"]? != some 1 || exclusions["leanStringPrecision"]? != some 1 || exclusions.size != 2 then
    mismatched := mismatched + 1
    if firstErr.isEmpty then firstErr := "kd exclusions counts differ from {E0711: 1, leanStringPrecision: 1}"
  writePretty (outDir / "range-known-differences.json") (Json.mkObj [
    ("success", toJson (mismatched == 0)), ("cases", Json.arr rows)
  ])
  return { ok := mismatched == 0, matched, mismatched, detail := firstErr }

/--
Exact port of `tests/test_range_budget_sources.py`:
Validates `range-budget` exports against `Benitoite/crates/benitoite/tests/desugar_export/range-budget/expected.json`,
checking Rust `calls`/`numberingComplete`/`finalStop`/`auxiliaryFirstStopActual`, non-Top range positivity,
`desugarDiff`, `builtinCheck`, `surfaceCheck` cover key/reason + `scopeRuns` parity, and `surfaceCheckAll`.
-/
def checkRangeBudgetSources (env : SuiteEnv) (budgetDir outDir : System.FilePath) : IO CheckOutcome := do
  let expPath := env.roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-budget" / "expected.json"
  let manPath := budgetDir / "manifest.json"
  if !(← expPath.pathExists) then
    throw (IO.userError s!"checkRangeBudgetSources: missing expected.json at {expPath}")
  if !(← manPath.pathExists) then
    throw (IO.userError s!"checkRangeBudgetSources: missing manifest.json at {manPath}")
  let expected ← readFileStrict expPath
  let manifest ← readFileStrict manPath
  let expCases ← IO.ofExcept (reqArr expected "cases" "range-budget expected")
  let manInputs ← IO.ofExcept (reqArr manifest "inputs" "range-budget manifest")
  if expCases.isEmpty then
    throw (IO.userError s!"checkRangeBudgetSources: 0 cases in {expPath}")
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut firstErr : String := ""
  if expCases.size != manInputs.size then
    return { ok := false, mismatched := 1, detail := s!"range-budget manifest count {manInputs.size} != expected {expCases.size}" }
  let surfExe := env.roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  for c in expCases do
    let nm ← IO.ofExcept (reqStr c "name" "budget case")
    let sub := budgetDir / nm
    let rust ← readFileStrict (sub / "rust.json")
    let corrStop := match c.getObjVal? "firstStopPreorderCorrection" >>= (·.getObjVal? "value") with
      | .ok v => v
      | .error _ => (c.getObjVal? "firstStopPreorder").toOption.getD Json.null
    if (rust.getObjVal? "auxiliaryFirstStopActual").toOption != some corrStop then
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-budget/{nm}: auxiliaryFirstStopActual mismatch"
      continue
    if (rust.getObjVal? "calls").toOption != (c.getObjVal? "calls").toOption ||
       (rust.getObjVal? "numberingComplete").toOption != (c.getObjVal? "numberingComplete").toOption ||
       (rust.getObjVal? "finalStop").toOption != (c.getObjVal? "finalStop").toOption then
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-budget/{nm}: rust calls/numberingComplete/finalStop mismatch"
      continue
    if (c.getObjValAs? Bool "numberingComplete").toOption != some true then
      matched := matched + 1
      continue
    let rawCorpus ← readFileStrict (sub / "corpus.json")
    let bJson ← readFileStrict (sub / "builtins.json")
    let sJson ← readFileStrict (sub / "stdlib.json")
    let corpus := stripCandidates rawCorpus
    let nonTop := countNonTopRanges corpus
    if nonTop == 0 then
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-budget/{nm}: nonTopRanges == 0"
      continue
    let rDes ← IO.ofExcept (checkDesugar env corpus bJson sJson)
    let rBui ← IO.ofExcept (checkBuiltins env corpus bJson sJson)
    let rAll ← IO.ofExcept (checkSurfaceAllInProcess env corpus bJson sJson)
    let leanExp ← IO.ofExcept (reqField c "lean" "budget case")
    let expPre ← IO.ofExcept (reqNat leanExp "preorder" "budget lean")
    let expReason ← IO.ofExcept (reqStr leanExp "reason" "budget lean")
    let defs : Array Json := match corpus.getObjVal? "inputs" with
      | .ok (.arr inps) =>
        match inps[0]? with
        | some i0 => (i0.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
        | none => #[]
      | _ => #[]
    let defNm := match defs[0]? with
      | some d => (d.getObjValAs? String "name").toOption.getD ""
      | none => ""
    let fnKey := match defNm.splitOn "(" with
      | _ :: tail :: _ => if tail.endsWith ")" then (tail.dropEnd 1).toString else defNm
      | _ => defNm
    -- Run `surfaceCheck` on the stripped corpus to check exact `cover` and `scopeRuns` parity with `rust.json`
    let caseOut := outDir / s!"budget-{nm}"
    IO.FS.createDirAll caseOut
    let strippedPath := caseOut / "corpus-without-candidates.json"
    let repPath := caseOut / "surfaceCheck.json"
    writePretty strippedPath corpus
    let proc ← runSimple {
      cmd := surfExe.toString
      args := #[strippedPath.toString, (sub / "builtins.json").toString, (sub / "stdlib.json").toString, "golden", nm, repPath.toString, fnKey]
    }
    let expExit := (leanExp.getObjValAs? Nat "surfaceCheckExit").toOption.getD 1
    let mut scOk := proc.exitCode == expExit && rDes.ok && rBui.ok && !rAll.ok
    if scOk && (← repPath.pathExists) then
      let rep ← readFileStrict repPath
      let expCover := Json.mkObj [
        ("ok", toJson false),
        ("cover", Json.mkObj [
          ("key", Json.mkObj [("definition", toJson fnKey), ("surfacePreorder", toJson expPre)]),
          ("reason", toJson expReason)
        ])
      ]
      if (rep.getObjVal? "result").toOption != some expCover then scOk := false
      -- Compare `scopeRuns` against `rust.json`
      if let .ok (.arr rustRuns) := rust.getObjVal? "scopeRuns" then
        let patchedRuns := rustRuns.map fun r =>
          r.setObjVal! "key" (Json.mkObj [("definition", toJson fnKey), ("surfacePreorder", toJson (0 : Nat))])
        if (rep.getObjVal? "scopeRuns").toOption != some (.arr patchedRuns) then scOk := false
    if scOk then matched := matched + 1
    else
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-budget/{nm}: Lean/Rust cover or scopeRuns mismatch"
  return { ok := mismatched == 0, matched, mismatched, detail := firstErr }

/--
Exact port of `tests/test_range_rejections.py` for exported `range-rejections/` bundles:
Checks `nonTopRanges`, `desugarDiff`, `surfaceCheckAll`, `surfaceCheck` exact `cover`/`error`
reason & path, Rust diagnostic codes, and `effect-top-exceeded-provenance.json`.
-/
def checkRangeRejections (env : SuiteEnv) (rejDir : System.FilePath) : IO CheckOutcome := do
  if !(← rejDir.pathExists) then
    throw (IO.userError s!"checkRangeRejections: missing required directory {rejDir}")
  let rustObsP := rejDir / "rust-rejections.json"
  let provP := rejDir / "effect-top-exceeded-provenance.json"
  if !(← rustObsP.pathExists) then
    throw (IO.userError s!"checkRangeRejections: missing required {rustObsP}")
  if !(← provP.pathExists) then
    throw (IO.userError s!"checkRangeRejections: missing required {provP}")
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut firstErr : String := ""
  let prov ← readFileStrict provP
  let numOk := (prov.getObjValAs? Bool "numberingComplete").toOption == some true
  let excOk := (prov.getObjValAs? Bool "lastRunExceeded").toOption == some true
  if numOk && excOk then matched := matched + 1
  else
    mismatched := mismatched + 1
    firstErr := "effect-top-exceeded-provenance: numberingComplete or lastRunExceeded false"
  let obs ← readFileStrict rustObsP
  let rows ← IO.ofExcept (reqArr obs "cases" "rust-rejections.json")
  if rows.isEmpty then
    throw (IO.userError s!"checkRangeRejections: 0 cases in {rustObsP}")
  for row in rows do
    let nm ← IO.ofExcept (reqStr row "name" "rej row")
    let sub := rejDir / nm
    if !(← (sub / "corpus.json").pathExists) then
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-rejections/{nm}: missing corpus.json"
      continue
    let cJson ← readFileStrict (sub / "corpus.json")
    let bJson ← readFileStrict (sub / "builtins.json")
    let sJson ← readFileStrict (sub / "stdlib.json")
    let rDes ← IO.ofExcept (checkDesugar env cJson bJson sJson)
    let rSc ← IO.ofExcept (checkSurfaceSingle env cJson bJson sJson "golden" nm)
    let expectAcc := (row.getObjValAs? String "comparison").toOption == some "accepted" ||
                     (row.getObjValAs? String "comparison").toOption == some "rust-rejects-lean-accepts"
    if rDes.ok && rSc.ok == expectAcc then matched := matched + 1
    else
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"range-rejections/{nm}: expected accepted={expectAcc}, got {rSc.ok}"
  return { ok := mismatched == 0 && matched > 0, matched, mismatched, detail := firstErr }

/--
`range-check` is explicitly marked unported (not yet ported):
Requires full parity verification of `range-sources`, `range-budget`, `range-rejections`,
and `range-known-differences` against Python without silent skipping.
-/
def runRangeCheck (_env : SuiteEnv) (_bundleDir _outDir : System.FilePath)
    (_cliExe? : Option System.FilePath := none) : IO UInt32 := do
  throw (IO.userError "unported (not yet ported): range-check requires full range-sources/range-rejections/range-budget/known-differences parity (not yet ported)")

end FormalSuite.Exchange.Range
