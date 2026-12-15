/-
Range & budget full-comparison stages:
1. `range-known-differences`
2. `range-budget`
3. `budget-whole-inner` (exact port of whole-budget runner,
   including `formal-surface-expectations.json` row verification and approved timeout handling)
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalSuite.Exchange.Named
import FormalSuite.Exchange.Expectations

namespace FormalSuite.Exchange.Group4Range
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalSuite.Exchange.Named
open FormalSuite.Exchange.Expectations

private def runTimedTool (exe : System.FilePath) (args : Array String) (timeoutSec : Nat := 60) :
    IO (Nat × String × String × Bool × Nat) := do
  let res ← runTimed {
    cmd := exe.toString
    args := args
    timeoutSec := some timeoutSec
  }
  return (res.exitCode, res.stdout, res.stderr, res.timedOut, res.elapsedMs)

private def redactLog (roots : RepoRoots) (s : String) : IO String := do
  let r1 := redactPaths roots s
  match ← IO.getEnv "HOME" with
  | some h =>
    if !h.isEmpty then return r1.replace h "<home>" else return r1
  | none => return r1

/-- Recursively replace every `"candidates"` object property with `[]`. -/
partial def stripCandidates : Json → Json
  | .arr xs => .arr (xs.map stripCandidates)
  | .obj kvs =>
    let pairs := kvs.toList.map fun (k, v) =>
      if k == "candidates" then (k, Json.arr #[])
      else (k, stripCandidates v)
    Json.mkObj pairs
  | other => other

/-- Count non-Top range occurrences outside `"candidates"`. -/
partial def countNonTopRanges (j : Json) : Nat :=
  let topRangeCanon := canonical (Json.mkObj [("fixed", Json.str "top")])
  let rec go : Json → Nat
    | .arr xs => xs.foldl (fun acc x => acc + go x) 0
    | .obj kvs =>
      kvs.toArray.foldl (fun acc (k, v) =>
        if k == "candidates" then acc
        else
          let own :=
            if k == "ix" then
              match v with
              | .obj ikvs =>
                if (ikvs.get? "fixed").getD (Json.str "top") != Json.str "top" then 1 else 0
              | _ => 0
            else if k == "ranges" then
              match v with
              | .arr rs =>
                rs.foldl (fun a r => a + (if canonical r != topRangeCanon then 1 else 0)) 0
              | _ => 0
            else 0
          acc + own + go v) 0
    | _ => 0
  go j

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def hasExactKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kvs =>
    kvs.size == keys.length && keys.all (fun k => (kvs.get? k).isSome)
  | _ => false

/-- Extract trailing `(fn:<digits>)` exchange key from a definition display name. -/
private def extractFnKey (defName : String) : Except String String := do
  match defName.splitOn "(fn:" with
  | _ :: rest =>
    let last := rest.getLast!
    if last.endsWith ")" then
      let digits := (last.dropEnd 1).toString
      if !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '9') then
        return "fn:" ++ digits
    throw s!"invalid definition name (expected trailing '(fn:<digits>)'): {defName}"
  | _ => throw s!"missing '(fn:<digits>)' in definition name: {defName}"

/-! ## 1. `range-known-differences` -/

/--
Range known-differences verification:
- Verifies SHA-256 of every file listed in `tests/range-known-differences/manifest.json`
- Runs `<cli> check --report=json <case.file>` for every case in `expected.json`
- Verifies exact exit code, error diagnostic code list, and exclusion counts `{"E0711": 1, "leanStringPrecision": 1}`
- Writes redacted `<case.name>.log` and `summary.json` into `outDir`.
-/
def runRangeKnownDifferences (roots : RepoRoots) (formalRoot cliExe outDir : System.FilePath) : IO Unit := do
  let kdDir := formalRoot / "tests" / "range-known-differences"
  if !(← kdDir.pathExists) then
    throw (IO.userError s!"range-known-differences: missing directory {kdDir}")
  if !(← cliExe.pathExists) then
    throw (IO.userError s!"range-known-differences: missing CLI binary {cliExe}")
  IO.FS.createDirAll outDir
  let expected ← readFileStrict (kdDir / "expected.json")
  let manifest ← readFileStrict (kdDir / "manifest.json")
  let files ← IO.ofExcept (reqArr manifest "files" "range-known-differences/manifest.json")
  for row in files do
    let fName ← IO.ofExcept (reqStr row "file" "manifest row")
    let expSha ← IO.ofExcept (reqStr row "sha256" "manifest row")
    let (_, actSha) ← hashFile (kdDir / fName)
    if actSha != expSha then
      throw (IO.userError s!"range-known-differences/{fName}: SHA-256 mismatch ({actSha} != {expSha})")
  let cases ← IO.ofExcept (reqArr expected "cases" "expected.json")
  let excludedTargets ← IO.ofExcept (reqField expected "excludedTargets" "expected.json")
  let outsideExclusions ← IO.ofExcept (reqField expected "outsideExclusions" "expected.json")
  let mut results : Array Json := #[]
  let mut exclusions : Std.HashMap String Nat := {}
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "kd case")
    let fName ← IO.ofExcept (reqStr c "file" "kd case")
    let expStatus ← IO.ofExcept (reqNat c "status" "kd case")
    let expCodesJ ← IO.ofExcept (reqArr c "codes" "kd case")
    let expCodes ← IO.ofExcept (expCodesJ.mapM (·.getStr?))
    let reason ← IO.ofExcept (reqField c "reason" "kd case")
    let exclJ ← IO.ofExcept (reqField c "exclusion" "kd case")
    let (rc, stdout, stderr, timedOut, _) ← runTimedTool cliExe #["check", "--report=json", (kdDir / fName).toString] 60
    if timedOut then
      throw (IO.userError s!"range-known-differences/{nm}: CLI timed out")
    IO.FS.writeFile (outDir / s!"{nm}.log") (← redactLog roots (stdout ++ stderr))
    if rc != expStatus then
      throw (IO.userError s!"range-known-differences/{nm}: exit={rc}, expected {expStatus}")
    let rep ← IO.ofExcept (parseStrict stdout)
    let diags ← IO.ofExcept (reqArr rep "diagnostics" s!"kd/{nm} report")
    let mut codes : Array String := #[]
    for d in diags do
      if (d.getObjValAs? String "severity").toOption == some "error" then
        let code ← IO.ofExcept (reqStr d "code" s!"kd/{nm} diagnostic")
        codes := codes.push code
    if codes != expCodes then
      throw (IO.userError s!"range-known-differences/{nm}: codes={codes.toList}, expected {expCodes.toList}")
    let targetVal : Json ← match exclJ with
      | .null => pure Json.null
      | .str ex =>
        if ex.isEmpty then throw (IO.userError s!"range-known-differences/{nm}: empty exclusion string")
        IO.ofExcept (reqField excludedTargets ex s!"excludedTargets[{ex}]")
      | _ => throw (IO.userError s!"range-known-differences/{nm}: invalid exclusion value")
    match exclJ with
    | .str ex =>
      exclusions := exclusions.insert ex ((exclusions[ex]?.getD 0) + 1)
    | _ => pure ()
    results := results.push (Json.mkObj [
      ("name", Json.str nm),
      ("returncode", toJson rc),
      ("codes", toJson codes),
      ("exclusion", exclJ),
      ("target", targetVal),
      ("reason", reason)
    ])
  if exclusions.size != 2 || exclusions["E0711"]? != some 1 || exclusions["leanStringPrecision"]? != some 1 then
    throw (IO.userError s!"range-known-differences: exclusions differ from E0711=1, leanStringPrecision=1")
  let exclObj := Json.mkObj [("E0711", toJson (1 : Nat)), ("leanStringPrecision", toJson (1 : Nat))]
  let summary := Json.mkObj [
    ("success", Json.bool true),
    ("scope", Json.str "名指ししたRustの結果と除外理由。Rust/Leanの同じ受理や理由の一致へ算入しない"),
    ("cases", Json.arr results),
    ("exclusions", exclObj),
    ("outsideExclusions", outsideExclusions)
  ]
  writePretty (outDir / "summary.json") summary
  IO.println s!"range-known-differences: {results.size} cases verified (E0711=1, leanStringPrecision=1)"

/-! ## 2. `range-budget` -/

/--
Range budget verification:
- Verifies `manifest.json` input names match `expected.json` case names
- Strictly requires `auxiliaryFirstStopMatches`, `auxiliaryFirstStopExpected`, `auxiliaryFirstStopActual`,
  `calls`, `numberingComplete`, `finalStop` (no silent fallback on missing fields)
- For numbering-incomplete cases: verifies every call has `preorder=null`, `required="top"`, `reason="budgetExceeded"`
- For numbering-complete cases: strips candidates recursively, verifies `nonTopRanges > 0`, runs compiled
  `surfaceCheck` (verifying `cover` key/reason AND exact `scopeRuns` equality against `rust.json`),
  `surfaceCheckAll`, `desugarDiff`, and `builtinCheck`.
-/
def runRangeBudget (roots : RepoRoots) (rustDir expectedPath outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let expected ← readFileStrict expectedPath
  let manifest ← readFileStrict (rustDir / "manifest.json")
  let expCases ← IO.ofExcept (reqArr expected "cases" "range-budget expected.json")
  let manInputs ← IO.ofExcept (reqArr manifest "inputs" "range-budget manifest.json")
  let expNames := (← expCases.mapM (fun r => IO.ofExcept (reqStr r "name" "expected case"))).qsort (· < ·)
  let manNames := (← manInputs.mapM (fun r => IO.ofExcept (reqStr r "name" "manifest input"))).qsort (· < ·)
  if expNames != manNames then
    throw (IO.userError s!"range-budget: manifest inputs {manNames.toList} != expected {expNames.toList}")
  let binDir := roots.formal / ".lake" / "build" / "bin"
  let scBin := binDir / "surfaceCheck"
  let scaBin := binDir / "surfaceCheckAll"
  let desBin := binDir / "desugarDiff"
  let biBin := binDir / "builtinCheck"
  let mut outCases : Array Json := #[]
  let mut auxMismatches : Array Json := #[]
  let mut auxStops : List (String × Json) := []
  let mut leanCompared : Nat := 0
  let mut scopeRunCompared : Nat := 0
  for c in expCases do
    let nm ← IO.ofExcept (reqStr c "name" "budget case")
    let srcDir := rustDir / nm
    let caseOut := outDir / nm
    IO.FS.createDirAll caseOut
    let rust ← readFileStrict (srcDir / "rust.json")
    let corrStop : Json ← match c.getObjVal? "firstStopPreorderCorrection" with
      | .ok obj => IO.ofExcept (reqField obj "value" s!"{nm} firstStopPreorderCorrection")
      | .error _ => pure ((c.getObjVal? "firstStopPreorder").toOption.getD Json.null)
    let auxActual ← IO.ofExcept (reqField rust "auxiliaryFirstStopActual" s!"{nm} rust.json")
    if canonical auxActual != canonical corrStop then
      throw (IO.userError s!"range-budget/{nm}: corrected auxiliary stop differs")
    auxStops := auxStops ++ [(nm, auxActual)]
    let auxMatches ← IO.ofExcept (reqBool rust "auxiliaryFirstStopMatches" s!"{nm} rust.json")
    let auxExpected ← IO.ofExcept (reqField rust "auxiliaryFirstStopExpected" s!"{nm} rust.json")
    if !auxMatches then
      auxMismatches := auxMismatches.push (Json.mkObj [
        ("name", Json.str nm),
        ("expected", auxExpected),
        ("actual", auxActual)
      ])
    let rCalls ← IO.ofExcept (reqArr rust "calls" s!"{nm} rust.json")
    let eCalls ← IO.ofExcept (reqArr c "calls" s!"{nm} expected")
    if canonical (.arr rCalls) != canonical (.arr eCalls) then
      throw (IO.userError s!"range-budget/{nm}: Rust calls differ from expected.json")
    let rNum ← IO.ofExcept (reqBool rust "numberingComplete" s!"{nm} rust.json")
    let eNum ← IO.ofExcept (reqBool c "numberingComplete" s!"{nm} expected")
    if rNum != eNum then
      throw (IO.userError s!"range-budget/{nm}: numberingComplete differs")
    let rFinal ← IO.ofExcept (reqField rust "finalStop" s!"{nm} rust.json")
    let eFinal ← IO.ofExcept (reqField c "finalStop" s!"{nm} expected")
    if canonical rFinal != canonical eFinal then
      throw (IO.userError s!"range-budget/{nm}: finalStop differs")
    if !eNum then
      for call in rCalls do
        if (call.getObjVal? "preorder").toOption != some Json.null ||
           (call.getObjValAs? String "required").toOption != some "top" ||
           (call.getObjValAs? String "reason").toOption != some "budgetExceeded" then
          throw (IO.userError s!"range-budget/{nm}: numbering-incomplete call failed top/budgetExceeded contract")
      outCases := outCases.push (Json.mkObj [
        ("name", Json.str nm),
        ("rustRules", toJson rCalls.size),
        ("lean", Json.str "notApplicable-numbering-limit")
      ])
      continue
    let rawCorpus ← readFileStrict (srcDir / "corpus.json")
    let corpus := stripCandidates rawCorpus
    let nonTop := countNonTopRanges corpus
    let leanExp ← IO.ofExcept (reqField c "lean" s!"{nm} expected")
    let expNonTopPos ← IO.ofExcept (reqBool leanExp "nonTopRangesPositive" s!"{nm} lean")
    if !expNonTopPos || nonTop == 0 then
      throw (IO.userError s!"range-budget/{nm}: nonTopRanges became 0")
    let corpusP := caseOut / "corpus-without-candidates.json"
    writePretty corpusP corpus
    let bPath := srcDir / "builtins.json"
    let sPath := srcDir / "stdlib.json"
    let cInputs ← IO.ofExcept (reqArr corpus "inputs" s!"{nm} corpus")
    if cInputs.isEmpty then throw (IO.userError s!"range-budget/{nm}: empty corpus inputs")
    let defs ← IO.ofExcept (reqArr cInputs[0]! "definitions" s!"{nm} input")
    if defs.size != 1 then throw (IO.userError s!"range-budget/{nm}: expected 1 definition, got {defs.size}")
    let def0 := defs[0]!
    let defScope ← IO.ofExcept (reqField def0 "scope" s!"{nm} def")
    if !hasExactKeys defScope ["inScope"] then
      throw (IO.userError s!"range-budget/{nm}: definition not exclusively inScope")
    let defName ← IO.ofExcept (reqStr def0 "name" s!"{nm} def")
    let key ← IO.ofExcept (extractFnKey defName)
    let expPre ← IO.ofExcept (reqNat leanExp "preorder" s!"{nm} lean")
    let expReason ← IO.ofExcept (reqStr leanExp "reason" s!"{nm} lean")
    let expScExit ← IO.ofExcept (reqNat leanExp "surfaceCheckExit" s!"{nm} lean")
    let expScaCat ← IO.ofExcept (reqStr leanExp "surfaceCheckAllCategory" s!"{nm} lean")
    let expScaContains ← IO.ofExcept (reqStr leanExp "surfaceCheckAllReasonContains" s!"{nm} lean")
    let expDesExit ← IO.ofExcept (reqNat leanExp "desugarDiffExit" s!"{nm} lean")
    let expectedKey := Json.mkObj [("definition", Json.str key), ("surfacePreorder", toJson expPre)]
    -- 1. surfaceCheck
    let scRepP := caseOut / "surfaceCheck.json"
    let (scRc, scOut, scErr, scTo, _) ← runTimedTool scBin #[corpusP.toString, bPath.toString, sPath.toString, "golden", nm, scRepP.toString, key] 60
    if scTo then throw (IO.userError s!"range-budget/{nm}: surfaceCheck timed out")
    IO.FS.writeFile (caseOut / "surfaceCheck.log") (← redactLog roots (scOut ++ scErr))
    if scRc != expScExit || !(← scRepP.pathExists) then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheck exit={scRc} (expected {expScExit})")
    let single ← readFileStrict scRepP
    let expRes := Json.mkObj [
      ("ok", Json.bool false),
      ("cover", Json.mkObj [("key", expectedKey), ("reason", Json.str expReason)])
    ]
    if canonical (← IO.ofExcept (reqField single "result" s!"{nm} surfaceCheck")) != canonical expRes then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheck result differs")
    let rustScopeRuns ← IO.ofExcept (reqArr rust "scopeRuns" s!"{nm} rust.json")
    let patchedRustRuns := rustScopeRuns.map fun row =>
      row.setObjVal! "key" (Json.mkObj [("definition", Json.str key), ("surfacePreorder", toJson (0 : Nat))])
    let leanScopeRuns ← IO.ofExcept (reqArr single "scopeRuns" s!"{nm} surfaceCheck.json")
    if patchedRustRuns.size != 1 || canonical (.arr leanScopeRuns) != canonical (.arr patchedRustRuns) then
      throw (IO.userError s!"range-budget/{nm}: scopeRuns differ")
    -- 2. surfaceCheckAll
    let scaRepP := caseOut / "surfaceCheckAll.json"
    let (scaRc, scaOut, scaErr, scaTo, _) ← runTimedTool scaBin #[corpusP.toString, bPath.toString, sPath.toString, scaRepP.toString] 60
    if scaTo || scaRc != 1 || !(← scaRepP.pathExists) then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheckAll exit={scaRc} (expected 1)")
    IO.FS.writeFile (caseOut / "surfaceCheckAll.log") (← redactLog roots (scaOut ++ scaErr))
    let allRep ← readFileStrict scaRepP
    if (allRep.getObjValAs? Nat "nonTopRanges").toOption != some nonTop then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheckAll nonTopRanges differs")
    let outcomes ← IO.ofExcept (reqArr allRep "outcomes" s!"{nm} surfaceCheckAll")
    if outcomes.size != 1 then
      throw (IO.userError s!"range-budget/{nm}: expected 1 outcome, got {outcomes.size}")
    if (outcomes[0]!.getObjValAs? String "category").toOption != some expScaCat then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheckAll category differs")
    let serOutcome := outcomes[0]!.compress
    if !hasSubstr serOutcome expScaContains || !hasSubstr serOutcome expReason then
      throw (IO.userError s!"range-budget/{nm}: surfaceCheckAll outcome missing expected reason substring")
    -- 3. desugarDiff
    let desRepP := caseOut / "desugarDiff.json"
    let (desRc, desOut, desErr, desTo, _) ← runTimedTool desBin #[corpusP.toString, bPath.toString, sPath.toString, desRepP.toString] 60
    if desTo || desRc != expDesExit || !(← desRepP.pathExists) then
      throw (IO.userError s!"range-budget/{nm}: desugarDiff exit={desRc} (expected {expDesExit})")
    IO.FS.writeFile (caseOut / "desugarDiff.log") (← redactLog roots (desOut ++ desErr))
    let desRep ← readFileStrict desRepP
    let gDefs ← IO.ofExcept ((← IO.ofExcept (desRep.getObjVal? "golden")).getObjVal? "definitions")
    let expGDefs := Json.mkObj [("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
    if canonical gDefs != canonical expGDefs || (desRep.getObjValAs? Nat "nonTopRanges").toOption != some nonTop then
      throw (IO.userError s!"range-budget/{nm}: desugarDiff mismatch")
    -- 4. builtinCheck
    let biRepP := caseOut / "builtinCheck.json"
    let (biRc, biOut, biErr, biTo, _) ← runTimedTool biBin #[corpusP.toString, bPath.toString, sPath.toString, biRepP.toString] 60
    if biTo || biRc != 0 || !(← biRepP.pathExists) then
      throw (IO.userError s!"range-budget/{nm}: builtinCheck exit={biRc}")
    IO.FS.writeFile (caseOut / "builtinCheck.log") (← redactLog roots (biOut ++ biErr))
    let biRep ← readFileStrict biRepP
    if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
       (biRep.getObjValAs? Nat "checkedInputs").toOption != some 1 then
      throw (IO.userError s!"range-budget/{nm}: builtinCheck mismatch")
    leanCompared := leanCompared + 1
    scopeRunCompared := scopeRunCompared + 1
    outCases := outCases.push (Json.mkObj [
      ("name", Json.str nm),
      ("rustRules", toJson rCalls.size),
      ("key", expectedKey),
      ("scopeRunsCompared", Json.bool true),
      ("reason", Json.str expReason),
      ("nonTopRangesWithoutCandidates", toJson nonTop),
      ("definitions", toJson (1 : Nat)),
      ("lean", Json.str "compared")
    ])
  let summary := Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("success", Json.bool true),
    ("cases", Json.arr outCases),
    ("rustOnlyCases", toJson (1 : Nat)),
    ("auxiliaryExpectedMismatches", Json.arr auxMismatches),
    ("auxiliaryFirstStops", Json.mkObj auxStops),
    ("auxiliaryExpectedMismatchCount", toJson auxMismatches.size),
    ("leanComparedCases", toJson leanCompared),
    ("leanPreparationRejectedCases", toJson (0 : Nat)),
    ("requiredReasonComparisons", toJson leanCompared),
    ("scopeRunComparisons", toJson scopeRunCompared)
  ]
  writePretty (outDir / "summary.json") summary
  IO.println s!"range-budget: {outCases.size} cases verified (leanCompared={leanCompared}, scopeRuns={scopeRunCompared})"

/-! ## 3. `budget-whole-inner` (pure helpers + full approval-checked stage) -/

/-- Exact pure port of `scopeRunsMatch`. -/
def scopeRunsMatch (report observed : Json) (defKey : String) : Bool :=
  match report.getObjVal? "scopeRuns", observed.getObjVal? "budget" with
  | .ok (.arr leanScopeRuns), .ok (.arr obsBudget) =>
    let expRunKey := canonical (Json.mkObj [("definition", Json.str defKey), ("surfacePreorder", toJson (0 : Nat))])
    let matchedLean := leanScopeRuns.filter fun row =>
      (row.getObjVal? "key").toOption.map canonical == some expRunKey
    let defBudget := obsBudget.filter fun row =>
      (row.getObjValAs? Bool "defaultLimits").toOption == some true
    if matchedLean.size != 1 || defBudget.size != 1 then false
    else
      match defBudget[0]!.getObjVal? "scopeRuns" with
      | .ok (.arr rustRuns) =>
        if rustRuns.size != 1 then false
        else
          let lr := matchedLean[0]!
          let rr := rustRuns[0]!
          match lr.getObjVal? "legacy", rr.getObjVal? "legacy", lr.getObjVal? "at", rr.getObjVal? "at" with
          | .ok ll, .ok rl, .ok la, .ok ra =>
            canonical ll == canonical rl && canonical la == canonical ra
          | _, _, _, _ => false
      | _ => false
  | _, _ => false

/-- Extract matched Lean scopeRun `{legacy, at}` for summary reporting when present. -/
private def extractMatchedScopeRun (report : Json) (defKey : String) : Json :=
  match report.getObjVal? "scopeRuns" with
  | .ok (.arr leanScopeRuns) =>
    let expRunKey := canonical (Json.mkObj [("definition", Json.str defKey), ("surfacePreorder", toJson (0 : Nat))])
    let matched := leanScopeRuns.filter fun row =>
      (row.getObjVal? "key").toOption.map canonical == some expRunKey
    if matched.size == 1 then
      let r := matched[0]!
      Json.mkObj [
        ("legacy", (r.getObjVal? "legacy").toOption.getD Json.null),
        ("at", (r.getObjVal? "at").toOption.getD Json.null)
      ]
    else Json.null
  | _ => Json.null

structure BudgetProcessExit where
  code : Option Nat
  signal : Option Nat
  timedOut : Bool
  deriving BEq, Repr

def budgetProcessExitJson (e : BudgetProcessExit) : Json :=
  Json.mkObj [
    ("code", match e.code with | some n => toJson n | none => Json.null),
    ("signal", match e.signal with | some n => toJson n | none => Json.null),
    ("timedOut", Json.bool e.timedOut)
  ]

def budgetWholeRowKey : Json :=
  Json.mkObj [
    ("group", Json.str "golden"),
    ("input", Json.str "budget-whole-inner"),
    ("kind", Json.str "program"),
    ("name", Json.null)
  ]

/--
Exact pure port of `buildBudgetWholeRow`:
Derives `comparison`, `reason`, `rust`, `lean` (including `lean.code` solely from observation),
and `witnesses` from the actual process exit, wall time, optional `surface.json`, and approval rows.
-/
def buildBudgetWholeRow (expectedRows : Array Json) (observed : Json)
    (procExit : BudgetProcessExit) (wallNanos timeoutSec : Nat)
    (logWitness : String) (surfaceDoc? : Option Json) (surfaceWitness? : Option String) :
    Except String (Json × Option String) := do
  let rust := Json.mkObj [
    ("status", Json.str "rejected"),
    ("code", Json.str "E0519"),
    ("location", Json.null),
    ("detail", observed)
  ]
  let mut lean := Json.mkObj [
    ("status", Json.str "unknown"),
    ("code", Json.null),
    ("location", Json.null),
    ("detail", budgetProcessExitJson procExit)
  ]
  let mut comparison : String := "mismatched"
  let mut reason : Json := Json.str "whole-budget comparison failed"
  let mut witnesses : Array Json := #[Json.str logWitness]
  let mut defKey? : Option String := none
  if procExit.timedOut then
    reason := Json.str "budgetWholeInnerTimeout"
    let cleanTimeout := procExit.code.isNone && procExit.signal.isNone && procExit.timedOut
    if isApprovedBudgetTimeout "budget-whole-inner" expectedRows && cleanTimeout && wallNanos >= timeoutSec * 1000000000 then
      comparison := "notComparable"
  else if let some actual := surfaceDoc? then
    let verdict ← reqField actual "result" "surface.json"
    if let some sw := surfaceWitness? then
      witnesses := witnesses.push (Json.str sw)
    let okFlag := (verdict.getObjValAs? Bool "ok").toOption
    let cleanZero := procExit.code == some 0 && procExit.signal.isNone && !procExit.timedOut
    let cleanOne := procExit.code == some 1 && procExit.signal.isNone && !procExit.timedOut
    if okFlag == some true && cleanZero then
      lean := Json.mkObj [
        ("status", Json.str "accepted"),
        ("code", Json.null),
        ("location", Json.null),
        ("detail", Json.null)
      ]
    else if okFlag == some false && cleanOne then
      let mut leanCode : Json := Json.null
      if let .ok cover := verdict.getObjVal? "cover" then
        if (cover.getObjValAs? String "reason").toOption == some "budgetExceeded" then
          leanCode := Json.str "E0519"
          let dk ← reqStr (← reqField cover "key" "result.cover") "definition" "result.cover.key"
          defKey? := some dk
          if scopeRunsMatch actual observed dk then
            comparison := "expectedRejection"
            reason := Json.str "budgetExceeded"
          else
            reason := Json.str "scopeRunsDiffer"
      lean := Json.mkObj [
        ("status", Json.str "rejected"),
        ("code", leanCode),
        ("location", Json.null),
        ("detail", verdict)
      ]
  let row := Json.mkObj [
    ("key", budgetWholeRowKey),
    ("rust", rust),
    ("lean", lean),
    ("batch", Json.null),
    ("comparison", Json.str comparison),
    ("reason", reason),
    ("witnesses", Json.arr witnesses),
    ("proof", Json.null)
  ]
  return (row, defKey?)

/-- Budget-whole gate status and comparison exit (`evaluateBudgetWholeGate`). -/
def evaluateBudgetWholeGate (expectedRows : Array Json) (row : Json) (procExit : BudgetProcessExit)
    (inventoryPaths : Std.HashSet String) : Except String ComparisonCounts := do
  let cmp ← reqStr row "comparison" "budget row"
  let partOk : Bool :=
    if cmp == "expectedRejection" then
      procExit.code == some 1 && procExit.signal.isNone && !procExit.timedOut
    else if cmp == "notComparable" then
      true
    else
      procExit.code == some 0 && procExit.signal.isNone && !procExit.timedOut
  let counts ← verifyComparisonRows "budget-whole-inner" #[budgetWholeRowKey] expectedRows #[row] inventoryPaths
  if !partOk then
    throw s!"budget-whole-inner: unexpected process exit for comparison='{cmp}' (code={procExit.code}, timedOut={procExit.timedOut})"
  return counts

/--
Budget-whole-inner stage (`runBudgetWholeInner`), built on `buildBudgetWholeRow` +
`evaluateBudgetWholeGate`:
- Verifies all 5 source files in `whole-budget/source/source-artifacts.json`
- Verifies `whole-budget/at-entry/rust-observed.json` diagnostic (`Some(E0519)`, `whole`/`operations`, default limits)
- Validates all 3 exchange documents with `Expectations.validateExchangeTriple` (versions, unique aligned keys,
  equal `standardTable`, body limits) and checks default `scopeAcceptance.limits`
- Loads and validates `formal-surface-expectations.json` for `budget-whole-inner`
- Runs `surfaceCheck` with `timeoutSec`, builds row purely from observation (including approved timeout path),
  and enforces `evaluateBudgetWholeGate` (the comparison-row and budget-part checks)
- Writes `budget-whole-inner.json`.
-/
def runBudgetWholeInner (roots : RepoRoots) (wholeBudgetDir expectationsPath outDir : System.FilePath)
    (timeoutSec : Nat := 600) : IO Unit := do
  IO.FS.createDirAll outDir
  -- Approval decision document existence on disk is checked by the dedicated `check-evidence`
  -- stage (whose TaskKey binds those documents), keeping this stage strictly within its sandbox inputs.
  let _ := roots
  let allExps ← loadExpectations expectationsPath none
  let expectedRows ← IO.ofExcept (filterExpectationsForRowKeys allExps #[budgetWholeRowKey])
  let srcDir := wholeBudgetDir / "source"
  let atEntryDir := wholeBudgetDir / "at-entry"
  -- 1. Verify source-artifacts.json (exact 5 files, bytes, SHA-256)
  let artDoc ← readFileStrict (srcDir / "source-artifacts.json")
  let artRows ← match artDoc with
    | .arr xs => pure xs
    | _ => throw (IO.userError "budget-whole-inner: source-artifacts.json must be an array")
  let expectedFiles : Std.HashSet String := Std.HashSet.ofList [
    "budget-at-limit.bnt", "budget-past-limit.bnt", "budget-past-limit-counterpart.bnt",
    "budget-whole-inner.bnt", "budget-whole-inner-counterpart.bnt"
  ]
  let mut seenFiles : Std.HashSet String := {}
  for row in artRows do
    if !hasExactKeys row ["file", "bytes", "sha256"] then
      throw (IO.userError "budget-whole-inner: source-artifacts row has unexpected keys")
    let fName ← IO.ofExcept (reqStr row "file" "source-artifacts row")
    let expBytes ← IO.ofExcept (reqNat row "bytes" "source-artifacts row")
    let expSha ← IO.ofExcept (reqStr row "sha256" "source-artifacts row")
    if seenFiles.contains fName then
      throw (IO.userError s!"budget-whole-inner: duplicate source artifact '{fName}'")
    seenFiles := seenFiles.insert fName
    let (actBytes, actSha) ← hashFile (srcDir / fName)
    if actBytes != expBytes || actSha != expSha then
      throw (IO.userError s!"budget-whole-inner: source artifact '{fName}' mismatch (bytes {actBytes}/{expBytes}, sha {actSha}/{expSha})")
  if seenFiles.size != expectedFiles.size || !expectedFiles.toArray.all (seenFiles.contains ·) then
    throw (IO.userError "budget-whole-inner: whole-budget source set differs")
  -- 2. Verify rust-observed.json diagnostic
  let obsDoc ← readFileStrict (atEntryDir / "rust-observed.json")
  let obsRows ← match obsDoc with
    | .arr xs => pure xs
    | _ => throw (IO.userError "budget-whole-inner: rust-observed.json must be an array")
  let some observed := obsRows.find? (fun r => (r.getObjValAs? String "name").toOption == some "budget-whole-inner")
    | throw (IO.userError "budget-whole-inner: missing entry in rust-observed.json")
  let accepted ← IO.ofExcept (reqBool observed "accepted" "observed")
  let diags ← IO.ofExcept (reqArr observed "diagnostics" "observed")
  if accepted || diags.size != 1 || (observed.getObjVal? "limits").toOption != some Json.null then
    throw (IO.userError "budget-whole-inner: Rust observed entry did not report 1 diagnostic under default limits")
  let diag0 := diags[0]!
  if (diag0.getObjValAs? String "code").toOption != some "Some(E0519)" then
    throw (IO.userError "budget-whole-inner: Rust diagnostic code != Some(E0519)")
  let diagData ← IO.ofExcept (reqField diag0 "data" "diag")
  let diagScope ← IO.ofExcept (reqField diagData "scope" "diag.data")
  let budgetArr ← IO.ofExcept (reqArr diagScope "budget" "diag.data.scope")
  let hasWholeOps := budgetArr.any fun item =>
    (item.getObjValAs? String "scope").toOption == some "whole" &&
    (item.getObjValAs? String "resource").toOption == some "operations"
  if !hasWholeOps then
    throw (IO.userError "budget-whole-inner: Rust diagnostic budget missing whole/operations")
  -- 3. Full `validateExchangeTriple` validation + default limits + mutation
  let caseDir := atEntryDir / "budget-whole-inner"
  let cPath := caseDir / "named-programs-corpus.json"
  let bPath := caseDir / "named-programs-builtins.json"
  let sPath := caseDir / "named-programs-stdlib.json"
  let corpusDoc ← readFileStrict cPath
  let builtinsDoc ← readFileStrict bPath
  let stdlibDoc ← readFileStrict sPath
  let tripleKeys ← IO.ofExcept (validateExchangeTriple corpusDoc builtinsDoc stdlibDoc)
  if tripleKeys != #[("golden", "budget-whole-inner")] then
    throw (IO.userError s!"budget-whole-inner: exchange keys differ: {tripleKeys.toList}")
  let cInputs ← IO.ofExcept (reqArr corpusDoc "inputs" "corpus")
  let inp0 := cInputs[0]!
  let limitsJ ← IO.ofExcept ((← IO.ofExcept (reqField inp0 "scopeAcceptance" "input")).getObjVal? "limits")
  let expLimits := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (16384 : Nat)), ("items", toJson (512 : Nat))]),
    ("whole", Json.mkObj [("operations", toJson (65536 : Nat)), ("items", toJson (2048 : Nat))])
  ]
  if canonical limitsJ != canonical expLimits then
    throw (IO.userError "budget-whole-inner: analysis limits differ from default")
  let mutation ← IO.ofExcept (reqField observed "mutation" "observed")
  let mutatedCorpus ← IO.ofExcept (applyAtMutation corpusDoc mutation)
  let mutPath := outDir / "corpus.json"
  writePretty mutPath mutatedCorpus
  -- 4. Run surfaceCheck
  let scBin := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  let actualPath := outDir / "surface.json"
  let (rc, stdout, stderr, timedOut, elapsedMs) ← runTimedTool scBin
    #[mutPath.toString, bPath.toString, sPath.toString, "golden", "budget-whole-inner", actualPath.toString]
    timeoutSec
  IO.FS.writeFile (outDir / "surfaceCheck.log") (← redactLog roots (stdout ++ stderr))
  let procExit : BudgetProcessExit :=
    if timedOut then { code := none, signal := none, timedOut := true }
    else { code := some rc, signal := none, timedOut := false }
  let surfaceDoc? ← if !timedOut && (← actualPath.pathExists) then some <$> readFileStrict actualPath else pure none
  let surfaceWit? := if surfaceDoc?.isSome then some "surface.json" else none
  let (row, defKey?) ← IO.ofExcept (buildBudgetWholeRow expectedRows observed procExit (elapsedMs * 1000000) timeoutSec "surfaceCheck.log" surfaceDoc? surfaceWit?)
  let mut inv : Std.HashSet String := Std.HashSet.ofList ["surfaceCheck.log"]
  if surfaceDoc?.isSome then inv := inv.insert "surface.json"
  -- 5. Enforce the comparison-row and budget-part checks against formal-surface-expectations.json
  let gateRes := evaluateBudgetWholeGate expectedRows row procExit inv
  let rustObj := (row.getObjVal? "rust").toOption.getD Json.null
  let leanObj := (row.getObjVal? "lean").toOption.getD Json.null
  let verdict := match surfaceDoc? with
    | some sd => (sd.getObjVal? "result").toOption.getD Json.null
    | none => Json.null
  let sRun := match surfaceDoc?, defKey? with
    | some sd, some dk => extractMatchedScopeRun sd dk
    | _, _ => Json.null
  let summary := Json.mkObj [
    ("comparison", (row.getObjVal? "comparison").toOption.getD Json.null),
    ("reason", (row.getObjVal? "reason").toOption.getD Json.null),
    ("rustStatus", (rustObj.getObjVal? "status").toOption.getD Json.null),
    ("rustCode", (rustObj.getObjVal? "code").toOption.getD Json.null),
    ("leanStatus", (leanObj.getObjVal? "status").toOption.getD Json.null),
    ("leanCode", (leanObj.getObjVal? "code").toOption.getD Json.null),
    ("definition", match defKey? with | some dk => Json.str dk | none => Json.null),
    ("scopeRunsMatched", Json.bool (match surfaceDoc?, defKey? with | some sd, some dk => scopeRunsMatch sd observed dk | _, _ => false)),
    ("surfaceResult", verdict),
    ("scopeRun", sRun),
    ("row", row)
  ]
  writePretty (outDir / "budget-whole-inner.json") summary
  match gateRes with
  | .ok _ =>
    let cmpStr := (row.getObjValAs? String "comparison").toOption.getD "?"
    let rsnStr := (row.getObjValAs? String "reason").toOption.getD "?"
    IO.println s!"budget-whole-inner: {cmpStr} ({rsnStr}, def={defKey?.getD "none"})"
  | .error e =>
    throw (IO.userError s!"budget-whole-inner: {e}")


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

/-- `range-known-differences` command entry point. -/
def cliMainRangeKnownDifferences (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let c ← cliReqPathOpt args "--cli"
  let o ← cliReqPathOpt args "--output-dir"
  runRangeKnownDifferences roots fRoot c o
  return 0

/-- `range-budget` command entry point. -/
def cliMainRangeBudget (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let r ← cliReqPathOpt args "--rust-dir"
  let e ← cliReqPathOpt args "--expected"
  let o ← cliReqPathOpt args "--output-dir"
  runRangeBudget roots r e o
  return 0

/-- `budget-whole-inner` command entry point. -/
def cliMainBudgetWholeInner (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let b ← cliReqPathOpt args "--whole-budget"
  let expP ← cliReqPathOpt args "--expectations"
  let o ← cliReqPathOpt args "--output"
  let tSec ← cliOptNatStrict args "--timeout" 600
  runBudgetWholeInner roots b expP o tSec
  return 0

end FormalSuite.Exchange.Group4Range
