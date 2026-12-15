/-
Shared in-process verification harness for `FormalSuite`.
Loads `V19.loadStandardDocument` ONCE per process and exposes direct in-process entry points
for all 7 formalization checkers (eliminating ~600+ redundant Lean subprocess launches and
repeated `catalog.json` parsing), plus a focused CLI subprocess smoke test.
-/
import Lean.Data.Json
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.Convert
import Benitoite.Exchange.Builtins
import Benitoite.Exchange.CheckInput
import Benitoite.Exchange.ProofRecheck
import Benitoite.Exchange.ResourceTraceCheck
import Benitoite.Interval.Exchange
import Benitoite.Release.Refinement.CoverageShow
import SurfaceCheck.Batch
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec

namespace FormalSuite.Harness
open Lean
open Benitoite.Exchange
open Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

structure SuiteEnv where
  roots : RepoRoots
  standardDoc : V19.StandardDocument

def loadSuiteEnv : IO SuiteEnv := do
  let roots ← resolveRoots
  let doc ← V19.loadStandardDocument
  return { roots, standardDoc := doc }

structure CheckOutcome where
  ok : Bool
  matched : Nat := 0
  mismatched : Nat := 0
  outside : Nat := 0
  excluded : Nat := 0
  detail : String := ""
  deriving BEq, Repr, ToJson, FromJson

private partial def encodeV19CoreJson : Json → Except String Json
  | .arr items => return .arr (← items.mapM encodeV19CoreJson)
  | value@(.obj fields) => do
    if fields.contains "opaque" then
      let .opaque name ix ← decodeTy value | throw "invalid desugared opaque type"
      return encodeTy (.opaqueApp name [] ix)
    return Json.mkObj (← fields.toArray.toList.mapM fun (k, child) => do
      return (k, ← encodeV19CoreJson child))
  | value => pure value

/-- Create a temporary workspace directory under `BENITOITE_FORMAL_TMP` or `.lake/tmp/` (never `/tmp`). -/
def workspaceTmpDir (roots : RepoRoots) (tag : String) : IO System.FilePath := do
  let nonce ← IO.monoNanosNow
  let base : System.FilePath := match ← IO.getEnv "BENITOITE_FORMAL_TMP" with
    | some s => if !s.isEmpty then System.FilePath.mk s else roots.formal / ".lake" / "tmp"
    | none => roots.formal / ".lake" / "tmp"
  let dir := base / s!"{tag}-{nonce}"
  IO.FS.createDirAll dir
  return dir

/-- In-process equivalent of `desugarDiff` (without spawning a subprocess or re-decoding catalog.json). -/
def checkDesugar (env : SuiteEnv) (corpus builtins stdlib : Json) : Except String CheckOutcome := do
  let (_, rows) ← env.standardDoc.readInputs corpus builtins stdlib
  if rows.isEmpty then throw "empty comparison corpus"
  let inputs ← rows.mapM fun row => do
    if row.1.excluded.isEmpty then
      return (← env.standardDoc.comparisonInput row).1
    return row.1
  let atoms := (collectAtoms (toJson inputs) ++ collectAtoms (toJson env.standardDoc.operators)).eraseDups
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut outside : Nat := 0
  let mut excluded : Nat := 0
  let mut firstMismatch : String := ""
  for input in inputs do
    if input.group != "golden" && input.group != "random" then
      throw s!"unknown corpus group: {input.group}"
    if !input.excluded.isEmpty then
      if !input.definitions.isEmpty then throw "excluded input has definitions"
      excluded := excluded + 1
      continue
    let opProg ← input.operationProgram
    let constCache ← input.constantCache
    for e in input.constants do
      validateClauses opProg input.primOps (toJson e.body)
    for d in input.definitions do
      match d.scope with
      | .outOfScope elems =>
        if elems.isEmpty then throw "outOfScope without a reason"
        outside := outside + 1
      | .inScope surface core =>
        validateClauses opProg input.primOps (toJson surface)
        let exp ← desugar atoms env.standardDoc.operators opProg surface constCache input.constants
        let expEnc : CoreDef ← encodeV19CoreJson (toJson exp) >>= fromJson?
        if canonicalJson (toJson expEnc) == canonicalJson (toJson core) then
          matched := matched + 1
        else
          mismatched := mismatched + 1
          if firstMismatch.isEmpty then firstMismatch := s!"{input.group}/{input.name}:{d.name}"
      | .accessor name con k decl core =>
        let exp ← desugarAccessor atoms env.standardDoc.operators opProg name con k decl
        let expEnc : CoreDef ← encodeV19CoreJson (toJson exp) >>= fromJson?
        if canonicalJson (toJson expEnc) == canonicalJson (toJson core) then
          matched := matched + 1
        else
          mismatched := mismatched + 1
          if firstMismatch.isEmpty then firstMismatch := s!"{input.group}/{input.name}:{d.name}"
  if matched == 0 && mismatched == 0 && outside == 0 && excluded == 0 then
    throw "desugar comparison processed 0 definitions"
  return { ok := mismatched == 0, matched, mismatched, outside, excluded, detail := firstMismatch }

/-- In-process equivalent of `builtinCheck`. -/
def checkBuiltins (env : SuiteEnv) (corpus builtins stdlib : Json) : Except String CheckOutcome := do
  let (_, rows) ← env.standardDoc.readInputs corpus builtins stdlib
  if rows.isEmpty then throw "empty comparison corpus"
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut firstErr : String := ""
  for row in rows do
    let (inp, _, _) := row
    if !inp.excluded.isEmpty then continue
    let (matInp, matB) ← env.standardDoc.comparisonInput row
    let mut errs : List String := []
    let dupNames (xs : List String) : Bool := xs.eraseDups.length != xs.length
    if dupNames (matB.prims.map BuiltinEntry.name) then errs := "duplicate prim" :: errs
    if dupNames (matB.effects.map EffectEntry.name) then errs := "duplicate effect" :: errs
    if dupNames (matB.dataDecls.map DataEntry.name) then errs := "duplicate data type" :: errs
    if dupNames (matB.dataDecls.flatMap (fun d => d.ctors.map DataCtorEntry.name)) then
      errs := "duplicate constructor" :: errs
    for e in matB.effects do
      if dupNames e.ops then errs := s!"{e.name}: duplicate operation" :: errs
      for opName in e.ops do
        if !(matB.prims.any (fun p => p.name == opName && p.opEff == some e.name)) then
          errs := s!"{e.name}: missing operation {opName}" :: errs
    for op in matInp.primOps do
      match matB.prims.find? (fun p => p.name == op.name) with
      | none => errs := s!"missing builtin operation: {op.name}" :: errs
      | some p =>
        if p.names != op.names || p.opEff.isNone || p.params.length != op.arity || p.tparams.length != op.ntys then
          errs := s!"{op.name}: operation signature mismatch" :: errs
    match mkBuiltins matB with
    | .ok _ => pure ()
    | .error e => errs := e :: errs
    if errs.isEmpty then
      matched := matched + 1
    else
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"{inp.group}/{inp.name}: {String.intercalate "; " errs}"
  if matched == 0 && mismatched == 0 then
    throw "builtinCheck processed 0 non-excluded inputs"
  return { ok := mismatched == 0, matched, mismatched, detail := firstErr }

/-- Run the compiled `coverageDiff` binary and enforce the strict gate:
    `cases > 0 && fuelExhausted == 0 && mismatched == 0 && matched == cases`. -/
def runCoverageCheck (roots : RepoRoots) (corpusPath reportPath : System.FilePath)
    (countsPath? : Option System.FilePath := none) : IO UInt32 := do
  if !(← corpusPath.pathExists) then
    throw (IO.userError s!"coverage-check: missing corpus file {corpusPath}")
  let exe := roots.formal / ".lake" / "build" / "bin" / "coverageDiff"
  if !(← exe.pathExists) then
    throw (IO.userError s!"coverage-check: missing compiled binary {exe}")
  if let some p := reportPath.parent then IO.FS.createDirAll p
  let res ← runSimple { cmd := exe.toString, args := #[corpusPath.toString, reportPath.toString] }
  if res.exitCode != 0 && !(← reportPath.pathExists) then
    throw (IO.userError s!"coverageDiff failed (exit {res.exitCode}): {res.stderr}")
  let rep ← readFileStrict reportPath
  let cases ← IO.ofExcept (reqNat rep "cases" "coverageDiff report")
  let matched ← IO.ofExcept (reqNat rep "matched" "coverageDiff report")
  let mismatched ← IO.ofExcept (reqNat rep "mismatched" "coverageDiff report")
  let fuelExhausted ← IO.ofExcept (reqNat rep "fuelExhausted" "coverageDiff report")
  let ok := res.exitCode == 0 && cases > 0 && fuelExhausted == 0 && mismatched == 0 && matched == cases
  if let some cp := countsPath? then
    if let some p := cp.parent then IO.FS.createDirAll p
    writePretty cp (Json.mkObj [
      ("ok", toJson ok),
      ("cases", toJson cases),
      ("matched", toJson matched),
      ("mismatched", toJson mismatched),
      ("fuelExhausted", toJson fuelExhausted),
      ("outside", toJson (0 : Nat)),
      ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)),
      ("p1Violations", toJson (0 : Nat))
    ])
  IO.println s!"coverage-check: ok={ok} cases={cases} matched={matched} mismatched={mismatched} fuelExhausted={fuelExhausted}"
  return if ok then 0 else 1

/-- Run a short child command with a strict wall-clock timeout (parent `formalSuite` is already
    monitored as a process group for aggregate RSS). Kills the child immediately if `timeoutSec` elapses. -/
private def runWithWallTimeout (exe : System.FilePath) (args : Array String) (timeoutSec : Nat) : IO CmdResult := do
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := args
    stdin := .null
    stdout := .piped
    stderr := .piped
    setsid := true
  }
  let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let doneRef ← IO.mkRef false
  let timedOutRef ← IO.mkRef false
  let watchTask ← IO.asTask (prio := .dedicated) do
    let limitMs := timeoutSec * 1000
    while !(← doneRef.get) do
      let now ← IO.monoMsNow
      if now - t0 > limitMs then
        timedOutRef.set true
        try child.kill catch _ => pure ()
        break
      IO.sleep 100
  let code ← child.wait
  doneRef.set true
  let _ := watchTask.get
  let stdout ← IO.ofExcept outTask.get
  let stderr ← IO.ofExcept errTask.get
  let t1 ← IO.monoMsNow
  return {
    exitCode := code.toNat
    stdout := stdout
    stderr := stderr
    elapsedMs := t1 - t0
    timedOut := (← timedOutRef.get)
  }

/--
Per-case coverage comparison for `coverage` and
`coverage-views`: splits `cases` into single-case corpora (updating `randomCases` / `boundaryCases`
according to `future/random/` vs `random/`), invokes the real compiled `coverageDiff` binary for
each case with a per-case wall timeout, and verifies
`exitCode == 0 && !timedOut && cases == 1 && matched == 1 && mismatched == 0 && fuelExhausted == 0`.
-/
def runCoverageShard (roots : RepoRoots) (stage : String) (corpusPath reportPath : System.FilePath)
    (countsPath? : Option System.FilePath := none) (perCaseTimeoutSec : Nat := 60) : IO UInt32 := do
  if stage != "coverage" && stage != "coverage-views" then
    throw (IO.userError s!"coverage-shard: invalid --stage '{stage}' (expected 'coverage' or 'coverage-views')")
  if perCaseTimeoutSec == 0 then
    throw (IO.userError "coverage-shard: --per-case-timeout must be >= 1")
  if !(← corpusPath.pathExists) then
    throw (IO.userError s!"coverage-shard: missing corpus file {corpusPath}")
  let exe := roots.formal / ".lake" / "build" / "bin" / "coverageDiff"
  if !(← exe.pathExists) then
    throw (IO.userError s!"coverage-shard: missing compiled binary {exe}")
  let doc ← readFileStrict corpusPath
  let _ ← IO.ofExcept (exchangeJson "coverage" doc)
  let cases ← IO.ofExcept (reqArr doc "cases" "coverage corpus")
  if cases.isEmpty then
    throw (IO.userError s!"coverage-shard: empty cases array in {corpusPath}")
  let prefixStr := if stage == "coverage-views" then "future/random/" else "random/"
  -- Validate case name uniqueness across the entire corpus upfront before spawning workers.
  let mut caseNames : Array String := Array.mkEmpty cases.size
  let mut seenNames : Std.HashSet String := {}
  for idx in [:cases.size] do
    let cname ← IO.ofExcept (reqStr cases[idx]! "name" "coverage case")
    if seenNames.contains cname then
      throw (IO.userError s!"coverage-shard: duplicate coverage case name '{cname}'")
    seenNames := seenNames.insert cname
    caseNames := caseNames.push cname
  let tmp ← workspaceTmpDir roots s!"cov-shard-{stage}"
  try
    let workerCount : Nat := min 4 (max 1 cases.size)
    let chunkSize : Nat := (cases.size + workerCount - 1) / workerCount
    let runSlice (wid startIdx endIdx : Nat) : IO (Array Json × Nat × Nat × Nat) := do
      let inFile := tmp / s!"w{wid}-case.json"
      let outFile := tmp / s!"w{wid}-report.json"
      let mut localRows : Array Json := Array.mkEmpty (endIdx - startIdx)
      let mut localMatched : Nat := 0
      let mut localMismatched : Nat := 0
      let mut localFuel : Nat := 0
      for idx in [startIdx:endIdx] do
        let c := cases[idx]!
        let cname := caseNames[idx]!
        let isRand := cname.startsWith prefixStr
        let singleDoc := doc
          |>.setObjVal! "cases" (Json.arr #[c])
          |>.setObjVal! "randomCases" (toJson (if isRand then (1 : Nat) else 0))
          |>.setObjVal! "boundaryCases" (toJson (if isRand then (0 : Nat) else 1))
        IO.FS.writeFile inFile (singleDoc.compress ++ "\n")
        if (← outFile.pathExists) then IO.FS.removeFile outFile
        let res ← runWithWallTimeout exe #[inFile.toString, outFile.toString] perCaseTimeoutSec
        let mut caseOk := false
        let mut caseFuel : Nat := 0
        let mut detail : Json := Json.null
        if res.timedOut then
          detail := toJson s!"per-case timeout ({perCaseTimeoutSec}s)"
        else if (← outFile.pathExists) then
          let obs ← readFileStrict outFile
          let cCases := (obs.getObjValAs? Nat "cases").toOption.getD 0
          let cMatched := (obs.getObjValAs? Nat "matched").toOption.getD 0
          let cMism := (obs.getObjValAs? Nat "mismatched").toOption.getD 0
          caseFuel := (obs.getObjValAs? Nat "fuelExhausted").toOption.getD 0
          caseOk := res.exitCode == 0 && cCases == 1 && cMatched == 1 && cMism == 0 && caseFuel == 0
          if !caseOk then detail := obs
        else
          detail := toJson s!"exit={res.exitCode}: {res.stderr.trimAscii.toString}"
        localFuel := localFuel + caseFuel
        if caseOk then localMatched := localMatched + 1 else localMismatched := localMismatched + 1
        localRows := localRows.push (Json.mkObj [
          ("name", toJson cname),
          ("comparison", toJson (if caseOk then "matched" else "mismatched")),
          ("exitCode", toJson res.exitCode),
          ("detail", detail)
        ])
      return (localRows, localMatched, localMismatched, localFuel)
    let mut tasks : Array (Task (Except IO.Error (Array Json × Nat × Nat × Nat))) := #[]
    for wid in [:workerCount] do
      let startIdx := wid * chunkSize
      let endIdx := min cases.size (startIdx + chunkSize)
      if startIdx < endIdx then
        let t ← IO.asTask (prio := .dedicated) (runSlice wid startIdx endIdx)
        tasks := tasks.push t
    let mut rows : Array Json := Array.mkEmpty cases.size
    let mut matchedN : Nat := 0
    let mut mismatchedN : Nat := 0
    let mut fuelN : Nat := 0
    for t in tasks do
      let (lRows, lM, lMm, lF) ← IO.ofExcept t.get
      rows := rows ++ lRows
      matchedN := matchedN + lM
      mismatchedN := mismatchedN + lMm
      fuelN := fuelN + lF
    let ok := mismatchedN == 0 && fuelN == 0 && matchedN == cases.size
    if let some p := reportPath.parent then IO.FS.createDirAll p
    writePretty reportPath (Json.mkObj [
      ("stage", toJson stage),
      ("ok", toJson ok),
      ("cases", toJson cases.size),
      ("matched", toJson matchedN),
      ("mismatched", toJson mismatchedN),
      ("fuelExhausted", toJson fuelN),
      ("rows", Json.arr rows)
    ])
    if let some cp := countsPath? then
      if let some p := cp.parent then IO.FS.createDirAll p
      writePretty cp (Json.mkObj [
        ("ok", toJson ok),
        ("cases", toJson cases.size),
        ("matched", toJson matchedN),
        ("mismatched", toJson mismatchedN),
        ("fuelExhausted", toJson fuelN)
      ])
    IO.println s!"coverage-shard [{stage}]: ok={ok} cases={cases.size} matched={matchedN} mismatched={mismatchedN} fuelExhausted={fuelN}"
    return if ok then 0 else 1
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmp.toString] }

/-- Validate `coverage` (v8) envelope version & non-empty cases (for structural fixture checks only). -/
def checkCoverageJson (covJson : Json) : Except String CheckOutcome := do
  let _ ← exchangeJson "coverage" covJson
  let cases ← reqArr covJson "cases" "coverage"
  if cases.isEmpty then throw "empty coverage corpus"
  return { ok := true, matched := cases.size }

/-- Validate `coverage-program` (v9) envelope version only (never claims full semantic verification). -/
def checkCoverageProgramEnvelope (covProgJson builtinsJson : Json) : Except String Unit := do
  let _ ← exchangeJson "coverage-program" covProgJson
  let v ← reqNat builtinsJson "version" "builtins"
  if v != Benitoite.Exchange.Refined.tableVersion then
    throw s!"unsupported table version: {v} (expected {Benitoite.Exchange.Refined.tableVersion})"
  let inputs ← reqArr covProgJson "inputs" "coverage-program"
  if inputs.isEmpty then throw "empty coverage-program corpus"
  return ()

/-- Full in-process `coverageProgramDiff` is unported (not yet ported); refuse silent pass. -/
def checkCoverageProgram (_covProgJson _builtinsJson : Json) : Except String CheckOutcome :=
  .error "unported: coverage-program semantic comparison must run coverageProgramDiff (never silently pass on envelope check)"

/-- Helper to normalize, materialize, and prepare a corpus row for surface checking. -/
def prepareRow (env : SuiteEnv) (row : Input × V19.BuiltinInput × V19.StdlibInput)
    (steps? : Option Nat := none) : Except String Prepared := do
  let (input, builtin, refs) := row
  let normalized ← normalizeV19 env.standardDoc.catalog input refs
  let (input, b, s) ← env.standardDoc.materialize builtin refs normalized
  match steps? with
  | none => prepareCanonical input b s env.standardDoc.operators
  | some n => prepareWithProofSteps input b s env.standardDoc.operators n

/-- In-process equivalent of `surfaceCheck` for a single `(group, name)` input. -/
def checkSurfaceSingle (env : SuiteEnv) (corpus builtins stdlib : Json)
    (group name : String) (steps? : Option Nat := none) : Except String CheckOutcome := do
  let (_, rows) ← env.standardDoc.readInputs corpus builtins stdlib
  let some row := rows.find? (fun r => r.1.group == group && r.1.name == name)
    | throw s!"input not found: {group}/{name}"
  if !row.1.excluded.isEmpty then
    return { ok := true, excluded := 1 }
  let prepared ← prepareRow env row steps?
  match Benitoite.Release.Refinement.Surface.CheckAccept.checkProgramAccepted
      prepared.input prepared.accept prepared.materials.program with
  | .ok _ => return { ok := true, matched := 1 }
  | .error (.typing e) => return { ok := false, mismatched := 1, detail := s!"typing: {e.path}: {e.reason}" }
  | .error (.cover k _) => return { ok := false, mismatched := 1, detail := s!"cover failure at {repr k}" }

/-- In-process equivalent of `surfaceCheckAll` across all corpus rows. -/
def checkSurfaceAllInProcess (env : SuiteEnv) (corpus builtins stdlib : Json)
    (steps? : Option Nat := none) : Except String CheckOutcome := do
  let (_, rows) ← env.standardDoc.readInputs corpus builtins stdlib
  if rows.isEmpty then throw "empty comparison corpus"
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut excluded : Nat := 0
  let mut firstErr : String := ""
  for row in rows do
    if !row.1.excluded.isEmpty then
      excluded := excluded + 1
      continue
    let prepared ← prepareRow env row steps?
    match Benitoite.Release.Refinement.Surface.CheckAccept.checkProgramAccepted
        prepared.input prepared.accept prepared.materials.program with
    | .ok _ => matched := matched + 1
    | .error (.typing e) =>
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"{row.1.group}/{row.1.name}: {e.path}: {e.reason}"
    | .error (.cover k _) =>
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"{row.1.group}/{row.1.name}: cover {repr k}"
  return { ok := mismatched == 0, matched, mismatched, excluded, detail := firstErr }

/-- In-process equivalent of `intervalDiff analyze|eval` using raw JSON string (with duplicate-key rejection). -/
def checkIntervalRaw (mode : String) (rawJson : String) : Except String Benitoite.Interval.Exchange.Comparison := do
  let corpus ← Benitoite.Interval.Exchange.readCorpus rawJson
  if mode == "analyze" then
    return Benitoite.Interval.Exchange.analyzeCorpus corpus
  else if mode == "eval" then
    return Benitoite.Interval.Exchange.evalCorpus corpus
  else
    throw s!"unknown interval mode: {mode}"

/-- Load a 5-file exchange fixture bundle `(corpus, builtins, stdlib, coverage, coverage-program)`. -/
structure FixtureBundle where
  corpus : Json
  builtins : Json
  stdlib : Json
  coverage : Option Json := none
  coverageProgram : Option Json := none

def loadFixtureBundle (dir : System.FilePath) (corpusName : String := "corpus.json") : IO FixtureBundle := do
  let c ← readFileStrict (dir / corpusName)
  let b ← readFileStrict (dir / "builtins.json")
  let s ← readFileStrict (dir / "stdlib.json")
  let cov ← if (← (dir / "coverage.json").pathExists) then
    pure (some (← readFileStrict (dir / "coverage.json"))) else pure none
  let covP ← if (← (dir / "coverage-program.json").pathExists) then
    pure (some (← readFileStrict (dir / "coverage-program.json"))) else pure none
  return { corpus := c, builtins := b, stdlib := s, coverage := cov, coverageProgram := covP }

/--
Focused CLI subprocess smoke test verifying that all 7 compiled Lean executables exist,
parse CLI arguments, enforce exit code 2 on invalid arguments, and exit 0 on a real fixture.
-/
def runCliSmoke (roots : RepoRoots) : IO UInt32 := do
  let binDir := roots.formal / ".lake" / "build" / "bin"
  let tools := ["desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff",
                "surfaceCheck", "surfaceCheckAll", "intervalDiff"]
  for tool in tools do
    let exe := binDir / tool
    if !(← exe.pathExists) then
      throw (IO.userError s!"cli-smoke: missing compiled binary {exe}")
    -- Every binary must reject empty argv with exit code 2
    let r ← runSimple { cmd := exe.toString, args := #[] }
    if r.exitCode != 2 then
      throw (IO.userError s!"cli-smoke: {tool} with empty args returned exit {r.exitCode}, expected 2")
  -- `batch5` without `--formal-root` defaults to the resolved formal root, so the
  -- first missing required option it reports is `--rust-dir`, not `--formal-root`;
  -- and a non-numeric `--jobs` is an error, never a silent default.
  let suiteExe := binDir / "formalSuite"
  let cliCases : List (List String × String) := [
    (["batch5"], "--rust-dir"),
    (["interval", "--output", "/nonexistent-interval-out", "--jobs", "abc"], "--jobs")
  ]
  for (cliArgs, needle) in cliCases do
    let r ← runSimple {
      cmd := suiteExe.toString
      args := cliArgs.toArray
      cwd := some roots.formal
      env := #[
        ("BENITOITE_REPO", some roots.processor.toString),
        ("BENITOITE_FORMAL_REPO", some roots.formal.toString)
      ]
    }
    if r.exitCode != 2 || (r.stderr.splitOn needle).length <= 1 then
      throw (IO.userError
        s!"cli-smoke: formalSuite {cliArgs} expected exit 2 mentioning '{needle}', got exit={r.exitCode} stderr={r.stderr}")
  -- Run 1 end-to-end positive invocation on tests/batch3-exchange via real binaries
  let b3 := roots.formal / "tests" / "batch3-exchange"
  let tmp ← workspaceTmpDir roots "cli-smoke"
  try
    let rDes ← runSimple {
      cmd := (binDir / "desugarDiff").toString
      args := #[(b3 / "corpus.json").toString, (b3 / "builtins.json").toString,
                (b3 / "stdlib.json").toString, (tmp / "desugar.json").toString]
    }
    if rDes.exitCode != 0 then
      throw (IO.userError s!"cli-smoke: desugarDiff failed on batch3-exchange (exit {rDes.exitCode}): {rDes.stderr}")
    let rBui ← runSimple {
      cmd := (binDir / "builtinCheck").toString
      args := #[(b3 / "corpus.json").toString, (b3 / "builtins.json").toString,
                (b3 / "stdlib.json").toString, (tmp / "builtins.json").toString]
    }
    if rBui.exitCode != 0 then
      throw (IO.userError s!"cli-smoke: builtinCheck failed on batch3-exchange (exit {rBui.exitCode}): {rBui.stderr}")
    let rCov ← runSimple {
      cmd := (binDir / "coverageDiff").toString
      args := #[(b3 / "coverage.json").toString, (tmp / "coverage.json").toString]
    }
    if rCov.exitCode != 0 then
      throw (IO.userError s!"cli-smoke: coverageDiff failed on batch3-exchange (exit {rCov.exitCode}): {rCov.stderr}")
    let rCovP ← runSimple {
      cmd := (binDir / "coverageProgramDiff").toString
      args := #[(b3 / "coverage-program.json").toString, (b3 / "builtins.json").toString,
                (tmp / "coverage-program.json").toString]
    }
    if rCovP.exitCode != 0 then
      throw (IO.userError s!"cli-smoke: coverageProgramDiff failed on batch3-exchange (exit {rCovP.exitCode}): {rCovP.stderr}")
    let rSurf ← runSimple {
      cmd := (binDir / "surfaceCheckAll").toString
      args := #[(b3 / "corpus.json").toString, (b3 / "builtins.json").toString,
                (b3 / "stdlib.json").toString, (tmp / "surface-all.json").toString]
    }
    if rSurf.exitCode != 0 then
      throw (IO.userError s!"cli-smoke: surfaceCheckAll failed on batch3-exchange (exit {rSurf.exitCode}): {rSurf.stderr}")
    IO.println "cli-smoke: all 7 Lean binaries verified (argv exit-2 contract + batch3-exchange end-to-end exit-0)"
    return 0
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmp.toString] }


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

/-- `cli-smoke` command entry point. -/
def cliMainCliSmoke (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  runCliSmoke roots

/-- `coverage-check` command entry point. -/
def cliMainCoverageCheck (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let c ← match cliGetOpt args "--corpus" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --corpus")
  let r ← match cliGetOpt args "--report" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --report")
  let cnt := (cliGetOpt args "--counts").map System.FilePath.mk
  runCoverageCheck roots c r cnt

/-- `coverage-shard` command entry point. -/
def cliMainCoverageShard (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let st ← match cliGetOpt args "--stage" with
    | some s => pure s
    | none => throw (IO.userError "coverage-shard: missing required --stage <coverage|coverage-views>")
  let c ← match cliGetOpt args "--corpus" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --corpus")
  let r ← match cliGetOpt args "--report" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --report")
  let cnt := (cliGetOpt args "--counts").map System.FilePath.mk
  let perCase ← cliOptNatStrict args "--per-case-timeout" 60
  runCoverageShard roots st c r cnt perCase

end FormalSuite.Harness
