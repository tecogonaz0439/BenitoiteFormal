/-
Content-Addressed Store (CAS) for full-comparison task results, failed attempts,
and isolated per-task input sandboxes (anti-leakage guarantee).
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalPlan.Types
import FormalPlan.Catalog
import FormalPlan.InputSlice
import FormalCore.CliArgs

namespace FormalPlan.Cas
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalPlan.Types
open FormalPlan.Catalog

def taskDir (store : System.FilePath) (digest : String) : System.FilePath :=
  store / "tasks" / digest

def taskResultFile (store : System.FilePath) (digest : String) : System.FilePath :=
  taskDir store digest / "result.json"

def taskArtifactsDir (store : System.FilePath) (digest : String) : System.FilePath :=
  taskDir store digest / "artifacts"

def attemptsDir (store : System.FilePath) (digest : String) : System.FilePath :=
  store / "attempts" / digest

/-- Sanitize a tool name into a safe single filename component. -/
private def sanitizeToolName (toolName : String) : String :=
  String.ofList (toolName.toList.map fun c =>
    if c.isAlphanum || c == '-' || c == '_' || c == '.' then c else '_')

/-- Machine-local build attestation file (NEVER part of `TaskKey`). -/
def localBuildReceiptPath (store : System.FilePath) (machine toolName : String) : System.FilePath :=
  store / "local-builds" / sanitizeToolName machine / s!"{sanitizeToolName toolName}.json"

/-- Record a machine-local build attestation binding `binaryPath`'s on-disk bytes to `sourceClosureDigest`. -/
def recordLocalBuild (store : System.FilePath) (machine toolName sourceClosureDigest : String)
    (binaryPath : System.FilePath) : IO LocalBuildReceipt := do
  if !(← binaryPath.pathExists) then
    throw (IO.userError s!"cannot record local build receipt for '{toolName}': binary missing at {binaryPath}")
  let md ← binaryPath.symlinkMetadata
  if md.type == .symlink then
    throw (IO.userError s!"cannot record local build receipt for '{toolName}': symlink binary rejected at {binaryPath}")
  let (sz, sha) ← hashFile binaryPath
  let now ← IO.monoMsNow
  let receipt : LocalBuildReceipt := {
    schemaVersion := 1
    toolName := toolName
    sourceClosureDigest := sourceClosureDigest
    binaryPath := binaryPath.toString
    binaryBytes := sz
    binarySha256 := sha
    builtAtMs := now
  }
  let p := localBuildReceiptPath store machine toolName
  if let some parent := p.parent then IO.FS.createDirAll parent
  writePretty p (toJson receipt)
  return receipt

/--
Verify before running a task on cache miss that `binaryPath` on `machine` was built from
`expectedSourceDigest` and has not changed on disk since its build attestation was recorded.
-/
def verifyLocalBuild (store : System.FilePath) (machine toolName expectedSourceDigest : String)
    (binaryPath : System.FilePath) : IO Unit := do
  let p := localBuildReceiptPath store machine toolName
  if !(← p.pathExists) then
    throw (IO.userError s!"missing local build receipt for '{toolName}' on {machine} ({p}); run the corresponding build stage first")
  let j ← readFileStrict p
  let receipt : LocalBuildReceipt ← IO.ofExcept (fromJson? j)
  if receipt.toolName != toolName then
    throw (IO.userError s!"local build receipt tool mismatch at {p}: expected '{toolName}', got '{receipt.toolName}'")
  if receipt.sourceClosureDigest != expectedSourceDigest then
    throw (IO.userError s!"stale local build for '{toolName}' on {machine}: receipt sourceClosureDigest {receipt.sourceClosureDigest} != expected {expectedSourceDigest}; rebuild required")
  if !(← binaryPath.pathExists) then
    throw (IO.userError s!"local binary missing for '{toolName}' at {binaryPath}; rebuild required")
  let md ← binaryPath.symlinkMetadata
  if md.type == .symlink then
    throw (IO.userError s!"local binary symlink rejected for '{toolName}' at {binaryPath}")
  let (actualBytes, actualSha) ← hashFile binaryPath
  if actualBytes != receipt.binaryBytes || actualSha != receipt.binarySha256 then
    throw (IO.userError s!"local binary '{toolName}' at {binaryPath} changed after build receipt (expected {receipt.binaryBytes}/{receipt.binarySha256}, actual {actualBytes}/{actualSha}); rebuild required")

/-- Record a machine-local `.olean` closure build receipt (e.g., `lean-build`). -/
def recordClosureBuild (store : System.FilePath) (machine toolName sourceClosureDigest : String)
    (coveredFiles : Array String) : IO LocalClosureBuildReceipt := do
  let now ← IO.monoMsNow
  let receipt : LocalClosureBuildReceipt := {
    schemaVersion := 1
    toolName := toolName
    sourceClosureDigest := sourceClosureDigest
    coveredFiles := coveredFiles.qsort (· < ·)
    builtAtMs := now
  }
  let p := localBuildReceiptPath store machine toolName
  if let some parent := p.parent then IO.FS.createDirAll parent
  writePretty p (toJson receipt)
  return receipt

/--
Verify before running an axiom audit (or similar `.olean`-consuming stage) that `toolName`
(e.g., `lean:lean-build`) has a current machine-local build receipt matching `expectedSourceDigest`
and covering every required `.lean` file.
-/
def verifyClosureBuild (store : System.FilePath) (machine toolName expectedSourceDigest : String)
    (requiredFiles : Array String) : IO Unit := do
  let p := localBuildReceiptPath store machine toolName
  if !(← p.pathExists) then
    throw (IO.userError s!"missing local closure build receipt for '{toolName}' on {machine} ({p}); run 'lean-build' first")
  let j ← readFileStrict p
  let receipt : LocalClosureBuildReceipt ← IO.ofExcept (fromJson? j)
  if receipt.toolName != toolName then
    throw (IO.userError s!"local closure build receipt tool mismatch at {p}: expected '{toolName}', got '{receipt.toolName}'")
  if receipt.sourceClosureDigest != expectedSourceDigest then
    throw (IO.userError s!"stale local closure build for '{toolName}' on {machine}: receipt {receipt.sourceClosureDigest} != expected {expectedSourceDigest}; re-run 'lean-build'")
  let mut covSet : Std.HashMap String Unit := {}
  for f in receipt.coveredFiles do
    covSet := covSet.insert f ()
  for req in requiredFiles do
    if !covSet.contains req then
      throw (IO.userError s!"local closure build '{toolName}' does not cover required file '{req}'")

/-- Per-run session file (each `run` creates its own isolated session; never merges across runs). -/
def sessionFileById (store : System.FilePath) (sessionId : String) : System.FilePath :=
  store / "sessions" / s!"{sanitizeToolName sessionId}.json"

def latestSessionPointer (store : System.FilePath) (planDigest : String) : System.FilePath :=
  store / "sessions" / s!"latest-{planDigest}.txt"

def loadRunSession (store : System.FilePath) (planDigest : String)
    (sessionId? : Option String := none) : IO (Option RunSession) := do
  let sid? ← match sessionId? with
    | some s => pure (some s)
    | none =>
      let ptr := latestSessionPointer store planDigest
      if (← ptr.pathExists) then
        let s := (← IO.FS.readFile ptr).trimAscii.toString
        if s.isEmpty then pure none else pure (some s)
      else pure none
  match sid? with
  | none => return none
  | some sid =>
    let p := sessionFileById store sid
    if !(← p.pathExists) then return none
    let j ← readFileStrict p
    let sess : RunSession ← IO.ofExcept (fromJson? j)
    if sess.planDigest != planDigest then
      throw (IO.userError s!"session planDigest mismatch at {p}: expected {planDigest}, got {sess.planDigest}")
    return some sess

/-- Write a fresh, unmerged per-run `RunSession` and update the latest pointer for `planDigest`. -/
def saveRunSession (store : System.FilePath) (planDigest : String) (refs : Array RunTaskRef)
    (machine : String := "") (sessionId? : Option String := none) : IO String := do
  let sid ← match sessionId? with
    | some s => pure s
    | none => pure s!"run-{← IO.monoNanosNow}"
  let p := sessionFileById store sid
  if let some parent := p.parent then IO.FS.createDirAll parent
  let sess : RunSession := {
    schemaVersion := 2
    sessionId := sid
    machine := machine
    planDigest := planDigest
    tasks := refs
  }
  writePretty p (toJson sess)
  IO.FS.writeFile (latestSessionPointer store planDigest) (sid ++ "\n")
  return sid

/-- Verify that every artifact on disk under `artDir` matches `expected` 1-to-1 (no missing, extra, or symlinked files). -/
def verifyArtifacts (artDir : System.FilePath) (expected : Array ArtifactEntry) : IO (Except String Unit) := do
  if expected.isEmpty then
    if !(← artDir.pathExists) then return .ok ()
    let files ← walkRegularFiles artDir
    if files.isEmpty then return .ok ()
    return .error s!"unexpected extra artifact files in {artDir}: {files.size}"
  if !(← artDir.pathExists) then
    return .error s!"missing artifacts directory: {artDir}"
  let onDisk ← walkRegularFiles artDir
  let expectedPaths := (expected.map (·.path)).qsort (· < ·)
  if onDisk != expectedPaths then
    return .error s!"artifact file set mismatch in {artDir}: expected {expectedPaths.size}, found {onDisk.size}"
  for entry in expected do
    let full := artDir / entry.path
    let (sz, sha) ← hashFile full
    if sz != entry.bytes || sha != entry.sha256 then
      return .error s!"artifact tampered ({entry.path}): expected {entry.bytes}/{entry.sha256}, actual {sz}/{sha}"
  return .ok ()

/--
Look up a verified passing result in CAS for `(taskDigest, expectedKey)`.
Returns `none` on cache miss; throws on corrupted/tampered cache entry so integrity violations are never silently ignored.
-/
def lookupPassed (store : System.FilePath) (taskDigest : String) (expectedKey : TaskKey) :
    IO (Option TaskResult) := do
  let resPath := taskResultFile store taskDigest
  if !(← resPath.pathExists) then
    return none
  let j ← readFileStrict resPath
  let res : TaskResult ← IO.ofExcept (fromJson? j)
  if res.status != "passed" then
    return none
  if res.taskDigest != taskDigest then
    throw (IO.userError s!"CAS integrity error: result.taskDigest {res.taskDigest} != {taskDigest}")
  if res.taskKey.normalize != expectedKey.normalize then
    throw (IO.userError s!"CAS collision or corruption for {taskDigest}: TaskKey mismatch")
  if res.counts.p1Violations > 0 then
    throw (IO.userError s!"CAS integrity error: passed result {taskDigest} has p1Violations > 0")
  match ← verifyArtifacts (taskArtifactsDir store taskDigest) res.artifacts with
  | .ok () => return some res
  | .error e => throw (IO.userError s!"CAS artifact integrity error for {taskDigest}: {e}")

/--
The stored result of an upstream task whose artifacts a task stages, accepted under the same
conditions as a reused result (`lookupPassed`): it passed, its digest is the requested one and
is the digest of its own stored key, it has no P1 violation, and its artifacts match their
recorded hashes.
-/
def lookupUpstreamPassed (store : System.FilePath) (upDigest taskId : String) : IO TaskResult := do
  let resPath := taskResultFile store upDigest
  if !(← resPath.pathExists) then
    throw (IO.userError s!"upstream CAS task '{upDigest}' missing for '{taskId}'")
  let stored : TaskResult ← IO.ofExcept (fromJson? (← readFileStrict resPath))
  if stored.taskKey.normalize.digest != upDigest then
    throw (IO.userError s!"upstream CAS task '{upDigest}' for '{taskId}': stored task key has digest {stored.taskKey.normalize.digest}")
  let found ← try lookupPassed store upDigest stored.taskKey
    catch e => throw (IO.userError s!"upstream CAS task '{upDigest}' for '{taskId}' corrupted: {e}")
  match found with
  | some r => return r
  | none => throw (IO.userError s!"upstream CAS task '{upDigest}' for '{taskId}' did not pass")

/--
The differences between a stored passing result and a new passing result of the same task key,
in the fields that a re-execution must reproduce: the stage and item, the verdict (status, exit
code, failure reason), the counts (including P1 violations of the attempt), and whether the
process group and the memory measurement were active (the conditions `finalize --final` reads
from the store). Empty when they agree.

Not compared, because they differ from run to run of the same key: the elapsed time, the peak
RSS, the memory limit (from `limits.json`, outside the key), the audit provenance (commits,
machine, OS, architecture, toolchain versions, time), and the artifacts as bytes (stage reports
carry elapsed-time fields and store paths, and the logs carry timings and progress lines). The
task key and digest are compared by `lookupPassed`; the verdict fields of a stage's own report
are compared by `reportVerdictDiffs`.
-/
def reproducedFieldDiffs (stored new : TaskResult) : Array String := Id.run do
  let mut d : Array String := #[]
  if stored.stage != new.stage then
    d := d.push s!"stage {stored.stage} -> {new.stage}"
  if stored.itemKey != new.itemKey then
    d := d.push s!"itemKey {stored.itemKey.compress} -> {new.itemKey.compress}"
  if stored.status != new.status then
    d := d.push s!"status {stored.status} -> {new.status}"
  if stored.exitCode != new.exitCode then
    d := d.push s!"exitCode {stored.exitCode} -> {new.exitCode}"
  if stored.failureReason != new.failureReason then
    d := d.push s!"failureReason {(toJson stored.failureReason).compress} -> {(toJson new.failureReason).compress}"
  if stored.counts != new.counts then
    d := d.push s!"counts {(toJson stored.counts).compress} -> {(toJson new.counts).compress}"
  if stored.attemptP1Violations != new.attemptP1Violations then
    d := d.push s!"attemptP1Violations {stored.attemptP1Violations} -> {new.attemptP1Violations}"
  if stored.processGroup != new.processGroup then
    d := d.push s!"processGroup {stored.processGroup} -> {new.processGroup}"
  if stored.memoryMeasured != new.memoryMeasured then
    d := d.push s!"memoryMeasured {stored.memoryMeasured} -> {new.memoryMeasured}"
  return d

/-- The report fields of `surface-all` that a re-execution must reproduce. The stage keeps its
    verdict and counts in `surface-report.json`, not in a counts file, so its `counts` are empty.
    These fields hold no time, path, or file reference: the verdict (`passed`, `gateError`), the
    numbers of inputs and rows, the batch, comparison, and production counts, and each row's key
    and comparison. Left out are the per-input outcomes and the proof runs, which hold references
    to files (path, size, and hash) whose contents carry time fields, and the rest of each row. -/
def surfaceReportVerdictFields : List String :=
  ["passed", "gateError", "inputCount", "rowCount", "counts", "comparisonCounts", "productionCounts"]

/-- The reproduced part of a stage's own report under `artDir` (`surfaceReportVerdictFields` and
    the rows' key and comparison, for `surface-all`), as field name and value; `none` for a stage
    whose verdict is all in the result. A missing or unreadable report is one field that says so,
    so it differs from a readable report. -/
def reportVerdict? (stage : String) (artDir : System.FilePath) : IO (Option (Array (String × Json))) := do
  if stage != "surface-all" then return none
  let p := artDir / "surface-report.json"
  if !(← p.pathExists) then return some #[("surface-report.json", Json.str "missing")]
  match ← (readFileStrict p).toBaseIO with
  | .error e => return some #[("surface-report.json", Json.str s!"unreadable: {e}")]
  | .ok doc =>
    let pick (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
    let rows : Json := match doc.getObjVal? "rows" with
      | .ok (.arr xs) => Json.arr (xs.map fun r =>
          Json.mkObj [("key", pick r "key"), ("comparison", pick r "comparison")])
      | _ => Json.null
    return some ((surfaceReportVerdictFields.toArray.map fun k => (k, pick doc k)).push ("rows", rows))

/-- The differences between the reproduced report fields (`reportVerdict?`) of the stored
    artifacts and of a new execution's artifacts. Empty when they agree or the stage has none.
    A report that is missing or unreadable on both sides is a difference too: there is no verdict
    to reproduce, so the two are never taken to agree. -/
def reportVerdictDiffs (stage : String) (storedArtDir newArtDir : System.FilePath) : IO (Array String) := do
  match ← reportVerdict? stage storedArtDir, ← reportVerdict? stage newArtDir with
  | some a, some b =>
    let noReport (v : Array (String × Json)) : Option Json :=
      (v.find? (·.1 == "surface-report.json")).map (·.2)
    if let (some na, some nb) := (noReport a, noReport b) then
      return #[s!"surface-report.json has no verdict on either side: {canonical na} -> {canonical nb}"]
    -- A report whose verdict fields are all null holds no verdict either; it never agrees with
    -- another report, even one equally empty or one that is missing.
    let allNull (v : Array (String × Json)) : Bool :=
      (noReport v).isNone && v.all (fun p => p.2 == Json.null)
    if allNull a || allNull b then
      let side := if allNull a && allNull b then "both sides"
        else if allNull a then "the stored side" else "the new side"
      return #[s!"surface-report.json has no verdict fields on {side}"]
    let mut d : Array String := #[]
    -- Every field of either side: a field present on one side only is a difference.
    let keys := a.map (·.1) ++ (b.map (·.1)).filter (fun k => !(a.any (·.1 == k)))
    for k in keys do
      let va := (a.find? (·.1 == k)).map (·.2) |>.getD Json.null
      let vb := (b.find? (·.1 == k)).map (·.2) |>.getD Json.null
      if canonical va != canonical vb then
        if k == "rows" then
          let n (v : Json) : Nat := match v with | .arr xs => xs.size | _ => 0
          d := d.push s!"surface-report.json rows differ ({n va} -> {n vb} rows)"
        else
          d := d.push s!"surface-report.json {k} {canonical va} -> {canonical vb}"
    return d
  | _, _ => return #[]

/--
The passing entry stored under `res`'s task digest and key. `none` when nothing is at the entry
directory. An entry directory that exists but holds no verified passing result of that key
(a `result.json` that is missing, unreadable, or not `passed`, a different key, or tampered
artifacts) is a broken entry and throws: it is never taken for absence, so a store write never
passes over it.
-/
def existingPassedEntry? (store : System.FilePath) (res : TaskResult) : IO (Option TaskResult) := do
  let finalDir := taskDir store res.taskDigest
  if !(← entryExists finalDir) then return none
  match ← lookupPassed store res.taskDigest res.taskKey with
  | some stored => return some stored
  | none =>
    throw (IO.userError s!"CAS entry {res.taskDigest} is broken: {finalDir} exists but holds no passing result.json; discard it with 'formalPlan cas-invalidate --store {store} --digest {res.taskDigest}'")

/-- The differences of a new result (artifacts under `newArtDir`) from the stored passing entry
    `stored` of the same key: `reproducedFieldDiffs` and `reportVerdictDiffs`, as one error text,
    or `none` when they agree. -/
def resultConflict? (store : System.FilePath) (stored res : TaskResult) (newArtDir : System.FilePath) :
    IO (Option String) := do
  let diffs := reproducedFieldDiffs stored res ++
    (← reportVerdictDiffs res.stage (taskArtifactsDir store res.taskDigest) newArtDir)
  if diffs.isEmpty then return none
  return some s!"fresh result of task {res.taskDigest} ({res.stage}) differs from the stored passing entry with the same task key: {String.intercalate "; " diffs.toList}"

/--
Compare a new passing result (artifacts under `newArtDir`) with the passing entry already stored
under its task key, if any. Returns the error text when the entry exists and the result differs
from it (`resultConflict?`); `none` when there is no entry or they agree. A broken entry throws
(`existingPassedEntry?`).
-/
def storedResultConflict? (store : System.FilePath) (res : TaskResult) (newArtDir : System.FilePath) :
    IO (Option String) := do
  match ← existingPassedEntry? store res with
  | none => return none
  | some stored => resultConflict? store stored res newArtDir

/-- Throw `e` after removing `dir`; a failed removal is added to the error. -/
private def throwAfterRemoving {α : Type} (dir : System.FilePath) (e : IO.Error) : IO α := do
  match ← removeTreeProblem dir with
  | none => throw e
  | some m => throw (IO.userError s!"{e}\n(cleanup also failed: {m})")

/-- Build a complete entry for `res` (its `result.json` and a copy of `stagingArtDir` as
    `artifacts/`) in a new directory under `<store>/tmp`, and return it. A failure part way
    removes the directory before the error is passed on. -/
private def stageEntry (store : System.FilePath) (res : TaskResult) (stagingArtDir : System.FilePath) :
    IO System.FilePath := do
  let nonce ← IO.monoNanosNow
  let tmpDir := store / "tmp" / s!"stage-{res.taskDigest}-{nonce}"
  try
    IO.FS.createDirAll (tmpDir / "artifacts")
    if (← stagingArtDir.pathExists) then
      mirrorTree stagingArtDir (tmpDir / "artifacts")
    writePretty (tmpDir / "result.json") (toJson res)
    return tmpDir
  catch e =>
    throwAfterRemoving tmpDir e

/--
Replace the entry directory `finalDir` by the complete entry `stagedDir`, by two renames on the
same file system: `finalDir` to `backupDir`, then `stagedDir` to `finalDir`. When the second
fails, `backupDir` is renamed back to `finalDir` and `stagedDir` is removed; after success
`backupDir` is removed. At every point `finalDir` is the previous generation, the new one, or
absent, never a mixture of the two, and the previous generation is never removed before the new
one is in place. (`rename` does not move a directory onto a non-empty one, nor into it.)
-/
def replaceEntryDir (finalDir stagedDir backupDir : System.FilePath) : IO Unit := do
  try
    IO.FS.rename finalDir backupDir
  catch e =>
    throwAfterRemoving stagedDir (IO.userError s!"failed to move the stored entry {finalDir} aside to {backupDir}: {e}")
  try
    IO.FS.rename stagedDir finalDir
  catch e =>
    try
      IO.FS.rename backupDir finalDir
    catch e2 =>
      throw (IO.userError s!"failed to put the new entry at {finalDir}: {e}; restoring the previous entry from {backupDir} also failed: {e2} (the new entry is left at {stagedDir})")
    throwAfterRemoving stagedDir (IO.userError s!"failed to put the new entry at {finalDir}: {e} (the previous entry was restored)")
  if let some m ← removeTreeProblem backupDir then
    throw (IO.userError s!"replaced the entry at {finalDir}, but removing the previous generation failed: {m}")

/--
Publish a passing `TaskResult` and its artifacts directory into CAS. The caller holds the
store's `run-worker.lock` (`run`, `import`).

Without an entry under the task key, the complete entry is built under `<store>/tmp` and renamed
into place. An entry already stored under the key must be a verified passing entry; a broken
one throws (`existingPassedEntry?`). Without `requireSame` it is kept. With `requireSame` (a
`run --fresh` execution) the new result must agree with it (`resultConflict?`), or this throws
and leaves it as it was; when it agrees, the entry is replaced by the new result and artifacts
(`replaceEntryDir`), so `finalize` and `verify` read those of the latest execution.
-/
def storePassed (store : System.FilePath) (res : TaskResult) (stagingArtDir : System.FilePath)
    (requireSame : Bool := false) : IO Unit := do
  let finalDir := taskDir store res.taskDigest
  let checkStored (stored : TaskResult) : IO Unit := do
    if requireSame then
      if let some e ← resultConflict? store stored res stagingArtDir then
        throw (IO.userError e)
  match ← existingPassedEntry? store res with
  | some stored =>
    checkStored stored
    if !requireSame then return
    let tmpDir ← stageEntry store res stagingArtDir
    let backupDir := store / "tmp" / s!"replaced-{res.taskDigest}-{← IO.monoNanosNow}"
    replaceEntryDir finalDir tmpDir backupDir
  | none =>
    IO.FS.createDirAll (store / "tasks")
    let tmpDir ← stageEntry store res stagingArtDir
    try
      IO.FS.rename tmpDir finalDir
    catch e =>
      -- Another writer may have published the same task digest at the same time: its entry is
      -- verified (and, with `requireSame`, compared) and kept; this one is discarded.
      if !(← entryExists finalDir) then
        throwAfterRemoving tmpDir (IO.userError s!"failed to commit CAS entry {res.taskDigest}: {e}")
      if let some m ← removeTreeProblem tmpDir then
        throw (IO.userError s!"CAS entry {res.taskDigest} was published concurrently, and removing the staged copy failed: {m}")
      match ← existingPassedEntry? store res with
      | some stored => checkStored stored
      | none => throw (IO.userError s!"failed to commit CAS entry {res.taskDigest}: {e}")

/-- A CAS entry directory name is the task digest: exactly 64 lowercase hex digits. -/
def isValidCasDigest (d : String) : Bool :=
  d.length == 64 && d.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def removeCasEntryDir (store : System.FilePath) (digest : String) : IO Bool := do
  if !isValidCasDigest digest then
    throw (IO.userError s!"cas-invalidate: invalid task digest '{digest}' (expected 64 lowercase hex digits)")
  let dir := taskDir store digest
  -- `entryExists`, not `pathExists`: a broken symbolic link at the entry is a broken entry
  -- (`existingPassedEntry?`), and it must be removable by digest as well.
  if (← entryExists dir) then
    let r ← IO.Process.output { cmd := "rm", args := #["-rf", dir.toString] }
    if r.exitCode != 0 then
      throw (IO.userError s!"cas-invalidate: failed to remove CAS entry {digest}: {r.stderr}")
    return true
  return false

/-- Whether precomputed task-key JSON text mentions a digest (a 64-hex
    upstream reference cannot occur by accident). The text is computed
    once per candidate entry, not once per (entry, digest) pair. -/
private def keyTextMentionsDigest (keyText digest : String) : Bool :=
  (keyText.splitOn digest).length > 1

/--
Discard passed CAS entries (`<store>/tasks/<digest>`) so the next `run`
re-executes the affected stages instead of reusing them. This is the escape
hatch for a defect in execution infrastructure (which is deliberately not
part of task keys): after fixing such a defect, discard the affected
stages' entries, or all entries with `all`, rather than trusting results
passed before the fix. Failed-attempt records under `<store>/attempts` and
machine-local build receipts are kept. At least one of `digests`, `stages`,
or `all` must be given; a bare call refuses to discard anything.

Safety: the whole operation runs under the store's `run-worker.lock`, so it
never races a running `run`. Stage names must be known catalog stages and
digests must be well-formed; selection is fully validated before anything
is removed, so a failure part way through selection removes nothing.
Stage-based selection parses every candidate `result.json` (it must, to
find the stage's entries and their dependents), so an unparseable entry
blocks `--stage` selection until it is discarded by digest. `--digest`
selection also parses the candidates, but only to compute the
dependents closure: an unparseable entry is simply left out of that
closure (it can never be passed again as-is, so keeping it cannot
preserve a stale pass), and the selection itself is never blocked —
the broken entry can still be named and discarded by digest. `--all`
never parses results. Discarding an upstream entry also discards the
entries that depend on it, whichever selection named it: by default
every passed entry whose task key references a removed digest,
transitively; when `planPath?` names an execution plan, the plan's
`dependsOn` graph widens that closure.
Returns the number of entries removed (dependents included).
-/
def invalidatePassed (store : System.FilePath) (stages digests : List String) (all : Bool)
    (planPath? : Option System.FilePath := none) :
    IO Nat := do
  if !all && stages.isEmpty && digests.isEmpty then
    throw (IO.userError "cas-invalidate: nothing selected; pass --stage <name>..., --digest <hex>..., or --all")
  for s in stages do
    if !allKnownStageNames.contains s then
      throw (IO.userError s!"cas-invalidate: unknown stage '{s}' (not a catalog stage)")
  for d in digests do
    if !isValidCasDigest d then
      throw (IO.userError s!"cas-invalidate: invalid task digest '{d}' (expected 64 lowercase hex digits)")
  let absStore ← toAbsPath store
  withDirLock (absStore / "run-worker.lock") (Json.mkObj [("tool", toJson "cas-invalidate")]) do
    let tasksDir := absStore / "tasks"
    let mut names : Array String := #[]
    if (← tasksDir.pathExists) then
      names := ((← tasksDir.readDir).map (·.fileName)).qsort (· < ·)
    if all then
      for n in names do
        if !isValidCasDigest n then
          throw (IO.userError s!"cas-invalidate: unexpected non-digest entry in tasks/: {n}")
    -- Collect and parse candidate entries before removing anything,
    -- unless `--all` already selects everything: the keys are needed
    -- for the dependents closure under both stage and digest
    -- selection, so discarding an upstream digest discards its
    -- dependents exactly like discarding its stage. An unparseable
    -- entry blocks stage selection (which cannot tell whether the
    -- broken entry belongs to the named stage), but under digest
    -- selection it is merely excluded from the closure candidates:
    -- it can never be reused as a pass, it can still be named and
    -- discarded by its digest, and it must not block the closure.
    let needEntries := !all
    let mut entries : Array (String × TaskResult) := #[]
    let mut broken : Array String := #[]
    if needEntries then
      for n in names do
        if isValidCasDigest n then
          let resFile := taskDir absStore n / "result.json"
          if (← resFile.pathExists) then
            try
              let res : TaskResult ← IO.ofExcept (fromJson? (← readFileStrict resFile))
              entries := entries.push (n, res)
            catch _ =>
              broken := broken.push n
    if !stages.isEmpty && !broken.isEmpty then
      throw (IO.userError s!"cas-invalidate: unparseable entry in tasks/ ({broken[0]!}); discard it by digest before stage selection")
    -- Key texts for the dependents closure, computed once per entry.
    let entryKeyTexts : Array (String × String) :=
      entries.map (fun (n, res) => (n, (toJson res.taskKey).compress))
    let mut selected : Std.HashSet String := {}
    for d in digests do
      selected := selected.insert d
    if all then
      for n in names do
        selected := selected.insert n
    for (n, res) in entries do
      if stages.contains res.stage then
        selected := selected.insert n
    -- Dependents closure over recorded upstream digest references.
    let mut changed := true
    while changed do
      changed := false
      let selDigests := selected.toList
      for (n, keyText) in entryKeyTexts do
        if !selected.contains n &&
            selDigests.any (fun rd => keyTextMentionsDigest keyText rd) then
          selected := selected.insert n
          changed := true
    -- Optional widening over an execution plan's dependsOn graph.
    if let some planPath := planPath? then
      let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
      changed := true
      while changed do
        changed := false
        for task in plan.tasks do
          if !selected.contains task.taskDigest &&
              task.dependsOn.any (fun depId =>
                plan.tasks.any (fun u => u.id == depId && selected.contains u.taskDigest)) then
            selected := selected.insert task.taskDigest
            changed := true
    let mut removed : Nat := 0
    for d in selected.toList.toArray.qsort (· < ·) do
      if isValidCasDigest d && (← entryExists (taskDir absStore d)) then
        if (← removeCasEntryDir absStore d) then
          removed := removed + 1
    return removed

/-- Record a failed attempt permanently under `<store>/attempts/<taskDigest>/<attemptId>/`. -/
def storeAttempt (store : System.FilePath) (res : TaskResult) (stagingArtDir : System.FilePath)
    (cause : String := "unclassified") (fix : String := "") : IO AttemptRecord := do
  let ts ← IO.monoMsNow
  let attemptId := s!"attempt-{ts}-{← IO.monoNanosNow}"
  let dst := attemptsDir store res.taskDigest / attemptId
  IO.FS.createDirAll dst
  if (← stagingArtDir.pathExists) then
    mirrorTree stagingArtDir (dst / "artifacts")
  writePretty (dst / "result.json") (toJson res)
  let recEntry : AttemptRecord := {
    attemptId := attemptId
    taskDigest := res.taskDigest
    stage := res.stage
    machine := res.provenance.machine
    cause := cause
    fix := fix
    exitCode := res.exitCode
    p1Violations := res.counts.p1Violations
    provenance := res.provenance
  }
  writePretty (dst / "attempt.json") (toJson recEntry)
  return recEntry

/-- Collect all recorded failed attempts in `<store>/attempts/`. -/
def loadAllAttempts (store : System.FilePath) : IO (Array AttemptRecord) := do
  let root := store / "attempts"
  if !(← root.pathExists) then return #[]
  let mut out : Array AttemptRecord := #[]
  let digestDirs ← root.readDir
  let sortedDigests := digestDirs.qsort (fun a b => a.fileName < b.fileName)
  for d in sortedDigests do
    let md ← d.path.symlinkMetadata
    if md.type != .dir then continue
    let attDirs ← d.path.readDir
    let sortedAtts := attDirs.qsort (fun a b => a.fileName < b.fileName)
    for a in sortedAtts do
      let attFile := a.path / "attempt.json"
      if (← attFile.pathExists) then
        let j ← readFileStrict attFile
        let r : AttemptRecord ← IO.ofExcept (fromJson? j)
        out := out.push r
  return out

/--
Stage ONLY the declared logical inputs into an isolated directory using independent file copies
(never hardlinks, so a child process cannot mutate source bundle files). An input with a
`slice` is staged as that part of its source (`InputSlice.writeSlice`), under its own logical
path, so the stage cannot read the rest of the file.
Enforces anti-leakage: tasks that receive this sandbox path cannot silently read undeclared bundle files.
-/
def prepareIsolatedInputs (sandboxDir : System.FilePath) (inputs : Array IsolatedInput) : IO Unit := do
  IO.FS.createDirAll sandboxDir
  for inp in inputs do
    let src := System.FilePath.mk inp.sourcePath
    if !(← src.pathExists) then
      throw (IO.userError s!"declared task input missing before staging: {inp.logicalName} ({src})")
    let md ← src.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"symlink rejected as task input before staging: {inp.logicalName} ({src})")
    let dst := sandboxDir / inp.logicalName
    match inp.slice with
    | some spec => InputSlice.writeSlice src dst spec
    | none => copyFile src dst

/--
Re-hash every staged input in `sandboxDir` and verify `(bytes, sha256)` against
`taskKey.inputs`, immediately before spawning the child process and again after it exits.
A key entry `X#slice` (`InputSlice.sliceLogicalName`) is checked against the whole staged file
`X`, which holds only the part of the source the key names.

Every staged input must be counted in the key: an isolated input with a slice needs the entry
`X#slice`, and one without needs the whole-file entry `X`; an input staged but not in the key
is refused, since a stage could otherwise read bytes that no key names. With
`exactSandbox := true` (before the run, when the sandbox holds only the staged inputs), the
sandbox must also hold no file other than the isolated inputs and the upstream artifacts the
runner staged (`extraStaged`), and no upstream artifact may take the path of an isolated input.
Closes TOCTOU / tampering gaps between `plan` and `run`.
-/
def verifyIsolatedInputs (sandboxDir : System.FilePath) (inputs : Array IsolatedInput)
    (taskKey : TaskKey) (exactSandbox : Bool := false) (extraStaged : Array String := #[]) :
    IO Unit := do
  let mut expectedMap : Std.HashMap String InputDigest := {}
  for d in taskKey.inputs do
    let staged := (InputSlice.sliceBase? d.logicalName).getD d.logicalName
    if expectedMap.contains staged then
      throw (IO.userError s!"pre-run input verification failed: '{staged}' is counted twice in the task key")
    expectedMap := expectedMap.insert staged d
  -- Verify every InputDigest is staged and matches exact (bytes, sha256)
  for (stagedName, exp) in expectedMap.toArray do
    let staged := sandboxDir / stagedName
    if !(← staged.pathExists) then
      throw (IO.userError s!"pre-run input verification failed: '{exp.logicalName}' missing in sandbox {sandboxDir}")
    let (sz, sha) ← hashFile staged
    if sz != exp.bytes || sha != exp.sha256 then
      throw (IO.userError s!"pre-run input tampered ('{exp.logicalName}'): expected {exp.bytes}/{exp.sha256}, actual {sz}/{sha}")
  -- Every isolated input is staged and counted in the key under the name its staging implies
  for inp in inputs do
    let staged := sandboxDir / inp.logicalName
    if !(← staged.pathExists) then
      throw (IO.userError s!"isolated input not present in sandbox: {inp.logicalName}")
    let want := match inp.slice with
      | some _ => InputSlice.sliceLogicalName inp.logicalName
      | none => inp.logicalName
    match expectedMap[inp.logicalName]? with
    | some d =>
      if d.logicalName != want then
        throw (IO.userError s!"isolated input '{inp.logicalName}' is counted in the task key as '{d.logicalName}', not '{want}'")
    | none =>
      throw (IO.userError s!"isolated input '{inp.logicalName}' is staged but not counted in the task key")
  -- Every key input is an isolated input (and not, for example, a path an upstream artifact fills)
  let declared : Std.HashSet String := inputs.foldl (fun s i => s.insert i.logicalName) {}
  for (stagedName, exp) in expectedMap.toArray do
    if !declared.contains stagedName then
      throw (IO.userError s!"task key input '{exp.logicalName}' is not an isolated input of the task")
  if exactSandbox then
    for rel in extraStaged do
      if declared.contains rel then
        throw (IO.userError s!"upstream artifact staged over the isolated input '{rel}'")
    let allowed := extraStaged.foldl (fun s r => s.insert r) declared
    for rel in ← walkRegularFiles sandboxDir do
      if !allowed.contains rel then
        throw (IO.userError s!"sandbox holds an undeclared file before the run: {rel}")

/--
Re-hash the live sources of the isolated inputs (the part `slice` names, or the whole file)
against `taskKey.inputs`. A stage run in the formal tree (`cwdRole = "formal"`) reads its declared
inputs at their live paths, so after it exits the runner checks that they are still the bytes its
key names.
-/
def verifyIsolatedSources (inputs : Array IsolatedInput) (taskKey : TaskKey) : IO Unit := do
  for inp in inputs do
    let want := match inp.slice with
      | some _ => InputSlice.sliceLogicalName inp.logicalName
      | none => inp.logicalName
    let some d := taskKey.inputs.find? (·.logicalName == want)
      | throw (IO.userError s!"isolated input '{inp.logicalName}' is not counted in the task key as '{want}'")
    let src := System.FilePath.mk inp.sourcePath
    if !(← src.pathExists) then
      throw (IO.userError s!"live input '{inp.logicalName}' missing: {src}")
    if (← src.symlinkMetadata).type == .symlink then
      throw (IO.userError s!"live input '{inp.logicalName}' became a symlink: {src}")
    let (sz, sha) ← match inp.slice with
      | some spec => InputSlice.sliceDigest src spec
      | none => hashFile src
    if sz != d.bytes || sha != d.sha256 then
      throw (IO.userError s!"live input changed ('{want}'): expected {d.bytes}/{d.sha256}, actual {sz}/{sha}")

/--
The top-level entries of the formal tree that make up its sources and data: the Lean
libraries, the comparison programs, and the data under `exchange`, `scripts`, and `tests`. The
generated `.lake` and the repository's own `.git` are not among them. `policy-selftest` copies
these entries and reads them from the live tree, so its key carries their whole contents
(`formalTreeDigest`).
-/
def formalTreeEntries : List String := [
  "Benitoite", "FormalCore", "FormalPlan", "FormalSuite",
  "DesugarDiff", "BuiltinCheck", "CoverageDiff", "CoverageProgramDiff",
  "SurfaceCheck", "IntervalDiff", "exchange", "scripts", "tests",
  "Benitoite.lean", "FormalCore.lean", "FormalPlan.lean", "FormalSuite.lean",
  "lean-toolchain", "lakefile.lean", "lake-manifest.json"
]

private partial def formalTreeFilesGo (root : System.FilePath) (rel : String) : IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let mut out : Array String := #[]
  for e in ← dir.readDir do
    let childRel := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
    if rel.isEmpty && !formalTreeEntries.contains e.fileName then
      continue
    -- Hidden files (`.DS_Store` and the like) are not sources.
    if e.fileName.startsWith "." then
      continue
    let md ← e.path.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"formal tree: symlink rejected: {childRel}")
    else if md.type == .dir then
      out := out ++ (← formalTreeFilesGo root childRel)
    else if md.type == .file then
      out := out.push childRel
  return out

/--
Digest of the whole formal tree (`formalTreeEntries`): every regular file under those entries,
by relative path, size, and SHA-256. A symlink among them is refused.
-/
def formalTreeDigest (root : System.FilePath) : IO String := do
  let rels := (← formalTreeFilesGo root "").qsort (· < ·)
  let mut parts : Array Json := #[]
  for rel in rels do
    let (sz, sha) ← hashFile (root / rel)
    parts := parts.push (Json.mkObj [("path", toJson rel), ("bytes", toJson sz), ("sha256", toJson sha)])
  return canonicalSha256 (Json.arr parts)

/-- Hash all produced files in `artDir` into sorted `ArtifactEntry` records. -/
def inventoryArtifacts (artDir : System.FilePath) : IO (Array ArtifactEntry) := do
  if !(← artDir.pathExists) then return #[]
  let hashed ← hashTree artDir
  return hashed.map fun (rel, sz, sha) => { path := rel, bytes := sz, sha256 := sha }







/-- `cas-invalidate` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let store ← cliReqAbsOpt args "--store"
  let stages := cliGetMultiOpt args "--stage"
  let digests := cliGetMultiOpt args "--digest"
  let all := cliHasFlag args "--all"
  let planPath ← cliOptAbsOpt args "--plan"
  let removed ← invalidatePassed store stages digests all planPath
  IO.println s!"cas-invalidate: removed {removed} passed CAS entries from {store}"
  return 0

end FormalPlan.Cas
