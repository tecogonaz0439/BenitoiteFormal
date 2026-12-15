/-
Coordinator-driven dynamic multi-machine work queue (`dispatch` in the queue sense) and offline delta
pack/import (`pack`, `import`).
Supports asymmetric SSH topologies (e.g. 16 GiB worker machines that cannot SSH directly
to a Linux worker) by driving worker slots from the coordinator while respecting each
worker's `maxMemoryClass` so 16 GiB machines never receive `high`-memory tasks.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Prepare
import FormalPlan.Runner

namespace FormalPlan.Queue
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalPlan.Types
open FormalPlan.Cas

/--
Delta pack export for remote execution is explicitly disabled until remote worker input-path
remapping, remote source-closure attestation, and cross-machine receipt verification are
implemented and tested end-to-end.
-/
def packDelta (_plan : ExecutionPlan) (_store : System.FilePath) (_packDir : System.FilePath)
    (_onlyStages : List String := []) : IO Nat := do
  throw (IO.userError "pack is disabled: remote worker path remapping and source-closure attestation are not yet implemented; run 'formalPlan plan' and 'formalPlan run' locally on each machine")

/-- Import verified CAS entries and failed attempts from a remote/external worker store into `dstStore`.
    Skips all `neverReuse` build stages using the canonical policy in `Prepare.isNonReusableStageName`. -/
def importStore (srcStore dstStore : System.FilePath) : IO (Nat × Nat) := do
  IO.FS.createDirAll dstStore
  let mut importedTasks : Nat := 0
  let mut importedAttempts : Nat := 0
  let srcTasks := srcStore / "tasks"
  if (← srcTasks.pathExists) then
    let dirs ← srcTasks.readDir
    for d in dirs do
      let resFile := d.path / "result.json"
      if !(← resFile.pathExists) then continue
      let j ← readFileStrict resFile
      let res : TaskResult ← IO.ofExcept (fromJson? j)
      if res.status == "passed" then
        if Prepare.isNonReusableStageName res.stage then
          continue
        -- Recompute TaskKey digest and verify it matches both result.taskDigest and directory name
        let recomputed := res.taskKey.digest
        if res.taskDigest != recomputed then
          throw (IO.userError s!"import rejected forged taskDigest {res.taskDigest} != recomputed {recomputed}")
        if d.fileName != recomputed then
          throw (IO.userError s!"import rejected mismatched directory name {d.fileName} != {recomputed}")
        if res.counts.p1Violations > 0 then
          throw (IO.userError s!"import rejected passed task with p1Violations > 0: {res.taskDigest}")
        -- Verify artifact integrity before importing into dstStore
        match ← verifyArtifacts (d.path / "artifacts") res.artifacts with
        | .error e => throw (IO.userError s!"import rejected corrupted task {res.taskDigest}: {e}")
        | .ok () =>
          storePassed dstStore res (d.path / "artifacts")
          importedTasks := importedTasks + 1
  let srcAtts := srcStore / "attempts"
  if (← srcAtts.pathExists) then
    let digestDirs ← srcAtts.readDir
    for d in digestDirs do
      let attDirs ← d.path.readDir
      for a in attDirs do
        let dst := dstStore / "attempts" / d.fileName / a.fileName
        if !(← dst.pathExists) then
          mirrorTree a.path dst
          importedAttempts := importedAttempts + 1
  return (importedTasks, importedAttempts)

/--
Remote SSH dispatch is explicitly disabled until remote worker input-path remapping,
source-closure verification, and cross-machine build attestation are implemented and tested end-to-end.
-/
def dispatchQueue (_roots : RepoRoots) (_plan : ExecutionPlan) (_workers : Array WorkerSpec)
    (_opts : Runner.RunOptions) : IO (Array RunTaskRef) := do
  throw (IO.userError "dispatch is disabled: remote worker path remapping and source-closure attestation are not yet implemented; run 'formalPlan plan' and 'formalPlan run' locally on each machine")


private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def cliGetMultiOpt (args : List String) (flag : String) : List String :=
  let rec go : List String → List String
    | k :: v :: rest => if k == flag then v :: go rest else go (v :: rest)
    | _ => []
  go args

private def cliReqAbsOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => toAbsPath (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def cliOptAbsOpt (args : List String) (flag : String) : IO (Option System.FilePath) := do
  match cliGetOpt args flag with
  | some p => pure (some (← toAbsPath (System.FilePath.mk p)))
  | none => pure none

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

private def cliDefaultExePaths (roots : RepoRoots) : IO (System.FilePath × System.FilePath) := do
  let binDir := roots.formal / ".lake" / "build" / "bin"
  return (binDir / "formalPlan", binDir / "formalSuite")

/-- Command entry points owned by the work queue: `dispatch`, `pack`, `import`. -/
def cliMain (cmd : String) (args : List String) : IO UInt32 := do
  match cmd with
  | "dispatch" => do
    let roots ← resolveRoots
    let (planExe, suiteExe) ← cliDefaultExePaths roots
    let planPath ← cliReqAbsOpt args "--plan"
    let workersPath ← cliReqAbsOpt args "--workers"
    let plan0 : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let storeOv ← cliOptAbsOpt args "--store"
    let plan := match storeOv with | some s => { plan0 with storeDir := s.toString } | none => plan0
    let workers : Array WorkerSpec ← IO.ofExcept (fromJson? (← readFileStrict workersPath))
    let opts : FormalPlan.Runner.RunOptions := {
      fresh := cliHasFlag args "--fresh"
      planExe := planExe
      suiteExe := suiteExe
    }
    let refs ← dispatchQueue roots plan workers opts
    let failed := (refs.filter (fun r => r.status != "passed")).size
    return if failed == 0 then 0 else 1
  | "pack" => do
    let planPath ← cliReqAbsOpt args "--plan"
    let store ← cliReqAbsOpt args "--store"
    let out ← cliReqAbsOpt args "--output"
    let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let n ← packDelta plan store out (cliGetMultiOpt args "--stage")
    IO.println s!"packed {n} missing tasks into {out}"
    return 0
  | "import" => do
    let src ← cliReqAbsOpt args "--source"
    let dst ← cliReqAbsOpt args "--store"
    let (nt, na) ← importStore src dst
    IO.println s!"imported {nt} passed CAS tasks and {na} attempt records into {dst}"
    return 0
  | _ => throw (IO.userError s!"unknown queue command: {cmd}")

end FormalPlan.Queue
