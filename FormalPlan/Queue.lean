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
import FormalCore.Sys.Process
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Prepare
import FormalPlan.Runner

namespace FormalPlan.Queue
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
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

end FormalPlan.Queue
