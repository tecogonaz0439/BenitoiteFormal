/-
Bundle export execution and verdicts: running one export stage (launch
configuration assembly, subprocess capture, Cargo-test output judging,
and the stage-specific result collection for `standard-capture`,
`desugar-export`, and `budget-source`), plus copying staged export files
into the bundle.

This module is deliberately split from bundle preparation plumbing: it
imports the process-execution half and the Cargo-test evaluator, but not
the stage catalog, the store, or the runner, so the closure of this
module (with the monitor filtered out of semantic digests) can enter
each export stage's freshness key. Editing the monitor, the catalog's
other stages, or plan/store wiring therefore does not invalidate a
bundle, while editing what an export run actually does — capture,
exit-code reading, Cargo-test judging, or result collection — does.

An export process starts from an empty environment like a stage of
`formalPlan run`: the rules of `FormalPlan.StageEnv` (imported here, so
they are in every export key), its own temporary directory and empty home
outside the export output, `CARGO_PROFILE_TEST_OPT_LEVEL=1`, and the
stage's own `exportEnv`; `cargo` is the checked Rust toolchain's own and
that toolchain leads `PATH`. A parent variable that an export test reads (for
example a different input directory) therefore never reaches it.
-/
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalCore.Sys.ProcessMonitor
import FormalPlan.CargoTestEval
import FormalPlan.StageEnv

namespace FormalPlan.ExportRun
open Lean
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalCore.Sys.ProcessMonitor

/-- Parse `standard-bodies output: target/standard-bodies/export-<N>` from `standard-capture` stdout. -/
private def parseStandardCaptureDir (stdout : String) : Except String String := do
  let prefixStr := "standard-bodies output: "
  let mut found : Array String := #[]
  for raw in stdout.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith prefixStr then
      let rel := (line.drop prefixStr.length).trimAscii.toString
      if rel.startsWith "target/standard-bodies/export-" then
        let suffix := (rel.drop "target/standard-bodies/export-".length).toString
        if !suffix.isEmpty && suffix.toList.all Char.isDigit then
          found := found.push rel
  if found.size != 1 then
    throw s!"standard-capture: expected exactly 1 'standard-bodies output: target/standard-bodies/export-<N>' line, found {found.size}"
  return found[0]!

/-- Run one bundle export stage exactly as `prepareBundle` launches it:
    expand the command/argument/environment templates against the staged
    roots, run the command under the monitor with `timeoutSec`, write its
    captured streams to the bundle logs, require exit code 0, judge Cargo
    test output when `verifyCargoTests` holds, and collect the
    stage-specific results (`standard-capture` bodies, desugar batch2
    exports, the budget-source emptiness check). The stage's catalog
    fields travel as plain values so this module's closure stays free of
    the catalog itself (see the module header). The process gets its own
    `tmp` and empty `home` in a new directory under `envRoot` (outside
    `exportRoot`, so nothing written there enters the bundle), removed
    afterwards also when the stage fails. -/
def runExportStage (roots : RepoRoots) (effectiveProc exportRoot absBundle : System.FilePath)
    (stageName cmdTemplate cwdRole : String)
    (argsTemplate : List String) (exportEnv : List (String × String))
    (verifyCargoTests : Bool)
    (planExe cargoBase : System.FilePath) (timeoutSec : Nat)
    (envRoot : System.FilePath) (tools : StageEnv.Tools := {}) : IO Unit := do
  let cmd := if cmdTemplate == "$PLAN" then planExe.toString else cmdTemplate
  -- `cargo` is the checked Rust toolchain's own (no rustup proxy).
  let cmd ← IO.ofExcept ((StageEnv.stageCommand tools cmd).mapError
    fun e => IO.userError s!"export stage '{stageName}': {e}")
  let args := argsTemplate.map fun a =>
    a.replace "$OUT" exportRoot.toString
      |>.replace "$BUNDLE" exportRoot.toString
      |>.replace "$FORMAL" roots.formal.toString
      |>.replace "$PROCESSOR" effectiveProc.toString
  let cwd := if cwdRole == "processor" then effectiveProc else roots.formal
  let nonce ← IO.monoNanosNow
  let stageDir := envRoot / s!"{stageName}-{nonce}"
  let stageTmp := stageDir / "tmp"
  let stageHome := stageDir / "home"
  -- A stage directory that cannot be removed fails the export (after the
  -- stage's own failure, if any, which is kept). It is created, and the
  -- environment read, inside the removal, so a failure there leaves
  -- nothing behind.
  let res ← withFreshDirs stageDir #[stageTmp, stageHome] do
    let parent ← StageEnv.readParentEnv
    let mut env : Array (String × Option String) :=
      StageEnv.stageEnv effectiveProc.toString roots.formal.toString
        stageTmp.toString cargoBase.toString stageHome.toString parent tools
    env := env.push ("CARGO_PROFILE_TEST_OPT_LEVEL", some "1")
    for (k, v) in exportEnv do
      let expanded := v.replace "$BUNDLE" exportRoot.toString
        |>.replace "$FORMAL" roots.formal.toString
        |>.replace "$PROCESSOR" effectiveProc.toString
      env := env.push (k, some expanded)
    IO.println s!"[prepare] running {stageName}..."
    runManaged {
      cmd := cmd
      args := args.toArray
      cwd := some cwd
      env := env
      clearEnv := true
      timeoutSec := some timeoutSec
    }
  IO.FS.writeFile (absBundle / "logs" / s!"{stageName}.stdout.log") res.stdout
  IO.FS.writeFile (absBundle / "logs" / s!"{stageName}.stderr.log") res.stderr
  if res.exitCode != 0 then
    throw (IO.userError s!"export stage '{stageName}' failed (exit {res.exitCode}); see {absBundle}/logs/{stageName}.stderr.log")
  if verifyCargoTests then
    match CargoTestEval.verifyCargoTestOutput stageName res.stdout res.stderr with
    | .ok n => IO.println s!"[prepare] {stageName}: {n} cargo tests passed"
    | .error e => throw (IO.userError e)
  if stageName == "standard-capture" then
    let capRel ← IO.ofExcept (parseStandardCaptureDir (res.stdout ++ "\n" ++ res.stderr))
    let capDir := effectiveProc / capRel
    for role in ["input", "builtins", "operators"] do
      let fname := s!"standard-bodies-{role}.json"
      let src := capDir / fname
      if !(← src.pathExists) then
        throw (IO.userError s!"standard-capture: missing expected file {src}")
      copyFile src (exportRoot / "standard-bodies" / fname)
    IO.println s!"[prepare] standard-capture: collected 3 files from {capRel}"
  if stageName == "desugar-export" then
    for grp in ["op", "failure", "character"] do
      let srcDir := effectiveProc / "target" / s!"formal-batch2-{grp}"
      if !(← srcDir.pathExists) then
        throw (IO.userError s!"desugar-export: missing batch2 export directory {srcDir}")
      let batchFiles ← walkRegularFiles srcDir
      if batchFiles.isEmpty then
        throw (IO.userError s!"desugar-export: empty batch2 export directory {srcDir}")
      for rel in batchFiles do
        copyFile (srcDir / rel) (exportRoot / "desugar" / "batch2" / grp / rel)
    IO.println "[prepare] desugar-export: collected formal-batch2-(op,failure,character)"
  if stageName == "budget-source" then
    let budgetFiles ← walkRegularFiles (exportRoot / "whole-budget" / "source")
    if budgetFiles.isEmpty then
      throw (IO.userError "budget-source: produced 0 files in whole-budget/source")

/-- Copy every staged export file from `exportRoot` into the bundle root. -/
def copyStagedFiles (exportRoot absBundle : System.FilePath) : IO Unit := do
  let stagedFiles ← walkRegularFiles exportRoot
  for rel in stagedFiles do
    copyFile (exportRoot / rel) (absBundle / rel)

end FormalPlan.ExportRun
