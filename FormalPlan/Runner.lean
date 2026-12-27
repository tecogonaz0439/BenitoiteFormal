/-
Task execution engine (`runTask`, `runLocal`, and Linux cgroup v2 `_scope-child`).
Checks CAS first (unless `--fresh`), enforces machine-local build attestation before executing
on cache miss, stages and re-hashes isolated inputs before spawning children, enforces memory/
timeout limits, verifies Cargo test / Lean build gates, preserves failed attempts +
`attemptP1Violations`, records session refs for `finalize`, and supports graceful `stop`.
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Repo.ImportClosure
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalCore.Sys.ProcessMonitor
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Prepare
import FormalPlan.ResultEval
import FormalPlan.StageEnv
import FormalPlan.LakeArgs
import FormalPlan.ToolPrecheck
import FormalPlan.CargoTestEval
import FormalPlan.LeanBuildEval
import FormalPlan.RustCheckAudit
import FormalCore.CliArgs

namespace FormalPlan.Runner
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Repo.ImportClosure
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalCore.Sys.ProcessMonitor
open FormalPlan.Types
open FormalPlan.Cas

structure RunOptions where
  fresh : Bool := false
  jobs : Nat := 1
  machineName : Option String := none
  cargoTargetDir : Option System.FilePath := none
  planExe : System.FilePath
  suiteExe : System.FilePath
  /-- Internal unit-test hook to bypass real-repo `formalPlan` self-attestation on synthetic temp repos. -/
  skipSelfAttest : Bool := false
  /-- Cached verified isolated processor worktree `(closureDigest, path)` reused within a single `runLocal` invocation. -/
  precomputedProcWorktree : Option (String × System.FilePath) := none
  /-- The toolchains `runLocal` checked before the first stage; a stage
      starts their executables (`StageEnv.stageCommand`,
      `StageEnv.lakeCommand`, `StageEnv.stagePath`). -/
  tools : StageEnv.Tools := {}
  /-- The version lines `runLocal` took once from the checked toolchains,
      recorded in each result's audit provenance (empty: not checked). -/
  toolVersions : ToolPrecheck.ToolVersions := {}
  deriving Inhabited

private def resolveCargoBase (roots : RepoRoots) (absStore : System.FilePath) (opts : RunOptions) : IO System.FilePath := do
  let chosen : System.FilePath ← match opts.cargoTargetDir with
    | some p => toAbsPath p
    | none =>
      match ← IO.getEnv "CARGO_TARGET_DIR" with
      | some s => if !s.isEmpty then toAbsPath (System.FilePath.mk s) else pure (absStore / "cargo-target")
      | none => pure (absStore / "cargo-target")
  let procPrefix := roots.processor.toString ++ "/"
  if chosen.toString == roots.processor.toString || chosen.toString.startsWith procPrefix then
    throw (IO.userError s!"refusing to write Cargo build artifacts inside processor repository '{roots.processor}': resolved CARGO_TARGET_DIR is '{chosen}'; pass --cargo-target outside the processor tree")
  return chosen

private def expandTemplate (s : String) (roots : RepoRoots) (sandboxDir outDir : System.FilePath)
    (cargoBase : System.FilePath) (lakeCmd : String) (opts : RunOptions) : String :=
  ResultEval.expandTemplate s sandboxDir.toString outDir.toString
    roots.formal.toString roots.processor.toString
    opts.planExe.toString opts.suiteExe.toString cargoBase.toString lakeCmd

-- Counts reading and the pass verdict live in `FormalPlan.ResultEval`.

/-- The `lake` a stage's `$LAKE` names: the checked Lean toolchain's own
    (`StageEnv.lakeCommand`; `BENITOITE_LAKE_CMD`, when set, was checked to
    name it), or `none` when the run checked no Lean toolchain (a `$LAKE`
    task is then refused). A non-empty `BENITOITE_LAKE_ARGS` is refused
    (`FormalPlan.LakeArgs`), so the leading arguments are always empty. -/
def resolveLakeInvocation (tools : StageEnv.Tools := {}) : IO (Option String × Array String) := do
  LakeArgs.refuseParentLakeArgs
  return ((StageEnv.lakeCommand tools).toOption, #[])

/-- Whether a task starts the checked Lean toolchain's `lake`: `$LAKE` is
    its command, in one of its arguments, or in a required tool's path. -/
def taskUsesLake (task : PlanTask) : Bool :=
  task.cmd == "$LAKE" || task.args.any (fun a => (a.splitOn "$LAKE").length > 1) ||
    task.requiredTools.any (fun r => (r.binaryTemplate.splitOn "$LAKE").length > 1)

/-- Whether a task may start the Lean toolchain: it starts `$LAKE`, or it
    builds a Lean executable or `.olean` closure (a `lean:` tool or a
    closure build). -/
def taskUsesLean (task : PlanTask) : Bool :=
  taskUsesLake task || task.producesClosureBuild.isSome ||
    task.producesTool.any (·.toolName.startsWith "lean:")

/-- Whether a task needs the Rust toolchain checked before the run: it
    starts `cargo` itself, or it runs in the processor tree or in an
    isolated copy of it. The second part is broader than starting Cargo:
    a stage there may start Cargo from inside (`regex-nfa` starts
    `cargo test`), and the check cannot see which do, so every such stage
    counts. -/
def taskNeedsRustPrecheck (task : PlanTask) : Bool :=
  task.cmd == "cargo" || task.isolateProcessorWorktree || task.cwdRole == "processor"

/--
Recompute every live source closure declared in `task.sourceChecks` and reject on mismatch.
Called BOTH before and after running build stages, live-workspace Rust checks, and `lake env lean`
axiom stages so source edits between `plan` and `run` (or during execution) can never poison
local build receipts or CAS entries.
-/
def verifySourceChecks (roots : RepoRoots) (checks : Array SourceClosureCheck) (phase : String) : IO Unit := do
  for chk in checks do
    if chk.kind == "rust-check-audit" then
      if chk.roots.size != 2 then
        throw (IO.userError s!"{phase} malformed rust-check-audit check for '{chk.toolName}': expected [memberDir, rootFile]")
      let _ ← RustCheckAudit.auditRustCheckRuntimeReads roots.processor chk.roots[0]! chk.roots[1]!
    else
      let actual ← match chk.kind with
        | "lean-mod" =>
          let (d, _) ← leanSourceClosure roots.formal chk.roots.toList chk.extraData.toList
          pure d
        | "lean-file" =>
          let (d, _) ← leanFileClosure roots.formal chk.roots.toList chk.extraData.toList
          pure d
        | "rust-workspace" =>
          let (d, _) ← rustWorkspaceClosure roots.processor chk.extraData.toList
          pure d
        | "formal-tree" => formalTreeDigest roots.formal
        | other =>
          throw (IO.userError s!"unknown sourceCheck kind '{other}' for tool '{chk.toolName}'")
      if actual != chk.expectedDigest then
        throw (IO.userError s!"{phase} source closure mismatch for '{chk.toolName}' ({chk.kind}): plan expected {chk.expectedDigest}, live tree has {actual}; re-run 'formalPlan plan'")

/--
Common self-verification entry point for `prepare`, `plan`, `run`, `finalize`, and `verify`:
1. Verifies `IO.appPath` resolves to `<formal>/.lake/build/bin/formalPlan`.
2. Computes live `FormalPlan.Main` source closure.
3. If `store?` is provided, verifies the machine-local `lean:formalPlan` receipt in `store`;
   otherwise verifies freshness directly via `lake build --no-build formalPlan` (and re-hashes closure).
-/
def verifyFormalPlanSelf (roots : RepoRoots) (store? : Option System.FilePath)
    (planExe : System.FilePath) (machineName? : Option String := none) : IO Unit := do
  LakeArgs.refuseParentLakeArgs
  let expectedExe := roots.formal / ".lake" / "build" / "bin" / "formalPlan"
  if !(← expectedExe.pathExists) then
    throw (IO.userError s!"formalPlan self-check failed: expected binary missing at {expectedExe}")
  let appReal ← IO.FS.realPath (← IO.appPath)
  let expReal ← IO.FS.realPath expectedExe
  if appReal != expReal then
    throw (IO.userError s!"formalPlan self-check rejected: running binary {appReal} differs from {expReal}")
  let absPlanExe ← toAbsPath planExe
  let planReal ← IO.FS.realPath absPlanExe
  if planReal != expReal then
    throw (IO.userError s!"formalPlan self-check rejected: planExe {planReal} differs from {expReal}")
  let (liveMainDigest, _) ← leanSourceClosure roots.formal ["FormalPlan.Main"]
  match store? with
  | some store =>
    let absStore ← toAbsPath store
    let host ← detectHost
    let machine := machineName?.getD host
    verifyLocalBuild absStore machine "lean:formalPlan" liveMainDigest absPlanExe
  | none =>
    -- The Lean toolchain is checked before `lake` starts, and the checked
    -- toolchain's own `lake` runs like a stage (`ToolPrecheck.checkedSelfBuild`).
    let res ← ToolPrecheck.checkedSelfBuild roots.processor roots.formal
    if res.exitCode != 0 then
      throw (IO.userError s!"formalPlan self-check failed: 'lake build --no-build formalPlan' exited {res.exitCode} (binary is stale; rebuild formalPlan first or pass --store with valid attest-self receipt):\n{res.stdout}\n{res.stderr}")
    let (digAfter, _) ← leanSourceClosure roots.formal ["FormalPlan.Main"]
    if digAfter != liveMainDigest then
      throw (IO.userError s!"formalPlan self-check failed: FormalPlan.Main source closure changed during verification ({liveMainDigest} -> {digAfter})")

/--
Attest that the currently running `formalPlan` executable was built from the live `FormalPlan.Main`
source closure on this machine without overwriting the running binary:
1. Verifies `IO.appPath` resolves to `<formal>/.lake/build/bin/formalPlan`.
2. Computes `FormalPlan.Main` live source closure BEFORE and AFTER running `lake build --no-build formalPlan`.
3. Records machine-local receipt `<store>/local-builds/<machine>/lean_formalPlan.json` (NEVER in `TaskKey`).
-/
def attestFormalPlanSelf (roots : RepoRoots) (store : System.FilePath) (planExe : System.FilePath)
    (machineName? : Option String := none) : IO LocalBuildReceipt := do
  LakeArgs.refuseParentLakeArgs
  let absStore ← toAbsPath store
  let absPlanExe ← toAbsPath planExe
  let expectedExe := roots.formal / ".lake" / "build" / "bin" / "formalPlan"
  let appReal ← IO.FS.realPath (← IO.appPath)
  let expReal ← IO.FS.realPath expectedExe
  if appReal != expReal then
    throw (IO.userError s!"attest-self rejected: running binary {appReal} differs from {expReal}")
  let (digBefore, _) ← leanSourceClosure roots.formal ["FormalPlan.Main"]
  let res ← ToolPrecheck.checkedSelfBuild roots.processor roots.formal
  if res.exitCode != 0 then
    throw (IO.userError s!"attest-self failed: 'lake build --no-build formalPlan' exited {res.exitCode} (formalPlan binary is stale; rebuild with lake build formalPlan first):\n{res.stdout}\n{res.stderr}")
  let (digAfter, _) ← leanSourceClosure roots.formal ["FormalPlan.Main"]
  if digAfter != digBefore then
    throw (IO.userError s!"attest-self failed: FormalPlan.Main source closure changed during verification ({digBefore} -> {digAfter})")
  let host ← detectHost
  let machine := machineName?.getD host
  recordLocalBuild absStore machine "lean:formalPlan" digAfter absPlanExe

/-- Execute (or cache-hit) a single `PlanTask`, returning `(TaskResult, wasCached)`. -/
def runTask (roots : RepoRoots) (store : System.FilePath) (task : PlanTask)
    (opts : RunOptions) : IO (TaskResult × Bool) := do
  let absStore ← toAbsPath store
  let absPlanExe ← toAbsPath opts.planExe
  let absSuiteExe ← toAbsPath opts.suiteExe
  let normOpts : RunOptions := { opts with planExe := absPlanExe, suiteExe := absSuiteExe }
  let host ← detectHost
  let machine := normOpts.machineName.getD host
  let cargoBase ← resolveCargoBase roots absStore normOpts
  let (lakeCmd?, lakePrefixArgs) ← resolveLakeInvocation normOpts.tools
  let usesLake := taskUsesLake task
  let lakeCmd ← match lakeCmd? with
    | some l => pure l
    | none =>
      if usesLake then
        throw (IO.userError s!"task '{task.id}': a $LAKE command needs the checked Lean toolchain, and this run checked none")
      else pure ""
  -- Non-build stages may reuse passing CAS entries unless `--fresh`
  if !normOpts.fresh && !task.neverReuse && task.producesTool.isNone && task.producesClosureBuild.isNone then
    if let some cached ← lookupPassed absStore task.taskDigest task.taskKey then
      return (cached, true)

  -- Verify live source closures BEFORE running build / Rust / axiom stages
  if !task.sourceChecks.isEmpty then
    verifySourceChecks roots task.sourceChecks "pre-run"

  -- Stage or reuse content-addressed isolated processor worktree when requested (contains ONLY hashed Rust closure files)
  -- and require that its closure digest matches any planned `rust:*` tool digest.
  let plannedRustDig? : Option String :=
    (task.requiredTools.find? (fun t => t.toolName.startsWith "rust:")).map (·.sourceDigest)
      |>.orElse (fun _ => (task.taskKey.tools.find? (fun t => t.name.startsWith "rust:")).map (·.sourceDigest))
  let effectiveProcRoot : System.FilePath ←
    if task.isolateProcessorWorktree then
      if task.verifyCargoTests then
        -- Cargo test tasks write inside their worktree (`target/...`), so each test stage uses
        -- its own dedicated worktree slot (`<digest16>-<stage>`) isolated from parallel read-only stages.
        let (procDig, procFps) ← rustWorkspaceClosure roots.processor
        if let some expDig := plannedRustDig? then
          if procDig != expDig then
            throw (IO.userError s!"planned Rust closure digest mismatch for '{task.id}': plan expects {expDig}, live workspace has {procDig}")
        Prepare.ensureIsolatedProcessorWorktree roots.processor absStore procDig procFps (some task.stage)
      else
        match normOpts.precomputedProcWorktree with
        | some (preDig, prePath) =>
          if let some expDig := plannedRustDig? then
            if preDig != expDig then
              throw (IO.userError s!"planned Rust closure digest mismatch for '{task.id}': plan expects {expDig}, live workspace has {preDig}")
          pure prePath
        | none =>
          let (procDig, procFps) ← rustWorkspaceClosure roots.processor
          if let some expDig := plannedRustDig? then
            if procDig != expDig then
              throw (IO.userError s!"planned Rust closure digest mismatch for '{task.id}': plan expects {expDig}, live workspace has {procDig}")
          Prepare.ensureIsolatedProcessorWorktree roots.processor absStore procDig procFps
    else
      pure roots.processor
  let effectiveRoots : RepoRoots := { roots with processor := effectiveProcRoot }

  let prov ← Prepare.captureProvenance roots (some machine) normOpts.toolVersions
  let nonce ← IO.monoNanosNow
  let workDir := absStore / "work" / s!"{task.id}-{nonce}"
  let sandboxDir := workDir / "sandbox"
  let outDir := workDir / "out"
  -- A work directory that cannot be removed fails the run (after the
  -- task's own failure, if any, which is kept). It is created inside the
  -- removal, so a failure to create a part of it leaves nothing behind.
  withFreshDirs workDir #[sandboxDir, outDir] do
    -- 1. Stage declared inputs as independent copies
    prepareIsolatedInputs sandboxDir task.isolatedInputs
    -- 1b. Stage verified upstream CAS artifacts (files or directories) into sandbox. An upstream
    --     result is accepted under the same conditions as a reused result (`lookupUpstreamPassed`).
    let allUpstream : Array (String × String × String) :=
      (match task.upstreamArtifact with | some x => #[x] | none => #[]) ++ task.upstreamArtifacts
    let mut cachedUpRes : Std.HashMap String TaskResult := {}
    let mut upstreamStaged : Array String := #[]
    for (upDig, artRel, sandboxRel) in allUpstream do
      let upDir := absStore / "tasks" / upDig
      let upRes : TaskResult ← match cachedUpRes[upDig]? with
        | some r => pure r
        | none =>
          let r ← lookupUpstreamPassed absStore upDig task.id
          cachedUpRes := cachedUpRes.insert upDig r
          pure r
      let _ ← IO.ofExcept (checkRelative sandboxRel)
      match upRes.artifacts.find? (·.path == artRel) with
      | some artEntry =>
        let srcArt := upDir / "artifacts" / artRel
        if !(← srcArt.pathExists) then
          throw (IO.userError s!"upstream CAS artifact file missing on disk: {srcArt}")
        let (sz, sha) ← hashFile srcArt
        if sz != artEntry.bytes || sha != artEntry.sha256 then
          throw (IO.userError s!"upstream CAS artifact '{artRel}' corrupted: expected {artEntry.bytes}/{artEntry.sha256}, got {sz}/{sha}")
        copyFile srcArt (sandboxDir / sandboxRel)
        upstreamStaged := upstreamStaged.push sandboxRel
      | none =>
        -- Directory prefix match (`"."` copies all artifacts; `"dir"` copies all `"dir/..."` artifacts)
        let isAll := artRel == "." || artRel.isEmpty
        let prefixStr := if isAll then "" else artRel ++ "/"
        let matched := upRes.artifacts.filter fun a => isAll || a.path.startsWith prefixStr
        if matched.isEmpty then
          throw (IO.userError s!"upstream CAS task '{upDig}' missing artifact or directory '{artRel}' in result.json")
        for artEntry in matched do
          let _ ← IO.ofExcept (checkRelative artEntry.path)
          let srcArt := upDir / "artifacts" / artEntry.path
          if !(← srcArt.pathExists) then
            throw (IO.userError s!"upstream CAS artifact file missing on disk: {srcArt}")
          let (sz, sha) ← hashFile srcArt
          if sz != artEntry.bytes || sha != artEntry.sha256 then
            throw (IO.userError s!"upstream CAS artifact '{artEntry.path}' corrupted: expected {artEntry.bytes}/{artEntry.sha256}, got {sz}/{sha}")
          let tailRel := if isAll then artEntry.path else (artEntry.path.drop prefixStr.length).toString
          let _ ← IO.ofExcept (checkRelative tailRel)
          copyFile srcArt (sandboxDir / sandboxRel / tailRel)
          upstreamStaged := upstreamStaged.push
            (if sandboxRel == "." || sandboxRel.isEmpty then tailRel else s!"{sandboxRel}/{tailRel}")
    -- 1c. Re-hash the staged inputs against taskKey.inputs after all staging, so an upstream
    --     artifact cannot replace a declared input, and the sandbox holds nothing else.
    verifyIsolatedInputs sandboxDir task.isolatedInputs task.taskKey (exactSandbox := true)
      (extraStaged := upstreamStaged)
    -- 2. Verify machine-local build attestation for every executable required by this task
    for req in task.requiredTools do
      let binPath := System.FilePath.mk
        (expandTemplate req.binaryTemplate effectiveRoots sandboxDir outDir cargoBase lakeCmd normOpts)
      verifyLocalBuild absStore machine req.toolName req.sourceDigest binPath
    -- 2b. Verify machine-local `.olean` closure build receipt for axiom audits
    for creq in task.requiredClosureBuilds do
      verifyClosureBuild absStore machine creq.buildToolName creq.expectedBuildDigest creq.requiredFiles
    -- 3. Expand command & arguments
    let isLake := task.cmd == "$LAKE"
    let cmd ← IO.ofExcept ((StageEnv.stageCommand normOpts.tools
      (expandTemplate task.cmd effectiveRoots sandboxDir outDir cargoBase lakeCmd normOpts)).mapError
      fun e => IO.userError s!"task '{task.id}': {e}")
    let expandedArgs := task.args.map (expandTemplate · effectiveRoots sandboxDir outDir cargoBase lakeCmd normOpts)
    let args := if isLake then lakePrefixArgs ++ expandedArgs else expandedArgs
    let cwd : System.FilePath := match task.cwdRole with
      | "processor" => effectiveProcRoot
      | "sandbox" => sandboxDir
      | _ => roots.formal
    let targetDir := match task.cargoTargetSubdir with
      | some sub => cargoBase / sub
      | none => cargoBase / "formal-exchange"
    let storeTmp := absStore / "tmp"
    IO.FS.createDirAll storeTmp
    -- The stage starts from an empty environment: the fixed variables, its
    -- own temporary directory and empty home under the work directory
    -- (removed with it), and the allowlisted variables read here.
    let stageTmp := workDir / "tmp"
    let stageHome := workDir / "home"
    IO.FS.createDirAll stageTmp
    IO.FS.createDirAll stageHome
    let parentEnv ← StageEnv.readParentEnv
    let env : Array (String × Option String) :=
      StageEnv.stageEnv effectiveProcRoot.toString roots.formal.toString
        stageTmp.toString targetDir.toString stageHome.toString parentEnv normOpts.tools
    let proc ← runManaged {
      cmd := cmd
      args := args
      cwd := some cwd
      env := env
      clearEnv := true
      timeoutSec := some task.timeoutSec
      memoryLimitBytes := task.memoryLimitBytes
      -- The cgroup helper (`_scope-child`) is part of the running
      -- executable, not of the plan under test, so pass this executable.
    } (some (← IO.appPath)) (some storeTmp)
    IO.FS.writeFile (outDir / "stdout.log") proc.stdout
    IO.FS.writeFile (outDir / "stderr.log") proc.stderr
    -- Collect the facts and let `ResultEval` decide every condition: the
    -- runner runs exactly the IO verifications its predicates select, and
    -- the verdict and reason are composed there too.
    let facts : ResultEval.RunFacts := {
      exitCode := proc.exitCode
      timedOut := proc.timedOut
      oomKilled := proc.oomKilled
      measurementError? := proc.measurementError?
      processGroup := proc.processGroup
      memoryMeasured := proc.memoryMeasured
      peakRssBytes := proc.peakRssBytes
      hasMemoryLimit := task.memoryLimitBytes.isSome
    }
    let mut gateErr : Option String := ResultEval.gateError facts
    -- Verify sandbox isolated inputs remained unmodified during execution
    if ResultEval.shouldVerifyIsolated gateErr !task.isolatedInputs.isEmpty then
      try
        verifyIsolatedInputs sandboxDir task.isolatedInputs task.taskKey
      catch e =>
        gateErr := some s!"post-run sandbox input check failed: {e}"
    -- A stage run in the formal tree reads its declared inputs there, not in the sandbox: their
    -- live sources must still be the bytes the key names (the sandbox copies, taken from them
    -- just before the run, were checked against the key).
    if ResultEval.shouldVerifyIsolated gateErr !task.isolatedInputs.isEmpty && task.cwdRole == "formal" then
      try
        verifyIsolatedSources task.isolatedInputs task.taskKey
      catch e =>
        gateErr := some s!"post-run live input check failed: {e}"
    -- Verify live source closures AFTER running, BEFORE recording any build receipt or CAS entry
    if ResultEval.shouldVerifySources gateErr !task.sourceChecks.isEmpty then
      try
        verifySourceChecks roots task.sourceChecks "post-run"
      catch e =>
        gateErr := some (toString e)
    -- Re-verify/clean ONLY this Cargo test stage's own dedicated worktree slot so concurrent
    -- read-only stages using the shared slot are never disrupted and stale files never persist.
    if task.isolateProcessorWorktree && task.verifyCargoTests then
      let (procDig, procFps) ← rustWorkspaceClosure roots.processor
      let _ ← Prepare.ensureIsolatedProcessorWorktree roots.processor absStore procDig procFps (some task.stage)
    if ResultEval.shouldVerifyCargoTests facts gateErr task.verifyCargoTests then
      match CargoTestEval.verifyCargoTestOutput task.stage proc.stdout proc.stderr with
      | .ok _ => pure ()
      | .error e => gateErr := some e
    if ResultEval.shouldVerifyLeanBuild facts gateErr task.verifyLeanBuild then
      match LeanBuildEval.verifyLeanBuildOutput task.stage proc.stdout proc.stderr with
      | .ok () => pure ()
      | .error e => gateErr := some e
    let counts ← ResultEval.readOptionalCounts outDir
    let artifacts ← inventoryArtifacts outDir
    let passed := ResultEval.isPassedFacts facts gateErr counts
    let reason : Option String := ResultEval.failureReason facts gateErr counts task.timeoutSec
    let res0 : TaskResult := {
      taskDigest := task.taskDigest
      taskKey := task.taskKey
      stage := task.stage
      itemKey := task.itemKey
      status := if passed then "passed" else "failed"
      exitCode := proc.exitCode
      elapsedMs := proc.elapsedMs
      peakRssBytes := proc.peakRssBytes
      memoryLimitBytes := task.memoryLimitBytes
      processGroup := proc.processGroup
      memoryMeasured := proc.memoryMeasured
      counts := counts
      artifacts := artifacts
      provenance := prov
      failureReason := reason
      attemptP1Violations := counts.p1Violations
    }
    let failWith (r : TaskResult) (e : String) : TaskResult :=
      { r with status := "failed", failureReason := some e }
    -- 4. A `--fresh` execution whose key already has a passing entry must reproduce that entry
    -- (`Cas.resultConflict?`: the verdict and counts, and the verdict fields of the stage's own
    -- report). It is compared before anything is recorded, so a differing execution fails as an
    -- attempt and leaves the stored entry and the build receipts as they were. A broken stored
    -- entry fails the execution the same way.
    let mut res := res0
    if passed && normOpts.fresh then
      try
        if let some e ← storedResultConflict? absStore res0 outDir then
          res := failWith res0 e
      catch e =>
        res := failWith res0 s!"cannot compare with the stored entry: {e}"
    -- 5. If a build stage succeeded (including post-run live source closure check), record its machine-local build receipt
    if res.status == "passed" then
      if let some prod := task.producesTool then
        let resolvedBin := System.FilePath.mk
          (expandTemplate prod.binaryTemplate effectiveRoots sandboxDir outDir cargoBase lakeCmd normOpts)
        try
          let _ ← recordLocalBuild absStore machine prod.toolName prod.sourceDigest resolvedBin
        catch e =>
          res := failWith res s!"failed to record local build receipt: {e}"
    if res.status == "passed" then
      if let some cprod := task.producesClosureBuild then
        try
          let _ ← recordClosureBuild absStore machine cprod.buildToolName cprod.sourceDigest cprod.coveredFiles
        catch e =>
          res := failWith res s!"failed to record local closure build receipt: {e}"
    -- 6. Publish the pass (a `--fresh` pass replaces the entry it reproduced). A store failure,
    -- such as a broken entry under the key, fails the task as an attempt instead of the run.
    if res.status == "passed" then
      try
        storePassed absStore res outDir (requireSame := normOpts.fresh)
      catch e =>
        res := failWith res s!"failed to store the passing result: {e}"
    if res.status != "passed" then
      let _ ← storeAttempt absStore res outDir (res.failureReason.getD "failed") ""
    return (res, false)

/-- Execute all tasks in `plan` locally respecting DAG dependencies, `--jobs`, and graceful `<store>/stop`. -/
def runLocal (roots : RepoRoots) (plan : ExecutionPlan) (opts : RunOptions)
    (onlyIds : List String := []) : IO (Array RunTaskRef) := do
  let store ← toAbsPath (System.FilePath.mk plan.storeDir)
  IO.FS.createDirAll store
  let host ← detectHost
  let machine := opts.machineName.getD host
  -- Require running binary identity + machine-local self-attestation before running any plan!
  LakeArgs.refuseParentLakeArgs
  if !opts.skipSelfAttest then
    verifyFormalPlanSelf roots (some store) opts.planExe opts.machineName
  let lockMeta := Json.mkObj [
    ("machine", toJson machine),
    ("host", toJson host),
    ("jobs", toJson opts.jobs)
  ]
  withDirLock (store / "run-worker.lock") lockMeta do
    let selected := if onlyIds.isEmpty then plan.tasks
      else plan.tasks.filter (fun t => onlyIds.contains t.id || onlyIds.contains t.stage)
    -- Refuse before the first stage when a toolchain or dependency would be
    -- fetched, or Cargo configuration outside the keys exists. Cargo runs in
    -- the processor tree and in its isolated copies under the store's
    -- `isolated-proc`. The stages start the checked toolchains.
    -- Which toolchains are checked follows from the selected tasks alone,
    -- never from whether a toolchain file is present, so a missing
    -- `lean-toolchain` or `Cargo.toml` is refused by the check instead of
    -- skipping it.
    let needsRust := selected.any taskNeedsRustPrecheck
    let usesLean := selected.any taskUsesLean
    -- The selected stages' cargo subcommands may start more executables of
    -- the Rust toolchain by name (`cargo clippy`); those are checked too.
    let requiredRustBins := (selected.toList.flatMap fun t =>
      if t.cmd == "cargo" then ToolPrecheck.cargoSubcommandBins t.args else []).eraseDups
    let nonce ← IO.monoNanosNow
    let precheck : ToolPrecheck.Request := {
      processorRoot := roots.processor, formalRoot := roots.formal,
      cargoTreeRoots := [roots.processor],
      cargoTreeParents := [store / "isolated-proc"],
      checkRust := needsRust, checkLean := usesLean,
      scratch := store / "tmp" / s!"tool-precheck-{nonce}", parent := ← StageEnv.readParentEnv,
      lakeCmd? := ← IO.getEnv "BENITOITE_LAKE_CMD", requiredRustBins := requiredRustBins }
    let tools ← ToolPrecheck.run precheck
    -- The audit provenance records the versions of the checked toolchains,
    -- taken once here from the checked executables; nothing else is started
    -- for it.
    let toolVersions ← ToolPrecheck.toolVersions
      { precheck with scratch := store / "tmp" / s!"tool-versions-{nonce}" } tools
    -- Compute and verify the isolated processor worktree ONCE per `runLocal` invocation
    let preWorktree? ←
      if opts.precomputedProcWorktree.isNone && selected.any (·.isolateProcessorWorktree) then do
        let (procDig, procFps) ← rustWorkspaceClosure roots.processor
        let isoPath ← Prepare.ensureIsolatedProcessorWorktree roots.processor store procDig procFps
        pure (some (procDig, isoPath))
      else
        pure opts.precomputedProcWorktree
    let runOpts : RunOptions := { opts with precomputedProcWorktree := preWorktree?, tools := tools, toolVersions := toolVersions }
    let mut completed : Array (String × RunTaskRef) := #[]
    let mut pending := selected
    let stopFile := store / "stop"
    while !pending.isEmpty do
      if (← stopFile.pathExists) then
        IO.println s!"[run] stop marker detected at {stopFile}; draining remaining {pending.size} tasks"
        for t in pending do
          completed := completed.push (t.id, {
            id := t.id, stage := t.stage, taskDigest := t.taskDigest,
            cached := false, originMachine := opts.machineName.getD host,
            status := "notStarted", elapsedMs := 0
          })
        break
      let doneIds := completed.map Prod.fst
      let failedIds := (completed.filter (fun p => p.2.status != "passed")).map Prod.fst
      let mut ready : Array PlanTask := #[]
      let mut blocked : Array PlanTask := #[]
      let mut stillWaiting : Array PlanTask := #[]
      for t in pending do
        let depFailed := t.dependsOn.any (fun d => failedIds.contains d)
        if depFailed then
          blocked := blocked.push t
        else if t.dependsOn.all (fun d => doneIds.contains d || !(selected.any (·.id == d))) then
          ready := ready.push t
        else
          stillWaiting := stillWaiting.push t
      for t in blocked do
        completed := completed.push (t.id, {
          id := t.id, stage := t.stage, taskDigest := t.taskDigest,
          cached := false, originMachine := opts.machineName.getD host,
          status := "notReached", elapsedMs := 0,
          counts := { notReached := 1 }
        })
      if ready.isEmpty then
        if !stillWaiting.isEmpty then
          throw (IO.userError s!"cyclic or unsatisfied dependency among {stillWaiting.size} tasks")
        break
      let batchActions := ready.map fun t => do
        let (res, cached) ← runTask roots store t runOpts
        let tag := if cached then "CACHE" else res.status.toUpper
        IO.println s!"[{tag}] {t.id} ({res.elapsedMs}ms)"
        return (t.id, {
          id := t.id
          stage := t.stage
          taskDigest := t.taskDigest
          cached := cached
          originMachine := res.provenance.machine
          status := res.status
          elapsedMs := res.elapsedMs
          peakRssBytes := res.peakRssBytes
          counts := res.counts
        })
      let batchResults ← runParallel opts.jobs batchActions
      completed := completed ++ batchResults
      pending := stillWaiting
    let refs := completed.map Prod.snd
    let planDigest := plan.semanticDigest
    -- Every `run` writes a fresh, isolated per-run session (never merges across runs)
    let sid ← saveRunSession store planDigest refs machine
    IO.println s!"[run] recorded session {sid} ({refs.size} tasks)"
    return refs

/-- Best-effort file write for cgroup cleanup paths. -/
private def tryWriteFile (p : System.FilePath) (txt : String) : IO Unit := do
  try IO.FS.writeFile p txt catch _ => pure ()

/-- Text of a cgroup's `cgroup.procs` (empty when unreadable). -/
private def cgroupProcsText (sub : System.FilePath) : IO String := do
  try
    return (← IO.FS.readFile (sub / "cgroup.procs")).trimAscii.toString
  catch _ =>
    return ""

/-- Kill every process still in `sub`: one `cgroup.kill` write when the
    kernel provides it (it kills the whole subtree at once), then a
    bounded loop over `cgroup.procs` killing pids until the cgroup is
    empty. Best-effort throughout so cleanup always continues. -/
private def killAllInCgroup (sub : System.FilePath) : IO Unit := do
  try
    let killPath := sub / "cgroup.kill"
    if (← killPath.pathExists) then
      tryWriteFile killPath "1\n"
  catch _ => pure ()
  let mut rounds : Nat := 0
  let mut remaining ← cgroupProcsText sub
  while !remaining.isEmpty && rounds < 100 do
    for line in remaining.splitOn "\n" do
      match line.trimAscii.toString.toNat? with
      | some p =>
        if p > 0 then
          let _ ← killPid p.toUInt32
      | none => pure ()
    IO.sleep 20
    remaining ← cgroupProcsText sub
    rounds := rounds + 1

/-- Remove `child/` and `helper/` and move this process back to the
    scope root, in that order, best-effort step by step, so the scope
    can be collected afterwards. -/
private def cleanupScopeDirs (scopeCg helperCg sub : System.FilePath) : IO Unit := do
  try IO.FS.removeDir sub catch _ => pure ()
  try IO.FS.writeFile (scopeCg / "cgroup.subtree_control") "-memory\n" catch _ => pure ()
  try IO.FS.writeFile (scopeCg / "cgroup.procs") (toString (← IO.Process.getPID) ++ "\n")
  catch _ => pure ()
  try IO.FS.removeDir helperCg catch _ => pure ()

/--
Linux cgroup v2 helper (`formalPlan _scope-child <unit> <peakFile> <limitBytes> <cmd> <args...>`).

The helper itself runs in the (unlimited) systemd scope; only the
command runs under the limit. It creates a child cgroup `child/` under
its own scope cgroup, writes the byte limit to its `memory.max` (and 0
to `memory.swap.max`), and moves the command there before the command
can allocate: the command is started by the C helper
(`benitoite_spawn_stopped`) stopped before `execve`, with every signal
disposition reset to the default and the standard streams inherited,
so the pid comes back from `fork` directly and no pid file, polling,
or shell shim is involved. The helper writes the pid to the child
cgroup's `cgroup.procs` while the command is stopped, then resumes it
with SIGCONT, so the command execs already inside the limited cgroup
and its signal dispositions (SIGPIPE included) are the defaults, not
the ignores this Lean process inherited at startup. When the kernel
OOM-kills the command, the kill is charged to the child cgroup alone
and this helper — outside it — survives to kill everything still in
the child cgroup, read `memory.peak` and the `oom_kill` count from
`memory.events` after that, remove the cgroups, and write the evidence
record (`peak=...` / `oom_kill=...` lines) the caller composes its
verdict from. Every failure path kills the started child and whatever
remains in the child cgroup, removes `child/` and `helper/`, and
writes an `error=...` evidence line instead of running (or finishing)
the command, so the caller fails closed and never guesses an OOM from
an exit code.
-/
def scopeChild (args : List String) : IO UInt32 := do
  match args with
  | _unit :: peakFile :: limitStr :: cmd0 :: rest0 =>
    let evPath : System.FilePath := System.FilePath.mk peakFile
    let writeEvidence : String → IO Unit := fun txt => do
      try IO.FS.writeFile evPath txt catch _ => pure ()
    -- What the error path must undo is kept in references: an assignment
    -- to a `let mut` variable inside `try` is not seen by its `catch`.
    let spawnedPid ← IO.mkRef (none : Option UInt32)
    let cgroupDirs ← IO.mkRef (none : Option (System.FilePath × System.FilePath × System.FilePath))
    try
      let limit ← match limitStr.toNat? with
        | some n => pure n
        | none => throw (IO.userError s!"_scope-child: invalid limit '{limitStr}'")
      let cg ← IO.FS.readFile "/proc/self/cgroup"
      let mut relOpt : Option String := none
      for line in cg.splitOn "\n" do
        if line.startsWith "0::" then
          relOpt := some ((line.drop 3).trimAscii.toString)
      let rel ← match relOpt with
        | some r => pure r
        | none => throw (IO.userError "_scope-child: no cgroup v2 path in /proc/self/cgroup")
      let scopeCg : System.FilePath := System.FilePath.mk ("/sys/fs/cgroup" ++ rel)
      let helperCg : System.FilePath := scopeCg / "helper"
      let sub : System.FilePath := scopeCg / "child"
      cgroupDirs.set (some (scopeCg, helperCg, sub))
      -- cgroup v2 forbids enabling a controller for the children of a
      -- cgroup that holds processes ("no internal processes"), so the
      -- helper first moves itself into a leaf `helper/` cgroup, then
      -- enables the memory controller for the scope's children; only
      -- then does `child/` get a writable `memory.max`.
      IO.FS.createDir helperCg
      IO.FS.writeFile (helperCg / "cgroup.procs") (toString (← IO.Process.getPID) ++ "\n")
      IO.FS.writeFile (scopeCg / "cgroup.subtree_control") "+memory\n"
      IO.FS.createDir sub
      IO.FS.writeFile (sub / "memory.max") ((toString limit) ++ "\n")
      try IO.FS.writeFile (sub / "memory.swap.max") "0\n" catch _ => pure ()
      -- Start the command stopped (before exec, signal defaults
      -- restored); the pid is the fork return value, no file involved.
      -- An empty-environment request (`--clear-env`) precedes the command.
      let (clearMods?, cmd, rest) ← match splitClearEnvHelperArgs (cmd0 :: rest0) with
        | .ok (mods?, c :: r) => pure (mods?, c, r)
        | .ok (_, []) => throw (IO.userError "_scope-child: no command after --clear-env")
        | .error e => throw (IO.userError s!"_scope-child: {e}")
      let pidU ← spawnStopped cmd rest.toArray (clearMods?.getD #[])
        (if clearMods?.isSome then 1 else 0)
      spawnedPid.set (some pidU)
      -- The child is stopped and has allocated nothing; moving it now
      -- charges everything it allocates from here on to `child/`.
      IO.FS.writeFile (sub / "cgroup.procs") (toString pidU ++ "\n")
      if (← resumePid pidU) == 0 then
        throw (IO.userError s!"_scope-child: SIGCONT to child pid {pidU} failed")
      let waitStr ← wait4Rusage pidU
      let code ← match parseWait4Result waitStr pidU.toNat with
        | .ok (c, _) => pure c
        | .error e => throw (IO.userError s!"_scope-child: {e}")
      -- The child is reaped: its pid may be reused from here on, so the
      -- error path below must not signal it.
      spawnedPid.set none
      -- Stop every descendant still in the child cgroup before reading
      -- the kernel record, so the record covers the whole run.
      killAllInCgroup sub
      let peakStr : String ←
        try
          pure ((← IO.FS.readFile (sub / "memory.peak")).trimAscii.toString)
        catch _ => pure "none"
      let mut oomKillStr : String := "none"
      try
        let events ← IO.FS.readFile (sub / "memory.events")
        for line in events.splitOn "\n" do
          match ((line.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty) with
          | ["oom_kill", v] => oomKillStr := v
          | _ => pure ()
      catch _ => pure ()
      writeEvidence s!"peak={peakStr}\noom_kill={oomKillStr}\n"
      cleanupScopeDirs scopeCg helperCg sub
      return code.toUInt32
    catch e =>
      if let some pidU ← spawnedPid.get then
        let _ ← killPid pidU
        try
          let _ ← wait4Rusage pidU
        catch _ => pure ()
      if let some (scopeCg, helperCg, sub) ← cgroupDirs.get then
        killAllInCgroup sub
        cleanupScopeDirs scopeCg helperCg sub
      writeEvidence s!"error={(toString e).replace "\n" " "}\n"
      return 1
  | _ =>
    throw (IO.userError "usage: formalPlan _scope-child <unit> <peakFile> <limitBytes> <cmd> [args...]")

/--
Test-only allocator (`formalPlan _oom-child <mib> <seconds>`): allocates the given
amount of memory, keeps it live, and sleeps. The self-test uses it as a workload
whose process-tree RSS must trip the memory limit, without depending on any
external interpreter.
-/
def oomChild (args : List String) : IO UInt32 := do
  match args with
  | mibStr :: secStr :: [] =>
    let mib ← match mibStr.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"_oom-child: invalid size '{mibStr}'")
    let secs ← match secStr.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"_oom-child: invalid duration '{secStr}'")
    -- Reserve exactly the requested size up front (an empty byte array with capacity
    -- `total`, plus one 4 KiB page), then append the blob one page at a time from
    -- that page. The live allocation never greatly exceeds the requested number of
    -- MiB: there is no doubling and no whole-blob extract copy, and after building
    -- only the requested bytes remain.
    let total := mib * 1024 * 1024
    let page : ByteArray := ByteArray.mk (Array.replicate 4096 (1 : UInt8))
    let mut blob : ByteArray := ByteArray.mk (Array.mkEmpty total)
    while blob.size < total do
      let chunk := min 4096 (total - blob.size)
      for j in [:chunk] do
        blob := blob.push (page.get! j)
    for _ in [:secs] do
      IO.sleep 1000
    -- Touch one byte per page after sleeping so the allocation stays live (and resident)
    -- throughout, without converting the byte array to a boxed element array.
    let mut touched : Nat := 0
    let mut i : Nat := 0
    while i < blob.size do
      touched := touched + (blob.get! i).toNat
      i := i + 4096
    return if touched == 0 then 1 else 0
  | _ =>
    throw (IO.userError "usage: formalPlan _oom-child <mib> <seconds>")

/--
Test-only spike allocator (`formalPlan _spike-child <mib>`): reserves the
requested memory, touches one byte per page so it becomes resident, and
exits at once. The self-test uses it as a workload that exceeds a memory
limit for far less than one monitor polling interval, so only the kernel's
recorded peak (`wait4` rusage) can still prove the excess afterwards.
-/
def spikeChild (args : List String) : IO UInt32 := do
  match args with
  | mibStr :: [] =>
    let mib ← match mibStr.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"_spike-child: invalid size '{mibStr}'")
    let total := mib * 1024 * 1024
    -- Actually allocate and fill the requested bytes (an empty byte array
    -- with capacity `total` reserves nothing resident): append one page
    -- at a time from a reusable page, then touch one byte per page.
    let page : ByteArray := ByteArray.mk (Array.replicate 4096 (1 : UInt8))
    let mut blob : ByteArray := ByteArray.mk (Array.mkEmpty total)
    while blob.size < total do
      let chunk := min 4096 (total - blob.size)
      for j in [:chunk] do
        blob := blob.push (page.get! j)
    let mut touched : Nat := 0
    let mut i : Nat := 0
    while i < blob.size do
      touched := touched + (blob.get! i).toNat
      i := i + 4096
    return if touched == 0 then 1 else 0
  | _ =>
    throw (IO.userError "usage: formalPlan _spike-child <mib>")

/--
Test-only SIGPIPE parent (`formalPlan _sigpipe-parent`): ignores SIGPIPE
in this process, then spawns `/bin/sh -c 'kill -s PIPE $$; echo ...'`
through the execution engine and prints the child's exit code. A
non-interactive shell keeps an inherited ignored disposition, so the
grandchild dies by its own SIGPIPE (exit 141) only when the engine
restored the default disposition; if the ignore leaked through, the
shell would print its marker and exit 0. (The grandchild must not be a
Lean program: the Lean runtime ignores SIGPIPE again at startup, which
would mask the engine's reset.)
-/
def sigpipeParent (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let _ ← ignoreSigpipe
    let res ← runTimed {
      cmd := "/bin/sh"
      args := #["-c", "kill -s PIPE $$; echo sigpipe-survived"]
      timeoutSec := some 10 }
    IO.println s!"grandchild exitCode={res.exitCode}"
    return 0
  | _ =>
    throw (IO.userError "usage: formalPlan _sigpipe-parent")









/--
Test-only escaped-group parent (`formalPlan _escaped-parent <pidFile> <mode>`):
starts one child in its *own* process group through the execution
engine (`benitoite_spawn_pgrp`, as `formalSuite` starts its tools),
writes that child's pid to `pidFile`, and then stays alive waiting.
Where `/proc/self/cgroup` exists (Linux), its content is first written to
`<pidFile>.cgroup`, so the self-test can name the scope unit its own run
started in.
In mode `sleep` the escaped child is `/bin/sleep`; in mode `oom` it is
`_oom-child` allocating 768 MiB. The self-test runs this under a
timeout and under a memory limit respectively and checks the escaped
child is dead afterwards — the root staying alive keeps the escaped
child visible under it until the kill, which is exactly the case a
group-only kill of the root misses.
-/
def escapedParent (args : List String) : IO UInt32 := do
  match args with
  | pidFile :: mode :: [] =>
    let appPath ← IO.appPath
    let (childCmd, childArgs, secs) : (String × Array String × Nat) :=
      match mode with
      | "oom" => (appPath.toString, #["_oom-child", "768", "20"], 20)
      | _ => ("/bin/sleep", #["30"], 30)
    let selfCgroup := System.FilePath.mk "/proc/self/cgroup"
    if ← selfCgroup.pathExists then
      IO.FS.writeFile (System.FilePath.mk (pidFile ++ ".cgroup")) (← IO.FS.readFile selfCgroup)
    let handle ← spawnPgrp childCmd childArgs "" #[] 0 0
    let childPidU ← childPid handle
    IO.FS.writeFile (System.FilePath.mk pidFile) (toString childPidU)
    for _ in [:secs] do
      IO.sleep 1000
    let _ ← killPgrp childPidU
    let _ ← waitExited childPidU
    let _ ← wait4Rusage childPidU
    let _ ← freeChild handle
    return 0
  | _ =>
    throw (IO.userError "usage: formalPlan _escaped-parent <pidFile> <sleep|oom>")

/-- Command entry points owned by the runner: `attest-self`, `prepare`,
    `plan`, `run`, and the hidden test children. -/
def cliMain (cmd : String) (args : List String) : IO UInt32 := do
  match cmd with
  | "_scope-child" => scopeChild args
  | "_oom-child" => oomChild args
  | "_spike-child" => spikeChild args
  | "_sigpipe-parent" => sigpipeParent args
  | "_escaped-parent" => escapedParent args
  | "attest-self" => do
    let roots ← resolveRoots
    let (planExe, _) ← cliDefaultExePaths roots
    let store ← cliReqAbsOpt args "--store"
    let rec ← attestFormalPlanSelf roots store planExe (cliGetOpt args "--machine")
    IO.println s!"attested lean:formalPlan (closure={rec.sourceClosureDigest}, bytes={rec.binaryBytes})"
    return 0
  | "prepare" => do
    let roots ← resolveRoots
    let (planExe, _) ← cliDefaultExePaths roots
    let storeOpt ← cliOptAbsOpt args "--store"
    verifyFormalPlanSelf roots storeOpt planExe (cliGetOpt args "--machine")
    let out ← cliReqAbsOpt args "--output"
    let stages := cliGetMultiOpt args "--stage"
    let cargoTarget ← cliOptAbsOpt args "--cargo-target"
    let allowStaging := cliHasFlag args "--allow-processor-target-staging"
    FormalPlan.Prepare.prepareBundle roots out planExe stages cargoTarget allowStaging
    return 0
  | "plan" => do
    let roots ← resolveRoots
    let (planExe, _) ← cliDefaultExePaths roots
    let profile := (cliGetOpt args "--profile").getD "full"
    let store ← cliReqAbsOpt args "--store"
    -- `buildPlan` reads the store's passed entries to count the predicted hits, so `plan` holds
    -- the store's `run-worker.lock`, as the other readers and the writers of the entries do: a
    -- `--fresh` replacement never happens part way through a read. The lock is taken here and
    -- not in `buildPlan`, which `finalize --final` and `verify --final` call while they hold it.
    withDirLock (store / "run-worker.lock") (Json.mkObj [("tool", toJson "plan")]) do
      verifyFormalPlanSelf roots (some store) planExe (cliGetOpt args "--machine")
      let out ← cliReqAbsOpt args "--output"
      let bundle ← cliOptAbsOpt args "--bundle"
      let expDiff ← cliOptAbsOpt args "--expected-diff"
      let (plan, hits) ← FormalPlan.Prepare.buildPlan roots profile bundle store {} expDiff
      writePretty out (toJson plan)
      IO.println s!"plan written to {out}: {plan.tasks.size} tasks ({hits} predicted CAS hits, {plan.tasks.size - hits} to execute)"
      return 0
  | "run" => do
    let roots ← resolveRoots
    let (planExe, suiteExe) ← cliDefaultExePaths roots
    let jobs ← cliOptNatStrict args "--jobs" 1
    let planPath ← cliReqAbsOpt args "--plan"
    let plan0 : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let storeOv ← cliOptAbsOpt args "--store"
    let plan := match storeOv with | some s => { plan0 with storeDir := s.toString } | none => plan0
    let cargoTarget ← cliOptAbsOpt args "--cargo-target"
    let opts : RunOptions := {
      fresh := cliHasFlag args "--fresh"
      jobs := jobs
      machineName := cliGetOpt args "--machine"
      cargoTargetDir := cargoTarget
      planExe := planExe
      suiteExe := suiteExe
    }
    let onlyIds := cliGetMultiOpt args "--part"
    let refs ← runLocal roots plan opts onlyIds
    let failed := (refs.filter (fun r => r.status != "passed")).size
    return if failed == 0 then 0 else 1
  | _ => throw (IO.userError s!"unknown runner command: {cmd}")

end FormalPlan.Runner
