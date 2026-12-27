/-
Lightweight finalization (`finalize`), constant-memory streaming verification (`verify`),
and run comparison (`compareRuns`).
- Content-addressed `--final` verifies completeness, artifact hashes, zero P1 violations,
  and valid expectations while allowing verified CAS hits (unless `--fresh` is requested).
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Repo.ImportClosure
import FormalCore.Sys.Fs
import FormalCore.Surface.IndependentBatch
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Catalog
import FormalPlan.Prepare
import FormalPlan.Runner
import FormalCore.CliArgs

namespace FormalPlan.Finalize
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Repo.ImportClosure
open FormalCore.Sys.Fs
open FormalCore.Surface.IndependentBatch
open FormalPlan.Types
open FormalPlan.Cas
open FormalPlan.Catalog

/-- Render a concise human-readable Markdown summary of a `RunManifest`. -/
def renderMarkdown (m : RunManifest) : String := Id.run do
  let cachedCount := (m.tasks.filter (·.cached)).size
  let freshCount := m.tasks.size - cachedCount
  let mut lines : Array String := #[
    s!"# Benitoite Formal Comparison Summary ({m.profile})",
    "",
    s!"- Final candidate check: `{m.isFinal}` (fresh forced: `{m.isFresh}`)",
    s!"- Session: `{m.sessionId}` (explicit `--session`: `{m.explicitSession}`)",
    s!"- Formal commit: `{m.provenance.formalCommit}` (dirty: `{m.provenance.formalDirty}`)",
    s!"- Processor commit: `{m.provenance.processorCommit}` (dirty: `{m.provenance.processorDirty}`)",
    s!"- Tasks: {m.tasks.size} total ({cachedCount} CAS hits, {freshCount} executed)",
    s!"- Totals: matched={m.totals.matched}, mismatched={m.totals.mismatched}, outside={m.totals.outside}, excluded={m.totals.excluded}, notReached={m.totals.notReached}, p1Violations={m.totals.p1Violations}",
    s!"- Attempt P1 violations (historical): {m.attemptP1Violations} across {m.attempts.size} failed attempts",
    "",
    "| Task | Stage | Status | Source | Machine | Elapsed (ms) | Peak RSS (bytes) |",
    "|---|---|---|---|---|---|---|"
  ]
  for t in m.tasks do
    let src := if t.cached then "CAS" else "exec"
    let rss := match t.peakRssBytes with | some b => toString b | none => "-"
    lines := lines.push s!"| `{t.id}` | `{t.stage}` | {t.status} | {src} | {t.originMachine} | {t.elapsedMs} | {rss} |"
  return String.intercalate "\n" lines.toList ++ "\n"

/-- Verify the ENTIRE `PlanTask` (including execution command, arguments, gates, isolation,
    resource limits, and build/closure guards) matches the canonical plan derived from the current
    repositories, bundle, and `limits.json`. Only machine-specific physical `sourcePath` inside
    `isolatedInputs` is normalized to `logicalName` so cross-machine verification remains valid
    while every input's content is bound by `taskKey.inputs`. -/
def checkPlanTaskGuards (exp act : PlanTask) : Except String Unit := do
  if act.id != exp.id || act.stage != exp.stage then
    throw s!"--final plan mismatch: expected ({exp.id}, {exp.stage}), got ({act.id}, {act.stage})"
  if act.taskDigest != exp.taskDigest || act.taskKey.normalize != exp.taskKey.normalize then
    throw s!"--final plan TaskKey mismatch for '{act.id}': plan is stale relative to current repos or bundle"
  if act.cmd != exp.cmd || act.args != exp.args || act.cwdRole != exp.cwdRole then
    throw s!"--final plan execution mismatch for '{act.id}': cmd/args/cwdRole differs from canonical plan"
  if act.verifyLeanBuild != exp.verifyLeanBuild || act.verifyCargoTests != exp.verifyCargoTests then
    throw s!"--final plan gate mismatch for '{act.id}': verifyLeanBuild/verifyCargoTests differs from canonical plan"
  if act.memoryLimitBytes != exp.memoryLimitBytes || act.timeoutSec != exp.timeoutSec || act.memoryClass != exp.memoryClass then
    throw s!"--final plan resource-limit mismatch for '{act.id}': memoryLimitBytes/timeoutSec/memoryClass differs from current limits.json"
  if act.isolateProcessorWorktree != exp.isolateProcessorWorktree then
    throw s!"--final plan isolation mismatch for '{act.id}': isolateProcessorWorktree={act.isolateProcessorWorktree}, expected {exp.isolateProcessorWorktree}"
  if act.cargoTargetSubdir != exp.cargoTargetSubdir then
    throw s!"--final plan Cargo target mismatch for '{act.id}': cargoTargetSubdir differs from canonical plan"
  if act.isolatedInputs.map (·.logicalName) != exp.isolatedInputs.map (·.logicalName) then
    throw s!"--final plan isolatedInputs mismatch for '{act.id}': logical input list differs from canonical plan"
  if act.neverReuse != exp.neverReuse then
    throw s!"--final plan guard mismatch for '{act.id}': neverReuse={act.neverReuse}, expected {exp.neverReuse}"
  if act.requiredTools != exp.requiredTools then
    throw s!"--final plan guard mismatch for '{act.id}': requiredTools differs from canonical plan"
  if act.requiredClosureBuilds != exp.requiredClosureBuilds then
    throw s!"--final plan guard mismatch for '{act.id}': requiredClosureBuilds differs from canonical plan"
  if act.sourceChecks != exp.sourceChecks then
    throw s!"--final plan guard mismatch for '{act.id}': sourceChecks differs from canonical plan"
  if act.producesTool != exp.producesTool then
    throw s!"--final plan guard mismatch for '{act.id}': producesTool differs from canonical plan"
  if act.producesClosureBuild != exp.producesClosureBuild then
    throw s!"--final plan guard mismatch for '{act.id}': producesClosureBuild differs from canonical plan"
  if act.upstreamArtifact != exp.upstreamArtifact then
    throw s!"--final plan guard mismatch for '{act.id}': upstreamArtifact differs from canonical plan"
  if act.upstreamArtifacts != exp.upstreamArtifacts then
    throw s!"--final plan guard mismatch for '{act.id}': upstreamArtifacts differs from canonical plan"
  -- Final whole-structure equality catch-all (normalizing only physical `isolatedInputs.sourcePath` and `taskKey` order)
  let normTask (t : PlanTask) : PlanTask :=
    { t with
      taskKey := t.taskKey.normalize
      isolatedInputs := t.isolatedInputs.map (fun inp => { inp with sourcePath := "" }) }
  if normTask act != normTask exp then
    throw s!"--final plan structural mismatch for '{act.id}': task definition differs from canonical plan"
  return ()

/--
Re-derive the canonical `full` plan from the current repositories and bundle, and verify that:
1. Every stage in the independent `Catalog.mandatoryFullStages` list (all 89 full-profile non-export
   stages; the 12 export stages are verified via `bundle-manifest.json`) is present in `plan`.
2. Every task in `plan` matches the re-derived plan 1-to-1 across all execution, gate, resource-limit,
   isolation, and guard fields (`checkPlanTaskGuards`).
Prevents finalizing or verifying a `fast` plan, a hand-trimmed plan missing mandatory stages,
a tampered execution/gate/limit/guard field, or a stale plan from edited repos/bundle.
-/
def verifyPlanCompleteness (roots : RepoRoots) (plan : ExecutionPlan) (store : System.FilePath)
    (bundleOverride? : Option System.FilePath := none) : IO Unit := do
  if plan.profile != "full" then
    throw (IO.userError s!"--final requires profile='full', got '{plan.profile}'")
  let effectiveBundle : System.FilePath ← match bundleOverride? with
    | some p => toAbsPath p
    | none =>
      if plan.bundleDir.isEmpty then
        throw (IO.userError "--final requires a non-empty bundleDir in execution plan (or pass --bundle <dir>)")
      toAbsPath (System.FilePath.mk plan.bundleDir)
  let presentStages := plan.tasks.map (·.stage)
  let missingMandatory := Catalog.mandatoryFullStages.filter (fun s => !presentStages.contains s)
  if !missingMandatory.isEmpty then
    throw (IO.userError s!"--final plan completeness check failed: missing mandatory stages {missingMandatory}")
  let proofCfg : ProofConfig :=
    match (fromJson? plan.proofConfig : Except String ProofConfig) with
    | .ok c => c
    | .error _ => {}
  let (expectedPlan, _) ← Prepare.buildPlan roots "full" (some effectiveBundle)
    store proofCfg none plan.surfaceShardCount
  if plan.tasks.size != expectedPlan.tasks.size then
    throw (IO.userError s!"--final plan completeness check failed: plan has {plan.tasks.size} tasks, current repos+bundle require {expectedPlan.tasks.size} tasks")
  for idx in [:expectedPlan.tasks.size] do
    let exp := expectedPlan.tasks[idx]!
    let act := plan.tasks[idx]!
    IO.ofExcept (checkPlanTaskGuards exp act)

/-- The module that defines `independentBatchKey`, which `surface-all` and this check share. -/
def independentBatchKeyModule : String := "FormalCore.Surface.IndependentBatch"

/-- The `formalSuite` executable (`$SUITE`) of the `surface-all` stage among `stages`, as the
    stage's definition names it: the one required Lean executable whose tool is `formalSuite`. The
    plan derives the stage's task key from this reference. -/
def surfaceAllSuiteBin (stages : List StageSpec) : Except String LeanBinRef := do
  let some spec := stages.find? (·.name == "surface-all")
    | throw "--final plan check failed: no surface-all stage in the catalog"
  if spec.cmdTemplate != Catalog.binFormalSuite.binaryTemplate then
    throw s!"--final plan check failed: the surface-all stage runs {spec.cmdTemplate}, not {Catalog.binFormalSuite.binaryTemplate}"
  match spec.requiredLeanBins.filter (·.toolName == Catalog.binFormalSuite.toolName) with
  | [bin] => pure bin
  | bins => throw s!"--final plan check failed: the surface-all stage names {bins.length} {Catalog.binFormalSuite.toolName} executables, expected one"

/-- Reject a formal tree in which the `surface-all` stage's executable does not read the shared
    `independentBatchKey`: the module that defines it must be in the source closure of the stage's
    semantic root (taken from the stage's definition, `surfaceAllSuiteBin`), the closure its task
    key carries, and must not be excluded from the semantic digest. `formalPlan` does not import
    `FormalSuite`;
    with the shared module in both closures, the input the stage treats as the independent batch
    input is the one this tool checks, and changing it changes the stage's task key. -/
def checkIndependentBatchKeyClosure (formalRoot : System.FilePath)
    (stages : List StageSpec := Catalog.fullOnlyStages)
    (excluded : String → Bool := semanticExcludedRelPath) : IO Unit := do
  let bin ← IO.ofExcept (surfaceAllSuiteBin stages)
  let rootMods := bin.semanticRootModules.getD bin.rootModules
  let (_, fps) ← leanSourceClosure formalRoot rootMods
  let rel := moduleToRelPath independentBatchKeyModule
  if !(fps.any (·.relPath == rel)) then
    throw (IO.userError s!"--final plan check failed: the surface-all executable ({rootMods}) does not read the shared independent batch key ({rel} is not in its source closure)")
  if excluded rel then
    throw (IO.userError s!"--final plan check failed: the shared independent batch key ({rel}) is excluded from the semantic digests, so changing it would not change the surface-all task key")

/-- The strict (`original`) proof entry; every other entry belongs to the batch cycle. -/
private def originalProofEntry : Json :=
  Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]

/-- A proof run has an answered external round: `round > 0` with non-null `responses`. -/
private def hasAnsweredExternalRound (run : Json) : Bool :=
  match run.getObjVal? "rounds" with
  | .ok (.arr rds) =>
    rds.any fun rd =>
      ((rd.getObjValAs? Nat "round").toOption.getD 0) > 0 &&
      match rd.getObjVal? "responses" with
      | .ok .null => false
      | .ok _ => true
      | .error _ => false
  | _ => false

/-- Verify, for a full plan, what the shard-level independent batch check cannot show by itself:
    that the designated input `independentBatchKey` was in fact checked.
    Exactly one `surface-all` report must contain that input, and in that report:
    the strict entry accepted it (`{"ok": true}`) without failure, the batch cycle ran without failure,
    reused no round-0 certificate and sent additional queries, both the strict entry and a batch
    entry of that input have an answered external round, and the production entry recorded at
    least one input. The production entry must also have recorded inputs across the whole plan.
    (The per-input comparison itself is checked by each shard and by the zero-mismatch rule.) -/
def verifyFullPlanSurfaceInvariants (plan : ExecutionPlan) (absStore : System.FilePath) : IO Unit := do
  if plan.profile != "full" then return ()
  let surfTasks := plan.tasks.filter (·.stage == "surface-all")
  if surfTasks.isEmpty then return ()
  let (group, input) := independentBatchKey
  let keyJ := Json.mkObj [("group", Json.str group), ("input", Json.str input)]
  let label := s!"{group}/{input}"
  let sumPhase (pc : Json) (phase : String) : Nat := Id.run do
    let mut s : Nat := 0
    if let .ok (.obj kvs) := pc.getObjVal? phase then
      for (_, v) in kvs.toList do
        if let .ok n := v.getNat? then s := s + n
    return s
  let mut prodTotal : Nat := 0
  let mut owners : Array String := #[]
  for t in surfTasks do
    let repPath := absStore / "tasks" / t.taskDigest / "artifacts" / "surface-report.json"
    if !(← repPath.pathExists) then
      throw (IO.userError s!"full plan check failed: missing surface-report.json for '{t.id}'")
    let doc ← readFileStrict repPath
    let pc := (doc.getObjVal? "productionCounts").toOption.getD Json.null
    let shardProd := sumPhase pc "initial"
    prodTotal := prodTotal + shardProd
    let outcomes := match doc.getObjVal? "inputs" with
      | .ok (.arr xs) => xs.filter fun (o : Json) => (o.getObjVal? "key").toOption == some keyJ
      | _ => #[]
    if outcomes.isEmpty then continue
    owners := owners.push t.id
    let fail (msg : String) : IO Unit :=
      throw (IO.userError s!"full plan check failed: independent batch input {label} in '{t.id}': {msg}")
    if outcomes.size != 1 then fail s!"{outcomes.size} outcomes"
    let o := outcomes[0]!
    match o.getObjVal? "original" with
    | .ok (.obj _) =>
      if ((o.getObjVal? "original" >>= (·.getObjVal? "reason")).toOption.getD Json.null) != Json.null then
        fail "strict entry failed"
      if (o.getObjVal? "original" >>= (·.getObjVal? "result")).toOption != some (Json.mkObj [("ok", Json.bool true)]) then
        fail "strict entry did not accept"
    | _ => fail "strict entry did not run"
    let batch := (o.getObjVal? "batch").toOption.getD Json.null
    if batch == Json.null then fail "batch cycle did not run"
    if ((batch.getObjVal? "reason").toOption.getD Json.null) != Json.null then fail "batch cycle failed"
    if (batch.getObjValAs? Nat "reused").toOption != some 0 then fail "batch cycle reused round-0 certificates"
    if ((batch.getObjValAs? Nat "additionalQueries").toOption.getD 0) == 0 then fail "batch cycle sent no additional queries"
    let runs := match doc.getObjVal? "proofRuns" with
      | .ok (.arr rs) => rs.filter fun (r : Json) => (r.getObjVal? "key").toOption == some keyJ
      | _ => #[]
    let isOriginal (r : Json) : Bool := (r.getObjVal? "entry").toOption == some originalProofEntry
    let origExt := runs.any fun r => isOriginal r && hasAnsweredExternalRound r
    let batchExt := runs.any fun r => !isOriginal r && hasAnsweredExternalRound r
    if !(origExt && batchExt) then
      fail s!"nonempty proof exchange is required in both entries (original={origExt}, batch={batchExt})"
    if shardProd == 0 then fail "production entry recorded no input in this shard"
  if owners.size != 1 then
    throw (IO.userError s!"full plan check failed: independent batch input {label} must be checked by exactly one surface-all task (found {owners})")
  if prodTotal == 0 then
    throw (IO.userError "full plan check failed: production entry recorded no input")

/--
Finalize a plan against its CAS store without copying gigabytes of duplicate artifacts.
Every planned task must exist as a verified passing entry in CAS, and its session (the latest
one of the plan, or the one `sessionId?` names) must not record it as not passed.
`isFinal`: enforces `profile == "full"`, full plan re-derivation against current repos+bundle (when `roots?` is provided),
zero mismatches, zero P1 violations, zero `notReached`, and complete task coverage.
`isFresh`: additionally requires that no task was served from an earlier cache entry.
-/
def finalizeRun (plan : ExecutionPlan) (store : System.FilePath) (outDir : System.FilePath)
    (isFinal : Bool := false) (isFresh : Bool := false)
    (runRefs? : Option (Array RunTaskRef) := none)
    (roots? : Option RepoRoots := none)
    (sessionId? : Option String := none)
    (bundleOverride? : Option System.FilePath := none) : IO RunManifest := do
  let absStore ← toAbsPath store
  -- The store's entries are read under its `run-worker.lock`, which every writer holds, so a
  -- `--fresh` replacement of an entry never happens part way through these reads.
  withDirLock (absStore / "run-worker.lock") (Json.mkObj [("tool", toJson "finalize")]) do
    let absOut ← toAbsPath outDir
    if isFinal then
      if plan.profile != "full" then
        throw (IO.userError s!"finalize --final rejected non-full profile '{plan.profile}'")
      if plan.tasks.isEmpty then
        throw (IO.userError "finalize --final rejected empty execution plan")
      if let some roots := roots? then
        verifyPlanCompleteness roots plan absStore bundleOverride?
        checkIndependentBatchKeyClosure roots.formal
    ensureFreshDir absOut
    -- Use `plan.semanticDigest` (excludes Provenance, schemaVersion, limits, and physical paths)
    let planDigest := plan.semanticDigest
    let (effectiveRefs?, resolvedSessionId) ← match runRefs? with
      | some rs => pure (some rs, sessionId?.getD "inline-session")
      | none =>
        match ← loadRunSession absStore planDigest sessionId? with
        | some sess => pure (some sess.tasks, sess.sessionId)
        | none => pure (none, "")
    if (isFinal || isFresh) && effectiveRefs?.isNone then
      throw (IO.userError s!"finalize rejected: no per-run session found for planDigest {planDigest}; run 'formalPlan run' first")
    -- A session named with `--session` must exist, also without `--final` or `--fresh`: the
    -- manifest would otherwise record a session that no run of this plan wrote.
    if let some sid := sessionId? then
      if runRefs?.isNone && effectiveRefs?.isNone then
        throw (IO.userError s!"finalize rejected: session '{sid}' not found for planDigest {planDigest}")
    let mut refs : Array RunTaskRef := Array.mkEmpty plan.tasks.size
    let mut totals : TaskCounts := {}
    let refLookup : Std.HashMap String RunTaskRef :=
      match effectiveRefs? with
      | some rs => rs.foldl (fun acc r => acc.insert r.id r) {}
      | none => {}
    for t in plan.tasks do
      let expectedDigest := t.taskKey.digest
      if t.taskDigest != expectedDigest then
        throw (IO.userError s!"finalize rejected forged taskDigest for '{t.id}': {t.taskDigest} != {expectedDigest}")
      match ← lookupPassed absStore expectedDigest t.taskKey with
      | none =>
        throw (IO.userError s!"finalize failed: missing passing CAS entry for task '{t.id}' (digest {expectedDigest})")
      | some res =>
        if res.counts.mismatched > 0 || res.counts.p1Violations > 0 then
          throw (IO.userError s!"finalize rejected failing counts in task '{t.id}'")
        if isFinal && (!res.processGroup || !res.memoryMeasured) then
          throw (IO.userError s!"finalize --final rejected task '{t.id}': process-group isolation or RSS measurement was inactive during execution (processGroup={res.processGroup}, memoryMeasured={res.memoryMeasured})")
        if isFinal && t.memoryLimitBytes.isSome && res.peakRssBytes.isNone then
          throw (IO.userError s!"finalize --final rejected task '{t.id}': peak RSS is missing for a memory-limited stage")
        let (wasCached, inThisSession) := match refLookup[t.id]? with
          | some r => (r.cached, r.status == "passed" && r.taskDigest == expectedDigest)
          | none => (true, false)
        -- A task its session records as not passed with the planned digest is refused, with or
        -- without `--final` (a `--fresh` execution that failed, for example, leaves the earlier
        -- passing entry in the store): the manifest would record it as passed, and `verify`
        -- compares the manifest with the session. The earlier passing results are finalized by
        -- naming their session with `--session`. `--final` refuses it before its other session
        -- conditions; otherwise it is refused after the `--fresh` condition, which a task recorded
        -- as not passed never meets either.
        let sessionRejection? : Option String := match refLookup[t.id]? with
          | some r =>
            if r.status != "passed" || r.taskDigest != expectedDigest then
              some s!"finalize rejected task '{t.id}': session '{resolvedSessionId}' records it as {r.status} with digest {r.taskDigest}, not passed with {expectedDigest}"
            else none
          | none => none
        if isFinal then
          if let some msg := sessionRejection? then throw (IO.userError msg)
        -- In `--final`, EVERY non-reusable task (build stages) MUST have run fresh in THIS session
        let nonReusable := t.neverReuse || Prepare.isNonReusableStageName t.stage
        if isFinal && nonReusable && (!inThisSession || wasCached) then
          throw (IO.userError s!"finalize --final rejected non-reusable task '{t.id}' ({t.stage}): must run fresh in this session, not reused from prior run or import")
        if isFresh && (!inThisSession || wasCached) then
          throw (IO.userError s!"finalize --fresh rejected task '{t.id}': not executed fresh in this run's session")
        if let some msg := sessionRejection? then throw (IO.userError msg)
        totals := TaskCounts.add totals res.counts
        refs := refs.push {
          id := t.id
          stage := t.stage
          taskDigest := expectedDigest
          cached := wasCached
          originMachine := res.provenance.machine
          status := "passed"
          elapsedMs := res.elapsedMs
          peakRssBytes := res.peakRssBytes
          counts := res.counts
        }
    let attempts ← loadAllAttempts absStore
    let attP1 := attempts.foldl (fun acc a => acc + a.p1Violations) 0
    if isFinal && (totals.mismatched > 0 || totals.p1Violations > 0 || totals.notReached > 0) then
      throw (IO.userError "finalize --final rejected non-zero mismatches, P1 violations, or unreached tasks")
    if plan.profile == "full" then
      verifyFullPlanSurfaceInvariants plan absStore
    let manifest : RunManifest := {
      schemaVersion := 5
      sessionId := resolvedSessionId
      explicitSession := sessionId?.isSome
      profile := plan.profile
      isFinal := isFinal
      isFresh := isFresh
      planDigest := planDigest
      provenance := plan.provenance
      tasks := refs
      totals := totals
      attemptP1Violations := attP1
      attempts := attempts
      expectedDiffSha256 := plan.expectedDiffSha256
    }
    writePretty (absOut / "execution-plan.json") (toJson plan)
    writePretty (absOut / "run-manifest.json") (toJson manifest)
    IO.FS.writeFile (absOut / "results.md") (renderMarkdown manifest)
    return manifest

/--
Independent constant-memory streaming verification of a finalized run directory against `store`.
Checks semantic plan digest (independent of `Provenance`, `schemaVersion`, limits, and physical
paths), every task's `TaskKey.digest`, CAS `result.json`, every artifact's `(bytes, sha256)`,
process-group & RSS-measurement flags, `neverReuse` non-cached enforcement, aggregate counts,
and `--final` completeness (with optional `--bundle` override for cross-machine verification).
-/
def verifyRun (planPath : System.FilePath) (runDir : System.FilePath) (store : System.FilePath)
    (requireFinal : Bool := false) (requireFresh : Bool := false)
    (roots? : Option RepoRoots := none)
    (bundleOverride? : Option System.FilePath := none) : IO RunManifest := do
  let absPlan ← toAbsPath planPath
  let absRun ← toAbsPath runDir
  let absStore ← toAbsPath store
  -- As in `finalizeRun`, under the store's `run-worker.lock`.
  withDirLock (absStore / "run-worker.lock") (Json.mkObj [("tool", toJson "verify")]) do
    let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict absPlan))
    let savedPlan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict (absRun / "execution-plan.json")))
    if plan.semanticDigest != savedPlan.semanticDigest then
      throw (IO.userError "verify failed: execution-plan.json semantic digest differs from supplied --plan")
    let manifest : RunManifest ← IO.ofExcept (fromJson? (← readFileStrict (absRun / "run-manifest.json")))
    if manifest.planDigest != plan.semanticDigest then
      throw (IO.userError "verify failed: run-manifest semantic planDigest mismatch")
    if let some roots := roots? then
      if let some expProc := plan.processorSourceDigest then
        let (curProc, _) ← rustWorkspaceClosure roots.processor
        if curProc != expProc then
          throw (IO.userError s!"verify failed: processorSourceDigest mismatch (plan={expProc}, current={curProc})")
        if let some expBm := plan.bundleManifestDigest then
          let effectiveBundle : System.FilePath ← match bundleOverride? with
            | some p => toAbsPath p
            | none =>
              if plan.bundleDir.isEmpty then
                throw (IO.userError "verify failed: plan carries bundleManifestDigest but bundleDir is empty (pass --bundle <dir>)")
              toAbsPath (System.FilePath.mk plan.bundleDir)
          let (_, curBm) ← Prepare.verifyBundleManifest effectiveBundle expProc none
          if curBm != expBm then
            throw (IO.userError s!"verify failed: bundleManifestDigest mismatch (plan={expBm}, current={curBm})")
    if requireFinal then
      if !manifest.isFinal then
        throw (IO.userError "verify --final failed: run-manifest is not marked isFinal=true")
      if plan.profile != "full" || manifest.profile != "full" then
        throw (IO.userError s!"verify --final failed: expected profile='full', got plan='{plan.profile}' manifest='{manifest.profile}'")
      if let some roots := roots? then
        verifyPlanCompleteness roots plan absStore bundleOverride?
        checkIndependentBatchKeyClosure roots.formal
    if requireFresh && (manifest.tasks.any (·.cached)) then
      throw (IO.userError "verify --fresh failed: run-manifest contains cached tasks")
    -- Cross-check manifest against the recorded session file in `store` (never trust `manifest.cached` alone)
    let sessionLookup? : Option (Std.HashMap String RunTaskRef) ←
      if manifest.sessionId.isEmpty || manifest.sessionId == "inline-session" then
        if requireFinal || requireFresh then
          throw (IO.userError s!"verify failed: missing concrete sessionId in run-manifest.json ('{manifest.sessionId}')")
        else
          pure none
      else
        match ← loadRunSession absStore plan.semanticDigest (some manifest.sessionId) with
        | some sess =>
          pure (some (sess.tasks.foldl (fun acc r => acc.insert r.id r) {}))
        | none =>
          if requireFinal || requireFresh then
            throw (IO.userError s!"verify failed: recorded session '{manifest.sessionId}' not found in store for planDigest {plan.semanticDigest}")
          else
            pure none
    if manifest.tasks.size != plan.tasks.size then
      throw (IO.userError s!"verify failed: task count mismatch ({manifest.tasks.size} vs {plan.tasks.size})")
    let mut recomputed : TaskCounts := {}
    for idx in [:plan.tasks.size] do
      let pt := plan.tasks[idx]!
      let mt := manifest.tasks[idx]!
      if pt.id != mt.id || pt.stage != mt.stage then
        throw (IO.userError s!"verify failed: task ordering mismatch at {idx}: {mt.id} vs {pt.id}")
      let nonReusable := pt.neverReuse || Prepare.isNonReusableStageName pt.stage
      if requireFinal && nonReusable && mt.cached then
        throw (IO.userError s!"verify --final failed: non-reusable task '{pt.id}' ({pt.stage}) was cached instead of executed fresh")
      let expectedDigest := pt.taskKey.digest
      if pt.taskDigest != expectedDigest || mt.taskDigest != expectedDigest then
        throw (IO.userError s!"verify failed: TaskKey digest mismatch for {pt.id}")
      if let some sessMap := sessionLookup? then
        match sessMap[pt.id]? with
        | some sr =>
          if sr.status != mt.status || sr.cached != mt.cached || sr.taskDigest != expectedDigest then
            throw (IO.userError s!"verify failed: run-manifest task '{pt.id}' disagrees with session '{manifest.sessionId}' (manifest status={mt.status}/cached={mt.cached}, session status={sr.status}/cached={sr.cached})")
          if (requireFinal && nonReusable) && (sr.cached || sr.status != "passed") then
            throw (IO.userError s!"verify --final failed: non-reusable task '{pt.id}' was not executed fresh in session '{manifest.sessionId}'")
          if requireFresh && (sr.cached || sr.status != "passed") then
            throw (IO.userError s!"verify --fresh failed: task '{pt.id}' was cached or not passed in session '{manifest.sessionId}'")
        | none =>
          if (requireFinal && nonReusable) || requireFresh then
            throw (IO.userError s!"verify failed: task '{pt.id}' is absent from session '{manifest.sessionId}'")
      match ← lookupPassed absStore expectedDigest pt.taskKey with
      | none =>
        throw (IO.userError s!"verify failed: CAS entry missing or failed for {pt.id} ({expectedDigest})")
      | some res =>
        if requireFinal && (!res.processGroup || !res.memoryMeasured) then
          throw (IO.userError s!"verify --final failed: task '{pt.id}' ran without verified process-group isolation or RSS measurement (processGroup={res.processGroup}, memoryMeasured={res.memoryMeasured})")
        if requireFinal && pt.memoryLimitBytes.isSome && res.peakRssBytes.isNone then
          throw (IO.userError s!"verify --final failed: task '{pt.id}' has no peak RSS although it is memory-limited")
        if res.counts != mt.counts then
          throw (IO.userError s!"verify failed: counts mismatch for {pt.id}")
        recomputed := TaskCounts.add recomputed res.counts
    if recomputed != manifest.totals then
      throw (IO.userError "verify failed: aggregate totals mismatch")
    if requireFinal && (recomputed.mismatched > 0 || recomputed.p1Violations > 0 || recomputed.notReached > 0) then
      throw (IO.userError "verify --final failed: non-zero errors in totals")
    if plan.profile == "full" then
      verifyFullPlanSurfaceInvariants plan absStore
    return manifest

structure RunCompareSummary where
  schemaVersion : Nat := 3
  identicalByDigest : Nat := 0
  differingTasks : Array String := #[]
  onlyLeft : Array String := #[]
  onlyRight : Array String := #[]
  totalsEqual : Bool := true
  passed : Bool := true
  deriving BEq, ToJson, FromJson

/--
Fast O(1)-short-circuit comparison of two `RunManifest`s.
Tasks with matching `taskDigest` are guaranteed semantically identical and skipped immediately.
-/
def compareRuns (leftDir rightDir : System.FilePath) : IO RunCompareSummary := do
  let lm : RunManifest ← IO.ofExcept (fromJson? (← readFileStrict (leftDir / "run-manifest.json")))
  let rm : RunManifest ← IO.ofExcept (fromJson? (← readFileStrict (rightDir / "run-manifest.json")))
  let mut lMap : Std.HashMap String RunTaskRef := {}
  for t in lm.tasks do lMap := lMap.insert t.id t
  let mut rMap : Std.HashMap String RunTaskRef := {}
  for t in rm.tasks do rMap := rMap.insert t.id t
  let mut identical : Nat := 0
  let mut diffs : Array String := #[]
  let mut onlyL : Array String := #[]
  let mut onlyR : Array String := #[]
  for t in lm.tasks do
    match rMap[t.id]? with
    | none => onlyL := onlyL.push t.id
    | some rt =>
      if t.taskDigest == rt.taskDigest then
        identical := identical + 1
      else if t.counts != rt.counts || t.status != rt.status then
        diffs := diffs.push t.id
  for t in rm.tasks do
    if !lMap.contains t.id then
      onlyR := onlyR.push t.id
  let totalsEq := lm.totals == rm.totals
  let ok := diffs.isEmpty && onlyL.isEmpty && onlyR.isEmpty && totalsEq
  return {
    identicalByDigest := identical
    differingTasks := diffs
    onlyLeft := onlyL
    onlyRight := onlyR
    totalsEqual := totalsEq
    passed := ok
  }









/-- Command entry points owned by finalization: `finalize`, `verify`,
    `compare-runs`. -/
def cliMain (cmd : String) (args : List String) : IO UInt32 := do
  match cmd with
  | "finalize" => do
    let roots ← resolveRoots
    let (planExe, _) ← cliDefaultExePaths roots
    let planPath ← cliReqAbsOpt args "--plan"
    let store ← cliReqAbsOpt args "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots (some store) planExe (cliGetOpt args "--machine")
    let out ← cliReqAbsOpt args "--output"
    let isFinal := cliHasFlag args "--final"
    let isFresh := cliHasFlag args "--fresh"
    let sessId := cliGetOpt args "--session"
    let bundleOv ← cliOptAbsOpt args "--bundle"
    let roots? := if isFinal then some roots else none
    let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let m ← finalizeRun plan store out isFinal isFresh none roots? sessId bundleOv
    IO.println s!"finalized {m.tasks.size} tasks into {out} (isFinal={m.isFinal}, session={m.sessionId}, explicitSession={m.explicitSession}, attemptP1Violations={m.attemptP1Violations})"
    return 0
  | "verify" => do
    let roots ← resolveRoots
    let (planExe, _) ← cliDefaultExePaths roots
    let planPath ← cliReqAbsOpt args "--plan"
    let runDir ← cliReqAbsOpt args "--run"
    let store ← cliReqAbsOpt args "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots (some store) planExe (cliGetOpt args "--machine")
    let reqFinal := cliHasFlag args "--final"
    let reqFresh := cliHasFlag args "--fresh"
    let bundleOv ← cliOptAbsOpt args "--bundle"
    let roots? := if reqFinal then some roots else none
    let m ← verifyRun planPath runDir store reqFinal reqFresh roots? bundleOv
    IO.println s!"verified {m.tasks.size} tasks in {runDir} (isFinal={m.isFinal})"
    return 0
  | "compare-runs" => do
    let left ← cliReqAbsOpt args "--left"
    let right ← cliReqAbsOpt args "--right"
    let summary ← compareRuns left right
    if let some out ← cliOptAbsOpt args "--output" then
      writePretty out (toJson summary)
    IO.println s!"compare-runs: identicalByDigest={summary.identicalByDigest}, diffs={summary.differingTasks.size}, passed={summary.passed}"
    return if summary.passed then 0 else 1
  | _ => throw (IO.userError s!"unknown finalize command: {cmd}")

end FormalPlan.Finalize
