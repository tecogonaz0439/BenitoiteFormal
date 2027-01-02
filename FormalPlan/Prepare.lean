/-
Plan generation (`plan`), bundle preparation (`prepare`), bundle-to-processor closure
verification, and provenance capture.
Computes exact content-addressed `TaskKey`s from actual executable Lean `import` closures,
full Rust workspace source closures, and declared input file digests—never mixing git commit
IDs, executable byte hashes, or host arch/OS into `TaskKey`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Repo.ImportClosure
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalCore.Sys.ProcessMonitor
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Catalog
import FormalPlan.InputSlice
import FormalPlan.Checks
import FormalPlan.ResultEval
import FormalPlan.ExportRun
import FormalPlan.ToolPrecheck
import FormalPlan.CargoTestEval
import FormalPlan.LeanBuildEval
import FormalPlan.RustCheckAudit
import FormalCore.CliArgs

namespace FormalPlan.Prepare
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Repo.ImportClosure
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalCore.Sys.ProcessMonitor
open FormalPlan.Types
open FormalPlan.Catalog

private def gitRevParse (repo : System.FilePath) : IO String := do
  let r ← runSimple { cmd := "git", args := #["-C", repo.toString, "rev-parse", "HEAD"] }
  if r.exitCode == 0 then return r.stdout.trimAscii.toString else return "unknown"

private def gitIsDirty (repo : System.FilePath) : IO Bool := do
  let r ← runSimple { cmd := "git", args := #["-C", repo.toString, "status", "--porcelain"] }
  return !r.stdout.trimAscii.toString.isEmpty

/-- Capture repository/machine provenance for audit logs (explicitly excluded from `TaskKey`).
    Starts no toolchain: the Lean and rustc versions are the ones a run took
    from the toolchains it checked (`ToolPrecheck.toolVersions`), and stay
    empty when none were taken (a plan, or a run that did not check that
    toolchain). -/
def captureProvenance (roots : RepoRoots) (machineName : Option String := none)
    (versions : ToolPrecheck.ToolVersions := {}) : IO Provenance := do
  let host ← detectHost
  let os ← detectOS
  let arch ← detectArch
  let fHead ← gitRevParse roots.formal
  let pHead ← gitRevParse roots.processor
  let fDirty ← gitIsDirty roots.formal
  let pDirty ← gitIsDirty roots.processor
  let ts ← IO.monoMsNow
  return {
    formalCommit := fHead
    processorCommit := pHead
    formalDirty := fDirty
    processorDirty := pDirty
    machine := machineName.getD host
    os := os
    arch := arch
    leanVersion := versions.lean
    rustcVersion := versions.rustc
    timestampMs := ts
  }

/-- Run `lake build` in the formal tree and reject the build when it fails or when
    `verifyLeanBuildOutput` rejects its output (a `sorry` warning, including one replayed
    from a cached build log, or a missing success summary). Only the formal tree is
    resolved; the language implementation's working tree is not needed. Returns 0 on
    success and 1 on any rejection.

    The targets are the default targets with the `formalPlan` executable replaced by
    the `FormalPlan` library (the same gate function as the `lean-build` stage, which
    likewise never overwrites the running `formalPlan` binary): every default-target
    source, including the `FormalPlan` library itself, is still compiled, so a `sorry`
    there is still rejected, but the running binary is not relinked. Run `lake build`
    first when the `formalPlan` binary itself must be rebuilt. -/
def checkBuild (formalRoot : System.FilePath) : IO UInt32 := do
  let res ← runSimple { cmd := "lake", args := #["build", "Benitoite", "desugarDiff",
    "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck",
    "surfaceCheckAll", "intervalDiff", "FormalPlan", "formalSuite"], cwd := some formalRoot }
  if res.exitCode != 0 then
    (← IO.getStderr).putStrLn s!"check-build: lake build failed with exit code {res.exitCode}"
    (← IO.getStderr).putStrLn res.stderr
    (← IO.getStderr).putStrLn res.stdout
    return 1
  match LeanBuildEval.verifyLeanBuildOutput "check-build" res.stdout res.stderr with
  | .ok () =>
    IO.println "check-build: lake build passed (no 'sorry' in build output)"
    return 0
  | .error e =>
    (← IO.getStderr).putStrLn e
    return 1

/-- Collect `InputDigest` and `IsolatedInput` entries for a required logical file or directory path,
    optionally enforcing exact `(bytes, sha256)` and directory-membership equality against `bundleManifest?`.
    Fails loudly if the declared path does not exist, is a symlink, or diverges from `bundle-manifest.json`. -/
private def collectLogicalPath (base : System.FilePath) (logicalRel : String)
    (logicalPrefix : String := "")
    (manifestMap? : Option (Std.HashMap String ArtifactEntry) := none)
    (manifestPaths? : Option (Array String) := none) :
    IO (Array InputDigest × Array IsolatedInput) := do
  let full := base / logicalRel
  if !(← full.pathExists) then
    throw (IO.userError s!"declared task input missing: {logicalPrefix}{logicalRel} ({full})")
  let md ← full.symlinkMetadata
  if md.type == .symlink then
    throw (IO.userError s!"symlink rejected as task input: {full}")
  let checkAgainstManifest (relKey : String) (sz : Nat) (sha : String) : IO Unit := do
    if let some mmap := manifestMap? then
      match mmap[relKey]? with
      | none =>
        throw (IO.userError s!"bundle input '{relKey}' is not listed in bundle-manifest.json")
      | some entry =>
        if entry.bytes != sz || entry.sha256 != sha then
          throw (IO.userError s!"bundle input '{relKey}' differs from bundle-manifest.json: expected {entry.bytes}/{entry.sha256}, actual {sz}/{sha}")
  if md.type == .file then
    let (sz, sha) ← hashFile full
    checkAgainstManifest logicalRel sz sha
    let logName := s!"{logicalPrefix}{logicalRel}"
    return (#[{ logicalName := logName, bytes := sz, sha256 := sha }],
            #[{ logicalName := logName, sourcePath := full.toString }])
  else if md.type == .dir then
    let files ← walkRegularFiles full
    if files.isEmpty then
      throw (IO.userError s!"declared input directory is empty: {logicalPrefix}{logicalRel} ({full})")
    let mut digs : Array InputDigest := Array.mkEmpty files.size
    let mut iso : Array IsolatedInput := Array.mkEmpty files.size
    let mut seenDirFiles : Std.HashMap String Unit := {}
    for rel in files do
      let f := full / rel
      let relKey := s!"{logicalRel}/{rel}"
      let logName := s!"{logicalPrefix}{relKey}"
      let (sz, sha) ← hashFile f
      checkAgainstManifest relKey sz sha
      seenDirFiles := seenDirFiles.insert relKey ()
      digs := digs.push { logicalName := logName, bytes := sz, sha256 := sha }
      iso := iso.push { logicalName := logName, sourcePath := f.toString }
    if let some allManifestPaths := manifestPaths? then
      let dirPrefix := logicalRel ++ "/"
      for mp in allManifestPaths do
        if mp.startsWith dirPrefix && !seenDirFiles.contains mp then
          throw (IO.userError s!"bundle directory '{logicalRel}' is missing manifest-listed file '{mp}'")
    return (digs, iso)
  else
    throw (IO.userError s!"unsupported filesystem entry type for task input: {full}")

/-- List all shared-copy files from processor `crates/benitoite-cli/formal-shared/manifest.json`. -/
private def listSharedCopyInputs (roots : RepoRoots) : IO (Array (String × String)) := do
  let manifestPath := roots.processor / "crates" / "benitoite-cli" / "formal-shared" / "manifest.json"
  if !(← manifestPath.pathExists) then
    throw (IO.userError s!"shared manifest not found: {manifestPath}")
  let j ← readFileStrict manifestPath
  let files ← IO.ofExcept (reqArr j "files" "formal-shared/manifest.json")
  if files.isEmpty then
    throw (IO.userError s!"shared manifest has 0 entries: {manifestPath}")
  let mut out : Array (String × String) := #[]
  for row in files do
    let fRel ← IO.ofExcept (reqStr row "formal" "shared entry")
    let pRel ← IO.ofExcept (reqStr row "processor" "shared entry")
    out := out.push (fRel, pRel)
  return out

/--
External runtime memory/timeout limits loaded from `FormalPlan/limits.json`.
Intentionally OUTSIDE Lean source closures and OUTSIDE `TaskKey` / `ExecutionPlan.semanticDigest`
so tuning limits never invalidates any cached comparison task.
-/
structure StageLimitOverride where
  memoryRole : Option String := none
  memoryLimitBytes : Option Nat := none
  timeoutSec : Option Nat := none
  deriving BEq, Repr, Inhabited

structure LimitsConfig where
  memoryRoles : Std.HashMap String (Option Nat) := {}
  defaultTimeoutSec : Nat := 600
  perCaseTimeoutSec : Nat := 60
  stageOverrides : Std.HashMap String StageLimitOverride := {}
  deriving Inhabited

def defaultLimitsConfig : LimitsConfig :=
  let roles : Std.HashMap String (Option Nat) :=
    ({} : Std.HashMap String (Option Nat))
      |>.insert "none" none
      |>.insert "answerer" (some (2 * 1024 * 1024 * 1024))
      |>.insert "lean" (some (8 * 1024 * 1024 * 1024))
      |>.insert "suite" (some (10 * 1024 * 1024 * 1024))
  { memoryRoles := roles, defaultTimeoutSec := 600, perCaseTimeoutSec := 60, stageOverrides := {} }

def loadLimitsConfig (formalRoot : System.FilePath) : IO LimitsConfig := do
  let p := formalRoot / "FormalPlan" / "limits.json"
  if !(← p.pathExists) then
    throw (IO.userError s!"required limits configuration not found: {p}")
  let j ← readFileStrict p
  let mut roles : Std.HashMap String (Option Nat) := {}
  match j.getObjVal? "memoryRoles" with
  | .ok (.obj kvs) =>
    for (k, v) in kvs.toArray do
      match v with
      | .null => roles := roles.insert k none
      | _ =>
        let n ← IO.ofExcept v.getNat?
        roles := roles.insert k (some n)
  | _ =>
    throw (IO.userError s!"{p}: missing or invalid 'memoryRoles' object")
  if roles.isEmpty then
    throw (IO.userError s!"{p}: 'memoryRoles' must not be empty")
  let defTimeout ← match j.getObjValAs? Nat "defaultTimeoutSec" with
    | .ok n =>
      if n == 0 then throw (IO.userError s!"{p}: 'defaultTimeoutSec' must be >= 1")
      pure n
    | .error e => throw (IO.userError s!"{p}: missing or invalid 'defaultTimeoutSec': {e}")
  let perCaseTimeout ← match j.getObjValAs? Nat "perCaseTimeoutSec" with
    | .ok n =>
      if n == 0 then throw (IO.userError s!"{p}: 'perCaseTimeoutSec' must be >= 1")
      pure n
    | .error e => throw (IO.userError s!"{p}: missing or invalid 'perCaseTimeoutSec': {e}")
  let mut overrides : Std.HashMap String StageLimitOverride := {}
  match j.getObjVal? "stageOverrides" with
  | .ok (.obj ovs) =>
    for (st, ov) in ovs.toArray do
      if !Catalog.allKnownStageNames.contains st then
        throw (IO.userError s!"{p}: unknown stage name '{st}' in stageOverrides")
      let mr ← match ov.getObjVal? "memoryRole" with
        | .ok v =>
          let r ← IO.ofExcept v.getStr?
          if !roles.contains r then
            throw (IO.userError s!"{p}: stage '{st}' references unknown memoryRole '{r}'")
          pure (some r)
        | .error _ => pure none
      let mb ← match ov.getObjVal? "memoryLimitBytes" with
        | .ok v => pure (some (← IO.ofExcept v.getNat?))
        | .error _ => pure none
      let ts ← match ov.getObjVal? "timeoutSec" with
        | .ok v =>
          let n ← IO.ofExcept v.getNat?
          if n == 0 then throw (IO.userError s!"{p}: stage '{st}' has timeoutSec=0")
          pure (some n)
        | .error _ => pure none
      if mr.isNone && mb.isNone then
        throw (IO.userError s!"{p}: stage '{st}' must specify 'memoryRole' or 'memoryLimitBytes'")
      overrides := overrides.insert st { memoryRole := mr, memoryLimitBytes := mb, timeoutSec := ts }
  | _ =>
    throw (IO.userError s!"{p}: missing or invalid 'stageOverrides' object")
  return {
    memoryRoles := roles
    defaultTimeoutSec := defTimeout
    perCaseTimeoutSec := perCaseTimeout
    stageOverrides := overrides
  }

def resolveStageLimits (cfg : LimitsConfig) (stageName : String) : Except String (Option Nat × Nat) := do
  let ov ← match cfg.stageOverrides[stageName]? with
    | some o => pure o
    | none => throw s!"stage '{stageName}' is missing from FormalPlan/limits.json stageOverrides"
  let mem ← match ov.memoryLimitBytes with
    | some b => pure (some b)
    | none =>
      match ov.memoryRole with
      | none => throw s!"stage '{stageName}' has neither memoryLimitBytes nor memoryRole in limits.json"
      | some role =>
        match cfg.memoryRoles[role]? with
        | some m => pure m
        | none => throw s!"stage '{stageName}' references unknown memoryRole '{role}'"
  let tout := ov.timeoutSec.getD cfg.defaultTimeoutSec
  return (mem, tout)

/-- Explicit list of all build stages (never reused; always built and attested locally). -/
def buildStageNames : List String := [
  "lean-build", "build-formalSuite", "build-coverageDiff", "build-desugarDiff",
  "build-builtinCheck", "build-coverageProgramDiff", "build-surfaceCheck",
  "build-surfaceCheckAll", "build-intervalDiff", "proof-rust-build", "bundle-solver-build", "build-cli"
]

/--
CLI, responder, whole-bundle reader, named-input, `batch-profile-*`, interval, and range
stages. These stages are CAS-reusable when their input, Rust closure, Lean closure, and
launch config match, and are re-verified fresh under `--fresh` for final acceptance.
-/
def cliAndBundleReusableStages : List String := [
  "proof-recheck", "record-projection", "surface-all", "entry-acceptance",
  "p1-scope", "named-final",
  "batch-profile-b3", "batch-profile-blocks", "batch-profile-g2", "batch-profile-g3",
  "batch-profile-k3", "batch-profile-k4", "batch-profile-m1", "batch-profile-t3",
  "named-input-named-types", "named-input-named-declarations", "named-input-named-calls",
  "named-input-named-static-calls", "named-input-named-positional-holes",
  "named-input-named-annotation-only", "named-input-independent-program",
  "named-input-extensible-package", "named-input-generated-record-property",
  "named-input-checked-index-replay",
  "range-sources", "range-budget", "range-known-differences",
  "interval-collect", "interval", "interval-manifest", "interval-vm",
  "list-value-length"
]

/-- Stage-name policy check used consistently by `Prepare`, `Queue.importStore`, and `Finalize`:
    only machine-local build stages are excluded from CAS reuse. -/
def isNonReusableStageName (name : String) : Bool :=
  buildStageNames.contains name

/--
Non-reusable stage policy:
- Build stages (`category == "build"`): NEVER reused (always built and attested locally).
- All non-build stages (pure comparisons, Rust checks, CLI/responder/bundle/interval/range stages):
  CAS-reusable when their content-addressed `TaskKey` matches, and forced fresh under `--fresh`.
-/
def isNonReusableStage (spec : StageSpec) : Bool :=
  spec.category == "build" || buildStageNames.contains spec.name

/-- Compute the content-addressed `PlanTask` for a single `StageSpec`. -/
def materializeStage (roots : RepoRoots) (bundleDir : Option System.FilePath)
    (spec : StageSpec) (proofCfg : ProofConfig)
    (cachedRustDigest? : Option String := none)
    (bundleManifest? : Option BundleManifest := none)
    (limitsCfg? : Option LimitsConfig := none)
    (cachedLeanBuild? : Option (String × Array String) := none)
    (upstreamDigests : Std.HashMap String String := {})
    (leanCache? : Option (IO.Ref (Std.HashMap String (String × Array FileFingerprint))) := none)
    (upstreamShards : Std.HashMap String (Array (String × String)) := {}) : IO PlanTask := do
  let cachedLeanClosure (mods extra : List String) : IO (String × Array FileFingerprint) := do
    let cacheKey := String.intercalate "," mods ++ "|" ++ String.intercalate "," extra
    if let some ref := leanCache? then
      let m ← ref.get
      if let some d := m[cacheKey]? then
        return d
    let df ← leanSourceClosure roots.formal mods extra
    if let some ref := leanCache? then
      ref.modify (·.insert cacheKey df)
    return df
  let limitsCfg ← match limitsCfg? with
    | some c => pure c
    | none => loadLimitsConfig roots.formal
  let (memLimit, timeoutSec) ← IO.ofExcept (resolveStageLimits limitsCfg spec.name)
  let mut inputs : Array InputDigest := #[]
  let mut isoInputs : Array IsolatedInput := #[]
  let mut seenLogical : Std.HashMap String Unit := {}
  let addCollected (d : Array InputDigest) (iso : Array IsolatedInput)
      (inputs : Array InputDigest) (isoInputs : Array IsolatedInput)
      (seen : Std.HashMap String Unit) :
      (Array InputDigest × Array IsolatedInput × Std.HashMap String Unit) := Id.run do
    let mut ins := inputs
    let mut isos := isoInputs
    let mut s := seen
    for i in [:d.size] do
      let dig := d[i]!
      if !s.contains dig.logicalName then
        s := s.insert dig.logicalName ()
        ins := ins.push dig
        isos := isos.push iso[i]!
    return (ins, isos, s)
  -- 1. Formal fixture inputs
  for rel in spec.formalInputs do
    let (d, iso) ← collectLogicalPath roots.formal rel
    let (ins', isos', s') := addCollected d iso inputs isoInputs seenLogical
    inputs := ins'; isoInputs := isos'; seenLogical := s'
  -- 2. Processor fixture inputs
  for rel in spec.processorInputs do
    let (d, iso) ← collectLogicalPath roots.processor rel "processor/"
    let (ins', isos', s') := addCollected d iso inputs isoInputs seenLogical
    inputs := ins'; isoInputs := isos'; seenLogical := s'
  -- 3. Dynamic evidence inputs (all evidence files referenced by formal-surface-expectations.json
  --    plus dynamic `noMainFile` directory state so adding/removing `main.bnt` invalidates the key)
  let mut noMainSnapshot? : Option Json := none
  if spec.dynamicEvidenceInputs then
    let refs ← FormalPlan.Checks.listEvidenceRefs roots
    for (repo, rel) in refs do
      let base := if repo == "formal" then roots.formal else roots.processor
      let (d, iso) ← collectLogicalPath base rel s!"evidence/{repo}/"
      let (ins', isos', s') := addCollected d iso inputs isoInputs seenLogical
      inputs := ins'; isoInputs := isos'; seenLogical := s'
    noMainSnapshot? := some (← FormalPlan.Checks.snapshotNoMainFileDirs roots)
  -- 4. Dynamic shared-copy inputs
  if spec.dynamicSharedInputs then
    let pairs ← listSharedCopyInputs roots
    for (fRel, pRel) in pairs do
      let (df, isof) ← collectLogicalPath roots.formal fRel "shared/formal/"
      let (ins1, isos1, s1) := addCollected df isof inputs isoInputs seenLogical
      let (dp, isop) ← collectLogicalPath roots.processor pRel "shared/processor/"
      let (ins2, isos2, s2) := addCollected dp isop ins1 isos1 s1
      inputs := ins2; isoInputs := isos2; seenLogical := s2
  -- 5. Bundle inputs (required if spec declares any; verified against bundle-manifest.json)
  if !spec.bundleInputs.isEmpty then
    match bundleDir with
    | none =>
      throw (IO.userError s!"stage '{spec.name}' requires --bundle for inputs: {spec.bundleInputs}")
    | some bDir =>
      let (mmap?, mpaths?) := match bundleManifest? with
        | some man =>
          let m := man.files.foldl (fun acc e => acc.insert e.path e) ({} : Std.HashMap String ArtifactEntry)
          (some m, some (man.files.map (·.path)))
        | none => (none, none)
      for rel in spec.bundleInputs do
        let (d, iso) ← collectLogicalPath bDir rel "" mmap? mpaths?
        let (ins', isos', s') := addCollected d iso inputs isoInputs seenLogical
        inputs := ins'; isoInputs := isos'; seenLogical := s'
  -- 5b. Parts of declared files: the key carries the digest of the part the stage reads, and
  --     the sandbox holds only that part (`InputSlice`).
  for (rel, sliceSpec) in spec.slicedInputs do
    match isoInputs.findIdx? (·.logicalName == rel) with
    | none =>
      throw (IO.userError s!"stage '{spec.name}': sliced input '{rel}' is not a declared single-file input")
    | some i =>
      let iso := isoInputs[i]!
      let (sz, sha) ← InputSlice.sliceDigest (System.FilePath.mk iso.sourcePath) sliceSpec
      inputs := inputs.set! i { logicalName := InputSlice.sliceLogicalName rel, bytes := sz, sha256 := sha }
      isoInputs := isoInputs.set! i { iso with slice := some sliceSpec }
  -- 6. Tool identities. Task keys carry only semantic closures: the
  -- result-evaluating modules (always), the output-verification modules
  -- (only for stages that run that verification), and each declared Lean
  -- executable's semantic root (see `LeanBinRef`). Machine-local freshness
  -- (`requiredTools`, `producesTool`, `sourceChecks`) keeps using full
  -- closures and is never part of the key. The whole-engine closure and
  -- `FormalPlan.Catalog` itself are deliberately absent: planning and
  -- monitoring code decides no stage result, and a stage's own settings
  -- already enter its key through `TaskKey.config`.
  let mut tools : Array ToolIdentity := #[]
  let mut requiredTools : Array ToolBinding := #[]
  let mut producesTool : Option ToolBinding := none
  let mut producesClosureBuild : Option ClosureBuildProd := none
  let mut requiredClosureBuilds : Array ClosureBuildReq := #[]
  let mut sourceChecks : Array SourceClosureCheck := #[]
  let mut seenTools : Std.HashMap String Unit := {}
  -- Tool identities by name: two distinct bins sharing one tool name must
  -- never silently collapse into a single key entry (exact duplicates of
  -- the same bin reference remain a harmless no-op dedup).
  let mut seenLeanBinRefs : Std.HashMap String String := {}
  let mut seenRustBinRefs : Std.HashMap String String := {}
  let checkLeanBinName (seen : Std.HashMap String String) (bin : LeanBinRef) :
      IO (Std.HashMap String String) := do
    let tName := s!"lean:{bin.toolName}"
    let ident := s!"{repr bin}"
    match seen[tName]? with
    | some prev =>
      if prev != ident then
        throw (IO.userError s!"stage '{spec.name}': duplicate Lean tool name '{tName}' with different bin references")
      pure seen
    | none => pure (seen.insert tName ident)
  let checkRustBinName (seen : Std.HashMap String String) (rbin : RustBinRef) :
      IO (Std.HashMap String String) := do
    let tName := s!"rust:{rbin.toolName}"
    let ident := s!"{repr rbin}"
    match seen[tName]? with
    | some prev =>
      if prev != ident then
        throw (IO.userError s!"stage '{spec.name}': duplicate Rust tool name '{tName}' with different bin references")
      pure seen
    | none => pure (seen.insert tName ident)
  -- Add a semantic tool whose root modules exist under this formal root.
  -- Synthetic roots in unit tests may not contain the real tool modules
  -- and are skipped silently; on the real root (where `FormalPlan/Main.lean`
  -- exists) a missing root module is an error, never a silent key hole.
  let isRealFormalRoot ← (roots.formal / "FormalPlan" / "Main.lean").pathExists
  let addSemanticTool (tName : String) (rootMods : List String)
      (tools : Array ToolIdentity) (seen : Std.HashMap String Unit) :
      IO (Array ToolIdentity × Std.HashMap String Unit) := do
    if !seen.contains tName then
      let present ← rootMods.mapM (fun m => (roots.formal / moduleToRelPath m).pathExists)
      if present.all id then
        let (_, fps) ← cachedLeanClosure rootMods []
        return (tools.push { name := tName, sourceDigest := semanticDigestOfFingerprints fps },
          seen.insert tName ())
      else if isRealFormalRoot then
        throw (IO.userError s!"semantic tool '{tName}': root module file missing under {roots.formal} ({String.intercalate ", " rootMods})")
    return (tools, seen)
  let (tools1, seen1) ← addSemanticTool "lean:result-eval" ["FormalPlan.ResultEval"] tools seenTools
  tools := tools1; seenTools := seen1
  if spec.verifyCargoTests then
    let (tools2, seen2) ← addSemanticTool "lean:cargo-test-eval" ["FormalPlan.CargoTestEval"] tools seenTools
    tools := tools2; seenTools := seen2
  if spec.verifyLeanBuild then
    let (tools3, seen3) ← addSemanticTool "lean:lean-build-eval" ["FormalPlan.LeanBuildEval"] tools seenTools
    tools := tools3; seenTools := seen3
  if !spec.rustCheckAuditTargets.isEmpty then
    let (tools4, seen4) ← addSemanticTool "lean:rust-check-audit" ["FormalPlan.RustCheckAudit"] tools seenTools
    tools := tools4; seenTools := seen4
  -- Semantic digest for a declared Lean executable: full closure only for
  -- the `policy-selftest` exception, otherwise the semantic roots'
  -- filtered closure, falling back to its own filtered closure.
  let semanticBinDigest (bin : LeanBinRef) (fullDigest : String)
      (fullFps : Array FileFingerprint) : IO String := do
    if bin.fullClosureInKey then
      pure fullDigest
    else
      match bin.semanticRootModules with
      | none => pure (semanticDigestOfFingerprints fullFps)
      | some semRoots =>
        let (_, semFps) ← cachedLeanClosure semRoots spec.extraFormalData
        pure (semanticDigestOfFingerprints semFps)
  let needRust := !spec.requiredRustBins.isEmpty || spec.producesRustBin.isSome || spec.usesRustWorkspace
  let rustDigest ← if needRust then
    match cachedRustDigest? with
    | some d => pure d
    | none =>
      let (d, _) ← rustWorkspaceClosure roots.processor
      pure d
  else pure ""
  -- The routing files of an executable whose key entry carries only a handler's closure
  -- (`LeanBinRef.entryModules`): their own bytes, so a change of which handler a subcommand
  -- reaches, or of how its arguments are passed on, changes the key. A full-closure entry
  -- already contains them. Synthetic roots without the files skip the entry, as above.
  let entryDigest? (bin : LeanBinRef) : IO (Option String) := do
    if bin.entryModules.isEmpty || bin.fullClosureInKey || bin.semanticRootModules.isNone then
      return none
    let mut parts : Array Json := #[]
    for m in bin.entryModules do
      let rel := moduleToRelPath m
      let f := roots.formal / rel
      if !(← f.pathExists) then
        if isRealFormalRoot then
          throw (IO.userError s!"entry module file missing under {roots.formal}: {rel}")
        return none
      let (sz, sha) ← hashFile f
      parts := parts.push (Json.mkObj [("path", toJson rel), ("bytes", toJson sz), ("sha256", toJson sha)])
    return some (canonicalSha256 (Json.arr parts))
  for bin in spec.requiredLeanBins do
    seenLeanBinRefs ← checkLeanBinName seenLeanBinRefs bin
    let (leanDigest, leanFps) ← cachedLeanClosure bin.rootModules spec.extraFormalData
    let tName := s!"lean:{bin.toolName}"
    if !seenTools.contains tName then
      let semDigest ← semanticBinDigest bin leanDigest leanFps
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := semDigest }
    let eName := s!"lean-entry:{bin.binaryTemplate}"
    if !seenTools.contains eName then
      if let some d ← entryDigest? bin then
        seenTools := seenTools.insert eName ()
        tools := tools.push { name := eName, sourceDigest := d }
    requiredTools := requiredTools.push {
      toolName := tName
      sourceDigest := leanDigest
      binaryTemplate := bin.binaryTemplate
    }
  if let some bin := spec.producesLeanBin then
    seenLeanBinRefs ← checkLeanBinName seenLeanBinRefs bin
    let (leanDigest, leanFps) ← cachedLeanClosure bin.rootModules spec.extraFormalData
    let tName := s!"lean:{bin.toolName}"
    if !seenTools.contains tName then
      let semDigest ← semanticBinDigest bin leanDigest leanFps
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := semDigest }
    producesTool := some {
      toolName := tName
      sourceDigest := leanDigest
      binaryTemplate := bin.binaryTemplate
    }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "lean-mod"
      roots := bin.rootModules.toArray
      extraData := spec.extraFormalData.toArray
      expectedDigest := leanDigest
    }
  if let some auditFile := spec.leanAuditFile then
    let (auditDigest, auditFps) ← leanFileClosure roots.formal [auditFile] spec.extraFormalData
    let tName := s!"lean-audit:{auditFile}"
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := semanticDigestOfFingerprints auditFps }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "lean-file"
      roots := #[auditFile]
      extraData := spec.extraFormalData.toArray
      expectedDigest := auditDigest
    }
    if spec.requiresLeanBuild then
      let (lbDig, _) ← match cachedLeanBuild? with
        | some p => pure p
        | none =>
          let (d, fps) ← leanSourceClosure roots.formal leanBuildStage.extraLeanModules leanBuildStage.extraFormalData
          pure (d, fps.map (·.relPath))
      -- Every imported `.lean` module of the audit file (excluding the standalone audit file itself) must be built by `lean-build`
      let importedLeans := (auditFps.map (·.relPath)).filter (fun r => r.endsWith ".lean" && r != auditFile)
      requiredClosureBuilds := requiredClosureBuilds.push {
        buildToolName := "lean:lean-build"
        expectedBuildDigest := lbDig
        requiredFiles := importedLeans
      }
  if !spec.extraLeanModules.isEmpty then
    let (leanDigest, extraFps) ← leanSourceClosure roots.formal spec.extraLeanModules spec.extraFormalData
    let tName := s!"lean-mod:{String.intercalate "+" spec.extraLeanModules}"
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := semanticDigestOfFingerprints extraFps }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "lean-mod"
      roots := spec.extraLeanModules.toArray
      extraData := spec.extraFormalData.toArray
      expectedDigest := leanDigest
    }
    if spec.producesLeanBuild then
      producesClosureBuild := some {
        buildToolName := "lean:lean-build"
        sourceDigest := leanDigest
        coveredFiles := extraFps.map (·.relPath)
      }
  for rbin in spec.requiredRustBins do
    seenRustBinRefs ← checkRustBinName seenRustBinRefs rbin
    let tName := s!"rust:{rbin.toolName}"
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := rustDigest }
    requiredTools := requiredTools.push {
      toolName := tName
      sourceDigest := rustDigest
      binaryTemplate := rbin.binaryTemplate
    }
  if let some rbin := spec.producesRustBin then
    seenRustBinRefs ← checkRustBinName seenRustBinRefs rbin
    let tName := s!"rust:{rbin.toolName}"
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := rustDigest }
    producesTool := some {
      toolName := tName
      sourceDigest := rustDigest
      binaryTemplate := rbin.binaryTemplate
    }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "rust-workspace"
      expectedDigest := rustDigest
    }
  if spec.usesRustWorkspace then
    let tName := "rust:workspace"
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := rustDigest }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "rust-workspace"
      expectedDigest := rustDigest
    }
  -- The whole formal tree, for a stage that reads it from the live tree (`formalTreeInKey`).
  if spec.formalTreeInKey then
    let tName := "formal-tree"
    let d ← Cas.formalTreeDigest roots.formal
    if !seenTools.contains tName then
      seenTools := seenTools.insert tName ()
      tools := tools.push { name := tName, sourceDigest := d }
    sourceChecks := sourceChecks.push {
      toolName := tName
      kind := "formal-tree"
      expectedDigest := d
    }
  -- Static runtime-read audit for Rust check stages (defense-in-depth alongside isolated worktree execution).
  -- One source check per declared root; a single root keeps the historical check name.
  let auditMany := spec.rustCheckAuditTargets.length > 1
  for (memberDir, rootFile) in spec.rustCheckAuditTargets do
    let _ ← RustCheckAudit.auditRustCheckRuntimeReads roots.processor memberDir rootFile
    sourceChecks := sourceChecks.push {
      toolName := if auditMany then s!"rust-check-audit:{spec.name}:{rootFile}" else s!"rust-check-audit:{spec.name}"
      kind := "rust-check-audit"
      roots := #[memberDir, rootFile]
      expectedDigest := "clean"
    }
  -- Resolve upstream CAS artifact dependencies (single legacy + multiple file/directory/sharded specs)
  let mut upstreamArtifact : Option (String × String × String) := none
  let mut upstreamArtifacts : Array (String × String × String) := #[]
  let mut upstreamCfg : List (String × Json) := []
  if let some (upStage, artRel, sandboxRel) := spec.upstreamArtifactSpec then
    match upstreamDigests[upStage]? with
    | none =>
      throw (IO.userError s!"stage '{spec.name}' declares upstreamArtifact from '{upStage}', which has not been planned yet")
    | some upDig =>
      upstreamArtifact := some (upDig, artRel, sandboxRel)
      upstreamCfg := upstreamCfg ++ [("upstreamArtifact", Json.mkObj [
        ("stage", toJson upStage),
        ("taskDigest", toJson upDig),
        ("artifact", toJson artRel),
        ("sandbox", toJson sandboxRel)
      ])]
  if !spec.upstreamArtifactSpecs.isEmpty then
    let mut cfgEntries : Array Json := #[]
    for (upStage, artRel, sandboxRel) in spec.upstreamArtifactSpecs do
      if (sandboxRel.splitOn "$SHARD").length > 1 then
        match upstreamShards[upStage]? with
        | none =>
          throw (IO.userError s!"stage '{spec.name}' declares sharded upstreamArtifact from '{upStage}', which has not been planned yet")
        | some shards =>
          for (tid, tdig) in shards do
            let resolvedSb := sandboxRel.replace "$SHARD" tid
            upstreamArtifacts := upstreamArtifacts.push (tdig, artRel, resolvedSb)
            cfgEntries := cfgEntries.push (Json.mkObj [
              ("stage", toJson upStage), ("taskId", toJson tid), ("taskDigest", toJson tdig),
              ("artifact", toJson artRel), ("sandbox", toJson resolvedSb)
            ])
      else
        match upstreamDigests[upStage]? with
        | none =>
          throw (IO.userError s!"stage '{spec.name}' declares upstreamArtifact from '{upStage}', which has not been planned yet")
        | some upDig =>
          upstreamArtifacts := upstreamArtifacts.push (upDig, artRel, sandboxRel)
          cfgEntries := cfgEntries.push (Json.mkObj [
            ("stage", toJson upStage), ("taskDigest", toJson upDig),
            ("artifact", toJson artRel), ("sandbox", toJson sandboxRel)
          ])
    upstreamCfg := upstreamCfg ++ [("upstreamArtifacts", Json.arr cfgEntries)]
  -- Expand dependsOn across sharded upstream stages
  let mut resolvedDeps : Array String := #[]
  for dep in spec.dependsOn do
    match upstreamShards[dep]? with
    | some shards =>
      if !shards.isEmpty then
        for (tid, _) in shards do
          resolvedDeps := resolvedDeps.push tid
      else
        resolvedDeps := resolvedDeps.push s!"{dep}-0000"
    | none =>
      resolvedDeps := resolvedDeps.push s!"{dep}-0000"
  -- Canonical launch specification + semantic proof config in `TaskKey.config`
  let isolateProc :=
    spec.category == "rust-check" ||
    spec.cwdRole == "processor" ||
    spec.requiredRustBins.any (fun r => r.toolName == "benitoite-cli" || r.toolName == "answer_proof_queries" ||
      r.toolName == "answer_standard_bundle_queries")
  -- StageSpec -> key mapping (audited): `name` -> stage; requiredLeanBins /
  -- producesLeanBin / leanAuditFile / extraLeanModules -> tools closures;
  -- requiredRustBins / producesRustBin / usesRustWorkspace -> rust tools;
  -- bundleInputs / formalInputs / processorInputs / dynamicEvidenceInputs /
  -- dynamicSharedInputs -> inputs; upstreamArtifactSpec(s) -> config
  -- upstream digests; exportEnv / cargoTargetSubdir / verifyCargoTests /
  -- verifyLeanBuild / cmdTemplate / cwdRole -> config; argsTemplate ->
  -- config `args` with passProofArgs expanded ($PER_CASE_TIMEOUT stays
  -- symbolic: per-case timeouts are limits, outside keys by design);
  -- rustCheckAuditTargets -> config `rustCheckAuditTarget`; usesProofConfig -> proofConfig in
  -- config. Deliberately outside the key: category (its effects are the
  -- isolation flag above and the sharding path in buildPlan), memoryClass
  -- and the numeric limits (resource limits live in limits.json),
  -- dependsOn (ordering only; artifact flow is keyed via upstream
  -- digests), requiresLeanBuild / producesLeanBuild (machine-local receipt
  -- bookkeeping; the closures they guard are keyed via leanAuditFile /
  -- extraLeanModules), and extraFormalData beyond the closures taking it.
  let keyArgs : Array String := (spec.argsTemplate ++
    (if spec.passProofArgs then
      ["--proof-steps", toString proofCfg.proofSteps,
       "--proof-multiplier", toString proofCfg.proofMultiplier,
       "--max-rounds", toString proofCfg.maxRounds]
    else [])).toArray
  -- No root keeps `null` and one root keeps the historical `[memberDir, rootFile]`
  -- form; two or more roots are `[[memberDir, rootFile], ...]`.
  let rustAuditCfg : Json := match spec.rustCheckAuditTargets with
    | [] => Json.null
    | [(m, r)] => Json.arr #[toJson m, toJson r]
    | targets => Json.arr (targets.map (fun (m, r) => Json.arr #[toJson m, toJson r])).toArray
  let launchCfg : List (String × Json) := [
    ("cmdTemplate", toJson spec.cmdTemplate),
    ("args", toJson keyArgs),
    ("passProofArgs", toJson spec.passProofArgs),
    ("rustCheckAuditTarget", rustAuditCfg),
    ("cwdRole", toJson spec.cwdRole),
    ("exportEnv", Json.arr (spec.exportEnv.map (fun (k, v) => Json.arr #[toJson k, toJson v])).toArray),
    ("cargoTargetSubdir", toJson spec.cargoTargetSubdir),
    ("verifyCargoTests", toJson spec.verifyCargoTests),
    ("verifyLeanBuild", toJson spec.verifyLeanBuild),
    ("isolateProcessorWorktree", toJson isolateProc)
  ] ++ upstreamCfg ++ (match noMainSnapshot? with | some snap => [("noMainFileDirs", snap)] | none => [])
  let cfgJson : Json := Json.mkObj (
    if spec.usesProofConfig then launchCfg ++ [("proofConfig", toJson proofCfg)] else launchCfg
  )
  let key : TaskKey := ({
    schemaVersion := 4
    stage := spec.name
    itemKey := Json.null
    inputs := inputs
    tools := tools
    config := cfgJson
  } : TaskKey).normalize
  let digest := key.digest
  let finalArgs := keyArgs.map fun a =>
    a.replace "$PER_CASE_TIMEOUT" (toString limitsCfg.perCaseTimeoutSec)
  let neverReuse := isNonReusableStage spec
  return {
    id := s!"{spec.name}-0000"
    stage := spec.name
    itemKey := Json.null
    memoryClass := spec.memoryClass
    memoryLimitBytes := memLimit
    timeoutSec := timeoutSec
    dependsOn := resolvedDeps
    taskKey := key
    taskDigest := digest
    cmd := spec.cmdTemplate
    args := finalArgs
    cwdRole := spec.cwdRole
    isolatedInputs := isoInputs
    requiredTools := requiredTools
    producesTool := producesTool
    producesClosureBuild := producesClosureBuild
    requiredClosureBuilds := requiredClosureBuilds
    sourceChecks := sourceChecks
    neverReuse := neverReuse
    isolateProcessorWorktree := isolateProc
    cargoTargetSubdir := spec.cargoTargetSubdir
    verifyCargoTests := spec.verifyCargoTests
    verifyLeanBuild := spec.verifyLeanBuild
    upstreamArtifact := upstreamArtifact
    upstreamArtifacts := upstreamArtifacts
  }

/-- The bundle files a `surface-all` shard reads in part, with the header fields the shard
    replaces before reading (the corpus's whole-corpus `annotations` totals: each input is run
    with its own totals, `SurfacePart.singleItemAnnotations`). -/
def surfaceBundleSlices : Array (String × Array String) := #[
  ("desugar/named-programs-corpus.json", #["annotations"]),
  ("desugar/named-programs-builtins.json", #[]),
  ("desugar/named-programs-stdlib.json", #[])
]

/--
Shard `surface-all` by input name: input `(group, name)` belongs to shard
`InputSlice.bucketOf group name shardCount`, so adding, removing, or changing one input changes
only the key of the shard it belongs to, and the shard of every other input stays the same.

Each shard's key and sandbox carry, instead of the whole files, the part the shard reads:
- of the three bundle files, the rows of the shard's inputs and the header fields
  (`SliceSpec.bundleBucket`);
- of the expectations table, every row whose `(group, input)` falls in the shard, also when
  there are none (`SliceSpec.expectationBucket`), so adding a row for an input of the shard
  changes that shard's key.
Shards with no corpus input are not planned. The whole-file checks (the order, count, and
headers of the three files; the shape and duplicates of the whole table; that no expectation
row names an input outside the corpus) run in `named-final`, whose key carries the whole files.
-/
def shardSurfaceAll (roots : RepoRoots) (bundleDir : System.FilePath)
    (spec : StageSpec) (proofCfg : ProofConfig) (shardCount : Nat := 33)
    (cachedRustDigest? : Option String := none)
    (bundleManifest? : Option BundleManifest := none)
    (limitsCfg? : Option LimitsConfig := none)
    (leanCache? : Option (IO.Ref (Std.HashMap String (String × Array FileFingerprint))) := none) :
    IO (Array PlanTask) := do
  let count := max 1 shardCount
  let baseTask ← materializeStage roots (some bundleDir) spec proofCfg cachedRustDigest? bundleManifest? limitsCfg? none {} leanCache?
  let expRel := Catalog.expectationsPath
  let some expIso := baseTask.isolatedInputs.find? (·.logicalName == expRel)
    | throw (IO.userError s!"surface-all: '{expRel}' is not a declared input")
  let expRows ← match ← readFileStrict (System.FilePath.mk expIso.sourcePath) with
    | .arr xs => pure xs
    | _ => throw (IO.userError s!"surface-all: {expRel} must be a JSON array")
  -- Per bundle file: (logical name, blank fields, per-bucket (bytes, sha, rows)).
  let mut bundleDigests : Array (String × Array String × Array (Nat × String × Nat)) := #[]
  for (rel, blank) in surfaceBundleSlices do
    let some iso := baseTask.isolatedInputs.find? (·.logicalName == rel)
      | throw (IO.userError s!"surface-all: '{rel}' is not a declared input")
    let ds ← InputSlice.bundleBucketDigests (System.FilePath.mk iso.sourcePath) count blank
    bundleDigests := bundleDigests.push (rel, blank, ds)
  let corpusBuckets := (bundleDigests[0]!).2.2
  if corpusBuckets.all (·.2.2 == 0) then
    throw (IO.userError s!"surface-all corpus has 0 inputs: {bundleDir / "desugar" / "named-programs-corpus.json"}")
  let slicedNames : Array String := #[expRel] ++ surfaceBundleSlices.map (·.1)
  let otherInputs := baseTask.taskKey.inputs.filter fun d => !slicedNames.contains d.logicalName
  let mut tasks : Array PlanTask := #[]
  for b in [:count] do
    if corpusBuckets[b]!.2.2 == 0 then continue
    let expSpec := InputSlice.SliceSpec.expectationBucket b count
    let expBytes ← IO.ofExcept ((InputSlice.renderFromDocument (Json.arr expRows) expSpec).mapError IO.userError)
    let mut sliceInputs : Array InputDigest := #[{
      logicalName := InputSlice.sliceLogicalName expRel, bytes := expBytes.size, sha256 := hashBytes expBytes }]
    let mut specs : Array (String × InputSlice.SliceSpec) := #[(expRel, expSpec)]
    for (rel, blank, ds) in bundleDigests do
      let (sz, sha, _) := ds[b]!
      sliceInputs := sliceInputs.push { logicalName := InputSlice.sliceLogicalName rel, bytes := sz, sha256 := sha }
      specs := specs.push (rel, .bundleBucket b count blank)
    let isos := baseTask.isolatedInputs.map fun iso =>
      match specs.find? (·.1 == iso.logicalName) with
      | some (_, s) => { iso with slice := some s }
      | none => iso
    let itemKey := Json.mkObj [("shard", toJson b), ("shards", toJson count)]
    let key : TaskKey := ({
      schemaVersion := 4
      stage := spec.name
      itemKey := itemKey
      inputs := otherInputs ++ sliceInputs
      tools := baseTask.taskKey.tools
      config := baseTask.taskKey.config
    } : TaskKey).normalize
    let shardId := s!"{spec.name}-{String.ofList (List.replicate (4 - (toString b).length) '0')}{b}"
    tasks := tasks.push {
      baseTask with
      id := shardId
      itemKey := itemKey
      taskKey := key
      taskDigest := key.digest
      isolatedInputs := isos
    }
  return tasks

/-- Shard a local per-input program stage (`desugar`, `builtins`, `coverage-program`) into
    chunks of `localShardSize` inputs so each shard stays well within the 300s task limit. -/
def shardLocalProgramStage (roots : RepoRoots) (bundleDir : System.FilePath) (spec : StageSpec)
    (proofCfg : ProofConfig) (localShardSize : Nat := 500)
    (cachedRustDigest? : Option String := none) (bundleManifest? : Option BundleManifest := none)
    (limitsCfg? : Option LimitsConfig := none)
    (leanCache? : Option (IO.Ref (Std.HashMap String (String × Array FileFingerprint))) := none) : IO (Array PlanTask) := do
  let corpusPath := bundleDir / "desugar" / "named-programs-corpus.json"
  let totalRef ← IO.mkRef (0 : Nat)
  let _ ← streamArrayFile corpusPath "inputs" fun _ _ _ => totalRef.modify (· + 1)
  let totalInputs ← totalRef.get
  if totalInputs == 0 then
    throw (IO.userError s!"{spec.name}: corpus has 0 inputs: {corpusPath}")
  let baseTask ← materializeStage roots (some bundleDir) spec proofCfg cachedRustDigest? bundleManifest? limitsCfg? none {} leanCache?
  let step := max 1 localShardSize
  let mut tasks : Array PlanTask := #[]
  let mut shardIdx : Nat := 0
  let mut first : Nat := 0
  while first < totalInputs do
    let last := min totalInputs (first + step)
    let itemKey := Json.mkObj [("first", toJson first), ("last", toJson last)]
    let key : TaskKey := ({
      schemaVersion := 4
      stage := spec.name
      itemKey := itemKey
      inputs := baseTask.taskKey.inputs
      tools := baseTask.taskKey.tools
      config := baseTask.taskKey.config
    } : TaskKey).normalize
    let shardId := s!"{spec.name}-{String.ofList (List.replicate (4 - (toString shardIdx).length) '0')}{shardIdx}"
    let shardArgs := baseTask.args ++ #["--first", toString first, "--last", toString last]
    tasks := tasks.push {
      baseTask with
      id := shardId
      itemKey := itemKey
      taskKey := key
      taskDigest := key.digest
      args := shardArgs
    }
    shardIdx := shardIdx + 1
    first := last
  return tasks

/--
Freshness key of one bundle export stage: its launch configuration as
`prepareBundle` runs it (command/args templates with placeholders kept
symbolic, export environment, Cargo target subdir, workspace use, the
Cargo-output verification flag, working-directory role) plus the semantic
closures of the Lean tools the stage runs and of the export execution
itself (`FormalPlan.ExportRun`, whose closure carries the
process-execution half, the C capture helper, and the Cargo-test
evaluator; plus an explicit Cargo-test-evaluator entry for stages that
verify Cargo tests). Editing the monitor, the store, the plan builder,
or another stage's catalog entry does not change an export key, so such
edits never force a bundle rebuild; editing the export stage itself, its
tool, or the code that runs and judges the export does. The processor
workspace is bound separately by `BundleManifest.processorSourceDigest`.
-/
def exportStageKey (roots : RepoRoots) (spec : StageSpec) : IO String := do
  let mut tools : Array Json := #[]
  -- The export execution and verdict code itself (`runExportStage`: the
  -- launch, the capture via the process-execution half, the Cargo-test
  -- judging, and the stage-specific result collection) decides every
  -- export stage's outcome, so its semantic closure (monitor filtered
  -- out) is part of every export key. On synthetic roots without the
  -- module file the entry is skipped, mirroring `addSemanticTool`; on
  -- the real root a missing file is an error, never a silent hole.
  let isRealFormalRoot ← (roots.formal / "FormalPlan" / "Main.lean").pathExists
  let addClosureTool (tools : Array Json) (tName : String) (rootMods : List String) :
      IO (Array Json) := do
    let present ← rootMods.mapM (fun m => (roots.formal / moduleToRelPath m).pathExists)
    if present.all id then
      let (_, fps) ← leanSourceClosure roots.formal rootMods []
      pure (tools.push (Json.mkObj [
        ("name", toJson tName),
        ("sourceDigest", toJson (semanticDigestOfFingerprints fps))]))
    else if isRealFormalRoot then
      throw (IO.userError s!"export tool '{tName}': root module file missing under {roots.formal} ({String.intercalate ", " rootMods})")
    else pure tools
  tools ← addClosureTool tools "lean:export-run" ["FormalPlan.ExportRun"]
  if spec.verifyCargoTests then
    tools ← addClosureTool tools "lean:cargo-test-eval" ["FormalPlan.CargoTestEval"]
  for bin in spec.requiredLeanBins do
    let semDigest ← match bin.semanticRootModules with
      | some semRoots =>
        let (_, fps) ← leanSourceClosure roots.formal semRoots spec.extraFormalData
        pure (semanticDigestOfFingerprints fps)
      | none =>
        let (_, fps) ← leanSourceClosure roots.formal bin.rootModules spec.extraFormalData
        pure (semanticDigestOfFingerprints fps)
    tools := tools.push (Json.mkObj [
      ("name", toJson s!"lean:{bin.toolName}"),
      ("sourceDigest", toJson semDigest)])
  pure (canonicalSha256 (Json.mkObj [
    ("stage", toJson spec.name),
    ("cmdTemplate", toJson spec.cmdTemplate),
    ("argsTemplate", toJson spec.argsTemplate),
    ("cwdRole", toJson spec.cwdRole),
    ("exportEnv", Json.arr (spec.exportEnv.map (fun (k, v) => Json.arr #[toJson k, toJson v])).toArray),
    ("cargoTargetSubdir", toJson spec.cargoTargetSubdir),
    ("verifyCargoTests", toJson spec.verifyCargoTests),
    ("usesRustWorkspace", toJson spec.usesRustWorkspace),
    ("tools", Json.arr tools)
  ]))

/-- The current freshness keys of all export stages, by stage name. -/
def currentExportKeys (roots : RepoRoots) : IO (Std.HashMap String String) := do
  let mut m : Std.HashMap String String := {}
  for spec in exportStages do
    m := m.insert spec.name (← exportStageKey roots spec)
  return m

/--
Verify `<bundleDir>/bundle-manifest.json` against the current processor
workspace source closure, the current per-export-stage freshness keys
(when supplied), and on-disk bundle files. Returns `(manifest,
canonicalManifestDigest)`.
-/
def verifyBundleManifest (bundleDir : System.FilePath) (expectedProcessorSourceDigest : String)
    (expectedExportKeys? : Option (Std.HashMap String String) := none) :
    IO (BundleManifest × String) := do
  let manifestPath := bundleDir / "bundle-manifest.json"
  if !(← manifestPath.pathExists) then
    throw (IO.userError s!"bundle-manifest.json not found in {bundleDir}; run 'formalPlan prepare' first")
  let j ← readFileStrict manifestPath
  let manifest : BundleManifest ← IO.ofExcept (fromJson? j)
  if manifest.schemaVersion != 5 then
    throw (IO.userError s!"bundle-manifest.json in {bundleDir} has schemaVersion {manifest.schemaVersion}; re-run 'formalPlan prepare'")
  if manifest.processorSourceDigest != expectedProcessorSourceDigest then
    throw (IO.userError s!"bundle '{bundleDir}' processorSourceDigest mismatch: bundle has {manifest.processorSourceDigest}, current processor workspace has {expectedProcessorSourceDigest}; re-run 'formalPlan prepare'")
  if let some expected := expectedExportKeys? then
    for e in manifest.exports do
      match manifest.exportKeys.find? (·.stage == e) with
      | none =>
        throw (IO.userError s!"bundle '{bundleDir}' has no export key for export stage '{e}'; re-run 'formalPlan prepare'")
      | some entry =>
        match expected[e]? with
        | none =>
          throw (IO.userError s!"bundle '{bundleDir}' records unknown export stage '{e}'")
        | some cur =>
          if entry.key != cur then
            throw (IO.userError s!"bundle '{bundleDir}' export stage '{e}' freshness key mismatch: bundle has '{entry.key}', current export stage has '{cur}'; re-run 'formalPlan prepare'")
    for entry in manifest.exportKeys do
      if !manifest.exports.contains entry.stage then
        throw (IO.userError s!"bundle '{bundleDir}' has an export key for stage '{entry.stage}' that is not in its exports list")
  if manifest.files.isEmpty then
    throw (IO.userError s!"bundle-manifest.json in {bundleDir} lists 0 files")
  for entry in manifest.files do
    let f := bundleDir / entry.path
    if !(← f.pathExists) then
      throw (IO.userError s!"bundle file missing: {entry.path} ({f})")
    let md ← f.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"symlink rejected inside bundle: {f}")
    let (sz, sha) ← hashFile f
    if sz != entry.bytes || sha != entry.sha256 then
      throw (IO.userError s!"bundle file tampered ({entry.path}): expected {entry.bytes}/{entry.sha256}, actual {sz}/{sha}")
  return (manifest, manifest.semanticDigest)

/-- Build an `ExecutionPlan` for `profile` ("fast", "local", or "full") and preview CAS cache hits. -/
def buildPlan (roots : RepoRoots) (profile : String) (bundleDir : Option System.FilePath)
    (storeDir : System.FilePath) (proofCfg : ProofConfig := {})
    (expectedDiffFile : Option System.FilePath := none) (surfaceShardCount : Nat := 33) :
    IO (ExecutionPlan × Nat) := do
  if profile != "fast" && profile != "local" && profile != "full" then
    throw (IO.userError s!"unknown profile '{profile}' (expected 'fast', 'local', or 'full')")
  if (profile == "full" || profile == "local") && bundleDir.isNone then
    throw (IO.userError s!"plan --profile {profile} requires --bundle <dir>")
  let absStore ← toAbsPath storeDir
  let absBundle? ← match bundleDir with
    | some p => pure (some (← toAbsPath p))
    | none => pure none
  -- A plan starts no toolchain; its provenance has no tool versions.
  let prov ← captureProvenance roots
  let limitsCfg ← loadLimitsConfig roots.formal
  let (lbDigest, lbFps) ← leanSourceClosure roots.formal leanBuildStage.extraLeanModules leanBuildStage.extraFormalData
  let cachedLeanBuild := some (lbDigest, lbFps.map (·.relPath))
  let mut procDigest? : Option String := none
  let mut bundleManifest? : Option BundleManifest := none
  let mut bundleManifestDigest? : Option String := none
  if profile == "full" || absBundle?.isSome then
    let (rDig, _) ← rustWorkspaceClosure roots.processor
    procDigest? := some rDig
    if let some bDir := absBundle? then
      let exportKeysNow ← currentExportKeys roots
      let (man, mDig) ← verifyBundleManifest bDir rDig (some exportKeysNow)
      if profile == "full" then
        let reqExports := exportStages.map (·.name)
        let missingExports := reqExports.filter (fun e => !man.exports.contains e)
        if !missingExports.isEmpty then
          throw (IO.userError s!"plan --profile full rejected incomplete bundle '{bDir}': bundle-manifest.json missing export stages {missingExports}")
      bundleManifest? := some man
      bundleManifestDigest? := some mDig
  let specs := stagesForProfile profile
  let mut tasks : Array PlanTask := Array.mkEmpty specs.length
  let mut stageDigests : Std.HashMap String String := {}
  let mut stageShards : Std.HashMap String (Array (String × String)) := {}
  let leanCache ← IO.mkRef ({} : Std.HashMap String (String × Array FileFingerprint))
  let mut cacheHits : Nat := 0
  for spec in specs do
    let generated ← if spec.name == "surface-all" then
      match absBundle? with
      | some bDir => shardSurfaceAll roots bDir spec proofCfg surfaceShardCount procDigest? bundleManifest? (some limitsCfg) (some leanCache)
      | none => throw (IO.userError "surface-all requires --bundle")
    else if spec.category == "local-compare" then
      match absBundle? with
      | some bDir => shardLocalProgramStage roots bDir spec proofCfg 250 procDigest? bundleManifest? (some limitsCfg) (some leanCache)
      | none => throw (IO.userError s!"{spec.name} requires --bundle")
    else
      pure #[← materializeStage roots absBundle? spec proofCfg procDigest? bundleManifest? (some limitsCfg) cachedLeanBuild stageDigests (some leanCache) stageShards]
    for task in generated do
      if !stageDigests.contains task.stage then
        stageDigests := stageDigests.insert task.stage task.taskDigest
      stageShards := stageShards.insert task.stage ((stageShards.getD task.stage #[]).push (task.id, task.taskDigest))
      if !task.neverReuse && task.producesTool.isNone then
        if (← Cas.lookupPassed absStore task.taskDigest task.taskKey).isSome then
          cacheHits := cacheHits + 1
      tasks := tasks.push task
  let expSha ← match expectedDiffFile with
    | some p =>
      let absP ← toAbsPath p
      if (← absP.pathExists) then
        let (_, sha) ← hashFile absP
        pure (some sha)
      else
        throw (IO.userError s!"expected-diff file not found: {absP}")
    | none => pure none
  let plan : ExecutionPlan := {
    profile := profile
    bundleDir := (absBundle?.map (·.toString)).getD ""
    storeDir := absStore.toString
    processorSourceDigest := procDigest?
    bundleManifestDigest := bundleManifestDigest?
    proofConfig := toJson proofCfg
    surfaceShardCount := surfaceShardCount
    tasks := tasks
    provenance := prov
    expectedDiffSha256 := expSha
  }
  return (plan, cacheHits)

/-- Copy ONLY the files in the computed Rust workspace source closure (`procFps`, which
    already includes all workspace members, `.cargo/**`, `tools/derive/**`, and out-of-member
    `include_str!`/`include_bytes!` targets) into `dst`, and verify that recomputing
    `rustWorkspaceClosure dst` reproduces `expectedDigest`. -/
def stageIsolatedProcessorWorktree (procRoot dst : System.FilePath)
    (expectedDigest : String) (procFps : Array FileFingerprint) : IO Unit := do
  IO.FS.createDirAll dst
  for fp in procFps do
    copyFile (procRoot / fp.relPath) (dst / fp.relPath)
  let (stagedDigest, _) ← rustWorkspaceClosure dst
  if stagedDigest != expectedDigest then
    throw (IO.userError s!"isolated processor worktree digest mismatch at {dst}: staged {stagedDigest} != expected {expectedDigest}")

/-- Materialize or reuse a content-addressed isolated processor worktree under
    `<storeDir>/isolated-proc/<digest16>` (or `<digest16>-<slot>` when `slot?` is supplied,
    isolating writable Cargo test stages from parallel read-only consumers), verifying its
    closure digest and exact file set before returning. -/
def ensureIsolatedProcessorWorktree (procRoot storeDir : System.FilePath)
    (expectedDigest : String) (procFps : Array FileFingerprint)
    (slot? : Option String := none) : IO System.FilePath := do
  let isoRoot := storeDir / "isolated-proc"
  IO.FS.createDirAll isoRoot
  let shortDig := (expectedDigest.take 16).toString
  let slotName ← match slot? with
    | some s =>
      let validSlot := !s.isEmpty && s.toList.all fun c =>
        ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'
      if !validSlot then
        throw (IO.userError s!"invalid isolated worktree slot name (must match [a-z0-9-]+): {s}")
      pure s!"{shortDig}-{s}"
    | none => pure shortDig
  let dst := isoRoot / slotName
  let marker := dst / ".closure-digest"
  let lockPath := isoRoot / s!"{slotName}.lock"
  let expectedFiles := ((procFps.map (·.relPath)).push ".closure-digest").qsort (· < ·)
  withDirLock lockPath (Json.mkObj [("digest", toJson expectedDigest)]) do
    -- The slot itself must be a directory of the checked holder: a symbolic
    -- link (also a broken one) would let Cargo run below another parent,
    -- whose `.cargo` configuration the tool check did not see.
    -- Only a missing slot is not a link; attributes that cannot be read
    -- are an error, never taken for a missing slot.
    let slotIsLink ← match ← dst.symlinkMetadata.toBaseIO with
      | .ok m => pure (m.type == .symlink)
      | .error (.noFileOrDirectory ..) => pure false
      | .error e => throw (IO.userError s!"isolated processor tree slot {dst}: its attributes cannot be read: {e}")
    if slotIsLink then
      throw (IO.userError s!"isolated processor tree slot {dst} is a symbolic link; refusing to reuse or replace it (remove it)")
    let checkedParent (d : System.FilePath) : IO System.FilePath := do
      let realHolder ← IO.FS.realPath isoRoot
      let realDst ← IO.FS.realPath d
      if realDst.parent != some realHolder then
        throw (IO.userError s!"isolated processor tree {d} resolves to {realDst}, outside the checked holder {realHolder}")
      return d
    if (← marker.pathExists) then
      let recorded := (← IO.FS.readFile marker).trimAscii.toString
      if recorded == expectedDigest then
        let reusable ← try
            let onDisk ← walkRegularFiles dst
            if onDisk == expectedFiles then
              let (curDig, _) ← rustWorkspaceClosure dst
              pure (curDig == expectedDigest)
            else pure false
          catch _ => pure false
        if reusable then
          return (← checkedParent dst)
    if let some e ← removeTreeProblem dst then
      throw (IO.userError s!"isolated processor tree slot {dst} could not be replaced: {e}")
    stageIsolatedProcessorWorktree procRoot dst expectedDigest procFps
    IO.FS.writeFile marker (expectedDigest ++ "\n")
    checkedParent dst

/-- Remove a temporary directory of `prepare`, and refuse when it remains
    (a leftover inside the bundle directory would enter the bundle). -/
private def removeScratchDir (p : System.FilePath) : IO Unit := do
  if ← entryExists p then
    let r ← IO.Process.output { cmd := "rm", args := #["-rf", p.toString] }
    if r.exitCode != 0 || (← entryExists p) then
      throw (IO.userError s!"prepare: temporary directory {p} could not be removed (rm exited {r.exitCode}): {r.stderr}")

/-- Remove every temporary directory in `dirs`, trying each even when an
    earlier one could not be removed, and refuse naming every failure. -/
private def removeScratchDirs (dirs : List System.FilePath) : IO Unit := do
  let mut errors : Array String := #[]
  for d in dirs do
    try removeScratchDir d
    catch e => errors := errors.push (toString e)
  unless errors.isEmpty do
    throw (IO.userError (String.intercalate "\n" errors.toList))

/-- Execute Rust export stages to populate a FRESH `bundleDir` with `CARGO_PROFILE_TEST_OPT_LEVEL=1`,
    binding the resulting bundle to the current processor workspace source closure and one
    freshness key per export stage. When `bundleDir` lies outside `roots.processor/target/`, requires
    `allowProcessorTargetStaging := true` and stages an isolated processor worktree inside
    `bundleDir/.prepare-worktree` (removed by `withCleanup` afterwards) so `roots.processor/target/` is never
    modified. Handles all 12 export stages including `standard-capture`, `desugar-export`
    (`formal-batch2-{op,failure,character}`), and `budget-source`. -/
def prepareBundle (roots : RepoRoots) (bundleDir : System.FilePath)
    (planExe : System.FilePath) (onlyStages : List String := [])
    (cargoTargetDir : Option System.FilePath := none)
    (allowProcessorTargetStaging : Bool := false) : IO Unit := do
  let absBundle ← toAbsPath bundleDir
  let absPlanExe ← toAbsPath planExe
  -- Always require a fresh output directory so stale files from older builds can never enter bundle-manifest.json
  ensureFreshDir absBundle
  let procTargetPrefix := (roots.processor / "target").toString ++ "/"
  let insideProcTarget := absBundle.toString.startsWith procTargetPrefix
  let stageInProc := !insideProcTarget
  if stageInProc && !allowProcessorTargetStaging then
    throw (IO.userError s!"prepare refused to stage exports outside '{roots.processor}/target/' for output '{absBundle}': pass --allow-processor-target-staging to stage in an isolated processor worktree")
  -- Validate stages & compute closures BEFORE creating temporary staging directory
  let targets := if onlyStages.isEmpty then exportStages else exportStages.filter (fun s => onlyStages.contains s.name)
  if targets.isEmpty then
    throw (IO.userError s!"no export stages matched: {onlyStages}")
  let limitsCfg ← loadLimitsConfig roots.formal
  let (procSourceDigest, procFps) ← rustWorkspaceClosure roots.processor
  let exportKeysBefore : Array ExportKeyEntry ←
    targets.toArray.mapM (fun spec => do
      pure ({ stage := spec.name, key := (← exportStageKey roots spec) } : ExportKeyEntry))
  let envCargoTarget ← IO.getEnv "CARGO_TARGET_DIR"
  let cargoBase : System.FilePath ←
    match cargoTargetDir, envCargoTarget with
    | some p, _ => toAbsPath p
    | none, some s =>
      if !s.isEmpty then toAbsPath (System.FilePath.mk s)
      else throw (IO.userError "prepare requires --cargo-target <dir> or CARGO_TARGET_DIR outside the processor repository")
    | none, none =>
      if insideProcTarget then pure (roots.processor / "target" / "formal-exchange")
      else throw (IO.userError "prepare requires --cargo-target <dir> or CARGO_TARGET_DIR outside the processor repository (refusing to write into <processor>/target)")
  let procPrefix := roots.processor.toString ++ "/"
  if stageInProc && (cargoBase.toString == roots.processor.toString || cargoBase.toString.startsWith procPrefix) then
    throw (IO.userError s!"prepare refused to write Cargo target inside processor repository '{roots.processor}': got '{cargoBase}'")
  let needsCargo := targets.any (·.usesRustWorkspace)
  let tmpProc : System.FilePath := absBundle / ".prepare-worktree"
  let effectiveProc : System.FilePath := if stageInProc && needsCargo then tmpProc else roots.processor
  let exportRoot : System.FilePath :=
    if !stageInProc then absBundle
    else if needsCargo then tmpProc / "target" / "formal-export"
    else absBundle / ".prepare-stage"
  -- Each export process gets its own temporary directory and empty home
  -- under `envRoot`, outside `exportRoot` and removed before the bundle
  -- is hashed, so nothing written there enters the bundle.
  let envRoot : System.FilePath ←
    if stageInProc then pure (absBundle / ".prepare-env")
    else
      let nonce ← IO.monoNanosNow
      pure ((absBundle.parent.getD absBundle) / s!".{absBundle.fileName.getD "bundle"}-prepare-env-{nonce}")
  -- The temporary directories are removed whether the exports succeed or
  -- fail; a failure to remove them fails `prepare`, after the exports' own
  -- failure (if any), which is kept.
  -- (`withCleanup` takes a removal that throws as a failed cleanup.)
  let completedExports : Array String ← withCleanup (cleanup := do
      removeScratchDirs (envRoot ::
        (if stageInProc then tmpProc :: (if !needsCargo then [exportRoot] else []) else []))
      pure none) do
    let mut completedExports : Array String := #[]
    -- Refuse before the first export when a toolchain or dependency would
    -- be fetched, or Cargo configuration outside the keys exists.
    -- Cargo runs in the processor tree, or in `.prepare-worktree`, whose
    -- holder is the bundle directory. The exports start the checked Rust
    -- toolchain. No export starts `lake` (they are Cargo tests and the
    -- built `formalPlan`), so the Lean toolchain is not checked here; the
    -- self-check before `prepareBundle` checks it when it starts `lake`.
    let tools ← ToolPrecheck.run {
      processorRoot := roots.processor, formalRoot := roots.formal,
      cargoTreeRoots := [roots.processor],
      cargoTreeParents := if stageInProc && needsCargo then [absBundle] else [],
      checkRust := needsCargo, checkLean := false,
      scratch := envRoot / "precheck", parent := ← StageEnv.readParentEnv }
    if stageInProc && needsCargo then
      IO.println s!"[prepare] staging isolated processor workspace in {tmpProc} ({procFps.size} closure files)..."
      stageIsolatedProcessorWorktree roots.processor tmpProc procSourceDigest procFps
    IO.FS.createDirAll (exportRoot / "desugar" / "resource-trace")
    IO.FS.createDirAll (exportRoot / "coverage-source")
    IO.FS.createDirAll (exportRoot / "interval" / "identity")
    IO.FS.createDirAll (exportRoot / "interval" / "manifest")
    IO.FS.createDirAll (exportRoot / "interval" / "range")
    IO.FS.createDirAll (exportRoot / "interval" / "vm")
    IO.FS.createDirAll (exportRoot / "standard-bodies")
    IO.FS.createDirAll (exportRoot / "whole-budget" / "source")
    IO.FS.createDirAll (absBundle / "logs")
    for spec in targets do
      let (_, toutSec) ← IO.ofExcept (resolveStageLimits limitsCfg spec.name)
      -- The run and its verdicts live in `FormalPlan.ExportRun` so the
      -- code that decides an export's outcome is in its freshness key.
      FormalPlan.ExportRun.runExportStage roots effectiveProc exportRoot absBundle
        spec.name spec.cmdTemplate spec.cwdRole spec.argsTemplate spec.exportEnv
        spec.verifyCargoTests absPlanExe cargoBase toutSec envRoot tools
      completedExports := completedExports.push spec.name
    if stageInProc then
      FormalPlan.ExportRun.copyStagedFiles exportRoot absBundle
    pure completedExports
  -- post-export consistency check: ensure neither repo mutated during export!
  let (procSourceAfter, _) ← rustWorkspaceClosure roots.processor
  if procSourceAfter != procSourceDigest then
    throw (IO.userError s!"prepare aborted: processor workspace source closure changed during export ({procSourceDigest} -> {procSourceAfter})")
  let exportKeysAfter : Array ExportKeyEntry ←
    targets.toArray.mapM (fun spec => do
      pure ({ stage := spec.name, key := (← exportStageKey roots spec) } : ExportKeyEntry))
  if exportKeysAfter != exportKeysBefore then
    throw (IO.userError "prepare aborted: an export stage freshness key changed during export")
  -- No temporary directory of `prepare` may remain in the bundle
  -- directory when it is hashed.
  for leftover in [envRoot, tmpProc, absBundle / ".prepare-stage"] do
    if ← entryExists leftover then
      throw (IO.userError s!"prepare aborted: temporary directory {leftover} remains before the bundle is hashed")
  -- Write bundle manifest binding all non-log exported files to the
  -- processor source closure and the per-export-stage freshness keys.
  let entries ← hashTree absBundle
  let filtered := entries.filter fun (rel, _, _) =>
    !rel.startsWith "logs/" && rel != "bundle-manifest.json"
  let artifactEntries : Array ArtifactEntry := filtered.map fun (rel, sz, sha) =>
    { path := rel, bytes := sz, sha256 := sha }
  let manifest : BundleManifest := {
    schemaVersion := 5
    processorSourceDigest := procSourceDigest
    cargoFeatures := "formal-exchange"
    exportTestOptLevel := "1"
    exports := completedExports
    exportKeys := exportKeysBefore.filter (fun e => completedExports.contains e.stage)
    files := artifactEntries
  }
  writePretty (absBundle / "bundle-manifest.json") (toJson manifest)









/-- `check-build` command entry point. -/
def cliMain (cmd : String) (args : List String) : IO UInt32 := do
  match cmd with
  | "check-build" =>
    match args with
    | [] =>
      let formalRoot ← resolveFormalRoot
      checkBuild formalRoot
    | extra :: _ =>
      throw (IO.userError s!"check-build: unexpected argument '{extra}' (check-build takes no arguments)")
  | _ => throw (IO.userError s!"unknown prepare command: {cmd}")

end FormalPlan.Prepare
