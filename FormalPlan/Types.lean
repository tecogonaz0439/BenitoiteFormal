/-
Core data model for the content-addressed full-comparison orchestrator (`formalPlan`).
Strictly separates semantic execution identity (`TaskKey`) from audit provenance (`Provenance`).
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalPlan.CountTypes
import FormalPlan.InputSlice

namespace FormalPlan.Types
open Lean
open FormalCore.Json.Strict

inductive MemoryClass where
  | standard
  | high
  deriving BEq, DecidableEq, Repr, Inhabited

def MemoryClass.rank : MemoryClass → Nat
  | .standard => 0
  | .high => 1

def MemoryClass.le (a b : MemoryClass) : Bool := a.rank <= b.rank

instance : ToJson MemoryClass where
  toJson
    | .standard => .str "standard"
    | .high => .str "high"

instance : FromJson MemoryClass where
  fromJson? j := do
    match ← j.getStr? with
    | "standard" => pure .standard
    | "high" => pure .high
    | s => throw s!"unknown memoryClass: {s}"

/-- Logical input content digest (independent of physical repo layout or commit ID). -/
structure InputDigest where
  logicalName : String
  bytes : Nat
  sha256 : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- Architecture-independent semantic tool identity derived from source closure + toolchain. -/
structure ToolIdentity where
  name : String
  sourceDigest : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Machine-local binding between a semantic tool (`toolName`, `sourceDigest`) and a local executable path
template (`binaryTemplate`). Stored on `PlanTask` for pre-execution build attestation, NEVER inside `TaskKey`.
-/
structure ToolBinding where
  toolName : String
  sourceDigest : String
  binaryTemplate : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Machine-local build attestation stored at `<store>/local-builds/<machine>/<toolName>.json`.
Binds a local executable's on-disk bytes to the `sourceClosureDigest` from which it was built,
so stale local binaries can never poison CAS while `TaskKey` remains architecture-independent.
-/
structure LocalBuildReceipt where
  schemaVersion : Nat := 1
  toolName : String
  sourceClosureDigest : String
  binaryPath : String
  binaryBytes : Nat
  binarySha256 : String
  builtAtMs : Nat := 0
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Machine-local Lean library/olean build receipt stored at `<store>/local-builds/<machine>/<toolName>.json`.
Binds the current `.olean` build (`lean-build`) on this machine to its exact source closure and
covered `.lean` file set so axiom audits cannot silently read stale `.olean`s even under `--part`.
-/
structure LocalClosureBuildReceipt where
  schemaVersion : Nat := 1
  toolName : String
  sourceClosureDigest : String
  coveredFiles : Array String := #[]
  builtAtMs : Nat := 0
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- Machine-local prerequisite requiring a fresh `LocalClosureBuildReceipt` before execution (NOT in `TaskKey`). -/
structure ClosureBuildReq where
  buildToolName : String
  expectedBuildDigest : String
  requiredFiles : Array String := #[]
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- Machine-local closure build produced by a library/olean build stage like `lean-build` (NOT in `TaskKey`). -/
structure ClosureBuildProd where
  buildToolName : String
  sourceDigest : String
  coveredFiles : Array String := #[]
  deriving BEq, Repr, ToJson, FromJson, Inhabited

structure ArtifactEntry where
  path : String
  bytes : Nat
  sha256 : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- Freshness key of one bundle export stage: the stage's launch
    configuration plus the semantic closures of the tools it runs. -/
structure ExportKeyEntry where
  stage : String
  key : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Manifest written by `formalPlan prepare` into `<bundleDir>/bundle-manifest.json`.
Binds exported bundle files to the exact processor workspace source closure (`processorSourceDigest`)
and one freshness key per completed export stage (`exportKeys`), without using git commit IDs or
binary hashes.
-/
structure BundleManifest where
  schemaVersion : Nat := 5
  processorSourceDigest : String
  cargoFeatures : String := "formal-exchange"
  exportTestOptLevel : String := "1"
  exports : Array String := #[]
  exportKeys : Array ExportKeyEntry := #[]
  files : Array ArtifactEntry := #[]
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- Semantic digest of a `BundleManifest` excluding `schemaVersion`. -/
def BundleManifest.semanticDigest (m : BundleManifest) : String :=
  canonicalSha256 (Json.mkObj [
    ("processorSourceDigest", toJson m.processorSourceDigest),
    ("cargoFeatures", toJson m.cargoFeatures),
    ("exportTestOptLevel", toJson m.exportTestOptLevel),
    ("exports", toJson m.exports),
    ("exportKeys", toJson m.exportKeys),
    ("files", toJson m.files)
  ])

/--
Live source-closure check attached to a `PlanTask` (NOT in `TaskKey`).
`Runner` recomputes each closure BEFORE and AFTER executing a build or live-source stage
so edits between `plan` and `run` (or during execution) can never poison build receipts or CAS.
-/
structure SourceClosureCheck where
  toolName : String
  kind : String -- "lean-mod" | "lean-file" | "rust-workspace" | "rust-check-audit" | "formal-tree"
  roots : Array String := #[]
  extraData : Array String := #[]
  expectedDigest : String
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Semantic identity of a comparison task.
Two runs with identical `TaskKey` execute the exact same pure comparison on the exact same inputs,
tools, and relevant configuration—regardless of git commit IDs, unrelated files, or host OS/arch.
-/
structure TaskKey where
  /-- Bump explicitly when the meaning of a task key changes incompatibly
      (what `tools`, `inputs`, or `config` contain), so entries stored under
      the old meaning can never be read back as new results. The semantic
      narrowing of `tools` (result-evaluating closures only, no whole-engine
      closure) raised this from 1 to 2; splitting execution into the
      key-carrying process-execution half and the key-excluded monitor,
      per-subcommand `formalSuite` roots, and the expanded-argument
      `config` raised it from 2 to 3. Carrying the parts of files a stage reads
      (`InputSlice`, entries named `<path>#slice`) in place of the whole files,
      the `surface-all` shards by input name (`{shard, shards}` items), and the
      executables' routing files (`lean-entry:` tools) raised it from 3 to 4. -/
  schemaVersion : Nat := 4
  stage : String
  itemKey : Json := Json.null
  inputs : Array InputDigest := #[]
  tools : Array ToolIdentity := #[]
  config : Json := Json.mkObj []
  deriving BEq, ToJson, FromJson, Inhabited

def TaskKey.normalize (k : TaskKey) : TaskKey :=
  { k with
    inputs := k.inputs.qsort (fun a b => a.logicalName < b.logicalName)
    tools := k.tools.qsort (fun a b => a.name < b.name) }

def TaskKey.digest (k : TaskKey) : String :=
  canonicalSha256 (toJson k.normalize)

/-- Audit provenance recorded alongside results, never mixed into `TaskKey`. -/
structure Provenance where
  formalCommit : String := ""
  processorCommit : String := ""
  formalDirty : Bool := false
  processorDirty : Bool := false
  machine : String := ""
  os : String := ""
  arch : String := ""
  leanVersion : String := ""
  rustcVersion : String := ""
  timestampMs : Nat := 0
  deriving BEq, Repr, ToJson, FromJson, Inhabited

-- `TaskCounts` and `TaskCounts.add` are defined in `FormalPlan/CountTypes.lean`.

structure TaskResult where
  taskDigest : String
  taskKey : TaskKey
  stage : String
  itemKey : Json := Json.null
  status : String -- "passed" | "failed" | "notReached"
  exitCode : Nat := 0
  elapsedMs : Nat := 0
  peakRssBytes : Option Nat := none
  memoryLimitBytes : Option Nat := none
  processGroup : Bool := false
  memoryMeasured : Bool := false
  counts : TaskCounts := {}
  artifacts : Array ArtifactEntry := #[]
  provenance : Provenance := {}
  failureReason : Option String := none
  attemptP1Violations : Nat := 0
  deriving BEq, ToJson, FromJson, Inhabited

structure AttemptRecord where
  attemptId : String
  taskDigest : String
  stage : String
  machine : String
  cause : String
  fix : String
  exitCode : Nat
  p1Violations : Nat := 0
  provenance : Provenance := {}
  deriving BEq, ToJson, FromJson, Inhabited

structure IsolatedInput where
  logicalName : String
  sourcePath : String
  /-- When set, the sandbox holds only this part of `sourcePath` (`InputSlice.writeSlice`), and
      the task key carries its digest under `InputSlice.sliceLogicalName logicalName`. -/
  slice : Option InputSlice.SliceSpec := none
  deriving BEq, Repr, ToJson, FromJson, Inhabited

structure PlanTask where
  id : String
  stage : String
  itemKey : Json := Json.null
  memoryClass : MemoryClass := .standard
  memoryLimitBytes : Option Nat := none
  timeoutSec : Nat := 600
  dependsOn : Array String := #[]
  taskKey : TaskKey
  taskDigest : String
  cmd : String
  args : Array String := #[]
  cwdRole : String := "formal" -- "formal" | "processor" | "sandbox"
  isolatedInputs : Array IsolatedInput := #[]
  /-- Machine-local executable bindings verified before running on cache miss (NOT in `TaskKey`). -/
  requiredTools : Array ToolBinding := #[]
  /-- Machine-local executable binding produced by a build stage (NOT in `TaskKey`). -/
  producesTool : Option ToolBinding := none
  /-- Machine-local `.olean` closure build produced by `lean-build` (NOT in `TaskKey`). -/
  producesClosureBuild : Option ClosureBuildProd := none
  /-- Machine-local `.olean` closure builds required before running (e.g., axiom audits require `lean-build`). -/
  requiredClosureBuilds : Array ClosureBuildReq := #[]
  /-- Live source closures verified BEFORE and AFTER execution for build/Rust/axiom stages. -/
  sourceChecks : Array SourceClosureCheck := #[]
  /-- Whether this stage is excluded from CAS reuse (machine-local build stages only). -/
  neverReuse : Bool := false
  /-- Whether to execute against an isolated processor worktree containing only the hashed Rust closure. -/
  isolateProcessorWorktree : Bool := false
  /-- Optional Cargo target subdirectory (`formal-exchange` vs `formal-cli`). -/
  cargoTargetSubdir : Option String := none
  /-- Verify Cargo test output reports `test result: ok. N passed;` with `N >= 1`. -/
  verifyCargoTests : Bool := false
  /-- Verify Lean build output reports completion with zero `sorry`/`sorryAx`. -/
  verifyLeanBuild : Bool := false
  /-- Optional upstream CAS task whose output artifact is staged into `$SANDBOX` (e.g., `check-axioms` reads `refinement-axioms`'s `audit.log`). -/
  upstreamArtifact : Option (String × String × String) := none -- (upstreamTaskDigest, artifactRelPath, sandboxLogicalName)
  /-- Multiple upstream CAS artifacts (files or directories) staged into `$SANDBOX`. -/
  upstreamArtifacts : Array (String × String × String) := #[]
  deriving BEq, ToJson, FromJson, Inhabited

structure ExecutionPlan where
  /-- Version of the plan file's layout: 8 from `surfaceShardCount` (in place of
      `surfaceShardSize`). Not part of `semanticDigest`. -/
  schemaVersion : Nat := 8
  profile : String := "full" -- "full" | "fast" | "local"
  bundleDir : String := ""
  storeDir : String := ""
  processorSourceDigest : Option String := none
  bundleManifestDigest : Option String := none
  proofConfig : Json := Json.mkObj []
  /-- The number of `surface-all` shards: each input belongs to the shard `InputSlice.bucketOf`
      gives its name, so the count stays fixed while inputs are added or removed. -/
  surfaceShardCount : Nat := 33
  tasks : Array PlanTask := #[]
  provenance : Provenance := {}
  expectedDiffSha256 : Option String := none
  deriving BEq, ToJson, FromJson, Inhabited

/--
Semantic digest of an `ExecutionPlan`: covers ONLY semantic plan identity
(`profile`, `processorSourceDigest`, `bundleManifestDigest`, `proofConfig`,
`surfaceShardCount`, `expectedDiffSha256`, and each task's `(id, stage, taskDigest)`).
Explicitly EXCLUDES `schemaVersion`, `provenance` (commit IDs, dirty flags, machine, OS, arch,
toolchain version strings, timestamp), physical directory paths (`bundleDir`, `storeDir`),
and memory/timeout limits.
-/
def ExecutionPlan.semanticDigest (p : ExecutionPlan) : String :=
  let semanticTasks := p.tasks.map fun t =>
    Json.mkObj [
      ("id", toJson t.id),
      ("stage", toJson t.stage),
      ("taskDigest", toJson t.taskDigest)
    ]
  let payload := Json.mkObj [
    ("profile", toJson p.profile),
    ("processorSourceDigest", toJson p.processorSourceDigest),
    ("bundleManifestDigest", toJson p.bundleManifestDigest),
    ("proofConfig", p.proofConfig),
    ("surfaceShardCount", toJson p.surfaceShardCount),
    ("expectedDiffSha256", toJson p.expectedDiffSha256),
    ("tasks", Json.arr semanticTasks)
  ]
  canonicalSha256 payload

structure WorkerSpec where
  name : String
  host : String -- "local" or ssh hostname (e.g. machine-a, machine-b)
  maxJobs : Nat := 1
  maxMemoryClass : MemoryClass := .standard
  formalRepo : String := ""
  processorRepo : String := ""
  cargoTargetDir : Option String := none
  deriving BEq, Repr, ToJson, FromJson, Inhabited

structure RunTaskRef where
  id : String
  stage : String
  taskDigest : String
  cached : Bool
  originMachine : String
  status : String
  elapsedMs : Nat
  peakRssBytes : Option Nat := none
  counts : TaskCounts := {}
  deriving BEq, ToJson, FromJson, Inhabited

structure RunSession where
  schemaVersion : Nat := 2
  sessionId : String := ""
  machine : String := ""
  planDigest : String
  tasks : Array RunTaskRef := #[]
  deriving BEq, ToJson, FromJson, Inhabited

structure RunManifest where
  schemaVersion : Nat := 5
  sessionId : String := ""
  explicitSession : Bool := false
  profile : String := "full"
  isFinal : Bool := false
  isFresh : Bool := false
  planDigest : String := ""
  provenance : Provenance := {}
  tasks : Array RunTaskRef := #[]
  totals : TaskCounts := {}
  attemptP1Violations : Nat := 0
  attempts : Array AttemptRecord := #[]
  expectedDiffSha256 : Option String := none
  deriving BEq, ToJson, FromJson, Inhabited

end FormalPlan.Types
