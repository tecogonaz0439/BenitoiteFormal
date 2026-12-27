/-
Declarative catalog of all build, export, fast-check, and full-comparison stages.
Every stage declares ONLY the inputs, actual executable Lean import closures / full Rust
workspace source closures, semantic config slice, and memory class it actually uses—so every
comparison stage participates cleanly and cross-architecturally in CAS, while machine-local
build receipts prevent stale binaries from poisoning CAS.
-/
import Lean.Data.Json
import FormalPlan.Types
import FormalPlan.InputSlice

namespace FormalPlan.Catalog
open Lean
open FormalPlan.Types
open FormalPlan.InputSlice

/--
Default proof search parameters (only included in `TaskKey.config` of proof stages).
NOTE: Numeric memory and timeout limits are intentionally NOT stored in `Catalog.lean`;
they live in `FormalPlan/limits.json` outside the Lean import closure so adjusting limits never
invalidates any stage's `TaskKey`.
-/
structure ProofConfig where
  proofSteps : Nat := 4096
  proofMultiplier : Nat := 10
  maxRounds : Nat := 2
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/--
Lean executable dependency: `(toolName, binaryTemplate, rootModules)`, plus the
semantic roots used for the executable's entry in a task key.

`rootModules` always gives the full closure used for machine-local freshness
(`requiredTools`, build receipts, live source checks). For the task key, the
closure of `semanticRootModules` is taken instead when set, with the process
monitor files filtered out by the semantic digest; when unset, the filtered
closure of `rootModules` itself is taken. The one exception is
`fullClosureInKey`, used only by `policy-selftest`, which exercises the whole
tool and therefore carries the full `rootModules` closure in its key.
-/
structure LeanBinRef where
  toolName : String
  binaryTemplate : String
  rootModules : List String
  semanticRootModules : Option (List String) := none
  fullClosureInKey : Bool := false
  /-- The executable's command routing modules (the entry point and the module that maps a
      subcommand to its handler). A key that carries only a handler's closure
      (`semanticRootModules`) also carries these files themselves, so a change of the routing
      (which handler a subcommand reaches, or how its arguments are passed) changes the key. -/
  entryModules : List String := []
  deriving BEq, Repr, Inhabited

/-- Rust executable dependency: `(toolName, binaryTemplate)`. -/
structure RustBinRef where
  toolName : String
  binaryTemplate : String
  deriving BEq, Repr, Inhabited

/-- Specification of a single build, export, or comparison/verification stage. -/
structure StageSpec where
  name : String
  category : String -- "export" | "build" | "rust-check" | "fast-formal" | "full-compare"
  memoryClass : MemoryClass := .standard
  dependsOn : List String := []
  /-- Lean executable binaries invoked by this stage (actual executable root modules). -/
  requiredLeanBins : List LeanBinRef := []
  /-- Lean executable produced by a build stage (writes machine-local build receipt). -/
  producesLeanBin : Option LeanBinRef := none
  /-- Whether this build stage produces the machine-local `.olean` closure receipt (`lean-build`). -/
  producesLeanBuild : Bool := false
  /-- Whether this stage requires a fresh `lean:lean-build` `.olean` receipt before running. -/
  requiresLeanBuild : Bool := false
  /-- Audited `.lean` file whose full transitive `import` closure is hashed & verified. -/
  leanAuditFile : Option String := none
  /-- Additional Lean root modules analyzed directly (e.g. `lean-build` library/exe targets). -/
  extraLeanModules : List String := []
  /-- Extra formal data files explicitly read by the stage (embedded data is also auto-discovered). -/
  extraFormalData : List String := []
  /-- Rust executables required by this stage (full workspace closure + machine-local receipt). -/
  requiredRustBins : List RustBinRef := []
  /-- Rust executable produced by a build stage (writes machine-local build receipt). -/
  producesRustBin : Option RustBinRef := none
  /-- Whether this stage directly invokes Cargo against the processor workspace (no local bin receipt). -/
  usesRustWorkspace : Bool := false
  /-- Whether the stage reads the whole formal tree from the live tree (`policy-selftest`): its
      key then carries the digest of every file under `Cas.formalTreeEntries`, checked again
      before and after the run (source check kind `formal-tree`). -/
  formalTreeInKey : Bool := false
  /-- For `rust-check` test stages: the `(memberDir, rootFile)` roots whose `mod`/`#[path]` closures
      are audited for out-of-workspace runtime file reads during planning and pre/post-run
      (one source check per root). -/
  rustCheckAuditTargets : List (String × String) := []
  /-- Upstream stage artifact to stage into `$SANDBOX` before running:
      `(upstreamStageName, artifactRelPath, sandboxRelPath)`. -/
  upstreamArtifactSpec : Option (String × String × String) := none
  /-- Multiple upstream stage artifacts (files or directories; `$SHARD` in `sandboxRelPath`
      expands across sharded upstream stages). -/
  upstreamArtifactSpecs : List (String × String × String) := []
  /-- Logical bundle paths (relative to bundle dir) that this stage actually reads. -/
  bundleInputs : List String := []
  /-- Declared single-file inputs (from `formalInputs` or `bundleInputs`) of which the stage
      reads only a part: the key carries the part's digest (`InputSlice.sliceLogicalName`) and
      the sandbox holds only that part under the file's logical path. -/
  slicedInputs : List (String × SliceSpec) := []
  /-- Logical formal fixture paths (relative to formal root) that this stage reads. -/
  formalInputs : List String := []
  /-- Logical processor fixture paths (relative to processor root) that this stage reads. -/
  processorInputs : List String := []
  /-- Dynamically include all evidence files referenced by `formal-surface-expectations.json`. -/
  dynamicEvidenceInputs : Bool := false
  /-- Dynamically include all shared-copy files listed in processor `formal-shared/manifest.json`. -/
  dynamicSharedInputs : Bool := false
  /-- Whether this stage depends on `ProofConfig`. -/
  usesProofConfig : Bool := false
  /-- Whether `Prepare` appends proof-search CLI flags (`--proof-steps`, `--proof-multiplier`, `--max-rounds`) from `ProofConfig`. -/
  passProofArgs : Bool := false
  /-- Per-stage environment overrides for `prepareBundle` (`$BUNDLE`, `$FORMAL`, `$PROCESSOR`). -/
  exportEnv : List (String × String) := []
  /-- Optional Cargo target subdirectory (`formal-exchange` vs `formal-cli`). -/
  cargoTargetSubdir : Option String := none
  /-- Verify Cargo test output reports `test result: ok. N passed;` with `N >= 1`. -/
  verifyCargoTests : Bool := false
  /-- Verify Lean build output reports completion with zero `sorry`/`sorryAx`. -/
  verifyLeanBuild : Bool := false
  /-- Executable + template args (`$SANDBOX`, `$OUT`, `$FORMAL`, `$PROCESSOR`, `$SUITE`, `$PLAN`, `$SOLVER`, `$CLI`, `$LAKE`).
      Every `cargo` command carries `--offline` right after its subcommand: a
      stage never fetches, and the dependencies are checked before a run
      (`FormalPlan.ToolPrecheck`). -/
  cmdTemplate : String
  argsTemplate : List String
  cwdRole : String := "formal"
  deriving Inhabited

def binFormalPlan : LeanBinRef :=
  { toolName := "formalPlan", binaryTemplate := "$PLAN", rootModules := ["FormalPlan.Main"],
    entryModules := ["FormalPlan.Main", "FormalPlan.Dispatch"] }

/-- `policy-selftest` runs the whole tool against itself, so its key carries
    the full `FormalPlan.Main` closure (the single exception to semantic roots). -/
def binFormalPlanSelfTest : LeanBinRef :=
  { binFormalPlan with fullClosureInKey := true }

/-- `$PLAN gen-cert-scan` (also invoked by the `certificate-scan` stage). -/
def binFormalPlanGenCertScan : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.CertScanGen"] }

/-- `$PLAN check-inputs evidence`. -/
def binFormalPlanCheckEvidence : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.Checks.Evidence"] }

/-- `$PLAN check-inputs shared`. -/
def binFormalPlanCheckShared : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.Checks.Shared"] }

/-- `$PLAN check-axioms` in all its forms. -/
def binFormalPlanCheckAxioms : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.Checks.Axioms"] }

/-- `$PLAN gen-budget`. -/
def binFormalPlanGenBudget : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.Generators.Budget"] }

/-- `$PLAN retry-bundle`. -/
def binFormalPlanRetryBundle : LeanBinRef :=
  { binFormalPlan with semanticRootModules := some ["FormalPlan.Generators.RetryBundle"] }

def binFormalSuite : LeanBinRef :=
  { toolName := "formalSuite", binaryTemplate := "$SUITE", rootModules := ["FormalSuite.Main"],
    entryModules := ["FormalSuite.Main"] }

/-- `formalSuite` per-subcommand semantic roots: each stage carries only
    the closure of the module implementing the subcommand it runs. -/
def binFormalSuiteExchange : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.ExchangeCore"] }

def binFormalSuiteIntervalTests : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.IntervalTests"] }

def binFormalSuiteProof : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Proof.Suite"] }

def binFormalSuiteMisc : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.MiscTests"] }

def binFormalSuiteRegexNfa : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.RegexNfa"] }

def binFormalSuiteHarness : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Harness"] }

def binFormalSuiteIntervalVm : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Interval.Vm"] }

def binFormalSuiteSurfaceAll : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Proof.SurfacePart"] }

def binFormalSuiteGroup3Standalone : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.Group3Standalone"] }

def binFormalSuiteP1Scope : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.P1Scope"] }

def binFormalSuiteGroup3Programs : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.Group3Programs"] }

def binFormalSuiteGroup4Range : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.Group4Range"] }

def binFormalSuiteRangeSources : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.RangeSources"] }

def binFormalSuiteNamedFinal : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Exchange.NamedFinal"] }

def binFormalSuiteGroup4Proof : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Proof.Group4Proof"] }

def binFormalSuiteCollect : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Interval.Collect"] }

def binFormalSuiteStage : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Interval.Stage"] }

def binFormalSuiteManifest : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Interval.Manifest"] }

def binFormalSuiteIndependentA : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.IndependentGroupA"] }

def binFormalSuiteIndependentB : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.IndependentGroupB"] }

def binFormalSuiteIndependentC : LeanBinRef :=
  { binFormalSuite with semanticRootModules := some ["FormalSuite.Tests.IndependentGroupC"] }

def binCoverageDiff : LeanBinRef :=
  { toolName := "coverageDiff", binaryTemplate := "$FORMAL/.lake/build/bin/coverageDiff", rootModules := ["CoverageDiff.Main"] }

def binDesugarDiff : LeanBinRef :=
  { toolName := "desugarDiff", binaryTemplate := "$FORMAL/.lake/build/bin/desugarDiff", rootModules := ["DesugarDiff.Main"] }

def binBuiltinCheck : LeanBinRef :=
  { toolName := "builtinCheck", binaryTemplate := "$FORMAL/.lake/build/bin/builtinCheck", rootModules := ["BuiltinCheck.Main"] }

def binCoverageProgramDiff : LeanBinRef :=
  { toolName := "coverageProgramDiff", binaryTemplate := "$FORMAL/.lake/build/bin/coverageProgramDiff", rootModules := ["CoverageProgramDiff.Main"] }

def binSurfaceCheck : LeanBinRef :=
  { toolName := "surfaceCheck", binaryTemplate := "$FORMAL/.lake/build/bin/surfaceCheck", rootModules := ["SurfaceCheck.Main"] }

def binSurfaceCheckAll : LeanBinRef :=
  { toolName := "surfaceCheckAll", binaryTemplate := "$FORMAL/.lake/build/bin/surfaceCheckAll", rootModules := ["SurfaceCheck.All"] }

def binIntervalDiff : LeanBinRef :=
  { toolName := "intervalDiff", binaryTemplate := "$FORMAL/.lake/build/bin/intervalDiff", rootModules := ["IntervalDiff.Main"] }

def binAnswerer : RustBinRef :=
  { toolName := "answer_proof_queries", binaryTemplate := "$SOLVER" }

/-- The processor's solver for the standard bundle queries (one query file in,
    the `rows` document on standard output), sharing the proof search of
    `answer_proof_queries`. -/
def binBundleSolver : RustBinRef :=
  { toolName := "answer_standard_bundle_queries", binaryTemplate := "$BUNDLE_SOLVER" }

def binCli : RustBinRef :=
  { toolName := "benitoite-cli", binaryTemplate := "$CLI" }

/-- All 10 strict checker/inference sources + 2 generated files checked by `gen-cert-scan --check`. -/
def certScanInputs : List String := [
  "Benitoite/Release/Refinement/Surface/CheckSubtyping.lean",
  "Benitoite/Release/Refinement/Surface/CheckArguments.lean",
  "Benitoite/Release/Refinement/Surface/CheckInterpolation.lean",
  "Benitoite/Release/Refinement/Surface/CheckNoRangeClauses.lean",
  "Benitoite/Release/Refinement/Surface/CheckOpenArguments.lean",
  "Benitoite/Release/Refinement/Surface/CheckOpenInterpolation.lean",
  "Benitoite/Release/Refinement/Surface/CheckOpen.lean",
  "Benitoite/Release/Refinement/Surface/CheckInferCertificates.lean",
  "Benitoite/Release/Refinement/Surface/CheckInfer.lean",
  "Benitoite/Release/Refinement/Surface/CheckOpenInfer.lean",
  "Benitoite/Release/Refinement/Surface/CertificateDraftCheck.lean",
  "Benitoite/Release/Refinement/Surface/CertificateDraftInfer.lean"
]

/-- Export stages: processor workspace package/test/env layout. -/
def exportStages : List StageSpec := [
  { name := "coverage-export", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_COVERAGE_DIFF_DIR", "$BUNDLE/coverage-source")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "--features", "formal-exchange", "--test", "coverage_export", "--", "--include-ignored", "--nocapture"],
    cwdRole := "processor" },
  { name := "standard-capture", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/desugar")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "--features", "formal-exchange", "--test", "desugar_export", "exchange::export_standard_bodies", "--", "--exact", "--ignored", "--nocapture"],
    cwdRole := "processor" },
  { name := "resource-trace-export", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_RESOURCE_TRACE_DIR", "$BUNDLE/desugar/resource-trace")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-std", "--lib", "resource_trace_file_"],
    cwdRole := "processor" },
  { name := "resource-http-export", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_RESOURCE_TRACE_DIR", "$BUNDLE/desugar/resource-trace")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-vm", "--test", "http_runtime",
      "exchange_respond_twice_and_releasing_checks_precede_socket_access", "--", "--exact"],
    cwdRole := "processor" },
  { name := "desugar-export", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/desugar")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export", "--",
      "--include-ignored", "--nocapture", "--test-threads=1",
      "--skip", "export_interval", "--skip", "export_standard_bodies", "--skip", "export_desugar_corpus"],
    cwdRole := "processor" },
  { name := "desugar-export-programs", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/desugar")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export",
      "export_desugar_corpus", "--", "--exact", "--ignored", "--nocapture"],
    cwdRole := "processor" },
  { name := "interval-export-identity", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/interval/identity")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export",
      "export_interval_identity", "--", "--nocapture"],
    cwdRole := "processor" },
  { name := "interval-export-manifest", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/interval/manifest")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export",
      "export_interval_manifest", "--", "--nocapture"],
    cwdRole := "processor" },
  { name := "interval-export-range", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/interval/range")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export",
      "export_interval_range", "--", "--nocapture"],
    cwdRole := "processor" },
  { name := "interval-export-vm", category := "export",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/interval/vm")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "desugar_export",
      "export_interval_vm", "--", "--nocapture"],
    cwdRole := "processor" },
  { name := "budget-source", category := "export",
    requiredLeanBins := [binFormalPlanGenBudget],
    processorInputs := ["crates/benitoite-cli/tests/desugar_export/at-entry/based-projection.bnt"],
    cmdTemplate := "$PLAN",
    argsTemplate := ["gen-budget", "$OUT/whole-budget/source"],
    cwdRole := "formal" },
  { name := "budget-rust-export", category := "export",
    dependsOn := ["budget-source"],
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    exportEnv := [
      ("BENITOITE_DESUGAR_DIFF_DIR", "$BUNDLE/whole-budget"),
      ("BENITOITE_AT_ENTRY_SOURCES", "$BUNDLE/whole-budget/source")
    ],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "--features", "formal-exchange", "--test", "desugar_export",
      "exports_at_entry_comparison", "--", "--nocapture"],
    cwdRole := "processor" }
]

private def mkLeanBuildStage (name target : String) (bin : LeanBinRef) (prevBuild : String) : StageSpec :=
  { name := name
    category := "build"
    dependsOn := [prevBuild]
    producesLeanBin := some bin
    verifyLeanBuild := true
    cmdTemplate := "$LAKE"
    argsTemplate := ["build", target]
    cwdRole := "formal" }

/--
Build the Lean `Benitoite` library and all non-self executables (note: `SurfaceCheck` has no root
`SurfaceCheck.lean` file and its modules `SurfaceCheck.Main`/`Batch`/`All` are built via
`surfaceCheck` + `surfaceCheckAll`). Produces the machine-local `lean:lean-build` `.olean`
closure receipt required by axiom audits, without overwriting the running `formalPlan` binary.
All subsequent `build-*` stages are chained serially after `lean-build` so `--jobs >= 2` never runs
two `lake build` processes concurrently.
-/
def leanBuildStage : StageSpec :=
  { name := "lean-build"
    category := "build"
    producesLeanBuild := true
    extraLeanModules := [
      "Benitoite", "SurfaceCheck.Main", "SurfaceCheck.Batch", "SurfaceCheck.All",
      "DesugarDiff.Main", "BuiltinCheck.Main", "CoverageDiff.Main",
      "CoverageProgramDiff.Main", "IntervalDiff.Main", "FormalSuite.Main"
    ]
    verifyLeanBuild := true
    cmdTemplate := "$LAKE"
    argsTemplate := [
      "build", "Benitoite", "desugarDiff", "builtinCheck",
      "coverageDiff", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll",
      "intervalDiff", "formalSuite"
    ]
    cwdRole := "formal" }

def fastBuildStages : List StageSpec := [
  leanBuildStage,
  mkLeanBuildStage "build-formalSuite" "formalSuite" binFormalSuite "lean-build"
]

def fullBuildStages : List StageSpec := [
  mkLeanBuildStage "build-coverageDiff" "coverageDiff" binCoverageDiff "build-formalSuite",
  mkLeanBuildStage "build-desugarDiff" "desugarDiff" binDesugarDiff "build-coverageDiff",
  mkLeanBuildStage "build-builtinCheck" "builtinCheck" binBuiltinCheck "build-desugarDiff",
  mkLeanBuildStage "build-coverageProgramDiff" "coverageProgramDiff" binCoverageProgramDiff "build-builtinCheck",
  mkLeanBuildStage "build-surfaceCheck" "surfaceCheck" binSurfaceCheck "build-coverageProgramDiff",
  mkLeanBuildStage "build-surfaceCheckAll" "surfaceCheckAll" binSurfaceCheckAll "build-surfaceCheck",
  mkLeanBuildStage "build-intervalDiff" "intervalDiff" binIntervalDiff "build-surfaceCheckAll",
  { name := "proof-rust-build", category := "build",
    producesRustBin := some binAnswerer, cargoTargetSubdir := some "formal-exchange",
    cmdTemplate := "cargo",
    argsTemplate := ["build", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--example", "answer_proof_queries"],
    cwdRole := "processor" },
  { name := "bundle-solver-build", category := "build",
    producesRustBin := some binBundleSolver, cargoTargetSubdir := some "formal-exchange",
    cmdTemplate := "cargo",
    argsTemplate := ["build", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--example", "answer_standard_bundle_queries"],
    cwdRole := "processor" },
  { name := "build-cli", category := "build",
    producesRustBin := some binCli, cargoTargetSubdir := some "formal-cli",
    cmdTemplate := "cargo",
    argsTemplate := ["build", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--bin", "benitoite"],
    cwdRole := "processor" }
]

/-- The surface expectations table, which several stages read in part (`StageSpec.slicedInputs`). -/
def expectationsPath : String := "scripts/check/fixtures/formal-surface-expectations.json"

/-- The exchange manifest, which several stages read in part (`StageSpec.slicedInputs`). -/
def exchangeManifestPath : String := "exchange/desugar_export/exchange-manifest.json"

/-- The real proof exchange fixtures. Both `policy-selftest` (the version
    checks of `formalPlan self-test`) and `proof-independent` (the real
    fixture tests of `formalSuite proof-tests`) read them at run time, so
    both stages carry them as key inputs. -/
def proofFixtureInputs : List String := [
  "scripts/check/fixtures/proof-queries-v5.json",
  "scripts/check/fixtures/proof-responses-v5.json",
  "scripts/check/fixtures/proof-queries-index-v1.json"
]

/-- Fast work-level formal checks (run without full Rust exports). -/
def fastStages : List StageSpec := fastBuildStages ++ [
  { name := "policy-selftest", category := "fast-formal",
    requiredLeanBins := [binFormalPlanSelfTest],
    formalInputs := proofFixtureInputs,
    -- The self-test reads the language implementation's Rust sources (the runtime-read audit of
    -- the proof responder and the CLI process tests, and the workspace closures it computes), so
    -- its key carries the Rust workspace closure. It also copies the formal tree and reads its
    -- limits, routing files, catalogs, manifests, and fixtures from the live tree, so its key
    -- carries the whole formal tree.
    usesRustWorkspace := true,
    formalTreeInKey := true,
    cmdTemplate := "$PLAN",
    argsTemplate := ["self-test"],
    cwdRole := "formal" },
  { name := "gen-cert-scan-check", category := "fast-formal",
    requiredLeanBins := [binFormalPlanGenCertScan],
    formalInputs := certScanInputs,
    cmdTemplate := "$PLAN",
    argsTemplate := ["gen-cert-scan", "--check"],
    cwdRole := "formal" },
  { name := "check-evidence", category := "fast-formal",
    requiredLeanBins := [binFormalPlanCheckEvidence],
    -- Besides the evidence files the rows name (`dynamicEvidenceInputs`), the check reads the
    -- exchange manifest and the processor's routing manifest whenever a row's evidence or
    -- approval needs them (`checkEvidenceFile`), so they are declared here and not left to
    -- another row naming them as evidence.
    formalInputs := ["scripts/check/fixtures/formal-surface-expectations.json",
      "exchange/desugar_export/exchange-manifest.json"],
    processorInputs := ["crates/benitoite-cli/tests/desugar_export/routing-manifest.json"],
    dynamicEvidenceInputs := true,
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-inputs", "evidence"],
    cwdRole := "formal" },
  { name := "check-shared", category := "fast-formal",
    requiredLeanBins := [binFormalPlanCheckShared],
    processorInputs := ["crates/benitoite-cli/formal-shared/manifest.json"],
    dynamicSharedInputs := true,
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-inputs", "shared"],
    cwdRole := "formal" },
  { name := "exchange-tests", category := "fast-formal",
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteExchange],
    formalInputs := [
      "tests/named-exchange", "tests/batch2-exchange", "tests/batch3-exchange",
      "tests/batch4-exchange", "tests/batch5-exchange", "tests/extensible-exchange",
      "tests/try-exchange", "tests/width-exchange.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["exchange-tests", "--output", "$OUT/exchange-tests.json"],
    cwdRole := "formal" },
  { name := "interval-independent", category := "fast-formal",
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteIntervalTests],
    cmdTemplate := "$SUITE",
    argsTemplate := ["interval-tests", "--output", "$OUT/interval-tests.json"],
    cwdRole := "formal" },
  { name := "proof-independent", category := "fast-formal",
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteProof],
    -- The bundle certificate archive test (`testStandardBundleCertificateArchive`) reads the
    -- archive and hashes the catalog it names, so both are key inputs.
    formalInputs := ["tests/named-exchange",
      "Benitoite/Exchange/standard/catalog.json",
      "Benitoite/Exchange/standard/bundle-certificates.json"] ++ proofFixtureInputs,
    usesProofConfig := true,
    cmdTemplate := "$SUITE",
    argsTemplate := ["proof-tests", "--output", "$OUT/proof-tests.json"],
    cwdRole := "formal" },
  { name := "misc-independent", category := "fast-formal",
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteMisc],
    formalInputs := ["tests/resource_trace_v1", "tests/range-known-differences"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["misc-tests", "--output", "$OUT/misc-tests.json"],
    cwdRole := "formal" },
  { name := "refinement-axioms", category := "fast-formal",
    dependsOn := ["lean-build"],
    requiredLeanBins := [binFormalPlanCheckAxioms],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/refinement_type_audit.lean",
    formalInputs := ["tests/refinement_type_audit.lean"],
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-axioms", "--run-audit", "tests/refinement_type_audit.lean", "--lake", "$LAKE", "--log-out", "$OUT/audit.log", "--output", "$OUT/axioms.json"],
    cwdRole := "formal" },
  { name := "check-axioms", category := "fast-formal",
    dependsOn := ["refinement-axioms"],
    requiredLeanBins := [binFormalPlanCheckAxioms],
    upstreamArtifactSpec := some ("refinement-axioms", "audit.log", "refinement-type-audit.log"),
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-axioms", "--file", "$SANDBOX/refinement-type-audit.log", "--output", "$OUT/check-axioms.json"],
    cwdRole := "formal" },
  { name := "certificate-scan-axioms", category := "fast-formal",
    dependsOn := ["lean-build"],
    requiredLeanBins := [binFormalPlanCheckAxioms],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/CertificateScan.lean",
    formalInputs := ["tests/CertificateScan.lean"],
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-axioms", "--local-audit", "--run-audit", "tests/CertificateScan.lean", "--lake", "$LAKE", "--output", "$OUT/cert-axioms.json"],
    cwdRole := "formal" },
  { name := "record-projection-axioms", category := "fast-formal",
    dependsOn := ["lean-build"],
    requiredLeanBins := [binFormalPlanCheckAxioms],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/RecordProjection.lean",
    formalInputs := ["tests/RecordProjection.lean"],
    cmdTemplate := "$PLAN",
    argsTemplate := ["check-axioms", "--local-audit", "--run-audit", "tests/RecordProjection.lean", "--lake", "$LAKE", "--output", "$OUT/proj-axioms.json"],
    cwdRole := "formal" },
  { name := "standard-bundle-retry", category := "fast-formal",
    requiredLeanBins := [binFormalPlanRetryBundle],
    cmdTemplate := "$PLAN",
    argsTemplate := ["retry-bundle", "--self-test", "--output", "$OUT/retry-bundle.json"],
    cwdRole := "formal" }
]

/-- Full-comparison stages consuming Rust exports & binaries. Every stage uses content-addressed `TaskKey`. -/
def fullOnlyStages : List StageSpec := fullBuildStages ++ [
  { name := "proof-rust-clippy", category := "rust-check",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange",
    cmdTemplate := "cargo",
    argsTemplate := ["clippy", "--offline", "--workspace", "--features", "formal-exchange", "--all-targets", "--", "-D", "warnings"],
    cwdRole := "processor" },
  { name := "proof-rust-test", category := "rust-check",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    rustCheckAuditTargets := [
      ("crates/benitoite-cli", "crates/benitoite-cli/examples/answer_proof_queries.rs"),
      ("crates/benitoite-cli", "crates/benitoite-cli/examples/answer_standard_bundle_queries.rs")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--example", "answer_proof_queries",
      "--example", "answer_standard_bundle_queries"],
    cwdRole := "processor" },
  { name := "formal-check-test", category := "rust-check",
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange", verifyCargoTests := true,
    rustCheckAuditTargets := [("crates/benitoite-cli", "crates/benitoite-cli/tests/cli_process.rs")],
    cmdTemplate := "cargo",
    argsTemplate := ["test", "--offline", "-p", "benitoite-cli", "--features", "formal-exchange", "--test", "cli_process", "formal_check::"],
    cwdRole := "processor" },
  { name := "coverage-total", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-coverageDiff"],
    requiredLeanBins := [binFormalSuiteHarness, binCoverageDiff],
    bundleInputs := ["coverage-source/named-all-corpus.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["coverage-check", "--corpus", "$SANDBOX/coverage-source/named-all-corpus.json",
      "--report", "$OUT/report.json", "--counts", "$OUT/counts.json"],
    cwdRole := "formal" },
  { name := "coverage-view-total", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-coverageDiff"],
    requiredLeanBins := [binFormalSuiteHarness, binCoverageDiff],
    bundleInputs := ["coverage-source/future-corpus.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["coverage-check", "--corpus", "$SANDBOX/coverage-source/future-corpus.json",
      "--report", "$OUT/future-report.json", "--counts", "$OUT/counts.json"],
    cwdRole := "formal" },
  { name := "coverage", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-coverageDiff"],
    requiredLeanBins := [binFormalSuiteHarness, binCoverageDiff],
    bundleInputs := ["coverage-source/named-all-corpus.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["coverage-shard", "--stage", "coverage", "--corpus", "$SANDBOX/coverage-source/named-all-corpus.json",
      "--report", "$OUT/coverage-shard.json", "--counts", "$OUT/counts.json", "--per-case-timeout", "$PER_CASE_TIMEOUT"],
    cwdRole := "sandbox" },
  { name := "coverage-views", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-coverageDiff"],
    requiredLeanBins := [binFormalSuiteHarness, binCoverageDiff],
    bundleInputs := ["coverage-source/future-corpus.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["coverage-shard", "--stage", "coverage-views", "--corpus", "$SANDBOX/coverage-source/future-corpus.json",
      "--report", "$OUT/coverage-views-shard.json", "--counts", "$OUT/counts.json", "--per-case-timeout", "$PER_CASE_TIMEOUT"],
    cwdRole := "sandbox" },
  { name := "standard-preparation", category := "full-compare",
    dependsOn := ["lean-build"],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/StandardPreparation.lean",
    formalInputs := ["tests/StandardPreparation.lean", "tests/named-exchange"],
    cmdTemplate := "$LAKE",
    argsTemplate := ["env", "lean", "-M", "12288", "--run", "$SANDBOX/tests/StandardPreparation.lean"],
    cwdRole := "formal" },
  { name := "resource-preparation", category := "full-compare",
    dependsOn := ["lean-build"],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/ResourceQueryPreparation.lean",
    formalInputs := ["tests/ResourceQueryPreparation.lean"],
    cmdTemplate := "$LAKE",
    argsTemplate := ["env", "lean", "-M", "12288", "--run", "$SANDBOX/tests/ResourceQueryPreparation.lean"],
    cwdRole := "formal" },
  { name := "interval-vm", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-intervalDiff", "build-cli"],
    requiredLeanBins := [binFormalSuiteIntervalVm, binIntervalDiff],
    requiredRustBins := [binCli],
    bundleInputs := ["interval/vm"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["interval-vm", "--vm-dir", "$SANDBOX/interval/vm", "--cli", "$CLI", "--output", "$OUT"],
    cwdRole := "sandbox" },
  { name := "surface-all", category := "full-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-surfaceCheckAll", "build-surfaceCheck", "proof-rust-build"],
    requiredLeanBins := [binFormalSuiteSurfaceAll, binSurfaceCheckAll, binSurfaceCheck],
    requiredRustBins := [binAnswerer],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json"
    ],
    usesProofConfig := true,
    passProofArgs := true,
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "surface-all",
      "--formal-root", "$SANDBOX",
      "--bundle", "$SANDBOX/desugar",
      "--expectations", "$SANDBOX/scripts/check/fixtures/formal-surface-expectations.json",
      "--solver", "$SOLVER",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "entry-acceptance", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck", "proof-rust-build"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binSurfaceCheck],
    requiredRustBins := [binAnswerer],
    formalInputs := ["Benitoite/Exchange/standard/catalog.json"],
    processorInputs := [
      "crates/benitoite-cli/tests/desugar_export/entry-acceptance/cases.json",
      "crates/benitoite-cli/tests/desugar_export/entry-acceptance/controls.json"
    ],
    bundleInputs := ["desugar/entry-acceptance"],
    usesProofConfig := true,
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "entry-acceptance",
      "--formal-root", "$SANDBOX",
      "--exports", "$SANDBOX/desugar/entry-acceptance",
      "--cases", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/entry-acceptance/cases.json",
      "--controls", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/entry-acceptance/controls.json",
      "--solver", "$SOLVER",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "resource-compare", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteMisc],
    bundleInputs := ["desugar/resource-trace"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["resource-trace", "--traces", "$SANDBOX/desugar/resource-trace", "--output", "$OUT/report.json"],
    cwdRole := "sandbox" },
  -- The processor's Thompson automaton against the Lean model (`tests/RegexNfaDump.lean`). The key carries
  -- the Rust workspace digest and the import closure of the dump script, so the stage is reused only when
  -- neither the processor's Rust sources nor the model changed.
  { name := "regex-nfa", category := "full-compare", memoryClass := .standard,
    dependsOn := ["lean-build", "build-formalSuite"],
    requiredLeanBins := [binFormalSuiteRegexNfa],
    requiresLeanBuild := true,
    leanAuditFile := some "tests/RegexNfaDump.lean",
    formalInputs := ["tests/RegexNfaDump.lean"],
    usesRustWorkspace := true, cargoTargetSubdir := some "formal-exchange",
    cmdTemplate := "$SUITE",
    argsTemplate := ["regex-nfa", "--processor", "$PROCESSOR", "--formal-root", "$FORMAL", "--lake", "$LAKE", "--output", "$OUT"],
    cwdRole := "processor" },
  { name := "result-annotations", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binSurfaceCheck],
    bundleInputs := [
      "desugar/annotation-rejections-corpus.json",
      "desugar/annotation-rejections-builtins.json",
      "desugar/annotation-rejections-stdlib.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["result-annotations", "--exports", "$SANDBOX/desugar", "--work", "$OUT/work", "--output", "$OUT/result-annotations.json"],
    cwdRole := "sandbox" },
  { name := "named-accessor-range", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binSurfaceCheck],
    bundleInputs := [
      "desugar/request-in-corpus.json", "desugar/request-in-builtins.json", "desugar/request-in-stdlib.json",
      "desugar/effects-corpus.json", "desugar/effects-builtins.json", "desugar/effects-stdlib.json",
      "desugar/methods-corpus.json", "desugar/methods-builtins.json", "desugar/methods-stdlib.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["named-accessor-range", "--exports", "$SANDBOX/desugar", "--work", "$OUT/work", "--output", "$OUT/named-accessor-range.json"],
    cwdRole := "sandbox" },
  { name := "refinement-plain", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binDesugarDiff],
    bundleInputs := ["desugar/refinement-check-core"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["refinement-plain", "--exports", "$SANDBOX/desugar/refinement-check-core", "--work", "$OUT/work", "--output", "$OUT/refinement-plain.json"],
    cwdRole := "sandbox" },
  { name := "at-entry", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binDesugarDiff, binSurfaceCheck],
    bundleInputs := ["desugar/at-entry"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["at-check", "--exports", "$SANDBOX/desugar/at-entry", "--work", "$OUT", "--self-test", "--output", "$OUT/at-entry.json"],
    cwdRole := "sandbox" },
  { name := "at-runtime", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binDesugarDiff, binSurfaceCheck],
    bundleInputs := ["desugar/at-runtime"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["at-check", "--exports", "$SANDBOX/desugar/at-runtime", "--work", "$OUT", "--output", "$OUT/at-runtime.json"],
    cwdRole := "sandbox" },
  { name := "batch5", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteGroup3Standalone, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/batch5-exchange"],
    bundleInputs := ["desugar/batch5"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["batch5", "--formal-root", "$SANDBOX", "--rust-dir", "$SANDBOX/desugar/batch5", "--work", "$OUT", "--output", "$OUT/exchange-results.json"],
    cwdRole := "sandbox" },
  { name := "p1-scope", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteP1Scope],
    slicedInputs := [(exchangeManifestPath, .objectFields #["named", "programs", "p1OutsideByGroup"])],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "exchange/desugar_export/exchange-manifest.json",
      "exchange/desugar_export/batch3/manifest.json"
    ],
    processorInputs := ["crates/benitoite-cli/tests/desugar_export/range-sources/expected.json"],
    bundleInputs := [
      "desugar/batch3",
      "desugar/range-sources",
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-types-corpus.json", "desugar/named-types-builtins.json", "desugar/named-types-stdlib.json",
      "desugar/named-declarations-corpus.json", "desugar/named-declarations-builtins.json", "desugar/named-declarations-stdlib.json",
      "desugar/named-calls-corpus.json", "desugar/named-calls-builtins.json", "desugar/named-calls-stdlib.json",
      "desugar/named-static-calls-corpus.json", "desugar/named-static-calls-builtins.json", "desugar/named-static-calls-stdlib.json",
      "desugar/named-positional-holes-corpus.json", "desugar/named-positional-holes-builtins.json", "desugar/named-positional-holes-stdlib.json",
      "desugar/named-annotation-only-corpus.json", "desugar/named-annotation-only-builtins.json", "desugar/named-annotation-only-stdlib.json",
      "desugar/independent-program-corpus.json", "desugar/independent-program-builtins.json", "desugar/independent-program-stdlib.json",
      "desugar/extensible-package-corpus.json", "desugar/extensible-package-builtins.json", "desugar/extensible-package-stdlib.json",
      "desugar/generated-record-property-corpus.json", "desugar/generated-record-property-builtins.json", "desugar/generated-record-property-stdlib.json",
      "desugar/checked-index-replay-corpus.json", "desugar/checked-index-replay-builtins.json", "desugar/checked-index-replay-stdlib.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "p1-scope",
      "--formal-root", "$SANDBOX",
      "--exports", "$SANDBOX/desugar",
      "--range-expected", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/range-sources/expected.json",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "program-desugar", category := "full-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-desugarDiff"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binDesugarDiff],
    slicedInputs := [
      (exchangeManifestPath, .objectFields #["programs", "p1OutsideByGroup"]),
      (expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "exchange/desugar_export/exchange-manifest.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-programs-coverage.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-stage", "--formal-root", "$SANDBOX", "--stage", "program-desugar", "--desugar", "$SANDBOX/desugar", "--work", "$OUT", "--output", "$OUT/report.json"],
    cwdRole := "sandbox" },
  { name := "program-builtins", category := "full-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-builtinCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binBuiltinCheck],
    slicedInputs := [(expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-programs-coverage.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-stage", "--formal-root", "$SANDBOX", "--stage", "program-builtins", "--desugar", "$SANDBOX/desugar", "--work", "$OUT", "--output", "$OUT/builtin-report.json"],
    cwdRole := "sandbox" },
  { name := "program-coverage", category := "full-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-coverageProgramDiff"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binCoverageProgramDiff],
    slicedInputs := [(expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-programs-coverage.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-stage", "--formal-root", "$SANDBOX", "--stage", "program-coverage", "--desugar", "$SANDBOX/desugar", "--work", "$OUT", "--output", "$OUT/named-programs-coverage-report.json"],
    cwdRole := "sandbox" },
  { name := "list-value-length", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck", "build-cli"],
    requiredLeanBins := [binFormalSuiteProof, binSurfaceCheck],
    requiredRustBins := [binCli],
    cmdTemplate := "$SUITE",
    argsTemplate := ["list-value-length", "--cli", "$CLI", "--output-dir", "$OUT"],
    cwdRole := "sandbox" },
  -- Independent exchange stages (all 8 stages; reads exclusively from $SANDBOX):
  { name := "width-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentA, binDesugarDiff, binBuiltinCheck, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/width-exchange.json", "Benitoite/Exchange/standard/catalog.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "width-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/width-independent.json"],
    cwdRole := "formal" },
  { name := "named-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentC, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/named-exchange"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "named-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/named-independent.json"],
    cwdRole := "formal" },
  { name := "extensible-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentB, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/extensible-exchange"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "extensible-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/extensible-independent.json"],
    cwdRole := "formal" },
  { name := "try-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentA, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/try-exchange"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "try-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/try-independent.json"],
    cwdRole := "formal" },
  { name := "batch2-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentA, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/batch2-exchange"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "batch2-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/batch2-independent.json"],
    cwdRole := "formal" },
  { name := "batch3-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentA, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/batch3-exchange", "exchange/desugar_export/batch3/manifest.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "batch3-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/batch3-independent.json"],
    cwdRole := "formal" },
  { name := "batch4-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteIndependentB, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := ["tests/batch4-exchange", "tests/batch2-exchange"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "batch4-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/batch4-independent.json"],
    cwdRole := "formal" },
  { name := "range-independent", category := "full-compare",
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll", "build-intervalDiff"],
    requiredLeanBins := [binFormalSuiteIndependentC, binDesugarDiff, binBuiltinCheck, binCoverageDiff, binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll, binIntervalDiff],
    formalInputs := ["Benitoite/Exchange/standard/catalog.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["independent", "--stage", "range-independent", "--fixture-root", "$SANDBOX", "--output", "$OUT/range-independent.json"],
    cwdRole := "formal" }
] ++
  -- Batch3 profile stages (8 stages)
  (["b3", "blocks", "g2", "g3", "k3", "k4", "m1", "t3"].map fun prof =>
    let needsProof := prof == "g3" || prof == "k4"
    { name := s!"batch-profile-{prof}"
      category := "full-compare"
      memoryClass := .standard
      dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck",
                    "build-coverageDiff", "build-coverageProgramDiff", "build-surfaceCheck",
                    "build-surfaceCheckAll"] ++ (if needsProof then ["proof-rust-build"] else [])
      requiredLeanBins := [binFormalSuiteGroup3Programs, binDesugarDiff, binBuiltinCheck, binCoverageDiff,
                           binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll]
      requiredRustBins := if needsProof then [binAnswerer] else []
      formalInputs := [
        "exchange/desugar_export/batch3/manifest.json",
        "Benitoite/Exchange/standard/catalog.json",
        "Benitoite/Exchange/StandardBodyBundles/CoreLinks.lean",
        "Benitoite/Exchange/StandardBodyBundles/CatalogKeys.lean",
        "Benitoite/Exchange/StandardBodyBundles/Inventory.lean"
      ] ++ (if prof == "b3" then ["tests/batch4-exchange/corpus.json"] else [])
      bundleInputs := [s!"desugar/batch3/{prof}"]
      usesProofConfig := needsProof
      cmdTemplate := "$SUITE"
      argsTemplate := [
        "batch-profile", "--formal-root", "$SANDBOX", "--profile", prof,
        "--rust-dir", s!"$SANDBOX/desugar/batch3/{prof}",
        "--work", "$OUT/work",
        "--output", s!"$OUT/{prof}-exchange-results.json"
      ] ++ (if needsProof then ["--solver", "$SOLVER"] else [])
      cwdRole := "sandbox" }) ++
  -- Individual named-input stages (10 stages)
  ([("named-types", false), ("named-declarations", false), ("named-calls", true),
    ("named-static-calls", true), ("named-positional-holes", true), ("named-annotation-only", true),
    ("independent-program", true), ("extensible-package", true), ("generated-record-property", true),
    ("checked-index-replay", true)].map fun (stem, hasCov) =>
    { name := s!"named-input-{stem}"
      category := "full-compare"
      memoryClass := .standard
      dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck",
                    "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll",
                    "proof-rust-build"]
      requiredLeanBins := [binFormalSuiteGroup3Programs, binDesugarDiff, binBuiltinCheck,
                           binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll]
      requiredRustBins := [binAnswerer]
      slicedInputs := [(exchangeManifestPath, .manifestNamedStem stem)]
      formalInputs := [
        "exchange/desugar_export/exchange-manifest.json",
        "Benitoite/Exchange/standard/catalog.json",
        "Benitoite/Exchange/StandardBodyBundles/CoreLinks.lean",
        "Benitoite/Exchange/StandardBodyBundles/CatalogKeys.lean",
        "Benitoite/Exchange/StandardBodyBundles/Inventory.lean"
      ]
      bundleInputs := [
        s!"desugar/{stem}-corpus.json",
        s!"desugar/{stem}-builtins.json",
        s!"desugar/{stem}-stdlib.json"
      ] ++ (if hasCov then [s!"desugar/{stem}-coverage.json"] else [])
      usesProofConfig := true
      cmdTemplate := "$SUITE"
      argsTemplate := [
        "named-input", "--formal-root", "$SANDBOX", "--stem", stem,
        "--desugar", "$SANDBOX/desugar",
        "--solver", "$SOLVER",
        "--work", "$OUT/work",
        "--output", "$OUT"
      ]
      cwdRole := "sandbox" }) ++
  -- Standard bundle certificate stages (10 stages)
  (([1, 2, 3, 4, 5, 6, 7, 8].map fun n => (s!"standard-check-{n}", "check", toString n)) ++ [
    ("standard-list-contrast-3", "list-contrast", "3"),
    ("standard-refinement-contrast-4", "refinement-contrast", "4")
  ]).map (fun (stName, label, num) =>
    { name := stName
      category := "full-compare"
      memoryClass := .standard
      dependsOn := ["lean-build"]
      requiresLeanBuild := true
      leanAuditFile := some "tests/StandardBundleCertificates.lean"
      formalInputs := ["tests/StandardBundleCertificates.lean"]
      bundleInputs := [
        "standard-bodies/standard-bodies-input.json",
        "standard-bodies/standard-bodies-builtins.json",
        "standard-bodies/standard-bodies-operators.json"
      ]
      cmdTemplate := "$LAKE"
      argsTemplate := [
        "env", "lean", "-M", "12288", "--run", "$SANDBOX/tests/StandardBundleCertificates.lean",
        label, num,
        "$SANDBOX/standard-bodies/standard-bodies-input.json",
        "$SANDBOX/standard-bodies/standard-bodies-builtins.json",
        "$SANDBOX/standard-bodies/standard-bodies-operators.json"
      ]
      cwdRole := "formal" }) ++
  -- The real retry of the stopped bundle queries with the processor's bundle
  -- solver (3 stages): queries, the separate search, the Lean recheck, and
  -- the stopped rows against the separately searched archive entries.
  ([1, 3, 4].map fun n =>
    { name := s!"standard-bundle-retry-real-{n}"
      category := "full-compare"
      memoryClass := .standard
      dependsOn := ["lean-build", "bundle-solver-build"]
      requiresLeanBuild := true
      requiredLeanBins := [binFormalPlanRetryBundle]
      requiredRustBins := [binBundleSolver]
      leanAuditFile := some "tests/StandardBundleCertificates.lean"
      formalInputs := ["tests/StandardBundleCertificates.lean",
        "Benitoite/Exchange/standard/bundle-certificates.json"]
      bundleInputs := [
        "standard-bodies/standard-bodies-input.json",
        "standard-bodies/standard-bodies-builtins.json",
        "standard-bodies/standard-bodies-operators.json"
      ]
      cmdTemplate := "$PLAN"
      argsTemplate := ["retry-bundle", "--real", toString n, "--solver", "$BUNDLE_SOLVER",
        "--lake", "$LAKE", "--sandbox", "$SANDBOX", "--output", "$OUT"]
      cwdRole := "formal" }) ++ [
  -- Range, budget, and proof stages
  { name := "range-known-differences", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-cli"],
    requiredLeanBins := [binFormalSuiteGroup4Range],
    requiredRustBins := [binCli],
    formalInputs := ["tests/range-known-differences"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["range-known-differences", "--formal-root", "$SANDBOX", "--cli", "$CLI", "--output-dir", "$OUT"],
    cwdRole := "sandbox" },
  { name := "range-sources", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff",
                  "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll", "build-cli"],
    requiredLeanBins := [binFormalSuiteRangeSources, binDesugarDiff, binBuiltinCheck, binCoverageDiff,
                         binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    requiredRustBins := [binCli],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "exchange/desugar_export/range-sources/report-expected.json"
    ],
    processorInputs := [
      "crates/benitoite-cli/tests/desugar_export/range-sources"
    ],
    bundleInputs := ["desugar/range-sources"],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "range-sources",
      "--formal-root", "$SANDBOX",
      "--exports", "$SANDBOX/desugar/range-sources",
      "--sources", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/range-sources",
      "--report-expected", "$SANDBOX/exchange/desugar_export/range-sources/report-expected.json",
      "--report-inputs", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/range-sources/report-inputs",
      "--cli", "$CLI",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "range-budget", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-surfaceCheck", "build-surfaceCheckAll"],
    requiredLeanBins := [binFormalSuiteGroup4Range, binDesugarDiff, binBuiltinCheck, binSurfaceCheck, binSurfaceCheckAll],
    processorInputs := ["crates/benitoite-cli/tests/desugar_export/range-budget/expected.json"],
    bundleInputs := ["desugar/range-budget"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["range-budget", "--rust-dir", "$SANDBOX/desugar/range-budget",
      "--expected", "$SANDBOX/processor/crates/benitoite-cli/tests/desugar_export/range-budget/expected.json",
      "--output-dir", "$OUT"],
    cwdRole := "sandbox" },
  { name := "budget-whole-inner", category := "full-compare", memoryClass := .high,
    slicedInputs := [(expectationsPath, .expectationInputs #[("golden", "budget-whole-inner")])],
    dependsOn := ["build-formalSuite", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup4Range, binSurfaceCheck],
    formalInputs := ["scripts/check/fixtures/formal-surface-expectations.json"],
    bundleInputs := ["whole-budget"],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "budget-whole-inner",
      "--whole-budget", "$SANDBOX/whole-budget",
      "--expectations", "$SANDBOX/scripts/check/fixtures/formal-surface-expectations.json",
      "--output", "$OUT",
      "--timeout", "600"
    ],
    cwdRole := "sandbox" },
  { name := "record-projection", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck", "proof-rust-build"],
    requiredLeanBins := [binFormalSuiteGroup4Proof, binSurfaceCheck],
    requiredRustBins := [binAnswerer],
    formalInputs := ["Benitoite/Exchange/standard/catalog.json"],
    cmdTemplate := "$SUITE",
    argsTemplate := ["record-projection", "--formal-root", "$SANDBOX", "--solver", "$SOLVER", "--output", "$OUT"],
    cwdRole := "sandbox" },
  { name := "certificate-scan", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck"],
    requiredLeanBins := [binFormalSuiteGroup4Proof, binFormalPlanGenCertScan, binSurfaceCheck],
    formalInputs := ["Benitoite/Exchange/standard/catalog.json"] ++ certScanInputs,
    cmdTemplate := "$SUITE",
    argsTemplate := ["certificate-scan", "--formal-root", "$SANDBOX", "--plan", "$PLAN", "--output", "$OUT"],
    cwdRole := "sandbox" },
  { name := "named-final", category := "full-compare", memoryClass := .high,
    dependsOn := [
      "build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff",
      "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll",
      "program-desugar", "program-builtins", "program-coverage",
      "coverage-total", "coverage-view-total",
      "at-entry", "at-runtime", "surface-all",
      "batch-profile-k3", "batch-profile-k4", "batch-profile-m1", "batch-profile-t3",
      "named-input-named-types", "named-input-named-declarations", "named-input-named-calls",
      "named-input-named-static-calls", "named-input-named-positional-holes",
      "named-input-named-annotation-only", "named-input-independent-program",
      "named-input-extensible-package", "named-input-generated-record-property",
      "named-input-checked-index-replay"
    ],
    requiredLeanBins := [binFormalSuiteNamedFinal, binDesugarDiff, binBuiltinCheck, binCoverageDiff,
                         binCoverageProgramDiff, binSurfaceCheck, binSurfaceCheckAll],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "Benitoite/Exchange/StandardBodyBundles/CoreLinks.lean",
      "Benitoite/Exchange/StandardBodyBundles/CatalogKeys.lean",
      "Benitoite/Exchange/StandardBodyBundles/Inventory.lean",
      "exchange/desugar_export/exchange-manifest.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    upstreamArtifactSpecs := [
      ("program-desugar", "p1-scope", "desugar/p1-scope"),
      ("program-desugar", "report.json", "desugar/report.json"),
      ("program-builtins", "builtin-report.json", "desugar/builtin-report.json"),
      ("program-coverage", "named-programs-coverage-report.json", "desugar/named-programs-coverage-report.json"),
      ("coverage-total", "report.json", "coverage-source/report.json"),
      ("coverage-view-total", "future-report.json", "coverage-source/future-report.json"),
      ("batch-profile-k3", "k3-exchange-results.json", "desugar/batch3/k3-exchange-results.json"),
      ("batch-profile-k4", "k4-exchange-results.json", "desugar/batch3/k4-exchange-results.json"),
      ("batch-profile-m1", "m1-exchange-results.json", "desugar/batch3/m1-exchange-results.json"),
      ("batch-profile-t3", "t3-exchange-results.json", "desugar/batch3/t3-exchange-results.json"),
      ("surface-all", ".", "desugar/surface-check/shards/$SHARD")
    ] ++ (["named-types", "named-declarations", "named-calls", "named-static-calls",
           "named-positional-holes", "named-annotation-only", "independent-program",
           "extensible-package", "generated-record-property", "checked-index-replay"].map fun st =>
      (s!"named-input-{st}", s!"{st}-surfaceCheck-report.json", s!"desugar/{st}-surfaceCheck-report.json")),
    processorInputs := [
      "crates/benitoite-cli/tests/desugar_export/routing-manifest.json",
      "crates/benitoite-cli/testdata"
    ],
    bundleInputs := [
      "desugar/batch2",
      "desugar/width-smoke",
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-programs-coverage.json",
      "desugar/independent-program-corpus.json",
      "desugar/extensible-package-corpus.json",
      "desugar/extensible-package-builtins.json",
      "desugar/extensible-package-stdlib.json",
      "desugar/extensible-package-coverage.json",
      "desugar/named-calls-corpus.json",
      "desugar/named-calls-builtins.json",
      "desugar/named-calls-stdlib.json",
      "desugar/named-static-calls-corpus.json",
      "desugar/named-static-calls-builtins.json",
      "desugar/named-static-calls-stdlib.json",
      "coverage-source/named-corpus.json",
      "coverage-source/named-all-corpus.json",
      "coverage-source/future-corpus.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "named-final",
      "--formal-root", "$SANDBOX",
      "--desugar", "$SANDBOX/desugar",
      "--coverage", "$SANDBOX/coverage-source",
      "--batch2", "$SANDBOX/desugar/batch2",
      "--expectations", "$SANDBOX/scripts/check/fixtures/formal-surface-expectations.json",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "interval-collect", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite"],
    requiredLeanBins := [binFormalSuiteCollect],
    bundleInputs := [
      "coverage-source",
      "desugar/named-programs-corpus.json",
      "desugar/independent-program-corpus.json",
      "desugar/named-programs-interval",
      "desugar/independent-program-interval"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "interval-collect",
      "--coverage-dir", "$SANDBOX/coverage-source",
      "--desugar-dir", "$SANDBOX/desugar",
      "--interval-dir", "$OUT",
      "--index-base", "$SANDBOX/interval"
    ],
    cwdRole := "sandbox" },
  { name := "interval", category := "full-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-intervalDiff", "build-cli", "interval-collect"],
    requiredLeanBins := [binFormalSuiteStage, binIntervalDiff],
    requiredRustBins := [binCli],
    upstreamArtifactSpecs := [
      ("interval-collect", "programs", "interval/programs"),
      ("interval-collect", "program-inputs.json", "interval/program-inputs.json"),
      ("interval-collect", "input-manifest.json", "interval/input-manifest.json")
    ],
    formalInputs := ["exchange/desugar_export/interval/range-expectations.json"],
    bundleInputs := [
      "desugar/named-programs-interval",
      "desugar/independent-program-interval",
      "interval/identity",
      "interval/manifest/manifest-interval",
      "interval/range/interval",
      "interval/vm"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "interval",
      "--formal-root", "$SANDBOX",
      "--output", "$OUT/comparison",
      "--source-dir", "$SANDBOX/interval/identity",
      "--rust-dir", "$SANDBOX/interval/programs",
      "--rust-dir", "$SANDBOX/interval/identity",
      "--rust-dir", "$SANDBOX/interval/manifest/manifest-interval",
      "--rust-dir", "$SANDBOX/interval/range/interval",
      "--rust-dir", "$SANDBOX/interval/vm/original",
      "--rust-dir", "$SANDBOX/interval/vm/instrumented",
      "--rust-dir", "$SANDBOX/interval/vm/range/original",
      "--rust-dir", "$SANDBOX/interval/vm/range/instrumented",
      "--rust-dir", "$SANDBOX/interval/vm/shifts/original",
      "--rust-dir", "$SANDBOX/interval/vm/shifts/instrumented",
      "--vm-dir", "$SANDBOX/interval/vm",
      "--cli", "$CLI",
      "--executable", "$FORMAL/.lake/build/bin/intervalDiff"
    ],
    cwdRole := "sandbox" },
  { name := "interval-manifest", category := "full-compare", memoryClass := .high,
    dependsOn := [
      "build-formalSuite", "build-intervalDiff",
      "interval-collect", "interval",
      "batch-profile-g2", "range-sources", "range-budget", "range-known-differences"
    ],
    requiredLeanBins := [binFormalSuiteManifest, binIntervalDiff],
    upstreamArtifactSpecs := [
      ("interval-collect", "programs", "interval/programs"),
      ("interval-collect", "program-inputs.json", "interval/program-inputs.json"),
      ("interval-collect", "input-manifest.json", "interval/input-manifest.json"),
      ("interval", "comparison", "interval/comparison"),
      ("batch-profile-g2", "g2-exchange-results.json", "desugar/batch3/g2-exchange-results.json"),
      ("range-sources", "summary.json", "desugar/range-source-comparison/summary.json"),
      ("range-budget", "summary.json", "desugar/range-budget-comparison/summary.json"),
      ("range-known-differences", "summary.json", "desugar/range-known-differences/summary.json")
    ],
    formalInputs := [
      "exchange/desugar_export/range-sources/report-expected.json"
    ],
    processorInputs := [
      "crates/benitoite-cli/tests/desugar_export/range-sources/expected.json",
      "crates/benitoite-cli/tests/desugar_export/range-budget/expected.json"
    ],
    bundleInputs := [
      "coverage-source",
      "desugar/named-programs-corpus.json",
      "desugar/independent-program-corpus.json",
      "desugar/batch3/g2",
      "desugar/named-programs-interval",
      "desugar/independent-program-interval",
      "interval/identity",
      "interval/manifest/manifest-interval",
      "interval/range/interval",
      "interval/vm"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := [
      "interval-manifest",
      "--formal-root", "$SANDBOX",
      "--processor-root", "$SANDBOX/processor",
      "--coverage-dir", "$SANDBOX/coverage-source",
      "--desugar-dir", "$SANDBOX/desugar",
      "--interval-dir", "$SANDBOX/interval",
      "--executable", "$FORMAL/.lake/build/bin/intervalDiff",
      "--output", "$OUT"
    ],
    cwdRole := "sandbox" },
  { name := "proof-recheck", category := "full-compare", memoryClass := .standard,
    dependsOn := ["build-formalSuite", "build-surfaceCheck", "build-surfaceCheckAll", "proof-rust-build"],
    requiredLeanBins := [binFormalSuiteGroup4Proof, binSurfaceCheck, binSurfaceCheckAll],
    requiredRustBins := [binAnswerer],
    formalInputs := ["Benitoite/Exchange/standard/catalog.json"],
    usesProofConfig := true,
    cmdTemplate := "$SUITE",
    argsTemplate := ["proof-recheck", "--formal-root", "$SANDBOX", "--solver", "$SOLVER", "--output", "$OUT"],
    cwdRole := "sandbox" }
]

/--
Per-input diagnostic program shard stages.
The `full` profile uses `program-desugar`, `program-builtins`, and
`program-coverage` as full-corpus gates rather than running unfiltered per-input shards on
excluded/outside/empty rows; these stages remain available for targeted local runs.
-/
def localComparisonStages : List StageSpec := [
  { name := "desugar", category := "local-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-desugarDiff"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binDesugarDiff],
    slicedInputs := [(expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-shard", "--formal-root", "$SANDBOX", "--stage", "desugar", "--desugar", "$SANDBOX/desugar", "--work", "$OUT/work", "--output", "$OUT/report.json", "--per-case-timeout", "$PER_CASE_TIMEOUT"],
    cwdRole := "sandbox" },
  { name := "builtins", category := "local-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-builtinCheck"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binBuiltinCheck],
    slicedInputs := [(expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-shard", "--formal-root", "$SANDBOX", "--stage", "builtins", "--desugar", "$SANDBOX/desugar", "--work", "$OUT/work", "--output", "$OUT/report.json", "--per-case-timeout", "$PER_CASE_TIMEOUT"],
    cwdRole := "sandbox" },
  { name := "coverage-program", category := "local-compare", memoryClass := .high,
    dependsOn := ["build-formalSuite", "build-coverageProgramDiff"],
    requiredLeanBins := [binFormalSuiteGroup3Programs, binCoverageProgramDiff],
    slicedInputs := [(expectationsPath, .expectationOutOfScope)],
    formalInputs := [
      "Benitoite/Exchange/standard/catalog.json",
      "scripts/check/fixtures/formal-surface-expectations.json"
    ],
    bundleInputs := [
      "desugar/named-programs-corpus.json",
      "desugar/named-programs-builtins.json",
      "desugar/named-programs-stdlib.json",
      "desugar/named-programs-coverage.json"
    ],
    cmdTemplate := "$SUITE",
    argsTemplate := ["program-shard", "--formal-root", "$SANDBOX", "--stage", "coverage-program", "--desugar", "$SANDBOX/desugar", "--work", "$OUT/work", "--output", "$OUT/report.json", "--per-case-timeout", "$PER_CASE_TIMEOUT"],
    cwdRole := "sandbox" }
]

/--
Independent mandatory list of all 89 full-profile non-export stages (85 gates + `surface-all` +
`budget-whole-inner` + per-case `coverage`/`coverage-views`; the 3 local program shard stages
`desugar`/`builtins`/`coverage-program` live in `localComparisonStages` and the 12 export stages
live in `exportStages`). Used by `stagesForProfile "full"` and `Finalize.verifyPlanCompleteness`.
-/
def mandatoryFullStages : List String := [
  -- Build stages (11)
  "lean-build", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff",
  "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll",
  "build-intervalDiff", "proof-rust-build", "bundle-solver-build", "build-cli",
  -- Rust static checks & unit tests (3)
  "proof-rust-clippy", "proof-rust-test", "formal-check-test",
  -- Coverage comparisons (4)
  "coverage-total", "coverage-view-total", "coverage", "coverage-views",
  -- Standard bundle & resource preparation/comparison (17)
  "standard-check-1", "standard-check-2", "standard-check-3", "standard-check-4",
  "standard-check-5", "standard-check-6", "standard-check-7", "standard-check-8",
  "standard-list-contrast-3", "standard-refinement-contrast-4",
  "standard-bundle-retry", "standard-bundle-retry-real-1", "standard-bundle-retry-real-3",
  "standard-bundle-retry-real-4", "standard-preparation", "resource-preparation", "resource-compare",
  -- Regex NFA against the Lean model (1)
  "regex-nfa",
  -- Independent exchange, proof, and axiom checks (16)
  "width-independent", "named-independent", "extensible-independent", "try-independent",
  "batch2-independent", "batch3-independent", "batch4-independent", "range-independent",
  "certificate-scan", "proof-recheck", "record-projection",
  "certificate-scan-axioms", "record-projection-axioms", "refinement-axioms", "check-axioms",
  "batch5",
  -- Program desugar/builtins/coverage, named, batch3, at, entry (29)
  "p1-scope", "program-desugar", "program-builtins", "program-coverage",
  "result-annotations", "named-accessor-range",
  "at-entry", "at-runtime", "entry-acceptance", "refinement-plain",
  "batch-profile-b3", "batch-profile-blocks", "batch-profile-g2", "batch-profile-g3",
  "batch-profile-k3", "batch-profile-k4", "batch-profile-m1", "batch-profile-t3",
  "named-input-named-types", "named-input-named-declarations", "named-input-named-calls",
  "named-input-named-static-calls", "named-input-named-positional-holes",
  "named-input-named-annotation-only", "named-input-independent-program",
  "named-input-extensible-package", "named-input-generated-record-property",
  "named-input-checked-index-replay", "named-final",
  -- Surface-all, range, budget, interval (8)
  "surface-all", "range-sources", "range-budget", "range-known-differences",
  "budget-whole-inner", "interval-collect", "interval", "interval-manifest"
]

-- Unported placeholder stages keep the full `formalSuite` root: they run
-- the entry point's rejection stub, which has no owning submodule.
private def mkUnportedStage (stageName : String) : StageSpec :=
  { name := stageName
    category := "full-compare"
    dependsOn := ["build-formalSuite"]
    requiredLeanBins := [binFormalSuite]
    cmdTemplate := "$SUITE"
    argsTemplate := ["unported", "--stage", stageName]
    cwdRole := "formal" }

/-- Complete deduplicated list of every known stage name across export, fast, full, local, and mandatory lists. -/
def allKnownStageNames : List String :=
  ((exportStages.map (·.name)) ++ (fastStages.map (·.name)) ++
   (fullOnlyStages.map (·.name)) ++ (localComparisonStages.map (·.name)) ++
   mandatoryFullStages).eraseDups

def stagesForProfile (profile : String) : List StageSpec :=
  match profile with
  | "fast" => fastStages
  | "local" =>
    let reqNames := ["lean-build", "build-formalSuite", "build-desugarDiff", "build-builtinCheck", "build-coverageProgramDiff"]
    let reqBuilds := (fastStages ++ fullOnlyStages).filter fun s => reqNames.contains s.name
    reqBuilds ++ localComparisonStages
  | "full" =>
    let defined := fastStages ++ fullOnlyStages
    let definedNames := defined.map (·.name)
    let missingSpecs := (mandatoryFullStages.filter (fun s => !definedNames.contains s)).map mkUnportedStage
    defined ++ missingSpecs
  | _ => fastStages

end FormalPlan.Catalog
