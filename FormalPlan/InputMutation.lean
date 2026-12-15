/-
Input-mutation (tamper) tests for nine mutations across eight stages
(`certificate-scan`, `proof-recheck`, `range-sources`, `surface-all`, `named-final`
(two mutations), `interval-collect`, `interval`, and `interval-manifest`), run with
the Lean executables alone.

For each registered mutation: the stage's declared inputs are staged into a sandbox
(`stageCatalogSandbox`, from the catalog's formal/processor/bundle inputs), the Lean
stage is run on the unmodified copy as a control (must pass), the same fact the
registered mutation breaks is then altered in the sandbox copy, and the stage is run
again (must fail with the stage's own error text for that fact). The staged inputs are
hardlinks into the real formal/processor trees, the bundle, and (for `named-final`)
the `--staged` originals, so the SHA-256 of every staged real input is taken before
the control run and verified unchanged after the mutation run (and, for `named-final`,
after the mutated report has been restored from the staged original); a changed real
input fails that mutation and the changed paths are reported. Exit 0 means every
selected mutation was detected that way and no real input changed. The `named-final`
mutations additionally stage the upstream stage reports from a `--staged` directory,
and the `interval-manifest` mutation first runs the upstream preparation stages into
the sandbox, exactly as a full run would have produced them.

Usage: formalPlan input-mutation-test --bundle <dir> --work <dir>
  [--store <dir>] [--cargo-target <dir>] [--staged <dir>] [--only <stage>...]
Exit codes: 0 = every selected mutation detected, 1 = a control failed, a mutation
was not detected for the registered reason, or a staged real input changed,
2 = CLI/structural/IO error.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalPlan.Catalog

namespace FormalPlan.InputMutation
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process

/-- The registered input mutations: `(stage, spec)` pairs. -/
def mutationSpecs : List (String × String) := [
  ("certificate-scan", "stale-checkinfer"),
  ("proof-recheck", "corrupt-catalog"),
  ("range-sources", "flip-rust-observed"),
  ("surface-all", "tamper-expectations"),
  ("named-final", "tamper-proof-report"),
  ("named-final", "tamper-desugar-report"),
  ("interval-collect", "corrupt-interval-header"),
  ("interval", "tamper-rust-interval-body"),
  ("interval-manifest", "tamper-input-manifest")
]

/-- The failure each mutation must produce: `(reason label, required output texts)`.
    Each text is one of the stage's own error messages for the mutated fact, so a
    failure for any other cause never counts as detection. The `interval` mutation
    additionally requires the report JSON's `"matched":false` marker, which
    distinguishes the analysis mismatch (exit 1 with a mismatched report) from an
    unreadable-input failure (exit 2). -/
def inputMutationReason? (stage spec : String) : Option (String × List String) :=
  match stage, spec with
  | "certificate-scan", "stale-checkinfer" =>
    some ("certificate-scan-generation-mismatch",
      ["gen-cert-scan: CertificateDraftInfer.lean differs from generated rules"])
  | "proof-recheck", "corrupt-catalog" =>
    some ("standard-table-identity-mismatch",
      ["[return-initial]: exit=2 (expected 0): surfaceCheck: corpus standard table identity mismatch"])
  | "range-sources", "flip-rust-observed" =>
    some ("rust-acceptance-mismatch", ["range-sources/host-one: acceptance mismatch"])
  | "surface-all", "tamper-expectations" =>
    some ("unexpected-rust-judgment",
      ["effect_violation.bnt\",\"kind\":\"program\",\"name\":null}: approved difference rust judgment mismatch"])
  | "named-final", "tamper-proof-report" =>
    some ("surface-scope-mismatch",
      ["named-final: shard excluded/outside input (golden, testdata/acceptance/adt_list_sum.bnt) has non-null surface run"])
  | "named-final", "tamper-desugar-report" =>
    some ("desugar-count-mismatch",
      ["named-final: staged program-desugar failed: golden: desugar programs: expected"])
  | "interval-collect", "corrupt-interval-header" =>
    some ("interval-header-mismatch",
      ["interval-manifest.json: source headers differ ({\"excludedModuleKinds\":[\"Prelude\",\"Stdlib\"],\"kind\":\"interval-source-manifest\",\"scope\":\"sourceModules\",\"version\":999}"])
  | "interval", "tamper-rust-interval-body" =>
    some ("interval-body-mismatch",
      ["[interval:source-point] expected exit 0, got 1", "\"matched\":false"])
  | "interval-manifest", "tamper-input-manifest" =>
    some ("input-manifest-hash-mismatch",
      ["export input hash differs: coverage/batch4-integer/accepted-builtins.json"])
  | _, _ => none

private def hasSub (text sub : String) : Bool :=
  (text.splitOn sub).length > 1

structure Ctx where
  roots : RepoRoots
  planExe : System.FilePath
  suiteExe : System.FilePath
  bundle : System.FilePath
  work : System.FilePath
  storeOpt : Option System.FilePath
  cargoTargetOpt : Option System.FilePath
  stagedOpt : Option System.FilePath

private def findCatalogStage? (stageName : String) : Option FormalPlan.Catalog.StageSpec :=
  (FormalPlan.Catalog.stagesForProfile "full").find? (·.name == stageName)

/-- Expand a catalog stage's command template with explicit variables, rejecting
    any unexpanded `$` placeholder so the exact catalog command is executed. -/
private def expandCatalogStageCmd (stageName : String) (vars : List (String × String)) :
    IO (String × Array String) := do
  let some spec := findCatalogStage? stageName
    | throw (IO.userError s!"input-mutation-test: stage '{stageName}' not found in the catalog")
  let sub (s : String) : IO String := do
    let out := vars.foldl (init := s) fun acc (k, v) => acc.replace k v
    if out.contains '$' then
      throw (IO.userError s!"input-mutation-test [{stageName}]: unexpanded template placeholder in '{out}'")
    return out
  let cmd ← sub spec.cmdTemplate
  let args ← (spec.argsTemplate.toArray).mapM sub
  return (cmd, args)

/-- Stage one declared input (file or directory tree) by hardlink, falling back to copy. -/
private def stageOneInput (src dst : System.FilePath) : IO Unit := do
  if !(← src.pathExists) then
    throw (IO.userError s!"input-mutation-test: declared input missing: {src}")
  if (← src.isDir) then
    mirrorTree src dst
  else
    hardlinkOrCopy src dst

/-- Stage every formal/processor/bundle input the catalog declares for `stageName`. -/
private def stageCatalogSandbox (stageName : String) (roots : RepoRoots)
    (bundleDir? : Option System.FilePath) (sandboxDir : System.FilePath) : IO Unit := do
  let some spec := findCatalogStage? stageName
    | throw (IO.userError s!"input-mutation-test: stage '{stageName}' not found in the catalog")
  IO.FS.createDirAll sandboxDir
  for rel in spec.formalInputs do
    stageOneInput (roots.formal / rel) (sandboxDir / rel)
  for rel in spec.processorInputs do
    stageOneInput (roots.processor / rel) (sandboxDir / "processor" / rel)
  if !spec.bundleInputs.isEmpty then
    let some bDir := bundleDir?
      | throw (IO.userError s!"input-mutation-test [{stageName}]: catalog requires bundle inputs but --bundle was omitted")
    for rel in spec.bundleInputs do
      stageOneInput (bDir / rel) (sandboxDir / rel)

/-- The real paths `stageCatalogSandbox` stages (hardlinks) for `stageNames`:
    every formal, processor, and bundle input those stages declare. -/
private def catalogRealInputs (ctx : Ctx) (stageNames : List String) :
    IO (List System.FilePath) := do
  let mut out : List System.FilePath := []
  for stageName in stageNames do
    let some spec := findCatalogStage? stageName
      | throw (IO.userError s!"input-mutation-test: stage '{stageName}' not found in the catalog")
    for rel in spec.formalInputs do
      out := out ++ [ctx.roots.formal / rel]
    for rel in spec.processorInputs do
      out := out ++ [ctx.roots.processor / rel]
    for rel in spec.bundleInputs do
      out := out ++ [ctx.bundle / rel]
  return out

/-- Hash one real input file, recording an unreadable or missing path as a sentinel
    entry instead of throwing, so the after-run snapshot can report it as changed. -/
private def hashInputFile (p : System.FilePath) : IO (String × Nat × String) := do
  try
    let (sz, sha) ← FormalCore.Crypto.Sha256.hashFile p
    return (p.toString, sz, sha)
  catch _ =>
    return (p.toString, 0, "<unreadable>")

/-- Snapshot `(path, bytes, sha256)` for every regular file under or named by
    `inputs`, sorted by path with duplicates removed. Directory inputs are walked
    recursively. A path that cannot be read is recorded with the `<unreadable>`
    sentinel and a missing path with `<missing>`, never by throwing. -/
def snapshotInputs (inputs : List System.FilePath) :
    IO (Array (String × Nat × String)) := do
  let mut entries : Array (String × Nat × String) := #[]
  for root in inputs do
    if !(← root.pathExists) then
      entries := entries.push (root.toString, 0, "<missing>")
    else if (← root.isDir) then
      try
        let files ← walkRegularFiles root
        for rel in files do
          entries := entries.push (← hashInputFile (root / rel))
      catch _ =>
        entries := entries.push (root.toString, 0, "<unreadable>")
    else
      entries := entries.push (← hashInputFile root)
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  let mut out : Array (String × Nat × String) := #[]
  for e in sorted do
    if out.isEmpty || out.back!.1 != e.1 then
      out := out.push e
  return out

/-- The paths whose `(bytes, sha256)` entry differs between two snapshots, or that
    appear in only one of them, sorted by path. -/
def changedInputPaths (before after : Array (String × Nat × String)) : List String :=
  let toMap (xs : Array (String × Nat × String)) : Std.HashMap String (Nat × String) :=
    xs.foldl (init := ({} : Std.HashMap String (Nat × String)))
      fun m (p, sz, sha) => m.insert p (sz, sha)
  let beforeMap := toMap before
  let afterMap := toMap after
  let changedBefore := before.toList.filterMap fun (p, sz, sha) =>
    if afterMap[p]? != some (sz, sha) then some p else none
  let added := after.toList.filterMap fun (p, _, _) =>
    if (beforeMap[p]?).isSome then none else some p
  ((changedBefore ++ added).toArray.qsort (· < ·)).toList

/-- Re-snapshot `inputs` and report every path that changed since `before`.
    A non-empty result means a stage wrote through a sandbox hardlink into a real
    input tree, the bundle, or a `--staged` original. -/
private def checkInputsUnchanged (stage spec : String) (inputs : List System.FilePath)
    (before : Array (String × Nat × String)) : IO (List String) := do
  let after ← snapshotInputs inputs
  let changed := changedInputPaths before after
  if !changed.isEmpty then
    (← IO.getStderr).putStrLn
      s!"input-mutation-test [{stage}/{spec}]: INPUT_CHANGED: staged real inputs changed during the test: {changed}"
  return changed

/-- Write `content` to `p` after unlinking any existing hardlink, so staged source
    files (hardlinks into the real trees) are never mutated. -/
private def writeUnlinked (p : System.FilePath) (content : String) : IO Unit := do
  if let some par := p.parent then IO.FS.createDirAll par
  if (← p.pathExists) then IO.FS.removeFile p
  IO.FS.writeFile p content

private def resolveCargoExe (ctx : Ctx) (kind : String) : IO System.FilePath := do
  let base : System.FilePath ← match ctx.cargoTargetOpt with
    | some p => pure p
    | none =>
      match ← IO.getEnv "CARGO_TARGET_DIR" with
      | some s =>
        if !s.isEmpty then pure (System.FilePath.mk s)
        else match ctx.storeOpt with
          | some st => pure (st / "cargo-target")
          | none => throw (IO.userError "input-mutation-test requires --cargo-target, CARGO_TARGET_DIR, or --store")
      | none =>
        match ctx.storeOpt with
        | some st => pure (st / "cargo-target")
        | none => throw (IO.userError "input-mutation-test requires --cargo-target, CARGO_TARGET_DIR, or --store")
  let procPrefix := ctx.roots.processor.toString ++ "/"
  if base.toString == ctx.roots.processor.toString || base.toString.startsWith procPrefix then
    throw (IO.userError s!"input-mutation-test refused Cargo target inside the processor tree: {base}")
  let candidates : List System.FilePath := match kind with
    | "solver" => [
        base / "formal-exchange" / "debug" / "examples" / "answer_proof_queries",
        base / "debug" / "examples" / "answer_proof_queries"]
    | _ => [
        base / "formal-cli" / "debug" / "benitoite",
        base / "debug" / "benitoite"]
  let mut found? : Option System.FilePath := none
  for cand in candidates do
    if found?.isNone && (← cand.pathExists) then found? := some cand
  match found? with
  | some p => return p
  | none => throw (IO.userError
      s!"input-mutation-test: {kind} executable not found under {base}; build it first")

private def baseEnv (ctx : Ctx) : Array (String × Option String) := #[
  ("BENITOITE_REPO", some ctx.roots.processor.toString),
  ("BENITOITE_FORMAL_REPO", some ctx.roots.formal.toString)
]

structure StageRun where
  exitCode : Nat
  elapsedMs : Nat
  stdout : String
  stderr : String

private def runStage (label : String) (cmd : String) (args : Array String)
    (cwd : System.FilePath) (env : Array (String × Option String))
    (logFile : System.FilePath) : IO StageRun := do
  let t0 ← IO.monoMsNow
  let r ← runSimple { cmd, args, cwd := some cwd, env }
  let t1 ← IO.monoMsNow
  if let some par := logFile.parent then IO.FS.createDirAll par
  IO.FS.writeFile logFile
    (s!"exit={r.exitCode} elapsedMs={t1 - t0}\n--- stdout ---\n{r.stdout}\n--- stderr ---\n{r.stderr}")
  IO.println s!"input-mutation-test [{label}]: exit={r.exitCode} ({t1 - t0}ms)"
  return { exitCode := r.exitCode, elapsedMs := t1 - t0, stdout := r.stdout, stderr := r.stderr }

private def runCatalogStage (ctx : Ctx) (stage : String) (sandbox outDir : System.FilePath)
    (vars : List (String × String)) (extraArgs : Array String)
    (cwd : System.FilePath) (env : Array (String × Option String)) (logFile : System.FilePath) :
    IO StageRun := do
  ensureFreshDir outDir
  let (cmd, baseArgs) ← expandCatalogStageCmd stage vars
  runStage stage cmd (baseArgs ++ extraArgs) cwd env logFile

private def runSuiteArgs (ctx : Ctx) (label : String) (args : Array String)
    (cwd : System.FilePath) (logFile : System.FilePath) : IO StageRun :=
  runStage label ctx.suiteExe.toString args cwd (baseEnv ctx) logFile

private def mustPass (label : String) (r : StageRun) : IO Unit := do
  if r.exitCode != 0 then
    throw (IO.userError s!"input-mutation-test [{label}]: preparation failed with exit {r.exitCode}:\n{r.stderr}\n{r.stdout}")

structure SpecResult where
  stage : String
  spec : String
  label : String
  needles : List String
  controlExit : Nat
  controlMs : Nat
  mutatedExit : Nat
  mutatedMs : Nat
  detected : Bool
  changedInputs : List String

/-- A mutation passes only when its control passed, the mutated run failed for the
    registered reason, and no staged real input changed during its test. -/
private def specPassed (r : SpecResult) : Bool :=
  r.controlExit == 0 && r.detected && r.changedInputs.isEmpty

private def toJsonResult (r : SpecResult) : Json := Json.mkObj [
  ("stage", Json.str r.stage),
  ("spec", Json.str r.spec),
  ("label", Json.str r.label),
  ("needle", Json.str (r.needles.headD "")),
  ("needles", Json.arr (r.needles.map Json.str).toArray),
  ("controlExit", toJson r.controlExit),
  ("controlPassed", Json.bool (r.controlExit == 0)),
  ("controlMs", toJson r.controlMs),
  ("mutatedExit", toJson r.mutatedExit),
  ("mutatedMs", toJson r.mutatedMs),
  ("detected", Json.bool r.detected),
  ("changedInputs", Json.arr (r.changedInputs.map Json.str).toArray),
  ("inputsUnchanged", Json.bool r.changedInputs.isEmpty),
  ("passed", Json.bool (specPassed r))
]

private def judge (stage spec label : String) (needles : List String)
    (control mutated : StageRun) : SpecResult :=
  let output := mutated.stdout ++ "\n" ++ mutated.stderr
  let detected := mutated.exitCode != 0 && needles.all (hasSub output)
  { stage, spec, label, needles,
    controlExit := control.exitCode, controlMs := control.elapsedMs,
    mutatedExit := mutated.exitCode, mutatedMs := mutated.elapsedMs,
    detected, changedInputs := [] }

/-- Run one spec against an already staged sandbox: control first (must pass), then
    `mutate` is applied to the sandbox copy and the stage must fail for every text in
    `needles`. -/
private def runSpecWithControl (ctx : Ctx) (stage spec : String) (label : String)
    (needles : List String) (realInputs : List System.FilePath)
    (beforeInputs : Array (String × Nat × String))
    (sandbox : System.FilePath)
    (runOnce : System.FilePath → String → IO StageRun)
    (mutate : IO Unit) : IO SpecResult := do
  let dir := ctx.work / stage / spec
  IO.FS.createDirAll dir
  let control ← runOnce (dir / "control-out") "control"
  mutate
  let mutated ← runOnce (dir / "mutated-out") "mutated"
  let changed ← checkInputsUnchanged stage spec realInputs beforeInputs
  let res := { judge stage spec label needles control mutated with changedInputs := changed }
  if specPassed res then
    IO.println s!"input-mutation-test [{stage}/{spec}]: DETECTED (reason={label})"
  else if res.controlExit != 0 then
    (← IO.getStderr).putStrLn
      s!"input-mutation-test [{stage}/{spec}]: CONTROL_FAILED (exit {res.controlExit}); mutation not judged"
  else if !res.changedInputs.isEmpty then
    (← IO.getStderr).putStrLn
      s!"input-mutation-test [{stage}/{spec}]: FAILED (staged real inputs changed: {res.changedInputs})"
  else
    (← IO.getStderr).putStrLn
      s!"input-mutation-test [{stage}/{spec}]: NOT_DETECTED (mutated exit {res.mutatedExit}, expected reason={label})"
  return res

private def replaceOnce (stage spec what : String) (orig mutated : String) : IO String := do
  if mutated == orig then
    throw (IO.userError s!"input-mutation-test [{stage}/{spec}]: mutation target not found: {what}")
  return mutated

private def runCertificateScanSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "certificate-scan"; let spec := "stale-checkinfer"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx [stage]
  let beforeInputs ← snapshotInputs realInputs
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots none sandbox
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$PLAN", ctx.planExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$OUT", outDir.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "Benitoite/Release/Refinement/Surface/CheckInfer.lean"
    let orig ← IO.FS.readFile (sandbox / rel)
    let mutated ← replaceOnce stage spec "joinType q certs in CheckInfer.lean" orig
      (orig.replace "joinType q certs" "joinTypeTampered q certs")
    writeUnlinked (sandbox / rel) mutated

private def runProofRecheckSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "proof-recheck"; let spec := "corrupt-catalog"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx [stage]
  let beforeInputs ← snapshotInputs realInputs
  let solver ← resolveCargoExe ctx "solver"
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots none sandbox
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$SOLVER", solver.toString),
      ("$OUT", outDir.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "Benitoite/Exchange/standard/catalog.json"
    let doc ← readFileStrict (sandbox / rel)
    let mutDoc := doc.setObjVal! "tamperedCatalogMarker" (Json.bool true)
    writeUnlinked (sandbox / rel) (mutDoc.compress ++ "\n")

private def runRangeSourcesSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "range-sources"; let spec := "flip-rust-observed"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx [stage]
  let beforeInputs ← snapshotInputs realInputs
  let cli ← resolveCargoExe ctx "cli"
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$CLI", cli.toString),
      ("$OUT", outDir.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "desugar/range-sources/rust-observed.json"
    let doc ← readFileStrict (sandbox / rel)
    let rows ← match doc with
      | .arr xs => pure xs
      | _ => throw (IO.userError "input-mutation-test [range-sources]: rust-observed.json must be a JSON array")
    if rows.isEmpty then
      throw (IO.userError "input-mutation-test [range-sources]: rust-observed.json is empty")
    let row0 := rows[0]!
    let oldAcc ← IO.ofExcept (reqBool row0 "accepted" "rust-observed[0]")
    let newRows := rows.set! 0 (row0.setObjVal! "accepted" (Json.bool (!oldAcc)))
    writeUnlinked (sandbox / rel) ((Json.arr newRows).pretty ++ "\n")

private def runSurfaceAllSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "surface-all"; let spec := "tamper-expectations"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx [stage]
  let beforeInputs ← snapshotInputs realInputs
  let solver ← resolveCargoExe ctx "solver"
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  -- Same sample filter the former mutation test used: the tampered row is in the
  -- sample, and the stage code path (comparison against the expectations) is the
  -- same; the full corpus is the full comparison's own run.
  let sampleKeys : Array (String × String) := #[
    ("golden", "testdata/acceptance/adt_list_sum.bnt"),
    ("golden", "testdata/acceptance/deep_tail_recursion.bnt"),
    ("golden", "testdata/acceptance/effect_violation.bnt"),
    ("golden", "testdata/concurrency/c12-all-results.bnt"),
    ("golden", "testdata/modules/c11-no-main"),
    ("golden", "testdata/warnings/width-arithmetic.bnt"),
    ("random", "random-0.bnt")
  ]
  let fkPath := ctx.work / stage / "filter-keys.txt"
  if let some par := fkPath.parent then IO.FS.createDirAll par
  IO.FS.writeFile fkPath (String.intercalate "\n" (sampleKeys.toList.map fun (g, n) => s!"{g}/{n}") ++ "\n")
  let extra : Array String := #[
    "--filter-keys", fkPath.toString,
    "--proof-steps", "100000",
    "--proof-multiplier", "10",
    "--max-rounds", "2"]
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$SOLVER", solver.toString),
      ("$OUT", outDir.toString)] extra sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "scripts/check/fixtures/formal-surface-expectations.json"
    let expDoc ← readFileStrict (sandbox / rel)
    let arr ← match expDoc with
      | .arr xs => pure xs
      | _ => throw (IO.userError "input-mutation-test [surface-all]: expectations must be an array")
    let mut changed := false
    let mut newArr : Array Json := Array.mkEmpty arr.size
    for r in arr do
      if (r.getObjVal? "key" >>= (·.getObjValAs? String "input")).toOption == some "testdata/acceptance/effect_violation.bnt" &&
         (r.getObjVal? "key" >>= (·.getObjValAs? String "kind")).toOption == some "program" then
        let rustObj ← IO.ofExcept (reqField r "rust" "expectation")
        let locObj ← IO.ofExcept (reqField rustObj "location" "expectation.rust")
        let oldEnd ← IO.ofExcept (reqNat locObj "end" "expectation.rust.location")
        let newLoc := locObj.setObjVal! "end" (toJson (oldEnd + 1))
        let newRust := rustObj.setObjVal! "location" newLoc
        changed := true
        newArr := newArr.push (r.setObjVal! "rust" newRust)
      else
        newArr := newArr.push r
    if !changed then
      throw (IO.userError "input-mutation-test [surface-all]: tamper target row not found")
    writeUnlinked (sandbox / rel) ((Json.arr newArr).pretty ++ "\n")

private def namedFinalScalarRels : List String := [
  "desugar/report.json",
  "desugar/builtin-report.json",
  "desugar/named-programs-coverage-report.json",
  "coverage-source/report.json",
  "coverage-source/future-report.json",
  "desugar/batch3/k3-exchange-results.json",
  "desugar/batch3/k4-exchange-results.json",
  "desugar/batch3/m1-exchange-results.json",
  "desugar/batch3/t3-exchange-results.json"
] ++ (["named-types", "named-declarations", "named-calls", "named-static-calls",
       "named-positional-holes", "named-annotation-only", "independent-program",
       "extensible-package", "generated-record-property", "checked-index-replay"].map fun st =>
  s!"desugar/{st}-surfaceCheck-report.json")

private def runNamedFinalSpecs (ctx : Ctx) : IO (List SpecResult) := do
  let stage := "named-final"
  let some stagedDir := ctx.stagedOpt
    | throw (IO.userError "input-mutation-test [named-final]: requires --staged <dir> with the staged upstream reports")
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  stageOneInput (stagedDir / "desugar" / "p1-scope") (sandbox / "desugar" / "p1-scope")
  for rel in namedFinalScalarRels do
    stageOneInput (stagedDir / rel) (sandbox / rel)
  let hasShards ← (stagedDir / "desugar" / "surface-check" / "shards").isDir
  let catalogInputs ← catalogRealInputs ctx [stage]
  let stagedInputs : List System.FilePath :=
    [stagedDir / "desugar" / "p1-scope"] ++
    namedFinalScalarRels.map (fun rel : String => stagedDir / rel) ++
    [if hasShards then stagedDir / "desugar" / "surface-check" / "shards"
     else stagedDir / "desugar" / "surface-check"]
  let realInputs := catalogInputs ++ stagedInputs
  let beforeInputs ← snapshotInputs realInputs
  let shardFileRef ← IO.mkRef (none : Option (System.FilePath × System.FilePath))
  if hasShards then
    stageOneInput (stagedDir / "desugar" / "surface-check" / "shards")
      (sandbox / "desugar" / "surface-check" / "shards")
  else
    stageOneInput (stagedDir / "desugar" / "surface-check") (sandbox / "desugar" / "surface-check")
  let sandboxEnv : Array (String × Option String) := #[
    ("BENITOITE_REPO", some (sandbox / "processor").toString),
    ("BENITOITE_FORMAL_REPO", some sandbox.toString)
  ]
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$OUT", outDir.toString)] #[] sandbox sandboxEnv
      (ctx.work / stage / s!"{which}.log")
  let dir := ctx.work / stage
  IO.FS.createDirAll dir
  let control ← runOnce (dir / "control-out") "control"
  let mut results : List SpecResult := []
  -- Spec 1: first active input gains an outside name in its surface report.
  let some (label1, needles1) := inputMutationReason? stage "tamper-proof-report"
    | throw (IO.userError "internal: missing mutation registration")
  let mutateProofReport : IO Unit := do
    let mut candidates : List (System.FilePath × System.FilePath) := []
    if hasShards then
      let sRoot := sandbox / "desugar" / "surface-check" / "shards"
      let entries := (← sRoot.readDir).qsort (fun a b => a.fileName < b.fileName)
      for e in entries do
        if (← e.path.isDir) then
          let sp := e.path / "surface-report.json"
          if (← sp.pathExists) then
            candidates := candidates ++ [(sp, stagedDir / "desugar" / "surface-check" / "shards" / e.fileName / "surface-report.json")]
    else
      candidates := [(sandbox / "desugar" / "surface-check" / "proof-report.json",
        stagedDir / "desugar" / "surface-check" / "proof-report.json")]
    let mut targetP? : Option (System.FilePath × System.FilePath) := none
    let mut targetDoc? : Option Json := none
    let mut targetIdx : Nat := 0
    for (p, stagedP) in candidates do
      if targetP?.isSome then break
      let doc ← readFileStrict p
      let inps ← IO.ofExcept (reqArr doc "inputs" "surface report")
      for i in [:inps.size] do
        let row := inps[i]!
        let rustExcl ← IO.ofExcept (reqArr row "rustExcluded" "surface report input")
        let outs ← IO.ofExcept (reqArr row "outsideNames" "surface report input")
        if rustExcl.isEmpty && outs.isEmpty then
          targetP? := some (p, stagedP)
          targetDoc? := some doc
          targetIdx := i
          break
    match targetP?, targetDoc? with
    | some (tp, stagedTp), some tDoc =>
      let inps ← IO.ofExcept (reqArr tDoc "inputs" "surface report")
      let mutRow := inps[targetIdx]!.setObjVal! "outsideNames" (Json.arr #[Json.str "Tampered.outside"])
      let newDoc := tDoc.setObjVal! "inputs" (Json.arr (inps.set! targetIdx mutRow))
      shardFileRef.modify (fun _ => some (tp, stagedTp))
      writeUnlinked tp (newDoc.pretty ++ "\n")
    | _, _ =>
      throw (IO.userError "input-mutation-test [named-final]: no active input in the surface reports")
  let mutated1 ←
    try
      mutateProofReport
      let r ← runOnce (dir / "tamper-proof-report-out") "tamper-proof-report"
      pure (some r)
    catch e =>
      (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-proof-report]: mutation setup failed: {e}"
      pure none
  let res1 : SpecResult ←
    match mutated1 with
    | some r1 =>
      let res := judge stage "tamper-proof-report" label1 needles1 control r1
      if res.controlExit == 0 && res.detected then
        IO.println s!"input-mutation-test [named-final/tamper-proof-report]: DETECTED (reason={label1})"
      else if res.controlExit != 0 then
        (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-proof-report]: CONTROL_FAILED (exit {res.controlExit})"
      else
        (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-proof-report]: NOT_DETECTED (expected reason={label1})"
      pure res
    | none =>
      pure {
        stage := stage, spec := "tamper-proof-report", label := label1, needles := needles1,
        controlExit := control.exitCode, controlMs := control.elapsedMs,
        mutatedExit := 0, mutatedMs := 0, detected := false, changedInputs := [] }
  -- Restore the mutated report from the staged original, then verify the real
  -- inputs are unchanged (the restore assumes the staged original is intact).
  let shardFileSaved ← shardFileRef.get
  if let some (tp, stagedTp) := shardFileSaved then
    stageOneInput stagedTp tp
  let changed1 ← checkInputsUnchanged stage "tamper-proof-report" realInputs beforeInputs
  results := results ++ [{ res1 with changedInputs := changed1 }]
  let some (label2, needles2) := inputMutationReason? stage "tamper-desugar-report"
    | throw (IO.userError "internal: missing mutation registration")
  let mutated2 ←
    try
      let rel := "desugar/report.json"
      let ddDoc ← readFileStrict (sandbox / rel)
      let gObj ← IO.ofExcept (reqField ddDoc "golden" "report.json")
      let gpObj ← IO.ofExcept (reqField gObj "programs" "report.json.golden")
      let oldM ← IO.ofExcept (reqNat gpObj "matched" "report.json.golden.programs")
      if oldM == 0 then
        throw (IO.userError "input-mutation-test [named-final]: report matched count is already 0")
      let newGP := gpObj.setObjVal! "matched" (toJson (oldM - 1))
      let newDoc := (ddDoc.setObjVal! "golden" (gObj.setObjVal! "programs" newGP))
      writeUnlinked (sandbox / rel) (newDoc.pretty ++ "\n")
      let r ← runOnce (dir / "tamper-desugar-report-out") "tamper-desugar-report"
      pure (some r)
    catch e =>
      (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-desugar-report]: mutation setup failed: {e}"
      pure none
  let res2 : SpecResult ←
    match mutated2 with
    | some r2 =>
      let res := judge stage "tamper-desugar-report" label2 needles2 control r2
      if res.controlExit == 0 && res.detected then
        IO.println s!"input-mutation-test [named-final/tamper-desugar-report]: DETECTED (reason={label2})"
      else if res.controlExit != 0 then
        (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-desugar-report]: CONTROL_FAILED (exit {res.controlExit})"
      else
        (← IO.getStderr).putStrLn s!"input-mutation-test [named-final/tamper-desugar-report]: NOT_DETECTED (expected reason={label2})"
      pure res
    | none =>
      pure {
        stage := stage, spec := "tamper-desugar-report", label := label2, needles := needles2,
        controlExit := control.exitCode, controlMs := control.elapsedMs,
        mutatedExit := 0, mutatedMs := 0, detected := false, changedInputs := [] }
  let changed2 ← checkInputsUnchanged stage "tamper-desugar-report" realInputs beforeInputs
  results := results ++ [{ res2 with changedInputs := changed2 }]
  return results

private def runIntervalCollectSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "interval-collect"; let spec := "corrupt-interval-header"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx [stage]
  let beforeInputs ← snapshotInputs realInputs
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$OUT", outDir.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "desugar/independent-program-interval/interval-manifest.json"
    let doc ← readFileStrict (sandbox / rel)
    let mutDoc := doc.setObjVal! "version" (toJson (999 : Nat))
    writeUnlinked (sandbox / rel) (mutDoc.pretty ++ "\n")

/-- Run `interval-collect` into `sandbox/interval`, producing the program indices and
    input manifest the `interval` and `interval-manifest` stages consume. -/
private def prepIntervalCollect (ctx : Ctx) (sandbox : System.FilePath) (logFile : System.FilePath) : IO Unit := do
  let outDir := sandbox / "interval"
  IO.FS.createDirAll outDir
  let (cmd, args) ← expandCatalogStageCmd "interval-collect" [
    ("$SUITE", ctx.suiteExe.toString),
    ("$SANDBOX", sandbox.toString),
    ("$OUT", outDir.toString)]
  let r ← runStage "interval-collect(prep)" cmd args sandbox (baseEnv ctx) logFile
  mustPass "interval-collect(prep)" r

private def runIntervalSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "interval"; let spec := "tamper-rust-interval-body"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx ["interval-collect", stage]
  let beforeInputs ← snapshotInputs realInputs
  let cli ← resolveCargoExe ctx "cli"
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox "interval-collect" ctx.roots (some ctx.bundle) sandbox
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  prepIntervalCollect ctx sandbox (ctx.work / stage / "prep-collect.log")
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$OUT", outDir.toString),
      ("$CLI", cli.toString),
      ("$FORMAL", ctx.roots.formal.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let rel := "interval/identity/point.json"
    let orig ← IO.FS.readFile (sandbox / rel)
    let mutated ← replaceOnce stage spec "integer value 42 in point.json" orig
      (orig.replace "\"integer\":{\"value\":42}" "\"integer\":{\"value\":43}")
    writeUnlinked (sandbox / rel) mutated

private def runIntervalManifestSpec (ctx : Ctx) : IO SpecResult := do
  let stage := "interval-manifest"; let spec := "tamper-input-manifest"
  let some (label, needles) := inputMutationReason? stage spec | throw (IO.userError "internal: missing mutation registration")
  let realInputs ← catalogRealInputs ctx ["interval-collect", "interval", stage]
  let beforeInputs ← snapshotInputs realInputs
  let cli ← resolveCargoExe ctx "cli"
  let intervalDiffExe := ctx.roots.formal / ".lake" / "build" / "bin" / "intervalDiff"
  let sandbox := ctx.work / stage / "sandbox"
  stageCatalogSandbox "interval-collect" ctx.roots (some ctx.bundle) sandbox
  stageCatalogSandbox "interval" ctx.roots (some ctx.bundle) sandbox
  stageCatalogSandbox stage ctx.roots (some ctx.bundle) sandbox
  let stDes := sandbox / "desugar"
  let stInt := sandbox / "interval"
  let prepDir := ctx.work / stage / "prep"
  IO.FS.createDirAll prepDir
  prepIntervalCollect ctx sandbox (prepDir / "collect.log")
  -- Upstream preparation stages, identical for control and mutation (the mutation
  -- is applied only after all of them), as a full run would have produced them.
  let rG2 ← runSuiteArgs ctx "interval-manifest(prep batch-profile g2)" #[
    "batch-profile", "--formal-root", ctx.roots.formal.toString, "--profile", "g2",
    "--rust-dir", (stDes / "batch3" / "g2").toString, "--work", (prepDir / "g2-work").toString,
    "--solver", ctx.suiteExe.toString,
    "--output", (stDes / "batch3" / "g2-exchange-results.json").toString]
    ctx.roots.formal (prepDir / "g2.log")
  mustPass "interval-manifest(prep batch-profile g2)" rG2
  let rKd ← runSuiteArgs ctx "interval-manifest(prep range-known-differences)" #[
    "range-known-differences", "--formal-root", ctx.roots.formal.toString,
    "--cli", cli.toString, "--output-dir", (stDes / "range-known-differences").toString]
    ctx.roots.formal (prepDir / "range-known.log")
  mustPass "interval-manifest(prep range-known-differences)" rKd
  let rBud ← runSuiteArgs ctx "interval-manifest(prep range-budget)" #[
    "range-budget",
    "--expected", (ctx.roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-budget" / "expected.json").toString,
    "--rust-dir", (ctx.bundle / "desugar" / "range-budget").toString,
    "--output-dir", (stDes / "range-budget-comparison").toString]
    ctx.roots.formal (prepDir / "range-budget.log")
  mustPass "interval-manifest(prep range-budget)" rBud
  let rSrc ← runSuiteArgs ctx "interval-manifest(prep range-sources)" #[
    "range-sources", "--formal-root", ctx.roots.formal.toString,
    "--exports", (ctx.bundle / "desugar" / "range-sources").toString,
    "--sources", (ctx.roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources").toString,
    "--report-inputs", (ctx.roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "range-sources" / "report-inputs").toString,
    "--report-expected", (ctx.roots.formal / "exchange" / "desugar_export" / "range-sources" / "report-expected.json").toString,
    "--cli", cli.toString,
    "--output", (stDes / "range-source-comparison").toString]
    ctx.roots.formal (prepDir / "range-sources.log")
  mustPass "interval-manifest(prep range-sources)" rSrc
  let rustDirs : Array System.FilePath := #[
    stInt / "programs",
    stInt / "identity",
    stInt / "manifest" / "manifest-interval",
    stInt / "range" / "interval",
    stInt / "vm" / "original",
    stInt / "vm" / "instrumented",
    stInt / "vm" / "range" / "original",
    stInt / "vm" / "range" / "instrumented",
    stInt / "vm" / "shifts" / "original",
    stInt / "vm" / "shifts" / "instrumented"
  ]
  let mut intArgs : Array String := #[
    "interval", "--formal-root", ctx.roots.formal.toString,
    "--output", (stInt / "comparison").toString,
    "--source-dir", (stInt / "identity").toString]
  for rd in rustDirs do
    intArgs := intArgs ++ #["--rust-dir", rd.toString]
  intArgs := intArgs ++ #[
    "--vm-dir", (stInt / "vm").toString,
    "--cli", cli.toString,
    "--executable", intervalDiffExe.toString,
    "--jobs", "4"]
  let rInt ← runSuiteArgs ctx "interval-manifest(prep interval)" intArgs ctx.roots.formal (prepDir / "interval.log")
  mustPass "interval-manifest(prep interval)" rInt
  let runOnce (outDir : System.FilePath) (which : String) : IO StageRun :=
    runCatalogStage ctx stage sandbox outDir [
      ("$SUITE", ctx.suiteExe.toString),
      ("$SANDBOX", sandbox.toString),
      ("$FORMAL", ctx.roots.formal.toString),
      ("$OUT", outDir.toString)] #[] sandbox (baseEnv ctx)
      (ctx.work / stage / s!"{which}.log")
  runSpecWithControl ctx stage spec label needles realInputs beforeInputs sandbox runOnce do
    let imP := stInt / "input-manifest.json"
    let imDoc ← readFileStrict imP
    let arts ← IO.ofExcept (reqArr imDoc "artifacts" "input-manifest.json")
    if arts.isEmpty then
      throw (IO.userError "input-mutation-test [interval-manifest]: empty input-manifest.json artifacts")
    let row0 := arts[0]!
    let oldSha ← IO.ofExcept (reqStr row0 "sha256" "input-manifest.artifacts[0]")
    let flipped := (if oldSha.startsWith "0" then "1" else "0") ++ (oldSha.drop 1).toString
    let newDoc := imDoc.setObjVal! "artifacts" (Json.arr (arts.set! 0 (row0.setObjVal! "sha256" (Json.str flipped))))
    writeUnlinked imP (newDoc.pretty ++ "\n")

def runInputMutationTest (roots : RepoRoots) (planExe suiteExe bundle work : System.FilePath)
    (storeOpt? cargoTargetOpt? stagedOpt? : Option System.FilePath)
    (onlyStages : List String) : IO UInt32 := do
  let knownStages : List String :=
    mutationSpecs.foldl (init := []) fun acc (st, _) => if acc.contains st then acc else acc ++ [st]
  for st in onlyStages do
    if !knownStages.contains st then
      throw (IO.userError s!"input-mutation-test: unknown --only stage '{st}' (known stages: {knownStages})")
  ensureFreshDir work
  let ctx : Ctx := {
    roots := roots
    planExe := planExe
    suiteExe := suiteExe
    bundle := bundle
    work := work
    storeOpt := storeOpt?
    cargoTargetOpt := cargoTargetOpt?
    stagedOpt := stagedOpt?
  }
  let selected := mutationSpecs.filter fun (stage, _) =>
    onlyStages.isEmpty || onlyStages.contains stage
  if selected.isEmpty then
    throw (IO.userError s!"input-mutation-test: no registered mutation for --only {onlyStages}")
  let mut results : List SpecResult := []
  let mut doneStages : List String := []
  for (stage, spec) in selected do
    if doneStages.contains stage then continue
    doneStages := doneStages ++ [stage]
    match stage with
    | "certificate-scan" => results := results ++ [← runCertificateScanSpec ctx]
    | "proof-recheck" => results := results ++ [← runProofRecheckSpec ctx]
    | "range-sources" => results := results ++ [← runRangeSourcesSpec ctx]
    | "surface-all" => results := results ++ [← runSurfaceAllSpec ctx]
    | "named-final" => results := results ++ (← runNamedFinalSpecs ctx)
    | "interval-collect" => results := results ++ [← runIntervalCollectSpec ctx]
    | "interval" => results := results ++ [← runIntervalSpec ctx]
    | "interval-manifest" => results := results ++ [← runIntervalManifestSpec ctx]
    | _ => throw (IO.userError s!"input-mutation-test: unhandled stage '{stage}' ({spec})")
  let allOk := results.all specPassed
  let summary := Json.mkObj [
    ("ok", Json.bool allOk),
    ("results", Json.arr (results.map toJsonResult).toArray)
  ]
  writeUnlinked (work / "input-mutation-summary.json") (summary.pretty ++ "\n")
  for r in results do
    IO.println s!"input-mutation-test [{r.stage}/{r.spec}]: controlExit={r.controlExit} mutatedExit={r.mutatedExit} detected={r.detected} changedInputs={r.changedInputs} (control {r.controlMs}ms, mutated {r.mutatedMs}ms)"
  IO.println s!"input-mutation-test: ok={allOk} ({results.length} mutations)"
  return if allOk then 0 else 1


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

/-- `input-mutation-test` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let (planExe, suiteExe) ← cliDefaultExePaths roots
  let bundle ← cliReqAbsOpt args "--bundle"
  let work ← cliReqAbsOpt args "--work"
  let storeOpt ← cliOptAbsOpt args "--store"
  let cargoTarget ← cliOptAbsOpt args "--cargo-target"
  let stagedOpt ← cliOptAbsOpt args "--staged"
  let onlyStages := cliGetMultiOpt args "--only"
  runInputMutationTest roots planExe suiteExe bundle work storeOpt cargoTarget stagedOpt onlyStages

end FormalPlan.InputMutation
