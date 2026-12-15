/-
CLI routing for `formalPlan`: a thin layer that only forwards each
subcommand name to the module implementing that command. Semantics of
every command live in the handler modules (and, for `$PLAN` stages, only
the handler module's closure enters the stage's task key), never here.
Exit codes: 0 = pass, 1 = check/comparison failure, 2 = CLI/structural/IO error.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalPlan.Types
import FormalPlan.Cas
import FormalPlan.Prepare
import FormalPlan.Runner
import FormalPlan.Queue
import FormalPlan.Finalize
import FormalPlan.Checks
import FormalPlan.InputMutation
import FormalPlan.CertScanGen
import FormalPlan.Generators
import FormalPlan.SelfTest

open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalPlan.Types

namespace FormalPlan.Dispatch

private def usageText : String :=
  "usage: formalPlan <subcommand> [options]\n" ++
  " attest-self --store <dir> [--machine M]\n" ++
  " prepare --output <bundleDir> [--store <dir>] [--machine M] [--stage <name>...] [--cargo-target <dir>] [--allow-processor-target-staging]\n" ++
  " plan --profile <fast|full> --store <dir> --output <plan.json> [--bundle <dir>] [--expected-diff <file>] [--machine M]\n" ++
  " run --plan <plan.json> [--store <dir>] [--jobs N] [--machine M] [--fresh] [--part <id>...]\n" ++
  " dispatch --plan <plan.json> --workers <workers.json> [--store <dir>] [--fresh] (disabled)\n" ++
  " pack --plan <plan.json> --store <dir> --output <packDir> [--stage <name>...] (disabled)\n" ++
  " import --source <srcStore> --store <dstStore>\n" ++
  " cas-invalidate --store <dir> [--stage <name>...] [--digest <hex>...] [--all]\n" ++
  " finalize --plan <plan.json> --store <dir> --output <runDir> [--final] [--fresh] [--session <id>] [--bundle <dir>] [--machine M]\n" ++
  " verify --plan <plan.json> --run <runDir> --store <dir> [--final] [--fresh] [--bundle <dir>] [--machine M]\n" ++
  " compare-runs --left <runDir> --right <runDir> [--output <report.json>]\n" ++
  " draft-expectations --output <file>\n" ++
  " check-inputs <evidence|shared>\n" ++
  " check-build\n" ++
  " input-mutation-test --bundle <dir> --work <dir> [--store <dir>] [--cargo-target <dir>] [--staged <dir>] [--only <stage>]...\n" ++
  " check-axioms [--local-audit] (--file <log> | --run-audit <leanFile> [--log-out <file>]) [--output <json>]\n" ++
  " gen-budget <outputDir> [--probe N]\n" ++
  " gen-catalog <capture> <bodies> <keys> <output>\n" ++
  " gen-cert-scan [--check]\n" ++
  " pack-certs <catalog> <capture> <output> <table1> [table2...]\n" ++
  " retry-bundle (--self-test [--output <json>] | <bundle> <solver> <query> <output>)\n" ++
  " self-test\n"

private def getOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def reqAbsOpt (args : List String) (flag : String) : IO System.FilePath := do
  match getOpt args flag with
  | some p => toAbsPath (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def optAbsOpt (args : List String) (flag : String) : IO (Option System.FilePath) := do
  match getOpt args flag with
  | some p => pure (some (← toAbsPath (System.FilePath.mk p)))
  | none => pure none

private def getMultiOpt (args : List String) (flag : String) : List String :=
  let rec go : List String → List String
    | k :: v :: rest => if k == flag then v :: go rest else go (v :: rest)
    | _ => []
  go args

private def hasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

/-- Strictly read a positive natural option: a non-numeric value, `0`, or a flag
    without a value is an error, never a silent default. -/
private def optNatStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match getOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- Strictly read an optional natural option: a non-numeric value or a flag without
    a value is an error, never a silent `none`. `0` is accepted where it is a
    meaningful size (a probe padding of zero), unlike a job count. -/
private def optNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match getOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

private def defaultExePaths (roots : RepoRoots) : IO (System.FilePath × System.FilePath) := do
  let binDir := roots.formal / ".lake" / "build" / "bin"
  return (binDir / "formalPlan", binDir / "formalSuite")

def dispatchCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usageText
    return 0
  | ["self-test"] =>
    FormalPlan.SelfTest.runAll
  | "_scope-child" :: rest =>
    FormalPlan.Runner.scopeChild rest
  | "_oom-child" :: rest =>
    FormalPlan.Runner.oomChild rest
  | "_spike-child" :: rest =>
    FormalPlan.Runner.spikeChild rest
  | "check-inputs" :: [mode] =>
    let roots ← resolveRoots
    match mode with
    | "evidence" => FormalPlan.Checks.checkEvidence roots
    | "shared" => FormalPlan.Checks.checkShared roots
    | _ => throw (IO.userError s!"unknown check-inputs mode: {mode}")
  | ["check-build"] =>
    let formalRoot ← resolveFormalRoot
    FormalPlan.Prepare.checkBuild formalRoot
  | "check-build" :: extra =>
    throw (IO.userError s!"check-build: unexpected argument '{extra.headD ""}' (check-build takes no arguments)")
  | "input-mutation-test" :: rest =>
    let roots ← resolveRoots
    let (planExe, suiteExe) ← defaultExePaths roots
    let bundle ← reqAbsOpt rest "--bundle"
    let work ← reqAbsOpt rest "--work"
    let storeOpt ← optAbsOpt rest "--store"
    let cargoTarget ← optAbsOpt rest "--cargo-target"
    let stagedOpt ← optAbsOpt rest "--staged"
    let onlyStages := getMultiOpt rest "--only"
    FormalPlan.InputMutation.runInputMutationTest roots planExe suiteExe bundle work storeOpt cargoTarget stagedOpt onlyStages
  | "check-axioms" :: rest =>
    let localAudit := hasFlag rest "--local-audit"
    let outPath ← optAbsOpt rest "--output"
    if let some logFile ← optAbsOpt rest "--file" then
      let txt ← IO.FS.readFile logFile
      let audit := FormalPlan.Checks.auditAxiomLog txt localAudit
      if let some out := outPath then writePretty out (toJson audit)
      if !audit.passed then
        (← IO.getStderr).putStrLn s!"axiom audit failed: {audit.errors.toList}"
        return 1
      IO.println s!"axiom audit passed: {audit.reports} reports"
      return 0
    else if let some leanFile := getOpt rest "--run-audit" then
      let roots ← resolveRoots
      let logOut ← optAbsOpt rest "--log-out"
      FormalPlan.Checks.runAndAuditAxioms roots leanFile localAudit outPath logOut
    else
      throw (IO.userError "check-axioms requires --file <log> or --run-audit <leanFile>")
  | "draft-expectations" :: rest =>
    let roots ← resolveRoots
    let out ← reqAbsOpt rest "--output"
    FormalPlan.Checks.draftExpectations roots out
  | "gen-cert-scan" :: rest =>
    let roots ← resolveRoots
    let surfOv ← optAbsOpt rest "--surface-dir"
    FormalPlan.CertScanGen.runGenCertScan roots (hasFlag rest "--check") surfOv
  | "gen-budget" :: out :: rest =>
    let roots ← resolveRoots
    let absOut ← toAbsPath (System.FilePath.mk out)
    let probe ← optNatMaybeStrict rest "--probe"
    FormalPlan.Generators.runGenBudget roots absOut probe
  | "gen-catalog" :: [cap, bod, keys, out] =>
    FormalPlan.Generators.runGenCatalog (← toAbsPath cap) (← toAbsPath bod) (← toAbsPath keys) (← toAbsPath out)
  | "pack-certs" :: cat :: cap :: out :: t1 :: tRest =>
    let ts ← (t1 :: tRest).mapM (fun p => toAbsPath (System.FilePath.mk p))
    FormalPlan.Generators.runPackCerts (← toAbsPath cat) (← toAbsPath cap) (← toAbsPath out) ts
  | "attest-self" :: rest =>
    let roots ← resolveRoots
    let (planExe, _) ← defaultExePaths roots
    let store ← reqAbsOpt rest "--store"
    let rec ← FormalPlan.Runner.attestFormalPlanSelf roots store planExe (getOpt rest "--machine")
    IO.println s!"attested lean:formalPlan (closure={rec.sourceClosureDigest}, bytes={rec.binaryBytes})"
    return 0
  | "retry-bundle" :: rest =>
    if hasFlag rest "--self-test" then
      let (posN, negN, cases) ← FormalPlan.Generators.runRetryBundleSelfTestDetailed
      if let some out ← optAbsOpt rest "--output" then
        writePretty out (Json.mkObj [
          ("ok", toJson true),
          ("positive", toJson posN),
          ("negative", toJson negN),
          ("cases", Json.arr cases),
          ("counts", Json.mkObj [
            ("matched", toJson (posN + negN)), ("mismatched", toJson (0 : Nat)),
            ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
            ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
          ])
        ])
      IO.println s!"retry-bundle self-test: {posN} positive and {negN} negative cases passed"
      return 0
    else
      match rest with
      | [bStr, solver, qf, out] =>
        let b ← match bStr.toNat? with | some n => pure n | none => throw (IO.userError s!"bad bundle: {bStr}")
        FormalPlan.Generators.runRetryBundle b (← toAbsPath solver) (← toAbsPath qf) (← toAbsPath out)
      | _ => throw (IO.userError "retry-bundle requires --self-test or <bundle> <solver> <query> <output>")
  | "prepare" :: rest =>
    let roots ← resolveRoots
    let (planExe, _) ← defaultExePaths roots
    let storeOpt ← optAbsOpt rest "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots storeOpt planExe (getOpt rest "--machine")
    let out ← reqAbsOpt rest "--output"
    let stages := getMultiOpt rest "--stage"
    let cargoTarget ← optAbsOpt rest "--cargo-target"
    let allowStaging := hasFlag rest "--allow-processor-target-staging"
    FormalPlan.Prepare.prepareBundle roots out planExe stages cargoTarget allowStaging
    return 0
  | "plan" :: rest =>
    let roots ← resolveRoots
    let (planExe, _) ← defaultExePaths roots
    let profile := (getOpt rest "--profile").getD "full"
    let store ← reqAbsOpt rest "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots (some store) planExe (getOpt rest "--machine")
    let out ← reqAbsOpt rest "--output"
    let bundle ← optAbsOpt rest "--bundle"
    let expDiff ← optAbsOpt rest "--expected-diff"
    let (plan, hits) ← FormalPlan.Prepare.buildPlan roots profile bundle store {} expDiff
    writePretty out (toJson plan)
    IO.println s!"plan written to {out}: {plan.tasks.size} tasks ({hits} predicted CAS hits, {plan.tasks.size - hits} to execute)"
    return 0
  | "run" :: rest =>
    let roots ← resolveRoots
    let (planExe, suiteExe) ← defaultExePaths roots
    let jobs ← optNatStrict rest "--jobs" 1
    let planPath ← reqAbsOpt rest "--plan"
    let plan0 : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let storeOv ← optAbsOpt rest "--store"
    let plan := match storeOv with | some s => { plan0 with storeDir := s.toString } | none => plan0
    let cargoTarget ← optAbsOpt rest "--cargo-target"
    let opts : FormalPlan.Runner.RunOptions := {
      fresh := hasFlag rest "--fresh"
      jobs := jobs
      machineName := getOpt rest "--machine"
      cargoTargetDir := cargoTarget
      planExe := planExe
      suiteExe := suiteExe
    }
    let onlyIds := getMultiOpt rest "--part"
    let refs ← FormalPlan.Runner.runLocal roots plan opts onlyIds
    let failed := (refs.filter (fun r => r.status != "passed")).size
    return if failed == 0 then 0 else 1
  | "dispatch" :: rest =>
    let roots ← resolveRoots
    let (planExe, suiteExe) ← defaultExePaths roots
    let planPath ← reqAbsOpt rest "--plan"
    let workersPath ← reqAbsOpt rest "--workers"
    let plan0 : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let storeOv ← optAbsOpt rest "--store"
    let plan := match storeOv with | some s => { plan0 with storeDir := s.toString } | none => plan0
    let workers : Array WorkerSpec ← IO.ofExcept (fromJson? (← readFileStrict workersPath))
    let opts : FormalPlan.Runner.RunOptions := {
      fresh := hasFlag rest "--fresh"
      planExe := planExe
      suiteExe := suiteExe
    }
    let refs ← FormalPlan.Queue.dispatchQueue roots plan workers opts
    let failed := (refs.filter (fun r => r.status != "passed")).size
    return if failed == 0 then 0 else 1
  | "pack" :: rest =>
    let planPath ← reqAbsOpt rest "--plan"
    let store ← reqAbsOpt rest "--store"
    let out ← reqAbsOpt rest "--output"
    let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let n ← FormalPlan.Queue.packDelta plan store out (getMultiOpt rest "--stage")
    IO.println s!"packed {n} missing tasks into {out}"
    return 0
  | "import" :: rest =>
    let src ← reqAbsOpt rest "--source"
    let dst ← reqAbsOpt rest "--store"
    let (nt, na) ← FormalPlan.Queue.importStore src dst
    IO.println s!"imported {nt} passed CAS tasks and {na} attempt records into {dst}"
    return 0
  | "cas-invalidate" :: rest =>
    let store ← reqAbsOpt rest "--store"
    let stages := getMultiOpt rest "--stage"
    let digests := getMultiOpt rest "--digest"
    let all := hasFlag rest "--all"
    let removed ← FormalPlan.Cas.invalidatePassed store stages digests all
    IO.println s!"cas-invalidate: removed {removed} passed CAS entries from {store}"
    return 0
  | "finalize" :: rest =>
    let roots ← resolveRoots
    let (planExe, _) ← defaultExePaths roots
    let planPath ← reqAbsOpt rest "--plan"
    let store ← reqAbsOpt rest "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots (some store) planExe (getOpt rest "--machine")
    let out ← reqAbsOpt rest "--output"
    let isFinal := hasFlag rest "--final"
    let isFresh := hasFlag rest "--fresh"
    let sessId := getOpt rest "--session"
    let bundleOv ← optAbsOpt rest "--bundle"
    let roots? := if isFinal then some roots else none
    let plan : ExecutionPlan ← IO.ofExcept (fromJson? (← readFileStrict planPath))
    let m ← FormalPlan.Finalize.finalizeRun plan store out isFinal isFresh none roots? sessId bundleOv
    IO.println s!"finalized {m.tasks.size} tasks into {out} (isFinal={m.isFinal}, session={m.sessionId}, explicitSession={m.explicitSession}, attemptP1Violations={m.attemptP1Violations})"
    return 0
  | "verify" :: rest =>
    let roots ← resolveRoots
    let (planExe, _) ← defaultExePaths roots
    let planPath ← reqAbsOpt rest "--plan"
    let runDir ← reqAbsOpt rest "--run"
    let store ← reqAbsOpt rest "--store"
    FormalPlan.Runner.verifyFormalPlanSelf roots (some store) planExe (getOpt rest "--machine")
    let reqFinal := hasFlag rest "--final"
    let reqFresh := hasFlag rest "--fresh"
    let bundleOv ← optAbsOpt rest "--bundle"
    let roots? := if reqFinal then some roots else none
    let m ← FormalPlan.Finalize.verifyRun planPath runDir store reqFinal reqFresh roots? bundleOv
    IO.println s!"verified {m.tasks.size} tasks in {runDir} (isFinal={m.isFinal})"
    return 0
  | "compare-runs" :: rest =>
    let left ← reqAbsOpt rest "--left"
    let right ← reqAbsOpt rest "--right"
    let summary ← FormalPlan.Finalize.compareRuns left right
    if let some out ← optAbsOpt rest "--output" then
      writePretty out (toJson summary)
    IO.println s!"compare-runs: identicalByDigest={summary.identicalByDigest}, diffs={summary.differingTasks.size}, passed={summary.passed}"
    return if summary.passed then 0 else 1
  | other :: _ =>
    throw (IO.userError s!"unknown subcommand: {other}\n{usageText}")


/-- Entry point with the top-level error mapping used by `main`. -/
def runCli (args : List String) : IO UInt32 := do
  try
    dispatchCli args
  catch e =>
    (← IO.getStderr).putStrLn s!"formalPlan: {e}"
    return 2

end FormalPlan.Dispatch
