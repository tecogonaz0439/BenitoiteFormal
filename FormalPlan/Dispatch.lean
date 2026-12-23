/-
CLI routing for `formalPlan`: a thin layer that only forwards each
subcommand name to the `cliMain` of the module implementing that command.
Argument interpretation, output construction, and exit-code decisions all
live in the handler modules (and, for `$PLAN` stages, only the handler
module's closure enters the stage's task key), never here.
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
  " cas-invalidate --store <dir> [--stage <name>...] [--digest <hex>...] [--all] [--plan <plan.json>]\n" ++
  " finalize --plan <plan.json> --store <dir> --output <runDir> [--final] [--fresh] [--session <id>] [--bundle <dir>] [--machine M]\n" ++
  " verify --plan <plan.json> --run <runDir> --store <dir> [--final] [--fresh] [--bundle <dir>] [--machine M]\n" ++
  " compare-runs --left <runDir> --right <runDir> [--output <report.json>]\n" ++
  " draft-expectations --output <file>\n" ++
  " check-inputs <evidence|shared>\n" ++
  " check-build\n" ++
  " input-mutation-test --bundle <dir> --work <dir> [--store <dir>] [--cargo-target <dir>] [--staged <dir>] [--only <stage>]...\n" ++
  " check-axioms [--local-audit] (--file <log> | --run-audit <leanFile> [--lake <lake>] [--log-out <file>]) [--output <json>]\n" ++
  " gen-budget <outputDir> [--probe N]\n" ++
  " gen-catalog <capture> <bodies> <keys> <output> [<input bodies>]\n" ++
  " gen-cert-scan [--check]\n" ++
  " pack-certs <catalog> <capture> <output> <table1> [table2...]\n" ++
  " retry-bundle (--self-test [--output <json>] | --real <bundle> --solver <bin> --lake <lake> --sandbox <dir> --output <dir> | <bundle> <solver> <query> <output>)\n" ++
  " self-test [--only <suite>]\n"

def dispatchCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usageText
    return 0
  | "self-test" :: rest =>
    FormalPlan.SelfTest.cliMain rest
  | "_scope-child" :: rest =>
    FormalPlan.Runner.cliMain "_scope-child" rest
  | "_oom-child" :: rest =>
    FormalPlan.Runner.cliMain "_oom-child" rest
  | "_spike-child" :: rest =>
    FormalPlan.Runner.cliMain "_spike-child" rest
  | "_sigpipe-parent" :: rest =>
    FormalPlan.Runner.cliMain "_sigpipe-parent" rest
  | "_escaped-parent" :: rest =>
    FormalPlan.Runner.cliMain "_escaped-parent" rest
  | "check-inputs" :: "evidence" :: rest =>
    FormalPlan.Checks.cliMainCheckEvidence rest
  | "check-inputs" :: "shared" :: rest =>
    FormalPlan.Checks.cliMainCheckShared rest
  | "check-inputs" :: mode :: _ =>
    throw (IO.userError s!"unknown check-inputs mode: {mode}")
  | ["check-inputs"] =>
    throw (IO.userError "check-inputs requires <evidence|shared>")
  | "check-build" :: rest =>
    FormalPlan.Prepare.cliMain "check-build" rest
  | "input-mutation-test" :: rest =>
    FormalPlan.InputMutation.cliMain rest
  | "check-axioms" :: rest =>
    FormalPlan.Checks.cliMainCheckAxioms rest
  | "draft-expectations" :: rest =>
    FormalPlan.Checks.cliMainDraftExpectations rest
  | "gen-cert-scan" :: rest =>
    FormalPlan.CertScanGen.cliMain rest
  | "gen-budget" :: rest =>
    FormalPlan.Generators.cliMainGenBudget rest
  | "gen-catalog" :: rest =>
    FormalPlan.Generators.cliMainGenCatalog rest
  | "pack-certs" :: rest =>
    FormalPlan.Generators.cliMainPackCerts rest
  | "attest-self" :: rest =>
    FormalPlan.Runner.cliMain "attest-self" rest
  | "retry-bundle" :: rest =>
    FormalPlan.Generators.cliMainRetryBundle rest
  | "prepare" :: rest =>
    FormalPlan.Runner.cliMain "prepare" rest
  | "plan" :: rest =>
    FormalPlan.Runner.cliMain "plan" rest
  | "run" :: rest =>
    FormalPlan.Runner.cliMain "run" rest
  | "dispatch" :: rest =>
    FormalPlan.Queue.cliMain "dispatch" rest
  | "pack" :: rest =>
    FormalPlan.Queue.cliMain "pack" rest
  | "import" :: rest =>
    FormalPlan.Queue.cliMain "import" rest
  | "cas-invalidate" :: rest =>
    FormalPlan.Cas.cliMain rest
  | "finalize" :: rest =>
    FormalPlan.Finalize.cliMain "finalize" rest
  | "verify" :: rest =>
    FormalPlan.Finalize.cliMain "verify" rest
  | "compare-runs" :: rest =>
    FormalPlan.Finalize.cliMain "compare-runs" rest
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
