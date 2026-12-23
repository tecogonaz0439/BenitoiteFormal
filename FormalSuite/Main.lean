/-
CLI entry point for `formalSuite`: a thin routing layer that forwards
each subcommand name to the `cliMain` of the module implementing it, so
a stage's task key carries only its own subcommand's module closure.
(in-process Lean 4 verification and test runner importing `Benitoite` +
`SurfaceCheck` once per invocation).

The one piece of routing that reads an argument is `independent`, whose
stage name selects among the three independent-group modules — exactly
like a subcommand name, it routes by name and interprets nothing.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalSuite.Harness
import FormalSuite.Exchange.P1Scope
import FormalSuite.Exchange.Named
import FormalSuite.Exchange.Range
import FormalSuite.Exchange.Group3Standalone
import FormalSuite.Exchange.Group3Programs
import FormalSuite.Exchange.Group4Range
import FormalSuite.Exchange.RangeSources
import FormalSuite.Exchange.NamedFinal
import FormalSuite.Exchange.RegexNfa
import FormalSuite.Proof.SurfaceAll
import FormalSuite.Proof.SurfaceExchange
import FormalSuite.Proof.SurfacePart
import FormalSuite.Proof.Suite
import FormalSuite.Proof.Group4Proof
import FormalSuite.Interval.Collect
import FormalSuite.Interval.Compare
import FormalSuite.Interval.Vm
import FormalSuite.Interval.Stage
import FormalSuite.Interval.Manifest
import FormalSuite.Tests.ExchangeCore
import FormalSuite.Tests.IntervalTests
import FormalSuite.Tests.MiscTests
import FormalSuite.Tests.IndependentGroupA
import FormalSuite.Tests.IndependentGroupB
import FormalSuite.Tests.IndependentGroupC
import FormalSuite.Tests.TestAll
import FormalCore.CliArgs

open Lean
open FormalCore.CliArgs
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalSuite.Harness

private def usageText : String :=
  "usage: formalSuite <subcommand> [options]\n" ++
  " test-all [--output <json>] (fast work-level suite: exchange + interval + proof + misc + cli-smoke)\n" ++
  " exchange-tests [--output <json>]\n" ++
  " interval-tests [--output <json>]\n" ++
  " proof-tests [--output <json>]\n" ++
  " misc-tests [--output <json>]\n" ++
  " cli-smoke\n" ++
  " coverage-check --corpus <file> --report <file> [--counts <file>]\n" ++
  " coverage-shard --stage <coverage|coverage-views> --corpus <file> --report <file> [--counts <file>]\n" ++
  " interval-vm --vm-dir <dir> --cli <benitoite> [--jobs N] --output <dir>\n" ++
  " interval-collect --coverage-dir <dir> --desugar-dir <dir> --interval-dir <dir> [--no-manifest] [--index-base <dir>]\n" ++
  " interval [--formal-root <dir>] --output <dir> [--source-dir <dir>] [--rust-dir <dir>...] [--vm-dir <dir>] [--cli <benitoite>] [--executable <intervalDiff>] [--jobs N]\n" ++
  " interval-manifest [--formal-root <dir>] [--processor-root <dir>] --coverage-dir <dir> --desugar-dir <dir> --interval-dir <dir> [--executable <intervalDiff>] [--output <dir>] [--no-verify-inputs]\n" ++
  " surface-all --bundle <dir> --solver <exe> --output <dir> [--first N] [--last M] [--proof-steps N]\n" ++
  " entry-acceptance --exports <dir> --cases <file> --controls <file> --solver <exe> --output <dir>\n" ++
  " result-annotations --exports <dir> [--work <dir>] [--output <report.json>]\n" ++
  " named-accessor-range --exports <dir> [--work <dir>] [--output <report.json>]\n" ++
  " refinement-plain --exports <dir> [--work <dir>] [--output <report.json>]\n" ++
  " at-check --exports <dir> --work <dir> [--self-test] [--output <report.json>]\n" ++
  " batch5 [--formal-root <dir>] --rust-dir <dir> --work <dir> [--output <report.json>]\n" ++
  " p1-scope --exports <dir> --range-expected <file> --output <dir>\n" ++
  " program-stage --stage <program-desugar|program-builtins|program-coverage> --desugar <dir> --work <dir> [--output <report.json>]\n" ++
  " program-shard --stage <desugar|builtins|coverage-program> --desugar <dir> --work <dir> --output <report.json> [--per-case-timeout N] [--filter-keys <file>]\n" ++
  " batch-profile --profile <name> --rust-dir <dir> --solver <exe> --work <dir> --output <report.json>\n" ++
  " named-input --stem <stem> --desugar <dir> --solver <exe> --work <dir> --output <dir>\n" ++
  " list-value-length --cli <benitoite>\n" ++
  " resource-trace --traces <dir> [--output <report.json>]\n" ++
  " regex-nfa --processor <dir> --formal-root <dir> [--lake <lake>] --output <dir> [--pattern-size N] [--tree-size N] | --self-test\n" ++
  " independent --stage <name> [--output <report.json>] [--fixture <path>] [--fixture-root <dir>]\n"


private def dispatchCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usageText
    return 0
  | "cli-smoke" :: rest =>
    FormalSuite.Harness.cliMainCliSmoke rest
  | "coverage-check" :: rest =>
    FormalSuite.Harness.cliMainCoverageCheck rest
  | "coverage-shard" :: rest =>
    FormalSuite.Harness.cliMainCoverageShard rest
  | "interval-tests" :: rest =>
    FormalSuite.Tests.IntervalTests.cliMain rest
  | "exchange-tests" :: rest =>
    FormalSuite.Tests.ExchangeCore.cliMain rest
  | "proof-tests" :: rest =>
    FormalSuite.Proof.Suite.cliMain rest
  | "misc-tests" :: rest =>
    FormalSuite.Tests.MiscTests.cliMain rest
  | "test-all" :: rest =>
    FormalSuite.Tests.TestAll.cliMainTestAll rest
  | "interval-collect" :: rest =>
    FormalSuite.Interval.Collect.cliMain rest
  | "interval-vm" :: rest =>
    FormalSuite.Interval.Vm.cliMain rest
  | "interval-manifest" :: rest =>
    FormalSuite.Interval.Manifest.cliMain rest
  | "interval" :: rest =>
    FormalSuite.Interval.Stage.cliMain rest
  | "surface-all" :: rest =>
    FormalSuite.Proof.SurfacePart.cliMain rest
  | "result-annotations" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainResultAnnotations rest
  | "named-accessor-range" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainNamedAccessorRange rest
  | "refinement-plain" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainRefinementPlain rest
  | "at-check" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainAtCheck rest
  | "entry-acceptance" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainEntryAcceptance rest
  | "batch5" :: rest =>
    FormalSuite.Exchange.Group3Standalone.cliMainBatch5 rest
  | "p1-scope" :: rest =>
    FormalSuite.Exchange.P1Scope.cliMain rest
  | "program-stage" :: rest =>
    FormalSuite.Exchange.Group3Programs.cliMainProgramStage rest
  | "program-shard" :: rest =>
    FormalSuite.Exchange.Group3Programs.cliMainProgramShard rest
  | "batch-profile" :: rest =>
    FormalSuite.Exchange.Group3Programs.cliMainBatchProfile rest
  | "named-input" :: rest =>
    FormalSuite.Exchange.Group3Programs.cliMainNamedInput rest
  | "list-value-length" :: rest =>
    FormalSuite.Proof.Suite.cliMainListValueLength rest
  | "range-known-differences" :: rest =>
    FormalSuite.Exchange.Group4Range.cliMainRangeKnownDifferences rest
  | "range-budget" :: rest =>
    FormalSuite.Exchange.Group4Range.cliMainRangeBudget rest
  | "range-sources" :: rest =>
    FormalSuite.Exchange.RangeSources.cliMain rest
  | "named-final" :: rest =>
    FormalSuite.Exchange.NamedFinal.cliMain rest
  | "budget-whole-inner" :: rest =>
    FormalSuite.Exchange.Group4Range.cliMainBudgetWholeInner rest
  | "record-projection" :: rest =>
    FormalSuite.Proof.Group4Proof.cliMainRecordProjection rest
  | "certificate-scan" :: rest =>
    FormalSuite.Proof.Group4Proof.cliMainCertificateScan rest
  | "proof-recheck" :: rest =>
    FormalSuite.Proof.Group4Proof.cliMainProofRecheck rest
  | "resource-trace" :: rest =>
    FormalSuite.Tests.MiscTests.cliMainResourceTrace rest
  | "regex-nfa" :: rest =>
    FormalSuite.Exchange.RegexNfa.cliMain rest
  | "independent" :: rest =>
    match cliGetOpt rest "--stage" with
    | none => throw (IO.userError "missing --stage")
    | some "width-independent" => FormalSuite.Tests.IndependentGroupA.cliMain rest
    | some "batch3-independent" => FormalSuite.Tests.IndependentGroupA.cliMain rest
    | some "batch2-independent" => FormalSuite.Tests.IndependentGroupA.cliMain rest
    | some "try-independent" => FormalSuite.Tests.IndependentGroupA.cliMain rest
    | some "batch4-independent" => FormalSuite.Tests.IndependentGroupB.cliMain rest
    | some "extensible-independent" => FormalSuite.Tests.IndependentGroupB.cliMain rest
    | some "named-independent" => FormalSuite.Tests.IndependentGroupC.cliMain rest
    | some "range-independent" => FormalSuite.Tests.IndependentGroupC.cliMain rest
    | some other => throw (IO.userError s!"unknown independent stage: {other}")
  | "unported" :: rest =>
    let st := (cliGetOpt rest "--stage").getD "unknown"
    throw (IO.userError s!"unimplemented stage '{st}': not implemented; cannot pass --final")
  | other :: _ =>
    throw (IO.userError s!"unknown subcommand: {other}\n{usageText}")

def main (args : List String) : IO UInt32 := do
  try
    dispatchCli args
  catch e =>
    (← IO.getStderr).putStrLn s!"formalSuite: {e}"
    return 2
