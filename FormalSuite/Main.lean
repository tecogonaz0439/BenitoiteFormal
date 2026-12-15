/-
CLI entry point for `formalSuite` (in-process Lean 4 verification and test runner
importing `Benitoite` + `SurfaceCheck` once per invocation).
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

open Lean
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
  " independent --stage <name> [--output <report.json>] [--fixture <path>] [--fixture-root <dir>]\n"

private def getOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def reqNatOpt (args : List String) (flag : String) : IO Nat := do
  match getOpt args flag with
  | none => throw (IO.userError s!"missing {flag}")
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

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

private def optNatNonNegStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match getOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid non-negative integer for {flag}: '{s}'")

private def optNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match getOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid non-negative integer for {flag}: '{s}'")

private def reqPathOpt (args : List String) (flag : String) : IO System.FilePath := do
  match getOpt args flag with
  | some p => pure (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def mkSixToolBins (roots : RepoRoots) : FormalSuite.Exchange.Group3Standalone.SixToolBins :=
  let bin := roots.formal / ".lake" / "build" / "bin"
  {
    desugarDiff := bin / "desugarDiff"
    builtinCheck := bin / "builtinCheck"
    coverageDiff := bin / "coverageDiff"
    coverageProgramDiff := bin / "coverageProgramDiff"
    surfaceCheck := bin / "surfaceCheck"
    surfaceCheckAll := bin / "surfaceCheckAll"
  }

private def hasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def getAllOpts (args : List String) (flag : String) : Array System.FilePath := Id.run do
  let mut out : Array System.FilePath := #[]
  let mut xs := args
  while !xs.isEmpty do
    match xs with
    | f :: v :: rest =>
      if f == flag then
        out := out.push (System.FilePath.mk v)
        xs := rest
      else
        xs := v :: rest
    | _ :: rest => xs := rest
    | [] => break
  return out

private def dispatchCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usageText
    return 0
  | "cli-smoke" :: _ =>
    let roots ← resolveRoots
    runCliSmoke roots
  | "coverage-check" :: rest =>
    let roots ← resolveRoots
    let c ← match getOpt rest "--corpus" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --corpus")
    let r ← match getOpt rest "--report" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --report")
    let cnt := (getOpt rest "--counts").map System.FilePath.mk
    runCoverageCheck roots c r cnt
  | "coverage-shard" :: rest =>
    let roots ← resolveRoots
    let st ← match getOpt rest "--stage" with
      | some s => pure s
      | none => throw (IO.userError "coverage-shard: missing required --stage <coverage|coverage-views>")
    let c ← match getOpt rest "--corpus" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --corpus")
    let r ← match getOpt rest "--report" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --report")
    let cnt := (getOpt rest "--counts").map System.FilePath.mk
    let perCase ← optNatStrict rest "--per-case-timeout" 60
    runCoverageShard roots st c r cnt perCase
  | "interval-tests" :: rest =>
    let roots ← resolveRoots
    FormalSuite.Tests.IntervalTests.runIntervalTests roots ((getOpt rest "--output").map System.FilePath.mk)
  | "exchange-tests" :: rest =>
    let env ← loadSuiteEnv
    FormalSuite.Tests.ExchangeCore.runExchangeTests env ((getOpt rest "--output").map System.FilePath.mk)
  | "proof-tests" :: rest =>
    let env ← loadSuiteEnv
    FormalSuite.Proof.Suite.runProofTests env ((getOpt rest "--output").map System.FilePath.mk)
  | "misc-tests" :: rest =>
    let env ← loadSuiteEnv
    FormalSuite.Tests.MiscTests.runMiscTests env ((getOpt rest "--output").map System.FilePath.mk)
  | "test-all" :: rest =>
    let t0 ← IO.monoMsNow
    let env ← loadSuiteEnv
    let c1 ← FormalSuite.Tests.ExchangeCore.runExchangeTests env none
    let c2 ← FormalSuite.Tests.IntervalTests.runIntervalTests env.roots none
    let c3 ← FormalSuite.Proof.Suite.runProofTests env none
    let c4 ← FormalSuite.Tests.MiscTests.runMiscTests env none
    let c5 ← runCliSmoke env.roots
    let t1 ← IO.monoMsNow
    let ok := c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 && c5 == 0
    if let some out := getOpt rest "--output" then
      writePretty out (Json.mkObj [
        ("ok", toJson ok),
        ("elapsedMs", toJson (t1 - t0))
      ])
    IO.println s!"formalSuite test-all: ok={ok} (total {t1 - t0}ms)"
    return if ok then 0 else 1
  | "interval-collect" :: rest =>
    let c ← reqPathOpt rest "--coverage-dir"
    let d ← reqPathOpt rest "--desugar-dir"
    let i ← reqPathOpt rest "--interval-dir"
    let idxBase? := (getOpt rest "--index-base").map System.FilePath.mk
    let _ ← FormalSuite.Interval.Collect.runIntervalCollect c d i (!hasFlag rest "--no-manifest") idxBase?
    return 0
  | "interval-vm" :: rest =>
    let roots ← resolveRoots
    let v ← match getOpt rest "--vm-dir" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --vm-dir")
    let c ← match getOpt rest "--cli" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --cli")
    let o ← match getOpt rest "--output" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --output")
    let j ← optNatStrict rest "--jobs" 4
    FormalSuite.Interval.Vm.runIntervalVm roots.formal v c o j
  | "interval-manifest" :: rest =>
    let roots ← resolveRoots
    let fRoot := (getOpt rest "--formal-root").map System.FilePath.mk |>.getD roots.formal
    let pRoot := (getOpt rest "--processor-root").map System.FilePath.mk |>.getD roots.processor
    let adjRoots := { roots with formal := fRoot, processor := pRoot }
    let cov ← reqPathOpt rest "--coverage-dir"
    let des ← reqPathOpt rest "--desugar-dir"
    let intD ← reqPathOpt rest "--interval-dir"
    let exe? := (getOpt rest "--executable").map System.FilePath.mk
    let out? := (getOpt rest "--output").map System.FilePath.mk
    FormalSuite.Interval.Manifest.runIntervalManifest adjRoots cov des intD exe? out? (!hasFlag rest "--no-verify-inputs")
  | "interval" :: rest =>
    let roots ← resolveRoots
    let fRoot := (getOpt rest "--formal-root").map System.FilePath.mk |>.getD roots.formal
    let adjRoots := { roots with formal := fRoot }
    let o ← reqPathOpt rest "--output"
    let sDir? := (getOpt rest "--source-dir").map System.FilePath.mk
    let rDirs := getAllOpts rest "--rust-dir"
    let vDir? := (getOpt rest "--vm-dir").map System.FilePath.mk
    let cli? := (getOpt rest "--cli").map System.FilePath.mk
    let exe? := (getOpt rest "--executable").map System.FilePath.mk
    let j ← optNatStrict rest "--jobs" 4
    FormalSuite.Interval.Stage.runIntervalStage adjRoots o sDir? rDirs vDir? cli? exe? j
  | "surface-all" :: rest =>
    let roots ← resolveRoots
    let fRoot := (getOpt rest "--formal-root").map System.FilePath.mk |>.getD roots.formal
    let b ← reqPathOpt rest "--bundle"
    let expP := (getOpt rest "--expectations").map System.FilePath.mk |>.getD (fRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
    let s ← reqPathOpt rest "--solver"
    let o ← reqPathOpt rest "--output"
    let firstIdx ← optNatNonNegStrict rest "--first" 0
    let lastIdx? ← optNatMaybeStrict rest "--last"
    let steps ← optNatStrict rest "--proof-steps" 100000
    let mult ← optNatStrict rest "--proof-multiplier" 10
    let maxR ← optNatStrict rest "--max-rounds" 2
    let perCall ← optNatStrict rest "--per-case-timeout" 60
    let fk? ← match getOpt rest "--filter-keys" with
      | none => pure none
      | some p => do
        let txt ← IO.FS.readFile (System.FilePath.mk p)
        let mut set : Std.HashSet String := {}
        for line in txt.splitOn "\n" do
          let tr := line.trimAscii.toString
          if !tr.isEmpty then set := set.insert tr
        pure (some set)
    let bins := mkSixToolBins roots
    let exBins : FormalSuite.Proof.SurfaceExchange.BinPaths := {
      formalRoot := fRoot
      surfaceCheck := bins.surfaceCheck
      surfaceCheckAll := bins.surfaceCheckAll
      solver := s
    }
    FormalSuite.Proof.SurfacePart.runSurfaceAllPart exBins b expP o firstIdx lastIdx? fk? steps mult maxR perCall (!hasFlag rest "--no-production")
    return 0
  | "result-annotations" :: rest =>
    let roots ← resolveRoots
    let e ← match getOpt rest "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let w := match getOpt rest "--work" with
      | some p => System.FilePath.mk p
      | none => (outOpt.bind (·.parent)).getD e / "result-annotations-work"
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Standalone.runResultAnnotations bins.surfaceCheck e w outOpt
    return 0
  | "named-accessor-range" :: rest =>
    let roots ← resolveRoots
    let e ← match getOpt rest "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let w := match getOpt rest "--work" with
      | some p => System.FilePath.mk p
      | none => (outOpt.bind (·.parent)).getD e / "named-accessor-range-work"
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Standalone.runNamedAccessorRange bins.surfaceCheck e w outOpt
    return 0
  | "refinement-plain" :: rest =>
    let roots ← resolveRoots
    let e ← match getOpt rest "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let w := match getOpt rest "--work" with
      | some p => System.FilePath.mk p
      | none => (outOpt.bind (·.parent)).getD e / "refinement-plain-work"
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Standalone.runRefinementPlain bins.desugarDiff e w outOpt
    return 0
  | "at-check" :: rest =>
    let roots ← resolveRoots
    let e ← match getOpt rest "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
    let w ← match getOpt rest "--work" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --work")
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Standalone.runAtStage bins.desugarDiff bins.surfaceCheck e w (hasFlag rest "--self-test") outOpt
    return 0
  | "entry-acceptance" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let e ← reqPathOpt rest "--exports"
    let s ← reqPathOpt rest "--solver"
    let o ← reqPathOpt rest "--output"
    let casesP ← reqPathOpt rest "--cases"
    let controlsP ← reqPathOpt rest "--controls"
    let bins := mkSixToolBins roots
    let exBins : FormalSuite.Proof.SurfaceExchange.BinPaths := {
      formalRoot := fRoot
      surfaceCheck := bins.surfaceCheck
      surfaceCheckAll := bins.surfaceCheckAll
      solver := s
    }
    FormalSuite.Exchange.Group3Standalone.runEntryAcceptance exBins e casesP controlsP o
    return 0
  | "batch5" :: rest =>
    let roots ← resolveRoots
    let fRoot := (getOpt rest "--formal-root").map System.FilePath.mk |>.getD roots.formal
    let r ← reqPathOpt rest "--rust-dir"
    let w ← reqPathOpt rest "--work"
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Standalone.runBatch5 fRoot bins r w outOpt
    return 0
  | "p1-scope" :: rest =>
    let fRoot ← reqPathOpt rest "--formal-root"
    let e ← reqPathOpt rest "--exports"
    let o ← reqPathOpt rest "--output"
    let rangeExp ← reqPathOpt rest "--range-expected"
    FormalSuite.Exchange.P1Scope.runP1ScopeStage fRoot e rangeExp o
    return 0
  | "program-stage" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let st ← match getOpt rest "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
    let d ← reqPathOpt rest "--desugar"
    let w ← reqPathOpt rest "--work"
    let outOpt := (getOpt rest "--output").map System.FilePath.mk
    let bins := mkSixToolBins roots
    let toolBin := match st with
      | "program-desugar" => bins.desugarDiff
      | "program-builtins" => bins.builtinCheck
      | "program-coverage" => bins.coverageProgramDiff
      | _ => bins.desugarDiff
    FormalSuite.Exchange.Group3Programs.runProgramStage fRoot st toolBin d w outOpt
    return 0
  | "program-shard" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let st ← match getOpt rest "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
    let d ← reqPathOpt rest "--desugar"
    let w ← reqPathOpt rest "--work"
    let o ← reqPathOpt rest "--output"
    let perCase ← optNatStrict rest "--per-case-timeout" 60
    let firstIdx ← optNatNonNegStrict rest "--first" 0
    let lastIdx? ← optNatMaybeStrict rest "--last"
    let fk? ← match getOpt rest "--filter-keys" with
      | none => pure none
      | some p => do
        let txt ← IO.FS.readFile (System.FilePath.mk p)
        let mut set : Std.HashSet String := {}
        for line in txt.splitOn "\n" do
          let tr := line.trimAscii.toString
          if !tr.isEmpty then set := set.insert tr
        pure (some set)
    let bins := mkSixToolBins roots
    let toolBin := match st with
      | "desugar" => bins.desugarDiff
      | "builtins" => bins.builtinCheck
      | "coverage-program" => bins.coverageProgramDiff
      | _ => bins.desugarDiff
    FormalSuite.Exchange.Group3Programs.runProgramShardStage fRoot st toolBin d w o perCase fk? (hasFlag rest "--allow-mismatches") firstIdx lastIdx?
    return 0
  | "batch-profile" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let prof ← match getOpt rest "--profile" with | some s => pure s | none => throw (IO.userError "missing --profile")
    let r ← reqPathOpt rest "--rust-dir"
    let s := match getOpt rest "--solver" with
      | some p => System.FilePath.mk p
      | none => System.FilePath.mk "/nonexistent-solver"
    let w ← reqPathOpt rest "--work"
    let o ← reqPathOpt rest "--output"
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Programs.runBatchProfile fRoot bins s prof r w o
    return 0
  | "named-input" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let stem ← match getOpt rest "--stem" with | some s => pure s | none => throw (IO.userError "missing --stem")
    let d ← reqPathOpt rest "--desugar"
    let s ← reqPathOpt rest "--solver"
    let w ← reqPathOpt rest "--work"
    let o ← reqPathOpt rest "--output"
    let bins := mkSixToolBins roots
    FormalSuite.Exchange.Group3Programs.runNamedInput fRoot bins s stem d w o
    return 0
  | "list-value-length" :: rest =>
    let roots ← resolveRoots
    let c ← reqPathOpt rest "--cli"
    let o ← reqPathOpt rest "--output-dir"
    FormalSuite.Proof.Suite.runListValueLength roots c o
  | "range-known-differences" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let c ← reqPathOpt rest "--cli"
    let o ← reqPathOpt rest "--output-dir"
    FormalSuite.Exchange.Group4Range.runRangeKnownDifferences roots fRoot c o
    return 0
  | "range-budget" :: rest =>
    let roots ← resolveRoots
    let r ← reqPathOpt rest "--rust-dir"
    let e ← reqPathOpt rest "--expected"
    let o ← reqPathOpt rest "--output-dir"
    FormalSuite.Exchange.Group4Range.runRangeBudget roots r e o
    return 0
  | "range-sources" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let exp ← reqPathOpt rest "--exports"
    let srcs ← reqPathOpt rest "--sources"
    let repExp ← reqPathOpt rest "--report-expected"
    let repIn ← reqPathOpt rest "--report-inputs"
    let cli ← reqPathOpt rest "--cli"
    let o ← reqPathOpt rest "--output"
    FormalSuite.Exchange.RangeSources.runRangeSources roots fRoot exp srcs repExp repIn cli o
    return 0
  | "named-final" :: rest =>
    let fRoot ← reqPathOpt rest "--formal-root"
    let d ← reqPathOpt rest "--desugar"
    let c ← reqPathOpt rest "--coverage"
    let b2 ← reqPathOpt rest "--batch2"
    let expP := (getOpt rest "--expectations").map System.FilePath.mk |>.getD (fRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
    let o ← reqPathOpt rest "--output"
    -- Derive binary directory from the running executable so sandboxed `BENITOITE_FORMAL_REPO` works cleanly
    let binDir ← do
      let appDir? := (← IO.appPath).parent
      match appDir? with
      | some dir =>
        if (← (dir / "desugarDiff").pathExists) then pure dir
        else pure ((← resolveFormalRoot) / ".lake" / "build" / "bin")
      | none => pure ((← resolveFormalRoot) / ".lake" / "build" / "bin")
    -- Prefer staged sandbox processor directory (`<formalRoot>/processor`) before falling back to `BENITOITE_REPO`
    let procRoot ← do
      let stagedProc := fRoot / "processor"
      if (← (stagedProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "routing-manifest.json").pathExists) then
        pure stagedProc
      else
        match ← IO.getEnv "BENITOITE_REPO" with
        | some envProc =>
          let p := System.FilePath.mk envProc
          if (← (p / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "routing-manifest.json").pathExists) then
            pure p
          else
            pure (← resolveRoots).processor
        | none => pure (← resolveRoots).processor
    FormalSuite.Exchange.NamedFinal.runNamedFinal binDir procRoot fRoot d c b2 expP o (!hasFlag rest "--no-staged-reports")
    return 0
  | "budget-whole-inner" :: rest =>
    let roots ← resolveRoots
    let b ← reqPathOpt rest "--whole-budget"
    let expP ← reqPathOpt rest "--expectations"
    let o ← reqPathOpt rest "--output"
    let tSec ← optNatStrict rest "--timeout" 600
    FormalSuite.Exchange.Group4Range.runBudgetWholeInner roots b expP o tSec
    return 0
  | "record-projection" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let s ← reqPathOpt rest "--solver"
    let o ← reqPathOpt rest "--output"
    FormalSuite.Proof.Group4Proof.runRecordProjection roots fRoot s o
    return 0
  | "certificate-scan" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let pExe := (getOpt rest "--plan").map System.FilePath.mk |>.getD (roots.formal / ".lake" / "build" / "bin" / "formalPlan")
    let o ← reqPathOpt rest "--output"
    FormalSuite.Proof.Group4Proof.runCertificateScan roots fRoot pExe o
    return 0
  | "proof-recheck" :: rest =>
    let roots ← resolveRoots
    let fRoot ← reqPathOpt rest "--formal-root"
    let s ← reqPathOpt rest "--solver"
    let o ← reqPathOpt rest "--output"
    FormalSuite.Proof.Group4Proof.runProofRecheck roots fRoot s o
    return 0
  | "resource-trace" :: rest =>
    let t ← match getOpt rest "--traces" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --traces")
    let o := (getOpt rest "--output").map System.FilePath.mk
    FormalSuite.Tests.MiscTests.runResourceTraceDir t o
  | "independent" :: rest =>
    let roots ← resolveRoots
    let st ← match getOpt rest "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
    let o := (getOpt rest "--output").map System.FilePath.mk
    let fix := (getOpt rest "--fixture").map System.FilePath.mk
    let fRoot := (getOpt rest "--fixture-root").map System.FilePath.mk
    match st with
    | "width-independent" => FormalSuite.Tests.IndependentGroupA.runWidthIndependent roots o fix fRoot
    | "batch3-independent" => FormalSuite.Tests.IndependentGroupA.runBatch3Independent roots o fix fRoot
    | "batch2-independent" => FormalSuite.Tests.IndependentGroupA.runBatch2Independent roots o fix fRoot
    | "try-independent" => FormalSuite.Tests.IndependentGroupA.runTryIndependent roots o fix fRoot
    | "batch4-independent" => FormalSuite.Tests.IndependentGroupB.runBatch4Independent roots o fix fRoot
    | "extensible-independent" => FormalSuite.Tests.IndependentGroupB.runExtensibleIndependent roots o fix fRoot
    | "named-independent" => FormalSuite.Tests.IndependentGroupC.runNamedIndependent roots o fix fRoot
    | "range-independent" => FormalSuite.Tests.IndependentGroupC.runRangeIndependent roots o fRoot
    | other => throw (IO.userError s!"unknown independent stage: {other}")
  | "unported" :: rest =>
    let st := (getOpt rest "--stage").getD "unknown"
    throw (IO.userError s!"unimplemented stage '{st}': not implemented; cannot pass --final")
  | other :: _ =>
    throw (IO.userError s!"unknown subcommand: {other}\n{usageText}")

def main (args : List String) : IO UInt32 := do
  try
    dispatchCli args
  catch e =>
    (← IO.getStderr).putStrLn s!"formalSuite: {e}"
    return 2
