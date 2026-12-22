/-
Result-determining evaluation rules for a stage run: reading the counts a
stage reports, the pass/fail verdict, template expansion, and the fixed
environment handed to every stage process.

This module is deliberately small and imports neither the process monitor
(`FormalCore.Sys.Process`), the store (`FormalPlan.Cas`), the plan builder
(`FormalPlan.Prepare`), nor the stage catalog (`FormalPlan.Catalog`).
Every stage executed through `formalPlan run` carries this module's
semantic closure in its task key, so changing any rule here invalidates
every previously passed result, while changing the monitor, the store, or
the catalog wiring does not.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalPlan.CountTypes

namespace FormalPlan.ResultEval
open Lean
open FormalCore.Json.Strict
open FormalPlan.Types

/-- Expand `$SANDBOX`, `$OUT`, `$FORMAL`, `$PROCESSOR`, `$PLAN`, `$SUITE`,
    `$BUNDLE_SOLVER`, `$SOLVER`, `$CLI`, and `$LAKE` in a command template.
    The replacements are applied in this fixed order. -/
def expandTemplate (s sandboxDir outDir formalRoot processorRoot planExe suiteExe
    cargoBase lakeCmd : String) : String :=
  let solver := cargoBase ++ "/formal-exchange/debug/examples/answer_proof_queries"
  let bundleSolver := cargoBase ++ "/formal-exchange/debug/examples/answer_standard_bundle_queries"
  let cli := cargoBase ++ "/formal-cli/debug/benitoite"
  s.replace "$SANDBOX" sandboxDir
    |>.replace "$OUT" outDir
    |>.replace "$FORMAL" formalRoot
    |>.replace "$PROCESSOR" processorRoot
    |>.replace "$PLAN" planExe
    |>.replace "$SUITE" suiteExe
    |>.replace "$BUNDLE_SOLVER" bundleSolver
    |>.replace "$SOLVER" solver
    |>.replace "$CLI" cli
    |>.replace "$LAKE" lakeCmd

/-- The fixed environment of every stage process: the two repository roots,
    the store-local temporary directory, the Cargo target directory for the
    stage, and disabled Cargo incrementality. Values are paths supplied by
    the caller; the names and the fixed `CARGO_INCREMENTAL=0` are the
    convention decided here. -/
def fixedEnv (processorRoot formalRoot tmpDir cargoTargetDir : String) :
    Array (String × Option String) := #[
  ("BENITOITE_REPO", some processorRoot),
  ("BENITOITE_FORMAL_REPO", some formalRoot),
  ("BENITOITE_FORMAL_TMP", some tmpDir),
  ("CARGO_TARGET_DIR", some cargoTargetDir),
  ("CARGO_INCREMENTAL", some "0")
]

/-- Variables a stage process receives from the parent's environment when
    the parent has them (by name only; the values are the machine's own and
    stay out of every key). `CARGO_HOME`, `RUSTUP_HOME`, and `ELAN_HOME`
    fall back to the parent's `HOME` (`stageEnv`); nothing else of the
    parent's environment reaches a stage (no `RUSTFLAGS`,
    `CARGO_ENCODED_RUSTFLAGS`, `RUST_TEST_THREADS`, or further `BENITOITE_*`). -/
def inheritedEnvNames : List String :=
  ["PATH", "CARGO_HOME", "RUSTUP_HOME", "ELAN_HOME", "SDKROOT", "DEVELOPER_DIR"]

/-- The parent variables `stageEnv` reads: the inherited names and `HOME`
    (only to locate the toolchain homes). -/
def parentEnvReads : List String := inheritedEnvNames ++ ["HOME"]

/-- The whole environment of a stage process, which starts from an empty
    environment: `fixedEnv` (with the stage's own temporary directory as
    `BENITOITE_FORMAL_TMP`), the same directory as `TMPDIR`, `TMP`, and
    `TEMP`, the stage's empty directory as `HOME`, the fixed `LANG=C.UTF-8`
    and `TZ=UTC`, and the `inheritedEnvNames` the parent has (`parent`
    lists the parent's values for `parentEnvReads`). A missing
    `CARGO_HOME`, `RUSTUP_HOME`, or `ELAN_HOME` is resolved to `.cargo`,
    `.rustup`, or `.elan` under the parent's `HOME`, where the toolchain
    installers put them. Empty values count as missing. -/
def stageEnv (processorRoot formalRoot tmpDir cargoTargetDir homeDir : String)
    (parent : List (String × String)) : Array (String × Option String) := Id.run do
  let look (k : String) : Option String :=
    match parent.find? (·.1 == k) with
    | some (_, v) => if v.isEmpty then none else some v
    | none => none
  let mut env := fixedEnv processorRoot formalRoot tmpDir cargoTargetDir ++ #[
    ("TMPDIR", some tmpDir), ("TMP", some tmpDir), ("TEMP", some tmpDir),
    ("HOME", some homeDir),
    ("LANG", some "C.UTF-8"),
    ("TZ", some "UTC")
  ]
  let toolHomes : List (String × String) :=
    [("CARGO_HOME", ".cargo"), ("RUSTUP_HOME", ".rustup"), ("ELAN_HOME", ".elan")]
  for k in inheritedEnvNames do
    let v? := match look k, toolHomes.find? (·.1 == k), look "HOME" with
      | some v, _, _ => some v
      | none, some (_, sub), some home => some s!"{home}/{sub}"
      | none, _, _ => none
    if let some v := v? then
      env := env.push (k, some v)
  return env

/-- Extract `TaskCounts` from a stage output JSON document: either a bare
    counts object, a `counts` field, or the suite/report shapes with
    `matched`/`mismatched` (plus `fuelExhausted`) or `passed`/`failed`. -/
def parseCountsJson (j : Json) : Option TaskCounts :=
  if let .ok c := (fromJson? j : Except String TaskCounts) then
    some c
  else if let .ok cj := j.getObjVal? "counts" then
    (fromJson? cj : Except String TaskCounts).toOption
  else
    let m1 := (j.getObjValAs? Nat "matched").toOption
    let m2 := (j.getObjValAs? Nat "mismatched").toOption
    let f1 := (j.getObjValAs? Nat "fuelExhausted").toOption
    let p1 := (j.getObjValAs? Nat "p1Violations").toOption
    let pPass := (j.getObjValAs? Nat "passed").toOption
    let pFail := (j.getObjValAs? Nat "failed").toOption
    let outN := (j.getObjValAs? Nat "outside").toOption.getD 0
    let excN := (j.getObjValAs? Nat "excluded").toOption.getD 0
    let nrN := (j.getObjValAs? Nat "notReached").toOption.getD 0
    match m1, m2, pPass, pFail with
    | some matched, some mismatched, _, _ =>
      some {
        matched := matched
        mismatched := mismatched + f1.getD 0
        outside := outN
        excluded := excN
        notReached := nrN
        p1Violations := p1.getD 0
      }
    | _, _, some passed, some failed =>
      some {
        matched := passed
        mismatched := failed
        outside := outN
        excluded := excN
        notReached := nrN
        p1Violations := p1.getD 0
      }
    | _, _, _, _ => none

/-- Output file names consulted, in order, when a stage reports counts. -/
def countsCandidateFiles : List String := [
  "counts.json", "summary.json", "report.json", "future-report.json",
  "coverage-shard.json", "coverage-views-shard.json",
  "vm-summary.json", "exchange-tests.json", "interval-tests.json",
  "proof-tests.json", "misc-tests.json", "axioms.json", "check-axioms.json",
  "cert-axioms.json", "proj-axioms.json", "retry-bundle.json"
]

/-- Parse optional structured `TaskCounts` from task output JSON files. -/
def readOptionalCounts (outDir : System.FilePath) : IO TaskCounts := do
  for name in countsCandidateFiles do
    let p := outDir / name
    if (← p.pathExists) then
      try
        let j ← readFileStrict p
        if let some c := parseCountsJson j then
          return c
      catch _ => pure ()
  return {}

/-- The pass verdict for a stage execution: exit code 0, neither timed out
    nor killed for exceeding its memory limit, no gate error (measurement,
    isolation, sandbox, or output verification), and zero P1 violations
    and mismatches in the reported counts. -/
def isPassed (exitCode : Nat) (timedOut oomKilled gateOk : Bool) (counts : TaskCounts) : Bool :=
  exitCode == 0 && !timedOut && !oomKilled && gateOk &&
    counts.p1Violations == 0 && counts.mismatched == 0

/-- Facts about one stage execution that the verdict is composed from.
    The runner only collects these (running the process and any IO
    verifications the predicates below select); every decision that turns
    facts into a gate error, a pass verdict, or a failure reason is made
    here, so changing a condition changes every run stage's key. -/
structure RunFacts where
  exitCode : Nat
  timedOut : Bool
  oomKilled : Bool
  measurementError? : Option String
  processGroup : Bool
  memoryMeasured : Bool
  peakRssBytes : Option Nat
  hasMemoryLimit : Bool
  deriving Repr, Inhabited

/-- The resource-enforcement gate: measurement must have succeeded, the
    process group and memory measurement must be recorded, and a
    memory-limited stage must carry a recorded peak. -/
def gateError (f : RunFacts) : Option String :=
  match f.measurementError? with
  | some merr => some s!"process-tree RSS measurement failed: {merr}"
  | none =>
    if !f.processGroup || !f.memoryMeasured then
      some s!"resource-limit enforcement incomplete (processGroup={f.processGroup}, memoryMeasured={f.memoryMeasured})"
    else if f.hasMemoryLimit && f.peakRssBytes.isNone then
      some "resource-limit enforcement incomplete (peakRssBytes is missing for a memory-limited stage)"
    else none

/-- Whether the post-run sandbox-input verification runs at all. -/
def shouldVerifyIsolated (gate : Option String) (hasIsolatedInputs : Bool) : Bool :=
  gate.isNone && hasIsolatedInputs

/-- Whether the post-run live-source verification runs at all. -/
def shouldVerifySources (gate : Option String) (hasSourceChecks : Bool) : Bool :=
  gate.isNone && hasSourceChecks

/-- Whether output verifications (Cargo test output, Lean build output)
    may run: the execution itself must be clean so far. -/
def shouldVerifyOutputs (f : RunFacts) (gate : Option String) : Bool :=
  gate.isNone && f.exitCode == 0 && !f.timedOut && !f.oomKilled

/-- Whether Cargo test output verification runs for this stage. -/
def shouldVerifyCargoTests (f : RunFacts) (gate : Option String) (taskFlag : Bool) : Bool :=
  shouldVerifyOutputs f gate && taskFlag

/-- Whether Lean build output verification runs for this stage. -/
def shouldVerifyLeanBuild (f : RunFacts) (gate : Option String) (taskFlag : Bool) : Bool :=
  shouldVerifyOutputs f gate && taskFlag

/-- The pass verdict over collected facts and the accumulated gate error. -/
def isPassedFacts (f : RunFacts) (gate : Option String) (counts : TaskCounts) : Bool :=
  isPassed f.exitCode f.timedOut f.oomKilled gate.isNone counts

/-- The failure reason, in priority order: timeout, memory limit, gate
    error, P1 violations, mismatches, then the exit code. -/
def failureReason (f : RunFacts) (gate : Option String) (counts : TaskCounts)
    (timeoutSec : Nat) : Option String :=
  if f.timedOut then some s!"timeout ({timeoutSec}s)"
  else if f.oomKilled then some "memory limit exceeded (OOM)"
  else if let some ge := gate then some ge
  else if counts.p1Violations > 0 then some s!"P1 violations: {counts.p1Violations}"
  else if counts.mismatched > 0 then some s!"mismatches: {counts.mismatched}"
  else if f.exitCode != 0 then some s!"exit code {f.exitCode}"
  else none

end FormalPlan.ResultEval
