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
    `$SOLVER`, `$CLI`, and `$LAKE` in a command template. The replacements
    are applied in this fixed order. -/
def expandTemplate (s sandboxDir outDir formalRoot processorRoot planExe suiteExe
    cargoBase lakeCmd : String) : String :=
  let solver := cargoBase ++ "/formal-exchange/debug/examples/answer_proof_queries"
  let cli := cargoBase ++ "/formal-cli/debug/benitoite"
  s.replace "$SANDBOX" sandboxDir
    |>.replace "$OUT" outDir
    |>.replace "$FORMAL" formalRoot
    |>.replace "$PROCESSOR" processorRoot
    |>.replace "$PLAN" planExe
    |>.replace "$SUITE" suiteExe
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

end FormalPlan.ResultEval
