/-
Expectation drafting (`draft-expectations`), split out of
`FormalPlan/Checks.lean`.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.CliArgs

namespace FormalPlan.Checks
open Lean
open FormalCore.CliArgs
open FormalCore.Json.Strict
open FormalCore.Repo.Roots

/-- Build pre-approval draft expectations from `formal-fragment-rejections.json` and `formal-surface-expectations.json`. -/
def draftExpectations (roots : RepoRoots) (outputPath : System.FilePath) : IO UInt32 := do
  let fragPath := roots.formal / "scripts" / "check" / "fixtures" / "formal-fragment-rejections.json"
  let expPath := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let frags ← IO.ofExcept (← readFileStrict fragPath).getArr?
  let exps ← IO.ofExcept (← readFileStrict expPath).getArr?
  let draft := Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("fragmentRejections", Json.arr frags),
    ("approvedExpectations", Json.arr exps),
    ("unexplained", Json.arr #[])
  ]
  writePretty outputPath draft
  IO.println s!"wrote draft expectations ({frags.size} fragments, {exps.size} approved) to {outputPath}"
  return 0









private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- `draft-expectations` command entry point. -/
def cliMainDraftExpectations (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let out ← cliReqAbsOpt args "--output"
  draftExpectations roots out

end FormalPlan.Checks
