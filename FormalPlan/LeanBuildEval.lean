/-
Lean build output verification, split out of `FormalPlan/Prepare.lean` so that
only stages with `verifyLeanBuild` carry this code in their task key.
-/
namespace FormalPlan.LeanBuildEval

/--
Verify Lean `lake build` output reports `Build completed successfully (N jobs)` with `N >= 1`
and contains zero `sorry`/`sorryAx` warnings.
-/
def verifyLeanBuildOutput (stageName stdout stderr : String) : Except String Unit := do
  let combined := stdout ++ "\n" ++ stderr
  for forbidden in ["declaration uses 'sorry'", "declaration uses `sorry`", "sorryAx", "uses 'sorry'", "uses `sorry`"] do
    if (combined.splitOn forbidden).length > 1 then
      throw s!"{stageName}: forbidden '{forbidden}' found in Lean build output"
  let marker := "Build completed successfully ("
  match combined.splitOn marker with
  | _ :: rest :: _ =>
    match rest.splitOn " jobs)" with
    | countStr :: _ =>
      match countStr.trimAscii.toString.toNat? with
      | some n =>
        if n >= 1 then return ()
        else throw s!"{stageName}: Lean build reported 0 jobs (expected >= 1)"
      | none => throw s!"{stageName}: malformed job count in Lean build output: '{countStr}'"
    | _ => throw s!"{stageName}: malformed 'Build completed successfully (... jobs)' line"
  | _ =>
    throw s!"{stageName}: missing 'Build completed successfully (N jobs)' in Lean build output"


end FormalPlan.LeanBuildEval
