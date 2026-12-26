/-
Cargo test output verification, split out of `FormalPlan/Prepare.lean` so that
only stages with `verifyCargoTests` carry this code in their task key.
-/
namespace FormalPlan.CargoTestEval

/--
Verify Cargo test output contains `test result: ok. N passed;` with total `N >= 1`
and `0 failed`. Prevents silent 0-test filter passes.
-/
def verifyCargoTestOutput (stageName stdout stderr : String) : Except String Nat := do
  let combined := stdout ++ "\n" ++ stderr
  let mut totalPassed : Nat := 0
  let mut sawResult := false
  for line in combined.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "test result:" then
      sawResult := true
      if !t.startsWith "test result: ok." then
        throw s!"{stageName}: cargo test reported non-ok result: {t}"
      let afterOk := (t.drop "test result: ok.".length).trimAsciiStart.toString
      let tokens := afterOk.splitOn " "
      match tokens with
      | numStr :: label :: _ =>
        if !label.startsWith "passed" then
          throw s!"{stageName}: unexpected cargo test summary format: {t}"
        match numStr.toNat? with
        | some n => totalPassed := totalPassed + n
        | none => throw s!"{stageName}: could not parse passed test count in: {t}"
      | _ => throw s!"{stageName}: malformed cargo test summary: {t}"
  if !sawResult then
    throw s!"{stageName}: missing 'test result: ok.' summary line in cargo test output"
  if totalPassed == 0 then
    throw s!"{stageName}: cargo test matched 0 tests (expected >= 1)"
  return totalPassed


end FormalPlan.CargoTestEval
