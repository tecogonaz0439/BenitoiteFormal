/-
The refusal of extra Lake arguments from the parent's environment.

`BENITOITE_LAKE_CMD` selects where the `lake` executable is (a machine's
own tool location, like `PATH`). Extra arguments in `BENITOITE_LAKE_ARGS`
would change how a stage's Lake runs without entering its task key, so the
tool refuses a non-empty value instead of passing it on. The runner and the
bundle retry both call this, so every Lake invocation follows one rule.
-/

namespace FormalPlan.LakeArgs

/-- The refusal for a value of `BENITOITE_LAKE_ARGS`: none when it is unset
    or empty. -/
def lakeArgsError (value? : Option String) : Option String :=
  match value? with
  | some v =>
    if v.isEmpty then none
    else some s!"BENITOITE_LAKE_ARGS is set ('{v}'): extra Lake arguments from the environment would change a stage outside its task key; unset it (BENITOITE_LAKE_CMD may still select the lake executable)"
  | none => none

/-- Throw when the parent's environment sets `BENITOITE_LAKE_ARGS`. -/
def refuseParentLakeArgs : IO Unit := do
  if let some e := lakeArgsError (← IO.getEnv "BENITOITE_LAKE_ARGS") then
    throw (IO.userError e)

end FormalPlan.LakeArgs
