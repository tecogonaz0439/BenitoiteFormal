/-
Task counts, split out of `FormalPlan/Types.lean` so that result evaluation
(`FormalPlan.ResultEval`) can depend on the counts alone instead of importing
the whole plan data model (keys, provenance, store records).
The namespace stays `FormalPlan.Types`, so existing references to
`TaskCounts` and `TaskCounts.add` are unchanged.
-/
import Lean.Data.Json

namespace FormalPlan.Types
open Lean

structure TaskCounts where
  matched : Nat := 0
  mismatched : Nat := 0
  outside : Nat := 0
  excluded : Nat := 0
  notReached : Nat := 0
  p1Violations : Nat := 0
  deriving BEq, Repr, ToJson, FromJson, Inhabited

def TaskCounts.add (a b : TaskCounts) : TaskCounts := {
  matched := a.matched + b.matched
  mismatched := a.mismatched + b.mismatched
  outside := a.outside + b.outside
  excluded := a.excluded + b.excluded
  notReached := a.notReached + b.notReached
  p1Violations := a.p1Violations + b.p1Violations
}

end FormalPlan.Types
