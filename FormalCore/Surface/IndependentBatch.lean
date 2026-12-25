/-
The input that `surface-all` checks with an independent batch proof cycle.

`surface-all` (`FormalSuite.Proof.SurfaceAll`, read by
`FormalSuite.Proof.SurfacePart`) checks this one input with the production
entry and with a batch proof cycle that reuses none of the strict entry's
round-0 certificates, and `finalize --final` (`FormalPlan.Finalize`) checks
that the stage's reports show that check for this input. The value is
defined once here, below both, because `formalPlan` does not import
`FormalSuite`: were the two sides to hold separate copies, they could
drift apart. Since this module is in the closure of the `surface-all`
stage's executable, the stage's task key changes whenever the value does.
-/

namespace FormalCore.Surface.IndependentBatch

/-- The `(group, input)` key of the independent batch input. -/
def independentBatchKey : String × String :=
  ("golden", "testdata/warnings/width-arithmetic.bnt")

end FormalCore.Surface.IndependentBatch
