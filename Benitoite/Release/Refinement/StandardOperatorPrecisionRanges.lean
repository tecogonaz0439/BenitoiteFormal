import Benitoite.Release.Refinement.StandardOperatorPrecision
import Benitoite.Release.Refinement.StandardEqualityPrecision
import Benitoite.Release.Refinement.StandardDivModPrecision
import Benitoite.Release.Refinement.RangeTableProviderResponses

namespace Benitoite.Release.Refinement.StandardOperatorPrecision
open StandardScalar
noncomputable section

/-- 精密な別名は旧δと同じ引数を読み、同じ範囲閉性を保つ。 -/
theorem Entry.delta_rangesClosed (entry : Entry) : DeltaRangesClosed entry.delta := by
  intro b ts es rs ws out ht he hw h
  cases entry with
  | order k op => exact k.delta_rangesClosed (b := (.order k op : Entry).original) h
  | add k => exact integerDelta_rangesClosed (name := (.add k : Entry).original) h
  | subtract k => exact integerDelta_rangesClosed (name := (.subtract k : Entry).original) h
  | negate k => exact integerDelta_rangesClosed (name := (.negate k : Entry).original) h
  | widen k =>
    cases k with
    | byte => exact byteDelta_rangesClosed (name := (.widen .byte : Entry).original) h
    | _ => exact integerDelta_rangesClosed (name := (Entry.widen _).original) h

theorem table_delta_rangesClosed (base : Builtins) : DeltaRangesClosed (table base).delta := by
  intro b ts es rs ws out ht he hw h
  change (dispatch b).bind _ = some out at h
  obtain ⟨entry,_,reply⟩ := Option.bind_eq_some_iff.mp h
  exact entry.delta_rangesClosed b ts es rs ws out ht he hw reply

end
end Benitoite.Release.Refinement.StandardOperatorPrecision

namespace Benitoite.Release.Refinement.StandardEqualityPrecision
noncomputable section

/-- スカラーの等号の精密な別名は構造の等号の実δを使い、同じ範囲閉性を保つ。 -/
theorem table_delta_rangesClosed (base : Builtins) : DeltaRangesClosed (table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (dispatch b).bind _ = some out at h
  obtain ⟨entry,_,reply⟩ := Option.bind_eq_some_iff.mp h
  exact StandardStructuralEqualityResponse.delta_rangesClosed (b := entry.polymorphic) reply

end
end Benitoite.Release.Refinement.StandardEqualityPrecision

namespace Benitoite.Release.Refinement.StandardDivModPrecision
noncomputable section

/-- 整数の商と余りの精密な別名は元の演算子の実δを使い、同じ範囲閉性を保つ。 -/
theorem table_delta_rangesClosed (base : Builtins) : DeltaRangesClosed (table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (dispatch b).bind _ = some out at h
  obtain ⟨entry,_,reply⟩ := Option.bind_eq_some_iff.mp h
  exact StandardIntegerOperatorResponse.delta_rangesClosed entry.kind entry.modulo reply

end
end Benitoite.Release.Refinement.StandardDivModPrecision
