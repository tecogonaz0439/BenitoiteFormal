import Benitoite.Release.Refinement.StandardOperatorResponse
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.RangeRemainingScalarResponses

/-! # 算術と文字列の演算子の実応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

namespace StandardStringOperatorResponse

theorem reply_rangesClosed (api : API) (a b : String) : (reply api a b).RangesClosed := by
  cases api <;> dsimp [reply]
  case add => split <;> trivial
  all_goals trivial

theorem delta_rangesClosed (api : API) {b ts es rs ws out}
    (h : delta api b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h
  all_goals exact reply_rangesClosed _ _ _

end StandardStringOperatorResponse

namespace StandardDecimalOperatorResponse

theorem outcome_rangesClosed (value : Option DecimalValue) : (outcome value).RangesClosed := by
  cases value <;> trivial

theorem reply_rangesClosed (api : API) (a : Int) (s : Nat) (b : Int) (t : Nat) :
    (reply api a s b t).RangesClosed := by
  unfold reply
  split
  · trivial
  · exact outcome_rangesClosed _

theorem delta_rangesClosed (api : API) {b ts es rs ws out}
    (h : delta api b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h
  all_goals exact reply_rangesClosed _ _ _ _ _

end StandardDecimalOperatorResponse

namespace StandardFloatOperatorResponse

theorem delta_rangesClosed (single : Bool) (api : API) {b ts es rs ws out}
    (h : delta single api b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  · split at h
    · split at h
      · obtain ⟨n, _, same⟩ := Option.map_eq_some_iff.mp h
        cases same
        exact StandardFloatMathResponse.constant_rangesScoped _ _
      · cases h
    · split at h
      · obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact StandardFloatMathResponse.constant_rangesScoped _ _
      · cases h
  · cases h

end StandardFloatOperatorResponse

namespace StandardIntegerOperatorResponse

theorem delta_rangesClosed (kind : Benitoite.Interval.IntKind) (modulo : Bool) {b ts es rs ws out}
    (h : delta kind modulo b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  · split at h
    · obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact StandardScalar.integerBinaryDelta_rangesClosed _ _ _ _
    · cases h
  · cases h

end StandardIntegerOperatorResponse

namespace StandardOperatorResponse

/-- 各出典の実際の応答を読む演算子の振分けも範囲閉性を保つ。 -/
theorem Entry.delta_rangesClosed (entry : Entry) {b ts es rs ws out}
    (h : entry.delta b ts es rs ws = some out) : out.RangesClosed := by
  cases entry with
  | integer kind modulo => exact StandardIntegerOperatorResponse.delta_rangesClosed kind modulo h
  | floating single api => exact StandardFloatOperatorResponse.delta_rangesClosed single api h
  | decimal api => exact StandardDecimalOperatorResponse.delta_rangesClosed api h
  | string api => exact StandardStringOperatorResponse.delta_rangesClosed api h

end StandardOperatorResponse

end
end Benitoite.Release.Refinement
