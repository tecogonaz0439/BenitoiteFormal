import Benitoite.Release.Refinement.StandardStructuralEqualityResponse
import Benitoite.Release.Refinement.PredicateResponse
import Benitoite.Release.Refinement.RangeResponse

/-! # 比較と述語の実際の Boolean 応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

theorem StandardStructuralEqualityResponse.reply_rangesClosed (equal : Bool) (left right : Val) :
    (StandardStructuralEqualityResponse.reply equal left right).RangesClosed := by
  unfold StandardStructuralEqualityResponse.reply
  split <;> trivial

theorem StandardStructuralEqualityResponse.delta_rangesClosed {b ts es rs ws out}
    (h : StandardStructuralEqualityResponse.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold StandardStructuralEqualityResponse.delta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h <;> exact StandardStructuralEqualityResponse.reply_rangesClosed _ _ _

theorem PredicateResponse.API.delta_rangesClosed (api : PredicateResponse.API)
    {b ts es rs ws out} (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold PredicateResponse.API.delta at h
  split at h
  all_goals simp_all
  all_goals cases h <;> trivial

end
end Benitoite.Release.Refinement
