import Benitoite.Release.Refinement.StandardScalarResponse
import Benitoite.Release.Refinement.StandardOrderResponse
import Benitoite.Release.Refinement.StandardByteStringResponse
import Benitoite.Release.Refinement.RangeDecimalResponses

/-! # スカラーの公開応答表への範囲閉性の接続 -/
namespace Benitoite.Release.Refinement
noncomputable section

theorem StandardScalarResponse.API.delta_rangesClosed (api : StandardScalarResponse.API)
    {b ts es rs ws out} (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  cases api <;> first
    | exact StandardScalar.byteDelta_rangesClosed h
    | exact StandardScalar.characterDelta_rangesClosed h
    | exact StandardScalar.float32Delta_rangesClosed h
    | exact StandardScalar.float64Delta_rangesClosed h

theorem StandardOrderResponse.Kind.delta_rangesClosed (kind : StandardOrderResponse.Kind)
    {b ts es rs ws out} (h : kind.delta b ts es rs ws = some out) : out.RangesClosed := by
  cases kind <;> first
    | exact StandardScalar.byteDelta_rangesClosed h
    | exact StandardScalar.characterDelta_rangesClosed h
    | exact StandardScalar.float32Delta_rangesClosed h
    | exact StandardScalar.float64Delta_rangesClosed h
    | exact StandardScalar.decimalDelta_rangesClosed h
    | exact StandardScalar.integerDelta_rangesClosed h

theorem StandardByteStringResponse.delta_rangesClosed {b ts es rs ws out}
    (h : StandardByteStringResponse.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold StandardByteStringResponse.delta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h <;> trivial

end
end Benitoite.Release.Refinement
