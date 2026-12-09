import Benitoite.Release.Refinement.RangeScopedIOResponses
import Benitoite.Release.Refinement.RangeBuiltinResponses
import Benitoite.Release.Refinement.ModelTargets
import Benitoite.Release.Refinement.ModelHttpConditions

/-! # ファイル・HTTP の実モデルの IO 応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

theorem ModelTargets.io_rangesClosed : IORangesClosed ModelTargets.ioResponse := by
  intro b ts es ws out obs _ _ _ h
  exact ModelTargets.ioResponse_rangesClosed h

theorem ModelHttp.io_rangesClosed : IORangesClosed ModelHttp.ioResponse := by
  intro b ts es ws out obs _ _ _ h
  exact ModelHttp.ioResponse_rangesClosed h

end
end Benitoite.Release.Refinement
