import Benitoite.Release.Refinement.RangePureResults
import Benitoite.Release.Refinement.StandardStringOrdinaryResponse
import Benitoite.Release.Refinement.StandardBytesOrdinaryResponse

/-! # 文字列とバイト列の実際の純粋応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

namespace StandardStringOrdinaryResponse

/-- 共通符号化を使う実際の文字列応答は、正常値の注釈と保持値も閉じる。 -/
theorem API.delta_rangesClosed (api : API) {b ts es rs ws out}
    (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold API.delta at h
  split at h
  · cases Option.some.inj h
    exact StandardPureResults.reply_rangesClosed api.resultKind (api.evaluate ws)
  · cases h

end StandardStringOrdinaryResponse

namespace StandardBytesOrdinaryResponse

/-- 共通符号化を使う実際のバイト列応答は、正常値の注釈と保持値も閉じる。 -/
theorem API.delta_rangesClosed (api : API) {b ts es rs ws out}
    (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold API.delta at h
  split at h
  · cases Option.some.inj h
    exact StandardPureResults.reply_rangesClosed api.resultKind (api.evaluate ws)
  · cases h

end StandardBytesOrdinaryResponse

end
end Benitoite.Release.Refinement
