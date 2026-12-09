import Benitoite.Release.Refinement.StandardNumericRemainingResponse
import Benitoite.Release.Refinement.RangePureResults
import Benitoite.Release.Refinement.StandardFloatMathResponse
import Benitoite.Release.Refinement.StandardBytesResponse
import Benitoite.Release.Refinement.RangeCollectionResponses

/-! # 残るスカラー標準応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 数値の共通返却形式は、入力の範囲閉性を仮定せず閉じた応答を返す。 -/
theorem StandardNumericRemainingResponse.API.delta_rangesClosed
    (api : StandardNumericRemainingResponse.API) {b ts es rs ws out}
    (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold StandardNumericRemainingResponse.API.delta at h
  split at h
  · cases h
    exact StandardPureResults.reply_rangesClosed _ _
  · contradiction

/-- 文字の分類と変換は定数だけを返す。 -/
theorem StandardCharacterResponse.API.value_rangesScoped
    (api : StandardCharacterResponse.API) (c : Char) :
    (api.value c).RangesScoped 0 := by
  cases api <;> trivial

/-- 文字の実応答は入力の範囲条件なしで閉じる。 -/
theorem StandardCharacterResponse.API.delta_rangesClosed
    (api : StandardCharacterResponse.API) {b ts es rs ws out}
    (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold StandardCharacterResponse.API.delta at h
  split at h
  · split at h
    · cases h
      exact StandardCharacterResponse.API.value_rangesScoped _ _
    · cases h
  · cases h

/-- 整数の表記・解析・Float 変換は閉じた値だけを返す。 -/
theorem StandardIntegerTextResponse.delta_rangesClosed
    (k : Benitoite.Interval.IntKind) (api : StandardIntegerTextResponse.API)
    {b ts es rs ws out}
    (h : StandardIntegerTextResponse.delta k api b ts es rs ws = some out) :
    out.RangesClosed := by
  unfold StandardIntegerTextResponse.delta at h
  split at h
  · split at h
    · cases h
      exact StandardScalar.integerOption_rangesScoped _ _
    · obtain ⟨n, readN, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      trivial
    · obtain ⟨n, readN, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      trivial
    · cases h
  · cases h

/-- 浮動小数点数の実定数は範囲添字を持たない。 -/
theorem StandardFloatMathResponse.constant_rangesScoped (single : Bool) (n : Nat) :
    (StandardFloatMathResponse.constant single n).RangesScoped 0 := by
  cases single <;> trivial

/-- 丸めの出力では整数の Option の注釈も範囲について閉じる。 -/
theorem StandardFloatMathResponse.output_rangesScoped
    (single : Bool) (api : StandardFloatMathResponse.API) (n : Nat) :
    (StandardFloatMathResponse.output single api n).RangesScoped 0 := by
  unfold StandardFloatMathResponse.output
  split
  · exact StandardScalar.integerOption_rangesScoped _ _
  · exact StandardFloatMathResponse.constant_rangesScoped _ _

/-- 浮動小数点数の数学関数の実応答は閉じる。 -/
theorem StandardFloatMathResponse.delta_rangesClosed
    (single : Bool) (api : StandardFloatMathResponse.API) {b ts es rs ws out}
    (h : StandardFloatMathResponse.delta single api b ts es rs ws = some out) :
    out.RangesClosed := by
  unfold StandardFloatMathResponse.delta at h
  split at h
  · split at h
    · obtain ⟨n, readN, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      exact StandardFloatMathResponse.output_rangesScoped _ _ _
    · cases h
  · cases h

/-- Bytes の導入と射影はスカラー列だけを返す。 -/
theorem StandardBytesResponse.bytesListDelta_rangesClosed {b ts es rs ws out}
    (h : StandardBytesResponse.bytesListDelta b ts es rs ws = some out) :
    out.RangesClosed := by
  unfold StandardBytesResponse.bytesListDelta at h
  split at h
  · obtain ⟨ns, readNS, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    trivial
  · split at h
    · cases h
      apply Val.rangesScopedList_iff.mpr
      intro v hv
      obtain ⟨n, memN, rfl⟩ := List.mem_map.mp hv
      trivial
    · cases h
  · cases h

/-- Bytes と文字列の長さを含む実部分表は閉じた応答を返す。 -/
theorem StandardBytesResponse.API.delta_rangesClosed
    (api : StandardBytesResponse.API) {b ts es rs ws out}
    (h : api.delta b ts es rs ws = some out) : out.RangesClosed := by
  cases api
  all_goals first
    | exact StandardCollections.lengthDelta_rangesClosed h
    | exact StandardBytesResponse.bytesListDelta_rangesClosed h

end
end Benitoite.Release.Refinement
