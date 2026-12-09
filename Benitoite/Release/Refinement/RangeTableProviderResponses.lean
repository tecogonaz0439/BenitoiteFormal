import Benitoite.Release.Refinement.RangeBuiltinResponses
import Benitoite.Release.Refinement.RangeScalarProviders
import Benitoite.Release.Refinement.RangePureProviderResponses
import Benitoite.Release.Refinement.RangeRemainingScalarResponses
import Benitoite.Release.Refinement.RangeListResponses
import Benitoite.Release.Refinement.RangeBooleanProviders
import Benitoite.Release.Refinement.RangeOperatorResponses
import Benitoite.Release.Refinement.StandardIntegerAPI
import Benitoite.Release.Refinement.StandardConversionResponse
import Benitoite.Release.Refinement.StandardArithmeticResponse
import Benitoite.Release.Refinement.StandardDecimalResponse

/-! # 実際の標準応答表の範囲閉性

選択された API の応答の補題を読む。表の選択だけを分解し、評価の計算は展開しない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 文字の表は選択した API の閉じた応答を返す。 -/
theorem StandardCharacterResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardCharacterResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact outcomeRanges_of_findSome StandardCharacterResponse.API.all
    (fun api => api.delta b ts es rs ws) (fun api _ reply => api.delta_rangesClosed reply) h

/-- 文字列の通常表は選択した API の閉じた応答を返す。 -/
theorem StandardStringOrdinaryResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardStringOrdinaryResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardStringOrdinaryResponse.dispatch b).bind _ = some out at h
  obtain ⟨api, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact api.delta_rangesClosed reply

/-- バイト列の通常表は選択した API の閉じた応答を返す。 -/
theorem StandardBytesOrdinaryResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardBytesOrdinaryResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardBytesOrdinaryResponse.dispatch b).bind _ = some out at h
  obtain ⟨api, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact api.delta_rangesClosed reply

/-- 数値の残る通常表は選択した API の閉じた応答を返す。 -/
theorem StandardNumericRemainingResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardNumericRemainingResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardNumericRemainingResponse.dispatch b).bind _ = some out at h
  obtain ⟨api, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact api.delta_rangesClosed reply

/-- スカラー表の振分け先はどれも閉じた値だけを返す。 -/
theorem StandardScalarResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardScalarResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  dsimp only [StandardScalarResponse.table] at h
  split at h
  · exact StandardScalar.byteDelta_rangesClosed h
  · split at h
    · exact StandardScalar.characterDelta_rangesClosed h
    · split at h
      · exact StandardScalar.float32Delta_rangesClosed h
      · exact StandardScalar.float64Delta_rangesClosed h

/-- Bytes の表は変換か長さの実応答を読む。 -/
theorem StandardBytesResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardBytesResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  dsimp only [StandardBytesResponse.table] at h
  split at h
  · exact StandardBytesResponse.bytesListDelta_rangesClosed h
  · exact StandardCollections.lengthDelta_rangesClosed h

/-- List の表は、実引数に保持された値の範囲閉性を保つ。 -/
theorem StandardListResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardListResponse.table base).delta := by
  intro b ts es rs ws out _ _ hw h
  dsimp only [StandardListResponse.table] at h
  split at h
  · exact StandardCollections.lengthDelta_rangesClosed h
  · split at h
    · exact StandardCollections.insertDelta_rangesClosed hw h
    · exact StandardCollections.sequenceDelta_rangesClosed hw h

/-- 残る List の表も選択した実 API の範囲閉性を保つ。 -/
theorem StandardListRemainingResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardListRemainingResponse.table base).delta := by
  intro b ts es rs ws out ht _ hw h
  dsimp only [StandardListRemainingResponse.table] at h
  split at h
  · exact StandardListRemainingResponse.rangeDelta_rangesClosed h
  · obtain ⟨api, _, reply⟩ := Option.bind_eq_some_iff.mp h
    exact StandardListRemainingResponse.delta_rangesClosed api ht hw reply

/-- 整数の表記・解析の表は選択した種類と API の実応答を読む。 -/
theorem StandardIntegerTextResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardIntegerTextResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardIntegerTextResponse.dispatch b).bind _ = some out at h
  obtain ⟨⟨kind, api⟩, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact StandardIntegerTextResponse.delta_rangesClosed kind api reply

/-- 浮動小数点数学関数の表は選択した精度と API の実応答を読む。 -/
theorem StandardFloatMathResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardFloatMathResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardFloatMathResponse.dispatch b).bind _ = some out at h
  obtain ⟨⟨single, api⟩, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact StandardFloatMathResponse.delta_rangesClosed single api reply

/-- 演算子の表は選択した行の実応答を読む。 -/
theorem StandardOperatorResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardOperatorResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change (StandardOperatorResponse.dispatch b).bind _ = some out at h
  obtain ⟨entry, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact entry.delta_rangesClosed reply

/-- 順序比較の振分け先はどれも範囲閉な応答を返す。 -/
theorem StandardOrderResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardOrderResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  dsimp only [StandardOrderResponse.table] at h
  split at h
  · exact StandardScalar.byteDelta_rangesClosed h
  · split at h
    · exact StandardScalar.characterDelta_rangesClosed h
    · split at h
      · exact StandardScalar.float32Delta_rangesClosed h
      · split at h
        · exact StandardScalar.float64Delta_rangesClosed h
        · split at h
          · exact StandardScalar.decimalDelta_rangesClosed h
          · exact StandardScalar.integerDelta_rangesClosed h

/-- Byte の表記の表は同じ実応答をそのまま使う。 -/
theorem StandardByteStringResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardByteStringResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardByteStringResponse.delta_rangesClosed h

/-- 構造的比較の表は同じ実応答をそのまま使う。 -/
theorem StandardStructuralEqualityResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardStructuralEqualityResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardStructuralEqualityResponse.delta_rangesClosed h

/-- 整数の最小・最大の表は既存の整数 δ を使う。 -/
theorem StandardIntegerResponse.minMaxTable_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardIntegerResponse.minMaxTable base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardScalar.integerDelta_rangesClosed h

/-- 整数の公開 API 表は既存の整数 δ を使う。 -/
theorem StandardIntegerAPI.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardIntegerAPI.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardScalar.integerDelta_rangesClosed h

/-- 整数の変換表は既存の整数 δ を使う。 -/
theorem StandardConversionResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardConversionResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardScalar.integerDelta_rangesClosed h

/-- 整数の算術表は既存の整数 δ を使う。 -/
theorem StandardArithmeticResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardArithmeticResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardScalar.integerDelta_rangesClosed h

/-- Decimal の公開表は既存の Decimal δ を使う。 -/
theorem StandardDecimalResponse.table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardDecimalResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  exact StandardScalar.decimalDelta_rangesClosed h

end
end Benitoite.Release.Refinement
