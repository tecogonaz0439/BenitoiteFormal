import Benitoite.Release.Refinement.RangeTableProviderResponses
import Benitoite.Release.Refinement.StandardOperatorPrecisionRanges
import Benitoite.Release.Refinement.RangeCollectionProviderResponses
import Benitoite.Release.Refinement.RangeScopedPureResponses
import Benitoite.Release.Refinement.RangeCheckResponses
import Benitoite.Release.Refinement.RangeStandardIORows

/-! # 標準モデルの全行の実δの範囲閉性

非公開の出典別名を参照せず、プロバイダのδ射影を既存の実応答表へ帰着する。
評価算法は展開しない。強い閉性は実関数だけに課し、Core の条件には別に接続する。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 内部の先頭参照は元の列の要素を返すだけなので、その範囲閉性を保つ。`%List.getFront` と `List.getFront` は同じ
応答（`frontArgs`）を返す。 -/
theorem StandardSafe.frontDelta_rangesClosed : DeltaRangesClosed StandardSafe.frontDelta := by
  intro b ts es rs ws out _ _ hw h
  have args : StandardSafe.frontArgs ts es rs ws = some out := by
    unfold StandardSafe.frontDelta at h
    split at h
    · exact h
    · exact h
    · cases h
  unfold StandardSafe.frontArgs at args
  split at args
  · cases Option.some.inj args
    unfold StandardSafe.frontReply
    split
    · trivial
    · split
      · rename_i v found
        exact hw.1.mem (List.mem_of_getElem? found)
      · trivial
  · cases args

private theorem namedFront_delta_rangesClosed : DeltaRangesClosed StandardSafe.namedFrontBuiltins.delta := by
  intro b ts es rs ws out ht he hw response
  change (if b = "List.getFront" then StandardSafe.frontDelta "%List.getFront" ts es rs ws else none) =
    some out at response
  split at response
  · exact StandardSafe.frontDelta_rangesClosed _ _ _ _ _ _ ht he hw response
  · cases response

namespace StandardModel

private theorem inspectReply_rangesClosed (s : String) :
    (StandardPatternResponse.inspectReply s).RangesClosed := by
  unfold StandardPatternResponse.inspectReply
  cases Regex.inspect s with
  | mk position reason =>
    cases h1 : StandardScalar.integerConvert .integer64 position <;>
      cases h2 : StandardScalar.integerConvert .integer64 reason <;>
      simp [Outcome.RangesClosed, Val.RangesScoped, Val.RangesScopedList, Ty.RangesScoped, h1, h2]

private theorem pattern_table_delta_rangesClosed (base : Builtins) :
    DeltaRangesClosed (StandardPatternResponse.table base).delta := by
  intro b ts es rs ws out _ _ _ h
  change StandardPatternResponse.delta b ts es rs ws = some out at h
  unfold StandardPatternResponse.delta at h
  split at h
  all_goals simp_all
  all_goals cases h <;> first | trivial | exact inspectReply_rangesClosed _

set_option maxHeartbeats 1600000 in
/-- 全506行の出典の実δは、型・効果行・実引数の範囲閉性を保つ。 -/
theorem Primitive.provider_delta_rangesClosed (row : Primitive) :
    DeltaRangesClosed row.provider.delta := by
  cases row <;> first
    | exact StandardOperatorPrecision.table_delta_rangesClosed signatureBase
    | exact StandardEqualityPrecision.table_delta_rangesClosed signatureBase
    | exact StandardDivModPrecision.table_delta_rangesClosed signatureBase
    | exact pattern_table_delta_rangesClosed signatureBase
    | exact StandardHeadTail.builtins_delta_rangesClosed
    | exact precisionProvider_delta_rangesClosed
    | exact collectionProvider_delta_rangesClosed
    | exact StandardScalarResponse.table_delta_rangesClosed signatureBase
    | exact StandardByteStringResponse.table_delta_rangesClosed signatureBase
    | exact StandardCharacterResponse.table_delta_rangesClosed signatureBase
    | exact StandardStringOrdinaryResponse.table_delta_rangesClosed signatureBase
    | exact StandardBytesOrdinaryResponse.table_delta_rangesClosed signatureBase
    | exact StandardBytesResponse.table_delta_rangesClosed signatureBase
    | exact StandardListRemainingResponse.table_delta_rangesClosed signatureBase
    | exact StandardListResponse.table_delta_rangesClosed signatureBase
    | exact StandardNumericRemainingResponse.table_delta_rangesClosed signatureBase
    | exact StandardIntegerAPI.table_delta_rangesClosed signatureBase
    | exact StandardIntegerTextResponse.table_delta_rangesClosed signatureBase
    | exact StandardConversionResponse.table_delta_rangesClosed signatureBase
    | exact StandardArithmeticResponse.table_delta_rangesClosed signatureBase
    | exact StandardDecimalResponse.table_delta_rangesClosed signatureBase
    | exact StandardFloatMathResponse.table_delta_rangesClosed signatureBase
    | exact StandardIntegerResponse.minMaxTable_delta_rangesClosed signatureBase
    | exact StandardOperatorResponse.table_delta_rangesClosed signatureBase
    | exact StandardOrderResponse.table_delta_rangesClosed signatureBase
    | exact StandardStructuralEqualityResponse.table_delta_rangesClosed signatureBase
    | exact StandardSafe.frontDelta_rangesClosed
    | exact namedFront_delta_rangesClosed
    | (intro b ts es rs ws out ht _ hw h
       exact ScopeResponse.delta_rangesClosed ht hw h)
    | (intro b ts es rs ws out _ _ _ h
       exact PredicateResponse.API.delta_rangesClosed _ h)
    | (intro b ts es rs ws out ht _ hw h
       exact RefinementCheck.delta_rangesClosed ht hw h)

/-- 実際の合成δは、名前で選択した行の閉性だけを使う。 -/
theorem delta_rangesClosed : DeltaRangesClosed delta := by
  intro b ts es rs ws out ht he hw h
  obtain ⟨row, _, reply⟩ := Option.bind_eq_some_iff.mp h
  exact row.provider_delta_rangesClosed b ts es rs ws out ht he hw reply

/-- 外部応答を加えた実表も、通常のδは同じ合成δである。 -/
theorem builtins_delta_rangesClosed (P : Program) : DeltaRangesClosed (builtins P).delta :=
  delta_rangesClosed

/-- 強い生の応答仕様から、型付き正常値だけを要求するCoreの条件へ接続する。 -/
theorem weakNormalRangeAssumptions (P : Program) :
    Builtins.NormalRangeAssumptions P (builtins P) :=
  Builtins.NormalRangeAssumptions.of_raw (builtins_delta_rangesClosed P) (builtins_io_rangesClosed P)

end StandardModel
end
end Benitoite.Release.Refinement
