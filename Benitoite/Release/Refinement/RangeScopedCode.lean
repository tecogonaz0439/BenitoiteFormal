import Benitoite.Release.Refinement.RangeScopedCodeBase
import Benitoite.Release.Refinement.RangeCommuteBase

/-! # 項の注釈と行の原子の範囲の閉性

値・型・行の変数の閉性とは別に、範囲の添字だけを検査する。
閉包と検査済みの要求の内部は、既存の ClosedAt と同じく深さ 0 で読む。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 範囲の深さ 0 の値は、注釈が非正規形でも写像の結果が写像に依らない。 -/
theorem Val.RangesScoped.rangeIndep {σ : Nat → Val} (h : ∀ i, (σ i).RangesScoped 0) :
    RangeIndepVals σ := by
  intro ρ ρ' i
  exact Val.RangesScoped.mapRangesN_congr _ (h i) ρ ρ' (by intro j hj; omega)

end
end Benitoite.Release.Refinement
