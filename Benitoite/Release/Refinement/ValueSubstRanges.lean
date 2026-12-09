import Benitoite.Release.Refinement.AnnotationNormalizeTyping
import Benitoite.Release.Refinement.RangeScopedCode
import Benitoite.Release.Refinement.RangeScopeValueSubst

/-! # 値代入の像の範囲具体化

型が読む観測は具体化で変わらず、閉じた像の型付けは注釈正規化で保存する。
一般の値代入の型付けには依存しない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

theorem valEnv_instR (σ : Nat → Val) (rs : List RangeExpr) :
    valEnv (fun i => (σ i).instR rs) = valEnv σ := by
  cases rs <;> simp only [Val.instR, Val.substR, valEnv_mapRangesN]

theorem substTyValues_instR_images (σ : Nat → Val) (rs : List RangeExpr) :
    substTyValues (fun i => (σ i).instR rs) = substTyValues σ := by
  funext a
  simp only [substTyValues, valEnv_instR]

theorem substEffValues_instR_images (σ : Nat → Val) (rs : List RangeExpr) :
    substEffValues (fun i => (σ i).instR rs) = substEffValues σ := by
  funext e
  simp only [substEffValues, valEnv_instR]

/-- 型付きの全像を同じ範囲列で具体化する。継続の場所と変数はそのままである。 -/
theorem SubstOk.instR_closed_images {P B Ψ Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R σ)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hranges : ∀ i, (σ i).RangesScoped 0) (rs : List RangeExpr) :
    SubstOk P B Ψ Q C Γ Φ Δ Ξ R (fun i => (σ i).instR rs) := by
  intro i a hi
  cases h i a hi with
  | ordinary ho hv =>
    apply ImageOk.ordinary ho
    rw [substTyValues_instR_images]
    exact hv.instR_closed hA hw (hranges i) rs
  | hidden ho hc => exact .hidden ho hc
  | contLoc ha ht hw hv hl hr =>
    refine .contLoc ha ?_ ?_ ?_ hl hr
    · simpa only [substTyValues_instR_images] using ht
    · simpa only [substTyValues_instR_images] using hw
    · change (σ i).instR rs = _
      rw [hv]
      cases rs <;> rfl
  | contVar ha hv ht =>
    rename_i b t e j
    refine .contVar (j := j) ha ?_ ?_
    · change (σ i).instR rs = _
      rw [hv]
      cases rs <;> rfl
    · simpa only [substTyValues_instR_images] using ht

end
end Benitoite.Release.Refinement
