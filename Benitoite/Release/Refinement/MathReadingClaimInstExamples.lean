import Benitoite.Release.Refinement.MathReadingClaimInst

/-!
# 主張の型の写しの例

型変数を動かさない写しは、型変数の要素のリストの主張を基本の型の要素のリストの主張へ写さない。途中の置換の像の環境で
値の無い変数も、合成の置換では値を持ちうる。
-/
namespace Benitoite.Release.Refinement

namespace ClaimInstExample

/-- 検査の範囲の `List[T]` の主張と、導出の範囲の基本の型の要素のリストの主張は、どの値の置換でも結ばれない。 -/
theorem not_linked_list_tvar_base (ν : ObservationEnv) (s : BaseTy) :
    ¬ ResultScope.Linked ν ⟨[], none, [(.var 0, .list (.tvar 0))]⟩
      ⟨[], none, [(termBind ν (.var 0), .list (.base s))]⟩ := by
  intro h
  obtain ⟨b, hb, hm⟩ := h.2.2 (.var 0) (.list (.tvar 0)) (by simp)
  have hb' : b = .list (.base s) := by simpa using hm
  have he := hb.mathSkel_eq
  rw [hb'] at he
  simp [Ty.mathSkel, Ty.rawSubstV] at he

private def ν₁ : ObservationEnv := fun i => if i = 0 then some (.add (.var 5) (.integer 1)) else some (.var i)
private def σ₂ : ObservationEnv := fun i => if i = 5 then none else some (.var i)

/-- 合成の置換は値を持つ（値の無い変数は、一般の位置で `0` に替わる）。 -/
example : (ν₁ 0).bind (termBind? σ₂) = some (.add (.integer 0) (.integer 1)) := by
  simp [ν₁, σ₂, termBind?]

/-- 途中の置換の像の環境では、同じ変数は値を持たない。 -/
example (ι : SymbolModel) (η : ObservationEnvModel) : σ₂.imageModel ι η 5 = none := by
  simp [σ₂, ObservationEnv.imageModel]

end ClaimInstExample

end Benitoite.Release.Refinement
