import Benitoite.Release.Refinement.MathReadingClaimInstReads

/-!
# 主張の型の写しの例

型変数を動かさない写しは、型変数の要素のリストの主張を基本の型の要素のリストの主張へ写さない。途中の置換の像の環境で
値の無い変数も、合成の置換では値を持ちうる。読む変数の検査 `Ty.readVarsObserved?` は、表の観測を持たない位置を読む篩を
断る。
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

/-- 表の位置 0 が整数の観測を持てば、要素の篩 `x₀ ≤ self` の検査は真である。 -/
example : Ty.readVarsObserved? [.fixed .integer]
    (.list (.refined (.base .integer) (.le (.var 1) (.var 0)))) = true := by decide

/-- 表の位置 0 が観測を持たなければ（型変数の型の変数）、同じ検査は偽である。 -/
example : Ty.readVarsObserved? [.unobserved]
    (.list (.refined (.base .integer) (.le (.var 1) (.var 0)))) = false := by decide

end ClaimInstExample

end Benitoite.Release.Refinement
