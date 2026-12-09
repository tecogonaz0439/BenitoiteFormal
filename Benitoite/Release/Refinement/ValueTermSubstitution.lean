import Benitoite.Release.Refinement.ValueBinding

/-! # 型・行・範囲を変えない値の項の同時置換

像は全域な項の関数とする。未知のスロットをnoneとして渡して整数0に置き換えない。
既存のrawSubstVを使い、型・行・範囲の空の置換との一致は既存の補題で保証する。
-/
namespace Benitoite.Release.Refinement

/-- 全域な項の像を既存の観測環境へ埋め込む。 -/
def valueTermsEnv (σ : Nat → Term) : ObservationEnv := fun i => some (σ i)

/-- 自己値又は依存引数の下へ一段持ち上げる。 -/
def upValueTerms (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => termBind (fun j => some (.var (j+1))) (σ i)

@[simp] theorem upValueTerms_env (σ : Nat → Term) :
    valueTermsEnv (upValueTerms σ) = upValues (valueTermsEnv σ) := by
  funext i
  cases i <;> rfl

/-- 全域の環境からはどの項の観測も欠けない。像へ置換を再適用しない。 -/
theorem termBind?_valueTerms (σ : Nat → Term) (t : Term) :
    termBind? (valueTermsEnv σ) t = some (termBind (valueTermsEnv σ) t) := by
  cases t <;> rfl

/-- 範囲の添字、型変数、行の変数は変更しない。 -/
def Ty.substValueTerms (a : Ty) (σ : Nat → Term) : Ty := a.rawSubstV (valueTermsEnv σ)
def Tel.substValueTerms (t : Tel) (σ : Nat → Term) : Tel := Tel.rawSubstV (valueTermsEnv σ) t
def Eff.substValueTerms (e : Eff) (σ : Nat → Term) : Eff := Eff.rawSubstV (valueTermsEnv σ) e

@[simp] theorem Ty.substValueTerms_id (a : Ty) : a.substValueTerms Term.var = a :=
  Ty.rawSubstV_id a
@[simp] theorem Tel.substValueTerms_id (t : Tel) : t.substValueTerms Term.var = t :=
  Tel.rawSubstV_id t
@[simp] theorem Eff.substValueTerms_id (e : Eff) : e.substValueTerms Term.var = e := by
  rw [Eff.substValueTerms, Eff.rawSubstV_eq_rawBind]
  exact Eff.rawBind_id e

private theorem valueTermsEnv_comp (σ τ : Nat → Term) :
    (fun i => (valueTermsEnv σ i).bind (termBind? (valueTermsEnv τ))) =
      valueTermsEnv (fun i => termBind (valueTermsEnv τ) (σ i)) := by
  funext i
  simp only [valueTermsEnv, Option.bind_some, termBind?_valueTerms]

/-- 二回の同時置換は、像への一回の置換の合成になる。 -/
theorem Ty.substValueTerms_comp (a : Ty) (σ τ : Nat → Term) :
    (a.substValueTerms σ).substValueTerms τ =
      a.substValueTerms (fun i => termBind (valueTermsEnv τ) (σ i)) := by
  simp only [Ty.substValueTerms, Ty.rawSubstV_comp, valueTermsEnv_comp]
theorem Tel.substValueTerms_comp (t : Tel) (σ τ : Nat → Term) :
    (t.substValueTerms σ).substValueTerms τ =
      t.substValueTerms (fun i => termBind (valueTermsEnv τ) (σ i)) := by
  simp only [Tel.substValueTerms, Tel.rawSubstV_comp, valueTermsEnv_comp]
theorem Eff.substValueTerms_comp (e : Eff) (σ τ : Nat → Term) :
    (e.substValueTerms σ).substValueTerms τ =
      e.substValueTerms (fun i => termBind (valueTermsEnv τ) (σ i)) := by
  simp only [Eff.substValueTerms, Eff.rawSubstV_comp, valueTermsEnv_comp]

/-- refinedのselfは保持して外側の像だけを一段ずらす。 -/
theorem Ty.substValueTerms_refined (a : Ty) (p : Pred) (σ : Nat → Term) :
    (Ty.refined a p).substValueTerms σ =
      .refined (a.substValueTerms σ) (predBind (valueTermsEnv (upValueTerms σ)) p) := by
  simp only [Ty.substValueTerms, Ty.rawSubstV, upValueTerms_env]

/-- 依存列の次の引数の下でもselfと同じ持ち上げを使う。 -/
theorem Tel.substValueTerms_param (n : String) (a : Ty) (t : Tel) (σ : Nat → Term) :
    (Tel.param n a t).substValueTerms σ =
      .param n (a.substValueTerms σ) (t.substValueTerms (upValueTerms σ)) := by
  simp only [Tel.substValueTerms, Tel.rawSubstV, Ty.substValueTerms, upValueTerms_env]

/-- 数字への置換は既存の値のshiftと一致する。 -/
theorem Ty.substValueTerms_shift (a : Ty) (k c : Nat) :
    a.substValueTerms (fun i => .var (shiftIndex k c i)) = a.shiftV k c := by
  change a.rawSubstV (fun i => some (.var (shiftIndex k c i))) = a.shiftV k c
  rw [← renameTy_eq_rawSubstV, ← Ty.shiftV_eq_renameTy]
theorem Eff.substValueTerms_shift (e : Eff) (k c : Nat) :
    e.substValueTerms (fun i => .var (shiftIndex k c i)) = Eff.shiftV k c e := by
  change Eff.rawSubstV (fun i => some (.var (shiftIndex k c i))) e = Eff.shiftV k c e
  rw [← renameEff_eq_rawSubstV, ← Eff.shiftV_eq_renameEff]

theorem Tel.substValueTerms_shift (t : Tel) (k c : Nat) :
    t.substValueTerms (fun i => .var (shiftIndex k c i)) = Tel.shiftV k c t := by
  rw [Tel.substValueTerms, Tel.rawSubstV_eq_rawBind, Tel.shiftV_eq_rawBind]
  rfl

/-- 持ち上げた像と一段のshiftは交換できる。 -/
theorem Ty.substValueTerms_up_shift (a : Ty) (σ : Nat → Term) :
    (a.shiftV 1 0).substValueTerms (upValueTerms σ) = (a.substValueTerms σ).shiftV 1 0 := by
  simp only [Ty.substValueTerms, upValueTerms_env]
  exact Ty.rawSubstV_up a (valueTermsEnv σ)
theorem Eff.substValueTerms_up_shift (e : Eff) (σ : Nat → Term) :
    (Eff.shiftV 1 0 e).substValueTerms (upValueTerms σ) = Eff.shiftV 1 0 (e.substValueTerms σ) := by
  simp only [Eff.substValueTerms, upValueTerms_env]
  exact Eff.rawSubstV_up e (valueTermsEnv σ)

end Benitoite.Release.Refinement
