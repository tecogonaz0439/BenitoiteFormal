import Benitoite.Release.Refinement.CoreScope

/-!
# 観測の像の型付けの補助: 観測できない型

値の観測の像（`Val.toTerm?`）が欠けるのは、関数・閉包・参照・辞書などの観測できない値だけである。その値の型を
`Ty.NonObs` で表す。篩の皮は剥いで読む。正規化と部分型は、観測できない型を観測できない型へ移す。
-/

namespace Benitoite.Release.Refinement

/-- 観測できない型。篩の皮を剥いだ頭の構成子で決める。 -/
def Ty.NonObs : Ty → Prop
  | .refined a _ => a.NonObs
  | .fn .. | .dependentFn _ | .cont .. | .reference _ | .lazy _
  | .dict .. | .opaque .. | .external .. | .pathBases | .scopePattern _ => True
  | _ => False

theorem Ty.nonObs_core (a : Ty) : a.core.NonObs ↔ a.NonObs := by
  cases a with
  | refined a p => simp only [Ty.core, Ty.NonObs]; exact Ty.nonObs_core a
  | _ => exact Iff.rfl

theorem Ty.nonObs_packRefinements (a : Ty) (ps : List Pred) :
    (Ty.packRefinements a ps).NonObs ↔ a.NonObs := by
  cases ps with
  | nil => exact Iff.rfl
  | cons p ps => exact Iff.rfl

theorem Ty.nonObs_foldFn (t : Tel) : (Ty.foldFn t).NonObs := by
  unfold Ty.foldFn
  split <;> trivial

/-- 正規化は、観測できるかを変えない。 -/
theorem Ty.nonObs_norm (a : Ty) : a.norm.NonObs ↔ a.NonObs := by
  cases a with
  | refined a p =>
    simp only [Ty.norm, Ty.refineNorm, Ty.NonObs]
    rw [Ty.nonObs_packRefinements, Ty.nonObs_core]
    exact Ty.nonObs_norm a
  | dependentFn t => simp only [Ty.norm, Ty.NonObs, iff_true]; exact Ty.nonObs_foldFn _
  | _ => simp only [Ty.norm, Ty.NonObs]

/-- 部分型は、観測できない型を観測できない型へ移す。 -/
theorem Ty.LeQ.nonObs {P L A Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) (ha : a.NonObs) : b.NonObs :=
  match h with
  | .refl => ha
  | .convert he => (Ty.nonObs_norm _).mp (he ▸ (Ty.nonObs_norm _).mpr ha)
  | .trans h1 h2 => h2.nonObs (h1.nonObs ha)
  | .fn_effect _ => trivial
  | .list _ => ha.elim
  | .lazy _ => trivial
  | .map_value _ _ => ha.elim
  | .forget => ha
  | .introduce _ _ _ => ha
  | .refine h1 _ _ _ _ => h1.nonObs ha
  | .dependentFn _ => trivial
  | .scoped _ => ha.elim
  | .scoped_forget => ha.elim
  | .data _ => ha.elim

end Benitoite.Release.Refinement
