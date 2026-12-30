import Benitoite.Release.Refinement.LogicScopeClaimInst
import Benitoite.Release.Refinement.MathReadingEraseRangesMeaning
import Benitoite.Release.Refinement.MathReadingCloseValues

/-!
# 主張の型の写しの数学の意味

数学の意味は、忘れた型 `Ty.mathSkel` の上で変わらない（`MathMeaning.mathSkel_eq`）。これと
`Ty.ClaimInst.mathSkel_eq` から、導出の範囲の主張の型 `b` の意味は、検査の範囲の主張の型 `a` を合成の値の置換 `ν` の
像の環境で読む意味である（`Ty.ClaimInst.meaning_iff_of_total`。`ν` が全ての変数で値を持つ場合。読む変数だけが値を持つ場合は
`MathReadingClaimInstReads.lean`）。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 忘れた型は、もとの型と同じ数学の意味を持つ。 -/
  theorem MathMeaning.mathSkel_eq {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} :
      (a : Ty) → MathMeaning.EqUpTo cons ι η n a a.mathSkel
    | .tvar _ | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ => by
      simp only [Ty.mathSkel]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.mathSkel]
      exact MathMeaning.rawApply_congr hread (MathMeaning.mathSkelTys_eq hread as) (.tvar i)
    | .refined b p => by
      simp only [Ty.mathSkel]
      exact (MathMeaning.mathSkel_eq hread b).refined _
    | .list b => by
      simp only [Ty.mathSkel]
      exact (MathMeaning.mathSkel_eq hread b).list
    | .data d as => by
      simp only [Ty.mathSkel]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.mathSkelTys_eq hread as)
    | .opaque _ _ | .scoped _ _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _
    | .dict _ _ | .dependentFn _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.mathSkel, Ty.sort?])
        (by simp [Ty.sort?]) (by simp [Ty.sort?])
        (by simp [Ty.refinementPredicates])
        (by simp [Ty.mathSkel, Ty.refinementPredicates])
  theorem MathMeaning.mathSkelTys_eq {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n as (Ty.mathSkelTys as)
    | [] => ⟨rfl, fun i A B hA _ => by simp at hA⟩
    | a :: as => by
      simp only [Ty.mathSkelTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.mathSkel_eq hread a) (MathMeaning.mathSkelTys_eq hread as)
end

/-- 導出の範囲の主張の型 `b` の意味は、検査の範囲の主張の型 `a` を合成の値の置換の像の環境で読む意味である
（置換が全ての変数で値を持つ場合）。 -/
theorem Ty.ClaimInst.meaning_iff_of_total {cons ι η} (hread : ConsFieldsReadable cons) {ν : ObservationEnv}
    {a b : Ty} (h : Ty.ClaimInst ν a b) (hν : ∀ i, (ν i).isSome = true) (o : Option Observation) :
    MathMeaning cons ι η b o ↔ MathMeaning cons ι (ν.imageModel ι η) a o := by
  rw [MathMeaning.mathSkel_eq (n := Observation.optSizeOpt o) hread b o (Nat.le_refl _), h.mathSkel_eq,
    MathMeaning.rawSubstV_iff hν,
    ← MathMeaning.mathSkel_eq (n := Observation.optSizeOpt o) hread a o (Nat.le_refl _)]

end Benitoite.Release.Refinement
