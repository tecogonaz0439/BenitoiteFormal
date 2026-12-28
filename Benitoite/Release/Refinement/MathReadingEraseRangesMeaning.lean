import Benitoite.Release.Refinement.MathReadingTappMeaning

/-!
# 範囲の変数を消した型の数学の意味

定義の表の行の型は、宣言の型の範囲の変数を消した型（`Ty.eraseRanges`）である。消すのは、範囲の添字の範囲の変数と、
効果の範囲の変数の原子（と、範囲の添字が閉じていない失敗の型の列）だけである。数学の意味（`MathMeaning`）は、正規形の
核の型の sort、data とリストの子の型、篩の述語だけを読み、範囲の添字と効果を読まない。このため、範囲の変数を消した型と
もとの型は、型引数を代入した後も同じ数学の意味を持つ（`MathMeaning.subst_eraseRanges_iff`）。

宣言の型が範囲の変数を持つか（`Ty.RangesScoped 0`）に依らない。範囲の仮引数を持たない宣言でも、関数の型の効果に範囲の
変数の原子が残りうる（効果の整形式 `Eff.WF` は原子を読まない）ので、型の等しさ（`Ty.eraseRanges_of_rangesScoped`）では
なく意味の同値で行と宣言を結ぶ。
-/

namespace Benitoite.Release.Refinement

mutual
  /-- 値を恒等に保つ代入の環境で、範囲の変数を消した型と、もとの型を生で代入した二つの型の意味は同値である。 -/
  theorem MathMeaning.rawBind_eraseRanges {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} {θ : SubstEnv}
      (hv : θ.values = (fun i => some (.var i))) :
      (a : Ty) → MathMeaning.EqUpTo cons ι η n (a.rawBind θ) (a.eraseRanges.rawBind θ)
    | .tvar _ => by simp only [Ty.eraseRanges]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.eraseRanges, Ty.rawBind]
      exact MathMeaning.rawApply_congr hread (MathMeaning.rawBindTys_eraseRanges hread hv as) _
    | .refined b p => by
      simp only [Ty.eraseRanges, Ty.rawBind]
      exact (MathMeaning.rawBind_eraseRanges hread hv b).refined _
    | .list b => by
      simp only [Ty.eraseRanges, Ty.rawBind]
      exact (MathMeaning.rawBind_eraseRanges hread hv b).list
    | .data d as => by
      simp only [Ty.eraseRanges, Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.rawBindTys_eraseRanges hread hv as)
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ => by
      simp only [Ty.eraseRanges]; exact fun _ _ => Iff.rfl
    | .opaque _ _ | .scoped _ _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _
    | .dict _ _ | .dependentFn _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.eraseRanges, Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.eraseRanges, Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_eraseRanges {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat}
      {θ : SubstEnv} (hv : θ.values = (fun i => some (.var i))) :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ as) (rawBindTys θ (Ty.eraseRangesTys as))
    | [] => ⟨rfl, fun i A B hA _ => by simp [rawBindTys] at hA⟩
    | a :: as => by
      simp only [Ty.eraseRangesTys, rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_eraseRanges hread hv a)
        (MathMeaning.rawBindTys_eraseRanges hread hv as)
end

/-- 型引数を代入した、範囲の変数を消した型の数学の意味は、型引数を代入したもとの型の数学の意味である。 -/
theorem MathMeaning.subst_eraseRanges_iff {cons ι η} (hread : ConsFieldsReadable cons) (a : Ty) (ts : List Ty)
    (o : Option Observation) :
    MathMeaning cons ι η (a.eraseRanges.subst ts []) o ↔ MathMeaning cons ι η (a.subst ts []) o := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  exact ((MathMeaning.rawBind_eraseRanges (n := Observation.optSizeOpt o) hread (θ := typeEnvAt 0 ts []) rfl a).norm
    o (Nat.le_refl _)).symm

/-- 引数の列の数学の意味は、仮引数の型の範囲の変数を消しても変わらない。 -/
theorem MathArgs.eraseRanges_iff {cons ι} (hread : ConsFieldsReadable cons) (ps ts : List Ty)
    (os : List (Option Observation)) :
    MathArgs cons ι ((ps.map Ty.eraseRanges).map (·.subst ts [])) os ↔ MathArgs cons ι (ps.map (·.subst ts [])) os := by
  unfold MathArgs
  simp only [List.length_map, List.map_map]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  constructor
  · intro h a o ha ho
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using ha)
    exact (MathMeaning.subst_eraseRanges_iff hread b ts o).mp
      (h _ o (by simp [List.getElem?_map, hb]) ho)
  · intro h a o ha ho
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using ha)
    exact (MathMeaning.subst_eraseRanges_iff hread b ts o).mpr
      (h _ o (by simp [List.getElem?_map, hb]) ho)

end Benitoite.Release.Refinement
