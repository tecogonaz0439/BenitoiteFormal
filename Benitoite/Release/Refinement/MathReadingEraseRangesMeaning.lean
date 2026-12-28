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

同じ理由で、型の変数と値の変数の代入が同じ二つの代入の環境で生で代入した型は、同じ数学の意味を持つ
（`MathMeaning.rawBind_sameTypesValues`）。型引数を代入した型の意味は、効果の引数の列に依らない
（`MathMeaning.subst_effects_iff`）。範囲の添字を写した型も、もとの型と同じ数学の意味を持つ
（`MathMeaning.subst_rawMapRanges_iff`）。台の原子で正規化した型も、有限支持を問わず、もとの型と同じ数学の意味を持つ
（`MathMeaning.subst_normWith_iff`）。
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

mutual
  /-- 型の変数と値の変数の代入が同じ二つの代入の環境（効果の行と範囲の代入は問わない）で、生で代入した二つの型の意味は
  同値である。数学の意味は効果と範囲の添字を読まない。 -/
  theorem MathMeaning.rawBind_sameTypesValues {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat}
      {θ θ' : SubstEnv} (ht : θ.types = θ'.types) (hv : θ.values = θ'.values) :
      (a : Ty) → MathMeaning.EqUpTo cons ι η n (a.rawBind θ) (a.rawBind θ')
    | .tvar _ => by simp only [Ty.rawBind, ht]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.rawBind, ht]
      exact MathMeaning.rawApply_congr hread (MathMeaning.rawBindTys_sameTypesValues hread ht hv as) _
    | .refined b p => by
      simp only [Ty.rawBind, hv]
      exact (MathMeaning.rawBind_sameTypesValues hread ht hv b).refined _
    | .list b => by
      simp only [Ty.rawBind]
      exact (MathMeaning.rawBind_sameTypesValues hread ht hv b).list
    | .data d as => by
      simp only [Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.rawBindTys_sameTypesValues hread ht hv as)
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ => by
      simp only [Ty.rawBind]; exact fun _ _ => Iff.rfl
    | .opaque _ _ | .scoped _ _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _
    | .dict _ _ | .dependentFn _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.sort?]) (by simp [Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_sameTypesValues {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat}
      {θ θ' : SubstEnv} (ht : θ.types = θ'.types) (hv : θ.values = θ'.values) :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ as) (rawBindTys θ' as)
    | [] => ⟨rfl, fun i A B hA _ => by simp [rawBindTys] at hA⟩
    | a :: as => by
      simp only [rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_sameTypesValues hread ht hv a)
        (MathMeaning.rawBindTys_sameTypesValues hread ht hv as)
end

/-- 型引数を代入した型の数学の意味は、効果の引数の列に依らない。 -/
theorem MathMeaning.subst_effects_iff {cons ι η} (hread : ConsFieldsReadable cons) (a : Ty) (ts : List Ty)
    (es : List Eff) (o : Option Observation) :
    MathMeaning cons ι η (a.subst ts es) o ↔ MathMeaning cons ι η (a.subst ts []) o := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  exact (MathMeaning.rawBind_sameTypesValues (n := Observation.optSizeOpt o) hread
    (θ := typeEnvAt 0 ts es) (θ' := typeEnvAt 0 ts []) rfl rfl a).norm o (Nat.le_refl _)

mutual
  /-- 範囲の添字を写した型と、もとの型を同じ代入の環境で生で代入した二つの型の意味は同値である。数学の意味は範囲の添字を
  読まない。 -/
  theorem MathMeaning.rawBind_rawMapRanges {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} (θ : SubstEnv)
      (ρ : Nat → RangeIx) : (a : Ty) → MathMeaning.EqUpTo cons ι η n ((a.rawMapRanges ρ).rawBind θ) (a.rawBind θ)
    | .tvar _ => by simp only [Ty.rawMapRanges]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.rawMapRanges, Ty.rawBind]
      exact MathMeaning.rawApply_congr hread (MathMeaning.rawBindTys_mapRangesTys hread θ ρ as) _
    | .refined b p => by
      simp only [Ty.rawMapRanges, Ty.rawBind]
      exact (MathMeaning.rawBind_rawMapRanges hread θ ρ b).refined _
    | .list b => by
      simp only [Ty.rawMapRanges, Ty.rawBind]
      exact (MathMeaning.rawBind_rawMapRanges hread θ ρ b).list
    | .data d as => by
      simp only [Ty.rawMapRanges, Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.rawBindTys_mapRangesTys hread θ ρ as)
    | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ => by
      simp only [Ty.rawMapRanges]; exact fun _ _ => Iff.rfl
    | .opaque _ _ | .scoped _ _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _
    | .dict _ _ | .dependentFn _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.rawMapRanges, Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawMapRanges, Ty.rawBind, Ty.sort?]) (by simp [Ty.rawMapRanges, Ty.rawBind, Ty.sort?])
        (by simp [Ty.rawMapRanges, Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_mapRangesTys {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat}
      (θ : SubstEnv) (ρ : Nat → RangeIx) :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ (mapRangesTys ρ as)) (rawBindTys θ as)
    | [] => ⟨rfl, fun i A B hA _ => by simp [mapRangesTys] at hA⟩
    | a :: as => by
      simp only [mapRangesTys, rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_rawMapRanges hread θ ρ a)
        (MathMeaning.rawBindTys_mapRangesTys hread θ ρ as)
end

/-- 型引数を代入した型の数学の意味は、範囲の添字を写しても変わらない。 -/
theorem MathMeaning.subst_rawMapRanges_iff {cons ι η} (hread : ConsFieldsReadable cons) (ρ : Nat → RangeIx) (a : Ty)
    (ts : List Ty) (es : List Eff) (o : Option Observation) :
    MathMeaning cons ι η ((a.rawMapRanges ρ).subst ts es) o ↔ MathMeaning cons ι η (a.subst ts es) o := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  exact (MathMeaning.rawBind_rawMapRanges (n := Observation.optSizeOpt o) hread _ ρ a).norm o (Nat.le_refl _)

mutual
  /-- 台の原子で正規化した型と、もとの型を同じ代入の環境で生で代入した二つの型の意味は同値である（有限支持を問わない）。
  正規化が変えるのは効果と関数の型の畳みと篩の重ね方だけで、数学の意味は効果と関数の型を読まない。 -/
  theorem MathMeaning.rawBind_normWith {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat} (s : List Atom)
      (θ : SubstEnv) : (a : Ty) → MathMeaning.EqUpTo cons ι η n ((a.normWith s).rawBind θ) (a.rawBind θ)
    | .tvar _ | .base _ | .bytes | .ctor _ | .pathBases | .scopePattern _ | .opaque _ _ | .scoped _ _ _ => by
      simp only [Ty.normWith]; exact fun _ _ => Iff.rfl
    | .tapp i as => by
      simp only [Ty.normWith, Ty.rawBind]
      exact MathMeaning.rawApply_congr hread (MathMeaning.rawBindTys_normTysWith hread s θ as) _
    | .data d as => by
      simp only [Ty.normWith, Ty.rawBind]
      exact MathMeaning.EqUpTo.data_of_congr hread (fun m _ => MathMeaning.subst_congr hread m)
        (MathMeaning.rawBindTys_normTysWith hread s θ as)
    | .list b => by
      simp only [Ty.normWith, Ty.rawBind]
      exact (MathMeaning.rawBind_normWith hread s θ b).list
    | .refined b p => fun o ho => by
      have he : ((Ty.refineNorm (b.normWith s) p).rawBind θ).norm = ((Ty.refined (b.normWith s) p).rawBind θ).norm :=
        Ty.rawBind_norm_congr θ (by rw [Ty.norm_refineNorm, Ty.norm])
      simp only [Ty.normWith]
      refine Iff.trans ⟨MathMeaning.of_norm_eq he, MathMeaning.of_norm_eq he.symm⟩ ?_
      simp only [Ty.rawBind]
      exact (MathMeaning.rawBind_normWith hread s θ b).refined _ o ho
    | .dependentFn t =>
      MathMeaning.EqUpTo.of_sort
        (by simp only [Ty.normWith]; unfold Ty.foldFnWith; split <;> simp [Ty.rawBind, Ty.sort?])
        (by simp only [Ty.normWith]; unfold Ty.foldFnWith; split <;> simp [Ty.rawBind, Ty.sort?])
        (by simp only [Ty.normWith]; unfold Ty.foldFnWith; split <;> simp [Ty.rawBind, Ty.sort?])
        (by simp only [Ty.normWith]; unfold Ty.foldFnWith; split <;> simp [Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
    | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _ | .map _ _ | .set _ | .dict _ _ | .external _ _ =>
      MathMeaning.EqUpTo.of_sort (by simp [Ty.normWith, Ty.rawBind, Ty.sort?])
        (by simp [Ty.normWith, Ty.rawBind, Ty.sort?]) (by simp [Ty.normWith, Ty.rawBind, Ty.sort?])
        (by simp [Ty.normWith, Ty.rawBind, Ty.refinementPredicates])
        (by simp [Ty.rawBind, Ty.refinementPredicates])
  theorem MathMeaning.rawBindTys_normTysWith {cons ι η} (hread : ConsFieldsReadable cons) {n : Nat}
      (s : List Atom) (θ : SubstEnv) :
      (as : List Ty) → MathMeaning.ListEqUpTo cons ι η n (rawBindTys θ (Ty.normTysWith s as)) (rawBindTys θ as)
    | [] => ⟨rfl, fun i A B hA _ => by simp [Ty.normTysWith] at hA⟩
    | a :: as => by
      simp only [Ty.normTysWith, rawBindTys]
      exact MathMeaning.ListEqUpTo.cons (MathMeaning.rawBind_normWith hread s θ a)
        (MathMeaning.rawBindTys_normTysWith hread s θ as)
end

/-- 台の原子で正規化した型の、型引数を代入した型の数学の意味は、もとの型の意味である（有限支持を問わない）。 -/
theorem MathMeaning.subst_normWith_iff {cons ι η} (hread : ConsFieldsReadable cons) (s : List Atom) (a : Ty)
    (ts : List Ty) (es : List Eff) (o : Option Observation) :
    MathMeaning cons ι η ((a.normWith s).subst ts es) o ↔ MathMeaning cons ι η (a.subst ts es) o := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  exact (MathMeaning.rawBind_normWith (n := Observation.optSizeOpt o) hread s _ a).norm o (Nat.le_refl _)

end Benitoite.Release.Refinement
