import Benitoite.Release.Refinement.MathReadingSubstMeaning
import Benitoite.Release.Refinement.Surface.ReflectEraseRangesRows

/-!
# 定義の表の行の読む位置

表層の関数の宣言の仮引数と結果の読む位置の条件（`funDecl_readPredsAt_of_kindTy`）を、定義の表の行（`LogicDef` の
`params`・`ret`。範囲の変数を消した型 `Ty.eraseRanges`）へ移す。範囲の変数を消しても、篩の連言と、リストの要素・data の
型引数の位置は変わらない。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- 範囲の変数を消した型の読む位置の条件。連言の基の型は消した型に替わる。 -/
  theorem Ty.readPredsAt_eraseRanges {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b.eraseRanges q) :
      (a : Ty) → a.ReadPredsAt P → a.eraseRanges.ReadPredsAt Q
    | .refined a _, h => ⟨Ty.readPredsAt_eraseRanges hPQ a h.1, fun q hq => hPQ a q (h.2 q hq)⟩
    | .list a, h => Ty.readPredsAt_eraseRanges hPQ a h
    | .data _ as, h => Ty.readPredsAtList_eraseRanges hPQ as h
    | .tapp _ _, h => h.elim
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.readPredsAtList_eraseRanges {P Q : Ty → Pred → Prop} (hPQ : ∀ b q, P b q → Q b.eraseRanges q) :
      (as : List Ty) → Ty.ReadPredsAtList P as → Ty.ReadPredsAtList Q (Ty.eraseRangesTys as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.readPredsAt_eraseRanges hPQ a h.1, Ty.readPredsAtList_eraseRanges hPQ as h.2⟩
end

/-- 条件を置かない読む位置の述語では、範囲の変数を消した型も読む位置の条件を満たす。 -/
theorem Ty.readPredsAt_eraseRanges_true {a : Ty} (h : a.ReadPredsAt (fun _ _ => True)) :
    a.eraseRanges.ReadPredsAt (fun _ _ => True) :=
  Ty.readPredsAt_eraseRanges (fun _ _ _ => trivial) a h

/-- 表層の関数の宣言の読む位置の条件（値の種だけの型引数）を、定義の表の行の仮引数と結果の型へ移す。 -/
theorem funDecl_row_readPredsAt_of_kindTy {q : Surface.CheckFormation.Input} {P : Program} {d : Surface.FunDecl}
    (hd : d.dictParams = []) (hn : d.names.length = d.params.length)
    (hv : TypeCtx.kinds d.tparams = List.replicate d.tparams.length .value)
    (hk : Surface.CheckFormation.kindTy q P (TypeCtx.kinds d.tparams) (.dependentFn d.tel) .value = true) :
    (∀ a ∈ d.params.map Ty.eraseRanges, a.ReadPredsAt (fun _ _ => True)) ∧
      d.ret.eraseRanges.ReadPredsAt (fun _ _ => True) := by
  obtain ⟨hp, hr⟩ := funDecl_readPredsAt_of_kindTy hd hn hv hk
  refine ⟨fun a ha => ?_, Ty.readPredsAt_eraseRanges_true hr⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact Ty.readPredsAt_eraseRanges_true (hp b hb)

/-- 定義の表の行の仮引数と結果の型の読む位置の条件を、行を作った宣言の検査（値の種だけの型引数）から得る。 -/
theorem Surface.Program.reflectDefRow?_readPredsAt {formation : Surface.CheckFormation.Input}
    {guideOf : FunName → Option Surface.Check.Guide} {p : Surface.Program} {U : ReflectUniverse}
    {R : Surface.ReflectEnv} {choice : FunName → Option Surface.DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (h : p.reflectDefRow? formation guideOf U R choice f = some r) {q : Surface.CheckFormation.Input}
    {P : Refinement.Program}
    (hdef : ∀ d, p.defs f = some d → d.dictParams = [] ∧ d.names.length = d.params.length ∧
      TypeCtx.kinds d.tparams = List.replicate d.tparams.length .value ∧
      Surface.CheckFormation.kindTy q P (TypeCtx.kinds d.tparams) (.dependentFn d.tel) .value = true) :
    (∀ a ∈ r.params, a.ReadPredsAt (fun _ _ => True)) ∧ r.ret.ReadPredsAt (fun _ _ => True) := by
  obtain ⟨d, _, _, hd, _, _, _, hp, hr, _⟩ := Surface.Program.reflectDefRow?_types h
  obtain ⟨h1, h2, h3, h4⟩ := hdef d hd
  rw [hp, hr]
  exact funDecl_row_readPredsAt_of_kindTy (d := d.toFunDecl) h1 h2 h3 h4

/-! ## 読む位置の型変数の適用の部品

読む位置の `tapp` を外した意味の同値には、`SubstRel` の `bind` の二つの代入が同じ型の像を持つ場合（`substWithSigs` の
二つの読みはどちらも `typeEnvAt 0 ts []` で代入する）に、`tapp i as` の像 `(θ.types i).rawApplyTo …` の二つが対応する
ことが要る。その一段（同じ頭の型に、対応する型引数の列を当てた二つの型の対応）をここに置く。 -/

/-- 同じ頭の型に、位置ごとに対応する型引数の列を当てた二つの型（`rawApply`）は、一段の対応を持つ。 -/
theorem SubstSim.rawApply_same {cons ι η} (hread : ConsFieldsReadable cons) {A₁ A₂ : List Ty}
    (hlen : A₁.length = A₂.length)
    (hab : ∀ (i : Nat) (A B : Ty), A₁[i]? = some A → A₂[i]? = some B → SubstRel cons ι η A B) :
    (X : Ty) → SubstSim cons ι η (rawApply X A₁) (rawApply X A₂)
  | .ctor (.data d) => by
    simp only [rawApply]
    have hnorm : ∀ (i : Nat) (A B : Ty), (Ty.normTys A₁)[i]? = some A → (Ty.normTys A₂)[i]? = some B →
        SubstRel cons ι η A B := by
      intro i A B hA hB
      simp only [Ty.normTys_eq_map, List.getElem?_map, Option.map_eq_some_iff] at hA hB
      obtain ⟨a, ha, rfl⟩ := hA
      obtain ⟨b, hb, rfl⟩ := hB
      exact .norm (hab i a b ha hb)
    refine ⟨⟨rfl, fun A hA => ?_, fun d' As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp only [Ty.norm, Ty.core, Ty.data.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨Ty.normTys A₂, by simp only [Ty.norm, Ty.core], by simp [Ty.normTys_eq_map, hlen],
        fun c cd hc f hf => ?_⟩
      rw [Ty.subst_eq_rawBind_norm, Ty.subst_eq_rawBind_norm]
      rw [← Ty.mapPreds_of_id (F := id) (fun _ => rfl) f]
      exact .norm (.bind Pred.mapsConjuncts_id Pred.mapsConjuncts_id rfl rfl rfl
        (typeEnvAt_types_substRel (by simp [Ty.normTys_eq_map, hlen]) hnorm)
        (Ty.ReadPredsAt.mono (fun _ _ _ _ _ => Iff.rfl) f (hread c cd hc f hf)))
    · simp [Ty.refinementPredicates] at hp
  | .ctor .list => by
    simp only [rawApply]
    have hhead : SubstRel cons ι η (A₁.headD (.base .unit)) (A₂.headD (.base .unit)) := by
      cases A₁ with
      | nil =>
        cases A₂ with
        | nil => exact .refl
        | cons _ _ => simp at hlen
      | cons a as =>
        cases A₂ with
        | nil => simp at hlen
        | cons b bs => exact hab 0 a b rfl rfl
    refine ⟨⟨rfl, fun A hA => ?_, fun d As hA => ?_⟩, fun o _ _ p hp => ?_⟩
    · simp only [Ty.norm, Ty.core, Ty.list.injEq] at hA
      subst hA
      exact ⟨_, by simp only [Ty.norm, Ty.core], .norm hhead⟩
    · simp only [Ty.norm, Ty.core] at hA; cases hA
    · simp [Ty.refinementPredicates] at hp
  | .refined a q => by
    have iha := SubstSim.rawApply_same hread hlen hab a
    simp only [rawApply]
    have hc : ∀ (X : Ty) (q : Pred), (Ty.refined X q).norm.core = X.norm.core := fun X q => by
      simp only [Ty.norm, Ty.core_refineNorm]
    refine ⟨by rw [hc, hc]; exact iha.1, fun o hs hp => ?_⟩
    rw [hc] at hs
    simp only [Ty.refinementPredicates, List.mem_append] at hp ⊢
    intro r hr'
    rcases hr' with hr' | hr'
    · exact iha.2 o hs (fun q hq => hp q (.inl hq)) r hr'
    · exact hp r (.inr hr')
  | .tvar _ | .ctor .set | .ctor .map | .ctor .reference | .ctor .lazy => by
    refine ⟨ShapeSim.of_sort ?_ ?_ ?_, fun o _ _ p hp => ?_⟩ <;>
      first
      | (rw [Ty.sort?_norm_core, Ty.sort?_norm_core]; simp [rawApply, Ty.sort?])
      | (rw [Ty.sort?_norm_core]; simp [rawApply, Ty.sort?])
      | (simp [rawApply, Ty.refinementPredicates] at hp)
  | .base _ | .opaque _ _ | .fn _ _ _ _ | .reference _ | .lazy _ | .cont _ _ _
  | .map _ _ | .set _ | .bytes | .dict _ _ | .dependentFn _ | .external _ _ | .data _ _ | .list _
  | .tapp _ _ | .scoped _ _ _ | .pathBases | .scopePattern _ => by
    simp only [rawApply]; exact SubstSim.refl _

end Benitoite.Release.Refinement
