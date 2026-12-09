import Benitoite.Release.Refinement.Surface.ClauseRangeExchange
import Benitoite.Release.Refinement.RangeExchange
import Benitoite.Release.Refinement.RangeClauseContracts

/-! # 節の内外を具体化した文脈の照合 -/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

private theorem context_rangeTy_shiftV (rs : List RangeExpr) (a : Ty) (k c : Nat) :
    rangeTy rs (a.shiftV k c) = (rangeTy rs a).shiftV k c := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    exact (congrArg Ty.norm (Ty.rawMapRanges_shiftV a (rangeAt 0 (r :: rs)) k c)).trans
      (Ty.norm_shiftV _ k c)

private theorem context_rangeEff_shiftV (rs : List RangeExpr) (e : Eff) (k c : Nat) :
    rangeEff rs (Eff.shiftV k c e) = Eff.shiftV k c (rangeEff rs e) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    exact (congrArg Eff.norm (Eff.rawMapRanges_shiftV e (rangeAt 0 (r :: rs)) k c)).trans
      (Eff.norm_shiftV _ k c)

private theorem context_rangeCtx_extend (rs : List RangeExpr) (Γ : Ctx) (a : Ty) :
    rangeCtx rs (Γ.extend a) = (rangeCtx rs Γ).extend (rangeTy rs a) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [rangeCtx, rangeTy, Ctx.mapRanges, Ctx.extend, List.map_cons, Option.map_some,
      List.map_map, Option.map_map, Function.comp_def]
    congr 2
    · exact context_rangeTy_shiftV (r :: rs) a 1 0
    · funext a
      cases a with
      | none => rfl
      | some a => exact congrArg some (context_rangeTy_shiftV (r :: rs) a 1 0)

private theorem context_rangeTy_cont (rs : List RangeExpr) (b t : Ty) (e : Eff) :
    rangeTy rs (.cont b t e) = .cont (rangeTy rs b) (rangeTy rs t) (rangeEff rs e) := by cases rs <;> rfl


private theorem context_rangeTy_shiftTypes (rs : List RangeExpr) (a : Ty) (k c : Nat) :
    rangeTy rs (shiftTypes k c a) = shiftTypes k c (rangeTy rs a) := by
  cases rs with
  | nil => rfl
  | cons r rs => exact (congrArg Ty.norm (shiftTypes_mapRanges a k c _)).trans (Ty.norm_shiftTypes _ _ _)

private theorem context_rangeEff_shiftTypes (rs : List RangeExpr) (e : Eff) (k c : Nat) :
    rangeEff rs (shiftRowsTypes k c e) = shiftRowsTypes k c (rangeEff rs e) := by
  cases rs with
  | nil => rfl
  | cons r rs => exact (congrArg Eff.norm (shiftRowsTypes_mapRanges e k c _)).trans (Eff.norm_shiftTypes _ _ _)

private theorem context_rangeCtx_shiftE (rs : List RangeExpr) (Γ : Ctx) (k : Nat) :
    rangeCtx rs (Γ.shiftE k) = (rangeCtx rs Γ).shiftE k := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [rangeCtx, Ctx.mapRanges, Ctx.shiftE, Ctx.shiftEAt, List.map_map, Option.map_map, Function.comp_def]
    congr 1
    funext oa
    cases oa with
    | none => rfl
    | some a => exact congrArg some (context_rangeTy_shiftTypes (r :: rs) a k 0)

private theorem context_context_rangeCtx_extendMany (rs : List RangeExpr) (Γ : Ctx) (ps : List Ty) :
    rangeCtx rs (Γ.extendMany ps) = (rangeCtx rs Γ).extendMany (ps.map (rangeTy rs)) := by
  induction ps generalizing Γ with
  | nil => rfl
  | cons a ps ih => simp only [Ctx.extendMany, List.map_cons, ih, context_rangeCtx_extend]

private theorem context_rangeCtx_clauseContext (rs : List RangeExpr) (sg : OpSig) (Γ : Ctx) (t : Ty) (e : Eff) :
    rangeCtx rs (sg.context Γ t e) =
      {sg with params := sg.params.map (rangeTy rs), ret := rangeTy rs sg.ret}.context
        (rangeCtx rs Γ) (rangeTy rs t) (rangeEff rs e) := by
  simp only [OpSig.context, context_rangeCtx_extend, context_context_rangeCtx_extendMany, context_rangeCtx_shiftE,
    OpSig.continuation, context_rangeTy_cont, context_rangeTy_shiftV, context_rangeTy_shiftTypes, context_rangeEff_shiftV,
    context_rangeEff_shiftTypes, List.length_map]


private theorem normCtx_extendMany (Γ : Ctx) (ps : List Ty) :
    (Γ.extendMany ps).map (Option.map Ty.norm) =
      Ctx.extendMany (Γ.map (Option.map Ty.norm)) (ps.map Ty.norm) := by
  induction ps generalizing Γ with
  | nil => rfl
  | cons a ps ih =>
    simp only [Ctx.extendMany, List.map_cons, ih, Ctx.extend, List.map_cons, List.map_map,
      Option.map_some, Option.map_map, Function.comp_def, Ty.norm_shiftV]

private theorem normCtx_shiftE (Γ : Ctx) (k : Nat) :
    (Γ.shiftE k).map (Option.map Ty.norm) = Ctx.shiftE (Γ.map (Option.map Ty.norm)) k := by
  simp only [Ctx.shiftE, Ctx.shiftEAt, List.map_map, Option.map_map, Function.comp_def]
  congr 1
  funext a
  cases a <;> simp only [Option.map_some, Option.map_none, Ty.norm_shiftTypes]

private theorem normCtx_extend (Γ : Ctx) (a : Ty) :
    (Γ.extend a).map (Option.map Ty.norm) = Ctx.extend (Γ.map (Option.map Ty.norm)) a.norm := by
  simp only [Ctx.extend, List.map_cons, Option.map_some, List.map_map,
    Option.map_map, Function.comp_def, Ty.norm_shiftV]

private theorem normCtx_clause (sg : OpSig) (Γ : Ctx) (t : Ty) (e : Eff) :
    (sg.context Γ t e).map (Option.map Ty.norm) =
      Ctx.extend ((Ctx.shiftE (Γ.map (Option.map Ty.norm)) sg.tparams.length).extendMany
        (sg.params.map Ty.norm))
        (.cont sg.ret.norm ((shiftTypes sg.tparams.length 0 t.norm).shiftV sg.params.length 0)
          ((shiftRowsTypes sg.tparams.length 0 e.norm).shiftV sg.params.length 0)) := by
  simp only [OpSig.context, normCtx_extend, normCtx_extendMany, normCtx_shiftE,
    OpSig.continuation, Ty.norm, Ty.norm_shiftV, Ty.norm_shiftTypes, Eff.norm_shiftV,
    Eff.norm_shiftTypes]

/-- 節の範囲変数と外側の範囲変数を別々に具体化した後、同じ文脈を得る。 -/
theorem clause_context_outer_inner (od : OpDecl) (Γ : Ctx) (t : Ty) (e : Eff)
    (us rs : List RangeExpr) (hu : us ≠ [])
    (hp : ∀ a ∈ od.params, a.RangesScoped us.length)
    (hr : od.ret.RangesScoped us.length)
    (hΓ : ∀ a ∈ Γ, ∀ t, a = some t → t.RangesScoped rs.length)
    (ht : t.RangesScoped rs.length) (he : e.RangesScoped rs.length) :
    (rangeCtx (us ++ rs) ((od.sigR []).context
      (Γ.mapRanges (fun i => .rvar (shiftIndex us.length 0 i)))
      (t.shiftR us.length 0) (e.shiftR us.length 0))).NormEq
      ((od.sigR us).context (rangeCtx rs Γ) (rangeTy rs t) (rangeEff rs e)) := by
  rw [context_rangeCtx_clauseContext]
  have hps : ((od.sigR []).params.map (rangeTy (us ++ rs))).map Ty.norm =
      (od.sigR us).params.map Ty.norm := by
    simp only [OpDecl.sigR, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    rw [rangeTy_append_inner a us rs hu (hp a ha)]
    cases us with
    | nil => exact False.elim (hu rfl)
    | cons u us => rfl
  have hret : (rangeTy (us ++ rs) (od.sigR []).ret).norm = (od.sigR us).ret.norm := by
    simp only [OpDecl.sigR_nil]
    rw [rangeTy_append_inner od.ret us rs hu hr]
    cases us with
    | nil => exact False.elim (hu rfl)
    | cons u us => rfl
  have hbase := rangeCtx_shiftR_outer Γ us rs hu hΓ
  have htt := rangeTy_shiftR_outer t us rs hu ht
  have hee := rangeEff_shiftR_outer e us rs hu he
  simp only [Ctx.NormEq, normCtx_clause, List.length_map, OpDecl.sigR_tparams,
    hps, hret, htt, hee, Ty.norm_idem, Eff.norm_idem,
    OpDecl.sigR_params_length]
  rw [hbase]

private def ClauseShape (a : Ty) : Prop :=
  a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a

private theorem ClauseShape.of_wf {nr nt nv a} (hw : a.WF nr nt nv) : ClauseShape a := by
  cases a with
  | cont b t e => exact Or.inr (Or.inl ⟨b, t, e, rfl⟩)
  | refined a p => exact Or.inl hw.2.2
  | _ => exact Or.inl (by intro b t e he; cases he)

private theorem ClauseShape.shiftV {a : Ty} (h : ClauseShape a) (k c : Nat) : ClauseShape (a.shiftV k c) := by
  rcases h with ho | ⟨b,t,e,rfl⟩ | hn
  · exact Or.inl ((Ty.ordinary_shiftV _ _ _).mpr ho)
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (by rw [Ty.norm_shiftV, hn]))

private def ContextClauseShape (Γ : Ctx) : Prop := ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → ClauseShape a

private theorem ContextClauseShape.extend {Γ a} (h : ContextClauseShape Γ) (ha : ClauseShape a) :
    ContextClauseShape (Γ.extend a) := by
  intro i b hb
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst b
    exact ha.shiftV 1 0
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hb
    obtain ⟨oa, ho, he⟩ := Option.map_eq_some_iff.mp hb
    cases oa with
    | none => cases he
    | some a => cases he; exact (h i a ho).shiftV 1 0

private theorem ContextClauseShape.many {Γ nt n ps} (h : ContextClauseShape Γ)
    (hw : BinderTypes.LocalWF nt n ps) : ContextClauseShape (Γ.extendMany ps) := by
  induction ps generalizing Γ n with
  | nil => exact h
  | cons a as ih => exact ih (h.extend (ClauseShape.of_wf hw.1)) hw.2


/-- 外側の文脈に既にある形の条件を、節の引数・resumeの束縛の下でも保つ。 -/
theorem clause_shape_of_context {sg : OpSig} (hw : sg.WF) {Γ : Ctx}
    (hn : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a) (t : Ty) (e : Eff) :
    ∀ (i : Nat) (a : Ty), (sg.context Γ t e)[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a := by
  have hbase : ContextClauseShape (Γ.shiftE sg.tparams.length) := by
    intro i a hi
    simp only [Ctx.shiftE, Ctx.shiftEAt, List.getElem?_map] at hi
    obtain ⟨oa, ho, he⟩ := Option.map_eq_some_iff.mp hi
    cases oa with
    | none => cases he
    | some a =>
      cases he
      rcases hn i a ho with hord | ⟨b,t,e,rfl⟩ | hnorm
      · exact Or.inl ((Ty.ordinary_shiftTypes _ _ _).mpr hord)
      · exact Or.inr (Or.inl ⟨_,_,_,rfl⟩)
      · exact Or.inr (Or.inr (by rw [Ty.norm_shiftTypes, hnorm]))
  exact (hbase.many hw.1).extend (Or.inr (Or.inl ⟨_, _, _, rfl⟩))

end
end Benitoite.Release.Refinement.Surface.OpenSurface
