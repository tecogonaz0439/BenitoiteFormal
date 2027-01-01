import Benitoite.Release.Refinement.TypeSubstTypingHandlers

/-! # 型の代入と型付け: 像と相互の帰納法

範囲を持つ節・失敗の節・像の場合の補題と、全ての場合を束ねる判断の相互の帰納法を置く。
-/

namespace Benitoite.Release.Refinement.S02Internal
variable {P : Program} {B : Builtins}

theorem case_Clauses_consRanges {Ψ Q C Γ Φ Δ R eb o od nr n k body cs t ε}
    (hd : P.ops o = some od) (hl : od.rkinds.length = nr+1)
    (hn : NamesWF od.names od.params) (hN : n = od.params.length) (hK : k = od.tparams.length)
    (hw : ∀ rs, RangesFit rs od.rkinds → (od.sigR rs).WF)
    (_hb : ∀ rs, RangesFit rs od.rkinds → HasTypeCQ P B (hideBuilders Ψ) Q ((od.sigR rs).tparams++C) ((od.sigR rs).context Γ t ε)
      (liftMany ((od.sigR rs).params.length+1) Φ)
      (R.map (fun r => (shiftTypes (od.sigR rs).tparams.length 0 r).shiftV ((od.sigR rs).params.length+1) 0))
      (body.instR rs) ((shiftTypes (od.sigR rs).tparams.length 0 t).shiftV ((od.sigR rs).params.length+1) 0)
      ((shiftRowsTypes (od.sigR rs).tparams.length 0 ε).shiftV ((od.sigR rs).params.length+1) 0) [])
    (_hs : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ε Δ)
    (ib : ∀ rs, RangesFit rs od.rkinds → CGoal P B (hideBuilders Ψ) Q ((od.sigR rs).tparams++C) ((od.sigR rs).context Γ t ε)
      (liftMany ((od.sigR rs).params.length+1) Φ)
      (R.map (fun r => (shiftTypes (od.sigR rs).tparams.length 0 r).shiftV ((od.sigR rs).params.length+1) 0))
      (body.instR rs) ((shiftTypes (od.sigR rs).tparams.length 0 t).shiftV ((od.sigR rs).params.length+1) 0)
      ((shiftRowsTypes (od.sigR rs).tparams.length 0 ε).shiftV ((od.sigR rs).params.length+1) 0) [])
    (ics : ClausesGoal P B Ψ Q C Γ Φ R eb cs t ε Δ) :
    ClausesGoal P B Ψ Q C Γ Φ R eb (.mk (.user o) n k body (nr+1)::cs) t ε Δ := by
  intro C0 C1 us fs Q' hC hf hi hc hq
  subst C
  subst n
  subst k
  refine .consRanges hd hl hn rfl rfl hw ?_
    (ics rfl hf hi (hc.binders 0 0 (fun _ _ _ _ h => h.2)) hq)
  intro rs hrs
  let sg := od.sigR rs
  have hcode : TypeSubstCode fs (fun nr nt ne nv => body.SourceScoped nr nt ne nv) := by
    rcases hc with he | ⟨r,t,e,v,hsrc⟩
    · exact Or.inl he
    · exact Or.inr ⟨r+(nr+1),t+od.tparams.length,e,v+(od.params.length+1),hsrc.1⟩
  have hb' := ib rs hrs (C1 := sg.tparams++C1) (C0 := C0)
    (by simp only [List.append_assoc]; rfl) ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩
    (hi.under hf.2.2.1 sg.tparams) (hcode.instR rs hrs.2.2) hq
  simp only [List.length_append] at hb'
  rw [Nat.add_comm sg.tparams.length C1.length] at hb'
  simp only [List.map_nil] at hb'
  have hb'' := sg.typeSubst_body (c := C1.length) (L := []) hi (hw rs hrs)
    (OpDecl.sigR_localRows hf.1 hd hn rs) hf.2.2.1.substitutions hf.2.2.2.hide t ε hb'
  dsimp only [sg] at hb''
  simpa only [Comp.substTyAt_instR _ _ _ _ _ hi.rangeFreeTys hi.rangeFreeEffs,
    return_typeSubst_shiftV hi,substAt_shiftV_closed hi.typeWF hi.rowWF,
    eff_substAt_shiftV_closed hi.typeWF hi.rowWF,Ty.substAt_shift_types hi,Eff.substAt_shift_types hi,
    Option.map_map,Function.comp_def,List.map_nil,map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF,OpDecl.sigR_tparams,TypeCtx.values,List.length_map] using hb''

theorem case_Failure_one :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {Δ : LocalCtx} {E : Ty}
  {R : Option Ty} {body : Comp} {t : Ty} {ec : Eff},
  Ty.Annotation P C Γ E →
    Ty.Annotation P C Γ t →
      RowAnnotations P C Γ [ec] →
        HasTypeCQ P B (hideBuilders Ψ) Q (TypeCtx.valueParam :: C) (failureContext Γ E) (liftMany 2 Φ)
            (Option.map (fun r => Ty.shiftV 2 0 (shiftTypes 1 0 r)) R) body (Ty.shiftV 2 0 (shiftTypes 1 0 t))
            (Eff.shiftV 2 0 (shiftRowsTypes 1 0 ec)) →
          CGoal P B (hideBuilders Ψ) Q (TypeCtx.valueParam :: C) (failureContext Γ E) (liftMany 2 Φ)
              (Option.map (fun r => Ty.shiftV 2 0 (shiftTypes 1 0 r)) R) body (Ty.shiftV 2 0 (shiftTypes 1 0 t))
              (Eff.shiftV 2 0 (shiftRowsTypes 1 0 ec)) [] →
            FailureGoal P B Ψ Q C Γ Φ E R [Clause.fail E body] t ec Δ := by
  intro Ψ Q C Γ Φ Δ E R body t e ha ht he hb ib C0 C1 us fs Q' hC hf hi hc hq
  subst C
  have hb' := ib (C1 := TypeCtx.valueParam :: C1) (C0 := C0) rfl
    ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩
    (hi.under hf.2.2.1 [TypeCtx.valueParam])
    (hc.binders 1 2 (fun _ _ _ _ h => h.2.1)) hq
  simp only [List.length_cons] at hb'
  have out := HasFailureClause.one (Δ := Δ.map (Option.map (BuilderKind.substAt C1.length us fs))) (R := R.map (Ty.substAt C1.length us fs)) (ha.substAt hf hi) (ht.substAt hf hi)
    (he.substAt hf hi)
    (by simpa only [failureContext_typeSubst hi,return_typeSubst_shiftV hi,
      substAt_shiftV_closed hi.typeWF hi.rowWF,eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
      Ty.substAt_shift_types hi,Eff.substAt_shift_types hi,Option.map_map,Function.comp_def,
      List.map_nil] using hb')
  simpa only [Clause.substTyAtList,Ty.substAt,map_typeImages_shiftV_closed hi.typeWF,
    map_rowImages_shiftV_closed hi.rowWF,BuilderKind.substAt_eq] using out

theorem case_Image_ordinary :
∀ {Ψ : StoreTy} {Q : Benitoite.Release.NoFailCtx} {C : TypeCtx} {Δ : Ctx} {Ξ : List Pred} {_R0 : Option Ty}
  {ν : Nat → Val} {i : Nat} {a : Ty},
  a.Ordinary → HasTypeVQ P B Ψ Q C Δ Ξ (ν i) (substTyValues ν a) → VGoal P B Ψ Q C Δ Ξ (ν i) (substTyValues ν a) → True := by
  intros
  trivial

theorem case_Image_hidden :
∀ {_Ψ : StoreTy} {_Q : Benitoite.Release.NoFailCtx} {_C : TypeCtx} {_Δ : Ctx} {_Ξ : List Pred} {_R0 : Option Ty}
  {_ν : Nat → Val} {_i : Nat} {a : Ty}, ¬a.Ordinary → (∀ (b t : Ty) (e : EffR), a ≠ b.cont t e) → True := by
  intros
  trivial

theorem case_Image_contLoc :
∀ {Ψ : StoreTy} {_Q : Benitoite.Release.NoFailCtx} {_C : TypeCtx} {_Δ : Ctx} {_Ξ : List Pred} {R0 : Option Ty}
  {ν : Nat → Val} {i : Nat} {a b t : Ty} {e : EffR} {b' t' : Ty} {e' : EffR} {l : Nat},
  a = b.cont t e →
    substTyValues ν a = b'.cont t' e' →
      Ty.WF 0 0 0 (substTyValues ν a) →
        ν i = Val.loc l → Ψ l = some (LocTy.cont b' t' e' R0) → (∀ (r : Ty), R0 = some r → Ty.WF 0 0 0 r) → True := by
  intros
  trivial

theorem case_Image_contVar :
∀ {_Ψ : StoreTy} {_Q : Benitoite.Release.NoFailCtx} {_C : TypeCtx} {Δ : Ctx} {_Ξ : List Pred} {_R0 : Option Ty}
  {ν : Nat → Val} {i : Nat} {a b t : Ty} {e : EffR} {j : Nat},
  a = b.cont t e →
    ν i = Val.var j →
      (∃ (b' t' : Ty) (e' : Eff), Δ[j]? = some (some (b'.cont t' e')) ∧ (b'.cont t' e').norm = substTyValues ν a) → True := by
  intros
  trivial

mutual
  theorem deriveV (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Val) (z6 : Ty) (h : HasTypeVQ P B z0 z1 z2 z3 z4 z5 z6) :
VGoal P B z0 z1 z2 z3 z4 z5 z6 := by
    match h with
    | @HasTypeVQ.V_Var _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      exact @case_V_Var P B _ _ _ _ _ _ _ x7 x8
    | @HasTypeVQ.V_Const _ _ x0 x1 x2 x3 x4 x5 x6 =>
      exact @case_V_Const P B _ _ _ _ _ _ x6
    | @HasTypeVQ.V_Lam _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_V_Lam P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 x14 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeVQ.V_DependentLam _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      exact @case_V_DependentLam P B _ _ _ _ _ _ _ x7 x8 (@deriveBody _ _ _ _ _ _ _ _ _ (x8))
    | @HasTypeVQ.V_Closure _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_V_Closure P B _ _ _ _ _ _ _ _ x8 x9 x10 (@deriveClosure _ _ _ _ _ (x10))
    | @HasTypeVQ.V_Fun _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_V_Fun P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 x14
    | @HasTypeVQ.V_Prim _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_V_Prim P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 x14
    | @HasTypeVQ.V_Op _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      exact @case_V_Op P B _ _ _ _ _ _ _ _ x8 x9 x10 x11 x12
    | .V_OpR hd hn hf hs hi => exact @case_V_OpR P B _ _ _ _ _ _ _ _ _ _ hd hn hf hs hi
    | @HasTypeVQ.V_ExternalRef _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
      exact @case_V_ExternalRef P B _ _ _ _ _ _ _ _ x8 x9 x10 x11
    | @HasTypeVQ.V_ExternalHandle _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      exact @case_V_ExternalHandle P B _ _ _ _ _ _ x6 x7 x8 x9 x10 x11 x12
    | @HasTypeVQ.V_PathBases _ _ x0 x1 x2 x3 x4 x5 x6 =>
      exact @case_V_PathBases P B _ _ _ _ _ _ x6
    | @HasTypeVQ.V_ScopePattern _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_V_ScopePattern P B _ _ _ _ _ _ _ x7 x8 x9
    | @HasTypeVQ.V_Checked _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
      exact @case_V_Checked P B _ _ _ _ _ _ _ _ _ x9 x10 x11 x12 x13
    | @HasTypeVQ.V_CheckedRequest _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_V_CheckedRequest P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 x14 x15 x16 (@deriveV _ _ _ _ _ _ _ _ _ (x12))
    | @HasTypeVQ.V_CheckedAt _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      exact @case_V_CheckedAt P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 (@deriveWitness _ _ _ _ _ _ _ _ _ (x11))
    | @HasTypeVQ.V_AtError _ _ x0 x1 x2 x3 x4 x5 x6 x7 =>
      exact @case_V_AtError P B _ _ _ _ _ _ _ x7
    | @HasTypeVQ.V_Map _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_V_Map P B _ _ _ _ _ _ _ _ _ x9 x10 x11 x12 x13 x14 (@deriveEach _ _ _ _ _ _ _ _ _ (x9)) (@deriveEach _ _ _ _ _ _ _ _ _ (x10))
    | @HasTypeVQ.V_Set _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_V_Set P B _ _ _ _ _ _ _ x7 x8 x9 (@deriveEach _ _ _ _ _ _ _ _ _ (x7))
    | @HasTypeVQ.V_Dict _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 =>
      exact @case_V_Dict P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 x14 x15 x16 x17 x18 (@deriveVs _ _ _ _ _ _ _ _ _ (x16))
    | @HasTypeVQ.V_Raise _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_V_Raise P B _ _ _ _ _ _ _ x7 x8 x9 x10
    | @HasTypeVQ.V_LocRef _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      exact @case_V_LocRef P B _ _ _ _ _ _ _ x7 x8
    | @HasTypeVQ.V_LocLazy _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      exact @case_V_LocLazy P B _ _ _ _ _ _ _ x7 x8
    | @HasTypeVQ.V_Bytes _ _ x0 x1 x2 x3 x4 x5 x6 =>
      exact @case_V_Bytes P B _ _ _ _ _ _ x6
    | @HasTypeVQ.V_Con _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_V_Con P B _ _ _ _ _ _ _ _ _ x9 x10 x11 x12 x13 x14 (@deriveVs _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeVQ.V_Super _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
      exact @case_V_Super P B _ _ _ _ _ _ _ _ _ _ x10 x11 x12 x13 (@deriveV _ _ _ _ _ _ _ _ _ (x10))
    | @HasTypeVQ.V_List _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_V_List P B _ _ _ _ _ _ _ x7 x8 x9 x10 (@deriveEach _ _ _ _ _ _ _ _ _ (x7))
    | @HasTypeVQ.V_Sub _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_V_Sub P B _ _ _ _ _ _ _ _ _ x9 x10 x11 x12 x13 x14 x15 x16 (@deriveV _ _ _ _ _ _ _ _ _ (x9))
        (fun u0 u1 => @deriveV _ _ _ _ _ _ _ _ _ (x14 u0 u1))
    | @HasTypeVQ.V_Normal _ _ x0 x1 x2 x3 x4 x5 x6 x7 =>
      exact @case_V_Normal P B _ _ _ _ _ _ _ x7 (@deriveV _ _ _ _ _ _ _ _ _ (x7))
    | @HasTypeVQ.V_Refine _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 =>
      exact @case_V_Refine P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
        (@deriveV _ _ _ _ _ _ _ _ _ (x11)) (fun u0 u1 => @deriveV _ _ _ _ _ _ _ _ _ (x19 u0 u1))
  termination_by structural h

  theorem deriveVs (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : List Val) (z6 : List Ty) (h : HasTypeVsQ P B z0 z1 z2 z3 z4 z5 z6) :
VsGoal P B z0 z1 z2 z3 z4 z5 z6 := by
    match h with
    | @HasTypeVsQ.nil _ _ x0 x1 x2 x3 x4 =>
      exact @case_Vs_nil P B _ _ _ _ _
    | @HasTypeVsQ.cons _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_Vs_cons P B _ _ _ _ _ _ _ _ _ x9 x10 (@deriveV _ _ _ _ _ _ _ _ _ (x9)) (@deriveVs _ _ _ _ _ _ _ _ _ (x10))
  termination_by structural h

  theorem deriveEach (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : List Val) (z6 : Ty) (h : HasTypeEachQ P B z0 z1 z2 z3 z4 z5 z6) :
EachGoal P B z0 z1 z2 z3 z4 z5 z6 := by
    match h with
    | @HasTypeEachQ.nil _ _ x0 x1 x2 x3 x4 x5 =>
      exact @case_Each_nil P B _ _ _ _ _ _
    | @HasTypeEachQ.cons _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_Each_cons P B _ _ _ _ _ _ _ _ x8 x9 (@deriveV _ _ _ _ _ _ _ _ _ (x8)) (@deriveEach _ _ _ _ _ _ _ _ _ (x9))
  termination_by structural h

  theorem deriveC (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Option Ty) (z6 : Comp) (z7 : Ty) (z8 : Eff) (z9 : optParam LocalCtx []) (h : HasTypeCQ P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9) :
CGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 := by
    match h with
    | @HasTypeCQ.C_BuilderLet _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_BuilderLet P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 x13 x14 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_BuilderOp _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_BuilderOp P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 x13 x14 (@deriveVs _ _ _ _ _ _ _ _ _ (x14))
    | @HasTypeCQ.C_Return _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_C_Return P B _ _ _ _ _ _ _ _ _ x9 (@deriveV _ _ _ _ _ _ _ _ _ (x9))
    | @HasTypeCQ.C_Let _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_Let P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x12)) (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_App _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_App P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 (@deriveV _ _ _ _ _ _ _ _ _ (x13)) (@deriveVs _ _ _ _ _ _ _ _ _ (x14))
    | @HasTypeCQ.C_DependentApp _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
      exact @case_C_DependentApp P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 (@deriveV _ _ _ _ _ _ _ _ _ (x12)) (@deriveArgs _ _ _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_If _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_C_If P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 (@deriveV _ _ _ _ _ _ _ _ _ (x13)) (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x15)) (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x16))
    | @HasTypeCQ.C_Match _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 =>
      exact @case_C_Match P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 x17 (@deriveV _ _ _ _ _ _ _ _ _ (x13)) (@deriveArms _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x15))
    | @HasTypeCQ.C_Lazy _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_C_Lazy P B _ _ _ _ _ _ _ _ _ x9 x10 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x9))
    | @HasTypeCQ.C_Escape _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
      exact @case_C_Escape P B _ _ _ _ _ _ _ _ _ _ x10 x11 (@deriveV _ _ _ _ _ _ _ _ _ (x10))
    | @HasTypeCQ.C_Use _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =>
      exact @case_C_Use P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 x15 (@deriveV _ _ _ _ _ _ _ _ _ (x12)) (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x14))
    | @HasTypeCQ.C_Handle _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_Handle P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x12)) (@deriveClauses _ _ _ _ _ _ _ _ _ _ _ _ _ (x14))
    | @HasTypeCQ.C_Handle_Fail _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 =>
      exact @case_C_Handle_Fail P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ x14 x15 x16 x17 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x14)) (@deriveFailure _ _ _ _ _ _ _ _ _ _ _ _ _ (x17))
    | @HasTypeCQ.C_Resume _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_Resume P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveV _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_ResumeL _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_ResumeL P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveV _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_ResumeNorm _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_ResumeNorm P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveV _ _ _ _ _ _ _ _ _ (x13))
    | @HasTypeCQ.C_ResumeLNorm _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_C_ResumeLNorm P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 (@deriveV _ _ _ _ _ _ _ _ _ (x15))
    | @HasTypeCQ.C_Normal _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_C_Normal P B _ _ _ _ _ _ _ _ _ _ x10 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x10))
    | @HasTypeCQ.C_Meth _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 =>
      exact @case_C_Meth P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 (@deriveV _ _ _ _ _ _ _ _ _ (x19)) (@deriveVs _ _ _ _ _ _ _ _ _ (x27))
    | .C_MethR hv hc hm hn hs hi hr ha hws hann hf =>
      exact @case_C_MethR P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hc hm hn hs hi hr ha hws hann hf (@deriveV _ _ _ _ _ _ _ _ _ hv) (@deriveVs _ _ _ _ _ _ _ _ _ hws)
    | @HasTypeCQ.C_External _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_C_External P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 (@deriveArgs _ _ _ _ _ _ _ _ _ _ _ (x16))
    | @HasTypeCQ.C_IssuePathBases _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_IssuePathBases P B _ _ _ _ _ _ _ x7 x8 x9 x10 x11 x12 x13 x14
    | @HasTypeCQ.C_CheckAt _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_C_CheckAt P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ x14 (@deriveAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x14))
    | @HasTypeCQ.C_Sub _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 =>
      exact @case_C_Sub P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 x17 x18 x19 x20 x21
        (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x13)) (fun u0 u1 => @deriveV _ _ _ _ _ _ _ _ _ (x19 u0 u1))
    | @HasTypeCQ.C_Eff _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      exact @case_C_Eff P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x11))
  termination_by structural h

  theorem deriveArgs (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : List Val) (z6 : Tel) (z7 : Ty) (z8 : Eff) (h : HasTypeTelArgsQ P B z0 z1 z2 z3 z4 z5 z6 z7 z8) :
ArgsGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 := by
    match h with
    | @HasTypeTelArgsQ.done _ _ x0 x1 x2 x3 x4 x5 x6 x7 =>
      exact @case_Args_done P B _ _ _ _ _ _ _ x7
    | @HasTypeTelArgsQ.param _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_Args_param P B _ _ _ _ _ _ _ _ _ _ _ _ x12 x13 x14 (@deriveV _ _ _ _ _ _ _ _ _ (x13)) (@deriveArgs _ _ _ _ _ _ _ _ _ _ _ (x14))
  termination_by structural h

  theorem deriveBody (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Tel) (z6 : Comp) (h : TelBodyTy P B z0 z1 z2 z3 z4 z5 z6) :
BodyGoal P B z0 z1 z2 z3 z4 z5 z6 := by
    match h with
    | @TelBodyTy.done _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
      exact @case_Body_done P B _ _ _ _ _ _ _ _ x8 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x8))
    | @TelBodyTy.param _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_Body_param P B _ _ _ _ _ _ _ _ _ x9 (@deriveBody _ _ _ _ _ _ _ _ _ (x9))
  termination_by structural h

  theorem deriveCapture (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Option Ty) (z2 : Ctx) (z3 : List Pred) (z4 : Capture) (h : CaptureOk P B z0 z1 z2 z3 z4) :
CaptureOk P B z0 z1 z2 z3 z4 := by
    match h with
    | @CaptureOk.mk _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
      exact @case_Capture_mk P B _ _ _ _ _ _ x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
        (fun u0 u1 u2 => (@deriveImage _ _ _ _ _ _ _ _ _ _ _ (x12 u0 u1 u2)))
  termination_by structural h

  theorem deriveClosure (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Closure) (z2 : Tel) (h : DependentClosureTy P B z0 z1 z2) :
DependentClosureTy P B z0 z1 z2 := by
    match h with
    | @DependentClosureTy.mk _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_Closure_mk P B _ _ _ _ _ _ x6 x7 x8 x9 (@deriveCapture _ _ _ _ _ _ _ (x6)) (@deriveBody _ _ _ _ _ _ _ _ _ (x7))
  termination_by structural h

  theorem deriveWitness (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.OpaqueName) (z2 : Benitoite.Scope.Domain.Kind) (z3 : RangeExpr) (z4 : Option PathEnv) (z5 : Benitoite.Scope.Domain.Target) (z6 : Option Val) (h : CheckedWitness P B z0 z1 z2 z3 z4 z5 z6) :
CheckedWitness P B z0 z1 z2 z3 z4 z5 z6 := by
    match h with
    | @CheckedWitness.plain _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_Witness_plain P B _ _ _ _ _ _ x6 x7 x8 x9 x10
    | @CheckedWitness.request _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
      exact @case_Witness_request P B _ _ _ _ _ _ _ x7 x8 x9 x10 x11 x12 (@deriveV _ _ _ _ _ _ _ _ _ (x9))
  termination_by structural h

  theorem deriveAt (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Benitoite.Scope.Domain.Kind) (z6 : Benitoite.Release.OpaqueName) (z7 : ResultShape) (z8 : Option Val) (z9 : Val) (z10 : Val) (z11 : RangeIx) (h : AtCallAdmissible P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11) :
AtGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 := by
    match h with
    | @AtCallAdmissible.mk _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 =>
      exact @case_At_mk P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 x17 x18 x19 x20 (fun u0 u1 => (@deriveV _ _ _ _ _ _ _ _ _ (x15 u0 u1))) (@deriveV _ _ _ _ _ _ _ _ _ (x16)) (@deriveV _ _ _ _ _ _ _ _ _ (x18))
    | @AtCallAdmissible.text _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 =>
      exact @case_At_text P B _ _ _ _ _ _ _ _ _ _ _ _ _ x13 x14 x15 x16 x17 x18 x19 x20 (fun u0 u1 => (@deriveV _ _ _ _ _ _ _ _ _ (x15 u0 u1))) (@deriveV _ _ _ _ _ _ _ _ _ (x16)) (@deriveV _ _ _ _ _ _ _ _ _ (x18))
  termination_by structural h

  theorem deriveArms (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Option Ty) (z6 : Option Benitoite.Release.Refinement.Term) (z7 : List Arm) (z8 : Ty) (z9 : Ty) (z10 : Eff) (z11 : optParam LocalCtx []) (h : HasTypeArmsQ P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11) :
ArmsGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 := by
    match h with
    | @HasTypeArmsQ.nil _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
      exact @case_Arms_nil P B _ _ _ _ _ _ _ _ _ _ _ x11
    | @HasTypeArmsQ.plain _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 =>
      exact @case_Arms_plain P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x16 x17 x18 x19 x20 x21 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x20)) (@deriveArms _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x21))
    | @HasTypeArmsQ.guarded _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 =>
      exact @case_Arms_guarded P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x18 x19 x20 x21 x22 x23 x24 x25 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x23)) (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x24)) (@deriveArms _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x25))
  termination_by structural h

  theorem deriveClauses (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Option Ty) (z6 : Eff) (z7 : List Clause) (z8 : Ty) (z9 : Eff) (z10 : optParam LocalCtx []) (h : HasTypeClausesQ P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10) :
ClausesGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 := by
    match h with
    | @HasTypeClausesQ.nil _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
      exact @case_Clauses_nil P B _ _ _ _ _ _ _ _ _ _
    | @HasTypeClausesQ.cons _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 =>
      exact @case_Clauses_cons P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x16 x17 x18 x19 x20 x21 x22 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x21)) (@deriveClauses _ _ _ _ _ _ _ _ _ _ _ _ _ (x22))
    | .consRanges hd hl hn hN hK hw hb hs =>
      exact @case_Clauses_consRanges P B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hl hn hN hK hw hb hs
        (fun rs hrs => @deriveC _ _ _ _ _ _ _ _ _ _ _ _ (hb rs hrs))
        (@deriveClauses _ _ _ _ _ _ _ _ _ _ _ _ _ hs)
  termination_by structural h

  theorem deriveFailure (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Ty) (z6 : Option Ty) (z7 : List Clause) (z8 : Ty) (z9 : Eff) (z10 : optParam LocalCtx []) (h : HasFailureClause P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10) :
FailureGoal P B z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 := by
    match h with
    | @HasFailureClause.one _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
      exact @case_Failure_one P B _ _ _ _ _ _ _ _ _ _ _ x11 x12 x13 x14 (@deriveC _ _ _ _ _ _ _ _ _ _ _ _ (x14))
  termination_by structural h

  theorem deriveImage (P : Program) (B : Builtins) (z0 : StoreTy) (z1 : Benitoite.Release.NoFailCtx) (z2 : TypeCtx) (z3 : Ctx) (z4 : List Pred) (z5 : Option Ty) (z6 : Nat → Val) (z7 : Nat) (z8 : Ty) (h : ImageOk P B z0 z1 z2 z3 z4 z5 z6 z7 z8) :
True := by
    match h with
    | @ImageOk.ordinary _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_Image_ordinary P B x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (@deriveV _ _ _ _ _ _ _ _ _ (x10))
    | @ImageOk.hidden _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
      exact @case_Image_hidden x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    | @ImageOk.contLoc _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 =>
      exact @case_Image_contLoc x0 x1 x2 x3 x4 x5 x6 x7 x8 _ _ _ _ _ _ _ x16 x17 x18 x19 x20 x21
    | @ImageOk.contVar _ _ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =>
      exact @case_Image_contVar x0 x1 x2 x3 x4 x5 x6 x7 x8 _ _ _ _ x13 x14 x15
  termination_by structural h

end

end Benitoite.Release.Refinement.S02Internal
