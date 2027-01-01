import Benitoite.Release.Refinement.MatchStateLeaves
import Benitoite.Release.Refinement.BuiltinEffects
import Benitoite.Release.Refinement.RuntimeTypeSubst
import Benitoite.Release.Refinement.HeldValues
import Benitoite.Release.Refinement.RangeFormation
import Benitoite.Release.Refinement.RangeScopeCodeSubst
import Benitoite.Release.Refinement.RangeClauseContracts
import Benitoite.Release.Refinement.RuntimeRangeClosure

/-! # handler の状態の葉: 補助と一歩

空の節と失敗、効果の包含、handler の一歩と戻り、ずらしの打ち消し、署名の具体化、依存列の延ばしの補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

private theorem clauses_hide_empty {P B Ψ Q C Γ Φ R eb cs t e L}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L) :
    HasTypeClausesQ P B (hideBuilders Ψ) Q C Γ Φ R eb cs t e [] := by
  match h with
  | .nil => exact .nil
  | .cons hs hn hn1 hk hw hb ht =>
    exact .cons hs hn hn1 hk hw (by rw [hideBuilders_idem]; exact hb) (clauses_hide_empty ht)
  | .consRanges hd hl hn hN hK hw hb hs =>
    exact .consRanges hd hl hn hN hK hw (fun us hu => by rw [hideBuilders_idem]; exact hb us hu) (clauses_hide_empty hs)
termination_by structural h

private theorem failure_hide_empty {P B Ψ Q C Γ Φ E R cs t e L}
    (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L) :
    HasFailureClause P B (hideBuilders Ψ) Q C Γ Φ E R cs t e [] := by
  cases h with
  | one hE ht he hb => exact .one hE ht he (by rw [hideBuilders_idem]; exact hb)

theorem HandlerGeneral.empty_sub (e : Eff) : Eff.Sub Eff.empty e := by
  constructor
  · intro a ha; cases ha
  · intro t ht; obtain ⟨u,hu,_⟩ := ht; cases hu

theorem HandlerGeneral.handler_tail {P B σ Ψ R e k a b Eb Re cap cs}
    (h : ContTy P B σ Ψ R e (.handleF cap cs :: k) a b Eb Re) :
    ∃ t et, Ty.LeQ P [] .empty [] [] a t ∧ ContTy P B σ Ψ R et k t b Eb Re := by
  generalize he : (.handleF cap cs :: k) = frames at h
  induction h with
  | K_Handle ht _ _ _ _ _ _ _ _ _ _ _ _ => cases he; exact ⟨_,_,.refl,ht⟩
  | K_Handle_Fail ht _ _ _ _ _ _ _ _ _ _ _ _ _ => cases he; exact ⟨_,_,.refl,ht⟩
  | K_Sub _ hl ih =>
    obtain ⟨t,et,hle,ht⟩ := ih he
    exact ⟨t,et,.trans hl hle,ht⟩
  | _ => cases he

private theorem union_left_sub (e f : Eff) : Eff.Sub e (Eff.union e f) :=
  ⟨fun _ ha => (Eff.mem_union_iff _ _ _).mpr (Or.inl ha),
    fun _ ht => (Eff.memFail_union_iff _ _ _).mpr (Or.inl ht)⟩

private theorem union_right_sub (e f : Eff) : Eff.Sub f (Eff.union e f) :=
  ⟨fun _ ha => (Eff.mem_union_iff _ _ _).mpr (Or.inr ha),
    fun _ ht => (Eff.memFail_union_iff _ _ _).mpr (Or.inr ht)⟩

theorem StateTyR.handle_step {P B σ Eb A q k μ m cs}
    (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .handle m cs) :
    StateTyR P B σ Eb A (.run (.mk q.capture m) (.handleF q.capture cs :: k) μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμc,hranges⟩ := h
  have hviewScope := hranges.1.view
  rw [hv] at hviewScope
  have hann := hq.annotation
  obtain ⟨cap,Γ,Φ,Rs,code0,as,es,L,ρ,rfl,hcap,hcode,hL,hR,ha,hee,hr⟩ := hq.open_zero
  have hform : ∃ m0 h0, code0 = .handle m0 h0 := by
    cases code0
    case handle => exact ⟨_,_,rfl⟩
    case checkAt _ _ _ bs _ _ _ =>
      exfalso; cases bs <;> (simp only [Comp.resolveLocals] at hv; injection hv)
    all_goals (exfalso; simp only [Comp.resolveLocals] at hv; injection hv)
  obtain ⟨m0,h0,rfl⟩ := hform
  rw [←ha,←hee] at hann
  have hchide := hcap.store hB.values hs.wf (StoreTy.preserves_hide Ψ)
  rcases handle_inv hcode rfl with ⟨t,eb,ec,hbody,hsub,hcs,hcov,hle⟩ |
      ⟨t,E,eb,rest,ec,hbody,hsub,hn,hcs,hcov,hle⟩
  · simp only [Comp.resolveLocals,hcs.resolve_id ρ,Closure.view,Closure.code] at hv
    obtain ⟨rfl,rfl⟩ := Comp.handle.inj hv
    change cap.Adequate σ ∧ (m0.resolveLocals ρ).Adequate σ ∧ adequateClauses σ (Clause.resolveLocalsList ρ h0) at had
    change cap.Closed ∧ (m0.resolveLocals ρ).ClosedAt 0 cap.values.length ∧ Clause.ClosedList 0 cap.values.length (Clause.resolveLocalsList ρ h0) at hcl
    rw [hcs.resolve_id ρ] at had hcl
    have hresult := capture_comp_annotation hs.wf hs.sorted hs.declared hcap hbody
    have hu := done_inner hann hresult hcov
    have hbann := capture_handle_body_annotation hu hsub
    have hbody' := ClosureTy.capture_resolved_closed hcap hbody hL hbann hR hr
    have hopen := open_comp_annotation hs.wf hs.sorted hs.declared hcap.contextRegular hbody
    have hclosedsub : Eff.Sub (cap.closeEff eb) (Eff.union (cap.closeEff ec) (handled P B h0)) := by
      simpa only [Capture.closeEff,←substEffValues_eq_bind,substEffValues_union,handled_subst_values]
        using hsub.bind (valEnv cap.env)
    have hclosedcov : Eff.Covers [] [] e (cap.closeEff ec) :=
      he.covers.trans (by rw [←hee]; exact hcov.bind (valEnv cap.env))
    have hle' := hle.bind (valEnv cap.env) hcap.transport (ScopeLe.refl _)
    change Ty.LeQ P [] .empty [] [] (cap.closeTy t) (cap.closeTy as) at hle'
    rw [ha] at hle'
    have hcont := ContTy.K_Handle (.K_Sub₀ hk hle') hclosedcov hclosedsub hchide
      (clauses_hide_empty hcs) hR rfl rfl rfl hu hopen hr
      (show Frame.Adequate σ (.handleF cap h0) from ⟨had.1,had.2.2⟩)
    exact ⟨Ψ,R,cap.closeTy t,b,cap.closeEff eb,cap.closeEff eb,hs,hbody',
      ⟨fun _ h => h,fun _ h => h⟩,hcont,⟨had.1,had.2.1⟩,⟨hcl.1,hcl.2.1⟩,
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨hcl.1,hcl.2.2⟩
          · exact hkc f hf),hμc,
      ⟨⟨hranges.1.capture,hviewScope.1⟩,
        hranges.2.1.cons ⟨hranges.1.capture,hviewScope.2⟩,hranges.2.2⟩⟩
  · simp only [Comp.resolveLocals,hcs.resolve_id ρ,Closure.view,Closure.code] at hv
    obtain ⟨rfl,rfl⟩ := Comp.handle.inj hv
    change cap.Adequate σ ∧ (m0.resolveLocals ρ).Adequate σ ∧ adequateClauses σ (Clause.resolveLocalsList ρ h0) at had
    change cap.Closed ∧ (m0.resolveLocals ρ).ClosedAt 0 cap.values.length ∧ Clause.ClosedList 0 cap.values.length (Clause.resolveLocalsList ρ h0) at hcl
    rw [hcs.resolve_id ρ] at had hcl
    have hu := hcs.capture_result_effect hcap
    have hbann := capture_failure_body_annotation hcap hcs hn hsub
    have hbody' := ClosureTy.capture_resolved_closed hcap hbody hL hbann hR hr
    have hclosedsub : Eff.Sub (cap.closeEff eb) (Eff.union (Eff.singleFail (cap.closeTy E)) (cap.closeEff rest)) := by
      simpa only [Capture.closeEff,Capture.closeTy,←substEffValues_eq_bind,substEffValues_union,substEffValues_singleFail]
        using hsub.bind (valEnv cap.env)
    have hclosedcov : Eff.Covers [] [] e (Eff.union (cap.closeEff rest) (cap.closeEff ec)) := by
      apply he.covers.trans
      rw [←hee]
      simpa only [Capture.closeEff,←substEffValues_eq_bind,substEffValues_union] using hcov.bind (valEnv cap.env)
    have hle' := hle.bind (valEnv cap.env) hcap.transport (ScopeLe.refl _)
    change Ty.LeQ P [] .empty [] [] (cap.closeTy t) (cap.closeTy as) at hle'
    rw [ha] at hle'
    have hcont := ContTy.K_Handle_Fail (.K_Sub₀ hk hle')
      (hclosedcov.trans (union_left_sub _ _).covers) (hn.subst_values cap.env) hchide
      (failure_hide_empty hcs) hR rfl rfl rfl hr
      (hclosedcov.trans (union_right_sub _ _).covers)
      ⟨hu.wf.1,hu.sorted.1,hu.declared.1⟩
      (show Frame.Adequate σ (.handleF cap h0) from ⟨had.1,had.2.2⟩)
    obtain ⟨hwide,hwideSub⟩ := hbody'.widen_atoms hclosedsub.covers
    exact ⟨Ψ,R,cap.closeTy t,b,_,_,hs,hwide,hwideSub,hcont,⟨had.1,had.2.1⟩,⟨hcl.1,hcl.2.1⟩,
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨hcl.1,hcl.2.2⟩
          · exact hkc f hf),hμc,
      ⟨⟨hranges.1.capture,hviewScope.1⟩,
        hranges.2.1.cons ⟨hranges.1.capture,hviewScope.2⟩,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.handle_step` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.handle_step {P B σ Eb q k μ m cs}
    (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .handle m cs) :
    StateTyE P B σ Eb (.run (.mk q.capture m) (.handleF q.capture cs :: k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.handle_step hB h hv)

theorem StateTyR.handler_return {P B σ Eb A q v cap cs k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.handleF cap cs :: k) μ)) (hv : q.view = .ret v) :
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμc,hranges⟩ := h
  obtain ⟨t,et,hle,ht⟩ := HandlerGeneral.handler_tail hk
  have hvt := hq.ret_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have ha : Ty.Annotation P [] [] a := ⟨hq.annotation.wf.1,hq.annotation.sorted.1,hq.annotation.declared.1⟩
  obtain ⟨R',hRn,ht⟩ := ht.normal_return_tail rfl a ha hq.result_normal hle
  have hr := ContTy.return_annotation ht rfl
  have hq' := ClosureTy.pure (.C_Return (R := R') hvt) ha.done_empty
    (fun r hh => ⟨(hr r hh).wf,(hr r hh).declared⟩) hq.result_normal hRn
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg : v.Ground := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨Ψ,R',a,b,et,Eff.empty,hs,hq',HandlerGeneral.empty_sub et,ht,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμc,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.handler_return` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.handler_return {P B σ Eb q v cap cs k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.handleF cap cs :: k) μ)) (hv : q.view = .ret v) :
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.handler_return hP hPB hB h hv)

theorem HandlerGeneral.shifted_type_cancel (a : Ty) (ts : List Ty) :
    (shiftTypes ts.length 0 a).substAt 0 ts [] = a.norm := by
  change ((shiftTypes ts.length 0 a).rawBind (typeEnvAt 0 ts [])).norm = _
  rw [Ty.rawBind_shift_source]
  have he : {typeEnvAt 0 ts [] with types := fun i => (typeEnvAt 0 ts []).types (i+ts.length)} = renEnv id := by
    simp only [typeEnvAt,renEnv]
    congr 1
    funext i
    simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero]
    split <;> rename_i h
    · omega
    · simp only [Nat.add_sub_cancel]
  rw [he,Ty.rawBind_id]

private theorem shifted_eff_cancel (e : Eff) (ts : List Ty) :
    Eff.substAt 0 ts [] (shiftRowsTypes ts.length 0 e) = e.norm := by
  have h := HandlerGeneral.shifted_type_cancel (.cont (.base .unit) (.base .unit) e) ts
  exact (Ty.cont.inj h).2.2

theorem HandlerGeneral.shifted_context_cancel (Γ : Ctx) (ts : List Ty) :
    (Γ.shiftE ts.length).bindTypes (typeEnvAt 0 ts []) = Γ.map (Option.map Ty.norm) := by
  simp only [Ctx.shiftE,Ctx.shiftEAt,Ctx.bindTypes,List.map_map,Function.comp_def,Option.map_map]
  apply List.map_congr_left
  intro a _
  cases a with
  | none => rfl
  | some a => exact congrArg some (HandlerGeneral.shifted_type_cancel a ts)

private theorem norm_context_lookup {Γ : Ctx} {i : Nat} {a : Ty}
    (hi : (Γ.map (Option.map Ty.norm))[i]? = some (some a)) :
    ∃ b, Γ[i]? = some (some b) ∧ b.norm = a := by
  simp only [List.getElem?_map] at hi
  cases hb : Γ[i]? with
  | none => simp [hb] at hi
  | some b => cases b with
    | none => simp [hb] at hi
    | some b => exact ⟨b,rfl,by simpa only [hb,Option.map_some,Option.some.injEq] using hi⟩

theorem HandlerGeneral.norm_context_eq (Γ : Ctx) : Γ.NormEq (Γ.map (Option.map Ty.norm)) := by
  simp only [Ctx.NormEq,List.map_map,Function.comp_def,Option.map_map,Ty.norm_idem]

theorem HandlerGeneral.capture_normal {P B Ψ R Γ Φ cap} (hc : CaptureOk P B Ψ R Γ Φ cap) :
    CaptureOk P B Ψ R (Γ.map (Option.map Ty.norm)) Φ cap := by
  have hn := HandlerGeneral.norm_context_eq Γ
  have hd := hn.declaration (P := P) (B := B) (C := [])
  cases hc with
  | mk hw hl hv hs hf hg hi hfacts hcvs hcdc hctv =>
    refine .mk ?_ (by simpa only [List.length_map] using hl) ?_ ?_ ?_ hg ?_ ?_ hcvs hcdc hctv
    · intro i a ha
      obtain ⟨b,hb,rfl⟩ := norm_context_lookup ha
      have h := hw i b hb
      simp only [List.length_map]
      cases b with
      | cont => exact ⟨Ty.wf_norm h.1,Ty.wf_norm h.2⟩
      | _ => exact (Ty.wf_norm h).capture
    · intro i a ha
      obtain ⟨b,hb,rfl⟩ := norm_context_lookup ha
      exact hv i b hb
    · intro i a ha
      obtain ⟨b,hb,rfl⟩ := norm_context_lookup ha
      obtain ⟨hs,hd'⟩ := hs i b hb
      cases b with
      | cont => exact ⟨⟨(Ty.sorted_norm hs.1).sortMap hn.sortMap,(Ty.sorted_norm hs.2).sortMap hn.sortMap⟩,
          ⟨hd'.1.norm.context hd,hd'.2.norm.context hd⟩⟩
      | _ => exact ⟨((Ty.sorted_norm hs).sortMap hn.sortMap).capture,(hd'.norm.context hd).capture⟩
    · intro p hp
      obtain ⟨hw,hs,hd'⟩ := hf p hp
      have hh := (Pred.WellFormed.mk hw hs hd').map hn.sortMap.values hn.sortMap.references hd
      simpa only [renEnv_values,id_eq,predBind_id] using And.intro hh.wf (And.intro hh.sorted hh.declared)
    · intro i a ha
      obtain ⟨b,hb,rfl⟩ := norm_context_lookup ha
      cases hi i b hb with
      | ordinary ho ht =>
        exact .ordinary ((Ty.ordinary_norm _).mpr ho) (by rw [substTyValues_norm_source]; exact ht)
      | hidden ho hn =>
        have hwb : b.WF 0 0 Γ.length := by
          cases b <;> first | exact hw i _ hb | exact False.elim (hn _ _ _ rfl)
        exact False.elim (ho (Ty.WF.ordinary_of_not_cont hwb hn))
      | contLoc he hs hw hv hl hr =>
        subst b
        exact .contLoc rfl (by rw [substTyValues_norm_source]; exact hs)
          (by rw [substTyValues_norm_source]; exact hw) hv hl hr
      | contVar he hv hj =>
        obtain ⟨_,_,_,hj,_⟩ := hj
        simp at hj
    · intro p hp
      rw [←hn.facts] at hp
      exact hfacts p hp

private theorem type_env_up {ts : List Ty} (ht : ∀ t ∈ ts, t.WF 0 0 0) :
    (typeEnvAt 0 ts []).up = typeEnvAt 0 ts [] := by
  rw [typeEnvAt_up,map_typeImages_shiftV_closed ht]
  rfl

theorem HandlerGeneral.signature_inst (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    {ts : List Ty} (ht : ∀ t ∈ ts, t.WF 0 0 0) :
    Tel.bind (typeEnvAt 0 ts []) (signatureTel ns ps r e) =
      signatureTel ns (ps.map (Ty.substAt 0 ts [])) (r.substAt 0 ts []) (Eff.substAt 0 ts [] e) := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih =>
    cases ps with
    | nil => rfl
    | cons a ps =>
      simp only [signatureTel,Tel.bind_param,type_env_up ht,List.map_cons,ih]
      rfl

theorem HandlerGeneral.signature_inputs (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    (hn : ns.length = ps.length) : (signatureTel ns ps r e).inputs = ps := by
  induction ns generalizing ps with
  | nil => cases ps <;> simp_all [signatureTel,Tel.inputs]
  | cons n ns ih =>
    cases ps with
    | nil => simp at hn
    | cons a ps => simp only [signatureTel,Tel.inputs,ih _ (Nat.succ.inj hn)]

private theorem signature_result (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    (signatureTel ns ps r e).result = r := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih => cases ps <;> simp_all [signatureTel,Tel.result]

private theorem tel_extend_eq (t : Tel) (Γ : Ctx) : telExtend Γ t = t.context Γ := by
  cases t with
  | done => rfl
  | param n a t => exact tel_extend_eq t _
termination_by structural t

private theorem tel_lift_eq (t : Tel) (Φ : List Pred) : telLift Φ t = liftMany t.arity Φ := by
  cases t with
  | done => rfl
  | param n a t =>
    simp only [telLift,tel_lift_eq t,Tel.arity,Tel.names,List.length_cons]
    simpa only [liftMany_one,Tel.arity,Nat.add_comm 1] using (liftMany_add 1 t.arity Φ)
termination_by structural t

theorem HandlerGeneral.clause_selected {P B Ψ Q Γ Φ R eb cs t ec b c}
    (hcs : HasTypeClausesQ P B Ψ Q [] Γ Φ R eb cs t ec [])
    (hc : findClause cs (.prim b) = some c) :
    ∃ (sg : OpSig) (body : Comp), c = .mk (.prim b) sg.params.length sg.tparams.length body ∧
      ClauseSig P B eb (.prim b) sg ∧ NamesWF sg.names sg.params ∧ sg.WF ∧
      HasTypeCQ P B (hideBuilders Ψ) Q sg.tparams (sg.context Γ t ec)
        (liftMany (sg.params.length+1) Φ)
        (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)) body
        ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0)
        ((shiftRowsTypes sg.tparams.length 0 ec).shiftV (sg.params.length+1) 0) [] := by
  match hcs with
  | .nil => cases hc
  | .cons (o := o') (n := n) (k := k) (body := body) (sg := sg) hs hnames hn hk hw hb ht =>
    simp only [findClause,List.find?_cons] at hc
    by_cases he : o' = .prim b
    · subst o'
      simp only [Clause.op,beq_self_eq_true,Option.some.injEq] at hc
      subst c
      subst n k
      exact ⟨sg,body,rfl,hs,hnames,hw,by simpa only [List.append_nil] using hb⟩
    · have hne : (Clause.op (.mk o' n k body) == .prim b) = false := by simp [Clause.op,he]
      simp only [hne] at hc
      exact HandlerGeneral.clause_selected ht hc
  | .consRanges _ _ _ _ _ _ _ ht =>
    simp only [findClause,List.find?_cons,Clause.op,reduceCtorEq,beq_iff_eq,
      Bool.false_eq_true,↓reduceIte] at hc
    exact HandlerGeneral.clause_selected ht hc
termination_by structural cs

private theorem op_context_inst {P B C ts} (hi : TypeSubstInput P B C [] ts [])
    (sg : OpSig) (Γ : Ctx) (t : Ty) (e : Eff) (hn : ts.length = sg.tparams.length) :
    (sg.context Γ t e).bindTypes (typeEnvAt 0 ts []) =
      (Ctx.extendMany (Γ.map (Option.map Ty.norm)) (sg.params.map (Ty.substAt 0 ts []))).extend
        (.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0)
          (e.norm.shiftV sg.params.length 0)) := by
  simp only [OpSig.context,Ctx.bindTypes_extend hi,Ctx.bindTypes_extendMany hi,←hn,
    HandlerGeneral.shifted_context_cancel]
  congr 1
  simp only [OpSig.continuation,←hn]
  change Ty.cont (sg.ret.substAt 0 ts [])
    (((shiftTypes ts.length 0 t).shiftV sg.params.length 0).substAt 0 ts [])
    (Eff.substAt 0 ts [] ((shiftRowsTypes ts.length 0 e).shiftV sg.params.length 0)) = _
  rw [substAt_shiftV_closed hi.typeWF hi.rowWF,eff_substAt_shiftV_closed hi.typeWF hi.rowWF,
    HandlerGeneral.shifted_type_cancel,shifted_eff_cancel]

theorem HandlerGeneral.op_result_inst {P B C ts} (hi : TypeSubstInput P B C [] ts [])
    (a : Ty) (n : Nat) :
    ((shiftTypes ts.length 0 a).shiftV n 0).substAt 0 ts [] = a.norm.shiftV n 0 := by
  rw [substAt_shiftV_closed hi.typeWF hi.rowWF,HandlerGeneral.shifted_type_cancel]

theorem HandlerGeneral.op_effect_inst {P B C ts} (hi : TypeSubstInput P B C [] ts [])
    (e : Eff) (n : Nat) :
    Eff.substAt 0 ts [] ((shiftRowsTypes ts.length 0 e).shiftV n 0) = e.norm.shiftV n 0 := by
  rw [eff_substAt_shiftV_closed hi.typeWF hi.rowWF,shifted_eff_cancel]

private theorem annotation_many {P C Γ a} (ha : Ty.Annotation P C Γ a) (ps : List Ty) :
    Ty.Annotation P C (Γ.extendMany ps) (a.shiftV ps.length 0) := by
  induction ps generalizing Γ a with
  | nil => simpa only [Ctx.extendMany,List.length_nil,Ty.shiftV_zero] using ha
  | cons x ps ih =>
    have hh := ih ((ShiftMap.outerValue Γ (some (x.shiftV 1 0))).annotation ha)
    simpa only [Ctx.extendMany,Ctx.extend,List.length_cons,Ty.shiftV_add,Nat.add_comm 1] using hh

private theorem declared_many {P C Γ} {a : Ty} (ha : a.Declared P C Γ) (ps : List Ty) :
    (a.shiftV ps.length 0).Declared P C (Γ.extendMany ps) := by
  induction ps generalizing Γ a with
  | nil => simpa only [Ctx.extendMany,List.length_nil,Ty.shiftV_zero] using ha
  | cons x ps ih =>
    have hh := ih ((ShiftMap.outerValue Γ (some (x.shiftV 1 0))).declared ha)
    simpa only [Ctx.extendMany,Ctx.extend,List.length_cons,Ty.shiftV_add,Nat.add_comm 1] using hh

private theorem extend_many_append (Γ : Ctx) (ps qs : List Ty) :
    Γ.extendMany (ps ++ qs) = (Γ.extendMany ps).extendMany qs := by
  induction ps generalizing Γ with
  | nil => rfl
  | cons x ps ih => exact ih _

theorem HandlerGeneral.operation_capture {P B Ψ Ψ' R Γ Φ Rs cap ts t ec tb ecb body l r f ws} {sg : OpSig} {srcEff : Eff}
    (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hp : (hideBuilders Ψ).Extends Ψ')
    (hcap : CaptureOk P B (hideBuilders Ψ) R Γ Φ cap)
    (inp : TypeSubstInput P B sg.tparams [] ts [])
    (hinst : Ty.Annotation P [] [] (.dependentFn (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts [])))
    (hargs : HasTypeTelArgsQ P B Ψ' Qempty [] [] [] ws (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts []) r f)
    (hg : ∀ w ∈ ws, w.Ground)
    (hb : HasTypeCQ P B Ψ' Qempty []
      (sg.context Γ t ec |>.bindTypes (typeEnvAt 0 ts []))
      (liftMany (sg.params.length+1) Φ)
      ((Rs.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)).map (Ty.substAt 0 ts []))
      body (((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0).substAt 0 ts [])
      (Eff.substAt 0 ts [] ((shiftRowsTypes sg.tparams.length 0 ec).shiftV (sg.params.length+1) 0)) [])
    (hn : sg.names.length = sg.params.length)
    (hR : cap.closeR Rs = R) (ht : cap.closeTy t = tb) (he : cap.closeEff ec = ecb)
    (ha : Ty.Annotation P [] [] (.dependentFn (.done tb ecb)))
    (has : Ty.Annotation P [] Γ t) (hrs : ∀ a, Rs = some a → a.Declared P [] Γ)
    (hl : Ψ' l = some (.cont r tb ecb R))
    (hrw : ∀ a, R = some a → a.WF 0 0 0) :
    ClosureTy P B Ψ' [] R (.mk (cap.extendMany (ws ++ [.loc l])) body) tb ecb := by
  have hc0 := HandlerGeneral.capture_normal (hcap.store hB.values hw.hide hp.preservesNormals)
  have htel : Ty.Annotation P [] (Γ.map (Option.map Ty.norm)) (.dependentFn (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts [])) :=
    hinst.closed_context
  have hargscap : HasTypeTelArgsQ P B Ψ' Qempty [] [] [] ws
      (cap.closeTel (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts [])) r f := by
    rw [Capture.closeTel,Tel.bind_values_of_wf_zero hinst.wf]
    simpa only [instantiatedTel,Tel.bind,Tel.norm_idem] using hargs
  obtain ⟨hc1,hlen⟩ := capture_tel _ hc0 htel hargscap hg
  have hre := result_tel hargscap hlen
  have htelEq := HandlerGeneral.signature_inst sg.names sg.params sg.ret srcEff inp.typeWF
  change instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts [] = _ at htelEq
  have hin : (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts []).inputs = sg.params.map (Ty.substAt 0 ts []) := by
    rw [htelEq,HandlerGeneral.signature_inputs _ _ _ _ (by simpa only [List.length_map] using hn)]
  have hret : (instantiatedTel (signatureTel sg.names sg.params sg.ret srcEff) ts []).result = sg.ret.substAt 0 ts [] := by
    rw [htelEq,signature_result]
  have hlen' : ws.length = sg.params.length := by
    rw [←Tel.inputs_length,hin,List.length_map] at hlen
    exact hlen
  rw [tel_extend_eq,Tel.context_eq_extendMany,hin,tel_lift_eq,←hlen,hlen'] at hc1
  have htNorm : Ty.Annotation P [] (Γ.map (Option.map Ty.norm)) t.norm :=
    (HandlerGeneral.norm_context_eq Γ).annotation (B := B) has.norm
  have hresult := Tel.annotation_result htel
  rw [Tel.context_eq_extendMany,hin,hret] at hresult
  have hshift := annotation_many htNorm (sg.params.map (Ty.substAt 0 ts []))
  simp only [List.length_map] at hshift
  have hcont : (Ty.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0)
      (ec.norm.shiftV sg.params.length 0)).CaptureWF 0 0 _ := ⟨hresult.wf,hshift.wf⟩
  have hcontS : (Ty.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0)
      (ec.norm.shiftV sg.params.length 0)).CaptureSorted _ := ⟨hresult.sorted,hshift.sorted⟩
  have hcontD : (Ty.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0)
      (ec.norm.shiftV sg.params.length 0)).CaptureDeclared P [] _ := ⟨hresult.declared,hshift.declared⟩
  have hcontEq : (cap.extendMany ws).closeTy (.cont (sg.ret.substAt 0 ts [])
      (t.norm.shiftV sg.params.length 0) (ec.norm.shiftV sg.params.length 0)) = .cont r tb ecb := by
    change Ty.cont ((cap.extendMany ws).closeTy (sg.ret.substAt 0 ts []))
      ((cap.extendMany ws).closeTy (t.norm.shiftV sg.params.length 0))
      ((cap.extendMany ws).closeEff (ec.norm.shiftV sg.params.length 0)) = _
    rw [←hret,←hre.1,←hlen',Capture.closeTy_shift_many,Capture.closeEff_shift_many]
    simp only [Capture.closeTy,Capture.closeEff,substTyValues_norm_source,substEffValues_norm_source] at ht he ⊢
    rw [ht,he]
  have hc2 := hc1.extendCont hcont hcontS hcontD hcontEq (by
      rw [hcontEq]
      exact ⟨hargs.resultAnnotation.wf,ha.wf.1,ha.wf.2⟩) hl hrw
  have hc2' : CaptureOk P B Ψ' R
      ((Ctx.extendMany (Γ.map (Option.map Ty.norm)) (sg.params.map (Ty.substAt 0 ts []))).extend
        (.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0) (ec.norm.shiftV sg.params.length 0))) (liftMany (sg.params.length+1) Φ)
      (cap.extendMany (ws ++ [.loc l])) := by
    simpa only [Capture.extendMany,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ←liftMany_one,liftMany_add,Nat.add_comm 1] using hc2
  have hh := op_context_inst inp sg Γ t ec inp.typeCount
  change (sg.context Γ t ec).bindTypes _ = _ at hh
  rw [hh] at hb
  have hnTy : sg.tparams.length = ts.length := inp.typeCount.symm
  simp only [hnTy,HandlerGeneral.op_result_inst inp,HandlerGeneral.op_effect_inst inp,Option.map_map,Function.comp_def] at hb
  have hty : (cap.extendMany (ws ++ [.loc l])).closeTy (t.norm.shiftV (sg.params.length+1) 0) = tb := by
    rw [←show (ws ++ [Val.loc l]).length = sg.params.length+1 by simp [hlen'],Capture.closeTy_shift_many]
    simpa only [Capture.closeTy,substTyValues_norm_source] using ht
  have hef : (cap.extendMany (ws ++ [.loc l])).closeEff (ec.norm.shiftV (sg.params.length+1) 0) = ecb := by
    rw [←show (ws ++ [Val.loc l]).length = sg.params.length+1 by simp [hlen'],Capture.closeEff_shift_many]
    simpa only [Capture.closeEff,substEffValues_norm_source] using he
  have hRs : (cap.extendMany (ws ++ [.loc l])).closeR (Rs.map (fun r => r.norm.shiftV (sg.params.length+1) 0)) = R := by
    cases Rs with
    | none => exact hR
    | some r =>
      change some ((cap.extendMany _).closeTy _) = _
      rw [←show (ws ++ [Val.loc l]).length = sg.params.length+1 by simp [hlen'],Capture.closeTy_shift_many]
      simpa only [Capture.closeR,Capture.closeTy,Option.map_some,substTyValues_norm_source] using hR
  have hrd : ∀ r, (Rs.map (fun r => r.norm.shiftV (sg.params.length+1) 0)) = some r →
      r.Declared P []
        ((Ctx.extendMany (Γ.map (Option.map Ty.norm)) (sg.params.map (Ty.substAt 0 ts []))).extend
          (.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0) (ec.norm.shiftV sg.params.length 0))) := by
    intro r hr
    obtain ⟨rr,hrr,rfl⟩ := Option.map_eq_some_iff.mp hr
    have hd := (HandlerGeneral.norm_context_eq Γ).declaration (P := P) (B := B) (C := [])
    have hd0 := (hrs rr hrr).norm.context hd
    have hds := declared_many hd0
      ((sg.params.map (Ty.substAt 0 ts [])) ++
        [.cont (sg.ret.substAt 0 ts []) (t.norm.shiftV sg.params.length 0) (ec.norm.shiftV sg.params.length 0)])
    simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.add_zero,
      extend_many_append,Ctx.extendMany] using hds
  have hcl := ClosureTy.capture_resolved_closed hc2' hb (CaptureLocals.empty _ _ LocalRef.bound)
    (by rw [hty,hef]; exact ha) hRs hrd
  rw [hty,hef,hb.resolve_id LocalRef.bound (LocalsFixed.empty _)] at hcl
  exact hcl
theorem HandlerGeneral.clauses_no_fail {P B Ψ Q C Γ Φ R eb cs t ec L}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ec L) : handles cs .fail = false := by
  match h with
  | .nil => rfl
  | .cons hsig _ _ _ _ _ hcs =>
    have hn := hsig.ne_fail
    have ih := HandlerGeneral.clauses_no_fail hcs
    simp only [handles,List.any_cons,Clause.op,Bool.or_eq_false_iff] at ih ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hn (beq_iff_eq.mp hb)),ih⟩
  | .consRanges _ _ _ _ _ _ _ hcs =>
    simpa [handles,Clause.op] using HandlerGeneral.clauses_no_fail hcs
termination_by structural h

end
end Benitoite.Release.Refinement
