import Benitoite.Release.Refinement.HandlerGeneralSteps

/-! # handler の状態の葉: 利用者の操作と再開

網羅と失敗の無さ、節の閉じ方と範囲、利用者の操作の状態、戻りの契約を閉じる補題と再開の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

theorem HandlerGeneral.covers_state {outer inner : Eff} (h : Eff.Covers [] [] outer inner)
    (hm : inner.mem (.name stateEff (.fixed .top))) : outer.mem (.name stateEff (.fixed .top)) := by
  obtain ⟨a,ha,hcov⟩ := h.1 _ hm
  obtain ⟨ix,rfl⟩ := hcov.name_right
  cases ix with
  | rvar i => cases hcov
  | fixed r =>
    have hr : r = .top := (RangeExpr.covers_top_iff _).mp hcov.2
    rwa [hr] at ha

theorem HandlerGeneral.handle_no_failure {P B σ Ψ R e frames a b Eb Re cap cs k1 k2} {o : OpRef}
    (h : ContTy P B σ Ψ R e frames a b Eb Re)
    (he : frames = k1 ++ .handleF cap cs :: k2) (hne : o ≠ .fail) (hopen : handles cs o = true) :
    handles cs .fail = false := by
  induction h generalizing k1 with
  | K_Empty _ _ => cases k1 <;> simp at he
  | K_Sub _ _ _ _ ih => exact ih he
  | K_Handle ht hc hb hcap hcs hR hty hec heb ha has hr had ih =>
    cases k1 with
    | nil => cases he; exact HandlerGeneral.clauses_no_fail hcs
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Handle_Fail ht hc hn hcap hcs hR hty hec hE hr hcov ha had ih =>
    cases k1 with
    | nil => cases he; cases hcs; simp [handles,Clause.op,Ne.symm hne] at hopen
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Let _ _ _ _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Mark _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Update _ _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Release _ _ _ _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Drop _ _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2

theorem HandlerGeneral.clause_closed {cs : List Clause} {op ar nty body nt nv nr nrange}
    (h : Clause.ClosedList nt nv cs nr) (hc : Clause.mk op ar nty body nrange ∈ cs) :
    body.ClosedAt (nt+nty) (nv+ar+1) (nr+nrange) := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    cases d with
    | mk op' ar' nty' body' nrange' =>
      rcases List.mem_cons.mp hc with he | hc
      · cases he; exact h.1
      · exact ih h.2 hc
    | fail e body' =>
      rcases List.mem_cons.mp hc with he | hc
      · cases he
      · exact ih h.2.2 hc

theorem HandlerGeneral.clause_rangesScoped {cs : List Clause} {op ar nty body nr nrange}
    (h : Clause.RangesScopedList nr cs) (hc : Clause.mk op ar nty body nrange ∈ cs) :
    body.RangesScoped (nr+nrange) := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    cases d with
    | mk op' ar' nty' body' nrange' =>
      rcases List.mem_cons.mp hc with he | hc
      · cases he; exact h.1
      · exact ih h.2 hc
    | fail e body' =>
      rcases List.mem_cons.mp hc with he | hc
      · cases he
      · exact ih h.2.2 hc

theorem HandlerGeneral.clause_adequate {cs : List Clause} {c : Clause} {σ}
    (h : adequateClauses σ cs) (hc : c ∈ cs) : c.body.Adequate σ := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    cases d <;> rcases List.mem_cons.mp hc with rfl | hc <;> first | exact h.1 | exact ih h.2 hc

theorem HandlerGeneral.tel_args_store {P B Ψ Ψ' vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Qempty [] [] [] vs t a e)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) (he : Ψ.Extends Ψ') :
    HasTypeTelArgsQ P B Ψ' Qempty [] [] [] vs t a e := by
  match h with
  | .done ha => exact .done ha
  | .param ha hv ht => exact .param ha (hv.store_extend hA hw he) (HandlerGeneral.tel_args_store ht hA hw he)
termination_by structural vs

/-- 実際の操作の全引数・型引数と、選択された節の同じ捕捉を保存する。 -/
theorem StateTyR.operation_all_ranges {P B σ Eb A q o ts rs ws k μ k1 cs k2 c l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.op o ts (List.map RangeIx.fixed rs)) ws)
    (hsp : SplitAt (.user o) k k1 hcap cs k2) (hc : findClause cs (.user o) = some c)
    (hf : μ l = none) :
    StateTyR P B σ Eb A (.run (.mk (hcap.extendMany (ws ++ [.loc l])) ((c.body.instR rs).substTy ts []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap cs])))) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hclosed,hkc,hμ,hranges⟩ := h
  have hviewRange := hranges.1.view
  rw [hv] at hviewRange
  have hframeRange : Frame.RangesClosed (.handleF hcap cs) :=
    hranges.2.1 _ (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have htailRange : k2.RangesClosed := by
    intro f hf
    apply hranges.2.1 f
    rw [hsp.1]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
  have hsavedRange : (k1 ++ [Frame.handleF hcap cs]).RangesClosed := by
    intro f hf
    apply hranges.2.1 f
    rw [hsp.1]
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ hf
    · cases List.mem_singleton.mp hf
      exact List.mem_append_right _ List.mem_cons_self
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  obtain ⟨callerTy,hcall⟩ := hcode.read_values (.op o ts (rs.map RangeIx.fixed)) List.mem_cons_self
  obtain ⟨od,rs',hd,hix,hfit,hi⟩ := hcall.op_signature_ranges
  have hrs : rs = rs' := by simpa only [closedRanges_fixed,Option.some.injEq] using congrArg closedRanges hix
  subst rs'
  obtain ⟨r,f,hargs,hle,hcov⟩ := hcode.operation_call_all_ranges hd
  have hnf := HandlerGeneral.handle_no_failure hk hsp.1 (by intro hh; cases hh) hsp.2.1
  obtain ⟨t,ec,eb,et,Rh,hks,hkt,hcove,hsub,hframe,_⟩ := hk.split_handle hsp.1 hnf
  obtain ⟨Γ,Φ,Rs,as,ecs,ebs,hcap',hcs,hR,ht,hec,heb,han,has,hRs⟩ := hframe
  obtain ⟨body,rfl,hn,hw,hbody⟩ := hcs.user_clause_selected_ranges hd hfit hc
  have hbody' := type_subst_op_body_ranges ⟨hP,hPB,hB,hs.wf⟩ hcall hd rfl (by
    rw [hideBuilders_idem] at hbody
    simpa only [List.append_nil] using hbody)
  have hra := hargs.resultAnnotation
  have hr := hkt.return_annotation rfl
  have hlocWF : LocTy.WF (.cont r t ec Rh) :=
    ⟨hra.wf,han.wf.1,han.wf.2.1,han.wf.2.2,fun r hr' => (hr r hr').wf⟩
  have hlocD : LocTy.Declared P (.cont r t ec Rh) :=
    ⟨hra.declared,han.declared.1,han.declared.2,fun r hr' => (hr r hr').declared⟩
  have hs' := hs.allocate_continuation hB.values hf hlocWF hra.sorted han.sorted.1 han.sorted.2 hlocD
    ⟨k1,hcap,cs,rfl⟩ ⟨R,e,.K_SubS hks hle⟩
  have hnone : Ψ l = none := by
    cases hh : Ψ l with
    | none => rfl
    | some x => exact False.elim (hs.domain l x hh hf)
  let Ψ' := Ψ.put l (.cont r t ec Rh)
  have hext : Ψ.Extends Ψ' := StoreTy.extends_put hnone
  have hhideExt : (hideBuilders Ψ).Extends Ψ' := fun i x hi => hext i x (StoreTy.hide_extends Ψ i x hi)
  have hbody'' := hbody'.store_extend hB.values hs.wf.hide hhideExt
  have hg : ∀ w ∈ ws, w.Ground := by
    intro w hw
    exact hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_of_mem _ hw)
  have hargs' := HandlerGeneral.tel_args_store hargs hB.values hs.wf hext
  have hclosure := HandlerGeneral.operation_capture (l := l)
    (sg := od.sigR rs)
    (srcEff := .mk (fun a => match a with | .name n (.fixed .top) => decide (n = od.eff) | _ => false) []) hB hs.wf hhideExt hcap'
    (hcall.op_body_input_ranges rfl rfl rfl hd)
    (Eq.mp (congrArg (fun tel => Ty.Annotation P [] [] (.dependentFn (instantiatedTel tel ts [])))
      (od.sigR_instTel_top rs)) hi.result)
    (Eq.mp (congrArg (fun tel => HasTypeTelArgsQ P B Ψ' Qempty [] [] [] ws (instantiatedTel tel ts []) r f)
      (od.sigR_instTel_top rs)) hargs') hg
    hbody'' (od.sigR_namesWF rs hn).1 hR ht hec han has hRs (by simp [Ψ',StoreTy.put]) (fun r hr' => (hr r hr').wf)
  have hsaved : (k1 ++ [Frame.handleF hcap cs]).Closed := by
    intro f hf'
    apply hkc f
    rw [hsp.1]
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact List.mem_append_left _ hf'
    · simp only [List.mem_singleton] at hf'; subst f
      exact List.mem_append_right _ List.mem_cons_self
  have hfcl : hcap.Closed ∧ Clause.ClosedList 0 hcap.values.length cs :=
    hkc (.handleF hcap cs) (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hfad : Frame.Adequate σ (.handleF hcap cs) := hk.adequate _
    (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hmem : Clause.mk (.user o) od.params.length od.tparams.length body od.rkinds.length ∈ cs :=
    List.mem_of_find?_eq_some hc
  have hbad := HandlerGeneral.clause_adequate hfad.2 hmem
  have inp := hcall.op_body_input_ranges rfl rfl rfl hd
  have hbodyClosed : (body.instR rs).ClosedAt od.tparams.length (hcap.values.length+od.params.length+1) :=
    (by
      have hbc := HandlerGeneral.clause_closed hfcl.2 hmem
      simp only [Nat.zero_add] at hbc
      exact hbc.instR hfit.1 hfit.2.2)
  have hbodyAdequate : (body.instR rs).Adequate σ := hbad.instR rs
  have hrun := Comp.ClosedAt.runtime_type_inst (c := 0) (es := []) (nr := 0)
    (nv := hcap.values.length+od.params.length+1)
    (by
      have hts : ts.length = od.tparams.length := by
        simpa only [TypeCtx.values,List.length_map] using inp.typeCount
      simpa only [Nat.zero_add,hts] using hbodyClosed) hbodyAdequate inp.typeWF inp.rowWF
    (fun t ht => (hcall.op_typeScope_ranges t ht).2)
  have hlen : ws.length = od.params.length := by
    have hl := hargs.length
    have htelEq := HandlerGeneral.signature_inst (od.sigR rs).names (od.sigR rs).params (od.sigR rs).ret
      (show Eff from .mk (fun a => match a with | .name n (.fixed .top) => decide (n = od.eff) | _ => false) []) inp.typeWF
    have htelEq0 := congrArg (fun t => Tel.bind (typeEnvAt 0 ts []) t) (od.sigR_instTel_top rs)
    have htelEq := htelEq0.trans htelEq
    change instantiatedTel (od.instTel rs) ts [] = _ at htelEq
    rw [htelEq,←Tel.inputs_length,HandlerGeneral.signature_inputs _ _ _ _ (by simpa only [List.length_map] using (od.sigR_namesWF rs hn).1),List.length_map,OpDecl.sigR_params_length] at hl
    exact hl
  obtain ⟨hqWide,hqSub⟩ := hclosure.widen_atoms hcove
  refine ⟨Ψ',Rh,t,b,et,_,hs',hqWide,hqSub,?_,?_,?_,?_,?_,?_⟩
  · exact .K_Drop (b' := r) (t' := t) (e' := ec) (R' := Rh)
      (by simp [Ψ',StoreTy.put]) (HandlerGeneral.covers_state hcove) (hkt.store hB.values hs.wf hext)
  · change (hcap.extendMany (ws ++ [.loc l])).Adequate σ ∧ _
    have ha := Closure.view_adequate had
    rw [hv] at ha
    have hwa : adequateVals σ (ws ++ [.loc l]) := by
      have hx : ∀ xs : List Val, adequateVals σ xs → adequateVals σ (xs ++ [.loc l]) := by
        intro xs
        induction xs with
        | nil => exact fun _ => ⟨trivial,trivial⟩
        | cons w xs ih => exact fun hh => ⟨hh.1,ih hh.2⟩
      exact hx ws ha.2
    exact ⟨Capture.Adequate.extendMany hfad.1 hwa,hrun.2⟩
  · change (hcap.extendMany (ws ++ [.loc l])).Closed ∧ _
    constructor
    · exact Capture.Closed.extendMany hfcl.1 (by
        intro w hw; rcases List.mem_append.mp hw with hw | hw
        · exact hg w hw
        · cases List.mem_singleton.mp hw; trivial)
    · simpa only [Capture.extendMany_values,List.length_append,List.length_reverse,List.length_map,
        List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add,hlen,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Comp.substTy,Clause.body] using hrun.1
  · intro f hf'
    rcases List.mem_cons.mp hf' with rfl | hf'
    · trivial
    · apply hkc f
      rw [hsp.1]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hf')
  · intro i cell hcell
    by_cases hil : i = l
    · subst i
      simp only [Store.set,↓reduceIte,Option.some.injEq] at hcell
      cases hcell
      exact hsaved
    · simp only [Store.set,hil,↓reduceIte] at hcell
      exact hμ i cell hcell
  · exact ⟨⟨hframeRange.1.extendMany_scope (hviewRange.2.append ⟨trivial,trivial⟩),
        Comp.RangesScoped.substTyAt (body.instR rs)
          ((by simpa only [Nat.zero_add] using HandlerGeneral.clause_rangesScoped hframeRange.2 hmem :
            body.RangesScoped od.rkinds.length).instR hfit.1)
          0 ts [] hi.typeRanges hi.rowRanges⟩,
      htailRange.cons trivial,hranges.2.2.set l hsavedRange⟩

/-- 結果型を固定した `StateTyR.operation_all_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.operation_all_ranges {P B σ Eb q o ts rs ws k μ k1 cs k2 c l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.op o ts (List.map RangeIx.fixed rs)) ws)
    (hsp : SplitAt (.user o) k k1 hcap cs k2) (hc : findClause cs (.user o) = some c)
    (hf : μ l = none) :
    StateTyE P B σ Eb (.run (.mk (hcap.extendMany (ws ++ [.loc l])) ((c.body.instR rs).substTy ts []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap cs])))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.operation_all_ranges hP hPB hB h hv hsp hc hf)

/-- 空の範囲列の E-Op は一般の保存の系である。 -/
theorem StateTyE.operation_all {P B σ Eb q o ts ws k μ k1 cs k2 c l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.op o ts) ws)
    (hsp : SplitAt (.user o) k k1 hcap cs k2) (hc : findClause cs (.user o) = some c)
    (hf : μ l = none) :
    StateTyE P B σ Eb (.run (.mk (hcap.extendMany (ws ++ [.loc l])) (c.body.substTy ts []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap cs])))) := by
  simpa only [Comp.instR_nil] using h.operation_all_ranges (rs := []) hP hPB hB hv hsp hc hf

private theorem close_return_contract {Ψ : StoreTy} {cap : Capture} {Rs R Rs' : Option Ty} {l x t e}
    (hw : Ψ.WF) (hp : Ψ l = some (.cont x t e Rs'))
    (hR : cap.closeR Rs = R) (he : Rs'.map Ty.norm = Rs.map Ty.norm) :
    Rs'.map Ty.norm = R.map Ty.norm := by
  have hh : (Rs'.map Ty.norm).map cap.closeTy = Rs'.map Ty.norm := by
    cases Rs' with
    | none => rfl
    | some r =>
      have hr := (hw l _ hp).2.2.2.2 r rfl
      simp only [Option.map_some]
      rw [Capture.closeTy,Ty.subst_values_of_wf_zero (Ty.wf_norm hr),Ty.norm_idem]
  have hsrc : (Rs.map Ty.norm).map cap.closeTy = cap.closeR Rs := by
    simp only [Option.map_map,Function.comp_def,Capture.closeR,Capture.closeTy,substTyValues_norm_source]
  rw [he,hsrc,hR] at hh
  rw [hh]
  simpa only [Option.map_map,Function.comp_def,Ty.norm_idem] using he

private theorem close_resume_aux {P B Ψ Q C Γ Φ Rs m a e L cap R kv v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ Rs m a e L)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hranges : cap.RangesClosed) (hr : cap.closeR Rs = R)
    (hQ : Q = Qempty) (hC : C = []) (hm : m = .resume kv v) :
    HasTypeCQ P B Ψ Qempty [] [] [] R (.resume (closeVal cap kv) (closeVal cap v))
      (cap.closeTy a) (cap.closeEff e) [] := by
  match h with
  | .C_Resume hi hv hdt =>
    subst Q C
    cases hm
    have hv' := close_value_typed (hranges := hranges) hP hPB hB hw hs hd hc hv
    have hdt' := hdt.bind_values hc.substOk.declaration
    have hh := hc.substOk _ _ hi
    cases hh with
    | ordinary ho _ => exact False.elim (ho _ _ _ rfl)
    | hidden _ hn => exact False.elim (hn _ _ _ rfl)
    | contVar _ _ hx => obtain ⟨_,_,_,hx,_⟩ := hx; cases hx
    | contLoc _ heq _ he hl _ =>
      change Ty.cont (cap.closeTy _) (cap.closeTy _) (cap.closeEff _) = _ at heq
      obtain ⟨hb,ht,hef⟩ := Ty.cont.inj heq
      simp only [closeVal,he]
      rw [hb] at hv'
      rw [←ht,←hef] at hl
      exact .C_ResumeL hl hv' hdt'
  | .C_ResumeNorm hi hv hdt =>
    subst Q C
    cases hm
    have hv' := close_value_typed (hranges := hranges) hP hPB hB hw hs hd hc hv
    have hdt' := hdt.bind_values hc.substOk.declaration
    change Ty.Declared P [] [] (substTyValues cap.env _) at hdt'
    simp only [Capture.closeTy,substTyValues_norm_source] at hv' hdt' ⊢
    simp only [Capture.closeEff,substEffValues_norm_source]
    have hh := hc.substOk _ _ hi
    cases hh with
    | ordinary ho _ => exact False.elim (ho _ _ _ rfl)
    | hidden _ hn => exact False.elim (hn _ _ _ rfl)
    | contVar _ _ hx => obtain ⟨_,_,_,hx,_⟩ := hx; cases hx
    | contLoc _ heq _ he hl _ =>
      change Ty.cont (cap.closeTy _) (cap.closeTy _) (cap.closeEff _) = _ at heq
      obtain ⟨hb,ht,hef⟩ := Ty.cont.inj heq
      simp only [closeVal,he]
      change HasTypeVQ P B Ψ Qempty [] [] [] (closeVal cap _) (cap.closeTy _) at hv'
      rw [hb] at hv'
      rw [←ht,←hef] at hl
      exact .C_ResumeL hl hv' hdt'
  | .C_ResumeL hl hv hdt =>
    subst Q C
    cases hm
    have hv' := close_value_typed (hranges := hranges) hP hPB hB hw hs hd hc hv
    have hh := hw _ _ hl
    have heR := close_return_contract hw hl hr (Eq.refl _)
    simp only [Capture.closeTy,Capture.closeEff,Ty.subst_values_of_wf_zero hh.1,
      Ty.subst_values_of_wf_zero hh.2.1,Eff.subst_values_of_wf_zero hh.2.2.1 hh.2.2.2.1] at hv' ⊢
    have hn := hh.2.2.2.1
    change Eff.norm _ = _ at hn
    simpa only [closeVal,hn] using
      (HasTypeCQ.C_ResumeLNorm (Δ := []) hl heR hv' (hd _ _ hl).2.1.norm)
  | .C_ResumeLNorm hl he hv hdt =>
    subst Q C
    cases hm
    have hv' := close_value_typed (hranges := hranges) hP hPB hB hw hs hd hc hv
    have hh := hw _ _ hl
    have heR := close_return_contract hw hl hr he
    simp only [Capture.closeTy,Capture.closeEff,substTyValues_norm_source,substEffValues_norm_source,
      Ty.subst_values_of_wf_zero hh.1,Ty.subst_values_of_wf_zero hh.2.1,
      Eff.subst_values_of_wf_zero hh.2.2.1 hh.2.2.2.1] at hv' ⊢
    have hn := hh.2.2.2.1
    change Eff.norm _ = _ at hn
    simpa only [closeVal,hn] using
      (HasTypeCQ.C_ResumeLNorm (Δ := []) hl heR hv' (hd _ _ hl).2.1.norm)
  | .C_Sub hb hl he hwf hsort hdecl hvs hsub =>
    have hh := close_resume_aux (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    subst Q C
    have ht := hc.substOk.annotation (Ty.Annotation.mk hwf hsort hdecl)
    exact .C_SubS hh (hc.closeLe hB.values (.intro hl hvs hsub))
      (he.bind (valEnv cap.env)) ht.wf ht.sorted ht.declared
  | .C_Normal hb =>
    have hh := close_resume_aux (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    simpa only [Capture.closeTy,substTyValues_norm_source] using hh
  | .C_Eff hb he =>
    have hh := close_resume_aux (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    subst Q C
    exact .C_Eff hh (he.bind (valEnv cap.env))
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases hm
termination_by structural h
private theorem resume_resolve {P B Ψ Q C Γ Φ R code a e L kv v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code a e L) (he : code = .resume kv v) (ρ) :
    code.resolveLocals ρ = code := by
  match h with
  | .C_Resume _ hv _ | .C_ResumeL _ hv _ | .C_ResumeNorm _ hv _ | .C_ResumeLNorm _ _ hv _ =>
    cases he; simp only [Comp.resolveLocals,Val.resolveLocals,hv.resolve_id]
  | .C_Normal hh | .C_Sub hh .. | .C_Eff hh _ => exact resume_resolve hh he ρ
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases he
termination_by structural h

private theorem resume_inv {P B Ψ Q C Γ Φ R code a e L l v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code a e L) (he : code = .resume (.loc l) v) :
    ∃ x t ec r, Ψ l = some (.cont x t ec r) ∧ r.map Ty.norm = R.map Ty.norm ∧
      HasTypeVQ P B Ψ Q C Γ Φ v x.norm ∧ Ty.ScopedLe P B C Γ Φ t.norm a ∧ Eff.Covers Γ Φ e ec := by
  match h with
  | .C_ResumeL hl hv hd => cases he; exact ⟨_,_,_,_,hl,rfl,hv.V_Normal,.ofLe (.convert (Ty.norm_idem _)),.refl _ _ _⟩
  | .C_ResumeLNorm hl hr hv hd => cases he; exact ⟨_,_,_,_,hl,hr,hv,.ofLe .refl,Eff.covers_norm_left.mpr (.refl _ _ _)⟩
  | .C_Sub hh hl hc _ _ _ hvs hsub =>
    obtain ⟨x,t,ec,r,hp,hr,hv,hle,hcov⟩ := resume_inv hh he
    exact ⟨x,t,ec,r,hp,hr,hv,hle.trans (.intro hl hvs hsub),hc.trans hcov⟩
  | .C_Normal hh =>
    obtain ⟨x,t,ec,r,hp,hr,hv,hle,hcov⟩ := resume_inv hh he
    exact ⟨x,t,ec,r,hp,hr,hv,hle.trans_le (.convert (Ty.norm_idem _).symm),hcov⟩
  | .C_Eff hh hc =>
    obtain ⟨x,t,ec,r,hp,hr,hv,hle,hcov⟩ := resume_inv hh he
    exact ⟨x,t,ec,r,hp,hr,hv,hle,hc.trans hcov⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases he
termination_by structural h

theorem HandlerGeneral.closed_set {μ : Store} {l c} (h : μ.Closed) (hc : c.Closed) :
    (μ.set l c).Closed := by
  intro i x hx
  by_cases hi : i = l
  · subst i; simp only [Store.set,↓reduceIte,Option.some.injEq] at hx; subst x; exact hc
  · simp only [Store.set,hi,↓reduceIte] at hx; exact h i x hx

private theorem resume_view_typed {P B Ψ R q a e l v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hq : ClosureTy P B Ψ [] R q a e) (hranges : q.RangesClosed) (hv : q.view = .resume (.loc l) v) :
    HasTypeCQ P B Ψ Qempty [] [] [] R (.resume (.loc l) v) a e [] := by
  obtain ⟨cap,Γ,Φ,Rs,m,as,es,L,ρ,rfl,hc,hb,_,hr,rfl,rfl,_⟩ := hq.open_zero
  cases m
  case resume kv v0 =>
    have hh := close_resume_aux (hranges := hranges.capture) hb hP hPB hB hw hs hd hc hr rfl rfl rfl
    rw [resume_resolve hb rfl ρ] at hv
    change Comp.resume (closeVal cap kv) (closeVal cap v0) = _ at hv
    obtain ⟨hkv,hvv⟩ := Comp.resume.inj hv
    rw [hkv,hvv] at hh
    exact hh
  case checkAt _ _ _ bs _ _ _ =>
    cases bs <;> (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
  all_goals (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)

/-- 保存継続の任意の入力値を再開し、同じ場所型のまま used へ更新する。 -/
theorem StateTyR.resume_all {P B σ Eb A q l v k μ saved}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .resume (.loc l) v)
    (hl : μ l = some (.cont saved)) :
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) (saved ++ k) (μ.set l .used)) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨x,t,ec,r,hp,hr,hv',hle,hcov⟩ := resume_inv
    (resume_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv) rfl
  have hrraw := resume_raw_return hs hp hl hr hq.return_normal
  subst r
  obtain ⟨x',t',ec',r',hp',hend,R0,e0,hks⟩ := hs.cell l _ hl
  cases Option.some.inj (hp'.symm.trans hp)
  have ht := hks.resume_append hend (.le_trans (.convert (Ty.norm_idem _).symm) hle) hk
    (he.covers.trans hcov)
  have hxa : Ty.Annotation P [] [] x.norm :=
    ⟨Ty.wf_norm (hs.wf l _ hp).1,Ty.sorted_norm (hs.sorted l _ hp).1,(hs.declared l _ hp).1.norm⟩
  have ht' := ContTy.K_Sub₀ ht (Ty.LeQ.convert (Ty.norm_idem x))
  obtain ⟨R'',hRn,ht''⟩ := ht'.normal_return_tail rfl x.norm hxa (Ty.norm_idem _) (.ofLe .refl)
  have hra := ContTy.return_annotation ht'' rfl
  have hq' := ClosureTy.pure (.C_Return (R := R'') hv') hxa.done_empty
    (fun r hh => ⟨(hra r hh).wf,(hra r hh).declared⟩) (Ty.norm_idem _) hRn
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg : v.Ground := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨Ψ,R'',x.norm,b,e0,Eff.empty,hs.use_continuation hp,hq',HandlerGeneral.empty_sub e0,ht'',
    ⟨trivial,hva.2⟩,⟨trivial,hvg⟩,
    (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact hμ l _ hl f hf
      · exact hkc f hf),HandlerGeneral.closed_set hμ trivial,
    ⟨Closure.pure_rangesClosed (by
        have hvScope := hranges.1.view
        rw [hv] at hvScope
        exact hvScope.2),
      (hranges.2.2 l _ hl).append hranges.2.1,
      hranges.2.2.set l trivial⟩⟩

end
end Benitoite.Release.Refinement
