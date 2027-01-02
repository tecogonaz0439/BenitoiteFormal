import Benitoite.Release.Refinement.HandlerGeneralTargets

/-! # handler の状態の葉: 組み込みの操作と捨て

組み込みの効果の操作、戻りと escape の行き先、使った値と解放の捨ての補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

private theorem primitive_inst_member {s : PrimSig} {l : EffName} {rs : List RangeExpr}
    (hshape : (s.rkinds = [] ∧ s.eff = Eff.single l) ∨
      ∃ k, s.rkinds = [k] ∧ s.eff = .mk (fun a => decide (a = .name l (.rvar 0))) [])
    (hn : rs.length = s.rkinds.length) :
    ∃ rr, (Eff.instR rs s.eff).mem (.name l (.fixed rr)) ∧
      (∀ S, RangeIx.Covers (.fixed S) (.fixed rr) → ∀ r ∈ rs, S.Covers r) := by
  rcases hshape with ⟨hr,he⟩ | ⟨k,hr,he⟩
  · have hrs : rs = [] := List.length_eq_zero_iff.mp (by simpa only [hr,List.length_nil] using hn)
    subst rs
    refine ⟨.top,?_,?_⟩
    · rw [he]
      exact HandlerGeneral.inst_effect_mem [] (e := Eff.single l) (l := l) (ix := .fixed .top)
        (by simp [Eff.single,Eff.mem,Eff.test,Eff.atoms])
    · intro S _ r hr; cases hr
  · have hlen : rs.length = 1 := by simpa only [hr,List.length_cons,List.length_nil] using hn
    obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨r,?_,?_⟩
    · rw [he]
      have hm := HandlerGeneral.inst_effect_mem [r] (l := l) (ix := .rvar 0)
        (e := .mk (fun a => decide (a = .name l (.rvar 0))) []) (by simp [Eff.mem,Eff.test,Eff.atoms])
      exact hm
    · intro S hc r' hr'; cases List.mem_singleton.mp hr'; exact hc

private theorem tel_effect_norm (t : Tel) : t.norm.effect = t.effect.norm := by
  cases t with
  | done => rfl
  | param n a t => exact tel_effect_norm t
termination_by structural t

private theorem primitive_arguments_atoms {P B Ψ rs ts ws r f} {s : PrimSig}
    (h : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (instantiatedTel (Tel.instR rs s.tel) ts []) r f) :
    f.atoms = (Eff.instR rs s.eff).atoms := by
  rw [HandlerGeneral.arguments_effect_atoms h,instantiatedTel,HandlerGeneral.tel_effect_atoms_bind _ _ rfl rfl]
  simp only [Tel.instR,Tel.substRAt,Tel.mapRanges,PrimSig.tel,HandlerGeneral.map_signature,tel_effect_norm,HandlerGeneral.signature_effect,
    Eff.instR,Eff.substRAt,Eff.mapRanges]

private theorem covered_name_general {outer inner : Eff} {l ix}
    (h : Eff.Covers [] [] outer inner) (hm : inner.mem (.name l ix)) :
    ∃ jx, outer.mem (.name l jx) ∧ jx.Covers ix := by
  obtain ⟨a,ha,hc⟩ := h.1 _ hm
  obtain ⟨jx,rfl⟩ := hc.name_right
  refine ⟨jx,ha,?_⟩
  cases ix <;> cases jx <;> first | exact hc.2 | cases hc

/-- IO・終了の型付きの呼出しから、継続の効果の原子と操作の表の所属を得る。 -/
theorem StateTyE.primitive_effect_input {P B σ Eb q b s ts es rs ws k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hsig : B.sig b = some s) (hkind : s.kind = .io ∨ s.kind = .exit) :
    ∃ Ψ R a z e l bs ix, ContTy P B σ Ψ R e k a z Eb none ∧
      B.effects l = some bs ∧ b ∈ bs ∧ e.mem (.name l ix) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,z,e,e1,hs,hq,he,hk,_,hclosed,_⟩ := h
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : ∀ w ∈ ws, w.Ground := by
    intro w hw
    exact hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_of_mem _ hw)
  obtain ⟨callerTy,hcall⟩ := hcode.read_values (.prim b ts es (List.map RangeIx.fixed rs)) List.mem_cons_self
  obtain ⟨hranges,hadm,_⟩ := hcall.primitive_inputs hsig
  obtain ⟨eff,bs,_,heffects,hb,hnrows,hshape⟩ := HandlerGeneral.primitive_effect_shape hB hsig hkind
  have hes : es = [] := List.length_eq_zero_iff.mp (hadm.rowCount.trans hnrows)
  subst es
  obtain ⟨r,f,hba,_,hcov⟩ := hcode.primitive_call hg rfl hsig
  have hargs : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (instantiatedTel (Tel.instR rs s.tel) ts []) r f := by
    have hh := hba.arguments
    rw [instantiatedTel_norm_images] at hh
    exact hh
  obtain ⟨ix,hmem,_⟩ := primitive_inst_member hshape hranges.1
  have hm : f.mem (.name eff (.fixed ix)) := by
    change f.atoms (.name eff (.fixed ix)) = true
    rw [primitive_arguments_atoms hargs]
    exact hmem
  obtain ⟨ix1,hm1,_⟩ := covered_name_general hcov hm
  exact ⟨Ψ,R,a,z,e,eff,bs,ix1,hk,heffects,hb,he.1 _ hm1⟩

/-- 組込みの実引数と効果表から、同じ捕捉の節へ移る全操作の葉。 -/
theorem StateTyR.operation_primitive {P B σ Eb A q b s ts es rs ws k μ k1 cs k2 c l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hdecl : P.EffectsOk B)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hsig : B.sig b = some s) (hkind : s.kind = .io ∨ s.kind = .exit)
    (hsp : SplitAt (.prim b) k k1 hcap cs k2) (hc : findClause cs (.prim b) = some c)
    (hf : μ l = none) :
    StateTyR P B σ Eb A (.run (.mk (hcap.extendMany (ws ++ [.loc l])) (c.body.substTy ts []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap cs])))) := by
  obtain ⟨Ψ,R,a,z,e,e1,hs,hq,he,hk,had,hclosed,hkc,hμ,hstateRanges⟩ := h
  have hviewRange := hstateRanges.1.view
  rw [hv] at hviewRange
  have hframeRange : Frame.RangesClosed (.handleF hcap cs) :=
    hstateRanges.2.1 _ (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have htailRange : k2.RangesClosed := by
    intro f hf
    apply hstateRanges.2.1 f
    rw [hsp.1]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
  have hsavedRange : (k1 ++ [Frame.handleF hcap cs]).RangesClosed := by
    intro f hf
    apply hstateRanges.2.1 f
    rw [hsp.1]
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ hf
    · cases List.mem_singleton.mp hf
      exact List.mem_append_right _ List.mem_cons_self
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : ∀ w ∈ ws, w.Ground := by
    intro w hw
    exact hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_of_mem _ hw)
  obtain ⟨callerTy,hcall⟩ := hcode.read_values (.prim b ts es (List.map RangeIx.fixed rs)) List.mem_cons_self
  obtain ⟨hranges,hadm,hi⟩ := hcall.primitive_inputs hsig
  obtain ⟨eff,bs,hop,heffects,hb,hnrows,hshape⟩ := HandlerGeneral.primitive_effect_shape hB hsig hkind
  have hes : es = [] := List.length_eq_zero_iff.mp (hadm.rowCount.trans hnrows)
  subst es
  have inp : TypeSubstInput P B s.tparams [] ts [] :=
    hi.closedInput (hB.admits_sat b s [] ts hsig hadm.admits)
  obtain ⟨r,f,hba,hle,hcov⟩ := hcode.primitive_call hg rfl hsig
  have hargs : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws (instantiatedTel (Tel.instR rs s.tel) ts []) r f := by
    have hh := hba.arguments
    rw [instantiatedTel_norm_images] at hh
    exact hh
  obtain ⟨ix,hmem,hrs⟩ := primitive_inst_member hshape hranges.1
  have hm : f.mem (.name eff (.fixed ix)) := by
    change f.atoms (.name eff (.fixed ix)) = true
    rw [primitive_arguments_atoms hargs]
    exact hmem
  obtain ⟨ix1,hm1,hcov1⟩ := covered_name_general hcov hm
  have hm2 := he.1 _ hm1
  have hnf := HandlerGeneral.handle_no_failure hk hsp.1 (by intro hh; cases hh) hsp.2.1
  obtain ⟨t,ec,eb,et,Rh,hks,hkt,hcove,hsub,hframe,hmove⟩ := hk.split_handle hsp.1 hnf
  obtain ⟨ix2,hm3,hcov2⟩ := hmove eff ix1 hm2 (by
    intro cap' cs' jx hm'
    exact hdecl.operation_not_handled heffects hb (hsp.2.2 cap' cs' hm'))
  obtain ⟨Γ,Φ,Rs,as,ecs,ebs,hcap',hcs,hR,ht,hec,heb,han,has,hRs⟩ := hframe
  have hm4 : ebs.mem (.name eff ix2) := by
    rw [←heb] at hm3
    simpa only [Capture.closeEff,Eff.mem,Eff.test,substEffValues_atoms] using hm3
  obtain ⟨sg,body,rfl,hsg,hn,hw,hbody⟩ := HandlerGeneral.clause_selected hcs hc
  obtain ⟨S,hix,hlookup,hrows,_⟩ := hsg
  have hsgeq : sg = ⟨s.tparams,s.names,s.params.map (Ty.instTarget (List.replicate s.rkinds.length S)),s.ret,eff⟩ := by
    simpa only [opSigAt,hsig,hop,Option.map_some,Option.some.injEq] using hlookup.symm
  subst sg
  have hcover : ∀ rr ∈ rs, S.Covers rr := by
    apply hrs S
    have hc := hcov2.trans hcov1
    rcases hix with rfl | ⟨b',s',eff',ho,hs',hop',hrange,-⟩
    · exact RangeExpr.top_covers _
    · cases ho
      have hh : s' = s := Option.some.inj (hs'.symm.trans hsig)
      subst s'
      have hh : eff' = eff := Option.some.inj (hop'.symm.trans hop)
      subst eff'
      rw [hrange.2.2 ix2 hm4] at hc
      exact hc
  have hSwf : S.WF ∧ S.Canonical := by
    rcases hix with rfl | ⟨_,_,_,_,_,_,_,hw⟩
    · exact ⟨trivial,trivial⟩
    · exact hw
  have htann := HandlerGeneral.handler_signature_annotation ⟨hP,hPB,hB,hs.wf⟩ inp (hB.sig_scoped b s hsig)
    (by rw [hop]; intro hh; cases hh) hSwf
  have hrel := HandlerGeneral.signature_target_widen s.names s.params s.ret s.eff hranges.1 hcover hSwf
    ((hB.sig_scoped b s hsig).operation (by rw [hop]; intro hh; cases hh)).2.1
    ((hB.sig_scoped b s hsig).operation (by rw [hop]; intro hh; cases hh)).1.1
    ((hB.sig_scoped b s hsig).operation (by rw [hop]; intro hh; cases hh)).2.2
  have hrel' := HandlerGeneral.tel_target_bind hrel (typeEnvAt 0 ts []) rfl
  have hrel'' : HandlerGeneral.TelTargetWiden (instantiatedTel (Tel.instR rs s.tel) ts [])
      (instantiatedTel (signatureTel s.names (s.params.map (Ty.instTarget (List.replicate s.rkinds.length S))) s.ret Eff.empty) ts []) := by
    simpa only [instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,PrimSig.tel,Tel.bind,
      Tel.norm_rawBind] using hrel'
  obtain ⟨ft,htargs⟩ := HandlerGeneral.tel_target_arguments hPB.variance hP.logic hrel'' htann hargs
  have hbody' := S02Internal.substC (C0 := s.tparams) (C1 := [])
    ⟨hP,hPB,hB,hs.wf.hide⟩ inp (Or.inl rfl) (by
      intro i hi
      constructor
      · rfl
      · intro j hj
        have he : j = i := by simpa [Eff.row,Eff.mem,Eff.test,Eff.atoms] using hj
        exact he ▸ hi) (by rw [hideBuilders_idem] at hbody; exact hbody)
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
  have hargs' := HandlerGeneral.tel_args_store htargs hB.values hs.wf hext
  have hclosure := HandlerGeneral.operation_capture (l := l)
    (sg := ⟨s.tparams,s.names,s.params.map (Ty.instTarget (List.replicate s.rkinds.length S)),s.ret,eff⟩)
    (srcEff := Eff.empty) hB hs.wf hhideExt hcap' inp htann hargs' hg
    hbody'' hn.1 hR ht hec han has hRs (by simp [Ψ',StoreTy.put]) (fun r hr' => (hr r hr').wf)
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
  have hmem : Clause.mk (.prim b) (s.params.map (Ty.instTarget (List.replicate s.rkinds.length S))).length s.tparams.length body ∈ cs :=
    List.mem_of_find?_eq_some hc
  have hbcl := HandlerGeneral.clause_closed hfcl.2 hmem
  have hbad := HandlerGeneral.clause_adequate hfad.2 hmem
  have hrun := Comp.ClosedAt.runtime_type_inst (c := 0) (es := [])
    (by simpa only [Nat.zero_add,←inp.typeCount,Clause.body] using hbcl) hbad inp.typeWF inp.rowWF
    (fun t ht => (hadm.typeScope t ht).2)
  have hlen : ws.length = (s.params.map (Ty.instTarget (List.replicate s.rkinds.length S))).length := by
    have hl := htargs.length
    have htelEq := HandlerGeneral.signature_inst s.names (s.params.map (Ty.instTarget (List.replicate s.rkinds.length S))) s.ret Eff.empty inp.typeWF
    change instantiatedTel _ ts [] = _ at htelEq
    rw [htelEq,←Tel.inputs_length,HandlerGeneral.signature_inputs _ _ _ _ (by simpa only [List.length_map] using hn.1),List.length_map] at hl
    exact hl
  obtain ⟨hqWide,hqSub⟩ := hclosure.widen_atoms hcove
  refine ⟨Ψ',Rh,t,z,et,_,hs',hqWide,hqSub,?_,?_,?_,?_,?_,?_⟩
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
        Comp.RangesScoped.substTyAt body (HandlerGeneral.clause_rangesScoped hframeRange.2 hmem)
          0 ts [] hi.typeRanges hi.rowRanges⟩,
      htailRange.cons trivial,hstateRanges.2.2.set l hsavedRange⟩

/-- 結果型を固定した `StateTyR.operation_primitive` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.operation_primitive {P B σ Eb q b s ts es rs ws k μ k1 cs k2 c l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hdecl : P.EffectsOk B)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hsig : B.sig b = some s) (hkind : s.kind = .io ∨ s.kind = .exit)
    (hsp : SplitAt (.prim b) k k1 hcap cs k2) (hc : findClause cs (.prim b) = some c)
    (hf : μ l = none) :
    StateTyE P B σ Eb (.run (.mk (hcap.extendMany (ws ++ [.loc l])) (c.body.substTy ts []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap cs])))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.operation_primitive hP hPB hB hdecl h hv hsig hkind hsp hc hf)

theorem HandlerGeneral.drop_tail_all {P B σ Ψ R e k a b Eb Re l}
    (h : ContTy P B σ Ψ R e (.drop l :: k) a b Eb Re) :
    ∃ x t ec r, Ψ l = some (.cont x t ec r) ∧
      (ec.mem (.name stateEff (.fixed .top)) → e.mem (.name stateEff (.fixed .top))) ∧
      ContTy P B σ Ψ R e k a b Eb Re := by
  generalize hh : (.drop l :: k) = frames at h
  induction h with
  | K_Drop hl hc ht => cases hh; exact ⟨_,_,_,_,hl,hc,ht⟩
  | K_Sub _ hl hvs hsub ih =>
    obtain ⟨x,t,ec,r,hp,hc,ht⟩ := ih hh
    exact ⟨x,t,ec,r,hp,hc,.K_Sub ht hl hvs hsub⟩
  | _ => cases hh

theorem HandlerGeneral.return_destination {P B σ Ψ R q a e k b Eb v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hq : ClosureTy P B Ψ [] R q a e) (hranges : q.RangesClosed) (hv : q.view = .ret v)
    {ε : Eff} (hk : ContTy P B σ Ψ R ε k a b Eb none) :
    ∃ R', ClosureTy P B Ψ [] R' (Closure.pure (.ret v)) a Eff.empty ∧
      ContTy P B σ Ψ R' ε k a b Eb none := by
  have ht := hq.ret_view_typed (hranges := hranges) hP hPB hB hw hs hd hv
  have ha : Ty.Annotation P [] [] a :=
    ⟨hq.annotation.wf.1,hq.annotation.sorted.1,hq.annotation.declared.1⟩
  obtain ⟨R',hRn,hk⟩ := hk.normal_return_tail rfl a ha hq.result_normal (.ofLe .refl)
  have hr := hk.return_annotation rfl
  exact ⟨R',ClosureTy.pure (.C_Return ht) ha.done_empty
    (fun r hh => ⟨(hr r hh).wf,(hr r hh).declared⟩) hq.result_normal hRn,hk⟩

theorem HandlerGeneral.close_escape_all {P B Ψ Q C Γ Φ Rs m a e L cap R v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ Rs m a e L)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hranges : cap.RangesClosed) (hr : cap.closeR Rs = R)
    (hQ : Q = Qempty) (hC : C = []) (hm : m = .escape v) :
    HasTypeCQ P B Ψ Qempty [] [] [] R (.escape (closeVal cap v))
      (cap.closeTy a) (cap.closeEff e) [] := by
  match h with
  | .C_Escape hv ha =>
    subst Q C
    cases hm
    have hv' := close_value_typed (hranges := hranges) hP hPB hB hw hs hd hc hv
    have hh := HasTypeCQ.C_Escape (Δ := []) (ε := cap.closeEff e) hv' (hc.substOk.annotation ha)
    rw [←hr]
    exact hh
  | .C_Sub hb hl he hwf hsort hdecl hvs hsub =>
    have hh := HandlerGeneral.close_escape_all (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    subst Q C
    have ht := hc.substOk.annotation (Ty.Annotation.mk hwf hsort hdecl)
    exact .C_SubS hh (hc.closeLe hB.values (.intro hl hvs hsub))
      (he.bind (valEnv cap.env)) ht.wf ht.sorted ht.declared
  | .C_Normal hb =>
    have hh := HandlerGeneral.close_escape_all (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    simpa only [Capture.closeTy,substTyValues_norm_source] using hh
  | .C_Eff hb he =>
    have hh := HandlerGeneral.close_escape_all (hranges := hranges) hb hP hPB hB hw hs hd hc hr hQ hC hm
    subst Q C
    exact .C_Eff hh (he.bind (valEnv cap.env))
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. | .C_Resume .. | .C_ResumeNorm .. |
    .C_ResumeL .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. | .C_External .. |
    .C_IssuePathBases .. | .C_CheckAt .. => cases hm
termination_by structural h

theorem HandlerGeneral.escape_destination {P B Ψ R q a e v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hq : ClosureTy P B Ψ [] R q a e) (hranges : q.RangesClosed) (hv : q.view = .escape v)
    (hret : ∀ r, R = some r → Ty.Annotation P [] [] r) :
    ClosureTy P B Ψ [] R (Closure.pure (.escape v)) a e := by
  have hann := hq.annotation
  have hn := hq.result_normal
  have hrn := hq.return_normal
  obtain ⟨cap,Γ,Φ,Rs,m,as,es,L,ρ,rfl,hc,hb,_,hr,ha,he,hrd⟩ := hq.open_zero
  have htyped : HasTypeCQ P B Ψ Qempty [] [] [] R (.escape v) a e [] := by
    cases m
    case escape v0 =>
      have hh := HandlerGeneral.close_escape_all (hranges := hranges.capture) hb hP hPB hB hw hs hd hc hr rfl rfl rfl
      have hv0 : v0.resolveLocals ρ = v0 := by
        obtain ⟨t,ht⟩ := hb.read_values v0 (by exact List.mem_cons_self)
        exact ht.resolve_id ρ
      simp only [Comp.resolveLocals,hv0,Closure.view,Closure.code] at hv
      cases Comp.escape.inj hv
      rwa [ha,he] at hh
    case checkAt _ _ _ bs _ _ _ =>
      cases bs <;> (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
    all_goals (simp only [Comp.resolveLocals,Closure.view,Closure.code] at hv; injection hv)
  exact ClosureTy.pure htyped hann (fun r hh => ⟨(hret r hh).wf,(hret r hh).declared⟩) hn hrn

/-- 任意の返却値を取り出し、使用済みセルを残して drop を除く。 -/
theorem StateTyR.drop_used_all {P B σ Eb A q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.drop l :: k) μ))
    (hv : q.view = .ret v) (hl : μ l = some .used) :
    Step P B σ (.run q (.drop l :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨_,_,_,_,_,_,ht⟩ := HandlerGeneral.drop_tail_all hk
  obtain ⟨R',hq',ht⟩ := HandlerGeneral.return_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv ht
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨.E_Drop hv hl,Ψ,R',a,b,e,Eff.empty,hs,hq',HandlerGeneral.empty_sub e,ht,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.drop_used_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.drop_used_all {P B σ Eb q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.drop l :: k) μ))
    (hv : q.view = .ret v) (hl : μ l = some .used) :
    Step P B σ (.run q (.drop l :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.drop_used_all hP hPB hB h hv hl)

/-- 保存継続の release と drop の順序を保って前置し、同じ場所型を used にする。 -/
theorem StateTyR.drop_release_all {P B σ Eb A q v l k μ saved}
    (hdecl : P.EffectsOk B)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.drop l :: k) μ))
    (hv : q.view = .ret v) (hl : μ l = some (.cont saved)) :
    Step P B σ (.run q (.drop l :: k) μ) none
      (.run (Closure.pure (.ret v)) (releases saved ++ k) (μ.set l .used)) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) (releases saved ++ k) (μ.set l .used)) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨x,t,ec,r,hp,hcond,ht⟩ := HandlerGeneral.drop_tail_all hk
  obtain ⟨x',t',ec',r',hp',_,R0,e0,hsv⟩ := hs.cell l _ hl
  cases Option.some.inj (hp'.symm.trans hp)
  have ht2 := ContTy.prepend_releases (hdecl.noStateHandled hB) hsv ht hcond
  obtain ⟨R',hq',ht3⟩ := HandlerGeneral.return_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv ht2
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  refine ⟨.E_DropRel hv hl,Ψ,R',a,b,e,Eff.empty,hs.use_continuation hp,hq',HandlerGeneral.empty_sub e,ht3,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,?_,HandlerGeneral.closed_set hμ trivial,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      (show (releases saved).RangesClosed from fun f hf =>
        hranges.2.2 l _ hl f (releases_mem f saved hf)).append hranges.2.1.tail,
      hranges.2.2.set l trivial⟩⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hμ l _ hl f (releases_mem f saved hf)
  · exact hkc f (List.mem_cons_of_mem _ hf)

/-- 結果型を固定した `StateTyR.drop_release_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.drop_release_all {P B σ Eb q v l k μ saved}
    (hdecl : P.EffectsOk B)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.drop l :: k) μ))
    (hv : q.view = .ret v) (hl : μ l = some (.cont saved)) :
    Step P B σ (.run q (.drop l :: k) μ) none
      (.run (Closure.pure (.ret v)) (releases saved ++ k) (μ.set l .used)) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) (releases saved ++ k) (μ.set l .used)) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.drop_release_all hdecl hP hPB hB h hv hl)

/-- escape の任意値と元の戻り先を保ち、使用済み drop を除く。 -/
theorem StateTyR.escape_drop_used {P B σ Eb A q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.drop l :: k) μ))
    (hv : q.view = .escape v) (hl : μ l = some .used) :
    Step P B σ (.run q (.drop l :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
      StateTyR P B σ Eb A (.run (Closure.pure (.escape v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨_,_,_,_,_,_,ht⟩ := HandlerGeneral.drop_tail_all hk
  have hq' := HandlerGeneral.escape_destination (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv (hk.return_annotation rfl)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨.E_EscDrop hv hl,Ψ,R,a,b,e,e1,hs,hq',he,ht,
    ⟨trivial,hva⟩,⟨trivial,hvg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by simpa only [hv, Comp.RangesScoped] using hranges.1.view),
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.escape_drop_used` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_drop_used {P B σ Eb q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.drop l :: k) μ))
    (hv : q.view = .escape v) (hl : μ l = some .used) :
    Step P B σ (.run q (.drop l :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.escape v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_drop_used hP hPB hB h hv hl)

end
end Benitoite.Release.Refinement
