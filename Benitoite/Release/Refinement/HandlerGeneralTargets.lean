import Benitoite.Release.Refinement.HandlerGeneralOperations

/-! # handler の状態の葉: 再開と行き先の広げ

再開の全体、操作の失敗、行き先の型の広げ `TargetWiden`・`TelTargetWiden`、効果の消去と署名の効果の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-- 結果型を固定した `StateTyR.resume_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.resume_all {P B σ Eb q l v k μ saved}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .resume (.loc l) v)
    (hl : μ l = some (.cont saved)) :
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) (saved ++ k) (μ.set l .used)) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.resume_all hP hPB hB h hv hl)
/-- 失敗節の型1・値2の置換と hidden な継続場所を、実際の raise から組み立てる。 -/
theorem StateTyR.operation_failure {P B σ Eb A q T E0 v k μ k1 E body k2 l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.raise T E0) [v])
    (hsp : SplitAt .fail k k1 hcap [.fail E body] k2) (hf : μ l = none) :
    StateTyR P B σ Eb A (.run (.mk (hcap.extendMany [v,.loc l]) (body.substTy [T] []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap [.fail E body]])))) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hclosed,hkc,hμ,hranges⟩ := h
  have hviewRange := hranges.1.view
  rw [hv] at hviewRange
  have hTranges := hviewRange.raise_result
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  obtain ⟨callerTy,hcall⟩ := hcode.read_values (.raise T E0) List.mem_cons_self
  obtain ⟨hval,hle,hcov⟩ := hcode.failure_call
  have hfail : e.memFail E0 := he.2 _ (hcov.2 _ (by
    exact ⟨E0.norm,by simp [Eff.singleFail,Eff.fails],Ty.norm_idem E0⟩))
  obtain ⟨t,ec,et,Rh,hks,hkt,hcove,hsub,han,Γ,Φ,Rs,Es,as,ecs,hcap',hcs,hR,ht,hec,hRs⟩ :=
    split_fail_annotated hk hsp.1
  obtain ⟨_,Γ0,Φ0,Es0,Rs0,ts0,ecs0,hcap0,hcs0,herr⟩ := hk.fail_input hsp.1 hsp.2.2 hfail
  have hEs : Es = E := by cases hcs; rfl
  have hEs0 : Es0 = E := by cases hcs0; rfl
  subst Es Es0
  have hbody := type_subst_e_opfail_site ⟨hP,hPB,hB,hs.wf⟩ hcall hTranges hcs rfl
  have inp := fail_input hB hcall hTranges
  have hEann : Ty.Annotation P [] Γ E := by cases hcs with | one hE _ _ _ => exact hE
  have htann : Ty.Annotation P [] Γ as := by cases hcs with | one _ ht _ _ => exact ht
  have hT : T.WF 0 0 0 ∧ Ordinary T :=
    ⟨(hcall.raise_annotation_kind rfl).1.wf.2.2.1,(hcall.raise_annotation_kind rfl).2.1⟩
  have hr := hkt.return_annotation rfl
  let savedEff : Eff := .mk et.atoms ec.fails
  have savedAnn := done_annotation_with_atoms han et.atoms
  have hlocWF : LocTy.WF (.cont T.norm t savedEff Rh) :=
    ⟨Ty.wf_norm hT.1,han.wf.1,savedAnn.wf.2.1,savedAnn.wf.2.2,fun r hr' => (hr r hr').wf⟩
  have hlocS : sortedEff [] savedEff := savedAnn.sorted.2
  have hlocD : LocTy.Declared P (.cont T.norm t savedEff Rh) :=
    ⟨(hcall.raise_annotation_kind rfl).1.declared.2.1.norm,han.declared.1,savedAnn.declared.2,
      fun r hr' => (hr r hr').declared⟩
  have hs' := hs.allocate_continuation hB.values hf hlocWF (Ty.sorted_norm (hcall.raise_annotation_kind rfl).1.sorted.2.1)
    han.sorted.1 hlocS hlocD ⟨k1,hcap,[.fail E body],rfl⟩ ⟨R,e,.K_SubS hks hle⟩
  have hnone : Ψ l = none := by
    cases hh : Ψ l with
    | none => rfl
    | some x => exact False.elim (hs.domain l x hh hf)
  let Ψ' := Ψ.put l (.cont T.norm t savedEff Rh)
  have hext : Ψ.Extends Ψ' := StoreTy.extends_put hnone
  have hhideExt : (hideBuilders Ψ).Extends Ψ' := fun i x hi => hext i x (StoreTy.hide_extends Ψ i x hi)
  have hbody' := hbody.store_extend hB.values hs.wf.hide hhideExt
  have hcapN := HandlerGeneral.capture_normal (hcap'.store hB.values hs.wf.hide hhideExt.preservesNormals)
  have hEN := (HandlerGeneral.norm_context_eq Γ).annotation (B := B) hEann.norm
  have hval' := hval.store_extend hB.values hs.wf hext
  have hval'' : HasTypeVQ P B Ψ' Qempty [] [] [] v (hcap.closeTy E.norm) := by
    have herr' : hcap.closeTy E = E0.norm := by
      exact (substTyValues_normal E hcap.env).symm.trans herr
    change HasTypeVQ P B Ψ' Qempty [] [] [] v (substTyValues hcap.env E.norm)
    rw [substTyValues_norm_source]
    change HasTypeVQ P B Ψ' Qempty [] [] [] v (hcap.closeTy E)
    rw [herr']
    exact hval'
  have hvg : v.Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hcap1 := hcapN.extend hEN hval'' hvg
  have hcap2 := hcap1.extendHidden (.loc l) trivial
  have hctx : (failureContext Γ E).bindTypes (typeEnvAt 0 [T] []) =
      (Ctx.extend (Γ.map (Option.map Ty.norm)) E.norm).extendNone := by
    simp only [failureContext,Ctx.bindTypes_extendNone inp.toTypeSubstInput,
      Ctx.bindTypes_extend inp.toTypeSubstInput]
    rw [show (1 : Nat) = [T].length from rfl,HandlerGeneral.shifted_context_cancel,HandlerGeneral.shifted_type_cancel]
  rw [hctx] at hbody'
  simp only [show (1 : Nat) = [T].length from rfl,HandlerGeneral.op_result_inst inp.toTypeSubstInput,
    HandlerGeneral.op_effect_inst inp.toTypeSubstInput,Option.map_map,Function.comp_def] at hbody'
  have hty : (hcap.extendMany [v,.loc l]).closeTy (as.norm.shiftV 2 0) = t := by
    rw [show (2 : Nat) = [v,Val.loc l].length from rfl,Capture.closeTy_shift_many]
    simpa only [Capture.closeTy,substTyValues_norm_source] using ht
  have hef : (hcap.extendMany [v,.loc l]).closeEff (ecs.norm.shiftV 2 0) = ec := by
    rw [show (2 : Nat) = [v,Val.loc l].length from rfl,Capture.closeEff_shift_many]
    simpa only [Capture.closeEff,substEffValues_norm_source] using hec
  have hret : (hcap.extendMany [v,.loc l]).closeR (Rs.map (fun r => r.norm.shiftV 2 0)) = Rh := by
    cases Rs with
    | none => exact hR
    | some r =>
      change some ((hcap.extendMany _).closeTy _) = _
      rw [show (2 : Nat) = [v,Val.loc l].length from rfl,Capture.closeTy_shift_many]
      simpa only [Capture.closeR,Capture.closeTy,Option.map_some,substTyValues_norm_source] using hR
  have hrd : ∀ r, Rs.map (fun r => r.norm.shiftV 2 0) = some r →
      r.Declared P [] (Ctx.extend (Γ.map (Option.map Ty.norm)) E.norm).extendNone := by
    intro r hr'
    obtain ⟨rr,hrr,rfl⟩ := Option.map_eq_some_iff.mp hr'
    have hd0 := (hRs rr hrr).norm.context ((HandlerGeneral.norm_context_eq Γ).declaration (B := B))
    have hd1 := (ShiftMap.outerValue (Γ.map (Option.map Ty.norm)) (some (E.norm.shiftV 1 0))).declared hd0
    have hd2 := (ShiftMap.outerNone (Ctx.extend (Γ.map (Option.map Ty.norm)) E.norm)).declared hd1
    simpa only [Ty.shiftV_add,Nat.reduceAdd] using hd2
  simp only [Capture.extendMany,List.foldl_cons,List.foldl_nil] at hty hef hret
  have hclosure := ClosureTy.capture_resolved_closed (a := as.norm.shiftV 2 0) (e := ecs.norm.shiftV 2 0) hcap2 hbody' (CaptureLocals.empty _ _ LocalRef.bound)
    (by rw [hty,hef]; exact han) hret hrd
  rw [hbody'.resolve_id LocalRef.bound (LocalsFixed.empty _),hty,hef] at hclosure
  obtain ⟨hqWide,hqSub⟩ := hclosure.widen_atoms hcove
  have hsaved : (k1 ++ [Frame.handleF hcap [.fail E body]]).Closed := by
    intro f hf'
    apply hkc f
    rw [hsp.1]
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact List.mem_append_left _ hf'
    · cases List.mem_singleton.mp hf'
      exact List.mem_append_right _ List.mem_cons_self
  have hfcl := hkc (.handleF hcap [.fail E body]) (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hfad := hk.adequate (.handleF hcap [.fail E body]) (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
  have hrun := Comp.ClosedAt.runtime_type_inst (c := 0) (ts := [T]) (es := [])
    (show body.ClosedAt 1 (hcap.values.length+2) from hfcl.2.2.1) hfad.2.1
    inp.typeWF inp.rowWF (by intro t ht; cases List.mem_singleton.mp ht; exact hT.2)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  refine ⟨Ψ',Rh,t,b,et,_,hs',hqWide,hqSub,?_,?_,?_,?_,?_,?_⟩
  · exact .K_Drop (b' := T.norm) (t' := t) (e' := savedEff) (R' := Rh)
      (by simp [Ψ',StoreTy.put]) (fun h => hsub.1 _ h) (hkt.store hB.values hs.wf hext)
  · exact ⟨Capture.Adequate.extendMany hfad.1 ⟨hva.2.1,trivial,trivial⟩,hrun.2⟩
  · exact ⟨Capture.Closed.extendMany hfcl.1 (by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact hvg
      · cases List.mem_singleton.mp hw; trivial),by
        simpa only [Capture.extendMany_values,List.length_append,List.length_reverse,List.length_map,
          List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add,Comp.substTy,Nat.add_comm] using hrun.1⟩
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
  · have hframeRange : (Frame.handleF hcap [.fail E body]).RangesClosed :=
      hranges.2.1 _ (hsp.1 ▸ List.mem_append_right _ List.mem_cons_self)
    have hbodyRange : body.RangesScoped 0 := hframeRange.2.2.1
    have hargsRange : Val.RangesScopedList 0 [v,.loc l] :=
      ⟨hviewRange.2.1,True.intro,True.intro⟩
    have hk2Range : k2.RangesClosed := by
      intro f hf'
      apply hranges.2.1 f
      rw [hsp.1]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hf')
    have hsavedRange : Cont.RangesClosed (k1 ++ [Frame.handleF hcap [.fail E body]]) := by
      intro f hf'
      apply hranges.2.1 f
      rw [hsp.1]
      rcases List.mem_append.mp hf' with hf' | hf'
      · exact List.mem_append_left _ hf'
      · cases List.mem_singleton.mp hf'
        exact List.mem_append_right _ List.mem_cons_self
    refine ⟨⟨hframeRange.1.extendMany_scope hargsRange,?_⟩,
      hk2Range.cons True.intro,hranges.2.2.set l hsavedRange⟩
    exact Comp.RangesScoped.substTyAt body hbodyRange 0 [T] []
      (by intro a ha; cases List.mem_singleton.mp ha; exact hTranges) (by simp)

/-- 結果型を固定した `StateTyR.operation_failure` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.operation_failure {P B σ Eb q T E0 v k μ k1 E body k2 l hcap}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.raise T E0) [v])
    (hsp : SplitAt .fail k k1 hcap [.fail E body] k2) (hf : μ l = none) :
    StateTyE P B σ Eb (.run (.mk (hcap.extendMany [v,.loc l]) (body.substTy [T] []))
      (.drop l :: k2) (μ.set l (.cont (k1 ++ [.handleF hcap [.fail E body]])))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.operation_failure hP hPB hB h hv hsp hf)
private theorem widen_opaque_value {P B Ψ v o inner outer}
    (valid : P.VarianceValid) (hlogic : P.logic = [])
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v (.opaque o (.fixed inner)))
    (hcov : outer.Covers inner) (hwo : outer.WF ∧ outer.Canonical) :
    HasTypeVQ P B Ψ Qempty [] [] [] v (.opaque o (.fixed outer)) := by
  obtain ⟨hshape,_⟩ := typed_value_meaning_closed valid hlogic h
  change ValueShapeMeaning P (fun _ => none) (.opaque o (.fixed inner)) v at hshape
  generalize he : Ty.opaque o (.fixed inner) = a at hshape
  cases hshape with
  | @const c =>
    cases c <;> try cases he
    have hout := (RangeExpr.covers_top_iff outer).mp hcov
    subst outer
    exact h
  | checked =>
    cases he
    obtain ⟨name,k,r,ix,hk,hc,hm,hr,hh,hi⟩ := h.inv_checked_wf rfl
    rcases hh with hh | hh
    · cases hh
    · cases hh
      have hw := hcov.trans hi
      exact .V_Sub₀ (HasTypeVQ.checked_widen hk hc hm hw hr hwo (h.target_wf rfl)) .scoped_forget hwo trivial trivial
  | checkedRequest =>
    cases he
    obtain ⟨name,r,A,ix,hk,hc,hreq,hg,ht,hm,hr,hh,hi⟩ := h.inv_checkedRequest_wf rfl
    rcases hh with hh | hh
    · cases hh
    · cases hh
      exact .V_Sub₀ (HasTypeVQ.checkedRequest_widen hk hc hreq hg ht hm (hcov.trans hi) hr hwo)
        .scoped_forget hwo trivial trivial
  | checkedAtOpaque =>
    cases he
    have hr := h.checkedAt_range_wf rfl
    obtain ⟨name,k,ix,hw,hh,hi⟩ := h.inv_checkedAt rfl
    rcases hh with hh | hh
    · cases hh
    · cases hh
      exact .V_Sub₀ (.V_Sub₀ (.V_CheckedAt hw hr) (.scoped (outer := .fixed outer) (hcov.trans hi)) hwo trivial trivial)
        .scoped_forget hwo trivial trivial
  | _ => cases he
private inductive TargetWiden : Ty → Ty → Prop where
  | same (a : Ty) : TargetWiden a a
  | opaque {o inner outer} : RangeExpr.Covers outer inner → outer.WF ∧ outer.Canonical →
      TargetWiden (.opaque o (.fixed inner)) (.opaque o (.fixed outer))
  | scoped {o k inner outer} : RangeExpr.Covers outer inner → outer.WF ∧ outer.Canonical →
      TargetWiden (.scoped o k (.fixed inner)) (.scoped o k (.fixed outer))

private theorem target_bind {a b : Ty} (h : TargetWiden a b) (θ : SubstEnv) (hr : θ.ranges = []) :
    TargetWiden (a.bind θ) (b.bind θ) := by
  cases h with
  | same a => exact .same _
  | «opaque» hc hw => simpa only [Ty.bind,Ty.rawBind,Ty.norm,hr,RangeIx.inst_nil] using TargetWiden.opaque hc hw
  | «scoped» hc hw => simpa only [Ty.bind,Ty.rawBind,Ty.norm,hr,RangeIx.inst_nil] using TargetWiden.scoped hc hw

private theorem target_value {P B Ψ v a b} (valid : P.VarianceValid) (hlogic : P.logic = []) (h : TargetWiden a b)
    (hv : HasTypeVQ P B Ψ Qempty [] [] [] v a) : HasTypeVQ P B Ψ Qempty [] [] [] v b := by
  cases h with
  | same => exact hv
  | «opaque» hc hw => exact widen_opaque_value valid hlogic hv hc hw
  | «scoped» hc hw => exact .V_Sub₀ hv (.scoped hc) hw trivial trivial

noncomputable def HandlerGeneral.TelTargetWiden (t u : Tel) : Prop := match t,u with
  | .done a _, .done b _ => a = b
  | .param n a t, .param m b u => n = m ∧ TargetWiden a b ∧ HandlerGeneral.TelTargetWiden t u
  | _, _ => False
termination_by structural t

theorem HandlerGeneral.tel_target_bind {t u : Tel} (h : HandlerGeneral.TelTargetWiden t u) (θ : SubstEnv) (hr : θ.ranges = []) :
    HandlerGeneral.TelTargetWiden (Tel.bind θ t) (Tel.bind θ u) := by
  cases t with
  | done a e =>
    cases u with
    | param => cases h
    | done b f => cases h; rfl
  | param n a t =>
    cases u with
    | done => cases h
    | param m b u =>
      obtain ⟨rfl,hab,htu⟩ := h
      exact ⟨rfl,target_bind hab θ hr,HandlerGeneral.tel_target_bind htu θ.up hr⟩
termination_by structural t

theorem HandlerGeneral.tel_target_arguments {P B Ψ vs t u a e}
    (valid : P.VarianceValid) (hlogic : P.logic = []) (h : HandlerGeneral.TelTargetWiden t u)
    (ha : Ty.Annotation P [] [] (.dependentFn u))
    (hv : HasTypeTelArgsQ P B Ψ Qempty [] [] [] vs t a e) :
    ∃ f, HasTypeTelArgsQ P B Ψ Qempty [] [] [] vs u a f := by
  match hv with
  | .done ht =>
    cases u with
    | param => cases h
    | done b f => cases h; exact ⟨f,.done ha⟩
  | .param (v := v) hx hv ht =>
    cases u with
    | done => cases h
    | param m y more =>
      obtain ⟨rfl,hxy,hr⟩ := h
      have hy : Ty.Annotation P [] [] y := ⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩
      have hv' := target_value valid hlogic hxy hv
      have hmore : Ty.Annotation P [] (Ctx.extend [] y) (.dependentFn more) :=
        ⟨by simpa only [Ty.WF,Ctx.extend,List.length_cons,List.length_nil,List.length_map] using ha.wf.2,
          ha.sorted.2,ha.declared.2⟩
      have hmore' := (SubstOk.openValue (R := none) hv' hy (by simp [Ctx.WF])).telAnnotation hmore
      rw [valEnv_openValue] at hmore'
      obtain ⟨f,hf⟩ := HandlerGeneral.tel_target_arguments valid hlogic
        (HandlerGeneral.tel_target_bind hr (Tel.argumentsEnv v) rfl) hmore' ht
      exact ⟨f,.param hy hv' hf⟩
termination_by structural vs
private theorem map_atoms_closed (ats : Atom → Bool) (ρ : Nat → RangeIx)
    (h : ∀ l ix, ats (.name l ix) = true → ix.Bound 0) : mapRangeAtoms ρ ats = ats := by
  have fixed : ∀ x, ats x = true → mapAtomRanges ρ x = x := by
    intro x hx
    cases x with
    | rho => rfl
    | name l ix =>
      have hi := h l ix hx
      cases ix with
      | fixed => rfl
      | rvar => cases hi
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [mapRangeAtoms,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,he⟩
    rw [fixed y hy] at he
    exact he ▸ hy
  · intro hx
    exact ⟨x,hx,fixed x hx⟩

mutual
  private theorem ranges_closed (a : Ty) (h : a.RangesScoped 0) (ρ : Nat → RangeIx) :
      a.rawMapRanges ρ = a := by
    cases a <;> simp only [Ty.rawMapRanges,Ty.RangesScoped] at h ⊢
    all_goals first | rfl | exact congrArg _ (ranges_closed _ h ρ) | skip
    case «opaque» o ix => cases ix with
      | fixed => rfl
      | rvar => cases h
    case «scoped» o k ix => cases ix with
      | fixed => rfl
      | rvar => cases h
    case data => rw [ranges_types_closed _ h ρ]
    case external => rw [ranges_types_closed _ h ρ]
    case tapp => rw [ranges_types_closed _ h ρ]
    case fn => rw [ranges_types_closed _ h.1 ρ,ranges_closed _ h.2.1 ρ,ranges_eff_closed _ h.2.2 ρ]
    case cont => rw [ranges_closed _ h.1 ρ,ranges_closed _ h.2.1 ρ,ranges_eff_closed _ h.2.2 ρ]
    case map => rw [ranges_closed _ h.1 ρ,ranges_closed _ h.2 ρ]
    case dependentFn => rw [ranges_tel_closed _ h ρ]
    case refined => rw [ranges_closed _ h ρ]
  private theorem ranges_types_closed (as : List Ty) (h : rangesScopedTypes 0 as) (ρ : Nat → RangeIx) :
      mapRangesTys ρ as = as := by
    cases as with
    | nil => rfl
    | cons a as => simp only [mapRangesTys,ranges_closed _ h.1 ρ,ranges_types_closed _ h.2 ρ]
  private theorem ranges_eff_closed (e : Eff) (h : e.RangesScoped 0) (ρ : Nat → RangeIx) :
      Eff.rawMapRanges ρ e = e := by
    cases e with
    | mk ats fs => simp only [Eff.rawMapRanges,map_atoms_closed _ _ h.1,ranges_types_closed _ h.2 ρ]
  private theorem ranges_tel_closed (t : Tel) (h : t.RangesScoped 0) (ρ : Nat → RangeIx) :
      Tel.rawMapRanges ρ t = t := by
    cases t with
    | done a e => simp only [Tel.rawMapRanges,ranges_closed _ h.1 ρ,ranges_eff_closed _ h.2 ρ]
    | param n a t => simp only [Tel.rawMapRanges,ranges_closed _ h.1 ρ,ranges_tel_closed _ h.2 ρ]
end

private theorem operation_param_map {p : Ty}
    (h : (∃ o ix, p = .opaque o ix) ∨ (∃ o k ix, p = .scoped o k ix) ∨ p.RangesScoped 0)
    (rs : List RangeExpr) : p.rawMapRanges (rangeAt 0 rs) = p.instTarget rs := by
  rcases h with ⟨o,ix,rfl⟩ | ⟨o,k,ix,rfl⟩ | hr
  · cases ix <;> simp only [Ty.rawMapRanges,Ty.instTarget,mapIx_rangeAt,RangeIx.inst]
  · cases ix <;> simp only [Ty.rawMapRanges,Ty.instTarget,mapIx_rangeAt,RangeIx.inst]
  · rw [ranges_closed p hr]
    cases p <;> try rfl
    case «opaque» o ix => cases ix with | fixed => rfl | rvar => cases hr
    case «scoped» o k ix => cases ix with | fixed => rfl | rvar => cases hr

theorem HandlerGeneral.map_signature (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) (ρ : Nat → RangeIx) :
    Tel.rawMapRanges ρ (signatureTel ns ps r e) =
      signatureTel ns (ps.map (fun p => p.rawMapRanges ρ)) (r.rawMapRanges ρ) (Eff.rawMapRanges ρ e) := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih => cases ps <;> simp only [signatureTel,Tel.rawMapRanges,List.map_cons,List.map_nil,ih]

private noncomputable def erase_effect : Tel → Tel
  | .done a _ => .done a Eff.empty
  | .param n a t => .param n a (erase_effect t)

private theorem erase_effect_norm (t : Tel) : erase_effect t.norm = (erase_effect t).norm := by
  cases t with
  | done => rfl
  | param n a t => simp only [Tel.norm,erase_effect,erase_effect_norm t]

private theorem erase_effect_annotation {P C Γ t}
    (h : Ty.Annotation P C Γ (.dependentFn t)) : Ty.Annotation P C Γ (.dependentFn (erase_effect t)) := by
  cases t with
  | done a e => exact ⟨⟨h.wf.1,by simp [Eff.WF,Eff.Canonical,Eff.empty,Eff.norm,Ty.WFList]⟩,
      ⟨h.sorted.1,by simp [sortedEff,Eff.empty,sortedTys]⟩,
      ⟨h.declared.1,by simp [declaredEff,Eff.empty,declaredTys]⟩⟩
  | param n a t =>
    have ht : Ty.Annotation P C (Γ.extend a) (.dependentFn t) :=
      ⟨by simpa only [Ty.WF,Ctx.extend,List.length_cons,List.length_map] using h.wf.2,h.sorted.2,h.declared.2⟩
    have hi := erase_effect_annotation ht
    exact ⟨⟨h.wf.1,by simpa only [Ty.WF,Ctx.extend,List.length_cons,List.length_map] using hi.wf⟩,
      ⟨h.sorted.1,hi.sorted⟩,⟨h.declared.1,hi.declared⟩⟩
termination_by structural t

private theorem erase_signature (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    erase_effect (signatureTel ns ps r e) = signatureTel ns ps r Eff.empty := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih => cases ps <;> simp only [signatureTel,erase_effect,ih]
private theorem operation_param_widen {p : Ty} {nr nt nv : Nat} {rs : List RangeExpr} {S : RangeExpr}
    (hp : (∃ o ix, p = .opaque o ix) ∨ (∃ o k ix, p = .scoped o k ix) ∨ p.RangesScoped 0)
    (hw : p.TargetWF nr nt nv) (hn : rs.length = nr) (hc : ∀ r ∈ rs, S.Covers r)
    (hS : S.WF ∧ S.Canonical) :
    TargetWiden (p.rawMapRanges (rangeAt 0 rs)) (p.instTarget (List.replicate nr S)) := by
  rw [operation_param_map hp rs]
  cases p <;> try exact .same _
  case «opaque» o ix =>
    cases ix with
    | fixed => exact .same _
    | rvar i =>
      have hi : i < nr := hw
      have hir : i < rs.length := by omega
      simp only [Ty.instTarget,RangeIx.inst,List.getElem?_eq_getElem hir,List.getElem?_replicate,hi,↓reduceIte]
      exact .opaque (hc _ (List.getElem_mem hir)) hS
  case «scoped» o k ix =>
    cases ix with
    | fixed => exact .same _
    | rvar i =>
      have hi : i < nr := hw
      have hir : i < rs.length := by omega
      simp only [Ty.instTarget,RangeIx.inst,List.getElem?_eq_getElem hir,List.getElem?_replicate,hi,↓reduceIte]
      exact .scoped (hc _ (List.getElem_mem hir)) hS

theorem HandlerGeneral.signature_target_widen {nr nt nv : Nat} (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    {rs : List RangeExpr} {S : RangeExpr} (hn : rs.length = nr) (hc : ∀ r ∈ rs, S.Covers r)
    (hS : S.WF ∧ S.Canonical)
    (hp : ∀ p ∈ ps, (∃ o ix, p = .opaque o ix) ∨ (∃ o k ix, p = .scoped o k ix) ∨ p.RangesScoped 0)
    (hw : BinderTypes.TargetWF nr nt nv ps) (hr : r.RangesScoped 0) :
    HandlerGeneral.TelTargetWiden (Tel.rawMapRanges (rangeAt 0 rs) (signatureTel ns ps r e))
      (signatureTel ns (ps.map (Ty.instTarget (List.replicate nr S))) r Eff.empty) := by
  induction ns generalizing ps nv with
  | nil => exact ranges_closed r hr _
  | cons n ns ih =>
    cases ps with
    | nil => exact ranges_closed r hr _
    | cons p ps =>
      exact ⟨rfl,operation_param_widen (hp p List.mem_cons_self) hw.1 hn hc hS,
        ih ps (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) hw.2⟩

theorem HandlerGeneral.handler_signature_annotation {P B} {Ψ : StoreTy} {s : PrimSig} {ts S}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hi : TypeSubstInput P B s.tparams [] ts []) (hsource : s.Scoped P) (ho : s.opEff ≠ none)
    (hS : S.WF ∧ S.Canonical) :
    Ty.Annotation P [] [] (.dependentFn (instantiatedTel
      (signatureTel s.names (s.params.map (Ty.instTarget (List.replicate s.rkinds.length S))) s.ret Eff.empty) ts [])) := by
  have hs := (hsource.inst (rs := List.replicate s.rkinds.length S) (by simp only [List.length_replicate])
    (fun r hr => (List.eq_of_mem_replicate hr) ▸ hS)).2.2.2
  have hh := erase_effect_annotation hs
  have hparams : s.params.map (fun p => p.rawMapRanges (rangeAt 0 (List.replicate s.rkinds.length S))) =
      s.params.map (Ty.instTarget (List.replicate s.rkinds.length S)) := by
    apply List.map_congr_left
    intro p hp
    exact operation_param_map ((hsource.operation ho).2.1 p hp) _
  simp only [Tel.instR,Tel.substRAt,Tel.mapRanges,PrimSig.tel,HandlerGeneral.map_signature,erase_effect_norm,
    erase_signature,hparams,ranges_closed s.ret (hsource.operation ho).2.2] at hh
  have hinst := Tel.annotation_substAt hf hi hh
  simpa only [List.nil_append,Ctx.bindTypes,List.map_nil,List.length_nil,Tel.substAt,
    Tel.bind,Tel.norm_rawBind,instantiatedTel] using hinst
theorem HandlerGeneral.tel_effect_atoms_bind (t : Tel) (θ : SubstEnv) (hr : θ.rows = []) (hg : θ.ranges = []) :
    (Tel.bind θ t).effect.atoms = t.effect.atoms := by
  cases t with
  | done a e =>
    cases e
    simp only [Tel.bind_done,Tel.effect,Eff.bind,Eff.rawBind,hr,hg,instAtoms_nil,substAtoms_nil,Eff.norm,Eff.atoms]
  | param n a t =>
    simp only [Tel.bind_param,Tel.effect]
    exact HandlerGeneral.tel_effect_atoms_bind t θ.up (by simp [SubstEnv.up,hr]) hg
termination_by structural t

theorem HandlerGeneral.arguments_effect_atoms {P B Ψ vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Qempty [] [] [] vs t a e) : e.atoms = t.effect.atoms := by
  match h with
  | .done _ => rfl
  | .param _ _ ht =>
    exact (HandlerGeneral.arguments_effect_atoms ht).trans (HandlerGeneral.tel_effect_atoms_bind _ (Tel.argumentsEnv _) rfl rfl)
termination_by structural vs

theorem HandlerGeneral.signature_effect (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    (signatureTel ns ps r e).effect = e := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih => cases ps <;> simp only [signatureTel,Tel.effect,ih]

theorem HandlerGeneral.inst_effect_mem {e : Eff} {l ix} (rs : List RangeExpr) (h : e.mem (.name l ix)) :
    (Eff.instR rs e).mem (.name l (ix.inst rs)) := by
  rw [Eff.instR_eq_bind,Eff.bind,Eff.mem_norm]
  apply (Eff.mem_rawBind _ _ _).mpr
  exact Or.inl ⟨.name l ix,h,rfl,trivial⟩

theorem HandlerGeneral.primitive_effect_shape {P : Program} {B : Builtins} {b : PrimName} {s : PrimSig} (hB : B.CoreAssumptions P)
    (hs : B.sig b = some s) (hk : s.kind = .io ∨ s.kind = .exit) :
    ∃ l bs, s.opEff = some l ∧ B.effects l = some bs ∧ b ∈ bs ∧ s.neffs = 0 ∧
      ((s.rkinds = [] ∧ s.eff = Eff.single l) ∨
       ∃ k, s.rkinds = [k] ∧ s.eff = .mk (fun a => decide (a = .name l (.rvar 0))) []) := by
  rcases hk with hk | hk
  · obtain ⟨l,bs,ho,hn,he,hb,hshape⟩ := hB.io_op b s hs (Or.inl hk)
    refine ⟨l,bs,ho,he,hb,hn,?_⟩
    cases hsh : s.shape <;> simp only [hsh] at hshape
    case untargeted => exact Or.inl ⟨hshape.2.1,hshape.2.2⟩
    case topTargeted => exact Or.inl ⟨hshape.2.1,hshape.2.2⟩
    case single k p => exact Or.inr ⟨k,hshape.2.1,hshape.2.2.1⟩
  · obtain ⟨l,bs,ho,hn,he,hb,hshape⟩ := hB.io_op b s hs (Or.inr hk)
    refine ⟨l,bs,ho,he,hb,hn,?_⟩
    cases hsh : s.shape <;> simp only [hsh] at hshape
    case untargeted => exact Or.inl ⟨hshape.2.1,hshape.2.2⟩
    case topTargeted => exact Or.inl ⟨hshape.2.1,hshape.2.2⟩
    case single k p => exact Or.inr ⟨k,hshape.2.1,hshape.2.2.1⟩

end
end Benitoite.Release.Refinement
