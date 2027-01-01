import Benitoite.Release.Refinement.ClosureStateLeavesBeta

/-! # 閉包の状態の葉: 関数とメソッドの呼出し

関数・メソッド・上位の呼出しの一歩の補題と、状態の一歩の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

theorem StateTyR.fun_step_ranges {P B σ Eb A q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTyR P B σ Eb A
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hread : (Val.fnRef f ts es (rs.map RangeIx.fixed)) ∈ q.view.readValues := by rw [hv]; exact List.mem_cons_self
  obtain ⟨T,hfn⟩ := hq.view_read_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hread
  obtain ⟨hrange,hi,_⟩ := hfn.fun_body_input_ranges rfl rfl rfl hd
  have hcode := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : ∀ v ∈ ws, v.Ground := by
    intro v hm; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hm
  obtain ⟨r,g,hdst,hle,hcov⟩ := hcode.fun_apply_all_ranges hP hPB hB hs rfl hd hg
  have hann := hdst.annotation
  have hr : Ty.Annotation P [] [] r := ⟨hann.wf.1,hann.sorted.1,hann.declared.1⟩
  obtain ⟨hdst,hsub⟩ := hdst.widen_atoms (he.covers.trans hcov)
  have hbody := (hP.defs f d hd).2.2.instR hrange.1 hrange.2.2
  rw [←hts] at hbody
  have hbody' := Comp.SourceScoped.runtime_inst (ts := ts) (es := es) (c := 0)
    (by simpa only [Nat.zero_add] using hbody) (fun t ht => (hi.types t ht).wf)
    (fun e he => (hi.rows e he).wf.2.2.2.1) hi.ordinary σ
  have hva := Closure.view_adequate had
  rw [hv] at hva
  refine ⟨.E_Fun hv hd hws hts hes,
    ⟨Ψ,some r,r,b,ε,_,hs,hdst,hsub,(ContTy.K_SubS hk hle).markPush hr,?_,?_,hkc.markPush,hμc,?_⟩⟩
  · exact ⟨(show Capture.Adequate σ Capture.empty from trivial).extendMany hva.2,hbody'.2⟩
  · refine ⟨(show Capture.Closed Capture.empty from trivial).extendMany hg,?_⟩
    change ((d.body.instR rs).substTy ts es).ClosedAt 0 ((Capture.empty.extendMany ws).values.length+0)
    rw [Capture.extendMany_values]
    simpa only [Comp.substTy,Capture.empty,Capture.values,List.length_append,List.length_map,
      List.length_reverse,List.length_nil,Nat.add_zero,←hws] using hbody'.1
  · have hvscope := hranges.1.view
    rw [hv] at hvscope
    exact ⟨⟨Capture.rangesClosed_empty_scope.extendMany_scope hvscope.2,
      Comp.RangesScoped.substTyAt _ hbody.rangesScoped 0 ts es hvscope.1.1 hvscope.1.2.1⟩,
      ranges_markPush hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.fun_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.fun_step_ranges {P B σ Eb q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.fun_step_ranges hP hPB hB h hv hd hws hts hes)

theorem StateTyE.fun_step {P B σ Eb q k μ f d ts es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.fun_step_ranges (rs := []) hP hPB hB hv hd hws hts hes

/-- 範囲を具体化し、型・行を代入したメソッド本体への遷移と保存。 -/
theorem StateTyR.method_step_ranges {P B σ Eb A q k μ i us vs rsI name ss es ws rs id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws (List.map RangeIx.fixed rs))
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyR P B σ Eb A
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hvscope := hranges.1.view
  rw [hv] at hvscope
  have huranges := Comp.RangesScoped.method_dict_types hvscope
  have hcode := hq.method_view_typed_ranges (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hvg : (Val.dict i us vs (List.map RangeIx.fixed rsI)).Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_self)
  have hgv : ∀ v ∈ vs, v.Ground := fun v hv => hvg.2.1.member hv
  have hgw : ∀ v ∈ ws, v.Ground := by
    intro v hm; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hm
  obtain ⟨id',cd',ms',body',r,g,hi',hc',hm',hb',hdst,hle,hcov⟩ :=
    hcode.method_apply_all_ranges hP hPB hB hs rfl rfl rfl rfl rfl hgv hgw huranges
  cases Option.some.inj (hi'.symm.trans hid)
  cases Option.some.inj (hc'.symm.trans hcl)
  cases Option.some.inj (hm'.symm.trans hm)
  cases Option.some.inj (hb'.symm.trans hbody)
  obtain ⟨id0,cl0,cd0,ms0,τ,hi0,hc0,hm0,hcls0,_,_,inp,_,_,hfit,hI⟩ := hcode.method_body_input_ranges rfl huranges
  cases Option.some.inj (hi0.symm.trans hid)
  subst cl0
  cases Option.some.inj (hc0.symm.trans hcl)
  cases Option.some.inj (hm0.symm.trans hm)
  have hsrc := (hP.impls i id hid).2.2.2.2.2.2 cd name ms body hcl hm hbody
  have hsrcR := (hsrc.substR hI.1 hI.2.2).instR hfit.1 hfit.2.2
  have hsrc' : ((body.substR ms.rkinds.length rsI).instR rs).SourceScoped 0 (0+(ss++us).length) ms.neffs (id.dictTys.length+ms.params.length) := by
    simpa only [List.length_append,hss,hus,Nat.zero_add] using hsrcR
  have hscope := hsrc'.runtime_inst inp.typeWF inp.rowWF inp.typeKinds.ordinary σ
  have hann := hdst.annotation
  have hr : Ty.Annotation P [] [] r := ⟨hann.wf.1,hann.sorted.1,hann.declared.1⟩
  obtain ⟨hdst,hsub⟩ := hdst.widen_atoms (he.covers.trans hcov)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hg : ∀ v ∈ vs++ws, v.Ground := by
    intro v hv; rcases List.mem_append.mp hv with hv | hv
    · exact hgv v hv
    · exact hgw v hv
  refine ⟨.E_Meth (rs := rs) (rsI := rsI) hv hid hbody hcl hm hws hvs hus hss hes,
    ⟨Ψ,some r,r,b,ε,_,hs,hdst,hsub,(ContTy.K_SubS hk hle).markPush hr,?_,?_,hkc.markPush,hμc,?_⟩⟩
  · have hvaw : adequateVals σ (vs++ws) := by
      have hav : adequateVals σ vs := hva.1
      have haw : adequateVals σ ws := hva.2
      have happ : ∀ (xs : List Val), adequateVals σ xs → adequateVals σ (xs++ws) := by
        intro xs
        induction xs with
        | nil => intro _; exact haw
        | cons v xs ih => intro hx; exact ⟨hx.1,ih hx.2⟩
      exact happ vs hav
    exact ⟨(show Capture.Adequate σ Capture.empty from trivial).extendMany hvaw,hscope.2⟩
  · refine ⟨(show Capture.Closed Capture.empty from trivial).extendMany hg,?_⟩
    change (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es).ClosedAt 0 ((Capture.empty.extendMany (vs++ws)).values.length+0)
    rw [Capture.extendMany_values]
    simpa only [Comp.substTy,Capture.empty,Capture.values,List.length_append,List.length_map,
      List.length_reverse,List.length_nil,Nat.add_zero,hvs,hws] using hscope.1
  · exact ⟨⟨Capture.rangesClosed_empty_scope.extendMany_scope
        (hvscope.1.2.1.append hvscope.2.2.2.1),
      Comp.RangesScoped.substTyAt ((body.substR ms.rkinds.length rsI).instR rs) hsrcR.rangesScoped 0 (ss++us) es inp.typeRanges inp.rowRanges⟩,
      ranges_markPush hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.method_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.method_step_ranges {P B σ Eb q k μ i us vs rsI name ss es ws rs id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws (List.map RangeIx.fixed rs))
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) (markPush k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.method_step_ranges hP hPB hB h hv hid hbody hcl hm hws hvs hus hss hes)

/-- 上位辞書への遷移はメソッドの範囲列を保つ。 -/
theorem StateTyR.super_step_ranges {P B σ Eb A q k μ v w name ss es ws rs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ))
    (hv : q.view = .meth v name ss es ws rs) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws rs)) k μ) ∧
      StateTyR P B σ Eb A (.run (Closure.pure (.meth w name ss es ws rs)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,ε,e,hs,hq,he,hk,had,hclosed,hkc,hμc,hranges⟩ := h
  have hcode := hq.method_view_typed_ranges (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : v.Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_self)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hvscope := hranges.1.view
  rw [hv] at hvscope
  obtain ⟨hdst,hwg,hwa,hts,hes⟩ :=
    hcode.method_super_aux_ranges hP hPB hB hs rfl rfl rfl rfl rfl hstep hg hva.1 hvscope.1
  have hixwf : ∀ ix ∈ rs, ix.WF 0 ∧ ∀ r, ix = .fixed r → r.WF := by
    obtain ⟨rs0,cl0,τ0,cd0,ms0,as0,a0,e0,hix,_,_,_,_,_,_,_,_,_,_,hfit,_,_⟩ :=
      hcode.inv_meth_ranges rfl
    rw [hix]
    intro ix hix
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hix
    exact ⟨hfit.2.2 r hr,fun t ht => by cases ht; exact (hfit.2.2 r hr).1⟩
  have hR := hk.return_annotation rfl
  have hdst' := ClosureTy.pure hdst hq.annotation
    (fun r hr => ⟨(hR r hr).wf,(hR r hr).declared⟩) hq.result_normal hq.return_normal
  have hwsc : Val.ClosedList 0 0 ws := by
    have hall : ∀ v ∈ ws, v.Ground := by
      intro v hv'; apply hq.view_read_ground hclosed; rw [hv]; exact List.mem_cons_of_mem _ hv'
    have hf : ∀ xs : List Val, (∀ v ∈ xs, v.Ground) → Val.ClosedList 0 0 xs := by
      intro xs; induction xs with
      | nil => intro _; trivial
      | cons v xs ih => intro hh; exact ⟨hh v List.mem_cons_self,ih (fun v hv => hh v (List.mem_cons_of_mem _ hv))⟩
    exact hf ws hall
  refine ⟨.E_Super hv hstep,⟨Ψ,R,a,b,ε,e,hs,hdst',he,hk,?_,?_,hkc,hμc,?_⟩⟩
  · exact ⟨trivial,hwa,hva.2⟩
  · exact ⟨trivial,hwg,hts,hes,hwsc,hixwf⟩
  · exact ⟨Closure.pure_rangesClosed ⟨superStep_ranges P hP v hvscope.1 w hstep,hvscope.2⟩,
      hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.super_step_ranges` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.super_step_ranges {P B σ Eb q k μ v w name ss es ws rs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth v name ss es ws rs) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws rs)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.meth w name ss es ws rs)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.super_step_ranges hP hPB hB h hv hstep)

theorem StateTyE.method_step {P B σ Eb q k μ i us vs rsI name ss es ws id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws)
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTyE P B σ Eb
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.method_step_ranges (rs := []) hP hPB hB hv hid hbody hcl hm hws hvs hus hss hes

theorem StateTyE.super_step {P B σ Eb q k μ v w name ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .meth v name ss es ws) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws)) k μ) ∧
      StateTyE P B σ Eb (.run (Closure.pure (.meth w name ss es ws)) k μ)
 := by
  exact h.super_step_ranges hP hPB hB hv hstep

theorem StateTy.let_step {P B σ q k μ m n} (hA : Builtins.ValueAssumptions P B)
    (h : StateTy P B σ (.run q k μ)) (hv : q.view = .letIn m n) :
    Step P B σ (.run q k μ) none
      (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) ∧
    StateTy P B σ (.run (.mk q.capture m) (.letF (.mk q.capture n) :: k) μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.let_step hA hs hv
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.return_step {P B σ q k μ n v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q (.letF n :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (n.apply [v]) k μ) ∧
      StateTy P B σ (.run (n.apply [v]) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.return_step hP hPB hB hs hview
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.mark_step {P B σ q k μ v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q (.mark :: k) μ)) (hview : q.view = .ret v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
      StateTy P B σ (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.mark_step hP hPB hB hs hview
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.fun_step_ranges {P B σ q k μ f d ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es (rs.map RangeIx.fixed)) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany ws) ((d.body.instR rs).substTy ts es)) (markPush k) μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.fun_step_ranges hP hPB hB hs hv hd hws hts hes
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.fun_step {P B σ q k μ f d ts es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .app (.fnRef f ts es) ws) (hd : P.defs f = some d)
    (hws : ws.length = d.params.length) (hts : ts.length = d.ntys) (hes : es.length = d.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany ws) (d.body.substTy ts es)) (markPush k) μ)
 := by
  simpa only [Comp.instR_nil] using h.fun_step_ranges (rs := []) hP hPB hB hv hd hws hts hes

theorem StateTy.method_step {P B σ q k μ i us vs rsI name ss es ws id cd ms body}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .meth (.dict i us vs (List.map RangeIx.fixed rsI)) name ss es ws)
    (hid : P.impls i = some id) (hbody : id.methods name = some body)
    (hcl : P.classes id.cls = some cd) (hm : cd.methods name = some ms)
    (hws : ws.length = ms.params.length) (hvs : vs.length = id.dictTys.length)
    (hus : us.length = id.tparams.length) (hss : ss.length = ms.tparams.length)
    (hes : es.length = ms.neffs) :
    Step P B σ (.run q k μ) none
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ) ∧
    StateTy P B σ
      (.run (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) (markPush k) μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.method_step hP hPB hB hs hv hid hbody hcl hm hws hvs hus hss hes
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

theorem StateTy.super_step {P B σ q k μ v w name ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTy P B σ (.run q k μ))
    (hv : q.view = .meth v name ss es ws) (hstep : v.superStep P = some w) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.meth w name ss es ws)) k μ) ∧
      StateTy P B σ (.run (Closure.pure (.meth w name ss es ws)) k μ)
 := by
  obtain ⟨hσ,Eb,hEb,hs⟩ := h
  obtain ⟨hst,hdst⟩ := StateTyE.super_step hP hPB hB hs hv hstep
  exact ⟨hst,hσ,Eb,hEb,hdst⟩

end
end Benitoite.Release.Refinement
