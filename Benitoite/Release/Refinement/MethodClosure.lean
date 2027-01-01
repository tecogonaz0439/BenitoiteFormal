import Benitoite.Release.Refinement.MethodTypeComposition
import Benitoite.Release.Refinement.ClosureCallInputs
import Benitoite.Release.Refinement.ComputationInputs

/-! # メソッド本体と辞書の捕捉（設計書 01-12「State typing with refinements」） -/
namespace Benitoite.Release.Refinement
noncomputable section

@[simp] theorem MethSig.instTel_names (ms : MethSig) (rs : List RangeExpr) :
    (ms.instTel rs).names = ms.tel.names := by
  cases rs with
  | nil => rfl
  | cons r rs => simp only [MethSig.instTel, Tel.instR, Tel.substRAt, Tel.mapRanges, Tel.names_norm, Tel.names_rawMapRanges]

theorem HasTypeCQ.method_apply_all_ranges {P B σ Ψ μ Q C Γ Φ R code a e L i us vs rsI name ss es ws rs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hs : StoreOk P B σ Ψ μ)
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code a e L)
    (hQ : Q = Qempty) (hC : C = []) (hΓ : Γ = []) (hΦ : Φ = [])
    (hc : code = .meth (.dict i us vs (rsI.map RangeIx.fixed)) name ss es ws (rs.map RangeIx.fixed))
    (hgv : ∀ v ∈ vs, v.Ground) (hgw : ∀ w ∈ ws, w.Ground)
    (huranges : ∀ a ∈ us, a.RangesScoped 0) :
    ∃ id cd ms body r g,
      P.impls i = some id ∧ P.classes id.cls = some cd ∧ cd.methods name = some ms ∧
      id.methods name = some body ∧
      ClosureTy P B Ψ [] (some r)
        (.mk (Capture.empty.extendMany (vs++ws)) (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) es)) r g ∧
      Ty.ScopedLe P B [] [] [] r a ∧ Eff.Covers [] [] e g
 := by
  subst Q C Γ Φ
  obtain ⟨rs',cl,τ,cd,ms,as,ar,ε,hix,hv,hcl,hm,hn,hsat,hi,hr,hargs,hws,ha,hfit,hle,hcov⟩ :=
    h.inv_meth_ranges hc
  have hrs : rs = rs' := by
    have hx := congrArg closedRanges hix
    simpa only [closedRanges_fixed,Option.some.injEq] using hx
  subst rs'
  obtain ⟨id,hl,hI,hcls,htarget,hvs,inp⟩ := Refinement.method_body_input hv hsat hi huranges
  have hss : ss.length = ms.tparams.length := by
    have hlen := hi.kinds.1
    simp only [TypeCtx.kinds,List.length_map,List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  have hus : us.length = id.tparams.length := by
    have hlen := inp.typeCount
    simp only [List.length_append,TypeCtx.values,List.length_map] at hlen
    omega
  obtain ⟨id',cl',cd',ms',body,hl',hcl',hm',hcls',hbody,hb⟩ :=
    type_subst_method_body_ranges ⟨hP,hPB,hB,hs.wf⟩
      (HasTypeCQ.meth_ranges (R := R) (Δ := []) hv hcl hm hn hsat hi hr hargs hws ha hfit) huranges
  have hid : id'=id := Option.some.inj (hl'.symm.trans hl)
  subst id'
  subst cl'
  have hcl0 : P.classes id.cls = some cd := hcls ▸ hcl
  have hcd : cd'=cd := Option.some.inj (hcl'.symm.trans hcl0)
  subst cd'
  have hms : ms'=ms := Option.some.inj (hm'.symm.trans hm)
  subst ms'
  have hmeta := hP.impls i id hl
  have hsrc := hmeta.target_at_source hI
  have hcomp := methodTel_comp (t := (ms.instTel rs)) (ss := ss) (us := us)
    (es := es) (target := id.targetAt rsI) (τ := τ) (by
    simpa only [Ty.WF,TypeCtx.kinds,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,hss] using hi.source)
    hus hsrc.1 hsrc.2.1 htarget
  rw [hss] at hcomp
  rw [tel_substAt_shiftV_closed inp.typeWF inp.rowWF,hcomp,
    Tel.shiftV_of_wf_zero hi.result.wf] at hb
  have hctx := method_dictionary_context hus hmeta.1 inp.typeWF inp.rowWF
  rw [hss] at hctx
  rw [hctx] at hb
  have hdict := open_values_annotation hs.wf hs.sorted hs.declared (CaptureContextRegular.empty P []) hvs
  have hvs' : HasTypeVsQ P B Ψ Qempty [] [] [] vs
      ((id.dictTys.map (Ty.subst us [])).map Capture.empty.closeTy) := by
    have hm : (id.dictTys.map (Ty.subst us [])).map Capture.empty.closeTy =
        id.dictTys.map (Ty.subst us []) := by
      conv => rhs; rw [←List.map_id (id.dictTys.map (Ty.subst us []))]
      apply List.map_congr_left
      intro t ht
      exact (Ty.subst_values_of_wf_zero (hdict t ht).wf Capture.empty.env).trans
        (by obtain ⟨ar,ha,rfl⟩ := List.mem_map.mp ht; exact Ty.norm_idem _)
    rw [hm]
    exact hvs
  have hcap := (CaptureOk.empty P B Ψ (some ar)).bindParams hdict hvs' hgv
  have ht : Ty.Annotation P [] (bindParams [] (id.dictTys.map (Ty.subst us [])))
      (.dependentFn (instantiatedTel (ms.instTel rs) (ss++[τ]) es)) :=
    hi.result.closed_context
  have hargs' := HasTypeTelArgsQ.of_arguments hargs hws hi.result (by simp [Ctx.WF]) (Tel.norm_idem _)
  have hargs'' : HasTypeTelArgsQ P B Ψ Qempty [] [] [] ws
      ((Capture.empty.extendMany vs).closeTel (instantiatedTel (ms.instTel rs) (ss++[τ]) es)) ar ε := by
    have htw : Tel.WF 0 0 0 (instantiatedTel (ms.instTel rs) (ss++[τ]) es) := hi.result.wf
    have heq : (Capture.empty.extendMany vs).closeTel (instantiatedTel (ms.instTel rs) (ss++[τ]) es) =
        instantiatedTel (ms.instTel rs) (ss++[τ]) es :=
      (Tel.bind_values_of_wf_zero htw _).trans (Tel.norm_idem _)
    rw [heq]
    exact hargs'
  have hcap' : CaptureOk P B Ψ (some ar)
      (bindParams [] (id.dictTys.map (Ty.subst us []))) [] (Capture.empty.extendMany vs) := by
    simpa only [liftMany_eq,List.map_nil] using hcap
  have hdst := TelBodyTy.capture_all hB.values StoreTy.WF.empty
    (show StoreTy.empty.Extends Ψ from fun _ _ h => by cases h) hcap' hb ht hargs'' hgw
  refine ⟨id,cd,ms,body,ar,ε,hl,hcl0,hm,hbody,?_,hle,hcov⟩
  simpa only [Capture.extendMany,List.foldl_append] using hdst

theorem HasTypeCQ.method_apply_all {P B σ Ψ μ Q C Γ Φ R code a e L i us vs rsI name ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hs : StoreOk P B σ Ψ μ)
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code a e L)
    (hQ : Q = Qempty) (hC : C = []) (hΓ : Γ = []) (hΦ : Φ = [])
    (hc : code = .meth (.dict i us vs (rsI.map RangeIx.fixed)) name ss es ws)
    (hgv : ∀ v ∈ vs, v.Ground) (hgw : ∀ w ∈ ws, w.Ground)
    (huranges : ∀ a ∈ us, a.RangesScoped 0) :
    ∃ id cd ms body r g,
      P.impls i = some id ∧ P.classes id.cls = some cd ∧ cd.methods name = some ms ∧
      id.methods name = some body ∧
      ClosureTy P B Ψ [] (some r)
        (.mk (Capture.empty.extendMany (vs++ws)) ((body.substR ms.rkinds.length rsI).substTy (ss++us) es)) r g ∧
      Ty.ScopedLe P B [] [] [] r a ∧ Eff.Covers [] [] e g
 := by
  simpa only [Comp.instR_nil] using method_apply_all_ranges (rs := []) hP hPB hB hs h hQ hC hΓ hΦ hc hgv hgw huranges

end
end Benitoite.Release.Refinement
