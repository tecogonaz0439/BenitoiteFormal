import Benitoite.Release.Refinement.ValueInversion
import Benitoite.Release.Refinement.TypeSubstMain
import Benitoite.Release.Refinement.RangeSourceProperties
import Benitoite.Release.Refinement.RangeValueShift

/-! # 関数・メソッド・通常節・失敗節の本体への型置換の適用 -/
namespace Benitoite.Release.Refinement

theorem CaptureContextRegular.empty (P : Program) (C : TypeCtx) : CaptureContextRegular P C [] := ⟨by intro i a hi; simp at hi,by intro i a hi; simp at hi⟩

theorem CaptureContextRegular.bindParams_empty {P C ps}
    (ha : TypeAnnotations P C [] ps) : CaptureContextRegular P C (bindParams [] ps) := by
  have hx (i : Nat) (a : Ty) (hi : (bindParams [] ps)[i]? = some (some a)) :
      Ty.Annotation P C (bindParams [] ps) a := by
    have hm : some a ∈ bindParams [] ps := List.mem_of_getElem? hi
    simp only [bindParams,List.map_nil,List.append_nil,List.mem_map,List.mem_reverse] at hm
    obtain ⟨b,hb,he⟩ := hm
    cases he
    exact (ShiftMap.outer [] ps).annotation (ha b hb)
  exact ⟨fun i a hi => (hx i a hi).wf.capture,
    fun i a hi => ⟨(hx i a hi).sorted.capture,(hx i a hi).declared.capture⟩⟩

theorem hideBuilders_idem (Ψ : StoreTy) : hideBuilders (hideBuilders Ψ) = hideBuilders Ψ := by
  funext l
  simp only [hideBuilders]
  cases h : Ψ l with
  | none => rfl
  | some x => cases x <;> rfl

/-- 範囲の具体化を含む参照から、本体へ渡す型と行の条件を取り出す。 -/
theorem HasTypeVQ.fun_body_input_ranges {P B Ψ Q C Γ Φ v a f ts es rs d}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hC : C = []) (hΓ : Γ = [])
    (hv : v = .fnRef f ts es (rs.map RangeIx.fixed)) (hd : P.defs f = some d) :
    d.RangeAdmissible rs ∧
    SignatureInstance P [] [] (d.instTel rs) (TypeCtx.kinds d.tparams) ts es ∧
    Admissible B [] 0 (TypeCtx.constraints d.tparams) d.neffs
      (Qsig d.params d.ret d.eff) Q ts es d.eff := by
  obtain ⟨d',u,rs',hrs,hr,hl,_,ha,hi,_,_⟩ := h.inv_fnRef_ranges hv
  have he : rs = rs' := by
    have hc := congrArg closedRanges hrs
    simpa only [closedRanges_fixed, Option.some.injEq] using hc
  subst rs'
  cases hC; cases hΓ
  cases Option.some.inj (hl.symm.trans hd)
  exact ⟨hr,hi,ha⟩

theorem HasTypeVQ.fun_body_input {P B Ψ Q C Γ Φ v a f ts es d}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hC : C = []) (hΓ : Γ = []) (hv : v = .fnRef f ts es)
    (hd : P.defs f = some d) :
    SignatureInstance P [] [] d.tel (TypeCtx.kinds d.tparams) ts es ∧
    Admissible B [] 0 (TypeCtx.constraints d.tparams) d.neffs (Qsig d.params d.ret d.eff) Q ts es d.eff := by
  obtain ⟨d',u,hl,_,ha,hi,_,_⟩ := h.inv_fnRef hv
  cases hC; cases hΓ
  cases Option.some.inj (hl.symm.trans hd)
  exact ⟨hi,ha⟩

/-- 関数本体の範囲を閉じた後、型と行を具体化する。 -/
theorem type_subst_fun_body_ranges {P B Ψ Φ0 callerTy f d ts es rs}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P)
    (hd : P.defs f = some d)
    (hcall : HasTypeVQ P B Ψ Qempty [] [] Φ0
      (.fnRef f ts es (rs.map RangeIx.fixed)) callerTy) :
    TelBodyTy P B StoreTy.empty Qempty [] [] []
      (Tel.substAt 0 ts es (d.instTel rs)) ((d.body.instR rs).substTy ts es) := by
  obtain ⟨hr,hi,ha⟩ := hcall.fun_body_input_ranges rfl rfl rfl hd
  have wt := hf.2.1.defs f d hd
  have inp : ClosedTypeSubstInput P B d.tparams [] [] ts es :=
    {toTypeSubstInput := hi.closedInput ha.types,context := CaptureContextRegular.empty P d.tparams}
  have hq : RowTransport (QTel d.tel) Qempty es := by
    rw [Def.QTel_eq_Qsig d wt.1]
    exact ha.noFailRows
  have hb := wt.2.2.2.instR hr
  have hempty : rangeCtx rs [] = [] := by cases rs <;> simp [rangeCtx,Ctx.mapRanges,Ctx.rawMapRanges]
  rw [hempty] at hb
  change TelBodyTy P B StoreTy.empty (QTel d.tel) d.tparams [] [] (d.instTel rs) (d.body.instR rs) at hb
  have hc := (hf.1.defs f d hd).2.2.instR hr.1 hr.2.2
  exact type_subst_body ⟨hf.1,hf.2.1,hf.2.2,StoreTy.WF.empty⟩ inp
    (Or.inr ⟨0,d.ntys,d.neffs,d.params.length,hc⟩) hq hb

theorem type_subst_fun_body {P B Ψ Φ0 callerTy f d ts es}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P)
    (hd : P.defs f = some d)
    (hcall : HasTypeVQ P B Ψ Qempty [] [] Φ0 (.fnRef f ts es) callerTy) :
    TelBodyTy P B StoreTy.empty Qempty [] [] [] (Tel.substAt 0 ts es d.tel) (d.body.substTy ts es) := by
  simpa only [Def.instTel_nil, Comp.instR_nil] using type_subst_fun_body_ranges (rs := []) hf hd hcall

/-- 実装の辞書引数は型変数だけからなり、自由な範囲変数を含まない。 -/
theorem ImplDecl.dictTys_rangesScoped (id : ImplDecl) :
    ∀ a ∈ id.dictTys, a.RangesScoped 0 := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  trivial

/-- メソッドの辞書文脈は、メソッド自身の範囲具体化によって変わらない。 -/
theorem ImplDecl.method_context_range_fixed (id : ImplDecl) (n : Nat) (rs : List RangeExpr) :
    rangeCtx rs (bindParams [] (id.dictTys.map (Ty.shift n 0))) =
      bindParams [] (id.dictTys.map (Ty.shift n 0)) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [rangeCtx, Ctx.mapRanges, bindParams, List.map_nil,
      List.append_nil, List.map_reverse, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simp [Ty.shift, Ty.bind, Ty.rawBind, Ty.norm, Ty.rawMapRanges, Ty.mapRanges,
      SubstEnv.shiftTypes, Ty.shiftV, shiftIndex]

/-- 閉じた実装の頭の代入は、メソッド署名の範囲具体化と交換する。対象型は実装の範囲を具体化した後の型 `τ` である。 -/
theorem ImplDecl.method_tel_range_at (id : ImplDecl) (ms : MethSig) (rs : List RangeExpr) {τ : Ty}
    (h : τ.RangesScoped 0) :
    rangeTel rs (Tel.shiftV id.dictTys.length 0
      (Tel.bind (typeEnvAt ms.tparams.length [τ] []) ms.tel)) =
    Tel.shiftV id.dictTys.length 0
      (Tel.bind (typeEnvAt ms.tparams.length [τ] []) (ms.instTel rs)) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have hts : RangeFreeTys [τ] := by
      intro ρ
      simp only [List.map_cons, List.map_nil,
        Ty.rawMapRanges_eq_self_of_rangesScoped τ h ρ]
    have hes : RangeFreeEffs [] := by intro ρ; rfl
    change Tel.mapRanges (rangeAt 0 (r :: rs)) _ = _
    rw [Surface.OpenRangeRename.tel_mapRanges_shift,
      Tel.mapRanges_bindTypeEnvAt hts hes]
    rfl

theorem type_subst_method_body_ranges {P B Ψ Q Φ R a e L i us vs rsI name ss fs ws rs}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeCQ P B Ψ Q [] [] Φ R (.meth (.dict i us vs (rsI.map RangeIx.fixed)) name ss fs ws (rs.map RangeIx.fixed)) a e L)
    (hus : ∀ a ∈ us, a.RangesScoped 0) :
    ∃ id cl cd ms body,
      P.impls i = some id ∧ P.classes cl = some cd ∧ cd.methods name = some ms ∧
      id.cls = cl ∧ id.methods name = some body ∧
      TelBodyTy P B StoreTy.empty Q []
        ((bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))).bindTypes (typeEnvAt 0 (ss++us) fs)) []
        (Tel.substAt 0 (ss++us) fs (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [id.targetAt rsI] []) (ms.instTel rs))))
        (((body.substR ms.rkinds.length rsI).instR rs).substTy (ss++us) fs) := by
  obtain ⟨id,cl,cd,ms,τ,hl,hcl,hm,hcls,_,_,hi,_,hq,hfit,hI⟩ := hcall.method_body_input_ranges rfl hus
  have hwt := hf.2.1.impls i id hl
  rw [←hcls] at hcl
  obtain ⟨body,hbody,hn,hb⟩ := hwt.method_body_instR hcl hm hI hfit
  rw [ImplDecl.method_context_range_fixed] at hb
  rw [ImplDecl.method_tel_range_at id ms rs ((hf.1.impls i id hl).target_at_rangesScoped hI)] at hb
  have htypes : TypeAnnotations P (TypeCtx.values id.tparams) [] id.dictTys := hwt.choose_spec.2.2.2.2.1
  have hr : TypeParamRenaming (TypeCtx.values id.tparams)
      (ms.tparams ++ TypeCtx.values id.tparams) (shiftIndex ms.tparams.length 0) := by
    simpa only [List.nil_append,List.length_nil] using TypeParamRenaming.insert [] ms.tparams (TypeCtx.values id.tparams)
  have hdicts : TypeAnnotations P (ms.tparams ++ TypeCtx.values id.tparams) []
      (id.dictTys.map (Ty.shift ms.tparams.length 0)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have hm : TypeCtxMap ms.tparams.length 0 [] [] := ⟨rfl,by intro i a hi; simp at hi⟩
    have hh := hm.annotation (by simp [TypeCtx.values]; omega) (htypes a ha) hr
    simpa only [Ty.shift,Ty.bind,Ty.rawBind_shiftTypes] using hh.norm
  have inp : ClosedTypeSubstInput P B (ms.tparams ++ TypeCtx.values id.tparams) []
      (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) (ss++us) fs :=
    {toTypeSubstInput := hi,context := CaptureContextRegular.bindParams_empty hdicts}
  have hc : TypeSubstCode fs (fun nr nt ne nv => ((body.substR ms.rkinds.length rsI).instR rs).SourceScoped nr nt ne nv) :=
    Or.inr ⟨0,ms.tparams.length+id.tparams.length,ms.neffs,id.dictTys.length+ms.params.length,
      (((hf.1.impls i id hl).2.2.2.2.2.2 cd name ms body hcl hm hbody).substR hI.1 hI.2.2).instR hfit.1 hfit.2.2⟩
  refine ⟨id,id.cls,cd,ms,body,hl,hcl,hm,rfl,hbody,?_⟩
  have hq' : RowTransport (Qsig ms.params ms.ret ms.eff) Q fs := by
    rwa [MethSig.QTel_eq_Qsig ms hn] at hq
  exact type_subst_body ⟨hf.1,hf.2.1,hf.2.2.1,StoreTy.WF.empty⟩ inp hc hq' hb

theorem type_subst_method_body {P B Ψ Q Φ R a e L i us vs rsI name ss fs ws}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeCQ P B Ψ Q [] [] Φ R (.meth (.dict i us vs (rsI.map RangeIx.fixed)) name ss fs ws) a e L)
    (hus : ∀ a ∈ us, a.RangesScoped 0) :
    ∃ id cl cd ms body,
      P.impls i = some id ∧ P.classes cl = some cd ∧ cd.methods name = some ms ∧
      id.cls = cl ∧ id.methods name = some body ∧
      TelBodyTy P B StoreTy.empty Q []
        ((bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))).bindTypes (typeEnvAt 0 (ss++us) fs)) []
        (Tel.substAt 0 (ss++us) fs (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [id.targetAt rsI] []) ms.tel)))
        ((body.substR ms.rkinds.length rsI).substTy (ss++us) fs) := by
  simpa only [MethSig.instTel_nil, Comp.instR_nil] using
    type_subst_method_body_ranges (rs := []) hf hcall hus

theorem HasTypeVQ.op_body_input_ranges {P B Ψ Q C Γ Φ v a o ts ixs od}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hC : C = []) (hΓ : Γ = []) (hv : v = .op o ts ixs)
    (hl : P.ops o = some od) : TypeSubstInput P B (TypeCtx.values od.tparams) [] ts [] := by
  match h with
  | .V_Op (od := od') hl' _ hs hi hkr =>
    cases hC; cases hΓ; cases hv
    have hd : od' = od := Option.some.inj (hl'.symm.trans hl)
    subst od'
    apply SignatureInstance.closedInput (ts := ts) (es := []) (t := od.tel)
      (by simpa only [TypeCtx.kinds,TypeCtx.values,List.map_map,Function.comp_def,
        embedTParam,List.map_const'] using hi)
      (by simpa [TypeCtx.constraints,TypeCtx.values,Function.comp_def,embedTParam] using hs)
  | .V_OpR (od := od') (r := r) (rs := rs) hl' _ hfit hs hi =>
    cases hC; cases hΓ; cases hv
    have hd : od' = od := Option.some.inj (hl'.symm.trans hl)
    subst od'
    apply SignatureInstance.closedInput (ts := ts) (es := []) (t := od.instTel (r::rs))
      (by simpa only [TypeCtx.kinds,TypeCtx.values,List.map_map,Function.comp_def,
        embedTParam,List.map_const'] using hi)
      (by simpa [TypeCtx.constraints,TypeCtx.values,Function.comp_def,embedTParam] using hs)
  | .V_Sub hv' .. | .V_Normal hv' | .V_Refine hv' .. => exact hv'.op_body_input_ranges hC hΓ hv hl
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. |
    .V_Prim .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. |
    .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. |
    .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. |
    .V_List .. => cases hv
termination_by structural h

theorem HasTypeVQ.op_body_input {P B Ψ Q C Γ Φ v a o ts od}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hC : C = []) (hΓ : Γ = []) (hv : v = .op o ts)
    (hl : P.ops o = some od) : TypeSubstInput P B (TypeCtx.values od.tparams) [] ts [] := by
  exact h.op_body_input_ranges hC hΓ hv hl

theorem type_subst_op_body_ranges {P B Ψ Q Φ0 Γ Φ t e ts callerTy o od rs} {body : Comp} {R : Option Ty} {sg : OpSig}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeVQ P B Ψ Q [] [] Φ0 (.op o ts (rs.map RangeIx.fixed)) callerTy)
    (hd : P.ops o = some od) (hsg : sg = od.sigR rs)
    (hb : HasTypeCQ P B (hideBuilders Ψ) Q sg.tparams (sg.context Γ t e)
      (liftMany (sg.params.length+1) Φ)
      (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)) (body.instR rs)
      ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0)
      ((shiftRowsTypes sg.tparams.length 0 e).shiftV (sg.params.length+1) 0) []) :
    HasTypeCQ P B (hideBuilders Ψ) Q [] ((sg.context Γ t e).bindTypes (typeEnvAt 0 ts []))
      (liftMany (sg.params.length+1) Φ)
      ((R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)).map (Ty.substAt 0 ts []))
      ((body.instR rs).substTy ts [])
      (((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0).substAt 0 ts [])
      (Eff.substAt 0 ts [] ((shiftRowsTypes sg.tparams.length 0 e).shiftV (sg.params.length+1) 0)) [] := by
  subst sg
  have inp : TypeSubstInput P B (od.sigR rs).tparams [] ts [] := by
    simpa only [OpDecl.sigR_tparams] using hcall.op_body_input_ranges rfl rfl rfl hd
  exact S02Internal.substC (C0 := (od.sigR rs).tparams) (C1 := [])
    ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩ inp (Or.inl rfl)
    (by
      intro i hi
      constructor
      · rfl
      · intro j hj
        have he : j = i := by simpa [Eff.row,Eff.mem,Eff.test,Eff.atoms] using hj
        exact he ▸ hi) hb

theorem type_subst_op_body {P B Ψ Q Φ0 Γ Φ body t e ts callerTy o eb} {R : Option Ty} {sg : OpSig}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeVQ P B Ψ Q [] [] Φ0 (.op o ts) callerTy)
    (hselected : ClauseSig P B eb (.user o) sg)
    (hb : HasTypeCQ P B (hideBuilders Ψ) Q sg.tparams (sg.context Γ t e)
      (liftMany (sg.params.length+1) Φ)
      (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)) body
      ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0)
      ((shiftRowsTypes sg.tparams.length 0 e).shiftV (sg.params.length+1) 0) []) :
    HasTypeCQ P B (hideBuilders Ψ) Q [] ((sg.context Γ t e).bindTypes (typeEnvAt 0 ts []))
      (liftMany (sg.params.length+1) Φ)
      ((R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)).map (Ty.substAt 0 ts []))
      (body.substTy ts [])
      (((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0).substAt 0 ts [])
      (Eff.substAt 0 ts [] ((shiftRowsTypes sg.tparams.length 0 e).shiftV (sg.params.length+1) 0)) [] := by
  obtain ⟨S,_,hl,_⟩ := hselected
  simp only [opSigAt] at hl
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hl
  simpa only [OpDecl.sigR_nil,Comp.instR_nil] using
    type_subst_op_body_ranges (rs := []) (body := body) (Γ := Γ) (Φ := Φ) (t := t) (e := e) (R := R)
      hf hcall hd rfl (by simpa only [OpDecl.sigR_nil,Comp.instR_nil] using hb)

theorem type_subst_opfail_body {P B Ψ Q Φ0 Γ Φ T E0 Es callerTy body a e} {R : Option Ty}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeVQ P B Ψ Q [] [] Φ0 (.raise T E0) callerTy)
    (hTranges : T.RangesScoped 0)
    (hb : HasTypeCQ P B (hideBuilders Ψ) Q [TypeCtx.valueParam] (failureContext Γ Es) (liftMany 2 Φ)
      (R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)) body
      ((shiftTypes 1 0 a).shiftV 2 0) (Eff.shiftV 2 0 (shiftRowsTypes 1 0 e)) []) :
    HasTypeCQ P B (hideBuilders Ψ) Q [] ((failureContext Γ Es).bindTypes (typeEnvAt 0 [T] [])) (liftMany 2 Φ)
      ((R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)).map (Ty.substAt 0 [T] []))
      (body.substTy [T] []) (((shiftTypes 1 0 a).shiftV 2 0).substAt 0 [T] [])
      (Eff.substAt 0 [T] [] (Eff.shiftV 2 0 (shiftRowsTypes 1 0 e))) [] := by
  have base := fail_input hf.2.2.1 hcall hTranges
  exact S02Internal.substC (C0 := [TypeCtx.valueParam]) (C1 := []) ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.hide⟩
    base.toTypeSubstInput (Or.inl rfl)
    (by
      intro i hi
      constructor
      · rfl
      · intro j hj
        have he : j = i := by simpa [Eff.row,Eff.mem,Eff.test,Eff.atoms] using hj
        exact he ▸ hi) hb

theorem HasTypeClausesQ.findClause_body {P B Ψ Q Γ Φ Rs eb cs t ecs o c}
    (hcs : HasTypeClausesQ P B Ψ Q [] Γ Φ Rs eb cs t ecs [])
    (hc : findClause cs o = some c)
    (hzero : ∃ op n k body, c = .mk op n k body) :
    ∃ (sg : OpSig) (n k : Nat) (body : Comp), c = .mk o n k body ∧ ClauseSig P B eb o sg ∧
      HasTypeCQ P B (hideBuilders Ψ) Q sg.tparams (sg.context Γ t ecs)
        (liftMany (sg.params.length+1) Φ)
        (Rs.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)) body
        ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0)
        ((shiftRowsTypes sg.tparams.length 0 ecs).shiftV (sg.params.length+1) 0) [] := by
  induction cs with
  | nil => cases hc
  | cons x cs ih =>
    cases hcs with
    | cons hs hn hn1 hk hw hb hrest =>
      rename_i o' n' k' body' sg'
      simp only [findClause,List.find?_cons] at hc
      by_cases he : o' = o
      · subst he
        simp only [Clause.op,beq_self_eq_true,Option.some.injEq] at hc
        subst hc
        exact ⟨sg',n',k',body',rfl,hs,by simpa only [List.append_nil] using hb⟩
      · have hne : (Clause.op (Clause.mk o' n' k' body') == o) = false := by
          simp [Clause.op,he]
        simp only [hne] at hc
        exact ih hrest hc

    | consRanges hd hl hn hN hK hw hb hrest =>
      simp only [findClause,List.find?_cons] at hc
      split at hc
      · cases Option.some.inj hc
        obtain ⟨op,n,k,body,he⟩ := hzero
        cases he
      · exact ih hrest hc

/-- 空列の操作値の型付けから、その宣言の空の種類列を取り出す。 -/
theorem HasTypeVQ.op_empty_kinds {P B Ψ Q C Γ Φ v a o ts od}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hv : v = .op o ts)
    (hd : P.ops o = some od) : od.rkinds = [] := by
  match h with
  | .V_Op hl _ _ _ hk =>
    cases hv
    cases Option.some.inj (hl.symm.trans hd)
    exact hk
  | .V_Sub hh .. | .V_Normal hh | .V_Refine hh .. => exact hh.op_empty_kinds hv hd
  | .V_OpR .. | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. |
    .V_Prim .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. |
    .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. |
    .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. |
    .V_List .. => cases hv
termination_by structural h

/-- 選ばれた操作の空の種類列を明示した、束縛数0の節の互換系。 -/
theorem HasTypeClausesQ.findClause_body_of_wellFormed {P B Ψ Q Γ Φ Rs eb cs t ecs o c}
    (_hp : P.WellFormed) (hkinds : ∀ name od, o = .user name → P.ops name = some od → od.rkinds = [])
    (hcs : HasTypeClausesQ P B Ψ Q [] Γ Φ Rs eb cs t ecs [])
    (hc : findClause cs o = some c) :
    ∃ (sg : OpSig) (n k : Nat) (body : Comp), c = .mk o n k body ∧ ClauseSig P B eb o sg ∧
      HasTypeCQ P B (hideBuilders Ψ) Q sg.tparams (sg.context Γ t ecs)
        (liftMany (sg.params.length+1) Φ)
        (Rs.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)) body
        ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0)
        ((shiftRowsTypes sg.tparams.length 0 ecs).shiftV (sg.params.length+1) 0) [] := by
  induction cs with
  | nil => cases hc
  | cons x cs ih =>
    cases hcs with
    | cons hs hn hn1 hk hw hb hrest =>
      rename_i o' n' k' body' sg'
      simp only [findClause,List.find?_cons] at hc
      by_cases he : o' = o
      · subst he
        simp only [Clause.op,beq_self_eq_true,Option.some.injEq] at hc
        subst hc
        exact ⟨sg',n',k',body',rfl,hs,by simpa only [List.append_nil] using hb⟩
      · have hne : (Clause.op (Clause.mk o' n' k' body') == o) = false := by
          simp [Clause.op,he]
        simp only [hne] at hc
        exact ih hrest hc

    | consRanges hd hl hn hN hK hw hb hrest =>
      rename_i name od nr n k body
      simp only [findClause, List.find?_cons, Clause.op] at hc
      by_cases he : (.user name : OpRef) = o
      · have hnil := hkinds name od he.symm hd
        rw [hnil] at hl
        simp at hl
      · have hne : ((.user name : OpRef) == o) = false := by simp [he]
        simp only [hne] at hc
        exact ih hrest hc

theorem type_subst_e_op_site {P B Ψ Φ0 Γ Φ Rs ebs h t ecs o ts c callerTy}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeVQ P B Ψ Qempty [] [] Φ0 (.op o ts) callerTy)
    (hcs : HasTypeClausesQ P B (hideBuilders Ψ) Qempty [] Γ Φ Rs ebs h t ecs [])
    (hc : findClause h (.user o) = some c) :
    ∃ sg : OpSig, HasTypeCQ P B (hideBuilders Ψ) Qempty [] ((sg.context Γ t ecs).bindTypes (typeEnvAt 0 ts []))
      (liftMany (sg.params.length+1) Φ)
      ((Rs.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)).map (Ty.substAt 0 ts []))
      (c.body.substTy ts [])
      (((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length+1) 0).substAt 0 ts [])
      (Eff.substAt 0 ts [] ((shiftRowsTypes sg.tparams.length 0 ecs).shiftV (sg.params.length+1) 0)) [] := by
  have hkinds : ∀ name od, (.user o : OpRef) = .user name → P.ops name = some od → od.rkinds = [] := by
    intro name od he hd
    cases he
    exact hcall.op_empty_kinds rfl hd
  obtain ⟨sg,n,k,body,rfl,hs,hb⟩ := HasTypeClausesQ.findClause_body_of_wellFormed hf.1 hkinds hcs hc
  rw [hideBuilders_idem] at hb
  exact ⟨sg,type_subst_op_body hf hcall hs hb⟩

theorem type_subst_e_opfail_site {P B Ψ Φ0 Γ Φ Rs Es h t ecs T E0 E body callerTy}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF)
    (hcall : HasTypeVQ P B Ψ Qempty [] [] Φ0 (.raise T E0) callerTy)
    (hTranges : T.RangesScoped 0)
    (hcs : HasFailureClause P B (hideBuilders Ψ) Qempty [] Γ Φ Es Rs h t ecs [])
    (hh : h = [.fail E body]) :
    HasTypeCQ P B (hideBuilders Ψ) Qempty [] ((failureContext Γ Es).bindTypes (typeEnvAt 0 [T] [])) (liftMany 2 Φ)
      ((Rs.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)).map (Ty.substAt 0 [T] []))
      (body.substTy [T] []) (((shiftTypes 1 0 t).shiftV 2 0).substAt 0 [T] [])
      (Eff.substAt 0 [T] [] (Eff.shiftV 2 0 (shiftRowsTypes 1 0 ecs))) [] := by
  cases hcs with
  | one _ _ _ hb =>
    cases hh
    rw [hideBuilders_idem] at hb
    exact type_subst_opfail_body hf hcall hTranges hb

end Benitoite.Release.Refinement
