import Benitoite.Release.Refinement.AnnotationNormalizeTypingJudgments

/-! # 注釈の正規化と元の型

元の型を保つ値の補題と、注釈を正規化した型付けの補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace AnnotationNormalizeTyping

/-- 公開の値の補題では、元の型を保つ。通常変数と継続の型は正規化だけから戻さない。 -/
private theorem value_exact {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVQ P B Ψ Q C Γ Φ (v.mapRangesN RangeIx.rvar) a := by
  have hn := value_normal h hA hw (NormalMap.refl Γ)
  match h, hn with
  | .V_Var hi ho, hn => exact .V_Var hi ho
  | .V_Const hc, hn => exact .V_Const hc
  | .V_Lam hnames hf hs hb hd, hn => exact hn.convert (Ty.norm_idem _) ⟨hf,hs,hd⟩
  | .V_DependentLam ha hb, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Closure ha hr ht, hn => exact .V_Closure ha hr ht
  | .V_Fun hd hnames hr ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_Prim hb hr hnames ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_Op ho hnames hs hi hkr, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_OpR ho hnames hf hs hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_ExternalRef hd hf ha hi, hn => exact hn.convert (Ty.norm_idem _) hi.result
  | .V_ExternalHandle handle td hd hc hr hlen ha, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_PathBases hs, hn => exact .V_PathBases hs
  | .V_ScopePattern hf hc hk, hn => exact .V_ScopePattern hf hc hk
  | .V_Checked hk hc hr hrwf htw, hn => exact .V_Checked hk hc hr hrwf htw
  | .V_CheckedRequest hk hc ht hg hr hm hrwf, hn => exact .V_CheckedRequest hk hc ht hg hr hm hrwf
  | .V_CheckedAt ht hrwf, hn => exact .V_CheckedAt ht hrwf
  | .V_AtError hs, hn => exact .V_AtError hs
  | .V_Map hk hv hlen hs ha hb, hn =>
    exact hn.convert (Ty.norm_idem _) ⟨⟨ha.wf,hb.wf⟩,⟨ha.sorted,hb.sorted⟩,⟨ha.declared,hb.declared⟩⟩
  | .V_Set hv hs ha, hn => exact hn.convert (Ty.norm_idem _) ⟨ha.wf,ha.sorted,ha.declared⟩
  | .V_Dict hi hs ht hk hf htarget hv ha _, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Raise ha hot hoe hk, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_LocRef hl hd, hn => exact .V_LocRef hl hd
  | .V_LocLazy hl hd, hn => exact .V_LocLazy hl hd
  | .V_Bytes hb, hn => exact .V_Bytes hb
  | .V_Con hc hlen hk hf hv ha, hn => exact hn.convert (Ty.norm_idem _) ha
  | .V_Super hv hc hs hd, hn => exact .V_Super (value_exact hv hA hw) hc hs hd
  | .V_List hv hf hs hd, hn => exact hn.convert (Ty.norm_idem _) ⟨hf,hs,hd⟩
  | .V_Sub hv hl hf hs hd hvs hdc htv, hn =>
    exact .V_Sub (value_exact hv hA hw) (by rw [Ctx.scope_rangesV_eq]; exact hl) hf hs hd
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact value_exact (hvs y hy) hA hw)
      (VClaim.rangesV_norm hdc) (VClaim.rangesV_toTerm htv)
  | .V_Normal hv, hn => exact .V_Normal (value_exact hv hA hw)
  | .V_Refine hv hs ht hp hf he hd hpd hvs hdc htv, hn =>
    exact .V_Refine (value_exact hv hA hw) hs (by simpa only [Val.toTerm?_mapRangesN] using ht)
      hp hf (by rw [Ctx.scope_rangesV_eq]; exact he) hd hpd
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact value_exact (hvs y hy) hA hw)
      (VClaim.rangesV_norm hdc) (VClaim.rangesV_toTerm htv)
termination_by structural h

private theorem values_exact {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) as := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons (value_exact hv hA hw) (values_exact hs hA hw)

private theorem each_exact {P B Ψ Q C Γ Φ vs a}
    (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeEachQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) a := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons (value_exact hv hA hw) (each_exact hs hA hw)

private theorem values_types_normal {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
    HasTypeVsQ P B Ψ Q C Γ Φ vs (as.map Ty.norm) := by
  match h with
  | .nil => exact .nil
  | .cons hv hs => exact .cons hv.V_Normal (values_types_normal hs)

private theorem upSubst_identity (n : Nat) : upSubst n Val.var = Val.var := by
  funext i
  unfold upSubst
  split
  · rfl
  · simp only [Val.rename]
    congr 1
    omega

private theorem upLocal_identity (n : Nat) : upLocalSubst n LocalRef.bound = LocalRef.bound := by
  funext i
  unfold upLocalSubst
  split
  · rfl
  · simp only [LocalRef.rename]
    congr 1
    omega

private theorem local_identity (Ψ : StoreTy) (L : LocalCtx) :
    LocalSubstOk Ψ L Val.var LocalRef.bound L := by
  intro i k hi
  rw [substKind_var]
  exact (LocalRef.HasKind.bound hi).normal

private theorem local_many {Ψ L L'} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (n : Nat) :
    LocalSubstOk Ψ (localExtend n L) Val.var LocalRef.bound (localExtend n L') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [localExtend,Option.map_none,upSubst_identity,upLocal_identity]
      using ih.extend hw none

private theorem local_builder {Ψ L L'} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (k : BuilderKind) :
    LocalSubstOk Ψ (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L)
      Val.var LocalRef.bound (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k.norm)) L') := by
  simpa only [Option.map_some,substKind_var,upSubst_identity,upLocal_identity]
    using h.extend hw (some k)

private theorem local_apply {Ψ L L' r k} (h : LocalSubstOk Ψ L Val.var LocalRef.bound L')
    (hw : Ψ.WF) (hr : LocalRef.HasKind Ψ L r k) : LocalRef.HasKind Ψ L' r k.norm := by
  have ht := hr.subst hw h
  cases r <;> simpa only [LocalRef.subst,substKind_var] using ht

private theorem failure_body_context {P B Ψ Q C Γ Φ E R m a e L}
    (ha : Ty.Annotation P C Γ E)
    (h : HasTypeCQ P B Ψ Q (TypeCtx.valueParam::C) (failureContext Γ E) (liftMany 2 Φ) R m a e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeCQ P B Ψ Q (TypeCtx.valueParam::C) (failureContext Γ E.norm) (liftMany 2 Φ) R m a e L := by
  have hE : Ty.Annotation P (TypeCtx.valueParam::C) (Γ.shiftE 1) (shiftTypes 1 0 E) := by
    apply (TypeCtxMap.shiftEAt Γ 1 0).annotation (by simp) ha
    simpa only [shiftIndex_add,List.singleton_append,List.length_cons,List.length_nil] using
      TypeParamRenaming.prefix C [TypeCtx.valueParam]
  have hn := Ctx.Narrows.underNone (Ctx.Narrows.here (Φ := Φ)
    (Ty.LeQ.convert (Ty.norm_idem _)) hE.norm.wf hE.wf hE.sorted hE.declared)
  have heq : liftMany 2 Φ = (Φ.map Pred.lift).map Pred.lift := rfl
  have hm : Ctx.Narrows P (TypeCtx.valueParam::C)
      (failureContext Γ E) (liftMany 2 Φ) (failureContext Γ E.norm) (liftMany 2 Φ) := by
    simpa only [failureContext,Ty.norm_shiftTypes,heq] using hn
  exact h.narrow hA.toValueAssumptions hw hm

private theorem builder_result_annotation {P C Γ k} (ha : Ty.Annotation P C Γ k.contents)
    (op : BuilderOp) : Ty.Annotation P C Γ (op.resultType k) := by
  cases op with
  | copy => exact ha
  | length | append | appendAll => exact ⟨trivial,trivial,trivial⟩

mutual
  private theorem comp_exact {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeCQ P B Ψ Q C Γ Φ R (m.mapRangesN RangeIx.rvar) a e L' := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      simp only [Comp.mapRangesN,BuilderKind.mapRangesN_rvar]
      exact .C_BuilderLet (by rw [kind_contents_norm]; exact ha.norm)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (comp_exact hb hA hw (local_builder hL hw kind)) hd
    | .C_BuilderOp (kind := kind) (op := op) (ref := ref) (args := args) ha hk hr hv =>
      have hh := HasTypeCQ.C_BuilderOp (kind := kind.norm) (R := R) (Δ := L')
        (by rw [kind_contents_norm]; exact ha.norm)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (local_apply hL hw hr) (by rw [kind_parameters_norm]; exact values_types_normal (values_exact hv hA hw))
      have hann := builder_result_annotation ha op
      have ht : HasTypeCQ P B Ψ Q C Γ Φ R
          (.builderOp kind.norm op ref (Val.mapRangesListN RangeIx.rvar args)) (op.resultType kind).norm Eff.empty L' := by
        simpa only [kind_result_norm] using hh
      simpa only [Comp.mapRangesN,BuilderKind.mapRangesN_rvar] using ht.convert (Ty.norm_idem _) hann
    | .C_Return hv => exact .C_Return (value_exact hv hA hw)
    | .C_Let hb hn hd =>
      exact .C_Let (comp_exact hb hA hw hL)
        (comp_exact hn hA hw (local_many hL hw 1)) hd
    | .C_App hv hs => exact .C_App (value_exact hv hA hw) (values_exact hs hA hw)
    | .C_DependentApp hv hs => exact .C_DependentApp (value_exact hv hA hw) (telArgs_exact hs hA hw)
    | .C_If hv ht hb hn =>
      exact .C_If (value_exact hv hA hw) (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (comp_exact hb hA hw hL) (comp_exact hn hA hw hL)
    | .C_Match hv ho hs hd hex =>
      exact .C_Match (value_exact hv hA hw)
        (fun t ht => ⟨by simpa only [Val.toTerm?_mapRangesN] using (ho t ht).1,(ho t ht).2⟩)
        (arms_exact hs hA hw hL) hd (by simpa only [unguarded_normalize] using hex)
    | .C_Lazy hb ha => exact .C_Lazy (comp_exact hb hA hw.hide (local_identity _ _)) ha
    | .C_Escape hv ha => exact .C_Escape (value_exact hv hA hw) ha
    | .C_Use hv hr hb he => exact .C_Use (value_exact hv hA hw) hr (comp_exact hb hA hw hL) he
    | .C_Handle hb he hs =>
      exact .C_Handle (comp_exact hb hA hw hL) (by simpa only [handled_normalize] using he)
        (clauses_exact hs hA hw hL)
    | .C_Handle_Fail hb he hf hs =>
      exact .C_Handle_Fail (comp_exact hb hA hw hL)
        (by simpa only [Eff.singleFail,Ty.norm_idem] using he) hf (failure_exact hs hA hw hL)
    | .C_Resume hi hv hd => exact .C_Resume hi (value_exact hv hA hw) hd
    | .C_ResumeL hl hv hd => exact .C_ResumeL hl (value_exact hv hA hw) hd
    | .C_ResumeNorm hi hv hd => exact .C_ResumeNorm hi (value_exact hv hA hw) hd
    | .C_ResumeLNorm hl hr hv hd => exact .C_ResumeLNorm hl hr (value_exact hv hA hw) hd
    | .C_Normal hb => exact .C_Normal (comp_exact hb hA hw hL)
    | .C_Meth (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hkr =>
      have hi' := hi.norm_images
      simp only [Ty.normTys_eq_map,List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_Meth (Δ := L') (R := R) (value_normal hv hA hw (.refl Γ))
        hc hms hn (satAll_norm hs) hi' (methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha)
        (values_normal hvs hA hw (.refl Γ)) hann.norm hkr
      obtain ⟨_,hat,hae⟩ := Tel.arguments_normal ha
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,List.map_nil,hat,hae] using hh
    | .C_MethR (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hf =>
      have hi' := hi.norm_images
      simp only [Ty.normTys_eq_map,List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_MethR (Δ := L') (R := R) (value_normal hv hA hw (.refl Γ))
        hc hms hn (satAll_norm hs) hi' (methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha)
        (values_normal hvs hA hw (.refl Γ)) hann.norm hf
      obtain ⟨_,hat,hae⟩ := Tel.arguments_normal ha
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,List.map_cons,mapIx,
        List.map_map,Function.comp_def,hat,hae] using hh
    | .C_External (ts := ts) hd hf ha hs =>
      have hh := HasTypeCQ.C_External (Δ := L') (R := R) hd hf (ha.map hf Ty.norm) (by
        change HasTypeTelArgsQ P B Ψ Q C Γ Φ _ (instantiatedTel _ (ts.map Ty.norm) []) _ _
        rw [instTel_norm_nil]
        exact telArgs_exact hs hA hw)
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun] using hh
    | .C_IssuePathBases b sg hs hk he hp hr hf => exact .C_IssuePathBases b sg hs hk he hp hr hf
    | .C_CheckAt (shape := shape) (bases := bases) ha =>
      have hh := HasTypeCQ.C_CheckAt (R := R) (Δ := L') (atCall_exact ha hA hw)
      cases ha with
      | mk hs hk hb hp ht hv hi hr | text hs hk hb hp ht hv hi hr =>
        have herr : shape.errorType.norm = shape.errorType := by rw [hs.errorType_eq]; rfl
        cases bases <;> simpa only [Comp.mapRangesN,Ty.mapRanges_rvar,herr,Val.normAnnotations,
          Option.map_some,Option.map_none,mapIx_id] using hh
    | .C_Sub hb hl he hf hs hd hvs hdc htv =>
      exact .C_Sub (comp_exact hb hA hw hL) (by rw [Ctx.scope_rangesV_eq]; exact hl) he hf hs hd
        (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact value_exact (hvs y hy) hA hw)
        (VClaim.rangesV_norm hdc) (VClaim.rangesV_toTerm htv)
    | .C_Eff hb he => exact .C_Eff (comp_exact hb hA hw hL) he

  private theorem telArgs_exact {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      HasTypeTelArgsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) t a e := by
    match h with
    | .done ha => exact .done ha
    | .param (v := v) ha hv hs =>
      refine .param ha (value_exact hv hA hw) ?_
      have he : Tel.argumentsEnv (v.mapRangesN RangeIx.rvar) = Tel.argumentsEnv v := by
        rw [argumentsEnv_eq,argumentsEnv_eq,Val.toTerm?_mapRangesN]
      rw [he]
      exact telArgs_exact hs hA hw

  private theorem telBody_exact {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      TelBodyTy P B Ψ Q C Γ Φ t (body.mapRangesN RangeIx.rvar) := by
    match h with
    | .done hb => exact .done (comp_exact hb hA hw (local_identity _ _))
    | .param hb => exact .param (telBody_exact hb hA hw)

  private theorem arms_exact {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeArmsQ P B Ψ Q C Γ Φ R obs (Arm.mapRangesListN RangeIx.rvar arms) a b e L' := by
    match h with
    | .nil ha => exact .nil ha
    | .plain (δ := delta) hp hl hf hx hb hs =>
      exact .plain hp hl hf hx (comp_exact hb hA hw (local_many hL hw delta.length)) (arms_exact hs hA hw hL)
    | .guarded (δ := delta) hp hl hf hx ha hg hb hs =>
      exact .guarded hp hl hf hx ha (comp_exact hg hA hw (local_many hL hw delta.length))
        (comp_exact hb hA hw (local_many hL hw delta.length)) (arms_exact hs hA hw hL)

  private theorem clauses_exact {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasTypeClausesQ P B Ψ Q C Γ Φ R eb (Clause.mapRangesListN RangeIx.rvar cs) t e L' := by
    match h with
    | .nil => exact .nil
    | .cons hc hn hN hK hf hb hs =>
      simp only [Clause.mapRangesListN,liftRanges_rvar]
      exact .cons hc hn hN hK hf (comp_exact hb hA hw.hide (local_identity _ _)) (clauses_exact hs hA hw hL)
    | .consRanges hd hl hn hN hK hf hb hs =>
      simp only [Clause.mapRangesListN,liftRanges_rvar]
      refine .consRanges hd hl hn hN hK hf ?_ (clauses_exact hs hA hw hL)
      intro us hu
      simpa only [Comp.mapRangesN_rvar_instR] using
        comp_exact (hb us hu) hA hw.hide (local_identity _ _)

  private theorem failure_exact {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {L'}
      (_hL : LocalSubstOk Ψ L Val.var LocalRef.bound L') :
      HasFailureClause P B Ψ Q C Γ Φ E.norm R (Clause.mapRangesListN RangeIx.rvar cs) t e L' := by
    match h with
    | .one ha ht he hb =>
      simp only [Clause.mapRangesListN,Ty.mapRanges_rvar]
      exact .one ha.norm ht he (failure_body_context ha
        (comp_exact hb hA hw.hide (local_identity _ _)) hA hw.hide)

  private theorem atCall_exact {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
      AtCallAdmissible P B Ψ Q C Γ Φ kind name shape (bases.map Val.normAnnotations)
        (pattern.mapRangesN RangeIx.rvar) (input.mapRangesN RangeIx.rvar) index := by
    match h with
    | .mk hs hk hb hp ht hv hi hr =>
      refine .mk hs hk ?_ (value_exact hp hA hw) ht (value_exact hv hA hw) hi hr
      intro v he
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
      exact value_exact (hb b hb') hA hw
    | .text hs hk hb hp ht hv hi hr =>
      refine .text hs hk ?_ (value_exact hp hA hw) ht (value_exact hv hA hw) hi hr
      intro v he
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
      exact value_exact (hb b hb') hA hw
end

end AnnotationNormalizeTyping

/-- 型・値文脈と結果の型を保つ注釈の正規化。 -/
theorem HasTypeVQ.normAnnotations {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVQ P B Ψ Q C Γ Φ v.normAnnotations a :=
  AnnotationNormalizeTyping.value_exact h hA hw

theorem HasTypeVsQ.normAnnotations {P B Ψ Q C Γ Φ vs as}
    (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeVsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) as :=
  AnnotationNormalizeTyping.values_exact h hA hw

theorem HasTypeEachQ.normAnnotations {P B Ψ Q C Γ Φ vs a}
    (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeEachQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) a :=
  AnnotationNormalizeTyping.each_exact h hA hw

/-- return・値文脈・経路条件・局所文脈と、結果の型・効果を保つ。 -/
theorem HasTypeCQ.normAnnotations {P B Ψ Q C Γ Φ R m a e L}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeCQ P B Ψ Q C Γ Φ R m.normAnnotations a e L :=
  AnnotationNormalizeTyping.comp_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem HasTypeTelArgsQ.normAnnotations {P B Ψ Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeTelArgsQ P B Ψ Q C Γ Φ (Val.mapRangesListN RangeIx.rvar vs) t a e :=
  AnnotationNormalizeTyping.telArgs_exact h hA hw

theorem TelBodyTy.normAnnotations {P B Ψ Q C Γ Φ t body}
    (h : TelBodyTy P B Ψ Q C Γ Φ t body)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    TelBodyTy P B Ψ Q C Γ Φ t body.normAnnotations :=
  AnnotationNormalizeTyping.telBody_exact h hA hw

/-- 依存ラムダの注釈に合わせ、依存列と終端のreturn契約も正規化する。 -/
theorem TelBodyTy.normAnnotations_norm {P B Ψ Q C Γ Φ t body}
    (h : TelBodyTy P B Ψ Q C Γ Φ t body)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    TelBodyTy P B Ψ Q C Γ Φ t.norm body.normAnnotations :=
  AnnotationNormalizeTyping.telBody_normal h hA hw (AnnotationNormalizeTyping.NormalMap.refl Γ)

theorem HasTypeArmsQ.normAnnotations {P B Ψ Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs (Arm.mapRangesListN RangeIx.rvar arms) a b e L :=
  AnnotationNormalizeTyping.arms_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem HasTypeClausesQ.normAnnotations {P B Ψ Q C Γ Φ R eb cs t e L}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasTypeClausesQ P B Ψ Q C Γ Φ R eb (Clause.mapRangesListN RangeIx.rvar cs) t e L :=
  AnnotationNormalizeTyping.clauses_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

/-- fail節の構文に書かれた型を正規化するため、判断の失敗型も正規化する。 -/
theorem HasFailureClause.normAnnotations {P B Ψ Q C Γ Φ E R cs t e L}
    (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    HasFailureClause P B Ψ Q C Γ Φ E.norm R (Clause.mapRangesListN RangeIx.rvar cs) t e L :=
  AnnotationNormalizeTyping.failure_exact h hA hw (AnnotationNormalizeTyping.local_identity Ψ L)

theorem AtCallAdmissible.normAnnotations {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
    (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) :
    AtCallAdmissible P B Ψ Q C Γ Φ kind name shape (bases.map Val.normAnnotations)
      pattern.normAnnotations input.normAnnotations index :=
  AnnotationNormalizeTyping.atCall_exact h hA hw

/-- 範囲について閉じた値は、任意の範囲列による具体化の後も同じ型を持つ。 -/
theorem HasTypeVQ.instR_closed {P B Ψ Q C Γ Φ v a}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hc : v.RangesScoped 0) (rs : List RangeExpr) :
    HasTypeVQ P B Ψ Q C Γ Φ (v.instR rs) a := by
  by_cases he : rs = []
  · subst rs; exact h
  · rw [hc.instR_eq_normAnnotations he]
    exact h.normAnnotations hA hw

end
end Benitoite.Release.Refinement
