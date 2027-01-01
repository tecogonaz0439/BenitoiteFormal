import Benitoite.Release.Refinement.CoreScopeNormal

/-! # 注釈の正規化と型付け

正規化した注釈の下で型付けの判断が保たれることを、判断の相互の帰納法で示す。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace AnnotationNormalizeTyping

mutual
  theorem value_normal {P B Ψ Q C Γ Φ v a}
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ}
      (hm : NormalMap Γ Δ) :
      HasTypeVQ P B Ψ Q C Δ Φ (v.mapRangesN RangeIx.rvar) a.norm := by
    match h with
    | .V_Var hi ho =>
      obtain ⟨b,hb,he⟩ := hm.eq.lookup hi
      rw [he]
      exact .V_Normal (.V_Var hb ((Ty.ordinary_norm _).mp (he ▸ (Ty.ordinary_norm _).mpr ho)))
    | .V_Const (c := c) hc => exact (HasTypeVQ.V_Const hc).V_Normal
    | .V_Lam (ns := ns) (ps := ps) (r := r) (ε := e) hn hfw hs hb hd =>
      have ha : Ty.Annotation P C Δ (Ty.fn ns ps r e).norm := hm.annotation (B := B) ⟨hfw,hs,hd⟩
      simp only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map] at ha ⊢
      refine .V_Lam (by simpa only [NamesWF,Ty.normTys_eq_map,List.length_map] using hn) ha.wf ha.sorted ?_ ha.declared
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Comp.normAnnotations,
        List.length_map,Ty.norm_shiftV,Eff.norm_shiftV,Option.map_some,List.map_nil]
        using comp_normal hb hA hw.hide (hm.hide.params ps)
    | .V_DependentLam ha hb =>
      have hh := HasTypeVQ.V_DependentLam (hm.telAnnotation (B := B) ha)
        (telBody_normal hb hA hw.hide hm.hide)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Tel.mapRanges_rvar,Ty.norm,Ty.norm_foldFn,
        Tel.norm_idem] using hh.V_Normal
    | .V_Closure ha hr ht =>
      exact (HasTypeVQ.V_Closure (hm.eq.annotation (B := B) ha) hr ht).V_Normal
    | .V_Fun hd hn hr ha hi =>
      have ha' := admissible_norm ha
      have hh := HasTypeVQ.V_Fun (Ψ := Ψ) (Φ := Φ) hd hn hr
        (by simpa only [hm.eq.length,Ty.normTys_eq_map] using ha') (by simpa only [Ty.normTys_eq_map] using hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        Ty.normTys_eq_map,instTel_norm,mapIx,List.map_map,Function.comp_def]
        using hh.V_Normal
    | .V_Prim hb hr hn ha hi =>
      have hh := HasTypeVQ.V_Prim (Ψ := Ψ) (Φ := Φ) hb hr hn
        (by simpa only [hm.eq.length,Ty.normTys_eq_map] using ha.norm) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        Ty.normTys_eq_map,instTel_norm,mapIx,List.map_map,Function.comp_def]
        using hh.V_Normal
    | .V_Op ho hn hs hi hkr =>
      have hh := HasTypeVQ.V_Op (Q := Q) (Ψ := Ψ) (Φ := Φ) ho hn (satAll_norm hs) (hm.signature (B := B) hi) hkr
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,instTel_norm_nil] using hh.V_Normal
    | .V_OpR ho hn hf hs hi =>
      have hh := HasTypeVQ.V_OpR (Q := Q) (Ψ := Ψ) (Φ := Φ) ho hn hf (satAll_norm hs) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,List.map_cons,instTel_norm_nil,mapIx,List.map_map,
        Function.comp_def] using hh.V_Normal
    | .V_ExternalRef hd hf ha hi =>
      have hh := HasTypeVQ.V_ExternalRef (Q := Q) (Ψ := Ψ) (Φ := Φ) hd hf (ha.map hf Ty.norm) (hm.signature (B := B) hi)
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.normTys_eq_map,
        List.map_nil,instTel_norm_nil] using hh.V_Normal
    | .V_ExternalHandle (ts := ts) handle td hd hc hr hn ha =>
      simpa only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map] using
        HasTypeVQ.V_ExternalHandle (ts := ts.map Ty.norm) handle td hd hc hr
          (by simpa only [List.length_map] using hn)
          (by simpa only [Ty.norm,Ty.normTys_eq_map] using hm.annotation (B := B) ha)
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hf hc hk => exact .V_ScopePattern hf hc hk
    | .V_Checked hk hc hr hrwf htw => exact .V_Checked hk hc hr hrwf htw
    | .V_CheckedRequest hk hc ht hg hr hm hrwf => exact .V_CheckedRequest hk hc ht hg hr hm hrwf
    | .V_CheckedAt ht hrwf => exact .V_CheckedAt ht hrwf
    | .V_AtError hs => simpa only [Val.mapRangesN,hs.errorType_eq,atErrorType,Ty.norm,Ty.normTys] using HasTypeVQ.V_AtError hs
    | .V_List hv hf hs hd =>
      exact .V_List (each_normal hv hA hw hm) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (each_normal hk hA hw hm) (each_normal hv hA hw hm)
        (by simpa only [list_length] using hn) (by simpa only [Ty.norm_idem] using hs)
        (hm.annotation (B := B) ha) (hm.annotation (B := B) hb)
    | .V_Set hv hs ha =>
      exact .V_Set (each_normal hv hA hw hm) (by simpa only [Ty.norm_idem] using hs) (hm.annotation (B := B) ha)
    | .V_Dict (id := id) (ts := ts) (rs := rs) hi hs ht hk hf htarget hv ha hfit =>
      have hx := values_normal hv hA hw hm
      have he : (id.dictTys.map (Ty.subst ts [])).map Ty.norm = id.dictTys.map (Ty.subst (ts.map Ty.norm) []) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have he := (Ty.subst_norm_images_all a ts []).symm
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      rw [he] at hx
      have htarg : (id.targetAt rs).subst (ts.map Ty.norm) [] = ((id.targetAt rs).subst ts []).norm := by
        have he := Ty.subst_norm_images_all (id.targetAt rs) ts []
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar_fun,mapIx_id_fun,List.map_id,Ty.norm,htarg]
        using HasTypeVQ.V_Dict hi (satAll_norm hs) (fun a ha => by
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
          exact hm.annotation (B := B) (ht b hb)) (by simpa only [Ty.normTys_eq_map] using hk.norm)
          hf htarget hx (by simpa only [Ty.norm,htarg] using hm.annotation (B := B) ha) hfit
    | .V_Raise ha hot hoe hk =>
      have hh := hm.annotation (B := B) ha
      simpa only [Val.normAnnotations,Comp.normAnnotations,Val.mapRangesN,Ty.mapRanges_rvar,Ty.norm,norm_singleFail,Ty.normTys_eq_map,List.map_cons,List.map_nil,Ty.norm_idem]
        using HasTypeVQ.V_Raise hh ((Ty.ordinary_norm _).mpr hot) ((Ty.ordinary_norm _).mpr hoe) hk.norm
    | .V_LocRef hl hd => exact (HasTypeVQ.V_LocRef hl (hd.context (hm.eq.declaration (B := B)))).V_Normal
    | .V_LocLazy hl hd => exact (HasTypeVQ.V_LocLazy hl (hd.context (hm.eq.declaration (B := B)))).V_Normal
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con (cd := cd) (ts := ts) hc hn hk hf hv ha =>
      have hx := values_normal hv hA hw hm
      have he : (cd.args.map (Ty.subst ts [])).map Ty.norm = cd.args.map (Ty.subst (ts.map Ty.norm) []) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have he := (Ty.subst_norm_images_all a ts []).symm
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      rw [he] at hx
      simp only [Val.mapRangesN,Ty.mapRanges_rvar_fun,Ty.norm,Ty.normTys_eq_map]
      refine .V_Con hc (by simpa only [List.length_map,Ty.normTys_eq_map] using hn)
        (by simpa only [Ty.normTys_eq_map] using hk.norm) hf hx (by simpa only [Ty.norm,Ty.normTys_eq_map] using hm.annotation (B := B) ha)
    | .V_Super hv hc hs hd => exact .V_Super (value_normal hv hA hw hm) hc hs (hd.context (hm.eq.declaration (B := B))).norm
    | .V_Normal hv => simpa only [Ty.norm_idem] using value_normal hv hA hw hm
    | .V_Sub hv hl hf hs hd hvs hdc htv =>
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => value_normal (hvs x hx) hA hw hm) hdc htv
      exact .V_Sub (value_normal hv hA hw hm) (hm.le_scope hl) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared j1 j2 j3
    | .V_Refine hv hs ht hp hf he hd hpd hvs hdc htv =>
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => value_normal (hvs x hx) hA hw hm) hdc htv
      have hx := HasTypeVQ.V_Refine (value_normal hv hA hw hm) ((Ty.hasSort_norm _ _).mpr hs)
        (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (Pred.Sorted.sortMap hm.eq.sortMap hp (fun _ h => (Ty.hasSort_norm _ _).mpr h)
          (fun h => (Ty.ordinary_norm _).mpr h))
        (by simpa only [hm.eq.length] using hf)
        (hm.entails_scope he)
        (hd.context (hm.eq.declaration (B := B))).norm
        (by simpa only [Ty.substV,Ty.bind,SubstEnv.valuesOnly,←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_id,upValues_id,predBind_id] using hpd.bind_values (hm.eq.declaration (B := B)))
        j1 j2 j3
      simpa only [Ty.norm,Ty.norm_idem] using hx.V_Normal

  theorem values_normal {P B Ψ Q C Γ Φ vs as}
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeVsQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) (as.map Ty.norm) := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (value_normal hv hA hw hm) (values_normal hs hA hw hm)

  private theorem each_normal {P B Ψ Q C Γ Φ vs a}
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeEachQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) a.norm := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (value_normal hv hA hw hm) (each_normal hs hA hw hm)

  private theorem comp_normal {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeCQ P B Ψ Q C Δ Φ (R.map Ty.norm) (m.mapRangesN RangeIx.rvar) a.norm e.norm
        (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      have hx := comp_normal hb hA hw hm.none
      have ha' := hm.annotation (B := B) ha
      have hh := HasTypeCQ.C_BuilderLet (kind := kind.norm) (R := R.map Ty.norm)
        (by rw [kind_contents_norm]; exact ha')
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (by simpa only [norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_builder] using hx)
        (hd.context (hm.eq.declaration (B := B))).norm
      simpa only [Comp.normAnnotations,Comp.mapRangesN,BuilderKind.mapRangesN_rvar] using hh
    | .C_BuilderOp (kind := kind) (op := op) (ref := ref) (args := args) ha hk hr hv =>
      have hh := HasTypeCQ.C_BuilderOp (kind := kind.norm) (R := R.map Ty.norm)
        (by rw [kind_contents_norm]; exact hm.annotation (B := B) ha)
        (by simpa only [kind_contents_norm,Ty.normTys_eq_map,List.map_cons,List.map_nil] using hk.norm)
        (local_kind_norm hr) (by simpa only [kind_parameters_norm] using values_normal hv hA hw hm)
      simpa only [Comp.normAnnotations,Comp.mapRangesN,BuilderKind.mapRangesN_rvar,
        kind_result_norm,Eff.empty,Eff.norm,Ty.normTys,Order.sortUnique] using hh
    | .C_Return hv => exact .C_Return (value_normal hv hA hw hm)
    | .C_Let (a := x) hb hn hd =>
      exact .C_Let (comp_normal hb hA hw hm)
        (by simpa only [norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
          using comp_normal hn hA hw (hm.one x)) (hd.context (hm.eq.declaration (B := B))).norm
    | .C_App hv hs =>
      exact .C_App (value_normal hv hA hw hm) (by simpa only [Ty.normTys_eq_map] using values_normal hs hA hw hm)
    | .C_DependentApp (t := t) hv hs =>
      simpa only [Comp.mapRangesN,Ty.norm_idem,Eff.norm_idem,Ty.norm,Tel.norm_idem] using
        HasTypeCQ.C_DependentAppNorm (t := t.norm) (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
          (by simpa only [Ty.norm,Tel.norm_idem] using value_normal hv hA hw hm) (telArgs_normal hs hA hw hm)
    | .C_If hv ht hb hn =>
      exact .C_If (value_normal hv hA hw hm)
        (by simpa only [Val.toTerm?_mapRangesN] using ht)
        (comp_normal hb hA hw hm) (comp_normal hn hA hw hm)
    | .C_Match hv ho hs hd hex =>
      exact .C_Match (value_normal hv hA hw hm)
        (fun t ht => ⟨by simpa only [Val.toTerm?_mapRangesN] using (ho t ht).1,
          by obtain ⟨s,hs⟩ := (ho t ht).2; exact ⟨s,by simpa only [renEnv,id_eq,termBind_id] using Term.hasSort_termBind hs _ (hm.transport Φ).values (hm.transport Φ).references⟩⟩)
        (arms_normal hs hA hw hm) (hd.context (hm.eq.declaration (B := B))).norm
        (by rw [unguarded_normalize]; simpa only [substTyValues_var] using hex.subst_values Val.var)
    | .C_Lazy hb ha => exact .C_Lazy (comp_normal hb hA hw.hide hm.hide) (hm.annotation (B := B) ha)
    | .C_Escape hv ha => exact .C_Escape (value_normal hv hA hw hm) (hm.annotation (B := B) ha)
    | .C_Use hv hr hb he =>
      exact .C_Use (value_normal hv hA hw hm) hr (comp_normal hb hA hw hm)
        (by simpa only [eff_test_norm] using he)
    | .C_Handle hb he hs =>
      exact .C_Handle (comp_normal hb hA hw hm)
        (by simpa only [handled_normalize,Eff.sub_norm_left,union_norm_left] using he) (clauses_normal hs hA hw hm)
    | .C_Handle_Fail hb he hf hs =>
      simpa only [Comp.mapRangesN,norm_union] using HasTypeCQ.C_Handle_Fail
        (comp_normal hb hA hw hm) (by simpa only [Eff.sub_norm_left,union_norm_right,Eff.singleFail,Ty.norm_idem] using he) hf.norm (failure_normal hs hA hw hm)
    | .C_Resume (b := b) (t := t) (ε := e) (i := i) hi hv hd =>
      obtain ⟨b',t',e',hi'⟩ := hm.cont i b t e hi
      obtain ⟨other,ho,hn⟩ := hm.eq.lookup hi
      rw [hi'] at ho
      cases ho
      obtain ⟨hb,ht,he⟩ := Ty.cont.inj hn
      have hh := HasTypeCQ.C_ResumeNorm (R := R.map Ty.norm)
        (Δ := L.map (Option.map BuilderKind.norm)) hi'
        (hb ▸ value_normal hv hA hw hm) (ht ▸ (hd.context (hm.eq.declaration (B := B))).norm)
      simpa only [Comp.mapRangesN,Val.mapRangesN,←ht,←he] using hh
    | .C_ResumeNorm (b := b) (t := t) (ε := e) (i := i) hi hv hd =>
      obtain ⟨b',t',e',hi'⟩ := hm.cont i b t e hi
      obtain ⟨other,ho,hn⟩ := hm.eq.lookup hi
      rw [hi'] at ho
      cases ho
      obtain ⟨hb,ht,he⟩ := Ty.cont.inj hn
      have hh := HasTypeCQ.C_ResumeNorm (R := R.map Ty.norm)
        (Δ := L.map (Option.map BuilderKind.norm)) hi'
        (by simpa only [Ty.norm_idem,←hb] using value_normal hv hA hw hm)
        (by simpa only [←ht] using hd.context (hm.eq.declaration (B := B)))
      simpa only [Comp.mapRangesN,Val.mapRangesN,←ht,←he,Ty.norm_idem,Eff.norm_idem] using hh
    | .C_ResumeL hl hv hd =>
      exact .C_ResumeLNorm hl (by simp only [Option.map_map,Function.comp_def,Ty.norm_idem]) (value_normal hv hA hw hm)
        (hd.context (hm.eq.declaration (B := B))).norm
    | .C_ResumeLNorm hl hr hv hd =>
      simpa only [Comp.mapRangesN,Val.mapRangesN,Ty.norm_idem,Eff.norm_idem,Option.map_map,Function.comp_def] using
        HasTypeCQ.C_ResumeLNorm (Δ := L.map (Option.map BuilderKind.norm)) hl
          (by simpa only [Option.map_map,Function.comp_def,Ty.norm_idem] using hr)
          (by simpa only [Ty.norm_idem] using value_normal hv hA hw hm)
          (hd.context (hm.eq.declaration (B := B)))
    | .C_Normal hb => simpa only [Ty.norm_idem] using comp_normal hb hA hw hm
    | .C_Meth (ms := ms) (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hkr =>
      have hv' := value_normal hv hA hw hm
      have hi' := hm.signature (B := B) hi
      simp only [List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_Meth (Δ := L.map (Option.map BuilderKind.norm)) (R := R.map Ty.norm) hv' hc hms hn (satAll_norm hs) hi'
        (by simpa only [hm.eq.length] using methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha) (values_normal hvs hA hw hm) (hm.annotation (B := B) hann) hkr
      simpa only [Comp.normAnnotations,Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        List.map_nil] using hh
    | .C_MethR (ms := ms) (ss := ss) (τ := tau) hv hc hms hn hs hi hr ha hvs hann hf =>
      have hi' := hm.signature (B := B) hi
      simp only [List.map_append,List.map_cons,List.map_nil] at hi'
      have hh := HasTypeCQ.C_MethR (Δ := L.map (Option.map BuilderKind.norm)) (R := R.map Ty.norm) (value_normal hv hA hw hm) hc hms hn
        (satAll_norm hs) hi' (by simpa only [hm.eq.length] using methodRows_norm hr)
        (by
          rw [show ss.map Ty.norm ++ [tau.norm] = (ss ++ [tau]).map Ty.norm from
            (by simp only [List.map_append,List.map_cons,List.map_nil]),instTel_norm]
          exact normalized_arguments ha) (values_normal hvs hA hw hm) (hm.annotation (B := B) hann) hf
      simpa only [Comp.normAnnotations,Comp.mapRangesN,Ty.mapRanges_rvar_fun,Eff.mapRanges_rvar_fun,
        List.map_cons,mapIx,List.map_map,Function.comp_def] using hh
    | .C_External (ts := ts) hd hf ha hs =>
      have hh := HasTypeCQ.C_External (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
        hd hf (ha.map hf Ty.norm) (by
          have hx := telArgs_normal hs hA hw hm
          change HasTypeTelArgsQ P B Ψ Q C Δ Φ _ (instantiatedTel _ (ts.map Ty.norm) []) _ _
          rw [instTel_norm_nil]
          simpa only [instantiatedTel,typeEnv,Tel.bind,Tel.norm_idem] using hx)
      simpa only [Comp.mapRangesN,Ty.mapRanges_rvar_fun] using hh
    | .C_IssuePathBases b sg hs hk he hp hr hf => exact .C_IssuePathBases b sg hs hk he hp hr hf
    | .C_CheckAt (bases := bases) (shape := shape) ha =>
      have hh := HasTypeCQ.C_CheckAt (R := R.map Ty.norm) (Δ := L.map (Option.map BuilderKind.norm))
        (atCall_normal ha hA hw hm)
      cases ha with
      | mk hs hk hb hp ht hv hi hr | text hs hk hb hp ht hv hi hr =>
        have herr : shape.errorType.norm = shape.errorType := by rw [hs.errorType_eq]; rfl
        cases bases <;> simpa only [Comp.mapRangesN,Ty.norm,Ty.normTys,herr,
          Ty.mapRanges_rvar,Val.normAnnotations,Option.map_some,Option.map_none,mapIx_id,
          Eff.empty,Eff.norm,Order.sortUnique] using hh
    | .C_Sub hb hl he hf hs hd hvs hdc htv =>
      obtain ⟨j1, j2, j3⟩ := hm.vclaims_justified (fun x hx => value_normal (hvs x hx) hA hw hm) hdc htv
      exact .C_Sub (comp_normal hb hA hw hm) (hm.le_scope hl) (hm.covers he)
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared j1 j2 j3
    | .C_Eff hb he => exact .C_Eff (comp_normal hb hA hw hm) (hm.covers he)

  private theorem telArgs_normal {P B Ψ Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeTelArgsQ P B Ψ Q C Δ Φ (Val.mapRangesListN RangeIx.rvar vs) t.norm a.norm e.norm := by
    match h with
    | .done ha => exact .done (hm.telAnnotation (B := B) ha)
    | .param ha hv hs =>
      apply HasTypeTelArgsQ.param (hm.annotation (B := B) ha) (value_normal hv hA hw hm)
      rw [normal_tel_bind]
      simpa only [Tel.norm_idem,Tel.bind] using telArgs_normal hs hA hw hm

  theorem telBody_normal {P B Ψ Q C Γ Φ t body}
      (h : TelBodyTy P B Ψ Q C Γ Φ t body)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      TelBodyTy P B Ψ Q C Δ Φ t.norm (body.mapRangesN RangeIx.rvar) := by
    match h with
    | .done hb => exact .done (comp_normal hb hA hw hm)
    | .param (a := a) hb => exact .param (telBody_normal hb hA hw (hm.one a))

  private theorem arms_normal {P B Ψ Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeArmsQ P B Ψ Q C Δ Φ (R.map Ty.norm) obs (Arm.mapRangesListN RangeIx.rvar arms)
        a.norm b.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .nil ha => exact .nil (hm.annotation (B := B) ha)
    | .plain (δ := delta) (alts := alts) hp hl hf hx hb hs =>
      have hp' : AltsTy P alts a.norm (delta.map Ty.norm) := by
        simpa only [substTyValues_identity] using hp.subst_values Val.var
      refine .plain hp' (by simpa only [List.length_map] using hl)
        (by simpa only [List.length_map] using (hm.params delta).facts (B := B) hf)
        (hm.facts (B := B) hx) ?_ (arms_normal hs hA hw hm)
      simpa only [List.length_map,norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
        using comp_normal hb hA hw (hm.params delta)
    | .guarded (δ := delta) (alts := alts) hp hl hf hx ha hg hb hs =>
      have hp' : AltsTy P alts a.norm (delta.map Ty.norm) := by
        simpa only [substTyValues_identity] using hp.subst_values Val.var
      refine .guarded hp' (by simpa only [List.length_map] using hl)
        (by simpa only [List.length_map] using (hm.params delta).facts (B := B) hf)
        (hm.facts (B := B) hx)
        ((hm.params delta).hide.eq.annotation (B := B) ha) ?_ ?_ (arms_normal hs hA hw hm)
      · have hh := comp_normal hg hA hw (hm.params delta).hide
        have hann := (hm.params delta).hide.eq.annotation (B := B) ha
        exact .C_Sub₀ (by simpa only [List.length_map,norm_local_extend,Option.map_none,Eff.empty,Eff.norm,Ty.normTys,Order.sortUnique] using hh)
          (.convert (Ty.norm_idem _)) (.refl _ _ _) hann.wf hann.sorted hann.declared
      · simpa only [List.length_map,norm_return_shift,Ty.norm_shiftV,Eff.norm_shiftV,norm_local_extend]
          using comp_normal hb hA hw (hm.params delta)

  private theorem clauses_normal {P B Ψ Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasTypeClausesQ P B Ψ Q C Δ Φ (R.map Ty.norm) eb.norm (Clause.mapRangesListN RangeIx.rvar cs)
        t.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hn hN hK hf hb hs =>
      refine .cons (by simpa only [substEffValues_var] using hc.subst_values Val.var) hn hN hK hf ?_ (clauses_normal hs hA hw hm)
      simpa only [Clause.mapRangesListN,liftRanges_rvar,norm_return_poly,Ty.norm_shiftV,
        Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil]
        using comp_normal hb hA hw.hide (hm.clause sg t e)
    | .consRanges (od := od) hd hl hn hN hK hf hb hs =>
      refine .consRanges hd hl hn hN hK hf ?_ (clauses_normal hs hA hw hm)
      intro us hu
      simpa only [Clause.mapRangesListN,liftRanges_rvar,norm_return_poly,Ty.norm_shiftV,
        Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil,
        Comp.mapRangesN_rvar_instR]
        using comp_normal (hb us hu) hA hw.hide (hm.clause (od.sigR us) t e)

  private theorem failure_normal {P B Ψ Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B Ψ Q C Γ Φ E R cs t e L)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      HasFailureClause P B Ψ Q C Δ Φ E.norm (R.map Ty.norm) (Clause.mapRangesListN RangeIx.rvar cs)
        t.norm e.norm (L.map (Option.map BuilderKind.norm)) := by
    match h with
    | .one ha ht he hb =>
      simp only [Clause.mapRangesListN,Ty.mapRanges_rvar]
      refine .one (hm.annotation (B := B) ha) (hm.annotation (B := B) ht) ?_ ?_
      · intro e he'
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact hm.annotation (B := B) (he _ (by simp))
        · cases he'
      · simpa only [Clause.mapRangesListN,Ty.mapRanges_rvar,norm_return_poly,Ty.norm_shiftV,
          Ty.norm_shiftTypes,Eff.norm_shiftV,Eff.norm_shiftTypes,List.map_nil]
          using comp_normal hb hA hw.hide (hm.failure E)

  private theorem atCall_normal {P B Ψ Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B Ψ Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF) {Δ} (hm : NormalMap Γ Δ) :
      AtCallAdmissible P B Ψ Q C Δ Φ kind name shape (bases.map Val.normAnnotations)
        (pattern.mapRangesN RangeIx.rvar) (input.mapRangesN RangeIx.rvar) index := by
    match h with
    | .mk hs hk hb hp ht hv hi hr =>
      refine .mk hs hk ?_ (value_normal hp hA hw hm) ht ?_ hi hr
      · intro v he
        obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
        exact value_normal (hb b hb') hA hw hm
      · simpa only [Ty.norm_idem] using value_normal hv hA hw hm
    | .text hs hk hb hp ht hv hi hr =>
      refine .text hs hk ?_ (value_normal hp hA hw hm) ht ?_ hi hr
      · intro v he
        obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp he
        exact value_normal (hb b hb') hA hw hm
      · simpa only [Ty.norm_idem] using value_normal hv hA hw hm
end

end AnnotationNormalizeTyping
end
end Benitoite.Release.Refinement
