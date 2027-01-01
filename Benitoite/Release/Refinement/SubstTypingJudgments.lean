import Benitoite.Release.Refinement.SubstTypingLift

/-! # 値の代入と型付け

型付けの判断が値の代入で保たれることを判断の相互の帰納法で示し、判断ごとの名前の補題、名前の無い束縛の下の形、
署名と方法の行の補題を置く。局所の戦術 `subst_ranges` を使う所までを一つのファイルに置く。
-/

namespace Benitoite.Release.Refinement

local macro "subst_ranges" : tactic => do
  let h := Lean.mkIdent `hσranges
  `(tactic| first
    | exact $h:ident
    | exact upSubst_rangesScoped _ _ $h:ident
    | exact upSubst_rangesScoped _ _
        (fun i => (Val.shiftEAt_rangesScoped_iff 0 _ _ 0).mpr ($h:ident i)))

mutual
  private theorem subst_value {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : StoreTy.WF store) {Δ Ξ σ} (ρ : Nat → LocalRef)
      (ht : TypedImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeVQ P B store Q C Δ Ξ (v.subst σ ρ) (substTyValues σ a) := by
    match h with
    | .V_Var hi ho => exact ht _ _ hi ho
    | .V_Const hc => rw [substTyValues, Const.type_bind_values]; exact .V_Const hc
    | .V_Lam (ps := ps) (r := r) hn hw hs hb hd =>
      apply HasTypeVQ.subst_lam hw hs (ht.transport hf) hd ht.declaration
      have hb' := subst_comp (hσranges := by subst_ranges) (L' := []) hb hA hT hstore.hide (upLocalSubst ps.length ρ)
        (by
          have hh := (ht.hide_substOk (Φ := Φ) hA hstore (hideBuilders store)
            (StoreTy.preserves_hide _) (some (substTyValues σ r))).params hA hstore.hide ps
          simpa only [Option.map_some, Ty.bind_shiftV_values] using hh) (.empty _ _ _ _)
        ((ht.hide hA hstore (hideBuilders store) (StoreTy.preserves_hide _)).conditions_params
          (fun p hp => (hf p hp).hideConts hA hstore (hideBuilders store) (StoreTy.preserves_hide _)) ps hA hstore.hide)
      simpa only [Option.map_some, Ty.bind_shiftV_values, Eff.bind_shiftV_values, Option.map_none, localExtend] using hb'
    | .V_DependentLam (t := t) ha hb =>
      have hhide := ht.hide hA hstore (hideBuilders store) (StoreTy.preserves_hide _)
      have hh := subst_telBody (hσranges := by subst_ranges) hb hA hT hstore.hide ρ
        (show ReturnFreeImages P B (hideBuilders store) Q C (hideConts Γ) (hideConts Δ) Ξ σ from
          fun R => ht.hide_substOk hA hstore _ (StoreTy.preserves_hide _) R)
        (fun p hp => (hf p hp).hideConts hA hstore (hideBuilders store) (StoreTy.preserves_hide _))
      simpa only [Val.subst, substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Tel.bind, Ty.norm_foldFn, Tel.norm_idem, Ty.norm_idem] using
        (HasTypeVQ.V_DependentLam (ht.telAnnotation ha) hh).V_Normal
    | .V_Closure (runtime := runtime) (t := t) ha hw hb =>
      have hc : (Ty.dependentFn t).WF 0 0 0 := hw.contract_wf
      have he := Ty.subst_values_of_wf_zero hc σ
      simpa only [Val.subst, he] using
        (HasTypeVQ.V_Closure (Ψ := store) (Q := Q) (Φ := Ξ)
          (ht.closedAnnotation hc ha) hw hb).V_Normal
    | .V_List he hw hs hd =>
      exact .V_List (subst_each (hσranges := by subst_ranges) he hA hT hstore ρ ht hf) (ht.wf hw hs) (ht.sorted hs) (hd.bind_values ht.declaration)
    | .V_Fun hd hn hr ha hi =>
      have hh := HasTypeVQ.V_Fun (Ψ := store) (Φ := Ξ) hd hn hr (ht.admissible hA hi.types hi.rows ha) (ht.signature hi)
      simpa only [Val.subst, instantiatedTel_subst hi.source] using hh.V_Normal
    | .V_Prim hb hr hn ha hi =>
      have hh := HasTypeVQ.V_Prim (Ψ := store) (Φ := Ξ) hb hr hn (ht.primitive hA hb hi.types hi.rows ha) (ht.signature hi)
      simpa only [Val.subst, instantiatedTel_subst hi.source] using hh.V_Normal
    | .V_Op ho hn ha hi hkr =>
      have hs := ha.map (substTyValues σ) (fun a hm p hp => ht.sat_normal hA (hi.types a hm) hp)
      have hh := HasTypeVQ.V_Op (Q := Q) (Ψ := store) (Φ := Ξ) ho hn hs (ht.signature hi) hkr
      simpa only [Val.subst, List.map_nil, instantiatedTel_subst hi.source] using hh.V_Normal
    | .V_OpR ho hn hf ha hi =>
      have hs := ha.map (substTyValues σ) (fun a hm p hp => ht.sat_normal hA (hi.types a hm) hp)
      have hh := HasTypeVQ.V_OpR (Q := Q) (Ψ := store) (Φ := Ξ) ho hn hf hs (ht.signature hi)
      simpa only [Val.subst, List.map_nil, instantiatedTel_subst hi.source] using hh.V_Normal
    | .V_ExternalRef hd hw ha hi =>
      have hh := HasTypeVQ.V_ExternalRef (Q := Q) (Ψ := store) (Φ := Ξ) hd hw
        (ha.map hw (substTyValues σ)) (ht.signature hi)
      simpa only [Val.subst, List.map_nil, instantiatedTel_subst hi.source] using hh.V_Normal
    | .V_ExternalHandle h td hd hc hr hn ha =>
      simpa only [Val.subst, substTyValues, Ty.bind_external, substTyValues_eq_bind] using
        HasTypeVQ.V_ExternalHandle (Ψ := store) (Φ := Ξ) h td hd hc hr
          (by simpa only [List.length_map] using hn)
          (by simpa only [substTyValues, Ty.bind_external, substTyValues_eq_bind] using ht.annotation ha)
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hw hc hk => exact .V_ScopePattern hw hc hk
    | .V_Checked hk hc hm hrwf htw => exact .V_Checked hk hc hm hrwf htw
    | .V_CheckedRequest hk hc hv hg ht hm hrwf => exact .V_CheckedRequest hk hc hv hg ht hm hrwf
    | .V_CheckedAt hw hrwf => exact .V_CheckedAt hw hrwf
    | .V_AtError hs =>
      simpa only [Val.subst, hs.errorType_eq, atErrorType, substTyValues, Ty.bind, Ty.rawBind, rawBindTys,
        Ty.norm, Ty.normTys] using
        (HasTypeVQ.V_AtError (Ψ := store) (Q := Q) (C := C) (Γ := Δ) (Φ := Ξ) hs)
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (subst_each (hσranges := by subst_ranges) hk hA hT hstore ρ ht hf) (subst_each (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf)
        (by simpa using hn) (ht.sat_normal hA ha hs) (ht.annotation ha) (ht.annotation hb)
    | .V_Set hv hs ha =>
      exact .V_Set (subst_each (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) (ht.sat_normal hA ha hs) (ht.annotation ha)
    | .V_Dict (id := id) (ts := ts) hi hs hts hk hw htarget hv ha hfit =>
      have hv' := subst_values (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf
      have he : (id.dictTys.map (Ty.subst ts [])).map (substTyValues σ) =
          id.dictTys.map (Ty.subst (ts.map (substTyValues σ)) []) := by
        rw [List.map_map]; exact List.map_congr_left (fun a ha => Ty.substV_subst_closed (hw a ha) ts (valEnv σ).values)
      rw [he] at hv'
      have hs' := hs.map (substTyValues σ) (fun a hm p hp => ht.sat_normal hA (hts a hm) hp)
      have ha' := ht.annotation ha
      simp only [Ty.bind_dict, Ty.subst_values_closed htarget] at ha' ⊢
      simpa only [Val.subst] using HasTypeVQ.V_Dict hi hs' (ht.typeAnnotations hts) (hk.subst σ) hw htarget hv' ha' hfit
    | .V_Raise (t := t) (e := e) ha hot hoe hkind =>
      have hh := ht.annotation ha
      simp only [Val.subst, substTyValues, Ty.bind_fn, Eff.bind_singleFail] at hh ⊢
      exact .V_Raise hh ((Ty.ordinary_bind_values _ _).mpr hot) ((Ty.ordinary_bind_values _ _).mpr hoe) (hkind.bind_values σ)
    | .V_LocRef (a := a) hl hd =>
      have hc : (Ty.reference a).WF 0 0 0 := hstore _ _ hl
      have he := Ty.subst_values_of_wf_zero hc σ
      simpa only [Val.subst, he] using
        (HasTypeVQ.V_LocRef hl (ht.closedDeclared hc hd)).V_Normal
    | .V_LocLazy (a := a) hl hd =>
      have hc : (Ty.lazy a).WF 0 0 0 := hstore _ _ hl
      have he := Ty.subst_values_of_wf_zero hc σ
      simpa only [Val.subst, he] using
        (HasTypeVQ.V_LocLazy hl (ht.closedDeclared hc hd)).V_Normal
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con (cd := cd) (ts := ts) hc hn hk hw hv ha =>
      have hh := subst_values (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf
      have he : (cd.args.map (Ty.subst ts [])).map (substTyValues σ) =
          cd.args.map (Ty.subst (ts.map (substTyValues σ)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => Ty.substV_subst_closed (hw a ha) ts (valEnv σ).values)
      rw [he] at hh
      simp only [Val.subst, substTyValues, Ty.bind_data]
      exact .V_Con hc (by simpa only [List.length_map] using hn) (hk.subst σ) hw hh (by simpa only [substTyValues_eq_bind, substTyValues, Ty.bind_data] using ht.annotation ha)
    | .V_Super hv hc hmemb hd =>
      exact .V_Super (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) hc hmemb (hd.bind_values ht.declaration)
    | .V_Normal hv =>
      simpa only [substTyValues_norm_source, substTyValues_normal] using
        (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf).V_Normal
    | .V_Sub hv hl hw hs hd _ _ _ =>
      exact .V_Sub₀ (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) (hl.bind (valEnv σ) (ht.transport hf) (ScopeLe.refl _))
        (ht.wf hw hs) (ht.sorted hs) (hd.bind_values ht.declaration)
    | .V_Refine (a := a) (t := t) (p := p) hv hi hterm hs hw he hda hdp _ _ _ =>
      obtain ⟨u, hu, hus⟩ := hv.observation hi
      have hut : u = t := Option.some.inj (hu.symm.trans hterm)
      subst u
      have hs' := Pred.sorted_bind hs (valEnv σ).values (fun _ h => Ty.hasSort_bind h (valEnv σ))
        (fun h => Ty.ordinary_bind h (valEnv σ) (ht.transport hf).typeImages)
        (ht.transport hf).values (ht.transport hf).references
      rw [show substTyValues σ (.refined a p) =
        (Ty.refined (substTyValues σ a) (predBind (upValues (valEnv σ).values) p)).norm from by
          simp only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem]]
      apply HasTypeVQ.V_Normal
      refine .V_Refine₀ (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) (Ty.hasSort_bind hi (valEnv σ))
        (ht.observation hterm hus ρ) hs' (Pred.wf_of_sorted hs') ?_
        (hda.bind_values ht.declaration) (hdp.bind_values ht.declaration)
      obtain ⟨u, hu, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
      have hsuccess : termBind? (valEnv σ).values t = some (termBind (valEnv σ).values t) := by
        simp only [termBind, hu, Option.getD_some]
      rw [← predBind_open_of_some _ p t _ hsuccess]
      exact (ht.transport hf).entails he
  private theorem subst_values {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : StoreTy.WF store) {Δ Ξ σ} (ρ : Nat → LocalRef)
      (ht : TypedImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeVsQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (as.map (substTyValues σ)) := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) (subst_values (hσranges := by subst_ranges) hs hA hT hstore ρ ht hf)
  private theorem subst_each {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : StoreTy.WF store) {Δ Ξ σ} (ρ : Nat → LocalRef)
      (ht : TypedImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeEachQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (substTyValues σ a) := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf) (subst_each (hσranges := by subst_ranges) hs hA hT hstore ρ ht hf)
  private theorem subst_comp {P B store Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B store Q C Γ Φ R m a e L) (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : StoreTy.WF store) {Δ Ξ σ L'} (ρ : Nat → LocalRef)
      (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
      (hL : LocalSubstOk store L σ ρ L')
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeCQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (m.subst σ ρ)
        (substTyValues σ a) (substEffValues σ e) L' := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      simp only [Comp.subst]
      refine .C_BuilderLet (by simpa only [BuilderKind.contents_subst] using ht.images.annotation ha)
        (by simpa only [BuilderKind.contents_subst, List.map_cons, List.map_nil] using hk.subst σ) ?_ (hd.bind_values ht.declaration)
      have hh := subst_comp (hσranges := by subst_ranges) (Ξ := Ξ.map Pred.lift) hb hA hT hstore (upLocalSubst 1 ρ)
        (by
          have hh := ht.extendNone hA hstore
          simpa only [Option.map_map, Function.comp_def, Ty.bind_shiftV_values] using hh) (hL.extend hstore (some kind)) (fun p hp => by
          have hh := (ht.transport hf).extendNone.facts p (List.mem_append_right _ hp)
          exact Ctx.Derives.of_entails (by simpa only [valEnv_upSubst_one] using hh))
      simpa only [Option.map_map, Option.map_some, Function.comp_def, Ty.bind_shiftV_values, Eff.bind_shiftV_values] using hh
    | .C_BuilderOp ha hk hr hv =>
      simp only [Comp.subst]
      rw [← BuilderOp.resultType_subst, substEffValues_empty]
      exact .C_BuilderOp (by simpa only [BuilderKind.contents_subst] using ht.images.annotation ha)
        (by simpa only [BuilderKind.contents_subst, List.map_cons, List.map_nil] using hk.subst σ)
        (hr.subst hstore hL)
        (by simpa only [BuilderOp.parameters_subst] using subst_values (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf)
    | .C_Return hv => rw [substEffValues_empty]; exact .C_Return (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf)
    | .C_DependentApp (t := t) hv ha =>
      apply HasTypeCQ.C_DependentAppNorm (t := Tel.bind (valEnv σ) t)
      · simpa only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Tel.bind, Tel.norm_idem] using
          subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      · exact subst_telArgs (hσranges := by subst_ranges) ha hA hT hstore ρ ht.images hf
    | .C_Normal hb =>
      simpa only [substTyValues_norm_source] using subst_comp (hσranges := by subst_ranges) hb hA hT hstore ρ ht hL hf
    | .C_App hv hs =>
      have hv' := subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      rw [substTyValues, Ty.bind_fn] at hv'
      exact .C_App hv' (subst_values (hσranges := by subst_ranges) hs hA hT hstore ρ ht.images hf)
    | .C_If (t := t) hv hobs hm hn =>
      refine .C_If (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf)
        (ht.observation hv rfl hobs ρ) ?_ ?_
      · exact subst_comp (hσranges := by subst_ranges) hm hA hT hstore ρ
          (fun i a hi => (ht i a hi).weaken_conditions hA hstore (by
            intro p hp; exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))) hL
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .hyp (List.mem_append_right _ List.mem_cons_self)
            · exact (hf p hp).weaken hA hstore (by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact List.mem_append_left _ hq
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
      · exact subst_comp (hσranges := by subst_ranges) hn hA hT hstore ρ
          (fun i a hi => (ht i a hi).weaken_conditions hA hstore (by
            intro p hp; exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))) hL
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .hyp (List.mem_append_right _ List.mem_cons_self)
            · exact (hf p hp).weaken hA hstore (by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact List.mem_append_left _ hq
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
    | .C_Match (obs := obs) hv ho ha hdecl hx =>
      refine .C_Match (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf) ?_
        (subst_arms (hσranges := by subst_ranges) ha hA hT hstore ρ ht hL hf)
        (hdecl.bind_values ht.declaration)
        (by rw [unguardedPats_subst]; exact hx.subst_values σ)
      intro t hobs
      cases obs with
      | none => cases hobs
      | some u =>
        obtain ⟨hu,s,hs⟩ := ho u rfl
        obtain ⟨w,hw,hws⟩ := Term.hasSort_bind hs _ ht.images.values ht.images.references
        simp only [Option.bind_some,hw,Option.some.injEq] at hobs
        subst t
        exact ⟨by simpa only [termBind,hw,Option.getD_some] using ht.images.observation hu hs ρ,s,hws⟩
    | .C_Lazy hb ha =>
      rw [substEffValues_empty]
      refine .C_Lazy ?_ (ht.images.annotation ha)
      have hh := subst_comp (hσranges := by subst_ranges) (L' := []) hb hA hT hstore.hide ρ
        (ht.hide hA hstore (StoreTy.preserves_hide _) none) (.empty _ _ _ _) (fun p hp => (hf p hp).hideConts hA hstore (hideBuilders store) (StoreTy.preserves_hide _))
      simpa only [substEffValues_empty, Option.map_none, substTyValues, Ty.bind] using hh
    | .C_Escape hv ha => exact .C_Escape (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf) (ht.images.annotation ha)
    | .C_Use hv hr hb he =>
      refine .C_Use (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf) hr (subst_comp (hσranges := by subst_ranges) hb hA hT hstore ρ ht hL hf) ?_
      cases e
      simpa only [substEffValues, Eff.bind, Eff.norm, Eff.rawBind, valEnv,
        instAtoms_nil, substAtoms_nil, Eff.test, Eff.atoms] using he
    | .C_Handle hb hc hh =>
      exact .C_Handle (subst_comp (hσranges := by subst_ranges) hb hA hT hstore ρ ht hL hf)
        (by simpa only [←substEffValues_eq_bind,substEffValues_union,handled_subst,handled_subst_values] using hc.bind (valEnv σ))
        (subst_clauses (hσranges := by subst_ranges) hh hA hT hstore ρ ht hL hf)
    | .C_Handle_Fail hb hc hn hh =>
      rw [substEffValues_union]
      exact .C_Handle_Fail (subst_comp (hσranges := by subst_ranges) hb hA hT hstore ρ ht hL hf)
        (by simpa only [←substEffValues_eq_bind,substEffValues_union,substEffValues_singleFail] using hc.bind (valEnv σ))
        (hn.subst_values σ) (subst_failure (hσranges := by subst_ranges) hh hA hT hstore ρ ht hL hf)
    | .C_Resume (i := i) (v := v) (b := b) (t := t) (ε := ε) hi hv hd =>
      have hv' : HasTypeVQ P B store Q C Δ Ξ (v.subst σ ρ) (substTyValues σ b) := by
        simpa only [substTyValues_norm_source] using subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      have hd' := hd.bind_values ht.declaration
      change HasTypeCQ P B store Q C Δ Ξ (R.map (substTyValues σ))
        (.resume (σ i) (v.subst σ ρ)) (substTyValues σ t) (substEffValues σ ε) L'
      cases ht i (.cont b t ε) hi with
      | ordinary ho _ => exact False.elim (ho b t ε rfl)
      | hidden _ hc => exact False.elim (hc b t ε rfl)
      | contLoc _ hty _ himg hloc _ =>
        have heq : Ty.cont (substTyValues σ b) (substTyValues σ t) (substEffValues σ ε) = _ := hty
        obtain ⟨hb,hr,he⟩ := Ty.cont.inj heq
        cases hb; cases hr; cases he
        rw [himg]
        exact .C_ResumeL hloc hv' hd'
      | contVar _ himg hlookup =>
        obtain ⟨b',t',e',hl,heq⟩ := hlookup
        change Ty.cont b'.norm t'.norm (Eff.norm e') = Ty.cont (substTyValues σ b)
          (substTyValues σ t) (substEffValues σ ε) at heq
        obtain ⟨hb,hr,he⟩ := Ty.cont.inj heq
        rw [himg, ←hr, ←he]
        exact .C_ResumeNorm hl (by rw [hb]; exact hv') (by rw [hr]; exact hd')
    | .C_ResumeNorm (i := i) (v := v) (b := b) (t := t) (ε := ε) hi hv hd =>
      have hv' : HasTypeVQ P B store Q C Δ Ξ (v.subst σ ρ) (substTyValues σ b) := by
        simpa only [substTyValues_norm_source] using subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      have hd' : Ty.Declared P C Δ (substTyValues σ t) := by
        simpa only [substTyValues, Ty.bind, Ty.norm_rawBind, valEnv_valuesOnly] using hd.bind_values ht.declaration
      simp only [substTyValues_norm_source, substEffValues_norm_source]
      change HasTypeCQ P B store Q C Δ Ξ (R.map (substTyValues σ))
        (.resume (σ i) (v.subst σ ρ)) (substTyValues σ t) (substEffValues σ ε) L'
      cases ht i (.cont b t ε) hi with
      | ordinary ho _ => exact False.elim (ho b t ε rfl)
      | hidden _ hc => exact False.elim (hc b t ε rfl)
      | contLoc _ hty _ himg hloc _ =>
        have heq : Ty.cont (substTyValues σ b) (substTyValues σ t) (substEffValues σ ε) = _ := hty
        obtain ⟨hb,hr,he⟩ := Ty.cont.inj heq
        cases hb; cases hr; cases he
        rw [himg]
        exact .C_ResumeL hloc hv' hd'
      | contVar _ himg hlookup =>
        obtain ⟨b',t',e',hl,heq⟩ := hlookup
        change Ty.cont b'.norm t'.norm (Eff.norm e') = Ty.cont (substTyValues σ b)
          (substTyValues σ t) (substEffValues σ ε) at heq
        obtain ⟨hb,hr,he⟩ := Ty.cont.inj heq
        rw [himg, ←hr, ←he]
        exact .C_ResumeNorm hl (by rw [hb]; exact hv') (by rw [hr]; exact hd')
    | .C_ResumeL (b := b) (t := t) (ε := ε) (R := r) hl hv hd =>
      have hw := hstore _ _ hl
      have hb := Ty.subst_values_of_wf_zero hw.1 σ
      have hr := Ty.subst_values_of_wf_zero hw.2.1 σ
      have he := Eff.subst_values_of_wf_zero hw.2.2.1 hw.2.2.2.1 σ
      have hv' := subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      have hd' := hd.bind_values ht.declaration
      simp only [←substTyValues_eq_bind, hr, valEnv_valuesOnly] at hd'
      simp only [Comp.subst, Val.subst, hb, hr, he] at hv' ⊢
      have hh := HasTypeCQ.C_ResumeLNorm (Δ := L') hl (substReturn_closed σ hw.2.2.2.2).symm hv' hd'
      simpa only [show Eff.norm ε = ε from hw.2.2.2.1] using hh
    | .C_ResumeLNorm (b := b) (t := t) (ε := ε) (R := r) (R' := r') hl hR hv hd =>
      have hw := hstore _ _ hl
      have hb := Ty.subst_values_of_wf_zero hw.1 σ
      have hr := Ty.subst_values_of_wf_zero hw.2.1 σ
      have he := Eff.subst_values_of_wf_zero hw.2.2.1 hw.2.2.2.1 σ
      have hv' := subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf
      have hd' := hd.bind_values ht.declaration
      simp only [substTyValues, Ty.bind, Ty.norm_rawBind] at hd'
      change Ty.Declared P C Δ (substTyValues σ t) at hd'
      rw [hr] at hd'
      have hR' := congrArg (Option.map (substTyValues σ)) hR
      rw [substReturn_norm, substReturn_norm, substReturn_closed σ hw.2.2.2.2] at hR'
      simp only [Comp.subst, Val.subst, substTyValues_norm_source, substEffValues_norm_source, hb, hr, he] at hv' ⊢
      have hh := HasTypeCQ.C_ResumeLNorm (Δ := L') hl hR' hv' hd'
      simpa only [show Eff.norm ε = ε from hw.2.2.2.1] using hh
    | .C_Meth (ms := ms) (ss := ss) (τ := τ) (es := es) (ws := ws) hv hc hmeth hn hs hi hr hargs hvs ha hkr =>
      have hs' := hs.map (substTyValues σ) (fun a hm' p hp =>
        ht.images.sat_normal hA (hi.types a (List.mem_append_left _ hm')) hp)
      have hargs' := Tel.arguments_subst (instantiatedTel ms.tel (ss ++ [τ]) es) ws σ ρ
      rw [instantiatedTel_subst_eq hi.source, hargs, Option.map_some] at hargs'
      simp only [List.map_append, List.map_cons, List.map_nil] at hargs'
      exact .C_Meth (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf) hc hmeth hn hs'
        (by simpa only [List.map_append, List.map_cons, List.map_nil, substTyValues, Ty.bind] using ht.images.signature hi)
        (ht.images.methodRows hi.rows hr) hargs' (subst_values (hσranges := by subst_ranges) hvs hA hT hstore ρ ht.images hf) (ht.images.annotation ha) hkr
    | .C_MethR (ms := ms) (ss := ss) (τ := τ) (es := es) (ws := ws) (r := r) (rs := rs) hv hc hmeth hn hs hi hr hargs hvs ha hfitR =>
      have hs' := hs.map (substTyValues σ) (fun a hm' p hp =>
        ht.images.sat_normal hA (hi.types a (List.mem_append_left _ hm')) hp)
      have hargs' := Tel.arguments_subst (instantiatedTel (ms.instTel (r :: rs)) (ss ++ [τ]) es) ws σ ρ
      rw [instantiatedTel_subst_eq hi.source, hargs, Option.map_some] at hargs'
      simp only [List.map_append, List.map_cons, List.map_nil] at hargs'
      exact .C_MethR (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht.images hf) hc hmeth hn hs'
        (by simpa only [List.map_append, List.map_cons, List.map_nil, substTyValues, Ty.bind] using ht.images.signature hi)
        (ht.images.methodRows hi.rows hr) hargs' (subst_values (hσranges := by subst_ranges) hvs hA hT hstore ρ ht.images hf) (ht.images.annotation ha) hfitR
    | .C_External (ts := ts) hd hw ha hargs =>
      have hh := subst_telArgs (hσranges := by subst_ranges) hargs hA hT hstore ρ ht.images hf
      have he := instantiatedTel_subst_eq hw.annotation.wf ts [] σ
      simp only [List.map_nil] at he
      change Tel.bind (valEnv σ) (Tel.bind (typeEnv ts) _) = _ at he
      rw [he] at hh
      exact .C_External hd hw (ha.map hw _) hh
    | .C_IssuePathBases b sg hb hk ho hp hr he =>
      rw [Eff.subst_values_single]
      exact .C_IssuePathBases b sg hb hk ho hp hr he
    | .C_CheckAt (bases := bases) hc =>
      have hh := subst_at_call (hσranges := by subst_ranges) hc hA hT hstore ρ ht.images hf
      rw [Eff.subst_values_empty]
      cases bases <;> simpa [Comp.subst, substTyValues, Ty.bind, Ty.rawBind, rawBindTys,
        Ty.norm, Ty.normTys, valEnv, RangeIx.inst_nil] using
        (HasTypeCQ.C_CheckAt (R := R.map (substTyValues σ)) (Δ := L') hh)
    | .C_Sub hm hl hc hw hs hd _ _ _ =>
      exact .C_Sub₀ (subst_comp (hσranges := by subst_ranges) hm hA hT hstore ρ ht hL hf) (hl.bind (valEnv σ) (ht.transport hf) (ScopeLe.refl _))
        (hc.bind (valEnv σ)) (ht.wf hw hs) (ht.images.sorted hs) (hd.bind_values ht.declaration)
    | .C_Eff hm hc => exact .C_Eff (subst_comp (hσranges := by subst_ranges) hm hA hT hstore ρ ht hL hf) (hc.bind (valEnv σ))
    | .C_Let (a := x) hm hb hd =>
      refine .C_Let (subst_comp (hσranges := by subst_ranges) hm hA hT hstore ρ ht hL hf) ?_ (hd.bind_values ht.declaration)
      have hb' := subst_comp (hσranges := by subst_ranges) hb hA hT hstore (upLocalSubst 1 ρ) (by
        have hh := ht.upValue hA hstore x
        simpa only [Option.map_map, Function.comp_def, Ty.bind_shiftV_values,
          List.map_cons, List.map_nil, bindParams, Ctx.extend, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.zero_add, liftMany_one] using hh) (hL.extend hstore none) (ht.images.conditions_params hf [x] hA hstore)
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, List.map_cons, List.map_nil,
        bindParams, Ctx.extend, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, liftMany_one, Option.map_map, Function.comp_def,
        Ty.bind_shiftV_values, Eff.bind_shiftV_values, Option.map_none, localExtend] using hb'
  private theorem subst_arms {P B store Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : StoreTy.WF store) {Δ Ξ σ L'} (ρ : Nat → LocalRef)
      (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
      (hL : LocalSubstOk store L σ ρ L')
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeArmsQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (obs.bind (termBind? (valEnv σ).values)) (Arm.substList σ arms ρ)
        (substTyValues σ a) (substTyValues σ b) (substEffValues σ e) L' := by
    match h with
    | .nil ha => exact .nil (ht.images.annotation ha)
    | .plain (δ := δ) (alts := alts) (links := links) hp hvf hfw hw hb hs =>
      have hw' := hw.bind_paths ht.images.values ht.images.references ht.images.declaration
      have heq := fieldFacts_bind hvf hw ht.images.values ht.images.references
      have heq' : (fieldFacts δ.length obs links).map (predBind (valEnv (upSubst δ.length σ)).values) =
          fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links := by
        rw [valEnv_upSubst]
        exact heq
      rw [pathFacts_append] at hw
      have hmf := Ctx.Derives.extend_conditions hA hstore hf (pathFacts_bind hw.left ht.images.values ht.images.references)
      have hef := Ctx.Derives.extend_conditions hA hstore hf (pathFacts_bind hw.right ht.images.values ht.images.references)
      have htm := ht.add_conditions (pathFacts (obs.bind (termBind? (valEnv σ).values)) (matchedTests alts)) hA hstore
      have hte := ht.add_conditions (pathFacts (obs.bind (termBind? (valEnv σ).values)) (excludedTests alts)) hA hstore
      have hparams := htm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ (δ.map (substTyValues σ)))
          (fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links) := by
        rw [←heq']
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (hfw q hq).map hparams.images.values hparams.images.references hparams.images.declaration
      have hparamsF := hparams.add_conditions (fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links) hA hstore
      have hconds := Ctx.Derives.extend_conditions hA hstore (htm.images.conditions_params hmf δ hA hstore) heq'
      refine .plain (hp.subst_values σ) (by simpa only [List.length_map] using hvf)
        (by simpa only [List.length_map] using hfw') hw' ?_ (subst_arms (hσranges := by subst_ranges) hs hA hT hstore ρ hte hL hef)
      have hh := subst_comp (hσranges := by subst_ranges) hb hA hT hstore (upLocalSubst δ.length ρ)
        (by simpa only [SubstOk,Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using hparamsF)
        (hL.localExtend hstore δ.length) hconds
      simpa only [List.length_map,Option.map_map,Function.comp_def,
        Ty.bind_shiftV_values,Eff.bind_shiftV_values,hp.2.1,List.cons_append,List.nil_append] using hh
    | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
      have hw' := hw.bind_paths ht.images.values ht.images.references ht.images.declaration
      have heq := fieldFacts_bind hvf hw ht.images.values ht.images.references
      have heq' : (fieldFacts δ.length obs links).map (predBind (valEnv (upSubst δ.length σ)).values) =
          fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links := by
        rw [valEnv_upSubst]
        exact heq
      rw [pathFacts_append] at hw
      have hmf := Ctx.Derives.extend_conditions hA hstore hf (pathFacts_bind hw.left ht.images.values ht.images.references)
      have htm := ht.add_conditions (pathFacts (obs.bind (termBind? (valEnv σ).values)) (matchedTests alts)) hA hstore
      have hparams := htm.params hA hstore δ
      have hfw' : FactsWF P C (bindParams Δ (δ.map (substTyValues σ)))
          (fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links) := by
        rw [←heq']
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (hfw q hq).map hparams.images.values hparams.images.references hparams.images.declaration
      have hparamsF := hparams.add_conditions (fieldFacts δ.length (obs.bind (termBind? (valEnv σ).values)) links) hA hstore
      have hguard := hparamsF.hide hA hstore (.refl _) none
      have hgAnn := hguard.images.raw_bool_annotation hgp
      have hconds := Ctx.Derives.extend_conditions hA hstore (htm.images.conditions_params hmf δ hA hstore) heq'
      refine .guarded (hp.subst_values σ) (by simpa only [List.length_map] using hvf)
        (by simpa only [List.length_map] using hfw') hw' hgAnn ?_ ?_ (subst_arms (hσranges := by subst_ranges) hs hA hT hstore ρ ht hL hf)
      · have hh := subst_comp (hσranges := by subst_ranges) hg hA hT hstore (upLocalSubst δ.length ρ) hguard
          (hL.localExtend hstore δ.length) (fun p hp => (hconds p hp).hideConts hA hstore store (.refl _))
        have he : substTyValues (upSubst δ.length σ) (.refined (.base .boolean) p) =
            (Ty.refined (.base .boolean) (predBind (upValues (valEnv (upSubst δ.length σ)).values) p)).norm := by
          simp only [substTyValues,Ty.bind,Ty.rawBind,Ty.norm,Ty.norm_idem]
        rw [he,substEffValues_empty] at hh
        have hh' := HasTypeCQ.C_Sub₀ hh (.convert (Ty.norm_idem _)) (Eff.Covers.refl _ _ _)
          hgAnn.wf hgAnn.sorted hgAnn.declared
        simpa only [List.length_map,Option.map_none,substEffValues_empty,hp.2.1] using hh'
      · have hconds' := Ctx.Derives.extend_conditions hA hstore hconds
          (added := [p.open (.boolean true)])
          (added' := [(predBind (upValues (valEnv (upSubst δ.length σ)).values) p).open (.boolean true)])
          (by
            simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
            exact predBind_open_of_some _ p (.boolean true) (.boolean true) rfl)
        have hh := subst_comp (hσranges := by subst_ranges) hb hA hT hstore (upLocalSubst δ.length ρ)
          (by simpa only [SubstOk,Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using
            hparamsF.add_conditions [(predBind (upValues (valEnv (upSubst δ.length σ)).values) p).open (.boolean true)] hA hstore)
          (hL.localExtend hstore δ.length) hconds'
        simpa only [List.length_map,Option.map_map,Function.comp_def,
          Ty.bind_shiftV_values,Eff.bind_shiftV_values,hp.2.1,List.cons_append,List.nil_append] using hh
  private theorem subst_clauses {P B store Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : store.WF)
      {Δ Ξ σ L'} (ρ : Nat → LocalRef)
      (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
      (hL : LocalSubstOk store L σ ρ L')
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeClausesQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (substEffValues σ eb)
        (Clause.substList σ cs ρ) (substTyValues σ t) (substEffValues σ e) L' := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hn hN hK hw hb hs =>
      refine .cons (hc.subst_values σ) hn hN hK hw ?_ (subst_clauses (hσranges := by subst_ranges) hs hA hT hstore ρ ht hL hf)
      have hx := subst_comp (hσranges := by subst_ranges) (L' := []) hb hA hT hstore.hide (upLocalSubst (sg.params.length+1) ρ)
        (by simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values,substTyValues_shiftEAt] using
          ht.handler_clause ⟨hA,hT⟩ hstore sg hw t e)
        (.empty _ _ _ _) (fun p hp => Ctx.Derives.of_entails (ht.handler_conditions ⟨hA,hT⟩ hstore sg hw t e hf p hp))
      simpa only [Clause.substList,Comp.subst,hN,hK,Ty.bind_shiftV_values,Eff.bind_shiftV_values,
        substTyValues_shiftEAt,substEffValues_shiftEAt,Option.map_map,Function.comp_def] using hx
    | .consRanges (od := od) (body := body) hd hl hn hN hK hw hb hs =>
      refine .consRanges hd hl hn hN hK hw ?_ (subst_clauses hs hA hT hstore ρ ht hL hσranges hf)
      intro us hu
      let sg := od.sigR us
      let ν := upSubst (sg.params.length+1) (fun i => (σ i).shiftEAt sg.tparams.length 0)
      have hνranges : ∀ i, (ν i).RangesScoped 0 := by
        exact upSubst_rangesScoped _ _ (fun i => (Val.shiftEAt_rangesScoped_iff 0 _ _ 0).mpr (hσranges i))
      have ht0 : SubstOk P B (hideBuilders store) Q (sg.tparams++C) (sg.context Γ t e)
          (liftMany (sg.params.length+1) Φ) (sg.context Δ (substTyValues σ t) (substEffValues σ e))
          (liftMany (sg.params.length+1) Ξ)
          ((R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0)).map (substTyValues ν)) ν := by
        simpa only [ν,Option.map_map,Function.comp_def,Ty.bind_shiftV_values,substTyValues_shiftEAt] using
          ht.handler_clause ⟨hA,hT⟩ hstore sg (hw us hu) t e
      have ht1 := ht0.instR_closed_images ⟨hA,hT⟩ hstore.hide hνranges us
      have hf0 := fun p hp => Ctx.Derives.of_entails (P := P) (B := B) (store := hideBuilders store) (Q := Q) (C := sg.tparams ++ C)
        (ht.handler_conditions ⟨hA,hT⟩ hstore sg (hw us hu) t e hf p hp)
      have hx := subst_comp (L' := []) (hb us hu) hA hT hstore.hide (upLocalSubst (sg.params.length+1) ρ)
        (by simpa only [substTyValues_instR_images] using ht1) (.empty _ _ _ _) (fun i => (hνranges i).instR_closed us)
        (by simpa only [valEnv_instR] using hf0)
      dsimp only [sg,ν] at hx
      have he := Comp.subst_instR' body us ν (Val.RangesScoped.rangeIndep hνranges) (upLocalSubst (sg.params.length+1) ρ)
      dsimp only [sg,ν] at he
      simp only [OpDecl.sigR_params_length,OpDecl.sigR_tparams,TypeCtx.values,List.length_map] at he
      simpa only [he,substTyValues_instR_images,substEffValues_instR_images,Clause.substList,hN,hK,
        OpDecl.sigR_params_length,OpDecl.sigR_tparams,TypeCtx.values,List.length_map,
        Ty.bind_shiftV_values,Eff.bind_shiftV_values,substTyValues_shiftEAt,substEffValues_shiftEAt,
        Option.map_map,Function.comp_def] using hx
  private theorem subst_failure {P B store Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B store Q C Γ Φ E R cs t e L)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : store.WF)
      {Δ Ξ σ L'} (ρ : Nat → LocalRef)
      (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
      (_hL : LocalSubstOk store L σ ρ L')
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasFailureClause P B store Q C Δ Ξ (substTyValues σ E) (R.map (substTyValues σ))
        (Clause.substList σ cs ρ) (substTyValues σ t) (substEffValues σ e) L' := by
    match h with
    | .one ha hb he hm =>
      refine .one (ht.images.annotation ha) (ht.images.annotation hb)
        (by simpa only [List.map_cons,List.map_nil] using ht.images.rowAnnotations he) ?_
      have hx := subst_comp (hσranges := by subst_ranges) (L' := []) hm hA hT hstore.hide (upLocalSubst 2 ρ)
        (by simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values,substTyValues_shiftEAt] using
          ht.handler_failure ⟨hA,hT⟩ hstore E)
        (.empty _ _ _ _) (fun p hp => Ctx.Derives.of_entails (ht.failure_conditions ⟨hA,hT⟩ hstore E hf p hp))
      simpa only [Clause.substList,Comp.subst,Ty.bind_shiftV_values,Eff.bind_shiftV_values,
        substTyValues_shiftEAt,substEffValues_shiftEAt,Option.map_map,Function.comp_def] using hx
  private theorem subst_telArgs {P B store Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : store.WF) {Δ Ξ σ} (ρ : Nat → LocalRef)
      (ht : TypedImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      HasTypeTelArgsQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (Tel.bind (valEnv σ) t)
        (substTyValues σ a) (substEffValues σ e) := by
    match h with
    | .done ha => exact .done (ht.telAnnotation ha)
    | .param (rest := rest) (v := v) (vs := vs) ha hv hs =>
      apply HasTypeTelArgsQ.param (ht.annotation ha) (subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf)
      change HasTypeTelArgsQ P B store Q C Δ Ξ (Val.substList σ vs ρ)
        (Tel.bind (Tel.argumentsEnv (v.subst σ ρ)) (Tel.bind (valEnv σ).up rest)) _ _
      rw [← valEnv_upSubst_one, Tel.open_subst]
      exact subst_telArgs (hσranges := by subst_ranges) hs hA hT hstore ρ ht hf

  private theorem subst_telBody {P B store Q C Γ Φ t body}
      (h : TelBodyTy P B store Q C Γ Φ t body)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hw : store.WF) (ρ : Nat → LocalRef)
      {Δ Ξ σ} (ht : ReturnFreeImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      TelBodyTy P B store Q C Δ Ξ (Tel.bind (valEnv σ) t)
        (body.subst (upSubst (telBinders t) σ) (upLocalSubst (telBinders t) ρ)) := by
    match h with
    | .done (a := a) hb =>
      have hx : SubstOk P B store Q C Γ Φ Δ Ξ (some (substTyValues σ a)) σ := ht _
      have hh := subst_comp (hσranges := by subst_ranges) (L' := []) hb hA hT hw ρ hx (.empty _ _ _ _) hf
      simpa only [←substTyValues_eq_bind, ←substEffValues_eq_bind,Tel.bind_done,telBinders,upSubst_zero,upLocalSubst_zero] using TelBodyTy.done hh
    | .param (a := a) (rest := rest) hb =>
      have hh := subst_telBody (hσranges := by subst_ranges) hb hA hT hw (upLocalSubst 1 ρ) (ht.up hA hw a) (by
        have hx := ((ht none).transport (Φ := Φ) hf).up a
        intro p hp
        exact Ctx.Derives.of_entails (by simpa only [←valEnv_upSubst_one, ←substTyValues_eq_bind] using hx.facts p (List.mem_append_right _ hp)))
      rw [Tel.bind_param]
      apply TelBodyTy.param
      simpa only [←substTyValues_eq_bind, valEnv_upSubst_one, telBinders, upSubst_add, upLocalSubst_add,
        Nat.add_comm 1] using hh

  private theorem subst_at_call {P B store Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B store Q C Γ Φ kind name shape bases pattern input index)
      (hA : Builtins.ValueAssumptions P B) (hT : Builtins.TypeAssumptions P B) (hstore : store.WF) {Δ Ξ σ} (ρ : Nat → LocalRef)
      (ht : TypedImages P B store Q C Γ Δ Ξ σ)
      (hσranges : ∀ i, (σ i).RangesScoped 0)
      (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
      AtCallAdmissible P B store Q C Δ Ξ kind name
        {shape with errorType := substTyValues σ shape.errorType}
        (match bases with | none => none | some b => some (b.subst σ ρ))
        (pattern.subst σ ρ) (input.subst σ ρ) index := by
    match h with
    | .mk (inputTy := inputTy) hs hk hb hp hty hv hw hi =>
      have hb' := fun b (he : bases = some b) => subst_value (hσranges := by subst_ranges) (hb b he) hA hT hstore ρ ht hf
      have he : {shape with errorType := substTyValues σ shape.errorType} = shape := by
        have hx : substTyValues σ shape.errorType = shape.errorType := by
          rw [hs.errorType_eq]; rfl
        simp only [hx]
      rw [he]
      refine AtCallAdmissible.mk (inputTy := inputTy) hs hk ?_ (subst_value (hσranges := by subst_ranges) hp hA hT hstore ρ ht hf) hty ?_ hw hi
      · intro v he
        cases bases with
        | none => cases he
        | some b => cases he; exact hb' b rfl
      · have hv' := subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf
        rcases hty with ⟨rfl, hy⟩ | hy
        · exact hv'
        · simpa only [substTyValues_norm_source, Ty.subst_values_of_wf_zero hy.2.1] using hv'
    | .text (inputTy := inputTy) hs hk hb hp hty hv hw hi =>
      have hb' := fun b (he : bases = some b) => subst_value (hσranges := by subst_ranges) (hb b he) hA hT hstore ρ ht hf
      have he : {shape with errorType := substTyValues σ shape.errorType} = shape := by
        have hx : substTyValues σ shape.errorType = shape.errorType := by
          rw [hs.errorType_eq]; rfl
        simp only [hx]
      rw [he]
      refine AtCallAdmissible.text (inputTy := inputTy) hs hk ?_ (subst_value (hσranges := by subst_ranges) hp hA hT hstore ρ ht hf) hty ?_ hw hi
      · intro v he
        cases bases with
        | none => cases he
        | some b => cases he; exact hb' b rfl
      · have hv' := subst_value (hσranges := by subst_ranges) hv hA hT hstore ρ ht hf
        rcases hty with ⟨rfl, hy⟩ | hy
        · exact hv'
        · simpa only [substTyValues_norm_source, Ty.subst_values_of_wf_zero hy.2.1] using hv'

end

theorem HasTypeVQ.subst {P B store Q C Γ Φ v a Δ Ξ R σ}
    (h : HasTypeVQ P B store Q C Γ Φ v a)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeVQ P B store Q C Δ Ξ (v.subst σ ρ) (substTyValues σ a) :=
  subst_value (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht.images hf

theorem HasTypeVsQ.subst {P B store Q C Γ Φ vs as Δ Ξ R σ}
    (h : HasTypeVsQ P B store Q C Γ Φ vs as)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeVsQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (as.map (substTyValues σ)) :=
  subst_values (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht.images hf

theorem HasTypeEachQ.subst {P B store Q C Γ Φ vs a Δ Ξ R σ}
    (h : HasTypeEachQ P B store Q C Γ Φ vs a)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeEachQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (substTyValues σ a) :=
  subst_each (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht.images hf

theorem HasTypeCQ.subst {P B store Q C Γ Φ R m a e L L' Δ Ξ σ}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L σ ρ L') :
    HasTypeCQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (m.subst σ ρ)
      (substTyValues σ a) (substEffValues σ e) L' := subst_comp (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht hL hf

theorem HasTypeTelArgsQ.subst {P B store Q C Γ Φ vs t a e Δ Ξ R0 σ}
    (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e)
    (hA : Builtins.SubstitutionAssumptions P B) (hstore : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R0 σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeTelArgsQ P B store Q C Δ Ξ (Val.substList σ vs ρ) (Tel.bind (valEnv σ) t)
      (substTyValues σ a) (substEffValues σ e) :=
  subst_telArgs (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht.images hf

theorem HasTypeArmsQ.subst {P B store Q C Γ Φ R obs arms a b e L L' Δ Ξ σ}
    (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L σ ρ L') :
    HasTypeArmsQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (obs.bind (termBind? (valEnv σ).values)) (Arm.substList σ arms ρ)
      (substTyValues σ a) (substTyValues σ b) (substEffValues σ e) L' :=
  subst_arms (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore ρ ht hL hf

/-- 本体のreturn契約はTelの終端で決まる。像は継続場所に依存しない。 -/
theorem TelBodyTy.subst {P B Ψ Q C Γ Φ t body Δ Ξ ν}
    (h : TelBodyTy P B Ψ Q C Γ Φ t body) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (hσranges : ∀ i, (ν i).RangesScoped 0) (ht : ∀ R0, SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B Ψ Q C Δ Ξ (predBind (valEnv ν).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    TelBodyTy P B Ψ Q C Δ Ξ (Tel.bind (valEnv ν) t)
      (body.subst (upSubst (telBinders t) ν) (upLocalSubst (telBinders t) ρ)) :=
  subst_telBody (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hw ρ ht hf

/-- None の束縛では新しい像や事実を仮定せず、親の移送を extendNone する。 -/
theorem HasTypeClausesQ.subst {P B store Q C Γ Φ R eb cs t e L L' Δ Ξ σ}
    (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L σ ρ L') :
    HasTypeClausesQ P B store Q C Δ Ξ (R.map (substTyValues σ)) (substEffValues σ eb)
      (Clause.substList σ cs ρ) (substTyValues σ t) (substEffValues σ e) L' :=
  subst_clauses (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hw ρ ht hL hf

theorem HasFailureClause.subst {P B store Q C Γ Φ E R cs t e L L' Δ Ξ σ}
    (h : HasFailureClause P B store Q C Γ Φ E R cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L σ ρ L') :
    HasFailureClause P B store Q C Δ Ξ (substTyValues σ E) (R.map (substTyValues σ))
      (Clause.substList σ cs ρ) (substTyValues σ t) (substEffValues σ e) L' :=
  subst_failure (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hw ρ ht hL hf

theorem SubstOk.transport_extendNone {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
    Transport (valEnv (upSubst 1 σ)) Γ.extendNone (Φ.map Pred.lift)
      Δ.extendNone (Ξ.map Pred.lift) := by
  rw [valEnv_upSubst_one]
  exact (h.transport hf).extendNone

theorem HasTypeVQ.subst_under_none {P B store Q C Γ Φ v a Δ Ξ R σ}
    (h : HasTypeVQ P B store Q C Γ.extendNone (Φ.map Pred.lift) v a)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeVQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      (v.subst (upSubst 1 σ) (upLocalSubst 1 ρ)) (substTyValues (upSubst 1 σ) a) :=
  subst_value (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore _ (ht.images.none hA.toValueAssumptions hstore) (fun p hp =>
    Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp)))

theorem HasTypeVsQ.subst_under_none {P B store Q C Γ Φ vs as Δ Ξ R σ}
    (h : HasTypeVsQ P B store Q C Γ.extendNone (Φ.map Pred.lift) vs as)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeVsQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      (Val.substList (upSubst 1 σ) vs (upLocalSubst 1 ρ)) (as.map (substTyValues (upSubst 1 σ))) :=
  subst_values (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore _ (ht.images.none hA.toValueAssumptions hstore) (fun p hp =>
    Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp)))

theorem HasTypeEachQ.subst_under_none {P B store Q C Γ Φ vs a Δ Ξ R σ}
    (h : HasTypeEachQ P B store Q C Γ.extendNone (Φ.map Pred.lift) vs a)
    (hA : Builtins.SubstitutionAssumptions P B)
    (hstore : StoreTy.WF store)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeEachQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      (Val.substList (upSubst 1 σ) vs (upLocalSubst 1 ρ)) (substTyValues (upSubst 1 σ) a) :=
  subst_each (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore _ (ht.images.none hA.toValueAssumptions hstore) (fun p hp =>
    Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp)))

theorem HasTypeCQ.subst_under_none {P B store Q C Γ Φ m a e L L' Δ Ξ σ} {R : Option Ty}
    (h : HasTypeCQ P B store Q C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) m a e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hstore : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L (upSubst 1 σ) (upLocalSubst 1 ρ) L') :
    HasTypeCQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      ((R.map (substTyValues σ)).map (Ty.shiftV 1 0))
      (m.subst (upSubst 1 σ) (upLocalSubst 1 ρ))
      (substTyValues (upSubst 1 σ) a) (substEffValues (upSubst 1 σ) e) L' := by
  have hh := subst_comp (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore _ (by
    have hx := ht.extendNone hA.toValueAssumptions hstore
    simpa only [Option.map_map, Function.comp_def, Ty.bind_shiftV_values] using hx) hL (fun p hp =>
      Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp)))
  simpa only [Option.map_map, Function.comp_def, Ty.bind_shiftV_values] using hh

theorem HasTypeTelArgsQ.subst_under_none {P B store Q C Γ Φ vs t a e Δ Ξ R0 σ}
    (h : HasTypeTelArgsQ P B store Q C Γ.extendNone (Φ.map Pred.lift) vs t a e)
    (hA : Builtins.SubstitutionAssumptions P B) (hstore : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ R0 σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef := LocalRef.bound) :
    HasTypeTelArgsQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      (Val.substList (upSubst 1 σ) vs (upLocalSubst 1 ρ)) (Tel.bind (valEnv (upSubst 1 σ)) t)
      (substTyValues (upSubst 1 σ) a) (substEffValues (upSubst 1 σ) e) :=
  subst_telArgs (hσranges := by subst_ranges) h hA.toValueAssumptions hA.toTypeAssumptions hstore _ (ht.images.none hA.toValueAssumptions hstore) (fun p hp =>
    Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp)))

theorem HasTypeArmsQ.subst_under_none {P B store Q C Γ Φ obs cs a t e L L' Δ Ξ σ} {R : Option Ty}
    (h : HasTypeArmsQ P B store Q C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) obs cs a t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L (upSubst 1 σ) (upLocalSubst 1 ρ) L') :
    HasTypeArmsQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      ((R.map (substTyValues σ)).map (Ty.shiftV 1 0))
      (obs.bind (termBind? (valEnv (upSubst 1 σ)).values)) (Arm.substList (upSubst 1 σ) cs (upLocalSubst 1 ρ))
      (substTyValues (upSubst 1 σ) a) (substTyValues (upSubst 1 σ) t) (substEffValues (upSubst 1 σ) e) L' := by
  have hh := h.subst hA hw (by subst_ranges) (by
    simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using ht.extendNone hA.toValueAssumptions hw)
    (fun p hp => Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp))) _ hL
  simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using hh

theorem HasTypeClausesQ.subst_under_none {P B store Q C Γ Φ cs eb t e L L' Δ Ξ σ} {R : Option Ty}
    (h : HasTypeClausesQ P B store Q C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) eb cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L (upSubst 1 σ) (upLocalSubst 1 ρ) L') :
    HasTypeClausesQ P B store Q C Δ.extendNone (Ξ.map Pred.lift)
      ((R.map (substTyValues σ)).map (Ty.shiftV 1 0)) (substEffValues (upSubst 1 σ) eb)
      (Clause.substList (upSubst 1 σ) cs (upLocalSubst 1 ρ))
      (substTyValues (upSubst 1 σ) t) (substEffValues (upSubst 1 σ) e) L' := by
  have hh := h.subst hA hw (by subst_ranges) (by
    simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using ht.extendNone hA.toValueAssumptions hw)
    (fun p hp => Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp))) _ hL
  simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using hh

theorem HasFailureClause.subst_under_none {P B store Q C Γ Φ E cs t e L L' Δ Ξ σ} {R : Option Ty}
    (h : HasFailureClause P B store Q C Γ.extendNone (Φ.map Pred.lift) E (R.map (Ty.shiftV 1 0)) cs t e L)
    (hA : Builtins.SubstitutionAssumptions P B) (hw : store.WF)
    (hσranges : ∀ i, (σ i).RangesScoped 0)
    (ht : SubstOk P B store Q C Γ Φ Δ Ξ (R.map (substTyValues σ)) σ)
    (hf : ∀ p∈Φ,Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (ρ : Nat → LocalRef) (hL : LocalSubstOk store L (upSubst 1 σ) (upLocalSubst 1 ρ) L') :
    HasFailureClause P B store Q C Δ.extendNone (Ξ.map Pred.lift) (substTyValues (upSubst 1 σ) E)
      ((R.map (substTyValues σ)).map (Ty.shiftV 1 0)) (Clause.substList (upSubst 1 σ) cs (upLocalSubst 1 ρ))
      (substTyValues (upSubst 1 σ) t) (substEffValues (upSubst 1 σ) e) L' := by
  have hh := h.subst hA hw (by subst_ranges) (by
    simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using ht.extendNone hA.toValueAssumptions hw)
    (fun p hp => Ctx.Derives.of_entails (Transport.facts (ht.transport_extendNone hf) p (List.mem_append_right _ hp))) _ hL
  simpa only [Option.map_map,Function.comp_def,Ty.bind_shiftV_values] using hh

theorem SubstOk.signature {P B Ψ Q C Γ Φ Δ Ξ R ν t ks ts es}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R ν)
    (hi : SignatureInstance P C Γ t ks ts es) :
    SignatureInstance P C Δ t ks (ts.map (substTyValues ν)) (es.map (substEffValues ν)) := h.images.signature hi

theorem SubstOk.methodRows {P B Ψ Q C Γ Φ Δ Ξ R ν ms es}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R ν)
    (hr : RowAnnotations P C Γ es) (ha : MethodRowsAdmissible C Γ.length Q ms es) :
    MethodRowsAdmissible C Δ.length Q ms (es.map (substEffValues ν)) := h.images.methodRows hr ha

end Benitoite.Release.Refinement
