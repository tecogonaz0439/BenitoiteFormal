import Benitoite.Release.Refinement.CoreScopeShift

/-! # 値の番号のずらしと型付け

型付けの判断が値の変数の番号のずらしで保たれることを、判断の相互の帰納法で示す。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

mutual
  theorem HasTypeVQ.shift_values {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) {k c Δ Ξ store'}
      (hA : Builtins.ValueAssumptions P B)
      (hstore : StoreTy.WF store)
      (hpres : StoreTy.PreservesNormals store store')
      (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeVQ P B store' Q C Δ Ξ (v.rename (shiftIndex k c)) (a.shiftV k c) := by
    match h with
    | .V_Var hi ho => exact .V_Var (hm.lookup _ _ hi ho) ((Ty.ordinary_shiftV _ _ _).mpr ho)
    | .V_Const (c := con) hc =>
      have he : (Const.type con).shiftV k c = Const.type con := by
        cases con <;> rfl
      rw [he]
      exact .V_Const hc
    | .V_Lam (ps := ps) hn hw hs hb hd =>
      simp only [Val.rename, renameTy_shiftIndex, upRen_shiftIndex, Ty.shiftV, shiftVTys_eq_map]
      refine .V_Lam (by simpa only [NamesWF, List.length_map] using hn) ?_ ?_ ?_ ?_
      · simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.wf hw
      · simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.sorted hs
      · have hb' := HasTypeCQ.shift_values (store' := hideBuilders store') (L' := []) hb hA hstore.hide hpres.hide
          (hm.hideFull.underParams ps) (.empty _ _ _)
          (hm.hide.conditions_params (fun p hp => (hf p hp).hideConts) ps)
        simpa only [List.length_map, Ty.shiftV_comm, Eff.shiftV_comm, Option.map_some] using hb'
      · simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.declared hd
    | .V_DependentLam (t := t) ha hb =>
      simp only [Val.rename, Ty.shiftV, ← Tel.shiftV_eq_rawBind]
      refine .V_DependentLam (hm.annotation ha) ?_
      have hh := TelBodyTy.shift_values hb hA hstore.hide hpres.hide hm.hideFull
        (fun p hp => (hf p hp).hideConts)
      simpa only [Val.rename, Tel.shiftV_eq_rawBind] using hh
    | .V_Closure (runtime := runtime) (t := t) ha hw hb =>
      change HasTypeVQ P B store' Q C Δ Ξ (.closure runtime _) ((Ty.dependentFn t).shiftV k c)
      rw [Ty.shiftV_of_wf_zero (show (Ty.dependentFn t).WF 0 0 0 from hw.contract_wf)]
      exact .V_Closure (by simpa only [Ty.shiftV_of_wf_zero (show (Ty.dependentFn t).WF 0 0 0 from hw.contract_wf)] using hm.annotation ha) hw
        (DependentClosureTy.store hb hA hstore hpres)
    | .V_List he hw hs hd =>
      exact .V_List (HasTypeEachQ.shift_values he hA hstore hpres hm hf) (hm.wf hw) (hm.sorted hs) (hm.declared hd)
    | .V_Fun hd hn hr ha hi =>
      have hh := HasTypeVQ.V_Fun (Ψ := store') (Φ := Ξ) hd hn hr (hm.admissible hA hi.types hi.rows ha) (hm.signature hi)
      simpa only [Val.rename, renameTy_shiftIndex, renameEff_shiftIndex,
        instantiatedTel_shift hi.source] using hh
    | .V_Prim hb hr hn ha hi =>
      have hh := HasTypeVQ.V_Prim (Ψ := store') (Φ := Ξ) hb hr hn (hm.primitive hA hb hi.types hi.rows ha) (hm.signature hi)
      simpa only [Val.rename, renameTy_shiftIndex, renameEff_shiftIndex,
        instantiatedTel_shift hi.source] using hh
    | .V_Op ho hn ha hi hkr =>
      have hs := ha.map (Ty.shiftV k c) (fun a ha p hp => by
        exact hA.sat_shiftV_norm (hi.types a ha) (hm.annotation (hi.types a ha)) hp)
      have hh := HasTypeVQ.V_Op (Q := Q) (Ψ := store') (Φ := Ξ) ho hn hs (hm.signature hi) hkr
      simpa only [Val.rename, renameTy_shiftIndex, renameEff_shiftIndex, List.map_nil,
        instantiatedTel_shift hi.source] using hh
    | .V_OpR ho hn hf ha hi =>
      have hs := ha.map (Ty.shiftV k c) (fun a ha p hp => by
        exact hA.sat_shiftV_norm (hi.types a ha) (hm.annotation (hi.types a ha)) hp)
      have hh := HasTypeVQ.V_OpR (Q := Q) (Ψ := store') (Φ := Ξ) ho hn hf hs (hm.signature hi)
      simpa only [Val.rename, renameTy_shiftIndex, renameEff_shiftIndex, List.map_nil,
        instantiatedTel_shift hi.source] using hh
    | .V_ExternalRef hd hw ha hi =>
      have hh := HasTypeVQ.V_ExternalRef (Q := Q) (Ψ := store') (Φ := Ξ) hd hw
        (ha.map hw (Ty.shiftV k c)) (hm.signature hi)
      simpa only [Val.rename, renameTy_shiftIndex, List.map_nil, instantiatedTel_shift hi.source] using hh
    | .V_ExternalHandle h td hd hc hr hn ha =>
      simpa only [Val.rename, renameTy_shiftIndex, Ty.shiftV, shiftVTys_eq_map] using
        HasTypeVQ.V_ExternalHandle (Ψ := store') (Φ := Ξ) h td hd hc hr
          (by simpa only [List.length_map] using hn)
          (by simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.annotation ha)
    | .V_PathBases hs => exact .V_PathBases hs
    | .V_ScopePattern hw hc hk => exact .V_ScopePattern hw hc hk
    | .V_Checked hk hc hm hrwf htw => exact .V_Checked hk hc hm hrwf htw
    | .V_CheckedRequest hk hc hv hg ht hm hrwf =>
      have hh := HasTypeVQ.shift_values (store' := store') hv hA hstore hpres retained_shift_empty
        (Ξ := []) (by simp)
      simp only [retained_shiftIndex_zero, Val.rename_identity, retained_shift_zero] at hh
      exact .V_CheckedRequest hk hc hh hg ht hm hrwf
    | .V_CheckedAt hw hrwf => exact .V_CheckedAt (CheckedWitness.shift_store hw hA hstore hpres) hrwf
    | .V_AtError (shape := shape) hs =>
      simpa only [Val.rename, hs.errorType_eq, atErrorType, Ty.shiftV, shiftVTys] using
        (HasTypeVQ.V_AtError (Ψ := store') (Q := Q) (C := C) (Γ := Δ) (Φ := Ξ) hs)
    | .V_Map hk hv hn hs ha hb =>
      exact .V_Map (HasTypeEachQ.shift_values hk hA hstore hpres hm hf)
        (HasTypeEachQ.shift_values hv hA hstore hpres hm hf) (by simpa using hn)
        (hA.sat_shiftV_norm ha (hm.annotation ha) hs)
        (hm.annotation ha) (hm.annotation hb)
    | .V_Set hv hs ha =>
      exact .V_Set (HasTypeEachQ.shift_values hv hA hstore hpres hm hf)
        (hA.sat_shiftV_norm ha (hm.annotation ha) hs) (hm.annotation ha)
    | .V_Dict (id := id) (ts := ts) hi hs ht hk hw htarget hv ha hfit =>
      have hv' := HasTypeVsQ.shift_values hv hA hstore hpres hm hf
      have he : (id.dictTys.map (Ty.subst ts [])).map (Ty.shiftV k c) =
          id.dictTys.map (Ty.subst (ts.map (Ty.shiftV k c)) []) := by
        rw [List.map_map]; exact List.map_congr_left (fun a ha => Ty.subst_shiftV_closed (hw a ha) ts k c)
      rw [he] at hv'
      have hs' := hs.map (Ty.shiftV k c) (fun a hm' p hp => by
        exact hA.sat_shiftV_norm (ht a hm') (hm.annotation (ht a hm')) hp)
      have ha' := hm.annotation ha
      simp only [Ty.shiftV, Ty.subst_shiftV_closed htarget] at ha' ⊢
      simpa only [Val.rename, renameTy_shiftIndex] using
        HasTypeVQ.V_Dict hi hs' (hm.typeAnnotations ht) (hk.shift k c) hw htarget hv' ha' hfit
    | .V_Raise (t := t) (e := e) ha hot hoe hkind =>
      have hh := hm.annotation ha
      simp only [Val.rename, renameTy_shiftIndex, Ty.shiftV, shiftVTys_eq_map,
        List.map_cons, List.map_nil, Eff.shiftV_singleFail]
      refine HasTypeVQ.V_Raise ?_ ((Ty.ordinary_shiftV _ _ _).mpr hot) ((Ty.ordinary_shiftV _ _ _).mpr hoe) (hkind.shift_values k c)
      simpa only [Ty.shiftV, shiftVTys_eq_map, List.map_cons, List.map_nil, Eff.shiftV_singleFail] using hh
    | .V_LocRef (a := a) hl hd =>
      have hw := hstore _ _ hl
      have he := Ty.shiftV_of_wf_zero hw k c
      simp only [Val.rename, Ty.shiftV, he]
      exact .V_LocRef (hpres _ _ hl trivial) (he ▸ hm.declared hd)
    | .V_LocLazy (a := a) hl hd =>
      have hw := hstore _ _ hl
      have he := Ty.shiftV_of_wf_zero hw k c
      simp only [Val.rename, Ty.shiftV, he]
      exact .V_LocLazy (hpres _ _ hl trivial) (he ▸ hm.declared hd)
    | .V_Bytes hb => exact .V_Bytes hb
    | .V_Con (cd := cd) (ts := ts) hc hn hk hw hv ha =>
      have hh := HasTypeVsQ.shift_values hv hA hstore hpres hm hf
      have he : (cd.args.map (Ty.subst ts [])).map (Ty.shiftV k c) =
          cd.args.map (Ty.subst (ts.map (Ty.shiftV k c)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => Ty.subst_shiftV_closed (hw a ha) ts k c)
      rw [he] at hh
      simp only [Val.rename, renameTy_shiftIndex, Ty.shiftV, shiftVTys_eq_map]
      exact .V_Con hc (by simpa only [List.length_map] using hn) (hk.shift k c) hw hh (by simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.annotation ha)
    | .V_Super hv hc hmemb hd =>
      exact .V_Super (HasTypeVQ.shift_values hv hA hstore hpres hm hf) hc hmemb (hm.declared hd)
    | .V_Normal hv =>
      simpa only [Ty.norm_shiftV] using (HasTypeVQ.shift_values hv hA hstore hpres hm hf).V_Normal
    | .V_Sub (vs := vs) hv hl hw hs hd hvs hdc htv =>
      have hl' := hl.rawBind (renEnv (shiftIndex k c)) (hm.transport hf)
        (B := Ctx.scope P Δ (vs.map (VClaim.shiftV k c))) (Ctx.scope_shift_le hm vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
      rw [renameTy_shiftIndex] at hl'
      refine .V_Sub (vs := vs.map (VClaim.shiftV k c)) (HasTypeVQ.shift_values hv hA hstore hpres hm hf) hl'
        (hm.wf hw) (hm.sorted hs) (hm.declared hd) ?_
        (hdc.shiftV hm (hm.transport hf)) (VClaim.shiftV_toTerm htv)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact HasTypeVQ.shift_values (hvs y hy) hA hstore hpres hm hf
    | .V_Refine (a := a) (t := t) (p := p) (vs := vs) hv hi ht hs hw he hda hdp hvs hdc htv =>
      change HasTypeVQ P B store' Q C Δ Ξ _ (.refined (a.shiftV k c) (p.shiftV k (c+1)))
      refine .V_Refine (vs := vs.map (VClaim.shiftV k c)) (t := termBind (fun i => some (.var (shiftIndex k c i))) t)
        (HasTypeVQ.shift_values hv hA hstore hpres hm hf)
        ((Ty.hasSort_shiftV _ _ _ _).mpr hi) ?_ ?_ ?_ ?_ (hm.declared hda) (hm.predDeclared hdp) ?_
        (hdc.shiftV hm (hm.transport hf)) (VClaim.shiftV_toTerm htv)
      · simp only [Val.toTerm_rename, ht, Option.map_some]
      · simpa only [Pred.shiftV, ← upValues_shiftIndex] using
          Pred.sorted_bind hs (fun i => some (.var (shiftIndex k c i)))
            (fun sort hi => (Ty.hasSort_shiftV a k c sort).mpr hi)
            (fun hi => (Ty.ordinary_shiftV _ _ _).mpr hi) hm.values hm.references
      · simpa only [hm.length, Nat.add_assoc, Nat.add_right_comm Γ.length 1 k] using
          Pred.wf_shiftV hw k (c+1)
      · have he' := ((hm.transport hf).entails_closed he).mono_scopeLe (Ctx.scope_shift_le hm vs)
        simpa only [renEnv_values, predBind_open_renaming, termBind?, termBind, Pred.shiftV, ← upValues_shiftIndex] using he'
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact HasTypeVQ.shift_values (hvs y hy) hA hstore hpres hm hf
  termination_by structural h
  theorem HasTypeVsQ.shift_values {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) {k c Δ Ξ store'}
      (hA : Builtins.ValueAssumptions P B)
      (hstore : StoreTy.WF store)
      (hpres : StoreTy.PreservesNormals store store')
      (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeVsQ P B store' Q C Δ Ξ (Val.renameList (shiftIndex k c) vs) (as.map (Ty.shiftV k c)) := by
    match h with
    | .nil => exact .nil
    | .cons hv ht => exact .cons (HasTypeVQ.shift_values hv hA hstore hpres hm hf) (HasTypeVsQ.shift_values ht hA hstore hpres hm hf)
  termination_by structural h
  theorem HasTypeEachQ.shift_values {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) {k c Δ Ξ store'}
      (hA : Builtins.ValueAssumptions P B)
      (hstore : StoreTy.WF store)
      (hpres : StoreTy.PreservesNormals store store')
      (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeEachQ P B store' Q C Δ Ξ (Val.renameList (shiftIndex k c) vs) (a.shiftV k c) := by
    match h with
    | .nil => exact .nil
    | .cons hv ht => exact .cons (HasTypeVQ.shift_values hv hA hstore hpres hm hf) (HasTypeEachQ.shift_values ht hA hstore hpres hm hf)
  termination_by structural h
  theorem HasTypeCQ.shift_values {P B store Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B store Q C Γ Φ R m a e L) {k c Δ Ξ store' L'}
      (hA : Builtins.ValueAssumptions P B)
      (hstore : StoreTy.WF store)
      (hext : StoreTy.Extends store store')
      (hm : FullShiftMap k c Γ Δ)
      (hL : LocalCtx.Shift k c L L')
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeCQ P B store' Q C Δ Ξ (R.map (Ty.shiftV k c)) (m.rename (shiftIndex k c))
        (a.shiftV k c) (Eff.shiftV k c e) L' := by
    match h with
    | .C_BuilderLet (kind := kind) ha hk hb hd =>
      simp only [Comp.rename, upRen_shiftIndex]
      refine .C_BuilderLet (by simpa only [BuilderKind.contents_rename] using hm.values.annotation ha)
        (by simpa only [BuilderKind.contents_rename, List.map_cons, List.map_nil] using hk.shift k c) ?_ (hm.values.declared hd)
      have hh := HasTypeCQ.shift_values (Ξ := Ξ.map Pred.lift) hb hA hstore hext hm.underNone (hL.extend (some kind))
        (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          simpa only [Pred.shiftV_lift] using (hf q hq).under_none)
      simpa only [Ty.shiftV_comm, Eff.shiftV_comm, Option.map_map, Option.map_some, Function.comp_def] using hh
    | .C_BuilderOp ha hk hr hv =>
      simp only [Comp.rename]
      rw [← BuilderOp.resultType_rename]
      exact .C_BuilderOp (by simpa only [BuilderKind.contents_rename] using hm.values.annotation ha)
        (by simpa only [BuilderKind.contents_rename, List.map_cons, List.map_nil] using hk.shift k c)
        (hr.shift hstore hext hL)
        (by simpa only [BuilderOp.parameters_rename] using HasTypeVsQ.shift_values hv hA hstore hext.preservesNormals hm.values hf)
    | .C_Return hv => exact .C_Return (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf)
    | .C_App hv hs =>
      have hv' := HasTypeVQ.shift_values (store' := store') hv hA hstore hext.preservesNormals hm.values hf
      simp only [Ty.shiftV, shiftVTys_eq_map] at hv'
      exact .C_App hv' (HasTypeVsQ.shift_values hs hA hstore hext.preservesNormals hm.values hf)
    | .C_DependentApp hv ht =>
      exact .C_DependentApp (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf)
        (HasTypeTelArgsQ.shift_values ht hA hstore hext.preservesNormals hm.values hf)
    | .C_Normal hb =>
      simpa only [Ty.norm_shiftV] using (HasTypeCQ.shift_values hb hA hstore hext hm hL hf).C_Normal
    | .C_If (t := t) hv ht hm' hn =>
      refine .C_If (t := termBind (fun i => some (.var (shiftIndex k c i))) t) (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf)
        (by simp only [Val.toTerm_rename, ht, Option.map_some])
        ?_ ?_
      · exact HasTypeCQ.shift_values hm' hA hstore hext hm hL
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .hyp (List.mem_append_right _ List.mem_cons_self)
            · exact (hf p hp).weaken (by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact List.mem_append_left _ hq
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
      · exact HasTypeCQ.shift_values hn hA hstore hext hm hL
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .hyp (List.mem_append_right _ List.mem_cons_self)
            · exact (hf p hp).weaken (by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact List.mem_append_left _ hq
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
    | .C_Match (obs := obs) hv ho ha hdecl hx =>
      refine .C_Match (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf)
        ?_ (HasTypeArmsQ.shift_values ha hA hstore hext hm hL hf)
        (hm.values.declared hdecl)
        (by rw [unguardedPats_rename]; exact hx.shift_values k c)
      intro t ht
      cases obs with
      | none => cases ht
      | some u =>
        cases ht
        obtain ⟨hu,s,hs⟩ := ho u rfl
        exact ⟨by simp only [Val.toTerm_rename,hu,Option.map_some],s,
          Term.hasSort_termBind hs _ hm.values.values hm.values.references⟩
    | .C_Lazy hb ha =>
      refine .C_Lazy ?_ (hm.values.annotation ha)
      exact HasTypeCQ.shift_values hb hA hstore.hide hext.preservesNormals.hide hm.hide (.empty _ _ _)
        (fun p hp => (hf p hp).hideConts)
    | .C_Escape hv ha =>
      exact .C_Escape
        (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf) (hm.values.annotation ha)
    | .C_Use hv hr hb he =>
      exact .C_Use
        (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf) hr
        (HasTypeCQ.shift_values hb hA hstore hext hm hL hf) (by cases e; exact he)
    | .C_Handle hb hc hh =>
      exact .C_Handle (HasTypeCQ.shift_values hb hA hstore hext hm hL hf)
        (by simpa only [Eff.shiftV_union,handled_shift_values,handled_rename] using hc.shiftV k c)
        (HasTypeClausesQ.shift_values hh hA hstore hext hm hL hf)
    | .C_Handle_Fail hb hc hn hh =>
      simp only [Comp.rename,Eff.shiftV_union]
      exact .C_Handle_Fail (HasTypeCQ.shift_values hb hA hstore hext hm hL hf)
        (by simpa only [Eff.shiftV_union,Eff.shiftV_singleFail] using hc.shiftV k c)
        (hn.shift_values k c) (HasFailureClause.shift_values hh hA hstore hext hm hL hf)
    | .C_Resume hi hv hd =>
      exact .C_Resume (hm.lookup _ _ hi)
        (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf) (hm.values.declared hd)
    | .C_ResumeNorm hi hv hd =>
      have hv' := HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf
      have hd' := hm.values.declared hd
      have hh := HasTypeCQ.C_ResumeNorm (R := R.map (Ty.shiftV k c)) (Δ := L') (hm.lookup _ _ hi)
        (by simpa only [← Ty.norm_shiftV] using hv')
        (by simpa only [← Ty.norm_shiftV] using hd')
      simpa only [Ty.norm_shiftV, Eff.norm_shiftV, Comp.rename, Val.rename] using hh
    | .C_ResumeLNorm (b := b) (t := t) (ε := ε) (R' := r) hl hr hv hd =>
      have hw := hstore _ _ hl
      have hb := Ty.shiftV_of_wf_zero hw.1 k c
      have ht := Ty.shiftV_of_wf_zero hw.2.1 k c
      have he := Eff.shiftV_of_wf_zero hw.2.2.1 k c
      have hbr : b.norm.shiftV k c = b.norm := by rw [← Ty.norm_shiftV, hb]
      have hR : r.map (Ty.shiftV k c) = r := by
        cases ho : r with
        | none => rfl
        | some a => exact congrArg some (Ty.shiftV_of_wf_zero (hw.2.2.2.2 a ho) k c)
      have comm (R : Option Ty) : (R.map Ty.norm).map (Ty.shiftV k c) =
          (R.map (Ty.shiftV k c)).map Ty.norm := by
        cases R <;> simp only [Option.map_none, Option.map_some, Ty.norm_shiftV]
      have hr' := congrArg (Option.map (Ty.shiftV k c)) hr
      rw [comm, comm, hR] at hr'
      have hv' := HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf
      simp only [Comp.rename, Val.rename, ←Ty.norm_shiftV, ←Eff.norm_shiftV, hb, ht, he] at hv' ⊢
      exact .C_ResumeLNorm (hext _ _ hl) hr' hv' (by simpa only [←Ty.norm_shiftV, ht] using hm.values.declared hd)
    | .C_ResumeL (b := b) (t := t) (ε := ε) (R := r) hl hv hd =>
      have hw := hstore _ _ hl
      have hb := Ty.shiftV_of_wf_zero hw.1 k c
      have ht := Ty.shiftV_of_wf_zero hw.2.1 k c
      have he := Eff.shiftV_of_wf_zero hw.2.2.1 k c
      have hr : r.map (Ty.shiftV k c) = r := by
        cases ho : r with
        | none => rfl
        | some x => simp only [Option.map_some]; exact congrArg some (Ty.shiftV_of_wf_zero (hw.2.2.2.2 x ho) k c)
      have hv' := HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf
      simp only [Comp.rename, Val.rename, hb, ht, he, hr] at hv' ⊢
      exact .C_ResumeL (hext _ _ hl) hv' (by simpa only [ht] using hm.values.declared hd)
    | .C_Meth hv hc hmeth hn hs hi hr hargs hvs ha hkr =>
      simp only [Comp.rename, renameTy_shiftIndex, renameEff_shiftIndex]
      have hs' := hs.map (Ty.shiftV k c) (fun a hm' p hp => by
        have hat := hi.types a (List.mem_append_left _ hm')
        exact hA.sat_shiftV_norm hat (hm.values.annotation hat) hp)
      have hargs' := Tel.arguments_shift hargs k c
      rw [instantiatedTel_shift_eq hi.source] at hargs'
      simp only [List.map_append, List.map_cons, List.map_nil] at hargs'
      exact .C_Meth (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf) hc hmeth hn hs'
        (by simpa only [List.map_append, List.map_cons, List.map_nil] using hm.values.signature hi)
        (hm.values.methodRows hi.rows hr) hargs' (HasTypeVsQ.shift_values hvs hA hstore hext.preservesNormals hm.values hf)
        (hm.values.annotation ha) hkr
    | .C_MethR hv hc hmeth hn hs hi hr hargs hvs ha hfitR =>
      simp only [Comp.rename, renameTy_shiftIndex, renameEff_shiftIndex]
      have hs' := hs.map (Ty.shiftV k c) (fun a hm' p hp => by
        have hat := hi.types a (List.mem_append_left _ hm')
        exact hA.sat_shiftV_norm hat (hm.values.annotation hat) hp)
      have hargs' := Tel.arguments_shift hargs k c
      rw [instantiatedTel_shift_eq hi.source] at hargs'
      simp only [List.map_append, List.map_cons, List.map_nil] at hargs'
      exact .C_MethR (HasTypeVQ.shift_values hv hA hstore hext.preservesNormals hm.values hf) hc hmeth hn hs'
        (by simpa only [List.map_append, List.map_cons, List.map_nil] using hm.values.signature hi)
        (hm.values.methodRows hi.rows hr) hargs' (HasTypeVsQ.shift_values hvs hA hstore hext.preservesNormals hm.values hf)
        (hm.values.annotation ha) hfitR
    | .C_External (ts := ts) hd hw ha hargs =>
      have hh := HasTypeTelArgsQ.shift_values hargs hA hstore hext.preservesNormals hm.values hf
      have he := instantiatedTel_shift_eq hw.annotation.wf ts [] k c
      simp only [List.map_nil] at he
      change Tel.shiftV k c (Tel.bind (typeEnv _) _) = _ at he
      rw [he] at hh
      simpa only [Comp.rename, renameTy_shiftIndex] using HasTypeCQ.C_External hd hw (ha.map hw _) hh
    | .C_IssuePathBases b sg hb hk ho hp hr he =>
      exact .C_IssuePathBases b sg hb hk ho hp hr he
    | .C_CheckAt (bases := bases) hc =>
      have hh := AtCallAdmissible.shift_values hc hA hstore hext.preservesNormals hm.values hf
      cases bases <;> simpa only [Comp.rename, renameTy_shiftIndex, Ty.shiftV, shiftVTys,
        Eff.shiftV, Eff.empty] using
        (HasTypeCQ.C_CheckAt (R := R.map (Ty.shiftV k c)) (Δ := L')
          hh)
    | .C_Sub (vs := vs) ht hl hc hw hs hd hvs hdc htv =>
      have hl' := hl.rawBind (renEnv (shiftIndex k c)) (hm.values.transport hf)
        (B := Ctx.scope P Δ (vs.map (VClaim.shiftV k c))) (Ctx.scope_shift_le hm.values vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
      rw [renameTy_shiftIndex] at hl'
      refine .C_Sub (vs := vs.map (VClaim.shiftV k c)) (HasTypeCQ.shift_values ht hA hstore hext hm hL hf) hl'
        (hc.shiftV k c) (hm.values.wf hw) (hm.values.sorted hs) (hm.values.declared hd) ?_
        (hdc.shiftV hm.values (hm.values.transport hf)) (VClaim.shiftV_toTerm htv)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact HasTypeVQ.shift_values (hvs y hy) hA hstore hext.preservesNormals hm.values hf
    | .C_Eff ht hc => exact .C_Eff (HasTypeCQ.shift_values ht hA hstore hext hm hL hf) (hc.shiftV k c)
    | .C_Let (a := x) ht hb hd =>
      simp only [Comp.rename, upRen_shiftIndex]
      refine .C_Let (HasTypeCQ.shift_values ht hA hstore hext hm hL hf) ?_ (hm.values.declared hd)
      have hb' := HasTypeCQ.shift_values (store' := store') (L' := localExtend 1 L') hb hA hstore hext
        (hm.underParams [x]) (hL.extend none) (hm.values.conditions_params hf [x])
      simp only [List.length_cons, List.length_nil, Nat.zero_add, List.map_cons, List.map_nil,
        Ty.shiftV_comm, Eff.shiftV_comm, Option.map_map] at hb'
      have hr : (fun x => (x.shiftV 1 0).shiftV k (c+1)) =
          (fun x : Ty => (x.shiftV k c).shiftV 1 0) := funext (fun x => Ty.shiftV_comm x 1 k c)
      simpa only [bindParams, Ctx.extend, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, Nat.zero_add, liftMany_one,
        Option.map_map, Function.comp_def, hr] using hb'

  termination_by structural h
  theorem HasTypeArmsQ.shift_values {P B store Q C Γ Φ R obs arms a b e L}
      (h : HasTypeArmsQ P B store Q C Γ Φ R obs arms a b e L) {k c Δ Ξ store' L'}
      (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store)
      (hext : StoreTy.Extends store store') (hm : FullShiftMap k c Γ Δ)
      (hL : LocalCtx.Shift k c L L')
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeArmsQ P B store' Q C Δ Ξ (R.map (Ty.shiftV k c))
        (obs.map (termBind (fun i => some (.var (shiftIndex k c i))))) (Arm.renameList (shiftIndex k c) arms) (a.shiftV k c) (b.shiftV k c) (e.shiftV k c) L' := by
    match h with
    | .nil ha => exact .nil (hm.values.annotation ha)
    | .plain (δ := δ) (alts := alts) (links := links) hp hvf hfw hw hb hs =>
      have hw' := hw.rename_paths hm.values.values hm.values.references hm.values.declarationRenaming.images
      have hfw' := FactsWF.rename_fields (ξ := shiftIndex k c) hvf hfw
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.values)
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.references)
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.declarationRenaming.images)
      have hmF := Entails.extend_conditions hf (pathFacts_rename obs (matchedTests alts) (shiftIndex k c))
      have heF := Entails.extend_conditions hf (pathFacts_rename obs (excludedTests alts) (shiftIndex k c))
      have hconds := Entails.extend_conditions (hm.values.conditions_params hmF δ) (fieldFacts_shiftV (obs := obs) hvf)
      refine .plain (hp.shift_values k c) (by simpa only [List.length_map] using hvf)
        (by simpa only [List.length_map] using hfw') hw' ?_ (HasTypeArmsQ.shift_values hs hA hstore hext hm hL heF)
      have hh := HasTypeCQ.shift_values hb hA hstore hext (hm.underParams δ)
        (hL.localExtend δ.length) hconds
      simpa only [List.length_map,Option.map_map,Function.comp_def,
        Ty.shiftV_comm,Eff.shiftV_comm,hp.2.1,upRen_shiftIndex,
          List.cons_append,List.nil_append,Pred.shiftV,shiftIndex] using hh
    | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
      have hw' := hw.rename_paths hm.values.values hm.values.references hm.values.declarationRenaming.images
      have hfw' := FactsWF.rename_fields (ξ := shiftIndex k c) hvf hfw
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.values)
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.references)
        (by simpa only [upRen_shiftIndex,renEnv_values] using (hm.underParams δ).values.declarationRenaming.images)
      have hmF := Entails.extend_conditions hf (pathFacts_rename obs (matchedTests alts) (shiftIndex k c))
      have hconds := Entails.extend_conditions (hm.values.conditions_params hmF δ) (fieldFacts_shiftV (obs := obs) hvf)
      have hgAnn := (hm.underParams δ).hide.values.annotation hgp
      refine .guarded (hp.shift_values k c) (by simpa only [List.length_map] using hvf)
        (by simpa only [List.length_map] using hfw') hw' (by simpa only [Ty.shiftV,List.length_map] using hgAnn) ?_ ?_
        (HasTypeArmsQ.shift_values hs hA hstore hext hm hL hf)
      · have hh := HasTypeCQ.shift_values hg hA hstore hext (hm.underParams δ).hide
          (hL.localExtend δ.length) (fun p hp => (hconds p hp).hideConts)
        simpa only [List.length_map,Option.map_none,Ty.shiftV,Eff.shiftV,Eff.empty,shiftVTys,
          hp.2.1,upRen_shiftIndex] using hh
      · have hconds' := Entails.extend_conditions hconds
          (added := [p.open (.boolean true)])
          (added' := [(p.shiftV k (c+δ.length+1)).open (.boolean true)])
          (by
            simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
            simpa only [Pred.shiftV,←upValues_shiftIndex,termBind_boolean] using
              predBind_open_renaming (shiftIndex k (c+δ.length)) p (.boolean true))
        have hh := HasTypeCQ.shift_values hb hA hstore hext (hm.underParams δ) (hL.localExtend δ.length) hconds'
        simpa only [List.length_map,Option.map_map,Function.comp_def,
          Ty.shiftV_comm,Eff.shiftV_comm,hp.2.1,upRen_shiftIndex,
          List.cons_append,List.nil_append,Pred.shiftV,shiftIndex] using hh
  termination_by structural h

  theorem HasTypeClausesQ.shift_values {P B store Q C Γ Φ R eb cs t e L}
      (h : HasTypeClausesQ P B store Q C Γ Φ R eb cs t e L) {k c Δ Ξ store' L'}
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hext : store.Extends store')
      (hm : FullShiftMap k c Γ Δ) (_hL : LocalCtx.Shift k c L L')
      (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)) :
      HasTypeClausesQ P B store' Q C Δ Ξ (R.map (Ty.shiftV k c)) (eb.shiftV k c)
        (Clause.renameList (shiftIndex k c) cs) (t.shiftV k c) (e.shiftV k c) L' := by
    match h with
    | .nil => exact .nil
    | .cons (sg := sg) hc hnames hN hK hw hb hs =>
      refine .cons (hc.shift_values k c) hnames hN hK hw ?_
        (HasTypeClausesQ.shift_values hs hA hstore hext hm _hL hf)
      have hh := HasTypeCQ.shift_values (L' := []) hb hA hstore.hide hext.preservesNormals.hide
        (hm.clause sg hw t e) (.empty _ _ _) (hm.conditions_clause hf sg hw t e)
      simpa only [Option.map_map,Function.comp_def,Ty.shiftV_comm,Eff.shiftV_comm,
        ←shiftTypes_shiftV,←shiftRowsTypes_shiftV,hN,upRen_shiftIndex] using hh
    | .consRanges (od := od) hd hl hn hN hK hw hb hs =>
      refine .consRanges hd hl hn hN hK hw ?_ (HasTypeClausesQ.shift_values hs hA hstore hext hm _hL hf)
      intro us hu
      let sg := od.sigR us
      have hh := HasTypeCQ.shift_values (L' := []) (hb us hu) hA hstore.hide hext.preservesNormals.hide
        (hm.clause sg (hw us hu) t e) (.empty _ _ _) (hm.conditions_clause hf sg (hw us hu) t e)
      dsimp only [sg] at hh
      simpa only [Surface.OpenRangeRename.comp_instR_shift,Option.map_map,Function.comp_def,Ty.shiftV_comm,Eff.shiftV_comm,
        ←shiftTypes_shiftV,←shiftRowsTypes_shiftV,OpDecl.sigR_params_length,hN,upRen_shiftIndex] using hh
  termination_by structural h

  theorem HasFailureClause.shift_values {P B store Q C Γ Φ E R cs t e L}
      (h : HasFailureClause P B store Q C Γ Φ E R cs t e L) {k c Δ Ξ store' L'}
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (hext : store.Extends store')
      (hm : FullShiftMap k c Γ Δ) (_hL : LocalCtx.Shift k c L L')
      (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)) :
      HasFailureClause P B store' Q C Δ Ξ (E.shiftV k c) (R.map (Ty.shiftV k c))
        (Clause.renameList (shiftIndex k c) cs) (t.shiftV k c) (e.shiftV k c) L' := by
    match h with
    | .one ha ht he hb =>
      simp only [Clause.renameList,renameTy_shiftIndex]
      refine .one (hm.values.annotation ha) (hm.values.annotation ht) (hm.values.rowAnnotations he) ?_
      have hh := HasTypeCQ.shift_values (L' := []) hb hA hstore.hide hext.preservesNormals.hide
        (hm.failure E) (.empty _ _ _) (hm.conditions_failure hf E)
      simpa only [Option.map_map,Function.comp_def,Ty.shiftV_comm,Eff.shiftV_comm,
        ←shiftTypes_shiftV,←shiftRowsTypes_shiftV,upRen_shiftIndex,renameTy_shiftIndex] using hh
  termination_by structural h

  theorem HasTypeTelArgsQ.shift_values {P B store Q C Γ Φ vs t a e}
      (h : HasTypeTelArgsQ P B store Q C Γ Φ vs t a e) {k c Δ Ξ store'}
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF)
      (hpres : StoreTy.PreservesNormals store store') (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      HasTypeTelArgsQ P B store' Q C Δ Ξ (Val.renameList (shiftIndex k c) vs)
        (Tel.shiftV k c t) (a.shiftV k c) (e.shiftV k c) := by
    match h with
    | .done ha => exact .done (hm.annotation ha)
    | .param ha hv ht =>
      apply HasTypeTelArgsQ.param (hm.annotation ha) (HasTypeVQ.shift_values hv hA hstore hpres hm hf)
      rw [Tel.open_shift]
      exact HasTypeTelArgsQ.shift_values ht hA hstore hpres hm hf

  termination_by structural h
  theorem TelBodyTy.shift_values {P B store Q C Γ Φ t body}
      (h : TelBodyTy P B store Q C Γ Φ t body) {k c Δ Ξ store'}
      (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
      (hext : store.Extends store') (hm : FullShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      TelBodyTy P B store' Q C Δ Ξ (Tel.shiftV k c t)
        (body.rename (upRen (telBinders t) (shiftIndex k c))) := by
    match h with
    | .done hb =>
      simpa only [Tel.shiftV, telBinders, upRen_shiftIndex, Nat.not_lt_zero, ↓reduceIte,
        Nat.sub_zero, Nat.add_zero, Option.map_some] using
        TelBodyTy.done (HasTypeCQ.shift_values hb hA hw hext hm (.empty _ _ _) hf)
    | .param (a := a) (rest := rest) hb =>
      have hh := TelBodyTy.shift_values hb hA hw hext (hm.underParams [a])
        (hm.values.conditions_params hf [a])
      apply TelBodyTy.param
      simpa only [bindParams_single, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, Nat.zero_add, liftMany_one, Tel.shiftV, telBinders,
        upRen_shiftIndex, Nat.add_assoc, Nat.add_comm 1] using hh
  termination_by structural h

  theorem CaptureOk.store {P B store R Γ Φ cap} (h : CaptureOk P B store R Γ Φ cap) {store'}
      (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hp : store.PreservesNormals store') :
      CaptureOk P B store' R Γ Φ cap := by
    match h with
    | .mk hg hn hs hr hf hc hi he hvs hdc htv =>
      refine .mk hg hn hs hr hf hc ?_ he ?_ hdc htv
      · exact fun i a hx => ImageOk.store (hi i a hx) hA hw hp
      · intro x hx
        have hh := HasTypeVQ.shift_values (hvs x hx) (k := 0) (c := 0) hA hw hp
          ⟨rfl, by intro i a h _; simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using h⟩
          (Ξ := []) (fun p hp => by cases hp)
        simpa only [shiftIndex_zero, Val.rename_identity, Ty.shiftV_zero] using hh
  termination_by structural h

  theorem ImageOk.store {P B store Q C Δ Ξ R ν i a}
      (h : ImageOk P B store Q C Δ Ξ R ν i a) {store'}
      (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hp : store.PreservesNormals store') :
      ImageOk P B store' Q C Δ Ξ R ν i a := by
    match h with
    | .ordinary ho hv =>
      refine .ordinary ho ?_
      have hh := HasTypeVQ.shift_values hv (k := 0) (c := 0) hA hw hp
        ⟨rfl, by intro i a h _; simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using h⟩
        (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
      simpa only [shiftIndex_zero, Val.rename_identity, Ty.shiftV_zero] using hh
    | .hidden hn hc => exact .hidden hn hc
    | .contLoc ha hb hc hl ht hr => exact .contLoc ha hb hc hl (hp _ _ ht trivial) hr
    | .contVar ha hv ht => exact .contVar ha hv ht
  termination_by structural h

  theorem DependentClosureTy.store {P B store q t} (h : DependentClosureTy P B store q t) {store'}
      (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hp : store.PreservesNormals store') :
      DependentClosureTy P B store' q t := by
    match h with
    | .mk hc hb hs ha =>
      refine .mk (CaptureOk.store hc hA hw.hide hp.hide.preservesNormals) ?_ hs ha
      have hh := TelBodyTy.shift_values hb (k := 0) (c := 0) hA hw.hide hp.hide ⟨rfl, by intro i a h; simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using h⟩ (Ξ := _)
        (fun p hp => by rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
      simpa only [Tel.shiftV_zero, shiftIndex_zero, upRen_identity, Comp.rename_identity] using hh
  termination_by structural h

  theorem CheckedWitness.shift_store {P B store o kind range snapshot target request}
      (h : CheckedWitness P B store o kind range snapshot target request) {store'}
      (hA : Builtins.ValueAssumptions P B) (hstore : store.WF)
      (hpres : store.PreservesNormals store') :
      CheckedWitness P B store' o kind range snapshot target request := by
    match h with
    | .plain hk hc ht hm htw => exact .plain hk hc ht hm htw
    | .request hk hc hv hg ht hm =>
      have hh := HasTypeVQ.shift_values (store' := store') hv hA hstore hpres retained_shift_empty
        (Ξ := []) (by simp)
      simp only [retained_shiftIndex_zero, Val.rename_identity, retained_shift_zero] at hh
      exact .request hk hc hh hg ht hm

  termination_by structural h
  theorem AtCallAdmissible.shift_values {P B store Q C Γ Φ kind name shape bases pattern input index}
      (h : AtCallAdmissible P B store Q C Γ Φ kind name shape bases pattern input index)
      {k c Δ Ξ store'} (hA : Builtins.ValueAssumptions P B) (hstore : store.WF)
      (hpres : store.PreservesNormals store') (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      AtCallAdmissible P B store' Q C Δ Ξ kind name
        {shape with errorType := shape.errorType.shiftV k c}
        (match bases with | none => none | some b => some (b.rename (shiftIndex k c)))
        (pattern.rename (shiftIndex k c)) (input.rename (shiftIndex k c)) index := by
    match h with
    | .mk (inputTy := inputTy) hs hk hb hp ht hv hw hi =>
      have hb' := fun b (he : bases = some b) =>
        HasTypeVQ.shift_values (hb b he) hA hstore hpres hm hf
      have he : {shape with errorType := shape.errorType.shiftV k c} = shape := by
        have hx : shape.errorType.shiftV k c = shape.errorType := by
          rw [hs.errorType_eq]; rfl
        simp only [hx]
      rw [he]
      refine AtCallAdmissible.mk (inputTy := inputTy) hs hk ?_ (HasTypeVQ.shift_values hp hA hstore hpres hm hf) ht ?_ hw hi
      · intro v he
        cases bases with
        | none => cases he
        | some b =>
          cases he
          exact hb' b rfl
      · have hh := HasTypeVQ.shift_values hv hA hstore hpres hm hf
        rcases ht with ⟨rfl, ht⟩ | ht
        · exact hh
        · simpa only [← Ty.norm_shiftV, Ty.shiftV_of_wf_zero ht.2.1] using hh
    | .text (inputTy := inputTy) hs hk hb hp ht hv hw hi =>
      have hb' := fun b (he : bases = some b) =>
        HasTypeVQ.shift_values (hb b he) hA hstore hpres hm hf
      have he : {shape with errorType := shape.errorType.shiftV k c} = shape := by
        have hx : shape.errorType.shiftV k c = shape.errorType := by
          rw [hs.errorType_eq]; rfl
        simp only [hx]
      rw [he]
      refine AtCallAdmissible.text (inputTy := inputTy) hs hk ?_ (HasTypeVQ.shift_values hp hA hstore hpres hm hf) ht ?_ hw hi
      · intro v he
        cases bases with
        | none => cases he
        | some b =>
          cases he
          exact hb' b rfl
      · have hh := HasTypeVQ.shift_values hv hA hstore hpres hm hf
        rcases ht with ⟨rfl, ht⟩ | ht
        · exact hh
        · simpa only [← Ty.norm_shiftV, Ty.shiftV_of_wf_zero ht.2.1] using hh

  termination_by structural h
end

end Benitoite.Release.Refinement
