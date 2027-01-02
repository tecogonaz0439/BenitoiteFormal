import Benitoite.Release.Refinement.CoreScopeValueSubst

/-! # 観測の像の型付けと値の代入

観測の像の型付け `ObsTyped` は、値の代入で保たれる。項の像が欠ける場合（閉包などの観測できない値を代入した
変数）は、型が観測できない（`ObsSubst`）。部分型と篩の主張の列は、`VClaims.substV` の列へ移す。
-/

namespace Benitoite.Release.Refinement
variable {P : Program} {B : Builtins}

theorem termBind?_const_toTerm {c : Const} {t : Term} (ht : (Val.const c).toTerm? = some t) (ν : ObservationEnv) :
    termBind? ν t = some t := by
  cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> rfl

mutual
  theorem ObsTyped.subst {store Q C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) (hA : Builtins.ValueAssumptions P B)
      {Δ Ξ σ ws} (ht : TypedImages P B store Q C Γ Δ Ξ σ) (hws : VClaims.Justified P B C Δ Ξ ws)
      (hfw : ∀ p ∈ Γ.facts ++ Φ,
        Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
      ObsSubst P B C Δ Ξ σ t a := by
    match h with
    | .O_Var (i := i) (a := a) hi ho =>
      have he : termBind? (valEnv σ).values (.var i) = (σ i).toTerm? := rfl
      cases htm : (σ i).toTerm? with
      | none => exact ObsSubst.of_none (he.trans htm) ((ht i a hi ho).nonObs_of_toTerm_none htm)
      | some t' => exact ObsSubst.of_some (he.trans htm) ((ht i a hi ho).toObsTyped htm)
    | .O_Const (c := con) hc htc =>
      refine ObsSubst.of_some (termBind?_const_toTerm htc _) ?_
      rw [substTyValues, Const.type_bind_values]; exact .O_Const hc htc
    | .O_Bytes hb => exact ObsSubst.of_some rfl (.O_Bytes hb)
    | .O_Con (cd := cd) (ts := ts) hc hn hk hw hs ha =>
      have hh := ObsSlots.subst hs hA ht hws hfw
      have he : (cd.args.map (Ty.subst ts [])).map (substTyValues σ) =
          cd.args.map (Ty.subst (ts.map (substTyValues σ)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => Ty.substV_subst_closed (hw a ha) ts (valEnv σ).values)
      rw [he] at hh
      refine ObsSubst.of_some rfl ?_
      simp only [substTyValues, Ty.bind_data]
      exact .O_Con hc (by simpa only [List.length_map] using hn) (hk.subst σ) hw hh
        (by simpa only [substTyValues_eq_bind, substTyValues, Ty.bind_data] using ht.annotation ha)
    | .O_List he hw hs hd =>
      exact ObsSubst.of_some rfl (.O_List (ObsEach.subst he hA ht hws hfw) (ht.wf hw hs) (ht.sorted hs)
        (hd.bind_values ht.declaration))
    | .O_Map hk hv hn hs ha hb =>
      exact ObsSubst.of_some rfl (.O_Map (ObsEach.subst hk hA ht hws hfw) (ObsEach.subst hv hA ht hws hfw)
        (by simpa only [bindSlots_length] using hn) (ht.sat_normal hA ha hs) (ht.annotation ha) (ht.annotation hb))
    | .O_Set hv hs ha =>
      exact ObsSubst.of_some rfl (.O_Set (ObsEach.subst hv hA ht hws hfw) (ht.sat_normal hA ha hs) (ht.annotation ha))
    | .O_Checked hk hc hm hrwf htw => exact ObsSubst.of_some rfl (.O_Checked hk hc hm hrwf htw)
    | .O_CheckedRequest hk hc hv hg htg hm hrwf => exact ObsSubst.of_some rfl (.O_CheckedRequest hk hc hv hg htg hm hrwf)
    | .O_CheckedAt hw hrwf => exact ObsSubst.of_some rfl (.O_CheckedAt hw hrwf)
    | .O_AtError (shape := shape) (detail := d) hs =>
      refine ObsSubst.of_some (t' := .dataValue "Scope.ScopeError.At" [some d.publicTree.toTerm])
        (by simp only [termBind?, bindSlots, slotBind, ScopePublic.PublicTree.termBind_toTerm]) ?_
      simpa only [hs.errorType_eq, atErrorType, substTyValues, Ty.bind, Ty.rawBind, rawBindTys, Ty.norm,
        Ty.normTys] using (ObsTyped.O_AtError (B := B) (C := C) (Γ := Δ) (Φ := Ξ) (detail := d) hs)
    | .O_Normal hv =>
      have ih := ObsTyped.subst hv hA ht hws hfw
      unfold ObsSubst at ih ⊢
      simpa only [substTyValues_norm_source] using ih
    | .O_Sub (t := t) (vs := vs) hv hl hw hs hd hvs hsub =>
      have ih := ObsTyped.subst hv hA ht hws hfw
      have ihs : ∀ y ∈ vs, ObsSubst P B C Δ Ξ σ y.t y.d := fun y hy => ObsTyped.subst (hvs y hy) hA ht hws hfw
      obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw ihs hsub
      have hl' := hl.rawBindWith (valEnv σ) ht.core (VClaims.substV_facts (vs := vs) hfw) le
      cases hterm : termBind? (valEnv σ).values t with
      | none =>
        exact ObsSubst.of_none hterm
          (Ty.nonObs_substTyValues.mpr (hl'.nonObs (Ty.nonObs_substTyValues.mp (ih.none_of hterm))))
      | some t' =>
        refine ObsSubst.of_some hterm (.O_Sub (ih.some_of hterm) (.trans (.convert ?_) (.trans hl' (.convert ?_)))
          (ht.wf hw hs) (ht.sorted hs) (hd.bind_values ht.declaration) j s) <;>
          simp only [substTyValues, Ty.bind, Ty.norm_idem]
    | .O_Refine (t := t) (a := a) (p := p) (vs := vs) hv hi hs hw he hda hdp hvs hsub =>
      have ih := ObsTyped.subst hv hA ht hws hfw
      have ihs : ∀ y ∈ vs, ObsSubst P B C Δ Ξ σ y.t y.d := fun y hy => ObsTyped.subst (hvs y hy) hA ht hws hfw
      obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw ihs hsub
      have hty : substTyValues σ (.refined a p) =
          (Ty.refined (substTyValues σ a) (predBind (upValues (valEnv σ).values) p)).norm := by
        simp only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem]
      cases hterm : termBind? (valEnv σ).values t with
      | none =>
        refine ObsSubst.of_none hterm ?_
        rw [hty]; exact (Ty.nonObs_norm _).mpr (ih.none_of hterm)
      | some t' =>
        refine ObsSubst.of_some hterm ?_
        rw [hty]
        have hs' := Pred.sorted_bind hs (valEnv σ).values (fun _ h => Ty.hasSort_bind h (valEnv σ))
          (fun h => Ty.ordinary_bind h (valEnv σ) (ht.core (Φ := [])).typeImages) ht.values ht.references
        refine .O_Normal (.O_Refine (vs := VClaims.substV σ Γ ws vs) (ih.some_of hterm) (Ty.hasSort_bind hi (valEnv σ))
          hs' (Pred.wf_of_sorted hs') ?_ (hda.bind_values ht.declaration) (hdp.bind_values ht.declaration) j s)
        rw [← predBind_open_of_some _ p t t' hterm]
        exact ht.core.entails_closedWith (VClaims.substV_facts (vs := vs) hfw) le he
  termination_by structural h

  theorem ObsSlots.subst {store Q C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) (hA : Builtins.ValueAssumptions P B)
      {Δ Ξ σ ws} (ht : TypedImages P B store Q C Γ Δ Ξ σ) (hws : VClaims.Justified P B C Δ Ξ ws)
      (hfw : ∀ p ∈ Γ.facts ++ Φ,
        Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
      ObsSlots P B C Δ Ξ (bindSlots (valEnv σ).values ss) (as.map (substTyValues σ)) := by
    match h with
    | .nil => exact .nil
    | .consSome (t := t) hx hs =>
      have ih := ObsSlots.subst hs hA ht hws hfw
      have hx' := ObsTyped.subst hx hA ht hws hfw
      cases he : termBind? (valEnv σ).values t with
      | none =>
        simp only [bindSlots, slotBind, he, List.map_cons]
        exact .consNone (hx'.none_of he) ih
      | some t' =>
        simp only [bindSlots, slotBind, he, List.map_cons]
        exact .consSome (hx'.some_of he) ih
    | .consNone ho hs =>
      simp only [bindSlots, slotBind, List.map_cons]
      exact .consNone (Ty.nonObs_substTyValues.mpr (ho.rawBind _)) (ObsSlots.subst hs hA ht hws hfw)
  termination_by structural h

  theorem ObsEach.subst {store Q C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) (hA : Builtins.ValueAssumptions P B)
      {Δ Ξ σ ws} (ht : TypedImages P B store Q C Γ Δ Ξ σ) (hws : VClaims.Justified P B C Δ Ξ ws)
      (hfw : ∀ p ∈ Γ.facts ++ Φ,
        Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
      ObsEach P B C Δ Ξ (bindSlots (valEnv σ).values ss) (substTyValues σ a) := by
    match h with
    | .nil => exact .nil
    | .consSome (t := t) hx hs =>
      have ih := ObsEach.subst hs hA ht hws hfw
      have hx' := ObsTyped.subst hx hA ht hws hfw
      cases he : termBind? (valEnv σ).values t with
      | none =>
        simp only [bindSlots, slotBind, he]
        exact .consNone (hx'.none_of he) ih
      | some t' =>
        simp only [bindSlots, slotBind, he]
        exact .consSome (hx'.some_of he) ih
    | .consNone ho hs =>
      simp only [bindSlots, slotBind]
      exact .consNone (Ty.nonObs_substTyValues.mpr (ho.rawBind _)) (ObsEach.subst hs hA ht hws hfw)
  termination_by structural h
end

/-- 部分型の導出と主張の列を、値の代入の行き先へ移す。行き先の列は `VClaims.substV` の列である。 -/
theorem Ty.LeQ.valueSubst {store Q C Γ Φ Δ Ξ σ a b} {vs : List VClaim} (hl : Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b)
    (hA : Builtins.ValueAssumptions P B) (ht : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (hvs : ∀ x ∈ vs, ObsTyped P B C Γ Φ x.t x.d) (hsub : VClaims.SubOk P Γ Φ vs) :
    ∃ vs', (∀ x ∈ vs', ObsTyped P B C Δ Ξ x.t x.d) ∧ VClaims.SubOk P Δ Ξ vs' ∧
      Ty.LeQ P P.logic (Ctx.scope P Δ vs') Δ Ξ (substTyValues σ a) (substTyValues σ b) := by
  obtain ⟨ws, hws, hfw⟩ := ht.facts_scoped hf
  obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw (fun x hx => (hvs x hx).subst hA ht hws hfw) hsub
  have hl' := hl.rawBindWith (valEnv σ) ht.core (VClaims.substV_facts (vs := vs) hfw) le
  refine ⟨_, j, s, .trans (.convert ?_) (.trans hl' (.convert ?_))⟩ <;> simp only [substTyValues, Ty.bind, Ty.norm_idem]

/-- 篩の型付けを値の代入の行き先へ移す（`v'` は値の像で、その型付けを受ける）。 -/
theorem HasTypeVQ.refine_valueSubst {store Q C Γ Φ Δ Ξ σ v a t p sort} {vs : List VClaim} {v' : Val}
    (hv : HasTypeVQ P B store Q C Γ Φ v a) (hv' : HasTypeVQ P B store Q C Δ Ξ v' (substTyValues σ a))
    (hA : Builtins.ValueAssumptions P B) (ht : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p))
    (hobs : ∀ {u s}, v.toTerm? = some u → u.HasSort Γ s → v'.toTerm? = some (termBind (valEnv σ).values u))
    (hi : a.HasSort sort) (hterm : v.toTerm? = some t) (hs : Pred.Sorted Γ (some a) p)
    (he : Entails P.logic (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) (p.open t))
    (hda : Ty.Declared P C Γ a) (hdp : Pred.Declared P C Γ (some a) p)
    (hvs : ∀ x ∈ vs, ObsTyped P B C Γ Φ x.t x.d) (hsub : VClaims.SubOk P Γ Φ vs) :
    HasTypeVQ P B store Q C Δ Ξ v' (substTyValues σ (.refined a p)) := by
  obtain ⟨u, hu, hus⟩ := hv.observation hi
  have hut : u = t := Option.some.inj (hu.symm.trans hterm)
  subst u
  obtain ⟨ws, hws, hfw⟩ := ht.facts_scoped hf
  obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw (fun x hx => (hvs x hx).subst hA ht hws hfw) hsub
  have hs' := Pred.sorted_bind hs (valEnv σ).values (fun _ h => Ty.hasSort_bind h (valEnv σ))
    (fun h => Ty.ordinary_bind h (valEnv σ) (ht.core (Φ := [])).typeImages) ht.values ht.references
  rw [show substTyValues σ (.refined a p) =
    (Ty.refined (substTyValues σ a) (predBind (upValues (valEnv σ).values) p)).norm from by
      simp only [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem]]
  apply HasTypeVQ.V_Normal
  refine .V_Refine hv' (Ty.hasSort_bind hi (valEnv σ)) (hobs hterm hus) hs' (Pred.wf_of_sorted hs') ?_
    (hda.bind_values ht.declaration) (hdp.bind_values ht.declaration) j s
  obtain ⟨u, hu', _⟩ := Term.hasSort_bind hus _ ht.values ht.references
  have hsuccess : termBind? (valEnv σ).values t = some (termBind (valEnv σ).values t) := by
    simp only [termBind, hu', Option.getD_some]
  rw [← predBind_open_of_some _ p t _ hsuccess]
  exact ht.core.entails_closedWith (VClaims.substV_facts (vs := vs) hfw) le he

end Benitoite.Release.Refinement
