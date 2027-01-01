import Benitoite.Release.Refinement.TypedFacts
import Benitoite.Release.Refinement.CoreScopeCollect

/-! # 値の型の事実を、正当化した主張の列を足した範囲で導く

`HasTypeVQ.assume` は、値の型の事実を空の範囲で導く（部分型と篩の枝で範囲を外す）。ここでは、同じ事実を
`Ctx.Derives`（正当化した主張の列を足した範囲の導出）で導く。部分型の枝では、部分型の導出が返す自己の主張の型の列
`cs` を、値の項に具体化した主張として積む。
-/

namespace Benitoite.Release.Refinement

private theorem shift_open_env {ν : ObservationEnv} (hs : ∀ j, ν (j+1) = some (.var j)) :
    (fun i => (some (Term.var (shiftIndex 1 0 i))).bind (termBind? ν)) = fun i => some (Term.var i) := by
  funext i
  simp [shiftIndex, termBind?, hs]

/-- 一つ上げた型の番号 0 を開くと、元の型に戻る。 -/
theorem Ty.rawBind_open_shiftV {ν : ObservationEnv} (hs : ∀ j, ν (j+1) = some (.var j)) (Y : Ty) :
    (Y.shiftV 1 0).rawBind ⟨Ty.tvar, [], [], ν⟩ = Y := by
  rw [Ty.shiftV_eq_renameTy, renameTy, renEnv, ← Ty.rawSubstV_eq_rawBind, ← Ty.rawSubstV_eq_rawBind,
    Ty.rawSubstV_comp, shift_open_env hs, Ty.rawSubstV_id]

/-- 一つ上げた項の番号 0 を開くと、元の項に戻る。 -/
theorem termBind_open_shift {ν : ObservationEnv} (hs : ∀ j, ν (j+1) = some (.var j)) (t : Term) :
    termBind ν (termBind (fun i => some (.var (shiftIndex 1 0 i))) t) = t := by
  rw [termBind_comp, shift_open_env hs, termBind_id]

/-- 自己の変数を束縛した範囲を、自己を項 `t` に開いた範囲は、自己の主張を積んだ列の範囲に含まれる。 -/
theorem Ctx.scope_extend_withSelf_bind_le {P : Program} {Γ : Ctx} {vs W : List VClaim} {a : Ty} {cs : List Ty}
    {ν : ObservationEnv} {t : Term} (h0 : (ν 0).getD (.integer 0) = t) (hs : ∀ j, ν (j+1) = some (.var j))
    (hself : ∀ c ∈ a :: cs, c.claimable = true → (t, c) ∈ VClaim.claims W) (hvs : ∀ x ∈ vs, x ∈ W) :
    ScopeLe ((((Ctx.scope P Γ vs).extend a).withSelf cs).closedPart.bind ν) (Ctx.scope P Γ W).closedPart := by
  refine ⟨fun f hf => hf, ?_, ?_⟩
  · intro fs m hm
    simp [ResultScope.bind, ResultScope.closedPart, ResultScope.withSelf, ResultScope.extend, ResultScope.shiftV,
      Ctx.scope, ResultScope.withClaims] at hm
  · intro y hy
    simp only [ResultScope.bind, ResultScope.closedPart, ResultScope.withSelf, ResultScope.extend,
      ResultScope.shiftV, Ctx.scope, ResultScope.withClaims, List.mem_map, List.mem_filter, List.mem_append,
      List.mem_cons] at hy ⊢
    obtain ⟨⟨t', ty'⟩, ⟨hmem, hcl⟩, rfl⟩ := hy
    rcases hmem with ⟨c, hc, hce⟩ | hmem
    · simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, rfl⟩ := hce
      rw [Ty.claimable_shiftV] at hcl
      simp only [termBind_var, h0, Ty.rawBind_open_shiftV hs]
      exact ⟨.inl (hself c (.tail _ hc) hcl), hcl⟩
    · rcases hmem with hce | ⟨⟨t'', ty''⟩, hmem, hce⟩
      · simp only [Prod.mk.injEq] at hce
        obtain ⟨rfl, rfl⟩ := hce
        rw [Ty.claimable_shiftV] at hcl
        simp only [termBind_var, h0, Ty.rawBind_open_shiftV hs]
        exact ⟨.inl (hself a (.head _) hcl), hcl⟩
      · simp only [Prod.mk.injEq] at hce
        obtain ⟨rfl, rfl⟩ := hce
        rw [Ty.claimable_shiftV] at hcl
        simp only [termBind_open_shift hs, Ty.rawBind_open_shiftV hs]
        refine ⟨?_, hcl⟩
        rcases hmem with hmem | hmem
        · left
          simp only [VClaim.claims, List.mem_map] at hmem ⊢
          obtain ⟨x, hx, hxe⟩ := hmem
          exact ⟨x, hvs x hx, hxe⟩
        · exact .inr hmem

/-- 列の前に足す要素を、後ろの列の範囲で正当化すれば、部分型の条件が保たれる。 -/
theorem VClaims.SubOk.prepend {P : Program} {Γ : Ctx} {Φ : List Pred} {ys : List VClaim}
    (hy : VClaims.SubOk P Γ Φ ys) :
    ∀ {xs : List VClaim}, (∀ x ∈ xs, Ty.LeQ P [] (Ctx.scope P Γ ys) Γ Φ x.d x.c) → VClaims.SubOk P Γ Φ (xs ++ ys)
  | [], _ => hy
  | _ :: _, h =>
    .cons ((h _ (.head _)).mono_scope (Ctx.scope_mono_claims fun _ hz => List.mem_append_right _ hz))
      (VClaims.SubOk.prepend hy fun y hy' => h y (.tail _ hy'))

/-- 自己の主張の列（値 `v` の項 `t` を、型 `a` と部分型の上の型 `cs` で主張する）。 -/
def VClaim.selfClaims (v : Val) (t : Term) (a : Ty) (cs : List Ty) : List VClaim :=
  ⟨v, t, a, a⟩ :: cs.map (fun c => ⟨v, t, a, c⟩)

/-- 値の型の事実を、正当化した主張の列を足した範囲で導く。 -/
theorem HasTypeVQ.assume_derives {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) :
    ∀ p ∈ a.assume, Ctx.Derives P B store Q C Γ Φ (p.open (v.toTerm?.getD (.integer 0))) := by
  match h with
  | .V_Sub (a := a₀) (vs := vs) hv hl _ _ _ hvs hsub htv =>
    intro p hp
    obtain ⟨cs, hcs, hq⟩ := hl.assume
    obtain ⟨ws, hws, hwe⟩ := Ctx.Derives.collect (f := fun r => r.open (v.toTerm?.getD (.integer 0)))
      (fun r hr => hv.assume_derives r hr)
    let selfs : List VClaim := match v.toTerm? with
      | some t => VClaim.selfClaims v t a₀ cs
      | none => []
    have hsubvw : VClaims.SubOk P Γ Φ (vs ++ ws) := hws.2.1.append hsub
    have hjust : VClaims.Justified P B store Q C Γ Φ (selfs ++ (vs ++ ws)) := by
      refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [selfs] at hx
          split at hx
          · simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩ <;> exact hv
          · cases hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hvs x hx
          · exact hws.1 x hx
      · refine hsubvw.prepend fun x hx => ?_
        simp only [selfs] at hx
        split at hx
        · simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, hc, rfl⟩
          · exact .refl
          · exact (hcs c hc).mono_scope (Ctx.scope_mono_claims fun _ hz => List.mem_append_left _ hz)
        · cases hx
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [selfs] at hx
          split at hx
          · rename_i t ht
            simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩ <;> exact ht
          · cases hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact htv x hx
          · exact hws.2.2 x hx
    have hself : ∀ c ∈ a₀ :: cs, c.claimable = true →
        (v.toTerm?.getD (.integer 0), c) ∈ VClaim.claims (selfs ++ (vs ++ ws)) := by
      intro c hc hcl
      have hsort : ∃ s, a₀.sort? = some s := by
        simp only [Ty.claimable, Bool.and_eq_true, Option.isSome_iff_exists] at hcl
        obtain ⟨s, hs⟩ := hcl.2
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨s, hs⟩
        · exact ⟨s, (hcs c hc).sort_source hs⟩
      obtain ⟨s, hs⟩ := hsort
      obtain ⟨t, ht, _⟩ := hv.observation (sort := s) hs
      simp only [selfs, ht, Option.getD_some, VClaim.claims, List.map_append, List.mem_append]
      left
      simp only [VClaim.selfClaims, List.map_cons, List.map_map, List.mem_cons, List.mem_map, Function.comp_def]
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl rfl
      · exact .inr ⟨c, hc, rfl⟩
    refine ⟨selfs ++ (vs ++ ws), hjust, ?_⟩
    let ν : ObservationEnv := fun i => match i with
      | 0 => some (v.toTerm?.getD (.integer 0)) | j+1 => some (.var j)
    have hb := (hq p hp).bindSorted ν (hv.openSorted (ν := ν) (fun t ht => by simp [ν, ht]) (fun _ => rfl))
    have hb' := hb.mono_scopeLe (Ctx.scope_extend_withSelf_bind_le (P := P) (Γ := Γ) (vs := vs) (ν := ν)
      rfl (fun _ => rfl) hself
      (fun x hx => List.mem_append_right _ (List.mem_append_left _ hx)))
    apply hb'.cut
    intro q hq'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
    rcases List.mem_append.mp hr with hr | hr
    · exact (hwe r hr).mono_scopeLe
        (Ctx.scope_mono_claims fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz)).closedPart
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      change Entails [] _ _ _ (s.lift.open _)
      rw [Pred.open_lift]
      exact .hyp hs
  | .V_Refine hv hsort ht _ _ he _ _ hvs hsub htv =>
    intro p hp
    rw [Ty.assume_refined hsort.ordinary] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hv.assume_derives p hp
    · simp only [ht, Option.getD_some]
      refine ⟨_, ⟨hvs, hsub, htv⟩, Entails.conjuncts he _ ?_⟩
      rw [Pred.open, Pred.conjuncts_bind]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | .V_Normal hv =>
    simpa only [Ty.assume_norm] using hv.assume_derives
  | h => exact fun p hp => Ctx.Derives.of_entails (h.assume p hp)

/-- 値の型の事実を、値の項が無い場合を含めて（`Pred.openOptional`）、正当化した主張の列を足した範囲で導く。 -/
theorem HasTypeVQ.assume_optional_derives {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) :
    ∀ p ∈ a.assume, Ctx.Derives P B store Q C Γ Φ (p.openOptional v.toTerm?) := by
  match h with
  | .V_Sub (a := a₀) (vs := vs) hv hl _ _ _ hvs hsub htv =>
    intro p hp
    obtain ⟨cs, hcs, hq⟩ := hl.assume
    obtain ⟨ws, hws, hwe⟩ := Ctx.Derives.collect (f := fun r => r.openOptional v.toTerm?)
      (fun r hr => hv.assume_optional_derives r hr)
    let selfs : List VClaim := match v.toTerm? with
      | some t => VClaim.selfClaims v t a₀ cs
      | none => []
    have hsubvw : VClaims.SubOk P Γ Φ (vs ++ ws) := hws.2.1.append hsub
    have hjust : VClaims.Justified P B store Q C Γ Φ (selfs ++ (vs ++ ws)) := by
      refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [selfs] at hx
          split at hx
          · simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩ <;> exact hv
          · cases hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hvs x hx
          · exact hws.1 x hx
      · refine hsubvw.prepend fun x hx => ?_
        simp only [selfs] at hx
        split at hx
        · simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨c, hc, rfl⟩
          · exact .refl
          · exact (hcs c hc).mono_scope (Ctx.scope_mono_claims fun _ hz => List.mem_append_left _ hz)
        · cases hx
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [selfs] at hx
          split at hx
          · rename_i t ht
            simp only [VClaim.selfClaims, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨c, _, rfl⟩ <;> exact ht
          · cases hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact htv x hx
          · exact hws.2.2 x hx
    have hself : ∀ c ∈ a₀ :: cs, c.claimable = true →
        (v.toTerm?.getD (.integer 0), c) ∈ VClaim.claims (selfs ++ (vs ++ ws)) := by
      intro c hc hcl
      have hsort : ∃ s, a₀.sort? = some s := by
        simp only [Ty.claimable, Bool.and_eq_true, Option.isSome_iff_exists] at hcl
        obtain ⟨s, hs⟩ := hcl.2
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨s, hs⟩
        · exact ⟨s, (hcs c hc).sort_source hs⟩
      obtain ⟨s, hs⟩ := hsort
      obtain ⟨t, ht, _⟩ := hv.observation (sort := s) hs
      simp only [selfs, ht, Option.getD_some, VClaim.claims, List.map_append, List.mem_append]
      left
      simp only [VClaim.selfClaims, List.map_cons, List.map_map, List.mem_cons, List.mem_map, Function.comp_def]
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl rfl
      · exact .inr ⟨c, hc, rfl⟩
    refine ⟨selfs ++ (vs ++ ws), hjust, ?_⟩
    let ν : ObservationEnv := fun i => match i with
      | 0 => v.toTerm? | j+1 => some (.var j)
    have hb := (hq p hp).bindSorted ν (hv.openSorted (ν := ν) (fun t ht => ht) (fun _ => rfl))
    have hb' := hb.mono_scopeLe (Ctx.scope_extend_withSelf_bind_le (P := P) (Γ := Γ) (vs := vs) (ν := ν)
      rfl (fun _ => rfl) hself
      (fun x hx => List.mem_append_right _ (List.mem_append_left _ hx)))
    apply hb'.cut
    intro q hq'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
    rcases List.mem_append.mp hr with hr | hr
    · exact (hwe r hr).mono_scopeLe
        (Ctx.scope_mono_claims fun _ hz => List.mem_append_right _ (List.mem_append_right _ hz)).closedPart
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      change Entails [] _ _ _ (s.lift.openOptional _)
      simp only [Pred.openOptional, Pred.lift, predBind_comp]
      change Entails [] _ _ _ (predBind (fun i => some (.var i)) s)
      rw [predBind_id]
      exact .hyp hs
  | .V_Refine hv hsort ht _ _ he _ _ hvs hsub htv =>
    intro p hp
    rw [Ty.assume_refined hsort.ordinary] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hv.assume_optional_derives p hp
    · simp only [ht, Pred.openOptional_some]
      refine ⟨_, ⟨hvs, hsub, htv⟩, Entails.conjuncts he _ ?_⟩
      rw [Pred.open, Pred.conjuncts_bind]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | .V_Normal hv =>
    simpa only [Ty.assume_norm] using hv.assume_optional_derives
  | h => exact fun p hp => Ctx.Derives.of_entails (h.assume_optional p hp)

end Benitoite.Release.Refinement
