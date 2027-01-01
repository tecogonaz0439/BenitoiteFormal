import Benitoite.Release.Refinement.TypingStore
import Benitoite.Release.Refinement.TypingShiftConditions

/-! # 条件の前提 `Ctx.Derives` の補題

条件の前提 `Ctx.Derives`（正当化した主張の列を存在で持つ導出）を、仮定から作る補題、事実の列を広げる補題、
継続を隠した文脈へ移す補題、引数の束縛の下へ移す補題を置く。主張の列の正当化は、値のずらしと条件の弱めで移す。
-/

namespace Benitoite.Release.Refinement

theorem Ctx.Derives.hyp {P B store Q C Δ Ξ p} (h : p ∈ Δ.facts ++ Ξ) : Ctx.Derives P B store Q C Δ Ξ p :=
  Ctx.Derives.of_entails (.hyp h)

theorem Ctx.Derives.weaken {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) {Ξ'}
    (hm : ∀ q ∈ Δ.facts ++ Ξ, q ∈ Δ.facts ++ Ξ') : Ctx.Derives P B store Q C Δ Ξ' p := by
  obtain ⟨vs, ⟨hvs, hdc, htv⟩, he⟩ := h
  exact ⟨vs, ⟨fun x hx => (hvs x hx).weaken_conditions hA hstore
      (fun q hq => .hyp (hm q (List.mem_append_right _ hq))), hdc, htv⟩, he.weaken hm⟩

theorem Ctx.scope_hide_le {P : Program} {Γ : Ctx} (vs : List VClaim) :
    ScopeLe (Ctx.scope P Γ vs).closedPart (Ctx.scope P (hideConts Γ) vs).closedPart := by
  refine ⟨fun f hf => hf, fun fs m h => (by cases h), ?_⟩
  intro ⟨t, a⟩ hx
  simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, List.mem_append] at hx ⊢
  obtain ⟨hmem, hcl⟩ := hx
  refine ⟨?_, hcl⟩
  rcases hmem with h | h
  · exact .inl h
  · right
    obtain ⟨i, rfl, hi⟩ := Ctx.claimsFrom_mem h
    simp only [Ty.claimable, Bool.and_eq_true] at hcl
    have hh := Ctx.mem_claimsFrom (k := 0) (hideConts_lookup.mpr ⟨hi, Ty.ordinary_of_closedObs hcl.1⟩)
    simp only [Nat.zero_add] at hh
    simp only [Nat.zero_add, Ctx.claims]
    exact hh

theorem Entails.hideConts_scope {A Γ Φ p} (h : Entails [] A Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails [] A (Refinement.hideConts Γ).sortTable ((Refinement.hideConts Γ).facts ++ Φ) p := by
  apply (h.refine (Ctx.sortTable_refines fun i a s hi hs =>
    ⟨a, hideConts_lookup.mpr ⟨hi, hs.ordinary⟩, hs⟩)).weaken
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (Ctx.mem_facts_hide.mpr hq)
  · exact List.mem_append_right _ hq

theorem Ctx.Derives.hideConts {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) (store' : StoreTy)
    (hpres : store.PreservesNormals store') :
    Ctx.Derives P B store' Q C (hideConts Δ) Ξ p := by
  obtain ⟨vs, ⟨hvs, hdc, htv⟩, he⟩ := h
  exact ⟨vs, ⟨fun x hx => (hvs x hx).hide_context hA hstore store' hpres, hdc, htv⟩,
    he.hideConts_scope.mono_scopeLe (Ctx.scope_hide_le vs)⟩

theorem Ctx.Derives.under_params {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) (ps : List Ty) :
    Ctx.Derives P B store Q C (bindParams Δ ps) (liftMany ps.length Ξ) (p.shiftV ps.length 0) := by
  obtain ⟨vs, ⟨hvs, hdc, htv⟩, he⟩ := h
  have hm := ShiftMap.outer Δ ps
  have hf : ∀ q ∈ Ξ, Entails [] .empty (bindParams Δ ps).sortTable
      ((bindParams Δ ps).facts ++ liftMany ps.length Ξ) (q.shiftV ps.length 0) :=
    fun q hq => .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩))
  refine ⟨vs.map (VClaim.shiftV ps.length 0),
    ⟨fun x hx => ?_, VClaim.shiftV_norm hdc, VClaim.shiftV_toTerm htv⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact HasTypeVQ.shift_values (hvs y hy) hA hstore (StoreTy.PreservesNormals.refl _) hm hf
  · have he' := ((hm.transport hf).entails_closed he).mono_scopeLe (Ctx.scope_shift_le hm vs)
    simpa only [renEnv_values, Pred.shiftV] using he'

theorem Ctx.Derives.extend_conditions {P B store Q C} {Γ : Ctx} {Φ Ξ added added' : List Pred} {f : Pred → Pred}
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ (f p)) (he : added.map f = added') :
    ∀ p ∈ added ++ Φ, Ctx.Derives P B store Q C Γ (added' ++ Ξ) (f p) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact .hyp (List.mem_append_right _ (List.mem_append_left _ (he ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)))
  · exact (hf p hp).weaken hA hstore (by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_right _ hq))

end Benitoite.Release.Refinement
