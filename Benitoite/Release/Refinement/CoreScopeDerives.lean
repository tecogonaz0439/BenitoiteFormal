import Benitoite.Release.Refinement.TypingStore
import Benitoite.Release.Refinement.TypingShiftConditions

/-! # 条件の前提 `Ctx.Derives` の補題

条件の前提 `Ctx.Derives`（正当化した主張の列を存在で持つ導出）を、仮定から作る補題、事実の列を広げる補題、
継続を隠した文脈へ移す補題、引数の束縛の下へ移す補題を置く。主張の列の正当化は、値のずらしと条件の弱めで移す。
-/

namespace Benitoite.Release.Refinement

theorem Ctx.Derives.hyp {P B store Q C Δ Ξ p} (h : p ∈ Δ.facts ++ Ξ) : Ctx.Derives P B store Q C Δ Ξ p :=
  Ctx.Derives.of_entails (.hyp h)

/-- 要素ごとに部分型を移せれば、同じ主張の列の部分型の条件が移る。 -/
theorem VClaims.SubOk.mono {P : Program} {Γ Γ' : Ctx} {Φ Φ' : List Pred}
    (hf : ∀ (x : VClaim) (rest : List VClaim), Ty.LeQ P P.logic (Ctx.scope P Γ rest) Γ Φ x.d x.c →
      Ty.LeQ P P.logic (Ctx.scope P Γ' rest) Γ' Φ' x.d x.c) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P Γ' Φ' vs
  | [], _ => .nil
  | _ :: _, .cons hl hr => .cons (hf _ _ hl) (VClaims.SubOk.mono hf hr)

/-- 条件を弱める（`Ty.LeQ.weaken_conditions` と同じ形を、主張の列の範囲で行う）。 -/
theorem VClaims.SubOk.weaken {P : Program} {Δ : Ctx} {Ξ Ξ' : List Pred}
    (hm : ∀ q ∈ Δ.facts ++ Ξ, q ∈ Δ.facts ++ Ξ') {vs : List VClaim} (h : VClaims.SubOk P Δ Ξ vs) :
    VClaims.SubOk P Δ Ξ' vs := by
  refine VClaims.SubOk.mono (fun x rest hl => ?_) h
  have ht := Transport.id Δ Ξ
  have hh := hl.rawBind (renEnv id) (Δ := Δ) (Ψ := Ξ')
    ⟨ht.values, ht.references, ht.typeImages, by
      intro p hp
      simp only [renEnv_values, id_eq, predBind_id]
      exact .hyp (hm p hp), ht.allSigs⟩ (B := Ctx.scope P Δ rest)
    (by rw [ResultScope.rawBind_renEnv_id]; exact ScopeLe.refl _)
  simpa only [Ty.rawBind_id] using hh

/-- 観測の像の型付けの条件を、それらを導ける条件の列へ置き換える。 -/
theorem ObsTyped.weaken_conditions {P B C Γ Φ t a Ξ} (h : ObsTyped P B C Γ Φ t a)
    (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) : ObsTyped P B C Γ Ξ t a := by
  have hh := h.shift_values (k := 0) (c := 0) hA
    ⟨rfl, by intro i a hi _; simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hi⟩
    (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact hf p hp)
  simpa only [shiftIndex_zero, id_eq, termBind_id, Ty.shiftV_zero] using hh

/-- 観測の像の型付けを、継続を隠した文脈へ移す。 -/
theorem ObsTyped.hide_context {P B C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a)
    (hA : Builtins.ValueAssumptions P B) : ObsTyped P B C (hideConts Γ) Φ t a := by
  have hm : ShiftMap 0 0 Γ (hideConts Γ) := by
    constructor
    · simp [hideConts]
    · intro i a hi ho
      simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hideConts_lookup.mpr ⟨hi,ho⟩
  have hh := h.shift_values hA hm (Ξ := Φ) (fun p hp => by
    rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
  simpa only [shiftIndex_zero, id_eq, termBind_id, Ty.shiftV_zero] using hh

theorem Ctx.Derives.weaken {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) {Ξ'}
    (hm : ∀ q ∈ Δ.facts ++ Ξ, q ∈ Δ.facts ++ Ξ') : Ctx.Derives P B store Q C Δ Ξ' p := by
  obtain ⟨vs, ⟨hvs, hdc⟩, he⟩ := h
  exact ⟨vs, ⟨fun x hx => (hvs x hx).weaken_conditions hA
      (fun q hq => .hyp (hm q (List.mem_append_right _ hq))), hdc.weaken hm⟩, he.weaken hm⟩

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
    have hh := Ctx.var_mem_claimsFrom (k := 0) (hideConts_lookup.mpr ⟨hi, Ty.ordinary_of_closedObs hcl.1⟩)
    simp only [Nat.zero_add] at hh
    simp only [Nat.zero_add, Ctx.claims]
    exact hh

theorem Entails.hideConts_scope {L A Γ Φ p} (h : Entails L A Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails L A (Refinement.hideConts Γ).sortTable ((Refinement.hideConts Γ).facts ++ Φ) p := by
  apply (h.refine (Ctx.sortTable_refines fun i a s hi hs =>
    ⟨a, hideConts_lookup.mpr ⟨hi, hs.ordinary⟩, hs⟩)).weaken
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (Ctx.mem_facts_hide.mpr hq)
  · exact List.mem_append_right _ hq

/-- 継続を隠した文脈へ移す。 -/
theorem VClaims.SubOk.hideConts {P : Program} {Δ : Ctx} {Ξ : List Pred} {vs : List VClaim}
    (h : VClaims.SubOk P Δ Ξ vs) : VClaims.SubOk P (Refinement.hideConts Δ) Ξ vs := by
  refine VClaims.SubOk.mono (fun x rest hl => ?_) h
  have hm : ShiftMap 0 0 Δ (Refinement.hideConts Δ) := by
    constructor
    · simp [Refinement.hideConts]
    · intro i a hi ho
      simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hideConts_lookup.mpr ⟨hi,ho⟩
  have ht := hm.transport (Ξ := Ξ) (fun p hp => by
    rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
  rw [shiftIndex_zero] at ht
  have hh := hl.rawBind (renEnv id) ht (B := Ctx.scope P (Refinement.hideConts Δ) rest)
    (by rw [ResultScope.rawBind_renEnv_id]; exact Ctx.scope_hide_le rest)
  simpa only [Ty.rawBind_id] using hh

theorem Ctx.Derives.hideConts {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) (store' : StoreTy)
    (hpres : store.PreservesNormals store') :
    Ctx.Derives P B store' Q C (hideConts Δ) Ξ p := by
  obtain ⟨vs, ⟨hvs, hdc⟩, he⟩ := h
  exact ⟨vs, ⟨fun x hx => (hvs x hx).hide_context hA, hdc.hideConts⟩,
    he.hideConts_scope.mono_scopeLe (Ctx.scope_hide_le vs)⟩

theorem Ctx.Derives.under_params {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) (ps : List Ty) :
    Ctx.Derives P B store Q C (bindParams Δ ps) (liftMany ps.length Ξ) (p.shiftV ps.length 0) := by
  obtain ⟨vs, ⟨hvs, hdc⟩, he⟩ := h
  have hm := ShiftMap.outer Δ ps
  have hf : ∀ q ∈ Ξ, Entails [] .empty (bindParams Δ ps).sortTable
      ((bindParams Δ ps).facts ++ liftMany ps.length Ξ) (q.shiftV ps.length 0) :=
    fun q hq => .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩))
  refine ⟨vs.map (VClaim.shiftV ps.length 0),
    ⟨fun x hx => ?_, hdc.shiftV hm (hm.transport hf)⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ObsTyped.shift_values (hvs y hy) hA hm hf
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
