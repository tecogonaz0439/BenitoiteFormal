import Benitoite.Release.Refinement.SubstTypingImages

/-! # 条件の前提 `Ctx.Derives` を束縛の下へ移す

値の代入の条件（`Ctx.Derives`）を、型の変数のずらしの下と、外側に値の束縛を足した文脈へ移す補題を置く。
ハンドラの節と失敗の節の条件の像は、これらで範囲を持つ導出のまま作る。
-/

namespace Benitoite.Release.Refinement

/-- 型の変数のずらしの下へ移す。主張の列は型をずらして運ぶ。 -/
theorem Ctx.Derives.shift_types {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.TypeAssumptions P B) {C' Δ' k c}
    (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length = C.length + k)
    (hm : TypeCtxMap k c Δ Δ') {store' : StoreTy} {Q' : NoFailCtx} :
    Ctx.Derives P B store' Q' C' Δ' Ξ p := by
  obtain ⟨vs, ⟨hvs, hdc⟩, he⟩ := h
  refine ⟨vs.map (VClaim.shiftTypes k c), ⟨fun x hx => ?_, hdc.shiftTypes hm⟩, hm.entails_scope he⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ObsTyped.shift_types (hvs y hy) hA hC hn hm

/-- 値の番号のずらしの写像の行き先へ移す（`Ctx.Derives.under_params` を一般の写像で行う）。 -/
theorem Ctx.Derives.shift_map {P B store Q C Δ Δ' Ξ Ξ' p k c} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k c Δ Δ')
    (hf : ∀ q ∈ Ξ, Entails [] .empty Δ'.sortTable (Δ'.facts ++ Ξ') (q.shiftV k c))
    {store' : StoreTy} {Q' : NoFailCtx} :
    Ctx.Derives P B store' Q' C Δ' Ξ' (p.shiftV k c) := by
  obtain ⟨vs, ⟨hvs, hdc⟩, he⟩ := h
  refine ⟨vs.map (VClaim.shiftV k c), ⟨fun x hx => ?_, hdc.shiftV hm (hm.transport hf)⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ObsTyped.shift_values (hvs y hy) hA hm hf
  · have he' := ((hm.transport hf).entails_closed he).mono_scopeLe (Ctx.scope_shift_le hm vs)
    simpa only [renEnv_values, Pred.shiftV] using he'

/-- 外側に一つの束縛（値か空き）を足した文脈へ移す。 -/
theorem Ctx.Derives.extend_option {P B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    (hA : Builtins.ValueAssumptions P B) (x : Option Ty) :
    Ctx.Derives P B store Q C (Δ.extendOption x) (liftMany 1 Ξ) (p.shiftV 1 0) :=
  h.shift_map hA (ShiftMap.outerOption Δ x)
    (fun q hq => .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)))

/-- 条件の像の導出を、外側に一つの束縛を足した文脈と一つ持ち上げた代入へ移す。 -/
theorem Ctx.Derives.lift_images {P B store Q C Δ Ξ} {Φ : List Pred} {σ : Nat → Val} (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) (x : Option Ty) :
    ∀ p ∈ Φ.map Pred.lift,
      Ctx.Derives P B store Q C (Δ.extendOption x) (Ξ.map Pred.lift) (predBind (valEnv (upSubst 1 σ)).values p) := by
  intro p hp
  rw [show Φ.map Pred.lift = liftMany 1 Φ from rfl, liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [predBind_upSubst_shift]
  exact (hf q hq).extend_option hA x

theorem Ctx.Derives.lift_images_none {P B store Q C Δ Ξ} {Φ : List Pred} {σ : Nat → Val}
    (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
    ∀ p ∈ Φ.map Pred.lift,
      Ctx.Derives P B store Q C Δ.extendNone (Ξ.map Pred.lift) (predBind (valEnv (upSubst 1 σ)).values p) :=
  Ctx.Derives.lift_images hA hf none

theorem Ctx.Derives.lift_images_some {P B store Q C Δ Ξ} {Φ : List Pred} {σ : Nat → Val}
    (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) (a : Ty) :
    ∀ p ∈ Φ.map Pred.lift,
      Ctx.Derives P B store Q C (Δ.extend a) (Ξ.map Pred.lift) (predBind (valEnv (upSubst 1 σ)).values p) :=
  Ctx.Derives.lift_images hA hf (some a)

/-- 外側に値の束縛の列を足した文脈へ移す。 -/
theorem Ctx.Derives.extendMany {P B store Q C} (hA : Builtins.ValueAssumptions P B) :
    ∀ (ps : List Ty) {Δ Ξ p}, Ctx.Derives P B store Q C Δ Ξ p →
      Ctx.Derives P B store Q C (Δ.extendMany ps) (liftMany ps.length Ξ) (p.shiftV ps.length 0)
  | [], _, _, p, h => by
    show Ctx.Derives _ _ _ _ _ _ (liftMany 0 _) (p.shiftV 0 0)
    rw [Pred.shiftV_zero]; exact h
  | a :: as, _, _, _, h => by
    have h1 := Ctx.Derives.extendMany hA as (h.extend_option hA (some a))
    rw [liftMany_add, Pred.shiftV_add, Nat.add_comm 1] at h1
    exact h1

/-- ハンドラの節の条件の像を、範囲を持つ導出で作る。 -/
theorem SubstOk.handler_conditions {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (_h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (_hw : Ψ.WF) (sg : OpSig) (_hs : sg.WF) (t : Ty) (e : Eff)
    (hf : ∀ p∈Φ,Ctx.Derives P B Ψ Q C Δ Ξ (predBind (valEnv ν).values p)) :
    ∀ p∈liftMany (sg.params.length+1) Φ,
      Ctx.Derives P B (hideBuilders Ψ) Q (sg.tparams++C) (sg.context Δ (substTyValues ν t) (substEffValues ν e))
        (liftMany (sg.params.length+1) Ξ)
        (predBind (valEnv (upSubst (sg.params.length+1) (fun i => (ν i).shiftEAt sg.tparams.length 0))).values p) := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [predBind_upSubst_shift]
  have h1 := (hf q hq).shift_types hA.toTypeAssumptions (C' := sg.tparams ++ C)
    (by simpa only [List.nil_append, List.length_nil] using TypeParamRenaming.insert [] sg.tparams C)
    (by simp [Nat.add_comm]) (TypeCtxMap.shiftEAt Δ sg.tparams.length 0)
    (store' := hideBuilders Ψ) (Q' := Q)
  have h2 := (Ctx.Derives.extendMany hA.toValueAssumptions sg.params h1).extend_option
    hA.toValueAssumptions (some (sg.continuation (substTyValues ν t) (substEffValues ν e)))
  rw [liftMany_add, Pred.shiftV_add] at h2
  simpa only [OpSig.context, Ctx.shiftE, Ctx.extendOption, valEnv, Val.toTerm_shiftEAt] using h2

/-- 失敗の節の条件の像を、範囲を持つ導出で作る。 -/
theorem SubstOk.failure_conditions {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (_h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (_hw : Ψ.WF) (E : Ty)
    (hf : ∀ p∈Φ,Ctx.Derives P B Ψ Q C Δ Ξ (predBind (valEnv ν).values p)) :
    ∀ p∈liftMany 2 Φ,
      Ctx.Derives P B (hideBuilders Ψ) Q (TypeCtx.valueParam::C) (failureContext Δ (substTyValues ν E))
        (liftMany 2 Ξ) (predBind (valEnv (upSubst 2 (fun i => (ν i).shiftEAt 1 0))).values p) := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [predBind_upSubst_shift]
  have h1 := (hf q hq).shift_types hA.toTypeAssumptions (C' := TypeCtx.valueParam :: C)
    (by simpa only [List.nil_append, List.length_nil, List.singleton_append, List.length_singleton] using
      TypeParamRenaming.insert [] [TypeCtx.valueParam] C)
    (by simp) (TypeCtxMap.shiftEAt Δ 1 0)
    (store' := hideBuilders Ψ) (Q' := Q)
  have h2 := (h1.extend_option hA.toValueAssumptions (some (shiftTypes 1 0 (substTyValues ν E)))).extend_option
    hA.toValueAssumptions none
  rw [liftMany_add, Pred.shiftV_add] at h2
  simpa only [failureContext, Ctx.shiftE, Ctx.extendOption, valEnv, Val.toTerm_shiftEAt] using h2

end Benitoite.Release.Refinement
