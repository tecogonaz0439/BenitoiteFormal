import Benitoite.Release.Refinement.SubstTypingLiftDerives
import Benitoite.Release.Refinement.SubstTypingImagesScoped
import Benitoite.Release.Refinement.ObsTypingSubst

/-! # 条件を範囲を持つ導出で弱めるときの補題

型付けの判断の条件 `Φ` を、文脈・項・型を変えずに、`Ctx.Derives` で導ける条件の列 `Ξ` へ置き換える。
ここでは、その帰納法の各枝で使う補題を置く。束縛の下へ条件の導出を移す補題と、正当化した主張の列を
行き先の条件へ移す補題である。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 条件の導出は、格納の型と失敗の文脈によらない。 -/
theorem Ctx.Derives.restore {B store Q C Δ Ξ p} (h : Ctx.Derives P B store Q C Δ Ξ p)
    {store' : StoreTy} {Q' : NoFailCtx} : Ctx.Derives P B store' Q' C Δ Ξ p := h

/-- 条件の導出の列を、継続を隠した文脈へ移す。 -/
theorem Ctx.Derives.all_hide {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.ValueAssumptions P B)
    (hstore : StoreTy.WF store) (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p)
    {store' : StoreTy} {Q' : NoFailCtx} :
    ∀ p ∈ Φ, Ctx.Derives P B store' Q' C (Refinement.hideConts Γ) Ξ p :=
  fun p hp => ((hf p hp).hideConts hA hstore store (StoreTy.PreservesNormals.refl _)).restore

/-- 条件の導出の列を、外側に値の束縛の列を足した文脈へ移す。 -/
theorem Ctx.Derives.all_params {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.ValueAssumptions P B)
    (hstore : StoreTy.WF store) (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) (ps : List Ty)
    {store' : StoreTy} {Q' : NoFailCtx} :
    ∀ p ∈ liftMany ps.length Φ, Ctx.Derives P B store' Q' C (bindParams Γ ps) (liftMany ps.length Ξ) p := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ((hf q hq).under_params hA hstore ps).restore

/-- 条件の導出の列を、外側に一つの束縛（値か空き）を足した文脈へ移す。 -/
theorem Ctx.Derives.all_lift {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) (x : Option Ty)
    {store' : StoreTy} {Q' : NoFailCtx} :
    ∀ p ∈ Φ.map Pred.lift, Ctx.Derives P B store' Q' C (Γ.extendOption x) (Ξ.map Pred.lift) p := by
  intro p hp
  rw [show Φ.map Pred.lift = liftMany 1 Φ from rfl, liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ((hf q hq).extend_option hA x).restore

/-- 条件の導出の列の前に、同じ条件を両側に足す。 -/
theorem Ctx.Derives.all_added {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.ValueAssumptions P B)
    (hstore : StoreTy.WF store) (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) (added : List Pred) :
    ∀ p ∈ added ++ Φ, Ctx.Derives P B store Q C Γ (added ++ Ξ) p :=
  Ctx.Derives.extend_conditions (f := id) hA hstore hf (List.map_id added)

/-- 条件の導出の列を、ハンドラの節の文脈へ移す。 -/
theorem Ctx.Derives.all_clause {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.SubstitutionAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) (sg : OpSig) (t : Ty) (e : Eff)
    {store' : StoreTy} {Q' : NoFailCtx} :
    ∀ p ∈ liftMany (sg.params.length+1) Φ,
      Ctx.Derives P B store' Q' (sg.tparams++C) (sg.context Γ t e) (liftMany (sg.params.length+1) Ξ) p := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h1 := (hf q hq).shift_types hA.toTypeAssumptions (C' := sg.tparams ++ C)
    (by simpa only [List.nil_append, List.length_nil] using TypeParamRenaming.insert [] sg.tparams C)
    (by simp [Nat.add_comm]) (TypeCtxMap.shiftEAt Γ sg.tparams.length 0)
    (store' := store') (Q' := Q')
  have h2 := (Ctx.Derives.extendMany hA.toValueAssumptions sg.params h1).extend_option
    hA.toValueAssumptions (some (sg.continuation t e))
  rw [liftMany_add, Pred.shiftV_add] at h2
  simpa only [OpSig.context, Ctx.shiftE, Ctx.extendOption] using h2

/-- 条件の導出の列を、失敗の節の文脈へ移す。 -/
theorem Ctx.Derives.all_failure {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} (hA : Builtins.SubstitutionAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p) (E : Ty)
    {store' : StoreTy} {Q' : NoFailCtx} :
    ∀ p ∈ liftMany 2 Φ,
      Ctx.Derives P B store' Q' (TypeCtx.valueParam::C) (failureContext Γ E) (liftMany 2 Ξ) p := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h1 := (hf q hq).shift_types hA.toTypeAssumptions (C' := TypeCtx.valueParam :: C)
    (by simpa only [List.nil_append, List.length_nil, List.singleton_append, List.length_singleton] using
      TypeParamRenaming.insert [] [TypeCtx.valueParam] C)
    (by simp) (TypeCtxMap.shiftEAt Γ 1 0) (store' := store') (Q' := Q')
  have h2 := (h1.extend_option hA.toValueAssumptions (some (shiftTypes 1 0 E))).extend_option
    hA.toValueAssumptions none
  rw [liftMany_add, Pred.shiftV_add] at h2
  simpa only [failureContext, Ctx.shiftE, Ctx.extendOption] using h2

/-- 正当化した主張の列を、条件を導ける条件の列へ移す。含意と部分型の導出は、新しい列の範囲へ移る。
値の恒等の代入で行う。 -/
theorem VClaims.weaken_derives {B store Q C} {Γ : Ctx} {Φ Ξ : List Pred} {vs : List VClaim} (hA : Builtins.ValueAssumptions P B)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Γ Ξ p)
    (hvs : ∀ x ∈ vs, ObsTyped P B C Γ Φ x.t x.d) (hsub : VClaims.SubOk P Γ Φ vs) :
    ∃ vs', VClaims.Justified P B C Γ Ξ vs' ∧
      (∀ p, Entails P.logic (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) p →
        Entails P.logic (Ctx.scope P Γ vs').closedPart Γ.sortTable (Γ.facts ++ Ξ) p) ∧
      (∀ a b, Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b → Ty.LeQ P P.logic (Ctx.scope P Γ vs') Γ Ξ a b) := by
  have ht : TypedImages P B store Q C Γ Γ Ξ Val.var := fun i a hi ho => by
    rw [substTyValues_var]; exact .V_Normal (.V_Var hi ho)
  have hid : ∀ p, predBind (valEnv Val.var).values p = p := fun p => predBind_id p
  have hty : ∀ x : Ty, x.rawBind (valEnv Val.var) = x := fun x => by
    have he : valEnv Val.var = renEnv id := rfl
    rw [he, Ty.rawBind_id]
  obtain ⟨ws, hws, hfw⟩ := ht.facts_scoped (Φ := Φ) (fun p hp => by rw [hid]; exact hf p hp)
  obtain ⟨j, s, le⟩ := VClaims.substV_ok ht hws hfw (fun x hx => (hvs x hx).subst hA ht hws hfw) hsub
  refine ⟨_, ⟨j, s⟩, fun p he => ?_, fun a b hl => ?_⟩
  · simpa only [hid] using ht.core.entails_closedWith (VClaims.substV_facts (vs := vs) hfw) le he
  · simpa only [hty] using hl.rawBindWith (valEnv Val.var) ht.core (VClaims.substV_facts (vs := vs) hfw) le

/-- 空の文脈の捕捉の条件は、正当化した主張の列を持つ空の文脈の導出である（条件は閉じているので、捕捉の値で
束縛しても変わらない）。 -/
theorem CaptureOk.empty_derives {B Ψ R Φ cap} (hcap : CaptureOk P B Ψ R [] Φ cap) {Q} :
    ∀ p ∈ Φ, Ctx.Derives P B Ψ Q [] [] [] p := by
  cases hcap with
  | mk _ _ _ _ hfw _ _ hf hvs hdc =>
    intro p hp
    have hh := hf p (List.mem_append_right _ hp)
    rw [Pred.bind_closed (hfw p hp).1] at hh; exact ⟨_, ⟨hvs, hdc⟩, hh⟩

end Benitoite.Release.Refinement
