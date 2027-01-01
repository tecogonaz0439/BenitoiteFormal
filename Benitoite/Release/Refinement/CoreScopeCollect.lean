import Benitoite.Release.Refinement.CoreScopeDerives

/-! # 条件の前提 `Ctx.Derives` を一つの主張の列に集める

条件の前提 `Ctx.Derives` は、条件ごとに正当化した主張の列を持つ。有限の条件の列について、それらの列を並べて
一つの列にまとめる。主張の列の範囲は、列を広げても狭まらない（`Ctx.scope_mono_claims`）。
-/

namespace Benitoite.Release.Refinement

/-- 主張の列を広げた範囲は、もとの範囲を含む。 -/
theorem Ctx.scope_mono_claims {P : Program} {Γ : Ctx} {vs ws : List VClaim} (h : ∀ x ∈ vs, x ∈ ws) :
    ScopeLe (Ctx.scope P Γ vs) (Ctx.scope P Γ ws) := by
  refine ⟨fun f hf => hf, fun _ _ hm => .inr hm, ?_⟩
  intro y hy
  simp only [Ctx.scope, ResultScope.withClaims, VClaim.claims, List.mem_append, List.mem_map] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩ | hy
  · exact .inl ⟨x, h x hx, rfl⟩
  · exact .inr hy

/-- 部分型の条件は、列を並べても保たれる（前の列の各要素は、後ろに続く列を足した範囲で導く）。 -/
theorem VClaims.SubOk.append {P : Program} {Γ : Ctx} {Φ : List Pred} {ws : List VClaim}
    (hw : VClaims.SubOk P Γ Φ ws) : ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P Γ Φ (vs ++ ws)
  | [], _ => hw
  | _ :: _, .cons hx hvs =>
    .cons (hx.mono_scope (Ctx.scope_mono_claims fun _ hy => List.mem_append_left _ hy)) (VClaims.SubOk.append hw hvs)

theorem VClaims.Justified.append {P B Ψ Q C Γ Φ} {vs ws : List VClaim}
    (hv : VClaims.Justified P B Ψ Q C Γ Φ vs) (hw : VClaims.Justified P B Ψ Q C Γ Φ ws) :
    VClaims.Justified P B Ψ Q C Γ Φ (vs ++ ws) := by
  refine ⟨fun x hx => ?_, hw.2.1.append hv.2.1, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hv.1 x hx
    · exact hw.1 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hv.2.2 x hx
    · exact hw.2.2 x hx

/-- 有限の条件の列の `Ctx.Derives` を、一つの正当化した主張の列に集める。 -/
theorem Ctx.Derives.collect {P B store Q C Δ Ξ} {f : Pred → Pred} :
    ∀ {ps : List Pred}, (∀ p ∈ ps, Ctx.Derives P B store Q C Δ Ξ (f p)) →
      ∃ ws, VClaims.Justified P B store Q C Δ Ξ ws ∧
        ∀ p ∈ ps, Entails [] (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (f p)
  | [], _ => ⟨[], ⟨nofun, .nil, nofun⟩, nofun⟩
  | p :: ps, h => by
    obtain ⟨vs, hvs, hp⟩ := h p (.head _)
    obtain ⟨ws, hws, hps⟩ := Ctx.Derives.collect (ps := ps) fun q hq => h q (.tail _ hq)
    refine ⟨vs ++ ws, hvs.append hws, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.mono_scopeLe (Ctx.scope_mono_claims fun _ hy => List.mem_append_left _ hy).closedPart
    · exact (hps q hq).mono_scopeLe (Ctx.scope_mono_claims fun _ hy => List.mem_append_right _ hy).closedPart

end Benitoite.Release.Refinement
