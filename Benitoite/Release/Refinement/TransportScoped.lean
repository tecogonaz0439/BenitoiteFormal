import Benitoite.Release.Refinement.SubstTypingImagesScoped
import Benitoite.Release.Refinement.ScopedLeCore

/-! # 範囲を持つ事実の移送

置換の像の構文の条件（`TransportCore`）と、元の文脈の事実と条件の像を、行き先で正当化した主張の列を足した範囲の
照会で受ける事実を束ねる。空の範囲の照会の下の導出と部分型を、この束で行き先の `Ctx.Derives` と `Ty.ScopedLe` へ移す。
-/

namespace Benitoite.Release.Refinement

/-- 構文の条件と、範囲を持つ事実の像。 -/
structure TransportScoped (P : Program) (B : Builtins) (C : TypeCtx) (θ : SubstEnv)
    (Γ : Ctx) (Φ : List Pred) (Δ : Ctx) (Ξ : List Pred) : Prop where
  core : TransportCore θ Γ Φ Δ Ξ
  facts : ∃ ws, VClaims.Justified P B C Δ Ξ ws ∧
    ∀ p ∈ Γ.facts ++ Φ, Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind θ.values p)

namespace TransportScoped
variable {P : Program} {B : Builtins} {C : TypeCtx} {θ : SubstEnv} {Γ Δ : Ctx} {Φ Ξ : List Pred}

theorem values (h : TransportScoped P B C θ Γ Φ Δ Ξ) : Term.ImagesSorted Γ Δ θ.values := h.core.values

theorem references (h : TransportScoped P B C θ Γ Φ Δ Ξ) : Term.ImageReferences Γ Δ θ.values :=
  h.core.references

theorem typeImages (h : TransportScoped P B C θ Γ Φ Δ Ξ) : ∀ i, Ordinary (θ.types i) := h.core.typeImages

theorem imageWF (h : TransportScoped P B C θ Γ Φ Δ Ξ) : Term.ImageWF Γ Δ θ.values := by
  intro i a hi ho t ht'
  exact Term.references_wf (h.references i a hi ho t ht')

/-- 空の範囲の導出を、行き先の範囲を持つ導出へ移す。 -/
theorem entails {store Q p} (h : TransportScoped P B C θ Γ Φ Δ Ξ)
    (he : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) p) :
    Ctx.Derives P B store Q C Δ Ξ (predBind θ.values p) := by
  obtain ⟨ws, hws, hf⟩ := h.facts
  refine ⟨ws, hws, (Entails.ofEmpty (he.bindS θ.values h.values.sortPreserving)).cut ?_⟩
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact hf r hr

/-- 空の範囲の部分型を、正規化した置換の像の範囲つきの部分型へ移す。 -/
theorem le {a b} (h : TransportScoped P B C θ Γ Φ Δ Ξ) (hl : Ty.LeQ P [] .empty Γ Φ a b) :
    Ty.ScopedLe P B C Δ Ξ (a.bind θ) (b.bind θ) := by
  obtain ⟨ws, hws, hf⟩ := h.facts
  exact ⟨ws, hws, (hl.ofNilLogic.rawBindWith θ h.core hf (ScopeLe.empty _)).norm⟩

end TransportScoped

/-- 型付きの像と、条件の像の導出から、範囲を持つ事実の移送を作る。 -/
theorem TypedImages.scoped {P B store Q C Γ Δ Ξ σ Φ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
    TransportScoped P B C (valEnv σ) Γ Φ Δ Ξ :=
  ⟨h.core, h.facts_scoped hf⟩

/-- 篩の規則の、範囲を持つ導出を受ける形。 -/
theorem HasTypeVQ.V_RefineD {P B Ψ Q C Γ Φ v a t p sort}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v a) (hsort : Ty.HasSort a sort) (ht : v.toTerm? = some t)
    (hp : Pred.Sorted Γ (some a) p) (hw : Pred.WF (Γ.length+1) p)
    (he : Ctx.Derives P B Ψ Q C Γ Φ (p.open t))
    (hda : Ty.Declared P C Γ a) (hdp : Pred.Declared P C Γ (some a) p) :
    HasTypeVQ P B Ψ Q C Γ Φ v (.refined a p) :=
  let ⟨_, ⟨hvs, hsub⟩, he⟩ := he
  .V_Refine hv hsort ht hp hw he hda hdp hvs hsub

end Benitoite.Release.Refinement
