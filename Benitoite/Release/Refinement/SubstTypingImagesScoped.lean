import Benitoite.Release.Refinement.SubstTypingImages
import Benitoite.Release.Refinement.CoreScopeCollect
import Benitoite.Release.Refinement.TypedFactsDerives

/-! # 値の代入の像: 事実を欄に持たない写しと、範囲を持つ事実

`TypedImages.transport` は、事実の欄を空の範囲の照会で持つ `Transport` を返す。これを二つに分ける。
`TypedImages.core` は事実の欄を持たない写し（`TransportCore`）を返し、`TypedImages.facts_scoped` は、文脈の事実と
条件の像を、正当化した主張の列を足した範囲の照会で返す（文脈の事実は `HasTypeVQ.assume_optional_derives` で導く）。
-/

namespace Benitoite.Release.Refinement

theorem TypedImages.core {P B store Q C Γ Δ Ξ σ Φ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) : TransportCore (valEnv σ) Γ Φ Δ Ξ :=
  ⟨h.values, h.references, (by intro i; simp [valEnv]), valEnv_allSigs _ σ⟩

/-- 文脈の事実の像と条件の像を、一つの正当化した主張の列を足した範囲で導く。 -/
theorem TypedImages.facts_scoped {P B store Q C Γ Δ Ξ σ Φ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) :
    ∃ ws, VClaims.Justified P B store Q C Δ Ξ ws ∧
      ∀ p ∈ Γ.facts ++ Φ,
        Entails [] (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p) := by
  apply Ctx.Derives.collect
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    have ht := h i a hi (Ty.assume_ordinary hq)
    have he := ht.assume_optional_derives (predBind (upValues (valEnv σ).values) q)
      (Ty.assume_bind a (valEnv σ) (by intro i; simp [valEnv, Ty.core]) q hq)
    change Ctx.Derives _ _ _ _ _ _ _ (predBind (valEnv σ).values (q.openOptional (some (.var i))))
    rw [predBind_open_optional]
    exact he
  · exact hf p hp

end Benitoite.Release.Refinement
