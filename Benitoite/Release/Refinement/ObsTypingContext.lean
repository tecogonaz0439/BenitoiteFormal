import Benitoite.Release.Refinement.CoreScopeNarrow

/-! # 観測の像の型付けと文脈の移し

値を動かさない文脈の移し（狭め、文脈の正規化）の下で、観測の像の型付け `ObsTyped` は保たれる。移しは、変数の像の
型付けと、番号を変えない像の整いを束ねた `ObsMap` で表す。行き先の主張の列は、元の列に文脈の主張の列
`Ctx.vclaimsFrom 0 Γ` を足したものである。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 値を動かさない文脈の移し。 -/
structure ObsMap (P : Program) (B : Builtins) (C : TypeCtx) (Γ Δ : Ctx) (Ξ : List Pred) : Prop where
  length : Δ.length = Γ.length
  lookup : ∀ i a, Γ[i]? = some (some a) → a.Ordinary → ObsTyped P B C Δ Ξ (.var i) a
  values : Term.ImagesSorted Γ Δ (fun i => some (.var i))
  references : Term.ImageReferences Γ Δ (fun i => some (.var i))
  declaration : DeclarationImages P C Γ Δ (fun i => some (.var i))
  sorted : ∀ a, Ty.Sorted Γ a → a.Sorted Δ
  transport : ∀ Φ, (∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) →
    Transport (SubstEnv.valuesOnly (fun i => some (.var i))) Γ Φ Δ Ξ

theorem ObsMap.annotation {B C Γ Δ Ξ a} (h : ObsMap P B C Γ Δ Ξ) (ha : Ty.Annotation P C Γ a) :
    Ty.Annotation P C Δ a :=
  ⟨by simpa only [h.length] using ha.wf, h.sorted _ ha.sorted, ha.declared.context h.declaration⟩

theorem ContextMap.toObsMap {B store Q C Γ Δ Ξ} (h : ContextMap P B store Q C Γ Δ Ξ) : ObsMap P B C Γ Δ Ξ :=
  ⟨h.length, fun i a hi ho => (h.lookup i a hi ho).toObsTyped rfl, h.values, h.references, h.declaration,
    fun _ ha => h.sorted ha, fun _ hf => h.transport hf⟩

mutual
  theorem ObsTyped.context {B C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) {Δ Ξ} (hm : ObsMap P B C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      ObsTyped P B C Δ Ξ t a := by
    match h with
    | .O_Var hi ho => exact hm.lookup _ _ hi ho
    | .O_Const hc ht => exact .O_Const hc ht
    | .O_Bytes hb => exact .O_Bytes hb
    | .O_Con hc hn hk hw hv ha => exact .O_Con hc hn hk hw (ObsSlots.context hv hm hf) (hm.annotation ha)
    | .O_List he hw hs hd =>
      exact .O_List (ObsEach.context he hm hf) (by simpa only [hm.length] using hw) (hm.sorted _ hs)
        (hd.context hm.declaration)
    | .O_Map hk hv hn hs ha hb =>
      exact .O_Map (ObsEach.context hk hm hf) (ObsEach.context hv hm hf) hn hs (hm.annotation ha) (hm.annotation hb)
    | .O_Set hv hs ha => exact .O_Set (ObsEach.context hv hm hf) hs (hm.annotation ha)
    | .O_Checked hk hc hm' hrwf htw => exact .O_Checked hk hc hm' hrwf htw
    | .O_CheckedRequest hk hc hv hg ht hm' hrwf => exact .O_CheckedRequest hk hc hv hg ht hm' hrwf
    | .O_CheckedAt hw hrwf => exact .O_CheckedAt hw hrwf
    | .O_AtError hs => exact .O_AtError hs
    | .O_Normal hv => exact .O_Normal (ObsTyped.context hv hm hf)
    | .O_Sub (vs := vs) hv hl hw hs hd hvs hdc =>
      have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) (hm.transport _ hf)
        (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le vs)
      change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
      simp only [renameTy_id] at hl'
      obtain ⟨j1, j2⟩ := VClaims.justified_vclaimsFrom hm.lookup
        (fun x hx => ObsTyped.context (hvs x hx) hm hf) (hdc.narrow (hm.transport _ hf))
      exact .O_Sub (ObsTyped.context hv hm hf) hl' (by simpa only [hm.length] using hw) (hm.sorted _ hs)
        (hd.context hm.declaration) j1 j2
    | .O_Refine (vs := vs) hv hi hs hw he hda hdp hvs hdc =>
      obtain ⟨j1, j2⟩ := VClaims.justified_vclaimsFrom hm.lookup
        (fun x hx => ObsTyped.context (hvs x hx) hm hf) (hdc.narrow (hm.transport _ hf))
      refine .O_Refine (ObsTyped.context hv hm hf) hi ?_ (by simpa only [hm.length] using hw) ?_
        (hda.context hm.declaration) ?_ j1 j2
      · simpa only [upValues_id, predBind_id] using
          Pred.sorted_bind hs (fun i => some (.var i)) (fun _ h => h) id hm.values hm.references
      · have he' := ((hm.transport _ hf).entails_closed he).mono_scopeLe (Ctx.scope_narrow_le (P := P) (Δ := Δ) vs)
        simpa only [SubstEnv.valuesOnly, predBind_id] using he'
      · simpa only [Option.map_some, Ty.rawSubstV_id, upValues_id, predBind_id] using hdp.bind hm.declaration
  termination_by structural h

  theorem ObsSlots.context {B C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) {Δ Ξ} (hm : ObsMap P B C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      ObsSlots P B C Δ Ξ ss as := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.context ht hm hf) (ObsSlots.context hs hm hf)
    | .consNone ho hs => exact .consNone ho (ObsSlots.context hs hm hf)
  termination_by structural h

  theorem ObsEach.context {B C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) {Δ Ξ} (hm : ObsMap P B C Γ Δ Ξ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
      ObsEach P B C Δ Ξ ss a := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.context ht hm hf) (ObsEach.context hs hm hf)
    | .consNone ho hs => exact .consNone ho (ObsEach.context hs hm hf)
  termination_by structural h
end

end Benitoite.Release.Refinement
