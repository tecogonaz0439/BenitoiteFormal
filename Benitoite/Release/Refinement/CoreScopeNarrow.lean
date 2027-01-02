import Benitoite.Release.Refinement.NarrowingMaps
import Benitoite.Release.Refinement.ObsTypingShift

/-! # 核の照会の範囲と狭め

狭めの判断が主張の列 `vs` を運ぶための補題を置く。行き先の主張の列は、元の列に、元の文脈の値の位置の主張
（積める型のものだけ）を変数の項で主張する列 `Ctx.vclaimsFrom` を足したものである。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 文脈の値の位置の主張（積める型のものだけ）を、変数の項で主張する列にする。 -/
def Ctx.vclaimsFrom (k : Nat) : Ctx → List VClaim
  | [] => []
  | some a :: Γ => if a.claimable then ⟨.var k, a, a⟩ :: Ctx.vclaimsFrom (k+1) Γ else Ctx.vclaimsFrom (k+1) Γ
  | none :: Γ => Ctx.vclaimsFrom (k+1) Γ

theorem Ctx.mem_vclaimsFrom {k : Nat} {Γ : Ctx} {x : VClaim} (h : x ∈ Ctx.vclaimsFrom k Γ) :
    ∃ i a, x = ⟨.var (k+i), a, a⟩ ∧ Γ[i]? = some (some a) ∧ a.claimable = true := by
  induction Γ generalizing k with
  | nil => cases h
  | cons o Γ ih =>
    cases o with
    | none =>
      obtain ⟨i, a, rfl, hi, hc⟩ := ih (k := k+1) h
      exact ⟨i+1, a, by rw [show k + (i+1) = k+1+i by omega], by simpa using hi, hc⟩
    | some b =>
      simp only [Ctx.vclaimsFrom] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, b, by simp, rfl, by assumption⟩
        · obtain ⟨i, a, rfl, hi, hc⟩ := ih (k := k+1) h
          exact ⟨i+1, a, by rw [show k + (i+1) = k+1+i by omega], by simpa using hi, hc⟩
      · obtain ⟨i, a, rfl, hi, hc⟩ := ih (k := k+1) h
        exact ⟨i+1, a, by rw [show k + (i+1) = k+1+i by omega], by simpa using hi, hc⟩

theorem Ctx.claimsFrom_closed_mem {k : Nat} {Γ : Ctx} {t : Term} {a : Ty} (h : (t, a) ∈ Ctx.claimsFrom k Γ)
    (hc : a.claimable = true) : (t, a) ∈ VClaim.claims (Ctx.vclaimsFrom k Γ) := by
  induction Γ generalizing k with
  | nil => cases h
  | cons o Γ ih =>
    cases o with
    | none => exact ih h
    | some b =>
      simp only [Ctx.claimsFrom, List.mem_cons, Prod.mk.injEq] at h
      simp only [Ctx.vclaimsFrom]
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [hc, VClaim.claims]
      · have := ih h
        split <;> simp_all [VClaim.claims]

/-- 狭めの行き先の範囲は、元の範囲の主張の列に、元の文脈の主張を値の主張として足した列の範囲を含む。 -/
theorem Ctx.scope_closed_le {P : Program} {Γ Δ : Ctx} (vs : List VClaim) :
    ScopeLe (Ctx.scope P Γ vs).closedPart (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)).closedPart := by
  refine ⟨fun f hf => hf, fun fs m h => (by cases h), ?_⟩
  intro ⟨t, a⟩ hx
  simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, List.mem_append,
    VClaim.claims, List.map_append] at hx ⊢
  obtain ⟨hmem, hcl⟩ := hx
  refine ⟨?_, hcl⟩
  rcases hmem with h | h
  · exact .inl (.inl h)
  · have h' := Ctx.claimsFrom_closed_mem (k := 0) h hcl
    unfold VClaim.claims at h'
    exact .inl (.inr h')

theorem Ctx.scope_narrow_le {P : Program} {Γ Δ : Ctx} (vs : List VClaim) :
    ScopeLe ((Ctx.scope P Γ vs).rawBind (SubstEnv.valuesOnly (fun i => some (.var i)))).closedPart
      (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ)).closedPart := by
  have hid : (Ctx.scope P Γ vs).rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) = Ctx.scope P Γ vs :=
    ResultScope.rawBind_renEnv_id _
  rw [hid]
  exact Ctx.scope_closed_le vs

/-- 文脈の値の位置の主張の列は、型付けの型と主張の型が同じなので、部分型の条件を満たす。 -/
theorem VClaims.SubOk.vclaimsFrom {Δ : Ctx} {Ξ : List Pred} (k : Nat) (Γ : Ctx) :
    VClaims.SubOk P Δ Ξ (Ctx.vclaimsFrom k Γ) :=
  VClaims.SubOk.of_norm fun x hx => by obtain ⟨i, a, rfl, _, _⟩ := Ctx.mem_vclaimsFrom hx; rfl

/-- 元の文脈の事実の導出（範囲 `ws`）に、条件の空の範囲の導出を足す。 -/
theorem VClaims.facts_append {B C Δ Ξ} {fs Φ : List Pred}
    (h : ∃ ws, VClaims.Justified P B C Δ Ξ ws ∧
      ∀ p ∈ fs, Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) p)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    ∃ ws, VClaims.Justified P B C Δ Ξ ws ∧
      ∀ p ∈ fs ++ Φ, Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) p := by
  obtain ⟨ws, hws, h⟩ := h
  refine ⟨ws, hws, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · exact Entails.ofEmpty (hf p hp)

section NarrowWith
variable {Γ Δ : Ctx} {Φ Ξ : List Pred} {ws : List VClaim}
  (ht : TransportCore (SubstEnv.valuesOnly (fun i => some (.var i))) Γ Φ Δ Ξ)
  (hf : ∀ p ∈ Γ.facts ++ Φ, Entails P.logic (Ctx.scope P Δ ws).closedPart Δ.sortTable (Δ.facts ++ Ξ) p)
include ht hf

omit ht in
private theorem narrow_facts {vs : List VClaim} :
    ∀ p ∈ Γ.facts ++ Φ, Entails P.logic (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)).closedPart Δ.sortTable
      (Δ.facts ++ Ξ) (predBind (SubstEnv.valuesOnly (fun i => some (.var i))).values p) := by
  intro p hp
  simp only [SubstEnv.valuesOnly, predBind_id]
  exact (hf p hp).mono_scopeLe (Ctx.scope_mono_claims fun _ hy => List.mem_append_right _ hy).closedPart

omit ht hf in
private theorem narrow_scope (vs : List VClaim) :
    ScopeLe ((Ctx.scope P Γ vs).rawBind (SubstEnv.valuesOnly (fun i => some (.var i)))).closedPart
      (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)).closedPart :=
  (Ctx.scope_narrow_le vs).trans (Ctx.scope_mono_claims fun _ hy => List.mem_append_left _ hy).closedPart

/-- 狭めの像の部分型: 元の列 `vs` の範囲の部分型を、行き先の列 `vs ++ Ctx.vclaimsFrom 0 Γ ++ ws` の範囲へ移す。
元の文脈の事実は、行き先で正当化した主張の列 `ws` の範囲の照会で受ける。 -/
theorem Ty.LeQ.narrowWith {vs : List VClaim} {a b : Ty} (hl : Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b) :
    Ty.LeQ P P.logic (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)) Δ Ξ a b := by
  have hl' := hl.rawBindWith (SubstEnv.valuesOnly (fun i => some (.var i))) ht (narrow_facts hf)
    (narrow_scope vs)
  change Ty.LeQ P P.logic _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
  simp only [renameTy_id] at hl'
  exact hl'

/-- 狭めの像の照会: 元の列 `vs` の範囲の閉じた部分の照会を、行き先の列の範囲へ移す。 -/
theorem Entails.narrowWith {vs : List VClaim} {p : Pred}
    (h : Entails P.logic (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails P.logic (Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)).closedPart Δ.sortTable (Δ.facts ++ Ξ) p := by
  have h' := ((h.rawBindClosed _ ht.allSigs ht.values.sortPreserving).mono_scopeLe (narrow_scope (P := P) (Γ := Γ) (Δ := Δ) (ws := ws) vs)).cut
    (fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; exact narrow_facts hf r hr)
  simpa only [SubstEnv.valuesOnly, predBind_id] using h'

/-- 行き先の列の部分型の条件。元の列の各要素の部分型を移し、後ろに文脈の主張の列と `ws` を続ける。 -/
theorem VClaims.SubOk.narrowWith (hws : VClaims.SubOk P Δ Ξ ws) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)
  | [], _ => hws.append (VClaims.SubOk.vclaimsFrom 0 Γ)
  | _ :: _, .cons hl hr => .cons (hl.narrowWith ht hf) (VClaims.SubOk.narrowWith hws hr)

end NarrowWith

/-- 行き先の列 `vs ++ Ctx.vclaimsFrom 0 Γ ++ ws` の正当化。 -/
theorem VClaims.justified_narrowWith {B C Γ Δ Ξ}
    (hlookup : ∀ i a, Γ[i]? = some (some a) → a.Ordinary → ObsTyped P B C Δ Ξ (.var i) a)
    {vs ws : List VClaim} (hvs : ∀ x ∈ vs, ObsTyped P B C Δ Ξ x.t x.d) (hws : VClaims.Justified P B C Δ Ξ ws)
    (hdc : VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws)) :
    VClaims.Justified P B C Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ ++ ws) := by
  refine ⟨fun x hx => ?_, hdc⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hvs x hx
    · obtain ⟨i, a, rfl, hi, hc⟩ := Ctx.mem_vclaimsFrom hx
      simp only [Ty.claimable, Bool.and_eq_true] at hc
      simpa using hlookup i a hi (Ty.ordinary_of_closedObs hc.1)
  · exact hws.1 x hx

/-- 行き先の主張の列 `vs ++ Ctx.vclaimsFrom 0 Γ` の正当化。元の列の値の型付けは行き先へ移したものを、
元の文脈の値の位置は行き先での変数の型付け `hlookup` を受け取る（狭めと文脈の正規化の二つの対応で使う）。
部分型の条件は、行き先の列で受け取る。 -/
theorem VClaims.justified_vclaimsFrom {P B C Γ Δ Ξ}
    (hlookup : ∀ i a, Γ[i]? = some (some a) → a.Ordinary → ObsTyped P B C Δ Ξ (.var i) a)
    {vs : List VClaim} (hvs : ∀ x ∈ vs, ObsTyped P B C Δ Ξ x.t x.d)
    (hdc : VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ)) :
    VClaims.Justified P B C Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ) := by
  refine ⟨?_, hdc⟩; intro x hx; rcases List.mem_append.mp hx with hx | hx
  · exact hvs x hx
  · obtain ⟨i, a, rfl, hi, hc⟩ := Ctx.mem_vclaimsFrom hx
    simp only [Ty.claimable, Bool.and_eq_true] at hc
    simpa using hlookup i a hi (Ty.ordinary_of_closedObs hc.1)

theorem ContextMap.vclaims_justified {P B store Q C Γ Δ Ξ} (hm : ContextMap P B store Q C Γ Δ Ξ)
    {vs : List VClaim} (hvs : ∀ x ∈ vs, ObsTyped P B C Δ Ξ x.t x.d)
    (hdc : VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ)) :
    VClaims.Justified P B C Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ) :=
  VClaims.justified_vclaimsFrom (fun i a hi ho => (hm.typed i a hi ho).toObsTyped rfl) hvs hdc

end Benitoite.Release.Refinement
