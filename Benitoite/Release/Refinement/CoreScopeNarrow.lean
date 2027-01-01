import Benitoite.Release.Refinement.NarrowingMaps
import Benitoite.Release.Refinement.CoreScopeShift

/-! # 核の照会の範囲と狭め

狭めの判断が主張の列 `vs` を運ぶための補題を置く。行き先の主張の列は、元の列に、元の文脈の値の位置の主張
（積める型のものだけ）を変数を値とする正当化にした列 `Ctx.vclaimsFrom` を足したものである。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 文脈の値の位置の主張（積める型のものだけ）を、変数を値とする正当化の列にする。 -/
def Ctx.vclaimsFrom (k : Nat) : Ctx → List VClaim
  | [] => []
  | some a :: Γ => if a.claimable then ⟨.var k, .var k, a, a⟩ :: Ctx.vclaimsFrom (k+1) Γ else Ctx.vclaimsFrom (k+1) Γ
  | none :: Γ => Ctx.vclaimsFrom (k+1) Γ

theorem Ctx.mem_vclaimsFrom {k : Nat} {Γ : Ctx} {x : VClaim} (h : x ∈ Ctx.vclaimsFrom k Γ) :
    ∃ i a, x = ⟨.var (k+i), .var (k+i), a, a⟩ ∧ Γ[i]? = some (some a) ∧ a.claimable = true := by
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

/-- 主張の列の部分型を、狭め（値を動かさない移し）の下へ移す。行き先の列は、元の列に文脈の主張の列を足したもの。 -/
theorem VClaims.SubOk.narrow {Γ Δ : Ctx} {Φ Ξ : List Pred}
    (ht : Transport (SubstEnv.valuesOnly (fun i => some (.var i))) Γ Φ Δ Ξ) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ)
  | [], _ => VClaims.SubOk.vclaimsFrom 0 Γ
  | _ :: rest, .cons hl hr => by
    refine .cons ?_ (VClaims.SubOk.narrow ht hr)
    have hl' := hl.rawBind (SubstEnv.valuesOnly (fun i => some (.var i))) ht
      (B := Ctx.scope P Δ (rest ++ Ctx.vclaimsFrom 0 Γ)) (Ctx.scope_narrow_le rest)
    change Ty.LeQ P [] _ Δ Ξ (renameTy id _) (renameTy id _) at hl'
    simp only [renameTy_id] at hl'
    exact hl'

/-- 行き先の主張の列 `vs ++ Ctx.vclaimsFrom 0 Γ` の正当化。元の列の値の型付けは行き先へ移したものを、
元の文脈の値の位置は行き先での変数の型付け `hlookup` を受け取る（狭めと文脈の正規化の二つの対応で使う）。
部分型の条件は、行き先の列で受け取る（`VClaims.SubOk.narrow` で作る）。 -/
theorem VClaims.justified_vclaimsFrom {P B store Q C Γ Δ Ξ}
    (hlookup : ∀ i a, Γ[i]? = some (some a) → a.Ordinary → HasTypeVQ P B store Q C Δ Ξ (.var i) a)
    {vs : List VClaim} (hvs : ∀ x ∈ vs, HasTypeVQ P B store Q C Δ Ξ x.v x.d)
    (hdc : VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ)) (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    VClaims.Justified P B store Q C Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ) := by
  refine ⟨?_, hdc, ?_⟩ <;> intro x hx <;> rcases List.mem_append.mp hx with hx | hx
  · exact hvs x hx
  · obtain ⟨i, a, rfl, hi, hc⟩ := Ctx.mem_vclaimsFrom hx
    simp only [Ty.claimable, Bool.and_eq_true] at hc
    simpa using hlookup i a hi (Ty.ordinary_of_closedObs hc.1)
  · exact htv x hx
  · obtain ⟨i, a, rfl, _, _⟩ := Ctx.mem_vclaimsFrom hx; rfl

theorem ContextMap.vclaims_justified {P B store Q C Γ Δ Ξ} (hm : ContextMap P B store Q C Γ Δ Ξ)
    {vs : List VClaim} (hvs : ∀ x ∈ vs, HasTypeVQ P B store Q C Δ Ξ x.v x.d)
    (hdc : VClaims.SubOk P Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ)) (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    VClaims.Justified P B store Q C Δ Ξ (vs ++ Ctx.vclaimsFrom 0 Γ) :=
  VClaims.justified_vclaimsFrom hm.lookup hvs hdc htv

end Benitoite.Release.Refinement
