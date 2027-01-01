import Benitoite.Release.Refinement.TypeSubst
import Benitoite.Release.Refinement.CoreScopeTransport
import Benitoite.Release.Refinement.TypingJudgments

/-! # 核の照会の範囲と型の代入

型の代入 `typeEnvAt` の判断が主張の列 `vs` を運ぶための補題を置く。値は `Val.substTyAt` で、型付けの型は
`Ty.substAt` で、主張の型は生の代入で写し、項は変えない。文脈の変数の主張は、行き先の文脈の型（正規化を含む）と
生の代入の像が構文で違うので、変数の主張を正当化した列 `Ctx.varClaimsFrom` で補う。
-/

namespace Benitoite.Release.Refinement

mutual
  theorem Val.toTerm_substTyAt (v : Val) (c : Nat) (ts : List Ty) (es : List Eff) :
      (v.substTyAt c ts es).toTerm? = v.toTerm? := by
    cases v <;> try rfl
    all_goals simp only [Val.substTyAt,Val.toTerm?,Val.toTermSlots_substTyAt]
  theorem Val.toTermSlots_substTyAt (vs : List Val) (c : Nat) (ts : List Ty) (es : List Eff) :
      Val.toTermSlots (Val.substTyAtList c ts es vs) = Val.toTermSlots vs := by
    cases vs <;> simp only [Val.substTyAtList,Val.toTermSlots,Val.toTerm_substTyAt,Val.toTermSlots_substTyAt]
end

/-- 主張の列の型の代入。 -/
noncomputable def VClaim.substTyAt (c : Nat) (ts : List Ty) (es : List Eff) (x : VClaim) : VClaim :=
  ⟨x.v.substTyAt c ts es, x.t, x.d.substAt c ts es, x.c.rawBind (typeEnvAt c ts es)⟩

/-- 文脈の変数のうち、生の代入の像が積んでよい型のものの主張。 -/
noncomputable def Ctx.varClaimsFrom (θ : SubstEnv) : Nat → Ctx → List VClaim
  | _, [] => []
  | k, some a :: Γ =>
    if (a.rawBind θ).claimable then ⟨.var k, .var k, a.bind θ, a.rawBind θ⟩ :: Ctx.varClaimsFrom θ (k+1) Γ
    else Ctx.varClaimsFrom θ (k+1) Γ
  | k, none :: Γ => Ctx.varClaimsFrom θ (k+1) Γ

theorem Ctx.mem_varClaimsFrom {θ : SubstEnv} : ∀ {k : Nat} {Γ : Ctx} {i : Nat} {a : Ty},
    Γ[i]? = some (some a) → (a.rawBind θ).claimable = true →
    (⟨.var (k+i), .var (k+i), a.bind θ, a.rawBind θ⟩ : VClaim) ∈ Ctx.varClaimsFrom θ k Γ
  | _, [], _, _, h, _ => by simp at h
  | k, some b :: Γ, 0, a, h, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [Ctx.varClaimsFrom, hc]
  | k, some b :: Γ, i+1, a, h, hc => by
    simp only [List.getElem?_cons_succ] at h
    have hh := Ctx.mem_varClaimsFrom (k := k+1) h hc
    rw [show k + 1 + i = k + (i+1) by omega] at hh
    unfold Ctx.varClaimsFrom
    split <;> simp [hh]
  | k, none :: Γ, 0, a, h, _ => by simp at h
  | k, none :: Γ, i+1, a, h, hc => by
    simp only [List.getElem?_cons_succ] at h
    have hh := Ctx.mem_varClaimsFrom (k := k+1) h hc
    rw [show k + 1 + i = k + (i+1) by omega] at hh
    simpa [Ctx.varClaimsFrom] using hh

theorem Ctx.varClaimsFrom_spec {θ : SubstEnv} : ∀ {k : Nat} {Γ : Ctx} {x : VClaim},
    x ∈ Ctx.varClaimsFrom θ k Γ → ∃ i a, Γ[i]? = some (some a) ∧ (a.rawBind θ).claimable = true ∧
      x = ⟨.var (k+i), .var (k+i), a.bind θ, a.rawBind θ⟩
  | _, [], _, h => by simp [Ctx.varClaimsFrom] at h
  | k, some b :: Γ, x, h => by
    unfold Ctx.varClaimsFrom at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, b, rfl, by assumption, rfl⟩
      · obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec h
        exact ⟨i+1, a, hi, hc, by rw [show k + 1 + i = k + (i+1) by omega]⟩
    · obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec h
      exact ⟨i+1, a, hi, hc, by rw [show k + 1 + i = k + (i+1) by omega]⟩
  | k, none :: Γ, x, h => by
    obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec (by simpa [Ctx.varClaimsFrom] using h)
    exact ⟨i+1, a, hi, hc, by rw [show k + 1 + i = k + (i+1) by omega]⟩

/-- 型の代入の像の範囲は、行き先の文脈と、写した主張の列に変数の主張を足した列の範囲に含まれる。 -/
theorem Ctx.scope_substAt_le {P : Program} {c : Nat} {ts : List Ty} {es : List Eff} {Γ : Ctx} (vs : List VClaim) :
    ScopeLe ((Ctx.scope P Γ vs).rawBind (typeEnvAt c ts es)).closedPart
      (Ctx.scope P (Γ.bindTypes (typeEnvAt c ts es))
        (vs.map (VClaim.substTyAt c ts es) ++ Ctx.varClaimsFrom (typeEnvAt c ts es) 0 Γ)).closedPart := by
  have hv : (typeEnvAt c ts es).values = fun i => some (.var i) := rfl
  refine ⟨fun f hf => hf, ?_, ?_⟩
  · intro fs m h
    cases h
  · intro x hx
    simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, ResultScope.rawBind,
      List.mem_map, List.mem_append, VClaim.claims] at hx ⊢
    obtain ⟨⟨⟨t, a⟩, hmem, rfl⟩, hcl⟩ := hx
    refine ⟨?_, hcl⟩
    left
    rcases hmem with ⟨y, hy, hyeq⟩ | hg
    · simp only [Prod.mk.injEq] at hyeq
      obtain ⟨rfl, rfl⟩ := hyeq
      exact ⟨VClaim.substTyAt c ts es y, .inl ⟨y, hy, rfl⟩, by simp only [VClaim.substTyAt, hv, termBind_id]⟩
    · obtain ⟨i, rfl, hi⟩ := Ctx.claimsFrom_mem hg
      have hh := Ctx.mem_varClaimsFrom (θ := typeEnvAt c ts es) (k := 0) hi (by simpa [hv] using hcl)
      exact ⟨_, .inr hh, by simp only [hv, termBind_id, Nat.zero_add]⟩

/-- 型の代入の行き先の文脈で、変数の主張は正当化される。 -/
theorem Ctx.varClaimsFrom_justified {P B Ψ Q C Φ} {θ : SubstEnv} {Γ : Ctx} :
    ∀ x ∈ Ctx.varClaimsFrom θ 0 Γ, HasTypeVQ P B Ψ Q C (Γ.bindTypes θ) Φ x.v x.d := by
  intro x hx
  obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec hx
  simp only [Ty.claimable, Bool.and_eq_true] at hc
  refine .V_Var (by simp [Ctx.bindTypes, hi]) ?_
  exact (Ty.ordinary_norm _).mpr (Ty.ordinary_of_closedObs hc.1)

theorem Ctx.varClaimsFrom_norm {θ : SubstEnv} {Γ : Ctx} :
    ∀ x ∈ Ctx.varClaimsFrom θ 0 Γ, x.d.norm = x.c.norm := by
  intro x hx
  obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec hx
  simp only [Ty.bind, Ty.norm_idem]

theorem Ctx.varClaimsFrom_toTerm {θ : SubstEnv} {Γ : Ctx} :
    ∀ x ∈ Ctx.varClaimsFrom θ 0 Γ, x.v.toTerm? = some x.t := by
  intro x hx
  obtain ⟨i, a, hi, hc, rfl⟩ := Ctx.varClaimsFrom_spec hx
  rfl

theorem VClaim.substTyAt_toTerm {c : Nat} {ts : List Ty} {es : List Eff} {vs : List VClaim}
    (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    ∀ x ∈ vs.map (VClaim.substTyAt c ts es), x.v.toTerm? = some x.t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.substTyAt, Val.toTerm_substTyAt, htv y hy]

/-- 部分型の導出を型の代入の行き先へ移す。範囲は、写した主張の列に変数の主張を足した列の範囲である。 -/
theorem Ty.LeQ.substAt_scope {P : Program} {L Γ Φ a b} {vs : List VClaim} (h : Ty.LeQ P L (Ctx.scope P Γ vs) Γ Φ a b)
    (c : Nat) (ts : List Ty) (es : List Eff) (ht : ∀ a ∈ ts, Ordinary a) :
    Ty.LeQ P L (Ctx.scope P (Γ.bindTypes (typeEnvAt c ts es))
        (vs.map (VClaim.substTyAt c ts es) ++ Ctx.varClaimsFrom (typeEnvAt c ts es) 0 Γ))
      (Γ.bindTypes (typeEnvAt c ts es)) Φ (a.substAt c ts es) (b.substAt c ts es) :=
  h.bind _ (Transport.types Γ Φ _ rfl (typeEnvAt_ordinary c ts es ht)) (Ctx.scope_substAt_le vs)

/-- 主張の列の部分型を、型の代入の行き先へ移す。行き先の列は、写した列に変数の主張を足した列である。
変数の主張は、型付けの型と主張の型の正規形が同じである（`Ctx.varClaimsFrom_norm`）。 -/
theorem VClaims.SubOk.substAt {P : Program} {Γ : Ctx} {Φ : List Pred} {c : Nat} {ts : List Ty} {es : List Eff}
    (ht : ∀ a ∈ ts, Ordinary a) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs →
      VClaims.SubOk P (Γ.bindTypes (typeEnvAt c ts es)) Φ
        (vs.map (VClaim.substTyAt c ts es) ++ Ctx.varClaimsFrom (typeEnvAt c ts es) 0 Γ)
  | [], _ => VClaims.SubOk.of_norm Ctx.varClaimsFrom_norm
  | _ :: _, .cons hx hvs => by
    rw [List.map_cons, List.cons_append]
    refine .cons (.trans (hx.substAt_scope c ts es ht) (.convert ?_)) (VClaims.SubOk.substAt ht hvs)
    simp only [VClaim.substTyAt, Ty.substAt, substTypeAt, Ty.bind, Ty.norm_idem]

end Benitoite.Release.Refinement
