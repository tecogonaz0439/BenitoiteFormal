import Benitoite.Release.Refinement.TypeShiftContracts
import Benitoite.Release.Refinement.TypeShiftExchange
import Benitoite.Release.Refinement.TypeShiftOrder
import Benitoite.Release.Refinement.CoreScopeTransport

/-! # 核の照会の範囲と型の変数のずらし

型の変数のずらしの判断が主張の列 `vs` を運ぶための補題を置く。値は `Val.shiftEAt` で、型付けの型と主張の型は
`shiftTypes` でずらし、項は変えない。
-/

namespace Benitoite.Release.Refinement

/-- 主張の列の型の変数のずらし。 -/
def VClaim.shiftTypes (k c : Nat) (x : VClaim) : VClaim :=
  ⟨x.v.shiftEAt k c, x.t, Refinement.shiftTypes k c x.d, Refinement.shiftTypes k c x.c⟩

/-- 型の変数のずらしの像の範囲は、行き先の文脈と、ずらした主張の列の範囲に含まれる。 -/
theorem Ctx.scope_shiftTypes_le {P : Program} {k c : Nat} {Γ Δ : Ctx} (hm : TypeCtxMap k c Γ Δ) (vs : List VClaim) :
    ScopeLe ((Ctx.scope P Γ vs).rawBind (.shiftTypes k c)).closedPart
      (Ctx.scope P Δ (vs.map (VClaim.shiftTypes k c))).closedPart := by
  have hv : (SubstEnv.shiftTypes k c).values = fun i => some (.var i) := rfl
  refine ⟨fun f hf => hf, ?_, ?_⟩
  · intro fs m h
    cases h
  · intro x hx
    simp only [ResultScope.closedPart, List.mem_filter, Ctx.scope, ResultScope.withClaims, ResultScope.rawBind,
      List.mem_map, List.mem_append, VClaim.claims] at hx ⊢
    obtain ⟨⟨⟨t, a⟩, hmem, rfl⟩, hcl⟩ := hx
    refine ⟨?_, hcl⟩
    rcases hmem with ⟨y, hy, hyeq⟩ | hg
    · left
      refine ⟨VClaim.shiftTypes k c y, ⟨y, hy, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq] at hyeq
      obtain ⟨rfl, rfl⟩ := hyeq
      simp only [VClaim.shiftTypes, hv, termBind_id, Ty.rawBind_shiftTypes]
    · right
      obtain ⟨i, rfl, hi⟩ := Ctx.claimsFrom_mem hg
      have hh := Ctx.var_mem_claimsFrom (k := 0) (hm.lookup i a hi)
      simp only [Nat.zero_add] at hh
      simpa only [hv, termBind_id, Ty.rawBind_shiftTypes, Ctx.claims, Nat.zero_add] using hh

/-- 閉じた部分の範囲の照会を、型の変数のずらしの行き先へ移す。 -/
theorem TypeCtxMap.entails_scope {P : Program} {k c Γ Δ Φ p} (hm : TypeCtxMap k c Γ Δ) {vs : List VClaim}
    (hp : Entails [] (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails [] (Ctx.scope P Δ (vs.map (VClaim.shiftTypes k c))).closedPart Δ.sortTable (Δ.facts ++ Φ) p := by
  have h := (hm.transport (Φ := Φ)).entails_closed hp
  have hv : (SubstEnv.shiftTypes k c).values = fun i => some (.var i) := rfl
  simp only [hv, predBind_id] at h
  exact h.mono_scopeLe (Ctx.scope_shiftTypes_le hm vs)

theorem VClaim.shiftTypes_norm {k c : Nat} {vs : List VClaim} (hdc : ∀ x ∈ vs, x.d.norm = x.c.norm) :
    ∀ x ∈ vs.map (VClaim.shiftTypes k c), x.d.norm = x.c.norm := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.shiftTypes, Ty.norm_shiftTypes, hdc y hy]

/-- 主張の列の部分型を、型の変数のずらしの下へ移す。 -/
theorem VClaims.SubOk.shiftTypes {P : Program} {k c : Nat} {Γ Δ : Ctx} {Φ : List Pred} (hm : TypeCtxMap k c Γ Δ)
    {vs : List VClaim} (h : VClaims.SubOk P Γ Φ vs) : VClaims.SubOk P Δ Φ (vs.map (VClaim.shiftTypes k c)) := by
  refine VClaims.SubOk.map (fun x rest hl => ?_) h
  have hl' := hl.rawBind (.shiftTypes k c) (hm.transport (Φ := Φ)) (Ctx.scope_shiftTypes_le (P := P) hm rest)
  simp only [Ty.rawBind_shiftTypes] at hl'
  exact hl'

theorem VClaim.shiftTypes_toTerm {k c : Nat} {vs : List VClaim} (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    ∀ x ∈ vs.map (VClaim.shiftTypes k c), x.v.toTerm? = some x.t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.shiftTypes, Val.toTerm_shiftEAt, htv y hy]

end Benitoite.Release.Refinement
