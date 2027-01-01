import Benitoite.Release.Refinement.TypingShiftMaps
import Benitoite.Release.Refinement.CoreScopeTransport

/-! # 核の照会の範囲とずらし

ずらしの判断が主張の列 `vs` を運ぶための補題を置く。主張の列のずらし `VClaim.shiftV`、
ずらしの像の範囲の包含 `Ctx.scope_shift_le` である。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 主張の列のずらし。 -/
def VClaim.shiftV (k c : Nat) (x : VClaim) : VClaim :=
  ⟨x.v.rename (shiftIndex k c), termBind (fun i => some (.var (shiftIndex k c i))) x.t, x.d.shiftV k c, x.c.shiftV k c⟩

/-- ずらしの像の範囲は、行き先の文脈と、ずらした主張の列の範囲に含まれる。 -/
theorem Ctx.scope_shift_le {P : Program} {k c : Nat} {Γ Δ : Ctx} (hm : ShiftMap k c Γ Δ) (vs : List VClaim) :
    ScopeLe ((Ctx.scope P Γ vs).rawBind (renEnv (shiftIndex k c))).closedPart
      (Ctx.scope P Δ (vs.map (VClaim.shiftV k c))).closedPart := by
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
      refine ⟨VClaim.shiftV k c y, ⟨y, hy, rfl⟩, ?_⟩
      simp only [Prod.mk.injEq] at hyeq
      obtain ⟨rfl, rfl⟩ := hyeq
      simp only [VClaim.shiftV, renEnv_values]
      rw [← renameTy_shiftIndex]; rfl
    · right
      obtain ⟨i, rfl, hi⟩ := Ctx.claimsFrom_mem hg
      have hcl' : (a.shiftV k c).closedObs = true := by
        rw [← renameTy_shiftIndex]
        simp only [Ty.claimable, Bool.and_eq_true] at hcl
        exact hcl.1
      have ho : Ordinary a := (Ty.ordinary_shiftV a k c).mp (Ty.ordinary_of_closedObs hcl')
      have hd := hm.lookup i a hi ho
      have hh := Ctx.var_mem_claimsFrom (k := 0) hd
      simp only [Nat.zero_add] at hh
      simp only [termBind, renEnv_values, Nat.zero_add]
      rw [show a.rawBind (renEnv (shiftIndex k c)) = a.shiftV k c by rw [← renameTy_shiftIndex]; rfl]
      exact hh


theorem VClaim.shiftV_norm {k c : Nat} {vs : List VClaim} (hdc : ∀ x ∈ vs, x.d.norm = x.c.norm) :
    ∀ x ∈ vs.map (VClaim.shiftV k c), x.d.norm = x.c.norm := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.shiftV, Ty.norm_shiftV, hdc y hy]

/-- 主張の列の部分型をずらしの下へ移す。各要素の部分型は、後ろの列のずらしの範囲で導く。 -/
theorem VClaims.SubOk.shiftV {k c : Nat} {Γ Δ : Ctx} {Φ Ξ : List Pred} (hm : ShiftMap k c Γ Δ)
    (ht : Transport (renEnv (shiftIndex k c)) Γ Φ Δ Ξ) {vs : List VClaim} (h : VClaims.SubOk P Γ Φ vs) :
    VClaims.SubOk P Δ Ξ (vs.map (VClaim.shiftV k c)) := by
  refine VClaims.SubOk.map (fun x rest hl => ?_) h
  have hl' := hl.rawBind (renEnv (shiftIndex k c)) ht
    (B := Ctx.scope P Δ (rest.map (VClaim.shiftV k c))) (Ctx.scope_shift_le hm rest)
  change Ty.LeQ P [] _ Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
  rw [renameTy_shiftIndex] at hl'
  exact hl'

theorem VClaim.shiftV_toTerm {k c : Nat} {vs : List VClaim} (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    ∀ x ∈ vs.map (VClaim.shiftV k c), x.v.toTerm? = some x.t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.shiftV, Val.toTerm_rename, htv y hy, Option.map_some]

end Benitoite.Release.Refinement
