import Benitoite.Release.Refinement.Le
import Benitoite.Release.Refinement.ContextClaims

/-!
# 核の照会の範囲

値の判断 `V_Sub`・`C_Sub`・`V_Refine` と `CaptureOk.mk` の照会は、文脈の主張 `Γ.claims` に、正当化した主張の列 `vs` の
主張を足した範囲 `Ctx.scope P Γ vs` で行う。表はまだ空である（5a-3.3 で `P.logic` にする）。
-/

namespace Benitoite.Release.Refinement

/-- 主張を足した範囲。 -/
def ResultScope.withClaims (A : ResultScope) (cs : List (Term × Ty)) : ResultScope :=
  { A with typed := cs ++ A.typed }

/-- 正当化した主張の要素（値・項・型付けの型・主張の型）。 -/
structure VClaim where
  v : Val
  t : Term
  d : Ty
  c : Ty

def VClaim.claims (vs : List VClaim) : List (Term × Ty) := vs.map (fun x => (x.t, x.c))

/-- 核の照会の大域の範囲。 -/
def Ctx.scope (P : Program) (Γ : Ctx) (vs : List VClaim) : ResultScope :=
  (⟨P.logic.map Prod.fst, none, Γ.claims⟩ : ResultScope).withClaims (VClaim.claims vs)

theorem Ctx.scope_empty_le (P : Program) (Γ : Ctx) (vs : List VClaim) : ScopeLe .empty (Ctx.scope P Γ vs) :=
  ScopeLe.empty _

theorem Ctx.claimsFrom_mem {k : Nat} {Γ : Ctx} {t : Term} {a : Ty} (h : (t, a) ∈ Ctx.claimsFrom k Γ) :
    ∃ i, t = .var (k + i) ∧ Γ[i]? = some (some a) := by
  induction Γ generalizing k with
  | nil => cases h
  | cons o Γ ih =>
    cases o with
    | none =>
      obtain ⟨i, rfl, hi⟩ := ih (k := k+1) h
      exact ⟨i+1, by rw [show k + (i+1) = k+1+i by omega], by simpa using hi⟩
    | some b =>
      simp only [Ctx.claimsFrom, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, rfl, hi⟩ := ih (k := k+1) h
        exact ⟨i+1, by rw [show k + (i+1) = k+1+i by omega], by simpa using hi⟩

theorem Ctx.mem_claimsFrom {k : Nat} {Γ : Ctx} {i : Nat} {a : Ty} (h : Γ[i]? = some (some a)) :
    (Term.var (k + i), a) ∈ Ctx.claimsFrom k Γ := by
  induction Γ generalizing k i with
  | nil => cases h
  | cons o Γ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Ctx.claimsFrom]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have hh := ih (k := k+1) h
      rw [show k + 1 + i = k + (i+1) by omega] at hh
      cases o <;> simp only [Ctx.claimsFrom, List.mem_cons] <;> first | exact hh | exact .inr hh

theorem Ty.ordinary_of_closedObs {a : Ty} (h : a.closedObs = true) : Ordinary a := by
  intro b t e hc
  cases a with
  | refined a p =>
    simp only [Ty.closedObs, Bool.and_eq_true] at h
    exact Ty.ordinary_of_closedObs h.1 b t e (by simpa only [Ty.core] using hc)
  | cont => simp [Ty.closedObs] at h
  | _ => simp [Ty.core] at hc

end Benitoite.Release.Refinement
