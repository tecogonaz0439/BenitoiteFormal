import Benitoite.Release.Refinement.Le
import Benitoite.Release.Refinement.ContextClaims

/-!
# 核の照会の範囲

値の判断 `V_Sub`・`C_Sub`・`V_Refine` と `CaptureOk.mk` の照会は、文脈の主張 `Γ.claims` に、正当化した主張の列 `vs` の
主張を足した範囲 `Ctx.scope P Γ vs` で、プログラムの論理の定義の表 `P.logic` を使って行う。
-/

namespace Benitoite.Release.Refinement

/-- 主張を足した範囲。 -/
def ResultScope.withClaims (A : ResultScope) (cs : List (Term × Ty)) : ResultScope :=
  { A with typed := cs ++ A.typed }

/-- 正当化した主張の要素（観測の像の項・型付けの型・主張の型）。 -/
structure VClaim where
  t : Term
  d : Ty
  c : Ty

def VClaim.claims (vs : List VClaim) : List (Term × Ty) := vs.map (fun x => (x.t, x.c))

/-- 核の照会の大域の範囲。 -/
def Ctx.scope (P : Program) (Γ : Ctx) (vs : List VClaim) : ResultScope :=
  (⟨P.logic.map Prod.fst, none, Γ.claims⟩ : ResultScope).withClaims (VClaim.claims vs)

theorem Ctx.scope_empty_le (P : Program) (Γ : Ctx) (vs : List VClaim) : ScopeLe .empty (Ctx.scope P Γ vs) :=
  ScopeLe.empty _

/-- 主張の列の各要素で、型付けの型 `x.d` が主張の型 `x.c` の部分型であること。部分型は、後ろの列の主張を足した範囲で導く
（列の後ろから順に正当化するので、循環しない）。`x.d.norm = x.c.norm` の場合を含む。 -/
inductive VClaims.SubOk (P : Program) (Γ : Ctx) (Φ : List Pred) : List VClaim → Prop where
  | nil : VClaims.SubOk P Γ Φ []
  | cons {x vs} : Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ x.d x.c → VClaims.SubOk P Γ Φ vs →
      VClaims.SubOk P Γ Φ (x :: vs)

/-- 正規形が同じなら、部分型（`Ty.LeQ.convert`）である。 -/
theorem VClaims.SubOk.of_norm {P : Program} {Γ : Ctx} {Φ : List Pred} :
    ∀ {vs : List VClaim}, (∀ x ∈ vs, x.d.norm = x.c.norm) → VClaims.SubOk P Γ Φ vs
  | [], _ => .nil
  | x :: vs, h => .cons (.convert (h x (.head _))) (VClaims.SubOk.of_norm fun y hy => h y (.tail _ hy))

/-- 要素ごとの写し。各要素の部分型を、後ろの列の写しの範囲へ移せれば、列の全体が移る。 -/
theorem VClaims.SubOk.map {P : Program} {Γ Γ' : Ctx} {Φ Φ' : List Pred} {f : VClaim → VClaim}
    (hf : ∀ x rest, Ty.LeQ P P.logic (Ctx.scope P Γ rest) Γ Φ x.d x.c →
      Ty.LeQ P P.logic (Ctx.scope P Γ' (rest.map f)) Γ' Φ' (f x).d (f x).c) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs → VClaims.SubOk P Γ' Φ' (vs.map f)
  | [], _ => .nil
  | _ :: _, .cons hx hvs => .cons (hf _ _ hx) (VClaims.SubOk.map hf hvs)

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

theorem Ctx.var_mem_claimsFrom {k : Nat} {Γ : Ctx} {i : Nat} {a : Ty} (h : Γ[i]? = some (some a)) :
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
