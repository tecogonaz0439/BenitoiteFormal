import Benitoite.Release.Refinement.Le

/-! 型付けの仮定の二つの読み。 -/
namespace Benitoite.Release.Refinement

/-! ## 読みと仮定 -/

/-- 型の読み。`runtime` は担い手の事実を仮定し、`math` は仮定しない。 -/
inductive Reading where
  | runtime
  | math
  deriving DecidableEq

/-- 読みごとの担い手の事実。 -/
def Reading.carrier : Reading → Ty → List Pred
  | .runtime, a => a.carrierFacts
  | .math, _ => []

/-- 読みごとの型の仮定（`Ty.assume` の担い手の事実を読みで替えたもの）。 -/
def Ty.assumeWith (r : Reading) (a : Ty) : List Pred := match a.core with
  | .cont _ _ _ => []
  | _ => r.carrier a ++ a.refinementPredicates

theorem Ty.assumeWith_runtime (a : Ty) : a.assumeWith .runtime = a.assume := by
  unfold Ty.assumeWith Ty.assume
  generalize a.core = c
  cases c <;> rfl

/-- 数学の読みの型の仮定は、実行時の読みの仮定に含まれる。 -/
theorem Ty.assumeWith_math_subset (a : Ty) : ∀ p ∈ a.assumeWith .math, p ∈ a.assume := by
  intro p hp
  rw [← Ty.assumeWith_runtime]
  unfold Ty.assumeWith at hp ⊢
  generalize a.core = c at hp ⊢
  cases c <;> simp_all [Reading.carrier]

/-- 継続の型でなければ、数学の読みの型の仮定は篩だけである。 -/
theorem Ty.assumeWith_math_ordinary {a : Ty} (ho : a.Ordinary) : a.assumeWith .math = a.refinementPredicates := by
  unfold Ty.assumeWith
  cases hc : a.core <;> simp [Reading.carrier]
  exact False.elim (ho _ _ _ hc)

/-- 読みごとの文脈の事実（`Ctx.facts` の型の仮定を読みで替えたもの）。 -/
def Ctx.factsWith (r : Reading) (Γ : Ctx) : List Pred :=
  (Γ.zipIdx).flatMap fun (a, i) =>
    match a with
    | none => []
    | some a => (a.assumeWith r).map (fun p => p.open (.var i))

theorem Ctx.factsWith_runtime (Γ : Ctx) : Γ.factsWith .runtime = Γ.facts := by
  unfold Ctx.factsWith Ctx.facts
  congr 1

/-- 数学の読みの文脈の事実は、実行時の読みの事実に含まれる。 -/
theorem Ctx.factsWith_math_subset (Γ : Ctx) : ∀ p ∈ Γ.factsWith .math, p ∈ Γ.facts := by
  intro p hp
  rw [← Ctx.factsWith_runtime]
  simp only [Ctx.factsWith, List.mem_flatMap] at hp ⊢
  obtain ⟨⟨a, i⟩, hmem, hp⟩ := hp
  refine ⟨(a, i), hmem, ?_⟩
  cases a with
  | none => simp at hp
  | some a =>
    simp only [List.mem_map] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨q, ?_, rfl⟩
    rw [Ty.assumeWith_runtime]
    exact Ty.assumeWith_math_subset a q hq

/-- 読みごとの部分型の仮定（`assumptions` の版）。 -/
def assumptionsWith (r : Reading) (Γ : Ctx) (Φ : List Pred) (a : Ty) : List Pred :=
  a.assumeWith r ++ (Γ.factsWith r ++ Φ).map Pred.lift

theorem assumptionsWith_runtime (Γ : Ctx) (Φ : List Pred) (a : Ty) :
    assumptionsWith .runtime Γ Φ a = assumptions Γ Φ a := by
  simp only [assumptionsWith, assumptions, Ty.assumeWith_runtime, Ctx.factsWith_runtime]

theorem assumptionsWith_math_subset (Γ : Ctx) (Φ : List Pred) (a : Ty) :
    ∀ p ∈ assumptionsWith .math Γ Φ a, p ∈ assumptions Γ Φ a := by
  intro p hp
  simp only [assumptionsWith, assumptions, List.mem_append, List.mem_map] at hp ⊢
  rcases hp with hp | ⟨q, hq | hq, rfl⟩
  · exact .inl (Ty.assumeWith_math_subset a p hp)
  · exact .inr ⟨q, .inl (Ctx.factsWith_math_subset Γ q hq), rfl⟩
  · exact .inr ⟨q, .inr hq, rfl⟩


theorem Ctx.factsWith_subset (r : Reading) (Γ : Ctx) : ∀ p ∈ Γ.factsWith r, p ∈ Γ.facts := by
  cases r
  · intro p hp; rwa [Ctx.factsWith_runtime] at hp
  · exact Ctx.factsWith_math_subset Γ

theorem Ctx.factsWith_append_subset (r : Reading) (Γ : Ctx) (Φ : List Pred) :
    ∀ p ∈ Γ.factsWith r ++ Φ, p ∈ Γ.facts ++ Φ := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact List.mem_append.mpr (.inl (Ctx.factsWith_subset r Γ p h))
  · exact List.mem_append.mpr (.inr h)

theorem assumptionsWith_subset (r : Reading) (Γ : Ctx) (Φ : List Pred) (a : Ty) :
    ∀ p ∈ assumptionsWith r Γ Φ a, p ∈ assumptions Γ Φ a := by
  cases r
  · intro p hp; rwa [assumptionsWith_runtime] at hp
  · exact assumptionsWith_math_subset Γ Φ a

theorem assumptionsWith_cons_subset (r : Reading) (Γ : Ctx) (Φ : List Pred) (a : Ty) (p : Pred) :
    ∀ x ∈ p :: assumptionsWith r Γ Φ a, x ∈ p :: assumptions Γ Φ a := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (assumptionsWith_subset r Γ Φ a x h)

end Benitoite.Release.Refinement
