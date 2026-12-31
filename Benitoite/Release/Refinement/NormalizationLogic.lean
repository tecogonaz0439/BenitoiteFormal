import Benitoite.Release.Refinement.CarrierFacts
import Benitoite.Release.Refinement.Logic

namespace Benitoite.Release.Refinement

theorem Entails.conjuncts {L A Ξ p} (h : Entails L A S Ξ p) : ∀ q ∈ p.conjuncts, Entails L A S Ξ q := by
  cases p with
  | truth => intro q hq; cases hq
  | and p q =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact Entails.conjuncts (.and_left h) r hr
    · exact Entails.conjuncts (.and_right h) r hr
  | _ => intro q hq; cases List.mem_singleton.mp hq; exact h

theorem Entails.of_conjuncts {L A Ξ p} (h : ∀ q ∈ p.conjuncts, Entails L A S Ξ q) : Entails L A S Ξ p := by
  cases p with
  | truth => exact .truth
  | and p q =>
    exact .and_intro
      (Entails.of_conjuncts (fun r hr => h r (List.mem_append_left _ hr)))
      (Entails.of_conjuncts (fun r hr => h r (List.mem_append_right _ hr)))
  | _ => exact h _ List.mem_cons_self

theorem Ty.entails_assume_iff {L A} (Ξ : List Pred) (a : Ty) (ho : a.Ordinary) :
    (∀ p ∈ a.assume, Entails L A S Ξ p) ↔
      (∀ p ∈ a.carrierFacts, Entails L A S Ξ p) ∧
      (∀ p ∈ a.refinementPredicates, Entails L A S Ξ p) := by
  rw [Ty.assume_eq_carrier_append ho]
  simp only [List.mem_append, or_imp, forall_and]

theorem Ty.assume_of_norm_eq {L A} {a b : Ty} (he : a.norm = b.norm) (Ξ : List Pred)
    (ha : ∀ p ∈ a.assume, Entails L A S Ξ p) :
    ∀ p ∈ b.assume, Entails L A S Ξ p := by
  have hassume : a.assume = b.assume := by
    rw [← Ty.assume_norm a, he, Ty.assume_norm]
  rwa [hassume] at ha

end Benitoite.Release.Refinement
