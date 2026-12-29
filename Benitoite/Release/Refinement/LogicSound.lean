import Benitoite.Release.Refinement.Logic
import Benitoite.Release.Refinement.FieldAtomSound
import Benitoite.Release.Refinement.ScopeLeaves

namespace Benitoite.Release.Refinement

/-- 導出の各規則の健全性。導出の帰納法は記号の意味と環境を変えないので、`ι`・`η` と葉の行の前提を外で一度受ける。 -/
private theorem Entails.sound_all {L A S} {Φ : List Pred} {p : Pred} {η : ObservationEnvModel}
    (hK : ScopeLeaves L A S ι η) (h : Entails L A S Φ p) :
    (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true := by
  induction h with
  | hyp h => exact fun hm => hm _ h
  | truth => exact fun _ => rfl
  | false_elim _ ih => intro hm; have := ih hm; simp [Pred.interpret, Pred.atomValue] at this
  | and_intro _ _ ih₁ ih₂ => intro hm; simp [Pred.interpret, ih₁ hm, ih₂ hm]
  | and_left _ ih => intro hm; have ht := ih hm; simp only [Pred.interpret, Bool.and_eq_true] at ht; exact ht.1
  | and_right _ ih => intro hm; have ht := ih hm; simp only [Pred.interpret, Bool.and_eq_true] at ht; exact ht.2
  | or_left _ ih => intro hm; simp [Pred.interpret, ih hm]
  | or_right _ ih => intro hm; simp [Pred.interpret, ih hm]
  | @or_elim Φ p q r _ _ _ ih₀ ih₁ ih₂ =>
    intro hm
    have hm' (s : Pred) (hs : s.interpret ι η = true) : ∀ t ∈ s::Φ, t.interpret ι η = true := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact hm _ ht
    have ht := ih₀ hm
    simp only [Pred.interpret, Bool.or_eq_true] at ht
    rcases ht with hp | hq
    · exact ih₁ (hm' p hp)
    · exact ih₂ (hm' q hq)
  | @not_intro Φ p _ ih =>
    intro hm
    cases hp : p.interpret ι η with
    | false => simp [Pred.interpret, hp]
    | true =>
      have hf := ih (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hm _ hq)
      simp [Pred.interpret, Pred.atomValue] at hf
  | not_elim _ _ ih₁ ih₂ =>
    intro hm
    have := ih₂ hm
    simp [Pred.interpret, ih₁ hm] at this
  | not_not_elim _ ih => intro hm; simpa [Pred.interpret] using ih hm
  | eq_refl => intro _; simp [Pred.interpret, Pred.atomValue]
  | le_refl => intro _; simp [Pred.interpret, Pred.atomValue]
  | integer_eq h => intro _; simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort, h]
  | integer_le h => intro _; simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort] using h
  | integer_lt h => intro _; simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort] using h
  | closed hw hs he =>
    intro _
    rw [Pred.interpret_closed hw η]
    exact Pred.evalClosed_sound hw hs he
  | measured ha hb oa ob =>
    intro _
    have hai := (Term.interpret_closed (ι := ι) ha η).trans (oa ι)
    have hbi := (Term.interpret_closed (ι := ι) hb η).trans (ob ι)
    simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, hai, hbi]
  | fieldAtom atom _ _ ih₁ ih₂ =>
    intro hm
    exact (atom.sound η (ih₁ hm)).symm.trans (ih₂ hm)
  | checkedAt ν hs hl hc _ ih =>
    intro hm
    exact CertificateKernel.implication_sound_at hc ν η (hK _ _ ν hl hs) (ih hm)

/-- 導出の健全性。導出の中の全ての検査の範囲で葉の行の実例が成り立つ（`ScopeLeaves`）とき、仮定が真なら結論も真で
ある。 -/
theorem Entails.sound {L A S Φ p} (h : Entails L A S Φ p) :
    ∀ ι : SymbolModel, ∀ η : ObservationEnvModel, ScopeLeaves L A S ι η →
      (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun _ _ hK hm => h.sound_all hK hm

/-- 定義の表が空で、sort の表が空の導出の健全性（今の論理の全ての導出）。 -/
theorem Entails.sound_nil {A Φ p} (h : Entails [] A [] Φ p) :
    ∀ η : ObservationEnvModel, (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun η hm => h.sound ι η (ScopeLeaves.nil A [] ι η) hm

/-- 定義の表が空の導出の健全性を、sort の表に合う環境で述べる。 -/
theorem Entails.sound_sorted {A S Φ p} (h : Entails [] A S Φ p) :
    ∀ η : ObservationEnvModel, η.WellSorted ι S →
      (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun η _ hm => h.sound ι η (ScopeLeaves.nil A S ι η) hm

end Benitoite.Release.Refinement
