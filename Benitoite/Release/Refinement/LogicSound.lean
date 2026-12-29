import Benitoite.Release.Refinement.Logic
import Benitoite.Release.Refinement.FieldAtomSound

namespace Benitoite.Release.Refinement

/-- 導出の各規則の健全性。前提の `ι`・`η` の条件を使わない規則だけを持つ今の論理では、全ての `ι`・`η` で
述べられる。 -/
private theorem Entails.sound_all {L A S} {Φ : List Pred} {p : Pred} (h : Entails L A S Φ p) :
    ∀ η : ObservationEnvModel, (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true := by
  induction h with
  | hyp h => exact fun _ hm => hm _ h
  | truth => exact fun _ _ => rfl
  | false_elim _ ih => intro η hm; have := ih η hm; simp [Pred.interpret, Pred.atomValue] at this
  | and_intro _ _ ih₁ ih₂ => intro η hm; simp [Pred.interpret, ih₁ η hm, ih₂ η hm]
  | and_left _ ih => intro η hm; have ht := ih η hm; simp only [Pred.interpret, Bool.and_eq_true] at ht; exact ht.1
  | and_right _ ih => intro η hm; have ht := ih η hm; simp only [Pred.interpret, Bool.and_eq_true] at ht; exact ht.2
  | or_left _ ih => intro η hm; simp [Pred.interpret, ih η hm]
  | or_right _ ih => intro η hm; simp [Pred.interpret, ih η hm]
  | @or_elim Φ p q r _ _ _ ih₀ ih₁ ih₂ =>
    intro η hm
    have hm' (s : Pred) (hs : s.interpret ι η = true) : ∀ t ∈ s::Φ, t.interpret ι η = true := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact hm _ ht
    have ht := ih₀ η hm
    simp only [Pred.interpret, Bool.or_eq_true] at ht
    rcases ht with hp | hq
    · exact ih₁ η (hm' p hp)
    · exact ih₂ η (hm' q hq)
  | @not_intro Φ p _ ih =>
    intro η hm
    cases hp : p.interpret ι η with
    | false => simp [Pred.interpret, hp]
    | true =>
      have hf := ih η (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hm _ hq)
      simp [Pred.interpret, Pred.atomValue] at hf
  | not_elim _ _ ih₁ ih₂ =>
    intro η hm
    have := ih₂ η hm
    simp [Pred.interpret, ih₁ η hm] at this
  | not_not_elim _ ih => intro η hm; simpa [Pred.interpret] using ih η hm
  | eq_refl => intro η _; simp [Pred.interpret, Pred.atomValue]
  | le_refl => intro η _; simp [Pred.interpret, Pred.atomValue]
  | integer_eq h => intro η _; simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort, h]
  | integer_le h => intro η _; simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort] using h
  | integer_lt h => intro η _; simpa [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, Observation.sort] using h
  | closed hw hs he =>
    intro η _
    rw [Pred.interpret_closed hw η]
    exact Pred.evalClosed_sound hw hs he
  | measured ha hb oa ob =>
    intro η _
    have hai := (Term.interpret_closed (ι := ι) ha η).trans (oa ι)
    have hbi := (Term.interpret_closed (ι := ι) hb η).trans (ob ι)
    simp [Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, hai, hbi]
  | fieldAtom atom _ _ ih₁ ih₂ =>
    intro η hm
    exact (atom.sound η (ih₁ η hm)).symm.trans (ih₂ η hm)
  | checkedAt ν _ _ hc _ ih =>
    intro η hm
    exact CertificateKernel.implication_sound_at hc ν η (ReflectLeavesHold.noRows _ _ _ ι ν η) (ih η hm)

/-- 導出の健全性。定義の表が整礎で、使える記号の結果の篩が標準のモデルで成り立つとき、標準のモデルと一致する
全ての記号の意味と、sort の表に合う全ての環境で、仮定が真なら結論も真である。 -/
theorem Entails.sound {L A S Φ p} (_hL : L.WellFounded) (_hA : L.ResultsHold A.allowed)
    (h : Entails L A S Φ p) :
    ∀ ι : SymbolModel, ι.Standard L → ∀ η : ObservationEnvModel, η.WellSorted ι S →
      (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun _ _ η _ hm => h.sound_all η hm

/-- 定義の表が空で、sort の表が空の導出の健全性（今の論理の全ての導出）。 -/
theorem Entails.sound_nil {A Φ p} (h : Entails [] A [] Φ p) :
    ∀ η : ObservationEnvModel, (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun η hm => h.sound LogicDefs.wellFounded_nil (LogicDefs.resultsHold_nil _) ι (SymbolModel.standard_nil ι) η
    (ObservationEnvModel.wellSorted_nil ι η) hm

/-- 定義の表が空の導出の健全性を、sort の表に合う環境で述べる。 -/
theorem Entails.sound_sorted {A S Φ p} (h : Entails [] A S Φ p) :
    ∀ η : ObservationEnvModel, η.WellSorted ι S →
      (∀ q ∈ Φ, q.interpret ι η = true) → p.interpret ι η = true :=
  fun η hw hm => h.sound LogicDefs.wellFounded_nil (LogicDefs.resultsHold_nil _) ι (SymbolModel.standard_nil ι) η
    hw hm

end Benitoite.Release.Refinement
