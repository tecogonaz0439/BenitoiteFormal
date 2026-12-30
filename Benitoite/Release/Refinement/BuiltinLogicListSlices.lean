import Benitoite.Release.Refinement.BuiltinLogicListSlots

/-! # 有限な論理補題の健全性: 部分リストと要素の取り出しの候補 -/
namespace Benitoite.Release.Refinement
namespace BuiltinSchema

theorem listSliceLengthCandidates_sound_at (x a b : Term)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (listSliceLengthPredicate x a b)).interpret ι η = true := by
  rw [listSliceLengthPredicate]
  apply implies_sound_at ν η
  intro h
  have hg : 0 ≤ integerAs ι η (termBind ν a) ∧
      integerAs ι η (termBind ν a) ≤ integerAs ι η (termBind ν b) ∧
      integerAs ι η (termBind ν b) ≤
        ((listSlotsOf (observeAs ι η .list (termBind ν x))).length : Int) := by
    simpa [predBind, Pred.interpret, Pred.atomValue, Bool.and_eq_true, decide_eq_true_eq,
      integerAs_bind_add, integerAs_bind_neg, integerAs_bind_integer,
      integerAs_integer_zero, termBind_measure, integerAs_measure_listLength] using h
  simp only [predBind, Pred.interpret, Pred.atomValue, decide_eq_true_eq,
    termBind_measure, integerAs_measure_listSliceTerm, integerAs_bind_add,
    integerAs_bind_neg, integerAs_bind_integer, integerAs_integer_zero]
  have hcond : (0 ≤ integerAs ι η (termBind ν a) ∧
      integerAs ι η (termBind ν a) ≤ integerAs ι η (termBind ν b) ∧
      integerAs ι η (termBind ν b) ≤
        ((listSlotsOf (observeAs ι η .list (termBind ν x))).length : Int)) := hg
  simp [hcond]
  omega

theorem listAtSliceCandidates_sound_at (sort : «Sort»)
    (data : Option (DataName × ErasedTyList)) (cs : List ConName)
    (x a b i : Term) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (listAtSlicePredicate data sort cs x a b i)).interpret ι η = true := by
  rw [listAtSlicePredicate]
  apply implies_sound_at ν η
  intro h
  let va : Int := integerAs ι η (termBind ν a)
  let vb : Int := integerAs ι η (termBind ν b)
  let vi : Int := integerAs ι η (termBind ν i)
  let xs : List (Option Observation) :=
    listSlotsOf (observeAs ι η .list (termBind ν x))
  have hg : 0 ≤ va ∧ va ≤ vb ∧ vb ≤ (xs.length : Int) ∧ 0 ≤ vi ∧ vi < vb + (-va) := by
    simpa [predBind, Pred.interpret, Pred.atomValue, Bool.and_eq_true, decide_eq_true_eq,
      integerAs_bind_add, integerAs_bind_neg, integerAs_bind_integer,
      integerAs_integer_zero, termBind_measure, integerAs_measure_listLength,
      integerAs_add_term, integerAs_neg_term, va, vb, vi, xs] using h
  have hva : 0 ≤ va := hg.1
  have hvb : va ≤ vb := hg.2.1
  have hvbLen : vb ≤ (xs.length : Int) := hg.2.2.1
  have hvi0 : 0 ≤ vi := hg.2.2.2.1
  have hvil : vi < vb - va := by omega
  -- unfold conclusion
  rw [fieldRelation_bind]
  let inner := termBind ν (listSliceTerm x (stableInteger a) (stableInteger b))
  let leftTerm := Term.app (.builtin .listAt) (listAtSig sort data)
    [some inner, some (stableInteger (termBind ν i))]
  let rightTerm := Term.app (.builtin .listAt) (listAtSig sort data)
    [termBind? ν x, some (.add (termBind ν a) (termBind ν i))]
  have hleft_eq : termBind ν (listAtTerm sort
      (listSliceTerm x (stableInteger a) (stableInteger b)) (stableInteger i) data) = leftTerm := by
    simp [listAtTerm, leftTerm, inner, termBind_app, bindSlots, slotBind,
      termBind?_listSliceTerm, termBind?_stableInteger]
  have hright_eq : termBind ν (listAtTerm sort x (.add a i) data) = rightTerm := by
    simp [listAtTerm, rightTerm, termBind_app, bindSlots, slotBind, termBind?_add]
  rw [hleft_eq, hright_eq]
  have hleft : leftTerm.interpret ι η =
      some (listAtSlotResult ι η sort (some inner) (some (stableInteger (termBind ν i)))) :=
    interpret_listAt_slots (ι := ι) (η := η) sort data (some inner) (some (stableInteger (termBind ν i)))
  have hright : rightTerm.interpret ι η =
      some (listAtSlotResult ι η sort (termBind? ν x)
        (some (.add (termBind ν a) (termBind ν i)))) :=
    interpret_listAt_slots (ι := ι) (η := η) sort data (termBind? ν x)
      (some (.add (termBind ν a) (termBind ν i)))
  have hin : inner.interpret ι η =
      some (listSliceSlotResult ι η (termBind? ν x)
        (some (stableInteger (termBind ν a))) (some (stableInteger (termBind ν b)))) := by
    rw [show inner = Term.app (.builtin .listSlice) listSliceSig
      [termBind? ν x, some (stableInteger (termBind ν a)),
       some (stableInteger (termBind ν b))] by
        simp [inner, termBind_listSliceTerm, termBind?_stableInteger]]
    exact interpret_listSlice_slots (ι := ι) (η := η)
      (sx := termBind? ν x) (sa := some (stableInteger (termBind ν a)))
      (sb := some (stableInteger (termBind ν b)))
  have hsame : listAtSlotResult ι η sort (some inner) (some (stableInteger (termBind ν i))) =
      listAtSlotResult ι η sort (termBind? ν x)
        (some (.add (termBind ν a) (termBind ν i))) := by
    cases hx : termBind? ν x with
    | none =>
      have hterm : termBind ν x = .integer 0 := by simp [termBind, hx]
      have hin0 : inner.interpret ι η = some (.listValue []) := by
        have hh := hin
        simp only [hx, listSliceSlotResult] at hh
        simpa [inner] using hh
      have hobs : observeAs ι η .list inner = .listValue [] :=
        observeAs_list_of_interpret (ι := ι) (η := η) hin0
      simp only [listAtSlotResult, hobs, listSlotsOf, List.length_nil]
      have hcondF : ¬ (0 ≤ integerAs ι η (stableInteger (termBind ν i)) ∧
          integerAs ι η (stableInteger (termBind ν i)) < (0 : Int)) := by
        have hiz : integerAs ι η (stableInteger (termBind ν i)) = vi := by simp [vi, integerAs_stableInteger]
        omega
      simp [hcondF]
    | some x' =>
      have hterm : termBind ν x = x' := by simp [termBind, hx]
      have hxs : xs = listSlotsOf (observeAs ι η .list x') := by simp [xs, hterm]
      have hinx : inner.interpret ι η =
          some (listSliceSlotResult ι η (some x')
            (some (stableInteger (termBind ν a))) (some (stableInteger (termBind ν b)))) := by
        simpa [inner, hx] using hin
      have hc : 0 ≤ va ∧ va ≤ vb ∧ vb ≤ (xs.length : Int) := ⟨hva, hvb, hvbLen⟩
      have hc' : 0 ≤ va ∧ va ≤ vb ∧ vb ≤
          ((listSlotsOf (observeAs ι η .list x')).length : Int) := by
        simpa [hxs] using hc
      have hres : listSliceSlotResult ι η (some x')
          (some (stableInteger (termBind ν a))) (some (stableInteger (termBind ν b))) =
          .listValue ((xs.drop va.toNat).take (vb - va).toNat) := by
        simp only [listSliceSlotResult, integerAs_stableInteger]
        rw [if_pos hc']
        rw [hxs]
      have hinL : inner.interpret ι η = some (.listValue ((xs.drop va.toNat).take (vb - va).toNat)) := by
        rw [hinx, hres]
      have hobs : observeAs ι η .list inner =
          .listValue ((xs.drop va.toNat).take (vb - va).toNat) :=
        observeAs_list_of_interpret (ι := ι) (η := η) hinL
      have hvi_stable : integerAs ι η (stableInteger (termBind ν i)) = vi := by
        simp [vi, integerAs_stableInteger]
      have hadd_i : integerAs ι η (.add (termBind ν a) (termBind ν i)) = va + vi := by
        simp [va, vi, integerAs_add_term]
      have hleftIndex : 0 ≤ vi ∧ vi <
          ((listSlotsOf (observeAs ι η .list inner)).length : Int) := by
        rw [hobs]
        simp only [listSlotsOf]
        have hlen := length_take_drop_of_bounds xs ⟨hva, hvb, hvbLen⟩
        constructor
        · exact hvi0
        · rw [hlen]; exact hvil
      have hrightIndex : 0 ≤ va + vi ∧ va + vi < (xs.length : Int) := by
        constructor <;> omega
      have hlook : (((xs.drop va.toNat).take (vb - va).toNat)[vi.toNat]?) =
          xs[(va + vi).toNat]? :=
        getElem?_take_drop_of_bounds xs ⟨hva, hvb, hvbLen, hvi0, hvil⟩
      have hleftEq : listAtSlotResult ι η sort (some inner) (some (stableInteger (termBind ν i))) =
          listAtSlotResult ι η sort (some x') (some (.add (termBind ν a) (termBind ν i))) := by
        simp only [listAtSlotResult]
        rw [hobs]
        rw [show listSlotsOf (observeAs ι η .list x') = xs by simpa [xs, hterm]]
        rw [hvi_stable, hadd_i]
        have hcondL : 0 ≤ vi ∧ vi < ((listSlotsOf (.listValue ((xs.drop va.toNat).take (vb - va).toNat))).length : Int) := by
          have h1 := hleftIndex
          rw [hobs] at h1
          simpa only [listSlotsOf] using h1
        have hcondR : 0 ≤ va + vi ∧ va + vi < (xs.length : Int) := hrightIndex
        simp only [hcondL, hcondR, and_self, ite_true]
        rw [show listSlotsOf (.listValue ((xs.drop va.toNat).take (vb - va).toNat)) =
            ((xs.drop va.toNat).take (vb - va).toNat) from rfl]
        rw [hlook]
      simpa [hx] using hleftEq
  have hboth : leftTerm.interpret ι η = rightTerm.interpret ι η := by
    rw [hleft, hright, hsame]
  -- prove fieldRelation via observeAs equality from hboth
  have hrel : (fieldRelation sort cs none leftTerm rightTerm).interpret ι η = true := by
    apply fieldRelation_of_observeAs_eq
    · intro _
      simp only [observeAs, hboth]
    · intro m _
      simp [integerAs_eq_integerD, Term.interpret, hboth]
    · intro hsort
      subst hsort
      -- both are apps, dataSeeG reduces to normalizeData of interpret
      simp [dataSeeG, dataViewG, dataSeeView, leftTerm, rightTerm, hboth]
  exact hrel

theorem listSliceWholeCandidates_sound_at (x : Term)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (listSliceWholePredicate x)).interpret ι η = true := by
  unfold listSliceWholePredicate
  have hboth := observeAs_list_sliceWhole (ι := ι) (η := η) x ν
  simp [predBind, Pred.interpret, Pred.atomValue, hboth, Observation.structEq_refl]

end BuiltinSchema

end Benitoite.Release.Refinement
