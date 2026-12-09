import Benitoite.Release.Refinement.ValueSlotSyntax
import Benitoite.Release.Refinement.FieldAtomSound
import Benitoite.Release.Refinement.CertificateKernelBind
import Benitoite.Release.Refinement.ConjunctionMeaning

namespace Benitoite.Release.Refinement.ValueSlot

theorem measured_sound {s m a b ν η} (hm : measured s m = true)
    (h : (predBind ν (fieldRelation s [] none a b)).interpret η = true) :
    integerAs η (termBind ν (.measure m a)) = integerAs η (termBind ν (.measure m b)) := by
  cases s <;> cases m <;>
    simp_all [measured, fieldRelation, predBind, Pred.interpret, Pred.atomValue, decide_eq_true_eq]

theorem measured_sound_cs {s cs m a b ν η} (hm : measured s m = true)
    (h : (predBind ν (fieldRelation s cs none a b)).interpret η = true) :
    integerAs η (termBind ν (.measure m a)) = integerAs η (termBind ν (.measure m b)) := by
  have hn : s ≠ .data := by cases s <;> cases m <;> simp_all [measured]
  apply measured_sound hm
  cases s <;> first | exact h | contradiction

theorem integerPosition_sound {s cs i u t ν η} (hp : integerPosition s i t = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret η = true) :
    integerAs η (termBind ν t) = integerAs η (termBind ν (replaceTerm i u t)) := by
  unfold integerPosition at hp
  split at hp
  · rw [replaceTerm_free (by assumption)]
  · cases t with
    | var j =>
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true hp
        simpa [replaceTerm, termBind_var, image, fieldRelation, predBind, Pred.interpret,
          Pred.atomValue, decide_eq_true_eq] using hr
    | measure m a =>
        cases a with
        | var j =>
            simp only [Bool.and_eq_true] at hp
            obtain ⟨hj,hm⟩ := hp
            have he : j = i := of_decide_eq_true hj
            subst j
            simpa [replaceTerm, termBind_measure, termBind_var, image] using measured_sound_cs hm hr
        | _ => cases hp
    | add a b =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨ha,hb⟩ := hp
        have aeq := integerPosition_sound ha hr
        have beq := integerPosition_sound hb hr
        simp only [replaceTerm, termBind_add, integerAs_eq_integerD, Term.interpret, Observation.integerD] at aeq beq ⊢
        rw [aeq,beq]
    | neg a =>
        have he := integerPosition_sound hp hr
        simpa only [replaceTerm, termBind_neg, integerAs_eq_integerD, Term.interpret, Observation.integerD] using congrArg (fun x : Int => -x) he
    | scale k a =>
        have he := integerPosition_sound hp hr
        simpa only [replaceTerm, termBind_scale, integerAs_eq_integerD, Term.interpret, Observation.integerD] using congrArg (fun x : Int => k * x) he
    | _ => cases hp
  termination_by t

theorem directPosition_relation {s cs i u t ν η} (hp : directPosition i t = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret η = true) :
    (fieldRelation s cs none (termBind ν t) (termBind ν (replaceTerm i u t))).interpret η = true := by
  simp only [directPosition, Bool.or_eq_true] at hp
  rcases hp with hf | hv
  · rw [replaceTerm_free hf]
    exact fieldRelation_refl_interpret _ _ _ _
  · cases t <;> simp only [Bool.false_eq_true] at hv
    rename_i j
    have he : j = i := of_decide_eq_true hv
    subst j
    simpa [replaceTerm, termBind_var, image, fieldRelation_bind] using hr

/-- 構文上の全true入力で、任意の置換と解釈の下で層の真偽を保つ。 -/
theorem retainableAt_sound {s cs i u p ν η} (hp : retainableAt s cs i p = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret η = true) :
    (predBind ν p).interpret η = (predBind ν (replacePred i u p)).interpret η := by
  unfold retainableAt at hp
  split at hp
  · rw [replacePred_free (by assumption)]
  · cases p with
    | eq a b | le a b | lt a b =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨ha,hb⟩ := hp
        have hea := integerPosition_sound ha hr
        have heb := integerPosition_sound hb hr
        simp only [replacePred, predBind, Pred.interpret, Pred.atomValue]
        rw [hea,heb]
        rfl
    | compare r op a b =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hab,hb⟩ := hp
        obtain ⟨hs,ha⟩ := hab
        obtain ⟨rfl,scalar⟩ := of_decide_eq_true hs
        have ea := FieldAtom.sound (.compareLeft scalar op (termBind ν b)) η (directPosition_relation ha hr)
        have eb := FieldAtom.sound (.compareRight scalar op (termBind ν (replaceTerm i u a))) η (directPosition_relation hb hr)
        exact ea.trans eb
    | charactersIn t lo hi =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hs,ht⟩ := hp
        have he : s = .string := of_decide_eq_true hs
        subst s
        exact FieldAtom.sound (.charactersIn lo hi) η (directPosition_relation ht hr)
    | floatClass w c t =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hs,ht⟩ := hp
        cases w <;> simp only [decide_eq_true_eq] at hs <;> subst s
        · exact FieldAtom.sound (.floatClass .binary32 c) η (directPosition_relation ht hr)
        · exact FieldAtom.sound (.floatClass .binary64 c) η (directPosition_relation ht hr)
    | constructorIs t c =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hs,ht⟩ := hp
        obtain ⟨rfl,hc⟩ := of_decide_eq_true hs
        exact FieldAtom.sound (.constructorIs c hc) η (directPosition_relation ht hr)
    | and p q | or p q =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hp,hq⟩ := hp
        have ep := retainableAt_sound hp hr
        have eq := retainableAt_sound hq hr
        simp only [replacePred, predBind, Pred.interpret] at *
        rw [ep,eq]
    | not p =>
        have he := retainableAt_sound hp hr
        simpa only [replacePred, predBind, Pred.interpret] using congrArg Bool.not he
    | _ => cases hp
  termination_by p

theorem hasPremise_sound {facts p ν η} (h : hasPremise facts p = true)
    (hf : ∀ q ∈ facts, (predBind ν q).interpret η = true) :
    (predBind ν p).interpret η = true := by
  apply (Pred.interpret_conjuncts_at p ν η).mpr
  intro atom ha
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp ((List.all_eq_true.mp h) atom ha)
  have heq := (predEq_spec atom q).mp he
  subst atom
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  exact (Pred.interpret_conjuncts_at r ν η).mp (hf r hr) q hq

/-- この検査で使う全ての根拠は、同じ実前提の列と既存の観測関係である。 -/
theorem transferCheck_sound {facts s cs i p u goal ν η}
    (h : transferCheck facts s cs i p u goal = true)
    (hf : ∀ q ∈ facts, (predBind ν q).interpret η = true) :
    (predBind ν goal).interpret η = true := by
  unfold transferCheck at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rw [← (predEq_spec p goal).mp h.2]
    exact hasPremise_sound h.1 hf
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hs⟩,hr⟩,he⟩ := h
    rw [← (predEq_spec (replacePred i u p) goal).mp he]
    rw [← retainableAt_sound hp (hasPremise_sound hr hf)]
    exact hasPremise_sound hs hf

end Benitoite.Release.Refinement.ValueSlot
