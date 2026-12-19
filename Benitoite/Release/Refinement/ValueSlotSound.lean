import Benitoite.Release.Refinement.ValueSlotSyntax
import Benitoite.Release.Refinement.FieldAtomSound
import Benitoite.Release.Refinement.CertificateKernelBind
import Benitoite.Release.Refinement.ConjunctionMeaning

namespace Benitoite.Release.Refinement.ValueSlot

theorem measured_sound {s m a b ν η} (hm : measured s m = true)
    (h : (predBind ν (fieldRelation s [] none a b)).interpret ι η = true) :
    integerAs ι η (termBind ν (.measure m a)) = integerAs ι η (termBind ν (.measure m b)) := by
  cases s <;> cases m <;>
    simp_all [measured, fieldRelation, predBind, Pred.interpret, Pred.atomValue, decide_eq_true_eq]

theorem measured_sound_cs {s cs m a b ν η} (hm : measured s m = true)
    (h : (predBind ν (fieldRelation s cs none a b)).interpret ι η = true) :
    integerAs ι η (termBind ν (.measure m a)) = integerAs ι η (termBind ν (.measure m b)) := by
  have hn : s ≠ .data := by cases s <;> cases m <;> simp_all [measured]
  apply measured_sound hm
  cases s <;> first | exact h | contradiction

theorem fieldRelation_data_dataSeeG {cs : List ConName} {i : Nat} {u : Term}
    {ν : ObservationEnv} {η : ObservationEnvModel}
    (hr : (predBind ν (fieldRelation .data cs none (.var i) u)).interpret ι η = true) :
    dataSeeG ι η (termBind ν (.var i)) = dataSeeG ι η (termBind ν u) := by
  rw [fieldRelation_bind] at hr
  simp only [fieldRelation, Pred.interpret, Pred.atomValue, Bool.and_eq_true] at hr
  exact (Observation.structEq_spec _ _).mp hr.2

theorem chainResult_dataSeeG {i : Nat} {u t : Term} {ν : ObservationEnv}
    {η : ObservationEnvModel} (hchain : chainResult i t = some .data)
    (hr : dataSeeG ι η (termBind ν (.var i)) = dataSeeG ι η (termBind ν u)) :
    dataSeeG ι η (termBind ν t) = dataSeeG ι η (termBind ν (replaceTerm i u t)) := by
  cases t with
  | var j =>
    have hj : j = i := by
      by_cases hj : j = i
      · exact hj
      · simp [chainResult, hj] at hchain
    subst hj
    simpa [replaceTerm, image] using hr
  | field r w =>
    have hu : chainResult i w = some .data := by
      cases hc : chainResult i w with
      | none => simp [chainResult, hc] at hchain
      | some s =>
        cases s with
        | data => rfl
        | _ => simp [chainResult, hc] at hchain
    have hrres : r.result = .data := by
      simp only [chainResult, hu] at hchain
      exact Option.some.inj hchain
    calc dataSeeG ι η (termBind ν (.field r w))
        = (dataSeeG ι η (termBind ν w)).projectField r := by
          simp only [termBind_field]
          exact dataSeeG_field_data hrres
      _ = (dataSeeG ι η (termBind ν (replaceTerm i u w))).projectField r := by
          rw [chainResult_dataSeeG hu hr]
      _ = dataSeeG ι η (termBind ν (replaceTerm i u (.field r w))) := by
          simp only [replaceTerm, termBind_field]
          exact (dataSeeG_field_data hrres).symm
  | _ => simp [chainResult] at hchain
  termination_by t

theorem dataPosition_dataSeeG {i : Nat} {u t : Term} {ν : ObservationEnv}
    {η : ObservationEnvModel} (hpos : dataPosition i t = true)
    (hr : dataSeeG ι η (termBind ν (.var i)) = dataSeeG ι η (termBind ν u)) :
    dataSeeG ι η (termBind ν t) = dataSeeG ι η (termBind ν (replaceTerm i u t)) := by
  simp only [dataPosition, Bool.or_eq_true] at hpos
  rcases hpos with hfree | hchain
  · rw [replaceTerm_free hfree]
  · exact chainResult_dataSeeG (of_decide_eq_true hchain) hr

theorem chainResult_observeAs {i : Nat} {u t : Term} {s : «Sort»}
    {ν : ObservationEnv} {η : ObservationEnvModel}
    (hchain : chainResult i t = some s) (hs : s ≠ .data)
    (hr : dataSeeG ι η (termBind ν (.var i)) = dataSeeG ι η (termBind ν u)) :
    observeAs ι η s (termBind ν t) = observeAs ι η s (termBind ν (replaceTerm i u t)) := by
  cases t with
  | var j =>
    by_cases hj : j = i
    · have hsd : s = .data := by
        have h2 : chainResult i (.var j) = some .data := by simp [chainResult, hj]
        rw [h2] at hchain
        exact (Option.some.inj hchain).symm
      exact absurd hsd hs
    · simp [chainResult, hj] at hchain
  | field r w =>
    have hu : chainResult i w = some .data := by
      cases hc : chainResult i w with
      | none => simp [chainResult, hc] at hchain
      | some s' =>
        cases s' with
        | data => rfl
        | _ => simp [chainResult, hc] at hchain
    have hrres : r.result = s := by
      simp only [chainResult, hu] at hchain
      exact Option.some.inj hchain
    have hrne : r.result ≠ .data := fun hh => hs (hrres.symm.trans hh)
    rw [← hrres]
    have hrep : replaceTerm i u (.field r w) = .field r (replaceTerm i u w) := by
      simp [replaceTerm, termBind_field]
    rw [hrep]
    simp only [termBind_field]
    rw [observeAs_field_result hrne, observeAs_field_result hrne,
      chainResult_dataSeeG hu hr]
  | _ => simp [chainResult] at hchain

private theorem alignTo_integer (o : Option Observation) :
    Observation.alignTo (some .integer) o =
      some (.integer (Observation.integerD o)) := by
  cases o with
  | none => rfl
  | some x =>
    cases x <;> simp [Observation.alignTo, Observation.integerD, Observation.default,
      Observation.sort]

private theorem integerAs_app_builtin_slots (b : LogicBuiltin) (hb : b = .intDiv ∨ b = .intMod)
    (s1 s2 : Option Term) :
    integerAs ι η (.app (.builtin b) b.signature [s1, s2]) =
      (match b with
        | .intDiv =>
            let x : Int := match s1 with | none => 0 | some t => integerAs ι η t
            let k : Int := match s2 with | none => 0 | some t => integerAs ι η t
            if k = 0 then 0 else x.tdiv k
        | .intMod =>
            let x : Int := match s1 with | none => 0 | some t => integerAs ι η t
            let k : Int := match s2 with | none => 0 | some t => integerAs ι η t
            if k = 0 then 0 else x.tmod k
        | .listAt | .listSlice => 0) := by
  rcases hb with rfl | rfl
  · cases s1 <;> cases s2
    all_goals
      simp [integerAs_eq_integerD, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
        LogicBuiltin.signature, symArgs, SortSlot.viewSort, SortSlot.resolve,
        alignTo_integer, Observation.default, Observation.integerD, Observation.sort]
    all_goals split <;> simp_all [Observation.integerD, Int.tdiv_zero, Int.tmod_zero]
  · cases s1 <;> cases s2
    all_goals
      simp [integerAs_eq_integerD, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
        LogicBuiltin.signature, symArgs, SortSlot.viewSort, SortSlot.resolve,
        alignTo_integer, Observation.default, Observation.integerD, Observation.sort]
    all_goals split <;> simp_all [Observation.integerD, Int.tdiv_zero, Int.tmod_zero]

private theorem termBind?_image (i : Nat) (u t : Term) :
    termBind? (image i u) t = some (replaceTerm i u t) := by
  cases t <;> rfl

theorem integerPosition_sound {s cs i u t ν η} (hp : integerPosition s i t = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    integerAs ι η (termBind ν t) = integerAs ι η (termBind ν (replaceTerm i u t)) := by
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
        have aeq := integerPosition_sound (ι := ι) ha hr
        have beq := integerPosition_sound (ι := ι) hb hr
        simp only [replaceTerm, termBind_add, integerAs_eq_integerD, Term.interpret, Observation.integerD] at aeq beq ⊢
        rw [aeq,beq]
    | neg a =>
        have he := integerPosition_sound (ι := ι) hp hr
        simpa only [replaceTerm, termBind_neg, integerAs_eq_integerD, Term.interpret, Observation.integerD] using congrArg (fun x : Int => -x) he
    | scale k a =>
        have he := integerPosition_sound (ι := ι) hp hr
        simpa only [replaceTerm, termBind_scale, integerAs_eq_integerD, Term.interpret, Observation.integerD] using congrArg (fun x : Int => k * x) he
    | field r u =>
        have hp' : s = .data ∧ chainResult i (.field r u) = some .integer :=
          of_decide_eq_true hp
        obtain ⟨rfl, hchain⟩ := hp'
        have hrSee := fieldRelation_data_dataSeeG (ι := ι) hr
        have hobs := chainResult_observeAs (ι := ι) hchain (by decide) hrSee
        simp only [integerAs, hobs]
    | app f sig args =>
        cases f with
        | defined name | param index => cases hp
        | builtin b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            obtain ⟨hb, hsig, hargs⟩ := hp
            cases args with
            | nil => simp at hargs
            | cons x xs =>
                cases x with
                | none => simp at hargs
                | some a =>
                    cases xs with
                    | nil => simp at hargs
                    | cons y ys =>
                        cases y with
                        | none => simp at hargs
                        | some c =>
                            cases ys with
                            | cons _ _ => simp at hargs
                            | nil =>
                                simp only [Bool.and_eq_true] at hargs
                                obtain ⟨ha, hc⟩ := hargs
                                have aeq := integerPosition_sound (ι := ι) ha hr
                                have ceq := integerPosition_sound (ι := ι) hc hr
                                have hleft_a :
                                    (match termBind? ν a with
                                      | none => 0
                                      | some s => integerAs ι η s) =
                                      integerAs ι η (termBind ν a) := by
                                  cases h : termBind? ν a with
                                  | none =>
                                      simp [termBind, h, integerAs_eq_integerD, Term.interpret,
                                        Observation.integerD]
                                  | some s => simp [termBind, h]
                                have hleft_c :
                                    (match termBind? ν c with
                                      | none => 0
                                      | some s => integerAs ι η s) =
                                      integerAs ι η (termBind ν c) := by
                                  cases h : termBind? ν c with
                                  | none =>
                                      simp [termBind, h, integerAs_eq_integerD, Term.interpret,
                                        Observation.integerD]
                                  | some s => simp [termBind, h]
                                have hright_slot_a :
                                    (match termBind? ν (replaceTerm i u a) with
                                      | none => 0
                                      | some s => integerAs ι η s) =
                                      integerAs ι η (termBind ν (replaceTerm i u a)) := by
                                  cases h : termBind? ν (replaceTerm i u a) with
                                  | none =>
                                      simp [termBind, h, integerAs_eq_integerD, Term.interpret,
                                        Observation.integerD]
                                  | some s => simp [termBind, h]
                                have hright_slot_c :
                                    (match termBind? ν (replaceTerm i u c) with
                                      | none => 0
                                      | some s => integerAs ι η s) =
                                      integerAs ι η (termBind ν (replaceTerm i u c)) := by
                                  cases h : termBind? ν (replaceTerm i u c) with
                                  | none =>
                                      simp [termBind, h, integerAs_eq_integerD, Term.interpret,
                                        Observation.integerD]
                                  | some s => simp [termBind, h]
                                have hright_a :
                                    termBind? (image i u) a = some (replaceTerm i u a) :=
                                      termBind?_image i u a
                                have hright_c :
                                    termBind? (image i u) c = some (replaceTerm i u c) :=
                                      termBind?_image i u c
                                have hright_bind :
                                    bindSlots (image i u) [some a, some c] =
                                      [some (replaceTerm i u a), some (replaceTerm i u c)] := by
                                  simp only [bindSlots, slotBind, hright_a, hright_c]
                                subst sig
                                have hreplace :
                                    replaceTerm i u (.app (.builtin b) b.signature [some a, some c]) =
                                      .app (.builtin b) b.signature
                                        [some (replaceTerm i u a), some (replaceTerm i u c)] := by
                                  show termBind (image i u)
                                      (.app (.builtin b) b.signature [some a, some c]) = _
                                  rw [termBind_app, hright_bind]
                                rw [termBind_app, hreplace]
                                simp only [termBind_app, bindSlots, slotBind]
                                rcases hb with rfl | rfl
                                · simp [integerAs_app_builtin_slots .intDiv (Or.inl rfl),
                                    hleft_a, hleft_c, hright_slot_a, hright_slot_c, aeq, ceq]
                                · simp [integerAs_app_builtin_slots .intMod (Or.inr rfl),
                                    hleft_a, hleft_c, hright_slot_a, hright_slot_c, aeq, ceq]
    | _ => cases hp
  termination_by t

private theorem termBind?_condition (ν : ObservationEnv) (t : Term) :
    termBind? ν t = some (termBind ν t) ∨
      (termBind? ν t = none ∧ termBind ν t = .integer 0) := by
  cases h : termBind? ν t with
  | none => right; exact ⟨rfl, by simp [termBind, h]⟩
  | some v => left; simp [termBind, h]

private theorem directPosition_relation {s cs i u t ν η} (hp : directPosition i t = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (fieldRelation s cs none (termBind ν t) (termBind ν (replaceTerm i u t))).interpret ι η = true := by
  simp only [directPosition, Bool.or_eq_true] at hp
  rcases hp with hf | hv
  · rw [replaceTerm_free hf]
    exact fieldRelation_refl_interpret _ _ _ _
  · cases t <;> simp only [Bool.false_eq_true] at hv
    rename_i j
    have he : j = i := of_decide_eq_true hv
    subst j
    simpa [replaceTerm, termBind_var, image, fieldRelation_bind] using hr

private theorem replacePred_regexMatchAtomForm (i : Nat) (u : Term)
    (form : RegexAtomForm) (text pattern : Term) :
    replacePred i u (regexMatchAtomForm form text pattern) =
      regexMatchAtomForm form (replaceTerm i u text) (replaceTerm i u pattern) := by
  unfold replacePred regexMatchAtomForm regexMatchTerm
  cases form <;>
    simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image,
      RegexAtomForm.comparison, RegexAtomForm.constant]

private theorem replacePred_regexPatternAtomForm (i : Nat) (u : Term)
    (form : RegexAtomForm) (pattern : Term) :
    replacePred i u (regexPatternAtomForm form pattern) =
      regexPatternAtomForm form (replaceTerm i u pattern) := by
  unfold replacePred regexPatternAtomForm regexPatternTerm
  cases form <;>
    simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image,
      RegexAtomForm.comparison, RegexAtomForm.constant]

private theorem replacePred_regexMatchAtomFormSwapped (i : Nat) (u : Term)
    (form : RegexAtomForm) (text pattern : Term) :
    replacePred i u (regexMatchAtomFormSwapped form text pattern) =
      regexMatchAtomFormSwapped form (replaceTerm i u text) (replaceTerm i u pattern) := by
  unfold replacePred regexMatchAtomFormSwapped regexMatchTerm
  cases form <;>
    simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image,
      RegexAtomForm.comparison, RegexAtomForm.constant]

private theorem replacePred_regexPatternAtomFormSwapped (i : Nat) (u : Term)
    (form : RegexAtomForm) (pattern : Term) :
    replacePred i u (regexPatternAtomFormSwapped form pattern) =
      regexPatternAtomFormSwapped form (replaceTerm i u pattern) := by
  unfold replacePred regexPatternAtomFormSwapped regexPatternTerm
  cases form <;>
    simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image,
      RegexAtomForm.comparison, RegexAtomForm.constant]

private theorem regexMatchFormSwapped_sound (form : RegexAtomForm)
    {s cs i u sig text pattern ν η}
    (hp : regexMatchRetainable s i sig text pattern = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν (regexMatchAtomFormSwapped form text pattern)).interpret ι η =
      (predBind ν (replacePred i u (regexMatchAtomFormSwapped form text pattern))).interpret ι η := by
  unfold regexMatchRetainable at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
  subst hs
  subst hsig
  rw [replacePred_regexMatchAtomFormSwapped]
  rw [regexMatchAtomFormSwapped_bind, regexMatchAtomFormSwapped_bind]
  rcases hcase with ⟨htext, hfree⟩ | ⟨hpat, hfree⟩
  · have hrepFree : replaceTerm i u pattern = pattern := replaceTerm_free hfree
    rw [hrepFree]
    have hrel := directPosition_relation (s := .string) (cs := cs) htext hr
    exact FieldAtom.sound (cs := cs)
      (a := termBind ν text) (b := termBind ν (replaceTerm i u text))
      (FieldAtom.regexMatchSubjectSwapped (form := form) (cs := cs)
        (a := termBind ν text) (b := termBind ν (replaceTerm i u text))
        (textA := termBind? ν text)
        (textB := termBind? ν (replaceTerm i u text))
        (patternSlot := termBind? ν pattern)
        (termBind?_condition ν text) (termBind?_condition ν (replaceTerm i u text)))
      η hrel
  · have hrepFree : replaceTerm i u text = text := replaceTerm_free hfree
    rw [hrepFree]
    have hrel := directPosition_relation (s := .string) (cs := cs) hpat hr
    exact FieldAtom.sound (cs := cs)
      (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
      (FieldAtom.regexMatchPatternSwapped (form := form) (cs := cs)
        (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
        (textSlot := termBind? ν text)
        (patternA := termBind? ν pattern)
        (patternB := termBind? ν (replaceTerm i u pattern))
        (termBind?_condition ν pattern) (termBind?_condition ν (replaceTerm i u pattern)))
      η hrel

private theorem regexPatternFormSwapped_sound (form : RegexAtomForm)
    {s cs i u sig pattern ν η}
    (hp : regexPatternRetainable s i sig pattern = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν (regexPatternAtomFormSwapped form pattern)).interpret ι η =
      (predBind ν (replacePred i u (regexPatternAtomFormSwapped form pattern))).interpret ι η := by
  unfold regexPatternRetainable at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hs, hsig⟩, hpat⟩ := hp
  subst hs
  subst hsig
  rw [replacePred_regexPatternAtomFormSwapped]
  rw [regexPatternAtomFormSwapped_bind, regexPatternAtomFormSwapped_bind]
  have hrel := directPosition_relation (s := .string) (cs := cs) hpat hr
  exact FieldAtom.sound (cs := cs)
    (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
    (FieldAtom.regexPatternArgSwapped (form := form) (cs := cs)
      (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
      (patternA := termBind? ν pattern)
      (patternB := termBind? ν (replaceTerm i u pattern))
      (termBind?_condition ν pattern) (termBind?_condition ν (replaceTerm i u pattern)))
    η hrel

private theorem regexMatchForm_sound (form : RegexAtomForm) {s cs i u sig text pattern ν η}
    (hp : regexMatchRetainable s i sig text pattern = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν (regexMatchAtomForm form text pattern)).interpret ι η =
      (predBind ν (replacePred i u (regexMatchAtomForm form text pattern))).interpret ι η := by
  unfold regexMatchRetainable at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
  subst hs
  subst hsig
  rw [replacePred_regexMatchAtomForm]
  rw [regexMatchAtomForm_bind, regexMatchAtomForm_bind]
  rcases hcase with ⟨htext, hfree⟩ | ⟨hpat, hfree⟩
  · have hrepFree : replaceTerm i u pattern = pattern := replaceTerm_free hfree
    rw [hrepFree]
    have hrel := directPosition_relation (s := .string) (cs := cs) htext hr
    exact FieldAtom.sound (cs := cs)
      (a := termBind ν text) (b := termBind ν (replaceTerm i u text))
      (FieldAtom.regexMatchSubject (form := form) (cs := cs)
        (a := termBind ν text) (b := termBind ν (replaceTerm i u text))
        (textA := termBind? ν text)
        (textB := termBind? ν (replaceTerm i u text))
        (patternSlot := termBind? ν pattern)
        (termBind?_condition ν text) (termBind?_condition ν (replaceTerm i u text)))
      η hrel
  · have hrepFree : replaceTerm i u text = text := replaceTerm_free hfree
    rw [hrepFree]
    have hrel := directPosition_relation (s := .string) (cs := cs) hpat hr
    exact FieldAtom.sound (cs := cs)
      (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
      (FieldAtom.regexMatchPattern (form := form) (cs := cs)
        (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
        (textSlot := termBind? ν text)
        (patternA := termBind? ν pattern)
        (patternB := termBind? ν (replaceTerm i u pattern))
        (termBind?_condition ν pattern) (termBind?_condition ν (replaceTerm i u pattern)))
      η hrel

private theorem regexPatternForm_sound (form : RegexAtomForm) {s cs i u sig pattern ν η}
    (hp : regexPatternRetainable s i sig pattern = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν (regexPatternAtomForm form pattern)).interpret ι η =
      (predBind ν (replacePred i u (regexPatternAtomForm form pattern))).interpret ι η := by
  unfold regexPatternRetainable at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hs, hsig⟩, hpat⟩ := hp
  subst hs
  subst hsig
  rw [replacePred_regexPatternAtomForm]
  rw [regexPatternAtomForm_bind, regexPatternAtomForm_bind]
  have hrel := directPosition_relation (s := .string) (cs := cs) hpat hr
  exact FieldAtom.sound (cs := cs)
    (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
    (FieldAtom.regexPatternArg (form := form) (cs := cs)
      (a := termBind ν pattern) (b := termBind ν (replaceTerm i u pattern))
      (patternA := termBind? ν pattern)
      (patternB := termBind? ν (replaceTerm i u pattern))
      (termBind?_condition ν pattern) (termBind?_condition ν (replaceTerm i u pattern)))
    η hrel

private theorem regexAtomRetainable_sound {s cs i u p ν η}
    (hp : regexAtomRetainable s i p = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν p).interpret ι η = (predBind ν (replacePred i u p)).interpret ι η := by
  unfold regexAtomRetainable at hp
  split at hp
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchForm_sound (form := .eqTrue) (text := text) (pattern := pattern) hp hr
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchForm_sound (form := .eqFalse) (text := text) (pattern := pattern) hp hr
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomForm, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchForm_sound (form := .neTrue) (text := text) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternForm_sound (form := .eqTrue) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternForm_sound (form := .eqFalse) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomForm, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternForm_sound (form := .neTrue) (pattern := pattern) hp hr
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomFormSwapped, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchFormSwapped_sound (form := .eqTrue) (text := text) (pattern := pattern) hp hr
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomFormSwapped, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchFormSwapped_sound (form := .eqFalse) (text := text) (pattern := pattern) hp hr
  · rename_i sig text pattern
    have hsig : sig = regexMatchSig := by
      have hp2 := hp
      unfold regexMatchRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexMatchAtomFormSwapped, regexMatchTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexMatchFormSwapped_sound (form := .neTrue) (text := text) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomFormSwapped, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternFormSwapped_sound (form := .eqTrue) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomFormSwapped, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternFormSwapped_sound (form := .eqFalse) (pattern := pattern) hp hr
  · rename_i sig pattern
    have hsig : sig = regexPatternSig := by
      have hp2 := hp
      unfold regexPatternRetainable at hp2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
      exact hp2.1.2
    subst hsig
    simpa [regexPatternAtomFormSwapped, regexPatternTerm, RegexAtomForm.comparison, RegexAtomForm.constant] using
      regexPatternFormSwapped_sound (form := .neTrue) (pattern := pattern) hp hr
  · simp at hp

/-- 構文上の全true入力で、任意の置換と解釈の下で層の真偽を保つ。 -/
theorem retainableAt_sound {s cs i u p ν η} (hp : retainableAt s cs i p = true)
    (hr : (predBind ν (fieldRelation s cs none (.var i) u)).interpret ι η = true) :
    (predBind ν p).interpret ι η = (predBind ν (replacePred i u p)).interpret ι η := by
  unfold retainableAt at hp
  split at hp
  · rw [replacePred_free (by assumption)]
  · cases p with
    | eq a b | le a b | lt a b =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨ha,hb⟩ := hp
        have hea := integerPosition_sound (ι := ι) ha hr
        have heb := integerPosition_sound (ι := ι) hb hr
        simp only [replacePred, predBind, Pred.interpret, Pred.atomValue]
        rw [hea,heb]
        rfl
    | compare r op a b =>
        simp only [Bool.or_eq_true] at hp
        rcases hp with hspec | hgen
        · exact regexAtomRetainable_sound hspec hr
        · simp only [Bool.and_eq_true] at hgen
          obtain ⟨hab,hb⟩ := hgen
          obtain ⟨hs,ha⟩ := hab
          obtain ⟨rfl,scalar⟩ := of_decide_eq_true hs
          have ea := FieldAtom.sound (ι := ι) (.compareLeft scalar op (termBind ν b)) η (directPosition_relation ha hr)
          have eb := FieldAtom.sound (ι := ι) (.compareRight scalar op (termBind ν (replaceTerm i u a))) η (directPosition_relation hb hr)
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
        have hrSee := fieldRelation_data_dataSeeG (ι := ι) hr
        have hSee : dataSeeG ι η (termBind ν t) =
            dataSeeG ι η (termBind ν (replaceTerm i u t)) :=
          dataPosition_dataSeeG ht hrSee
        simp only [replacePred, predBind, Pred.interpret]
        exact constructorIs_eq_of_dataSeeG_eq hSee c
    | obsEq r a b =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
        rcases hp with ⟨⟨⟨hs, hrs⟩, ha⟩, hb⟩ | ⟨⟨⟨hs, hrs⟩, ha⟩, hb⟩
        · obtain ⟨rfl, rfl⟩ : s = .data ∧ r = .data := ⟨hs, hrs⟩
          have hrSee := fieldRelation_data_dataSeeG (ι := ι) hr
          have hSeeA := dataPosition_dataSeeG (ι := ι) ha hrSee
          have hSeeB := dataPosition_dataSeeG (ι := ι) hb hrSee
          simp only [replacePred, predBind, Pred.interpret, Pred.atomValue, ↓reduceIte]
          rw [hSeeA, hSeeB]
          rfl
        · obtain ⟨rfl, rfl⟩ : s = .list ∧ r = .list := ⟨hs, hrs⟩
          have hObsList : ∀ t, directPosition i t = true →
              observeAs ι η .list (termBind ν t) =
                observeAs ι η .list (termBind ν (replaceTerm i u t)) := by
            intro t ht
            simp only [directPosition, Bool.or_eq_true] at ht
            rcases ht with hf | hv
            · rw [replaceTerm_free hf]
            · cases t <;> simp only [Bool.false_eq_true] at hv
              rename_i j
              have hj : j = i := of_decide_eq_true hv
              subst j
              have hh := hr
              rw [fieldRelation_bind] at hh
              simp only [fieldRelation, Pred.interpret, Bool.and_eq_true] at hh
              have hobs := hh.2
              simp only [Pred.interpret, Pred.atomValue] at hobs
              have heq := (Observation.structEq_spec _ _).mp hobs
              simpa [replaceTerm, image] using heq
          have hA := hObsList a ha
          have hB := hObsList b hb
          simp only [replaceTerm] at hA hB
          simp [replacePred, predBind, Pred.interpret, Pred.atomValue, hA, hB]
    | and p q | or p q =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hp,hq⟩ := hp
        have ep := retainableAt_sound (ι := ι) hp hr
        have eq := retainableAt_sound (ι := ι) hq hr
        simp only [replacePred, predBind, Pred.interpret] at *
        rw [ep,eq]
    | not p =>
        have he := retainableAt_sound (ι := ι) hp hr
        simpa only [replacePred, predBind, Pred.interpret] using congrArg Bool.not he
    | _ => cases hp
  termination_by p

theorem hasPremise_sound {facts p ν η} (h : hasPremise facts p = true)
    (hf : ∀ q ∈ facts, (predBind ν q).interpret ι η = true) :
    (predBind ν p).interpret ι η = true := by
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
    (hf : ∀ q ∈ facts, (predBind ν q).interpret ι η = true) :
    (predBind ν goal).interpret ι η = true := by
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
