import Benitoite.Release.Refinement.BuiltinLogicRegex

/-! # 有限な論理補題の候補の置換像での健全性 -/
namespace Benitoite.Release.Refinement
namespace BuiltinSchema

theorem candidates_sound_at {lemma args p} (hp : p ∈ candidates lemma args)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν p).interpret ι η = true := by
  unfold candidates at hp
  split at hp
  · rename_i t
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
    exact measure_nonnegative_at m t ν η
  · rename_i t
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      exact boolean_apart_at t b ν η
    · have he : p = .or (.compare .boolean .eq t (.boolean true))
          (.compare .boolean .eq t (.boolean false)) := by simpa using hp
      rw [he]
      exact boolean_exhaust_at t ν η
  · rename_i a b
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have he := eqComplement_sound_at (ι := ι) hs a b ν η
      rcases hp with rfl | rfl
      · apply implies_sound_at ν η
        intro h; rw [he]; exact h
      · apply implies_sound_at ν η
        intro h; rw [←he]; exact h
    · obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
      have hsort : s = .character ∨ s = .decimal := by simpa using hs
      have he := orderComplement_sound_at (ι := ι) hsort a b ν η
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · apply implies_sound_at ν η; intro h; rw [he.1]; exact h
      · apply implies_sound_at ν η; intro h; rw [←he.1]; exact h
      · apply implies_sound_at ν η; intro h; rw [he.2]; exact h
      · apply implies_sound_at ν η; intro h; rw [←he.2]; exact h
  · rename_i a lo hi lo' hi'
    split at hp
    · rename_i hbounds
      have he : p = implies (.charactersIn a lo hi) (.charactersIn a lo' hi') := by simpa using hp
      rw [he]
      exact implies_sound_at ν η (characters_subset_at a lo hi lo' hi' hbounds.1 hbounds.2 ν η)
    · simp at hp
  · rename_i a c d
    split at hp
    · rename_i hne
      have he : p = .not (.and (.constructorIs a c) (.constructorIs a d)) := by simpa using hp
      rw [he]
      exact constructor_apart_at a c d hne ν η
    · simp at hp
  · rename_i a b
    split at hp
    · rename_i he
      have hab := (termEq_spec a b).mp he
      subst b
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
      exact implies_sound_at ν η (fun h => h)
    · simp at hp
  · rename_i a b c
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact scalarOrder_sound_at (List.mem_append_left _ hs) r (Or.inl hs) a b c ν η
    · obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact scalarOrder_sound_at (List.mem_append_right _ hs) r (Or.inr hr) a b c ν η
  · rename_i t
    have he : p = .and (.le (.integer 0) (.measure .characterCode t))
        (.and (.le (.measure .characterCode t) (.integer 1114111))
          (.or (.lt (.measure .characterCode t) (.integer 55296))
            (.lt (.integer 57343) (.measure .characterCode t)))) := by simpa using hp
    rw [he]
    simpa [predBind, Pred.interpret, Pred.atomValue, integerAs_eq_integerD,
      Term.interpret, Observation.integerD] using character_code_range_at t ν η
  · rename_i a b
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hp
    exact characterCompare_sound_at o a b ν η
  · rename_i a b
    obtain ⟨w, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact floatClass_sound_at w c a b ν η
  · exact fieldCandidates_sound_at hp ν η
  · exact measuredCandidates_sound_at hp ν η
  · simp only [List.mem_singleton] at hp
    subst p
    exact valueBindingRelation_refl_sound_at _ _ _ ν η
  · rename_i slots
    simp only [List.mem_singleton] at hp
    subst p
    exact listValueLength_sound_at slots ν η
  · rename_i a
    simp only [List.mem_singleton] at hp
    subst p
    simp [predBind, Pred.interpret, Pred.atomValue, Observation.structEq_refl]
  · simp at hp
  · rename_i a b
    rcases List.mem_append.mp hp with hp | hp
    · split at hp
      · rename_i hcond
        simp only [List.mem_singleton] at hp
        subst p
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨haClosed, hbClosed⟩, hna⟩, hnb⟩, hobsEq⟩ := hcond
        have hsee0 : dataSeeG ι (fun _ => none) a = dataSeeG ι (fun _ => none) b := by
          rw [dataSeeG_model_irrel_clean (ι' := SymbolModel.empty) hna,
            dataSeeG_model_irrel_clean (ι' := SymbolModel.empty) hnb]
          exact (observationEq_spec _ _).mp hobsEq
        have bound (t : Term) (h : t.Closed) : termBind ν t = t := by
          have hh := Term.bind_congr (σ := ν) (τ := fun i => some (.var i))
            (Term.varsIn_mono h (fun i hi => by omega))
          simp only [termBind, hh, termBind?_id, Option.getD_some]
        have hca : dataSeeG ι η a = dataSeeG ι (fun _ => none) a :=
          dataSeeG_congr (Term.varsIn_mono haClosed (fun i hi => by omega))
        have hcb : dataSeeG ι η b = dataSeeG ι (fun _ => none) b :=
          dataSeeG_congr (Term.varsIn_mono hbClosed (fun i hi => by omega))
        simp only [predBind, Pred.interpret, Pred.atomValue, bound a haClosed,
          bound b hbClosed, ↓reduceIte, Observation.structEq_spec]
        rw [hca, hcb]
        exact hsee0
      · simp at hp
    · cases hshape : listSliceShapeData a b with
      | none =>
        by_cases hlist : listObsEqClosedData a b = true
        · simp [hshape, hlist, List.mem_singleton] at hp
          subst p
          obtain ⟨haClosed, hbClosed, hcleanA, hcleanB, o, hla, hlb⟩ :=
            listObsEqClosedData_spec hlist
          have hla' := (BuiltinSchema.listObservationClosed_eq_some_iff.mp hla)
          have hlb' := (BuiltinSchema.listObservationClosed_eq_some_iff.mp hlb)
          have bound (t : Term) (h : t.Closed) : termBind ν t = t := by
            have hh := Term.bind_congr (σ := ν) (τ := fun i => some (.var i))
              (Term.varsIn_mono h (fun i hi => by omega))
            simp only [termBind, hh, termBind?_id, Option.getD_some]
          have hA : (termBind ν a).interpret ι η = some o := by
            rw [bound a haClosed, Term.interpret_closed haClosed η,
              BuiltinSchema.termInterpret_model_irrel_clean (η := (fun _ => none))
                (ι' := SymbolModel.empty) hcleanA]
            exact hla'.1
          have hB : (termBind ν b).interpret ι η = some o := by
            rw [bound b hbClosed, Term.interpret_closed hbClosed η,
              BuiltinSchema.termInterpret_model_irrel_clean (η := (fun _ => none))
                (ι' := SymbolModel.empty) hcleanB]
            exact hlb'.1
          have hSort : o.sort = .list := hla'.2
          simp [predBind, Pred.interpret, Pred.atomValue, hA, hB, observeAs, hSort,
            Observation.structEq_refl]
        · simp [hshape, hlist] at hp
      | some data =>
        obtain ⟨root, mid, lo, hi⟩ := data
        simp only [hshape, List.mem_singleton] at hp
        subst p
        obtain ⟨ha, hb, hmid, hlo, hhi, hbound⟩ := listSliceShapeData_spec hshape
        let root' := bindSlots ν root
        let mid' := bindSlots ν mid
        have hmid' : mid' = (root'.drop lo.toNat).take
            (root'.length - lo.toNat - hi.toNat) := by
          simp only [mid', root', hmid, bindSlots_take, bindSlots_drop, bindSlots_length]
        have hbound' : lo + hi ≤ (root'.length : Int) := by
          rw [show root'.length = root.length by simp [root', bindSlots_length]]
          exact hbound
        have hleft : termBind ν a = .listValue mid' := by
          rw [ha]
          rfl
        have hright : termBind ν b =
            listSliceTerm (.listValue root') (.integer lo)
              (.add (.measure .listLength (.listValue root')) (.neg (.integer hi))) := by
          rw [hb]
          simp [listSliceTerm, termBind_app, bindSlots, slotBind, root', termBind?,
            termBind]
        have hintLeft : (termBind ν a).interpret ι η =
            some (.listValue (interpretSlots ι η mid')) := by
          rw [hleft]
          rfl
        have hslice : ((interpretSlots ι η root').drop lo.toNat).take
            (root'.length - lo.toNat - hi.toNat) =
            interpretSlots ι η mid' := by
          rw [hmid', interpretSlots_take, interpretSlots_drop]
        have hintRight : (termBind ν b).interpret ι η =
            some (.listValue (interpretSlots ι η mid')) := by
          rw [hright]
          rw [interpret_listSlice_listValue (ι := ι) (η := η) (root := root')
            (lo := lo) (hi := hi) hlo hhi hbound']
          rw [hslice]
        simp [predBind, Pred.interpret, Pred.atomValue, hintLeft, hintRight, observeAs,
          Observation.sort, Observation.structEq_refl]
  · rename_i r cs a b
    simp only [List.mem_singleton] at hp
    subst p
    apply implies_sound_at ν η
    intro h
    have hSee : dataSeeG ι η (termBind ν a) = dataSeeG ι η (termBind ν b) :=
      (Observation.structEq_spec _ _).mp (by simpa [predBind, Pred.interpret,
        Pred.atomValue] using h)
    rw [fieldRelation_bind]
    simp only [termBind_field]
    refine fieldRelation_of_observeAs_eq ?_ ?_ ?_
    · intro hsne
      rw [observeAs_field_result hsne, observeAs_field_result hsne, hSee]
    · intro m hm
      have hrne : r.result ≠ .data := by
        rw [← hm]
        cases m <;> simp [Measure.input]
      exact integerAs_measure_eq_of_observeAs_eq hm (by
        rw [observeAs_field_result hrne, observeAs_field_result hrne, hSee])
    · intro hsdata
      rw [dataSeeG_field_data hsdata, dataSeeG_field_data hsdata, hSee]
  · rename_i r cs c xs a
    cases hslot : xs[r.position]? with
    | none => simp [hslot] at hp
    | some slot =>
      cases slot with
      | none => simp [hslot] at hp
      | some a' =>
        have hcond : (decide (c = r.constructor) && termEq a' a) = true := by
          by_cases hc2 : (decide (c = r.constructor) && termEq a' a) = true
          · exact hc2
          · simp [hslot, hc2] at hp
        have hcond' : c = r.constructor ∧ termEq a' a = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcond
        obtain ⟨hc, haa⟩ := hcond'
        have hp' : p = fieldRelation r.result cs none
            (.field r (.dataValue c xs)) a := by
          have hh := hp
          simp only [hslot] at hh
          rw [if_pos (show (decide (c = r.constructor) && termEq a' a) = true by
              simp [hc, haa])] at hh
          simpa using hh
        subst hp'
        have haa' : a' = a := (termEq_spec a' a).mp haa
        subst haa'
        rw [fieldRelation_bind]
        simp only [termBind_field, termBind_dataValue]
        have hslotB : (bindSlots ν xs)[r.position]? =
            xs[r.position]?.map (slotBind ν) := bindSlots_lookup ν xs r.position
        cases hb : termBind? ν a' with
        | none =>
          have hslotNone : (bindSlots ν xs)[r.position]? = some none := by
            rw [hslotB, hslot]
            simp [slotBind, hb]
          have htermBind : termBind ν a' = .integer 0 := by simp [termBind, hb]
          have hnone_res : ∀ w, ¬ChainResolves [r] (.dataValue c (bindSlots ν xs)) w := by
            intro w hw
            obtain ⟨c₂, ys₂, a₂, hdv, _hc₂, hslot₂, _⟩ :=
              resolves_dataValue_slot r [] hw
            obtain ⟨rfl, rfl⟩ :=
              ChainResolves_nil_dv_unique hdv ChainResolves.nil
            rw [hslotNone] at hslot₂
            simp at hslot₂
          have hint : (Term.field r (.dataValue c (bindSlots ν xs))).interpret ι η =
              some (Observation.default r.result) := by
            have hpath := interpretPath_of_chainSlot_none_single (ι := ι) (η := η)
              (t := .dataValue c (bindSlots ν xs)) hnone_res
            show interpretPath ι η [r] (.dataValue c (bindSlots ν xs)) = _
            rw [hpath]
            simp [Term.interpret, projectPath, Observation.projectField, hc,
              interpretSlots_lookup, hslotNone]
          refine fieldRelation_of_observeAs_eq ?_ ?_ ?_
          · intro _
            rw [htermBind]
            have h1 : observeAs ι η r.result (.field r (.dataValue c (bindSlots ν xs))) =
                Observation.default r.result := by
              simp [observeAs, hint, Observation.default_sort]
            have h2 : observeAs ι η r.result (.integer 0) =
                Observation.default r.result := by
              by_cases hr : r.result = .integer
              · simp [observeAs, Term.interpret, Observation.sort, hr, Observation.default]
              · have hr' : («Sort».integer) ≠ r.result := fun hh => hr hh.symm
                simp [observeAs, Term.interpret, Observation.sort, hr']
            rw [h1, h2]
          · intro m hm
            have hrne : r.result ≠ .data := by
              rw [← hm]
              cases m <;> simp [Measure.input]
            exact integerAs_measure_eq_of_observeAs_eq hm (by
              rw [htermBind]
              have h1 : observeAs ι η r.result (.field r (.dataValue c (bindSlots ν xs))) =
                  Observation.default r.result := by
                simp [observeAs, hint, Observation.default_sort]
              have h2 : observeAs ι η r.result (.integer 0) =
                  Observation.default r.result := by
                by_cases hr : r.result = .integer
                · simp [observeAs, Term.interpret, Observation.sort, hr,
                    Observation.default]
                · have hr' : («Sort».integer) ≠ r.result := fun hh => hr hh.symm
                  simp [observeAs, Term.interpret, Observation.sort, hr']
              rw [h1, h2])
          · intro _
            have hview : dataSeeView ι η [r] (.dataValue c (bindSlots ν xs)) = none := by
              simp only [dataSeeView, hc, ↓reduceIte, dataViewSlot_lookup, hslotNone]
            have h1 : dataSeeG ι η (.field r (.dataValue c (bindSlots ν xs))) =
                Observation.default .data := by
              have h2 : dataSeeG ι η (.field r (.dataValue c (bindSlots ν xs))) =
                  normalizeData (interpretPath ι η [r] (.dataValue c (bindSlots ν xs))) := by
                simp [dataSeeG, dataViewG, dataSeeView, hview, hc, dataViewSlot_lookup, hslotNone,
                  Term.interpret]
              rw [h2]
              show normalizeData (interpretPath ι η [r]
                (.dataValue c (bindSlots ν xs))) = _
              rw [interpretPath_of_chainSlot_none_single (η := η) hnone_res]
              simp [Term.interpret, projectPath, Observation.projectField, hc,
                interpretSlots_lookup, hslotNone, normalizeData_default]
            rw [h1, htermBind]
            simp [dataSeeG, dataViewG, dataSeeView, Term.interpret, normalizeData,
              Observation.atSort, Observation.sort]
        | some t' =>
          have hslotSome : (bindSlots ν xs)[r.position]? = some (some t') := by
            rw [hslotB, hslot]
            simp [slotBind, hb]
          have htermBind : termBind ν a' = t' := by simp [termBind, hb]
          refine fieldRelation_of_observeAs_eq ?_ ?_ ?_
          · intro _
            rw [htermBind]
            exact observeAs_field_dataValue hc hslotSome rfl
          · intro m hm
            exact integerAs_measure_eq_of_observeAs_eq hm (by
              rw [htermBind]
              exact observeAs_field_dataValue hc hslotSome rfl)
          · intro hrdata
            rw [htermBind]
            exact dataSeeG_constructed_field hc hslotSome hrdata
  · rename_i a k
    split at hp
    · rename_i hk
      simp only [List.mem_singleton] at hp
      subst p
      exact divModCandidates_sound_at k a hk ν η
    · simp at hp
  · simp only [List.mem_singleton] at hp
    subst p
    exact listSliceLengthCandidates_sound_at _ _ _ ν η
  · split at hp
    · simp only [List.mem_singleton] at hp
      subst p
      exact listAtSliceCandidates_sound_at _ _ _ _ _ _ _ ν η
    · simp at hp
  · simp only [List.mem_singleton] at hp
    subst p
    exact listSliceWholeCandidates_sound_at _ ν η
  · rename_i pos neg witness text
    cases hppos : parsePatterns pos with
    | none => simp [hppos] at hp
    | some posRegex =>
      obtain ⟨negRegex, hpneg⟩ := parsePatterns_validPatternStrings neg
      rw [hppos, hpneg] at hp
      change p ∈ (if Regex.checkWitness posRegex negRegex witness = true then
        [regexUnsatPredicate text pos (validPatternStrings neg)] else []) at hp
      by_cases hw : Regex.checkWitness posRegex negRegex witness = true
      · have hpEq : p = regexUnsatPredicate text pos (validPatternStrings neg) := by
          simpa [hw] using hp
        subst p
        have hbind : (predBind ν (regexUnsatPredicate text pos (validPatternStrings neg))).interpret ι η =
            (regexUnsatPredicate (termBind ν text) pos (validPatternStrings neg)).interpret ι η := by
          unfold regexUnsatPredicate implies
          apply predBind_implies_interpret
          · exact predBind_regexConjunction_atoms ν text (canonicalPatterns pos)
          · exact predBind_regexDisjunction_atoms ν text (canonicalPatterns (validPatternStrings neg))
        rw [hbind]
        unfold regexUnsatPredicate
        apply implies_interpret_true ι η
        intro hP
        obtain ⟨s, hs⟩ := observeAs_string_exists ι η (termBind ν text)
        have hall := regexConjunction_interpret_all ι η hP
        have hposMatches : ∀ r ∈ posRegex, Regex.Matches r s.toList := by
          intro r hr
          obtain ⟨pString, hpMem, hparse⟩ :=
            parsePatterns_backward (ps := pos) (rs := posRegex) hppos r hr
          have hpMem' : pString ∈ canonicalPatterns pos :=
            (mem_canonicalPatterns pString pos).mpr hpMem
          have hatom := hall (regexMatchAtom (termBind ν text) (.string pString))
            (regexMatchAtom_mem_map (text := termBind ν text) hpMem')
          rw [regexMatchAtom_interpret] at hatom
          simp [hs, termBind_string, observeAs_string_literal] at hatom
          exact (matchesPattern_of_parse hparse).mp hatom
        apply Classical.byContradiction
        intro hQnot
        have hnegNone : ∀ r ∈ negRegex, ¬ Regex.Matches r s.toList := by
          intro r hr hM
          obtain ⟨pString, hpMem, hparse⟩ :=
            parsePatterns_backward (ps := validPatternStrings neg) (rs := negRegex) hpneg r hr
          have hmat : Regex.matchesPattern pString s = true :=
            (matchesPattern_of_parse hparse).mpr hM
          have hatom : (regexMatchAtom (termBind ν text) (.string pString)).interpret ι η = true := by
            rw [regexMatchAtom_interpret]
            simp [hs, termBind_string, observeAs_string_literal, hmat]
          have hpMem' : pString ∈ canonicalPatterns (validPatternStrings neg) :=
            (mem_canonicalPatterns pString (validPatternStrings neg)).mpr hpMem
          have hQ := regexDisjunction_interpret_of_mem ι η
            (p := regexMatchAtom (termBind ν text) (.string pString))
            (regexMatchAtom_mem_map (text := termBind ν text) hpMem') hatom
          exact hQnot hQ
        exact (Regex.checkWitness_sound hw) ⟨s.toList, hposMatches, hnegNone⟩
      · simp [hw] at hp
  · rename_i pattern text
    cases hparse : Regex.parse pattern with
    | none => simp [hparse] at hp
    | some r =>
      cases hb : Regex.lengthBounds r with
      | none => simp [hparse, hb] at hp
      | some bounds =>
        obtain ⟨lo, hi⟩ := bounds
        have hpEq : p = regexLengthPredicate pattern text lo hi := by
          simpa [hparse, hb] using hp
        subst p
        have hbind : (predBind ν (regexLengthPredicate pattern text lo hi)).interpret ι η =
            (implies (regexMatchAtom (termBind ν text) (.string pattern))
              (regexLengthBoundPredicate (termBind ν text) lo hi)).interpret ι η := by
          unfold regexLengthPredicate
          apply predBind_implies_interpret
          · simpa [termBind_string] using
              predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string pattern)
          · rw [predBind_regexLengthBoundPredicate]
        rw [hbind]
        apply implies_interpret_true ι η
        intro hatom
        rw [regexMatchAtom_interpret] at hatom
        obtain ⟨s, hs⟩ := observeAs_string_exists ι η (termBind ν text)
        simp [hs, termBind_string, observeAs_string_literal] at hatom
        have hmatches : Regex.Matches r s.toList := (matchesPattern_of_parse hparse).mp hatom
        have hlb := Regex.lengthBounds_sound r s.toList hmatches hb
        exact (regexLengthBoundPredicate_interpret_eq ι η (termBind ν text) lo hi s hs).mpr hlb
  · rename_i pattern lo hi text
    cases hparse : Regex.parse pattern with
    | none => simp [hparse] at hp
    | some r =>
      by_cases hw : Regex.charsWithin r lo hi = true
      · have hpEq : p = regexCharsPredicate pattern lo hi text := by
          simpa [hparse, hw] using hp
        subst p
        have hbind : (predBind ν (regexCharsPredicate pattern lo hi text)).interpret ι η =
            (implies (regexMatchAtom (termBind ν text) (.string pattern))
              (.charactersIn (termBind ν text) lo hi)).interpret ι η := by
          unfold regexCharsPredicate
          apply predBind_implies_interpret
          · simpa [termBind_string] using
              predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string pattern)
          · rfl
        rw [hbind]
        apply implies_interpret_true ι η
        intro hatom
        rw [regexMatchAtom_interpret] at hatom
        obtain ⟨s, hs⟩ := observeAs_string_exists ι η (termBind ν text)
        simp [hs, termBind_string, observeAs_string_literal] at hatom
        have hmatches : Regex.Matches r s.toList := (matchesPattern_of_parse hparse).mp hatom
        have hchars := Regex.charsWithin_sound r lo hi s.toList hmatches hw
        exact (charactersIn_interpret_eq_true ι η (termBind ν text) lo hi s hs).mpr hchars
      · simp [hparse, hw] at hp
  · rename_i lo hi text
    have hpEq : p = charactersBytesPredicate text lo hi := by simpa using hp
    subst p
    have hbind : (predBind ν (charactersBytesPredicate text lo hi)).interpret ι η =
        (charactersBytesPredicate (termBind ν text) lo hi).interpret ι η := by
      unfold charactersBytesPredicate
      apply predBind_implies_interpret
      · rfl
      · rw [predBind_charactersBytesBoundPredicate]
    rw [hbind]
    unfold charactersBytesPredicate
    apply implies_interpret_true ι η
    intro hci
    obtain ⟨s, hs⟩ := observeAs_string_exists ι η (termBind ν text)
    have hchars :=
      (charactersIn_interpret_eq_true ι η (termBind ν text) lo hi s hs).mp hci
    exact charactersBytesBoundPredicate_true ι η (termBind ν text) lo hi s hs hchars
  · rename_i text pattern
    have hpEq : p = regexPatternOfMatchPredicate text pattern := by simpa using hp
    subst p
    have hbind : (predBind ν (regexPatternOfMatchPredicate text pattern)).interpret ι η =
        (implies (regexMatchAtom (termBind ν text) (termBind ν pattern))
          (regexPatternAtom (termBind ν pattern))).interpret ι η := by
      unfold regexPatternOfMatchPredicate
      apply predBind_implies_interpret
      · exact predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text pattern
      · exact predBind_regexPatternAtom_interpret (ι := ι) (η := η) ν pattern
    rw [hbind]
    apply implies_interpret_true ι η
    intro hatom
    rw [regexMatchAtom_interpret] at hatom
    rw [regexPatternAtom_interpret]
    obtain ⟨s, hs⟩ := observeAs_string_exists ι η (termBind ν text)
    obtain ⟨pString, hpObs⟩ := observeAs_string_exists ι η (termBind ν pattern)
    simp [hs, hpObs] at hatom ⊢
    exact Regex.isValidPattern_of_matchesPattern hatom
  · simp at hp

end BuiltinSchema

end Benitoite.Release.Refinement
