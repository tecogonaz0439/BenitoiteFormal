import Benitoite.Release.Refinement.ValueSlotSyntax

namespace Benitoite.Release.Refinement.ValueSlot
private theorem termBind?_image (i : Nat) (u t : Term) :
    termBind? (image i u) t = some (replaceTerm i u t) := by
  cases t <;> rfl


private theorem image_free {i j u} (hu : termFree j u = true) {k v}
    (hk : k ≠ j) (hv : image i u k = some v) : v.VarsIn (· ≠ j) := by
  unfold image at hv
  split at hv
  · cases hv
    exact of_decide_eq_true hu
  · cases hv
    exact hk

theorem termFree_replace {i j u t} (ht : termFree j t = true) (hu : termFree j u = true) :
    termFree j (replaceTerm i u t) = true := by
  simp only [termFree, decide_eq_true_eq] at ht ⊢
  exact Term.varsIn_termBind ht (image i u) (fun _ hk _ hv => image_free hu hk hv)

theorem predFree_replace {i j u p} (hp : predFree j p = true) (hu : termFree j u = true) :
    predFree j (replacePred i u p) = true := by
  simp only [predFree, decide_eq_true_eq] at hp ⊢
  exact Pred.varsIn_bind hp (image i u) (fun _ hk _ hv => image_free hu hk hv)

theorem directPosition_replace {i j u t} (hij : i ≠ j) (hu : termFree j u = true)
    (ht : directPosition j t = true) : directPosition j (replaceTerm i u t) = true := by
  simp only [directPosition, Bool.or_eq_true] at ht
  rcases ht with hf | hv
  · simp only [directPosition, termFree_replace hf hu, Bool.true_or]
  · cases t with
    | var k =>
        have hk : k = j := of_decide_eq_true hv
        subst k
        simp [replaceTerm, termBind_var, image, Ne.symm hij, directPosition]
    | _ => cases hv

private theorem integerPosition_free {s j t} (h : termFree j t = true) :
    integerPosition s j t = true := by
  unfold integerPosition
  simp only [h, ↓reduceIte]

private theorem retainableAt_free {s cs j p} (h : predFree j p = true) :
    retainableAt s cs j p = true := by
  cases p <;> simp only [retainableAt, h, ↓reduceIte]

private theorem chainResult_eq_none_of_free {j : Nat} {t : Term}
    (h : termFree j t = true) : chainResult j t = none := by
  cases t with
  | var k =>
    have hk : k ≠ j := by
      intro hk
      subst hk
      simp [termFree, Term.VarsIn] at h
    simp [chainResult, hk]
  | field r w =>
    have hw : termFree j w = true := by
      simp only [termFree, Term.VarsIn] at h ⊢
      exact h
    have ih := chainResult_eq_none_of_free hw
    simp [chainResult, ih]
  | _ => rfl
  termination_by t

theorem chainResult_replace {i j : Nat} {u t : Term} (hij : i ≠ j)
    (hu : termFree j u = true) :
    chainResult j (replaceTerm i u t) = chainResult j t := by
  cases t with
  | var k =>
    by_cases hk : k = i
    · subst hk
      simp only [replaceTerm, termBind_var, image, ↓reduceIte, Option.getD_some]
      rw [chainResult_eq_none_of_free hu]
      simp [chainResult, hij]
    · simp [replaceTerm, termBind_var, image, hk]
  | field r w =>
    have ih := chainResult_replace (t := w) hij hu
    have hrep : replaceTerm i u (.field r w) = .field r (replaceTerm i u w) := by
      simp [replaceTerm, termBind_field]
    rw [hrep]
    simp only [chainResult, ih]
  | _ => simp [replaceTerm, chainResult]
  termination_by t

theorem dataPosition_replace {i j : Nat} {u t : Term} (hij : i ≠ j)
    (hu : termFree j u = true) (ht : dataPosition j t = true) :
    dataPosition j (replaceTerm i u t) = true := by
  simp only [dataPosition, Bool.or_eq_true] at ht ⊢
  rcases ht with hf | hchain
  · exact Or.inl (termFree_replace hf hu)
  · refine Or.inr ?_
    rw [chainResult_replace hij hu]
    exact hchain

theorem integerPosition_replace {s i j u t} (hij : i ≠ j) (hu : termFree j u = true)
    (ht : integerPosition s j t = true) : integerPosition s j (replaceTerm i u t) = true := by
  unfold integerPosition at ht
  split at ht
  · exact integerPosition_free (termFree_replace (by assumption) hu)
  · cases t with
    | var k =>
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true ht
        simp [replaceTerm, termBind_var, image, Ne.symm hij, integerPosition, termFree, Term.VarsIn]
    | measure m a =>
        cases a with
        | var k =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            obtain ⟨rfl,hm⟩ := ht
            simp [replaceTerm, termBind_measure, termBind_var, image, Ne.symm hij,
              integerPosition, termFree, Term.VarsIn, hm]
        | _ => cases ht
    | add a b =>
        simp only [Bool.and_eq_true] at ht
        have ha := integerPosition_replace hij hu ht.1
        have hb := integerPosition_replace hij hu ht.2
        simp only [replaceTerm, termBind_add]
        rw [integerPosition]
        split <;> simp_all [replaceTerm]
    | neg a =>
        have ha := integerPosition_replace hij hu ht
        simp only [replaceTerm, termBind_neg]
        rw [integerPosition]
        split <;> simp_all [replaceTerm]
    | scale k a =>
        have ha := integerPosition_replace hij hu ht
        simp only [replaceTerm, termBind_scale]
        rw [integerPosition]
        split <;> simp_all [replaceTerm]
    | field r w =>
        have hp' : s = .data ∧ chainResult j (.field r w) = some .integer :=
          of_decide_eq_true ht
        obtain ⟨rfl, hchain⟩ := hp'
        have h1 : chainResult j w = some .data := by
          cases hc : chainResult j w with
          | none => simp [chainResult, hc] at hchain
          | some s' =>
            cases s' with
            | data => rfl
            | _ => simp [chainResult, hc] at hchain
        have hrres : r.result = .integer := by
          simp only [chainResult, h1] at hchain
          exact Option.some.inj hchain
        have hchain2 : chainResult j (replaceTerm i u w) = some .data := by
          rw [chainResult_replace hij hu]
          exact h1
        have hrep : replaceTerm i u (.field r w) = .field r (replaceTerm i u w) := by
          simp [replaceTerm, termBind_field]
        rw [hrep, integerPosition]
        split
        · rfl
        · simp [chainResult, hchain2, hrres]
    | app f sig args =>
        cases f with
        | builtin b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            obtain ⟨hb, hsig, hargs⟩ := ht
            have hargs' : ∃ a c, args = [some a, some c] ∧
                integerPosition s j a = true ∧ integerPosition s j c = true := by
              cases args with
              | nil => simp at hargs
              | cons x xs =>
                cases xs with
                | nil => simp at hargs
                | cons y ys =>
                  cases ys with
                  | cons _ _ => simp at hargs
                  | nil =>
                    cases x with
                    | none => simp at hargs
                    | some a =>
                      cases y with
                      | none => simp at hargs
                      | some c =>
                        simp only [Bool.and_eq_true] at hargs
                        exact ⟨a,c,rfl,hargs.1,hargs.2⟩
            obtain ⟨a,c,rfl,ha,hc⟩ := hargs'
            have hrep : replaceTerm i u (.app (.builtin b) sig [some a, some c]) =
                .app (.builtin b) sig [some (replaceTerm i u a), some (replaceTerm i u c)] := by
              show termBind (image i u) (.app (.builtin b) sig [some a, some c]) = _
              rw [termBind_app]
              simp only [bindSlots, slotBind, termBind?_image i u a, termBind?_image i u c]
            have hpa := integerPosition_replace hij hu ha
            have hpc := integerPosition_replace hij hu hc
            rw [hrep]
            simp [integerPosition, hb, hsig, hpa, hpc]
        | _ => simp at ht
    | _ => cases ht
  termination_by t

private theorem replacePred_compare_regexMatch (i : Nat) (u : Term)
    (op : Comparison) (value : Bool) (sig : SymbolSig) (text pattern : Term) :
    replacePred i u
      (.compare .boolean op
        (.app (.builtin .regexMatch) sig [some text, some pattern]) (.boolean value)) =
    .compare .boolean op
      (.app (.builtin .regexMatch) sig
        [some (replaceTerm i u text), some (replaceTerm i u pattern)]) (.boolean value) := by
  unfold replacePred
  simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image]

private theorem replacePred_compare_regexPattern (i : Nat) (u : Term)
    (op : Comparison) (value : Bool) (sig : SymbolSig) (pattern : Term) :
    replacePred i u
      (.compare .boolean op
        (.app (.builtin .regexPattern) sig [some pattern]) (.boolean value)) =
    .compare .boolean op
      (.app (.builtin .regexPattern) sig [some (replaceTerm i u pattern)]) (.boolean value) := by
  unfold replacePred
  simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image]

private theorem replacePred_compare_regexMatchSwapped (i : Nat) (u : Term)
    (op : Comparison) (value : Bool) (sig : SymbolSig) (text pattern : Term) :
    replacePred i u
      (.compare .boolean op (.boolean value)
        (.app (.builtin .regexMatch) sig [some text, some pattern])) =
    .compare .boolean op (.boolean value)
      (.app (.builtin .regexMatch) sig
        [some (replaceTerm i u text), some (replaceTerm i u pattern)]) := by
  unfold replacePred
  simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image]

private theorem replacePred_compare_regexPatternSwapped (i : Nat) (u : Term)
    (op : Comparison) (value : Bool) (sig : SymbolSig) (pattern : Term) :
    replacePred i u
      (.compare .boolean op (.boolean value)
        (.app (.builtin .regexPattern) sig [some pattern])) =
    .compare .boolean op (.boolean value)
      (.app (.builtin .regexPattern) sig [some (replaceTerm i u pattern)]) := by
  unfold replacePred
  simp [predBind, termBind_app, bindSlots, slotBind, termBind?_image]

private theorem regexAtomRetainable_replace {s i j u p}
    (hij : i ≠ j) (hu : termFree j u = true)
    (hp : regexAtomRetainable s j p = true) :
    regexAtomRetainable s j (replacePred i u p) = true := by
  unfold regexAtomRetainable at hp
  split at hp
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatch]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatch]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatch]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPattern]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPattern]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPattern]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatchSwapped]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatchSwapped]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig text pattern
    unfold regexMatchRetainable at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hcase⟩ := hp
    rw [replacePred_compare_regexMatchSwapped]
    unfold regexAtomRetainable regexMatchRetainable
    rcases hcase with ⟨hd, hf⟩ | ⟨hd, hf⟩
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
    · simp [hs, hsig, directPosition_replace hij hu hd, termFree_replace hf hu]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPatternSwapped]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPatternSwapped]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · rename_i sig pattern
    unfold regexPatternRetainable at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hsig⟩, hd⟩ := hp
    rw [replacePred_compare_regexPatternSwapped]
    unfold regexAtomRetainable regexPatternRetainable
    simp [hs, hsig, directPosition_replace hij hu hd]
  · simp at hp

/-- 他のスロットを移しても、元の層で通った判定を失わない。 -/
theorem retainableAt_replace {s cs i j u p} (hij : i ≠ j) (hu : termFree j u = true)
    (hp : retainableAt s cs j p = true) : retainableAt s cs j (replacePred i u p) = true := by
  unfold retainableAt at hp
  split at hp
  · exact retainableAt_free (predFree_replace (by assumption) hu)
  · cases p with
    | eq a b | le a b | lt a b =>
        simp only [Bool.and_eq_true] at hp
        have ha := integerPosition_replace hij hu hp.1
        have hb := integerPosition_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replaceTerm]
    | compare r op a b =>
        simp only [Bool.or_eq_true] at hp
        rcases hp with hspec | hgen
        · have hspec' : regexAtomRetainable s j
              (.compare r op (replaceTerm i u a) (replaceTerm i u b)) = true := by
            simpa [replacePred, predBind, replaceTerm] using
              regexAtomRetainable_replace hij hu (p := .compare r op a b) hspec
          simp only [replacePred, predBind]
          change retainableAt s cs j
            (Pred.compare r op (replaceTerm i u a) (replaceTerm i u b)) = true
          rw [retainableAt]
          split
          · rfl
          · simp [hspec']
        · simp only [Bool.and_eq_true] at hgen
          obtain ⟨hab,hb⟩ := hgen
          obtain ⟨hs,ha⟩ := hab
          obtain ⟨hrs,hscalar⟩ := of_decide_eq_true hs
          have ha' := directPosition_replace hij hu ha
          have hb' := directPosition_replace hij hu hb
          simp only [replacePred, predBind]
          change retainableAt s cs j
            (Pred.compare r op (replaceTerm i u a) (replaceTerm i u b)) = true
          rw [retainableAt]
          split
          · rfl
          · simp [hrs, hscalar, ha', hb']
    | charactersIn t lo hi =>
        simp only [Bool.and_eq_true] at hp
        have ht := directPosition_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replaceTerm]
    | constructorIs t c =>
        simp only [Bool.and_eq_true] at hp
        have ht := dataPosition_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replaceTerm]
    | obsEq r a b =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
        simp only [replacePred, predBind]
        rw [retainableAt]
        split
        · simp_all [replaceTerm]
        · rcases hp with ⟨⟨⟨hs, hr⟩, ha⟩, hb⟩ | ⟨⟨⟨hs, hr⟩, ha⟩, hb⟩
          · subst hs; subst hr
            have ha' := dataPosition_replace hij hu ha
            have hb' := dataPosition_replace hij hu hb
            have ha'' : dataPosition j (termBind (image i u) a) = true := by
              simpa only [replaceTerm] using ha'
            have hb'' : dataPosition j (termBind (image i u) b) = true := by
              simpa only [replaceTerm] using hb'
            simp [ha'', hb'']
          · subst hs; subst hr
            have ha' := directPosition_replace hij hu ha
            have hb' := directPosition_replace hij hu hb
            have ha'' : directPosition j (termBind (image i u) a) = true := by
              simpa only [replaceTerm] using ha'
            have hb'' : directPosition j (termBind (image i u) b) = true := by
              simpa only [replaceTerm] using hb'
            simp [ha'', hb'']
    | floatClass w c t =>
        simp only [Bool.and_eq_true] at hp
        have ht := directPosition_replace hij hu hp.2
        cases w <;> simp only [replacePred, predBind] <;> rw [retainableAt] <;>
          split <;> simp_all [replaceTerm]
    | and p q | or p q =>
        simp only [Bool.and_eq_true] at hp
        have hpp := retainableAt_replace hij hu hp.1
        have hqq := retainableAt_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replacePred]
    | not p =>
        have hpp := retainableAt_replace hij hu hp
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replacePred]
    | _ => cases hp
  termination_by p

private theorem image_total (i u t) :
    termBind? (image i u) t = some (termBind (image i u) t) := by cases t <;> rfl

/-- 元の番号が異なり、像が相手のスロットを読まない場合、移送の順は結果に影響しない。 -/
theorem replacePred_commute {i j u v p} (hij : i ≠ j)
    (hu : termFree j u = true) (hv : termFree i v = true) :
    replacePred j v (replacePred i u p) = replacePred i u (replacePred j v p) := by
  unfold replacePred
  rw [predBind_comp, predBind_comp]
  congr 1
  funext k
  by_cases hki : k = i
  · subst k
    simp only [image, hij, ↓reduceIte, Option.bind_some]
    have self : termBind? (image i u) (.var i) = some u := by simp [termBind?,image]
    rw [self,image_total]
    exact congrArg some (replaceTerm_free (i := j) (u := v) hu)
  · by_cases hkj : k = j
    · subst k
      simp only [image, Ne.symm hij, ↓reduceIte, Option.bind_some]
      have self : termBind? (image j v) (.var j) = some v := by simp [termBind?,image]
      rw [self,image_total]
      exact (congrArg some (replaceTerm_free (i := i) (u := u) hv)).symm
    · simp [image,hki,hkj,termBind?]

end Benitoite.Release.Refinement.ValueSlot
