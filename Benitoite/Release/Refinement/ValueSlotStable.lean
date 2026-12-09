import Benitoite.Release.Refinement.ValueSlotSyntax

namespace Benitoite.Release.Refinement.ValueSlot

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
    | _ => cases ht
  termination_by t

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
        simp only [Bool.and_eq_true] at hp
        have ha := directPosition_replace hij hu hp.1.2
        have hb := directPosition_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replaceTerm]
    | charactersIn t lo hi | constructorIs t c =>
        simp only [Bool.and_eq_true] at hp
        have ht := directPosition_replace hij hu hp.2
        simp only [replacePred, predBind]
        rw [retainableAt]
        split <;> simp_all [replaceTerm]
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
