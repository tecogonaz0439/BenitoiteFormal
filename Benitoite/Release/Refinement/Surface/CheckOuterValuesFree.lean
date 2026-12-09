import Benitoite.Release.Refinement.Surface.CheckOuterValues

namespace Benitoite.Release.Refinement.Surface.CheckOuterValues

private theorem up_agrees {n c ξ ζ}
    (h : ∀ i, i < c ∨ c+n ≤ i → ξ i = ζ i) :
    ∀ i, i < c+1 ∨ c+n+1 ≤ i → valueUp ξ i = valueUp ζ i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
      simp only [valueUp]
      rw [h i (by omega)]

mutual
  theorem valueSlotsFree_rename {n c a} (h : valueSlotsFree n c a = true)
      (ξ ζ : Nat → Nat) (agree : ∀ i, i < c ∨ c+n ≤ i → ξ i = ζ i) :
      a.renameValues ξ = a.renameValues ζ := by
    cases a <;> simp only [valueSlotsFree, Bool.and_eq_true] at h <;> simp only [Ty.renameValues]
    all_goals first | rfl | skip
    case data d as => exact congrArg (Ty.data d) (typesSlotsFree_rename h ξ ζ agree)
    case list a => exact congrArg Ty.list (valueSlotsFree_rename h ξ ζ agree)
    case fn ns ps r e =>
      rw [typesSlotsFree_rename h.1.1 ξ ζ agree, valueSlotsFree_rename h.1.2 ξ ζ agree,
        effectSlotsFree_rename h.2 ξ ζ agree]
    case reference a => exact congrArg Ty.reference (valueSlotsFree_rename h ξ ζ agree)
    case lazy a => exact congrArg Ty.lazy (valueSlotsFree_rename h ξ ζ agree)
    case cont b t e =>
      rw [valueSlotsFree_rename h.1.1 ξ ζ agree, valueSlotsFree_rename h.1.2 ξ ζ agree,
        effectSlotsFree_rename h.2 ξ ζ agree]
    case map a b => rw [valueSlotsFree_rename h.1 ξ ζ agree, valueSlotsFree_rename h.2 ξ ζ agree]
    case set a => exact congrArg Ty.set (valueSlotsFree_rename h ξ ζ agree)
    case dict cl a => exact congrArg (Ty.dict cl) (valueSlotsFree_rename h ξ ζ agree)
    case tapp i as => exact congrArg (Ty.tapp i) (typesSlotsFree_rename h ξ ζ agree)
    case refined a p =>
      rw [valueSlotsFree_rename h.1 ξ ζ agree]
      congr 1
      apply Pred.bind_congr
      apply Pred.varsIn_mono (of_decide_eq_true h.2)
      intro i hi
      rw [up_agrees agree i hi]
    case dependentFn t => exact congrArg Ty.dependentFn (telSlotsFree_rename h ξ ζ agree)
    case external id as => exact congrArg (Ty.external id) (typesSlotsFree_rename h ξ ζ agree)
  theorem typesSlotsFree_rename {n c as} (h : typesSlotsFree n c as = true)
      (ξ ζ : Nat → Nat) (agree : ∀ i, i < c ∨ c+n ≤ i → ξ i = ζ i) :
      renameValueTys ξ as = renameValueTys ζ as := by
    cases as with
    | nil => rfl
    | cons a as =>
        simp only [typesSlotsFree, Bool.and_eq_true] at h
        simp only [renameValueTys]
        rw [valueSlotsFree_rename h.1 ξ ζ agree, typesSlotsFree_rename h.2 ξ ζ agree]
  theorem effectSlotsFree_rename {n c e} (h : effectSlotsFree n c e = true)
      (ξ ζ : Nat → Nat) (agree : ∀ i, i < c ∨ c+n ≤ i → ξ i = ζ i) :
      Eff.renameValues ξ e = Eff.renameValues ζ e := by
    cases e with
    | mk atoms fs => exact congrArg (EffR.mk atoms) (typesSlotsFree_rename h ξ ζ agree)
  theorem telSlotsFree_rename {n c t} (h : telSlotsFree n c t = true)
      (ξ ζ : Nat → Nat) (agree : ∀ i, i < c ∨ c+n ≤ i → ξ i = ζ i) :
      t.renameValues ξ = t.renameValues ζ := by
    cases t with
    | done r e =>
        simp only [telSlotsFree, Bool.and_eq_true] at h
        simp only [Tel.renameValues]
        rw [valueSlotsFree_rename h.1 ξ ζ agree, effectSlotsFree_rename h.2 ξ ζ agree]
    | param name a t =>
        simp only [telSlotsFree, Bool.and_eq_true] at h
        simp only [Tel.renameValues]
        rw [valueSlotsFree_rename h.1 ξ ζ agree, telSlotsFree_rename h.2 _ _ (by
          simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using up_agrees agree)]
end

/-- 内側の型に残ったスロットがないとき、外へ出して戻すと元と同じ型になる。 -/
theorem valueSlotsFree_roundtrip {n c a} (h : valueSlotsFree n c a = true) :
    (a.renameValues (unshiftValue n c)).shiftV n c = a := by
  rw [Ty.shiftV_eq_renameValues, Ty.renameValues_comp]
  have he := valueSlotsFree_rename h (fun i => shiftIndex n c (unshiftValue n c i)) id (by
    intro i hi
    by_cases hlt : i < c
    · simp [shiftIndex,unshiftValue,hlt]
    · have hl : c+n ≤ i := hi.resolve_left hlt
      have hn : ¬i-n < c := by omega
      simp only [shiftIndex,unshiftValue,hlt,hn,↓reduceIte,id_eq]
      omega)
  exact he.trans (Ty.renameValues_id a)

end Benitoite.Release.Refinement.Surface.CheckOuterValues
