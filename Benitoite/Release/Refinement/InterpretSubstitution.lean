import Benitoite.Release.Refinement.ClosedEvaluation

/-! # 置換の意味の補題

項を変数に代入した式の全域の意味は、代入した項の値を変数に置いた環境での意味に等しい。像の無い
変数には `none` を置く。前提 `ReadVarsIn` は、構成子の値・リスト・写像・集合のスロットの項そのもの
と、署名の位置が `unobserved` の記号の引数のスロットの項そのものを除く、全ての変数の出現が条件を
満たすことである。二つの位置では、代入した側も値を置いた側も `none` を読む。 -/
namespace Benitoite.Release.Refinement

mutual
  /-- 変数の出現のうち、スロットの項そのもの（欄と、`unobserved` の位置の記号の引数）を除く全てが
  `P` を満たす。 -/
  def Term.ReadVarsIn (P : Nat → Prop) : Term → Prop
    | .var i => P i
    | .field _ a | .measure _ a | .neg a | .scale _ a => a.ReadVarsIn P
    | .add a b => a.ReadVarsIn P ∧ b.ReadVarsIn P
    | .listValue xs | .setValue xs | .dataValue _ xs => readVarsInSlots P xs
    | .mapValue ks vs => readVarsInSlots P ks ∧ readVarsInSlots P vs
    | .app _ sig xs => readVarsInArgs P sig.arguments xs
    | _ => True
  /-- 欄のスロット。スロットの項そのものが変数なら条件を置かない。 -/
  def readVarsInSlot (P : Nat → Prop) : Option Term → Prop
    | none => True
    | some (.var _) => True
    | some t => t.ReadVarsIn P
  /-- 記号の引数のスロットのうち、位置が `unobserved` でないもの。 -/
  def readVarsInArg (P : Nat → Prop) : Option Term → Prop
    | none => True
    | some t => t.ReadVarsIn P
  def readVarsInSlots (P : Nat → Prop) : List (Option Term) → Prop
    | [] => True
    | x :: xs => readVarsInSlot P x ∧ readVarsInSlots P xs
  def readVarsInArgs (P : Nat → Prop) : List SortSlot → List (Option Term) → Prop
    | _, [] => True
    | ss, x :: xs =>
        (if ss.head? = some .unobserved then readVarsInSlot P x else readVarsInArg P x) ∧
          readVarsInArgs P ss.tail xs
end

def Pred.ReadVarsIn (P : Nat → Prop) : Pred → Prop
  | .truth | .falsity => True
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.ReadVarsIn P ∧ b.ReadVarsIn P
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _
  | .constructorIs a _ => a.ReadVarsIn P
  | .and p q | .or p q => p.ReadVarsIn P ∧ q.ReadVarsIn P
  | .not p => p.ReadVarsIn P

/-- 置換の像の値の環境。像の無い変数は `none` である。 -/
def ObservationEnv.imageModel (ι : SymbolModel) (η : ObservationEnvModel) (ν : ObservationEnv) :
    ObservationEnvModel :=
  fun i => (ν i).bind (Term.interpret ι η)

/-- 変数でない項の置換は、常に項を返す。 -/
theorem termBind?_of_not_var {ν : ObservationEnv} {t : Term} (h : ∀ i, t ≠ .var i) :
    termBind? ν t = some (termBind ν t) := by
  cases t with
  | var i => exact absurd rfl (h i)
  | _ => rfl

/-- 変数の像の解釈は、像の値の環境の値である。 -/
theorem interpret_termBind_var {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {i : Nat} (h : (ν i).isSome = true) :
    (termBind ν (.var i)).interpret ι η = ν.imageModel ι η i := by
  cases hv : ν i with
  | none => simp [hv] at h
  | some u => simp [termBind_var, hv, ObservationEnv.imageModel]

theorem interpretSlots_cons {ι : SymbolModel} {η : ObservationEnvModel} (x : Option Term)
    (xs : List (Option Term)) :
    interpretSlots ι η (x :: xs) = x.bind (Term.interpret ι η) :: interpretSlots ι η xs := by
  cases x <;> rfl

theorem symArgs_cons {ι : SymbolModel} {η : ObservationEnvModel} (ss : List SortSlot)
    (x : Option Term) (xs : List (Option Term)) :
    symArgs ι η ss (x :: xs) =
      (match x with
       | none =>
           match ss.head?.bind SortSlot.viewSort with
           | some .string => some (.string "")
           | _ => none
       | some t =>
           Observation.alignTo (ss.head?.bind SortSlot.viewSort) (t.interpret ι η)) ::
        symArgs ι η ss.tail xs := by
  cases x <;> rfl

theorem readVarsInSlot_of_not_var {P : Nat → Prop} {t : Term} (hnv : ∀ i, t ≠ .var i)
    (h : readVarsInSlot P (some t)) : t.ReadVarsIn P := by
  cases t with
  | var i => exact absurd rfl (hnv i)
  | _ => exact h

mutual
  /-- 置換の意味の補題（項）。 -/
  theorem Term.interpret_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
      {t : Term} (h : t.ReadVarsIn (fun i => (ν i).isSome = true)) :
      (termBind ν t).interpret ι η = t.interpret ι (ν.imageModel ι η) := by
    cases t with
    | var i => exact interpret_termBind_var h
    | field r t =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_field, Term.interpret]
      rw [interpretPath_eq_projectPath, interpretPath_eq_projectPath, Term.interpret_bind h]
    | measure m t =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_measure, Term.interpret, Term.interpret_bind h]
    | neg a =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_neg, Term.interpret, Term.interpret_bind h]
    | scale c a =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_scale, Term.interpret, Term.interpret_bind h]
    | add a b =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_add, Term.interpret, Term.interpret_bind h.1, Term.interpret_bind h.2]
    | listValue xs =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_listValue, Term.interpret, interpretSlots_bind h]
    | setValue xs =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_setValue, Term.interpret, interpretSlots_bind h]
    | dataValue c xs =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_dataValue, Term.interpret, interpretSlots_bind h]
    | mapValue ks vs =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_mapValue, Term.interpret, interpretSlots_bind h.1, interpretSlots_bind h.2]
    | app f sig xs =>
      simp only [Term.ReadVarsIn] at h
      simp only [termBind_app, Term.interpret, symArgs_bind h]
    | _ => rfl
  termination_by structural t

  /-- 置換の意味の補題（欄の列）。 -/
  theorem interpretSlots_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
      {xs : List (Option Term)} (h : readVarsInSlots (fun i => (ν i).isSome = true) xs) :
      interpretSlots ι η (bindSlots ν xs) = interpretSlots ι (ν.imageModel ι η) xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [readVarsInSlots] at h
      rw [bindSlots, interpretSlots_cons, interpretSlots_cons, interpretSlots_bind h.2]
      congr 1
      cases x with
      | none => rfl
      | some t =>
        by_cases hv : ∃ i, t = .var i
        · obtain ⟨i, rfl⟩ := hv
          simp only [slotBind, termBind?, Option.bind_some, Term.interpret, ObservationEnv.imageModel]
        · have hnv : ∀ i, t ≠ .var i := fun i he => hv ⟨i, he⟩
          have ht := readVarsInSlot_of_not_var hnv h.1
          simp only [slotBind, termBind?_of_not_var hnv, Option.bind_some, Term.interpret_bind ht]
  termination_by structural xs

  /-- 置換の意味の補題（記号の引数）。 -/
  theorem symArgs_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
      {ss : List SortSlot} {xs : List (Option Term)}
      (h : readVarsInArgs (fun i => (ν i).isSome = true) ss xs) :
      symArgs ι η ss (bindSlots ν xs) = symArgs ι (ν.imageModel ι η) ss xs := by
    cases xs with
    | nil => cases ss <;> rfl
    | cons x xs =>
      simp only [readVarsInArgs] at h
      rw [bindSlots, symArgs_cons, symArgs_cons, symArgs_bind h.2]
      congr 1
      cases x with
      | none => rfl
      | some t =>
        by_cases hv : ∃ i, t = .var i
        · obtain ⟨i, rfl⟩ := hv
          by_cases hu : ss.head? = some .unobserved
          · cases hvν : ν i with
            | none =>
              simp [slotBind, termBind?, hu, hvν, Term.interpret, ObservationEnv.imageModel,
                SortSlot.viewSort, Observation.alignTo, Option.bind]
            | some u =>
              simp [slotBind, termBind?, hu, hvν, Term.interpret, ObservationEnv.imageModel,
                SortSlot.viewSort, Observation.alignTo, Option.bind]
          · simp only [hu, ↓reduceIte, readVarsInArg, Term.ReadVarsIn] at h
            obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.mp h.1
            simp [slotBind, termBind?, hu', Term.interpret, ObservationEnv.imageModel]
        · have hnv : ∀ i, t ≠ .var i := fun i he => hv ⟨i, he⟩
          have ht : t.ReadVarsIn (fun i => (ν i).isSome = true) := by
            split at h
            · exact readVarsInSlot_of_not_var hnv h.1
            · exact h.1
          simp only [slotBind, termBind?_of_not_var hnv, Term.interpret_bind ht]
  termination_by structural xs
end

theorem observeAs_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv} {s : «Sort»}
    {t : Term} (h : t.ReadVarsIn (fun i => (ν i).isSome = true)) :
    observeAs ι η s (termBind ν t) = observeAs ι (ν.imageModel ι η) s t := by
  simp only [observeAs, Term.interpret_bind h]

theorem integerAs_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {t : Term} (h : t.ReadVarsIn (fun i => (ν i).isSome = true)) :
    integerAs ι η (termBind ν t) = integerAs ι (ν.imageModel ι η) t := by
  simp only [integerAs, observeAs_bind h]

theorem dataSeeG_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {t : Term} (h : t.ReadVarsIn (fun i => (ν i).isSome = true)) :
    dataSeeG ι η (termBind ν t) = dataSeeG ι (ν.imageModel ι η) t := by
  simp only [dataSeeG_eq_normalizeData, Term.interpret_bind h]

/-- 置換の意味の補題。項を変数に代入した述語の意味は、代入した項の値を変数に置いた環境での意味に
等しい（像の無い変数は `none`）。 -/
theorem Pred.interpret_bind {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {x : Pred} (h : x.ReadVarsIn (fun i => (ν i).isSome = true)) :
    (predBind ν x).interpret ι η = x.interpret ι (ν.imageModel ι η) := by
  induction x with
  | truth | falsity => rfl
  | and p q ihp ihq =>
    simp only [Pred.ReadVarsIn] at h
    simp only [predBind, Pred.interpret, ihp h.1, ihq h.2]
  | or p q ihp ihq =>
    simp only [Pred.ReadVarsIn] at h
    simp only [predBind, Pred.interpret, ihp h.1, ihq h.2]
  | not p ih =>
    simp only [Pred.ReadVarsIn] at h
    simp only [predBind, Pred.interpret, ih h]
  | eq a b | le a b | lt a b | compare s o a b | obsEq s a b =>
    simp only [Pred.ReadVarsIn] at h
    simp only [predBind, Pred.interpret, Pred.atomValue, integerAs_bind h.1, integerAs_bind h.2,
      observeAs_bind h.1, observeAs_bind h.2, dataSeeG_bind h.1, dataSeeG_bind h.2]
  | floatClass w c a | decimalRepresented a | charactersIn a lo hi | member k a r
  | constructorIs a c =>
    simp only [Pred.ReadVarsIn] at h
    simp only [predBind, Pred.interpret, Pred.atomValue, observeAs_bind h, Term.interpret_bind h]

end Benitoite.Release.Refinement
