import Benitoite.Release.Refinement.BuiltinLogicScalars

/-! # 有限な論理補題の健全性: リストのスロットの読みの補題 -/
namespace Benitoite.Release.Refinement
namespace BuiltinSchema

section
variable {ι : SymbolModel} {η : ObservationEnvModel}

theorem bindSlots_drop (ν : ObservationEnv) (xs : List (Option Term)) (n : Nat) :
    bindSlots ν (xs.drop n) = (bindSlots ν xs).drop n := by
  induction xs generalizing n with
  | nil => simp [bindSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases x <;> simp [bindSlots, slotBind, ih]

theorem bindSlots_take (ν : ObservationEnv) (xs : List (Option Term)) (n : Nat) :
    bindSlots ν (xs.take n) = (bindSlots ν xs).take n := by
  induction xs generalizing n with
  | nil => simp [bindSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases x <;> simp [bindSlots, slotBind, ih]

theorem interpretSlots_drop (xs : List (Option Term)) (n : Nat) :
    interpretSlots ι η (xs.drop n) = (interpretSlots ι η xs).drop n := by
  induction xs generalizing n with
  | nil => simp [interpretSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases x <;> simp [interpretSlots, ih]

theorem interpretSlots_take (xs : List (Option Term)) (n : Nat) :
    interpretSlots ι η (xs.take n) = (interpretSlots ι η xs).take n := by
  induction xs generalizing n with
  | nil => simp [interpretSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases x <;> simp [interpretSlots, ih]

private theorem viewSort_list : SortSlot.viewSort (.fixed .list) = some .list := rfl
private theorem viewSort_integer : SortSlot.viewSort (.fixed .integer) = some .integer := rfl
private theorem resolve_fixed (s : «Sort») : (SortSlot.fixed s).resolve ι = some s := rfl
private theorem symArgs_listAt (x i : Option Term) :
    symArgs ι η [.fixed .list, .fixed .integer] [x, i] =
      [Option.bind x (fun t => Observation.alignTo (some .list) (t.interpret ι η)),
       Option.bind i (fun t => Observation.alignTo (some .integer) (t.interpret ι η))] := by
  cases x <;> cases i <;> simp [symArgs, SortSlot.viewSort]
private theorem symArgs_listSlice (x y z : Option Term) :
    symArgs ι η [.fixed .list, .fixed .integer, .fixed .integer] [x, y, z] =
      [Option.bind x (fun t => Observation.alignTo (some .list) (t.interpret ι η)),
       Option.bind y (fun t => Observation.alignTo (some .integer) (t.interpret ι η)),
       Option.bind z (fun t => Observation.alignTo (some .integer) (t.interpret ι η))] := by
  cases x <;> cases y <;> cases z <;> simp [symArgs, SortSlot.viewSort]

/-- リストの観測のスロット。リスト以外の観測は空の列にする。 -/
def listSlotsOf : Observation → List (Option Observation)
  | .listValue xs => xs
  | _ => []

private theorem observeAs_listValue (t : Term) :
    ∃ xs, observeAs ι η .list t = .listValue xs := by
  unfold observeAs
  cases h : t.interpret ι η with
  | none => exact ⟨[], by simp [h, Observation.default]⟩
  | some o =>
    by_cases hs : o.sort = .list
    · have ho : ∃ xs, o = .listValue xs := by
        cases o <;> simp_all [Observation.sort]
      obtain ⟨xs, rfl⟩ := ho
      exact ⟨xs, by simp [h, hs, Observation.default]⟩
    · exact ⟨[], by simp [h, hs, Observation.default]⟩

private theorem alignTo_list_slots (t : Term) :
    Observation.alignTo (some .list) (t.interpret ι η) =
      some (.listValue (listSlotsOf (observeAs ι η .list t))) := by
  have h : Observation.alignTo (some .list) (t.interpret ι η) =
      some (observeAs ι η .list t) := by
    unfold observeAs
    cases t.interpret ι η <;> rfl
  rw [h]
  obtain ⟨xs, hxs⟩ := observeAs_listValue (ι := ι) (η := η) t
  rw [hxs]
  rfl

private theorem alignTo_integer_as (t : Term) :
    Observation.alignTo (some .integer) (t.interpret ι η) =
      some (.integer (integerAs ι η t)) := by
  rw [alignTo_integer, integerAs_eq_integerD]

theorem integerAs_measure_listLength (t : Term) :
    integerAs ι η (.measure .listLength t) =
      ((listSlotsOf (observeAs ι η .list t)).length : Int) := by
  rw [integerAs_eq_integerD]
  unfold observeAs
  cases h : t.interpret ι η with
  | none =>
    simp [h, Term.interpret, Observation.measure, Observation.integerD, Observation.default,
      listSlotsOf]
  | some o =>
    by_cases hs : o.sort = .list
    · cases o <;> simp_all [Observation.sort, Term.interpret, Observation.measure,
        Observation.integerD, listSlotsOf]
    · cases o <;> simp_all [Observation.sort, Term.interpret, Observation.measure,
        Observation.integerD, Observation.default, listSlotsOf]

theorem integerAs_integer_value (n : Int) :
    integerAs ι η (.integer n) = n := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem integerAs_measure_listLength_listValue (root : List (Option Term)) :
    integerAs ι η (.measure .listLength (.listValue root)) = (root.length : Int) := by
  rw [integerAs_eq_integerD]
  simp [Term.interpret, Observation.measure, Observation.integerD, interpretSlots_length]

def listSliceSlotResult (ι : SymbolModel) (η : ObservationEnvModel) (sx sa sb : Option Term) : Observation :=
  match sx, sa, sb with
  | some x, some a, some b =>
      let xs := listSlotsOf (observeAs ι η .list x)
      let ai := integerAs ι η a
      let bi := integerAs ι η b
      if 0 ≤ ai ∧ ai ≤ bi ∧ bi ≤ (xs.length : Int) then
        .listValue ((xs.drop ai.toNat).take (bi - ai).toNat)
      else .listValue []
  | _, _, _ => .listValue []

theorem interpret_listSlice_slots (sx sa sb : Option Term) :
    (Term.app (.builtin .listSlice) listSliceSig [sx, sa, sb]).interpret ι η =
      some (listSliceSlotResult ι η sx sa sb) := by
  cases sx with
  | none =>
    cases sa <;> cases sb <;>
      simp [listSliceSlotResult, Term.interpret, symArgs, listSliceSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
        Observation.alignTo, Observation.default, LogicBuiltin.eval]
  | some x =>
    cases sa with
    | none =>
      cases sb <;>
        simp [listSliceSlotResult, Term.interpret, symArgs, listSliceSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
          Observation.alignTo, Observation.default, LogicBuiltin.eval]
    | some a =>
      cases sb with
      | none =>
        simp [listSliceSlotResult, Term.interpret, symArgs, listSliceSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
          Observation.alignTo, Observation.default, LogicBuiltin.eval]
      | some b =>
        have hx := alignTo_list_slots (ι := ι) (η := η) x
        have ha := alignTo_integer_as (ι := ι) (η := η) a
        have hb := alignTo_integer_as (ι := ι) (η := η) b
        simp only [Term.interpret, listSliceSig, symArgs_listSlice, SymbolModel.applyRef,
          viewSort_list, viewSort_integer, resolve_fixed, Option.bind_some, hx, ha, hb]
        by_cases hc : 0 ≤ integerAs ι η a ∧ integerAs ι η a ≤ integerAs ι η b ∧
            integerAs ι η b ≤
              ((listSlotsOf (observeAs ι η .list x)).length : Int)
        · simp [listSliceSlotResult, LogicBuiltin.eval, hc, Observation.alignTo,
            Observation.default, Observation.sort]
        · simp [listSliceSlotResult, LogicBuiltin.eval, hc, Observation.alignTo,
            Observation.default]

theorem integerAs_add_term (a b : Term) :
    integerAs ι η (.add a b) = integerAs ι η a + integerAs ι η b := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

theorem integerAs_neg_term (a : Term) :
    integerAs ι η (.neg a) = -integerAs ι η a := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

theorem interpret_listSlice_listValue (root : List (Option Term)) (lo hi : Int)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hbound : lo + hi ≤ (root.length : Int)) :
    (listSliceTerm (.listValue root) (.integer lo)
      (.add (.measure .listLength (.listValue root)) (.neg (.integer hi)))).interpret ι η =
      some (.listValue ((interpretSlots ι η root).drop lo.toNat |>.take
        (root.length - lo.toNat - hi.toNat))) := by
  have hstop : integerAs ι η
      (.add (.measure .listLength (.listValue root)) (.neg (.integer hi))) =
      (root.length : Int) - hi := by
    simp [integerAs_add_term, integerAs_neg_term, integerAs_integer_value,
      integerAs_measure_listLength_listValue]
    omega
  have hslice :
      ((root.length : Int) - hi - lo).toNat = root.length - lo.toNat - hi.toNat := by
    have hloN : (lo.toNat : Int) = lo := Int.toNat_of_nonneg hlo
    have hhiN : (hi.toNat : Int) = hi := Int.toNat_of_nonneg hhi
    have hnon : 0 ≤ (root.length : Int) - hi - lo := by omega
    have h1 : (((root.length : Int) - hi - lo).toNat : Int) =
        (root.length : Int) - hi - lo := Int.toNat_of_nonneg hnon
    omega
  have hcond : 0 ≤ lo ∧ lo ≤ (root.length : Int) - hi ∧
      (root.length : Int) - hi ≤ ((interpretSlots ι η root).length : Int) := by
    rw [interpretSlots_length]
    omega
  have hlst : listSlotsOf (observeAs ι η .list (.listValue root)) =
      interpretSlots ι η root := by
    simp [observeAs, Term.interpret, Observation.sort, listSlotsOf]
  rw [show listSliceTerm (.listValue root) (.integer lo)
      (.add (.measure .listLength (.listValue root)) (.neg (.integer hi))) =
      Term.app (.builtin .listSlice) listSliceSig
        [some (.listValue root), some (.integer lo),
         some (.add (.measure .listLength (.listValue root)) (.neg (.integer hi)))] from rfl]
  rw [interpret_listSlice_slots (ι := ι) (η := η) (sx := some (.listValue root))
    (sa := some (.integer lo))
    (sb := some (.add (.measure .listLength (.listValue root)) (.neg (.integer hi))))]
  unfold listSliceSlotResult
  simp only [hlst, integerAs_integer_value, hstop]
  rw [if_pos hcond]
  simp [hslice]

def listAtSlotResult (ι : SymbolModel) (η : ObservationEnvModel) (sort : «Sort») (sx si : Option Term) : Observation :=
  match sx, si with
  | some x, some i =>
      let xs := listSlotsOf (observeAs ι η .list x)
      let ii := integerAs ι η i
      let o := if 0 ≤ ii ∧ ii < (xs.length : Int) then
          (xs[ii.toNat]?).join
        else none
      match o with
      | some v => if v.sort = sort then v else Observation.default sort
      | none => Observation.default sort
  | _, _ => Observation.default sort

theorem interpret_listAt_slots (sort : «Sort») (data : Option (DataName × ErasedTyList))
    (sx si : Option Term) :
    (Term.app (.builtin .listAt) (listAtSig sort data) [sx, si]).interpret ι η =
      some (listAtSlotResult ι η sort sx si) := by
  cases sx with
  | none =>
    cases si <;>
      simp [listAtSlotResult, Term.interpret, symArgs, listAtSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
        Observation.alignTo, Observation.default, LogicBuiltin.evalListAt]
  | some x =>
    cases si with
    | none =>
      simp [listAtSlotResult, Term.interpret, symArgs, listAtSig, SortSlot.viewSort, SortSlot.resolve, SymbolModel.applyRef,
        Observation.alignTo, Observation.default, LogicBuiltin.evalListAt]
    | some i =>
      have hx := alignTo_list_slots (ι := ι) (η := η) x
      have hi := alignTo_integer_as (ι := ι) (η := η) i
      simp only [Term.interpret, listAtSig, symArgs_listAt, SymbolModel.applyRef,
        viewSort_list, viewSort_integer, resolve_fixed, Option.bind_some, hx, hi]
      by_cases hc : 0 ≤ integerAs ι η i ∧
          integerAs ι η i < ((listSlotsOf (observeAs ι η .list x)).length : Int)
      · simp only [LogicBuiltin.evalListAt, hc, and_self, ite_true, listAtSlotResult]
        cases ho :
            ((listSlotsOf (observeAs ι η .list x))[((integerAs ι η i).toNat)]?).join with
        | none =>
          simp [ho, Observation.alignTo, Observation.default]
        | some v =>
          by_cases hs : v.sort = sort
          · simp [ho, hs, Observation.alignTo]
          · simp [ho, hs, Observation.alignTo, Observation.default]
      · simp [listAtSlotResult, hc, LogicBuiltin.evalListAt, Observation.alignTo, Observation.default]

private theorem termBind?_measure_listLength (ν : ObservationEnv) (x : Term) :
    termBind? ν (.measure .listLength x) =
      some (.measure .listLength (termBind ν x)) := by
  simp [termBind?, termBind]

theorem termBind?_stableInteger (ν : ObservationEnv) (t : Term) :
    termBind? ν (stableInteger t) = some (stableInteger (termBind ν t)) := by
  simp [stableInteger, termBind?, termBind, termBind_add, termBind_integer]

theorem termBind_listSliceTerm (ν : ObservationEnv) (x a b : Term) :
    termBind ν (listSliceTerm x a b) =
      .app (.builtin .listSlice) listSliceSig [termBind? ν x, termBind? ν a, termBind? ν b] := by
  simp [listSliceTerm, termBind_app, bindSlots, slotBind]

private theorem termBind_listAtTerm (ν : ObservationEnv) (sort : «Sort») (x i : Term) :
    termBind ν (listAtTerm sort x i) =
      .app (.builtin .listAt) (listAtSig sort) [termBind? ν x, termBind? ν i] := by
  simp [listAtTerm, termBind_app, bindSlots, slotBind]

theorem integerAs_stableInteger (t : Term) :
    integerAs ι η (stableInteger t) = integerAs ι η t := by
  simp only [stableInteger, integerAs_eq_integerD, Term.interpret, Observation.integerD]
  simp

private theorem observeAs_list_slots (t : Term) :
    observeAs ι η .list t = .listValue (listSlotsOf (observeAs ι η .list t)) := by
  obtain ⟨xs, hxs⟩ := observeAs_listValue (ι := ι) (η := η) t
  rw [hxs]
  rfl

theorem observeAs_list_of_interpret {t : Term} {ys : List (Option Observation)}
    (h : t.interpret ι η = some (.listValue ys)) :
    observeAs ι η .list t = .listValue ys := by
  simp [observeAs, h, Observation.sort]

theorem integerAs_integer_zero : integerAs ι η (.integer 0) = 0 := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem listSliceSlotResult_whole (x : Term) :
    listSliceSlotResult ι η (some x) (some (.integer 0))
      (some (.measure .listLength x)) =
      .listValue (listSlotsOf (observeAs ι η .list x)) := by
  unfold listSliceSlotResult
  have hz := integerAs_integer_zero (ι := ι) (η := η)
  have hl := integerAs_measure_listLength (ι := ι) (η := η) x
  simp only [hz, hl]
  have hcond : 0 ≤ (0 : Int) ∧
      0 ≤ ((listSlotsOf (observeAs ι η .list x)).length : Int) ∧
      ((listSlotsOf (observeAs ι η .list x)).length : Int) ≤
        ((listSlotsOf (observeAs ι η .list x)).length : Int) := by
    refine ⟨by omega, by exact_mod_cast Nat.zero_le _, by omega⟩
  rw [if_pos hcond]
  simp

theorem observeAs_list_sliceWhole (x : Term) (ν : ObservationEnv) :
    observeAs ι η .list (termBind ν (listSliceTerm x (.integer 0) (.measure .listLength x))) =
      observeAs ι η .list (termBind ν x) := by
  rw [termBind_listSliceTerm]
  have h0 : termBind? ν (.integer 0) = some (.integer 0) := rfl
  have hm : termBind? ν (.measure .listLength x) =
      some (.measure .listLength (termBind ν x)) := by
    simp [termBind?, termBind, termBind_measure]
  rw [h0, hm]
  have hls := interpret_listSlice_slots (ι := ι) (η := η)
    (sx := termBind? ν x) (sa := some (.integer 0))
    (sb := some (.measure .listLength (termBind ν x)))
  cases hx : termBind? ν x with
  | none =>
    have hterm : termBind ν x = .integer 0 := by simp [termBind, hx]
    have hls0 : (Term.app (.builtin .listSlice) listSliceSig
        [none, some (.integer 0), some (.measure .listLength (.integer 0))]).interpret ι η =
        some (.listValue []) := by
      have hh := hls
      simp only [hx, hterm, listSliceSlotResult] at hh
      exact hh
    rw [hterm]
    have hleft := observeAs_list_of_interpret (ι := ι) (η := η) hls0
    rw [hleft]
    simp [observeAs, Term.interpret, Observation.sort, Observation.default]
  | some x' =>
    have hterm : termBind ν x = x' := by simp [termBind, hx]
    rw [hterm]
    have hls' : (Term.app (.builtin .listSlice) listSliceSig
        [some x', some (.integer 0), some (.measure .listLength x')]).interpret ι η =
        some (listSliceSlotResult ι η (some x') (some (.integer 0))
          (some (.measure .listLength x'))) := by
      simpa [hx, hterm] using hls
    rw [listSliceSlotResult_whole] at hls'
    have hleft := observeAs_list_of_interpret (ι := ι) (η := η) hls'
    rw [hleft, observeAs_list_slots]
    simp [listSlotsOf]

theorem termBind?_listSliceTerm (ν : ObservationEnv) (x a b : Term) :
    termBind? ν (listSliceTerm x a b) = some (termBind ν (listSliceTerm x a b)) := by
  simp [listSliceTerm, termBind?, termBind_app, bindSlots, slotBind]

theorem termBind?_add (ν : ObservationEnv) (a b : Term) :
    termBind? ν (.add a b) = some (termBind ν (.add a b)) := by
  simp [termBind?, termBind, termBind_add]

private theorem integerAs_measure_listLength_interpret {t : Term} {ys : List (Option Observation)}
    (ht : t.interpret ι η = some (.listValue ys)) :
    integerAs ι η (.measure .listLength t) = (ys.length : Int) := by
  rw [integerAs_eq_integerD]
  simp [ht, Term.interpret, Observation.measure, Observation.integerD]

theorem length_take_drop_of_bounds {α : Type} (xs : List α) {a b : Int}
    (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ (xs.length : Int)) :
    (((xs.drop a.toNat).take (b - a).toNat).length : Int) = b - a := by
  have ha : (a.toNat : Int) = a := Int.toNat_of_nonneg h.1
  have hb : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
  have hba : 0 ≤ b - a := by omega
  have hdiff : (b - a).toNat = b.toNat - a.toNat := by omega
  have hlenNat : ((xs.drop a.toNat).take (b - a).toNat).length = b.toNat - a.toNat := by
    rw [List.length_take, List.length_drop]
    have hbNat : b.toNat ≤ xs.length := by omega
    have hle : b.toNat - a.toNat ≤ xs.length - a.toNat := by omega
    rw [hdiff, Nat.min_eq_left hle]
  have hcast : ((b.toNat - a.toNat : Nat) : Int) = b - a := by
    rw [Int.ofNat_sub (by omega : a.toNat ≤ b.toNat)]
    omega
  rw [hlenNat, hcast]

theorem getElem?_take_drop_of_bounds {α : Type} (xs : List α) {a b i : Int}
    (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ (xs.length : Int) ∧ 0 ≤ i ∧ i < b - a) :
    (((xs.drop a.toNat).take (b - a).toNat)[i.toNat]?) = xs[(a + i).toNat]? := by
  have ha : (a.toNat : Int) = a := Int.toNat_of_nonneg h.1
  have hi : (i.toNat : Int) = i := Int.toNat_of_nonneg h.2.2.2.1
  have hdiff : (b - a).toNat = b.toNat - a.toNat := by
    have hb : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
    omega
  have hiLt : i.toNat < (b - a).toNat := by
    have hba : 0 ≤ b - a := by omega
    have h1 : (i.toNat : Int) < b - a := by omega
    have h2 : ((b - a).toNat : Int) = b - a := Int.toNat_of_nonneg hba
    omega
  have hsum : (a + i).toNat = a.toNat + i.toNat := by
    have hai : 0 ≤ a + i := by omega
    have h1 : ((a + i).toNat : Int) = a + i := Int.toNat_of_nonneg hai
    omega
  rw [hsum]
  rw [List.getElem?_take_of_lt hiLt]
  rw [List.getElem?_drop]

theorem integerAs_measure_listSliceTerm (x a b : Term) (ν : ObservationEnv) :
    integerAs ι η (.measure .listLength
      (termBind ν (listSliceTerm x (stableInteger a) (stableInteger b)))) =
      let xs := listSlotsOf (observeAs ι η .list (termBind ν x))
      let ai := integerAs ι η (termBind ν a)
      let bi := integerAs ι η (termBind ν b)
      if 0 ≤ ai ∧ ai ≤ bi ∧ bi ≤ (xs.length : Int) then bi - ai else 0 := by
  rw [termBind_listSliceTerm]
  have hls : (Term.app (.builtin .listSlice) listSliceSig
      [termBind? ν x, some (stableInteger (termBind ν a)),
       some (stableInteger (termBind ν b))]).interpret ι η =
      some (listSliceSlotResult ι η (termBind? ν x)
        (some (stableInteger (termBind ν a)))
        (some (stableInteger (termBind ν b)))) := by
    have h := interpret_listSlice_slots (ι := ι) (η := η)
      (sx := termBind? ν x) (sa := termBind? ν (stableInteger a))
      (sb := termBind? ν (stableInteger b))
    simpa [termBind?_stableInteger] using h
  simp only [termBind?_stableInteger] at hls ⊢
  cases hx : termBind? ν x with
  | none =>
    have hterm : termBind ν x = .integer 0 := by simp [termBind, hx]
    have hls0 : (Term.app (.builtin .listSlice) listSliceSig
        [none, some (stableInteger (termBind ν a)),
         some (stableInteger (termBind ν b))]).interpret ι η =
        some (.listValue []) := by
      simpa [hx, listSliceSlotResult] using hls
    rw [integerAs_measure_listLength_interpret hls0]
    simp only [hterm, observeAs, Term.interpret, Observation.default, Observation.sort,
      listSlotsOf, List.length_nil, Int.ofNat_zero]
    by_cases hc : 0 ≤ integerAs ι η (termBind ν a) ∧
        integerAs ι η (termBind ν a) ≤ integerAs ι η (termBind ν b) ∧
        integerAs ι η (termBind ν b) ≤ (0 : Int)
    · have hzero : integerAs ι η (termBind ν b) - integerAs ι η (termBind ν a) = 0 := by omega
      simp [hc, hzero]
    · simp [hc]
  | some x' =>
    have hterm : termBind ν x = x' := by simp [termBind, hx]
    simp only [hx, hterm, integerAs_stableInteger] at hls ⊢
    let xs := listSlotsOf (observeAs ι η .list x')
    let ai := integerAs ι η (termBind ν a)
    let bi := integerAs ι η (termBind ν b)
    by_cases hc : 0 ≤ ai ∧ ai ≤ bi ∧ bi ≤ (xs.length : Int)
    · have hres : listSliceSlotResult ι η (some x')
          (some (stableInteger (termBind ν a)))
          (some (stableInteger (termBind ν b))) =
          .listValue ((xs.drop ai.toNat).take (bi - ai).toNat) := by
        simp [listSliceSlotResult, integerAs_stableInteger, xs, ai, bi, hc]
      rw [hres] at hls
      rw [integerAs_measure_listLength_interpret hls]
      have hlen := length_take_drop_of_bounds xs hc
      rw [if_pos hc]
      simpa [xs, ai, bi] using hlen
    · have hres : listSliceSlotResult ι η (some x')
          (some (stableInteger (termBind ν a)))
          (some (stableInteger (termBind ν b))) = .listValue [] := by
        simp [listSliceSlotResult, integerAs_stableInteger, xs, ai, bi, hc]
      rw [hres] at hls
      rw [integerAs_measure_listLength_interpret hls]
      rw [if_neg hc]
      simp

end

end BuiltinSchema

end Benitoite.Release.Refinement
