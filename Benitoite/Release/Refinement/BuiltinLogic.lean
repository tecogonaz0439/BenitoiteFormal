import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ValueSlotSound
import Benitoite.Release.Refinement.LogicDefs
import Benitoite.Release.Refinement.ReflectLeafCheck

/-! # 有限な論理補題の検査と置換像での健全性 -/
namespace Benitoite.Release.Refinement
namespace BuiltinSchema

theorem scalarOrder_sound_at {s : «Sort»} (hs : s ∈ scalarSorts)
    (r : ScalarRule) (hr : s ∈ orderedScalarSorts ∨ r ∈ equalityRules)
    (a b c : Term) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (scalarOrder s r a b c)).interpret ι η = true := by
  have ha := observeAs_sort (ι := ι) η s (termBind ν a)
  have hb := observeAs_sort (ι := ι) η s (termBind ν b)
  have hc := observeAs_sort (ι := ι) η s (termBind ν c)
  have h : r.test (fun o x y => x.compare o y)
      (observeAs ι η s (termBind ν a)) (observeAs ι η s (termBind ν b))
      (observeAs ι η s (termBind ν c)) = true := by
    rcases hr with hr | hr
    · exact observation_order_test hr _ _ _ ha hb hc r
    · rcases List.mem_append.mp hs with hs | hs
      · exact observation_order_test hs _ _ _ ha hb hc r
      · exact observation_equality_test hs _ _ _ ha hb hc r (by simpa [equalityRules] using hr)
  cases r <;> exact h

theorem characterCompare_sound_at (o : Comparison) (a b : Term)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (characterCompare o a b)).interpret ι η = true := by
  have ha := observeAs_sort (ι := ι) η .character (termBind ν a)
  have hb := observeAs_sort (ι := ι) η .character (termBind ν b)
  cases o <;> simp only [characterCompare, comparisonInteger, implies, predBind,
    Pred.interpret, Pred.atomValue, termBind_measure, characterCode_projection]
  all_goals cases ha' : observeAs ι η .character (termBind ν a) <;>
    simp only [ha', Observation.sort, reduceCtorEq] at ha <;> try contradiction
  all_goals cases hb' : observeAs ι η .character (termBind ν b) <;>
    simp only [hb', Observation.sort, reduceCtorEq] at hb <;> try contradiction
  all_goals simp [Observation.compare, Comparison.fromEqLt, ← Char.toNat_inj]
  all_goals omega

theorem floatClass_sound_at (w : FloatWidth) (c : FloatClass) (a b : Term)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (floatClass w c a b)).interpret ι η = true := by
  have ha := observeAs_sort (ι := ι) η (floatSort w) (termBind ν a)
  have hb := observeAs_sort (ι := ι) η (floatSort w) (termBind ν b)
  cases w with
  | binary32 =>
    simp only [floatSort] at ha hb
    cases ha' : observeAs ι η .float32 (termBind ν a) <;>
      simp only [ha', Observation.sort, reduceCtorEq] at ha <;> try contradiction
    cases hb' : observeAs ι η .float32 (termBind ν b) <;>
      simp only [hb', Observation.sort, reduceCtorEq] at hb <;> try contradiction
    rename_i x y
    have h := ieee_class_test (f := 23) (e := 8) (by decide)
      (UInt32.toNat_lt x) (UInt32.toNat_lt y) c
    cases c <;> simp only [floatClass, floatPartition, implies, floatSort, floatZero,
      predBind, Pred.interpret, Pred.atomValue]
    all_goals simp only [ha', hb']
    all_goals simpa [observeAs, Term.interpret, Observation.sort, Observation.compare,
      ieeeClassTest, ieeePartition, Bool.and_assoc, Bool.or_assoc] using h
  | binary64 =>
    simp only [floatSort] at ha hb
    cases ha' : observeAs ι η .float64 (termBind ν a) <;>
      simp only [ha', Observation.sort, reduceCtorEq] at ha <;> try contradiction
    cases hb' : observeAs ι η .float64 (termBind ν b) <;>
      simp only [hb', Observation.sort, reduceCtorEq] at hb <;> try contradiction
    rename_i x y
    have h := ieee_class_test (f := 52) (e := 11) (by decide)
      (UInt64.toNat_lt x) (UInt64.toNat_lt y) c
    cases c <;> simp only [floatClass, floatPartition, implies, floatSort, floatZero,
      predBind, Pred.interpret, Pred.atomValue]
    all_goals simp only [ha', hb']
    all_goals simpa [observeAs, Term.interpret, Observation.sort, Observation.compare,
      ieeeClassTest, ieeePartition, Bool.and_assoc, Bool.or_assoc] using h

theorem implies_sound_at {p q : Pred} (ν : ObservationEnv) (η : ObservationEnvModel)
    (h : (predBind ν p).interpret ι η = true → (predBind ν q).interpret ι η = true) :
    (predBind ν (implies p q)).interpret ι η = true := by
  simp only [implies, predBind, Pred.interpret]
  cases hp : (predBind ν p).interpret ι η <;> simp_all

theorem eqComplement_sound_at {s : «Sort»} (hs : s ∈ scalarSorts)
    (a b : Term) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (.compare s .ne a b)).interpret ι η =
      (predBind ν (.not (.compare s .eq a b))).interpret ι η := by
  exact observation_eq_ne hs _ _ (observeAs_sort η s _) (observeAs_sort η s _)

theorem orderComplement_sound_at {s : «Sort»} (hs : s = .character ∨ s = .decimal)
    (a b : Term) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (.compare s .ge a b)).interpret ι η =
      (predBind ν (.not (.compare s .lt a b))).interpret ι η ∧
    (predBind ν (.compare s .gt a b)).interpret ι η =
      (predBind ν (.not (.compare s .le a b))).interpret ι η := by
  exact observation_order_complement hs _ _ (observeAs_sort η s _) (observeAs_sort η s _)

theorem fieldTransfer_sound_at {s cs a b p q r}
    (atom : FieldAtom s cs a b p q) (hr : r ∈ fieldTransfer s cs a b p q)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν r).interpret ι η = true := by
  have forward {p q} (h : FieldAtom s cs a b p q) :
      (predBind ν (implies (.and (fieldRelation s cs none a b) p) q)).interpret ι η = true := by
    apply implies_sound_at ν η
    simp only [predBind, Pred.interpret, Bool.and_eq_true]
    intro ⟨rel, hp⟩
    have rel' := (fieldRelation_bind ν s cs none a b) ▸ rel
    exact ((h.bind ν).sound η rel').symm.trans hp
  simp only [fieldTransfer, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact forward atom
  · exact forward (.reverse atom)

theorem fieldCandidates_sound_at {s cs args p} (hp : p ∈ fieldCandidates s cs args)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν p).interpret ι η = true := by
  unfold fieldCandidates at hp
  split at hp
  · rename_i a b t
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · split at hp
        · rename_i hs
          have hs' : FieldRelation.Scalar s := by simpa [FieldRelation.Scalar] using hs
          obtain ⟨o, _, hp⟩ := List.mem_flatMap.mp hp
          rcases List.mem_append.mp hp with hp | hp
          · exact fieldTransfer_sound_at (.compareLeft hs' o t) hp ν η
          · exact fieldTransfer_sound_at (.compareRight hs' o t) hp ν η
        · simp at hp
      · split at hp
        · split at hp
          · exact fieldTransfer_sound_at (.constructorIs _ ‹_ ∈ cs›) hp ν η
          · simp at hp
        · simp at hp
    · split at hp
      · rename_i hs
        obtain ⟨form, _, hp⟩ := List.mem_flatMap.mp hp
        rcases List.mem_append.mp hp with hp | hp
        · exact fieldTransfer_sound_at
            (.regexMatchSubject (form := form) (cs := cs) (a := a) (b := b)
              (textA := some a) (textB := some b) (patternSlot := some t)
              (Or.inl rfl) (Or.inl rfl)) hp ν η
        · exact fieldTransfer_sound_at
            (.regexMatchPattern (form := form) (cs := cs) (a := a) (b := b)
              (textSlot := some t) (patternA := some a) (patternB := some b)
              (Or.inl rfl) (Or.inl rfl)) hp ν η
      · simp at hp
  · split at hp
    · exact fieldTransfer_sound_at (.charactersIn _ _) hp ν η
    · simp at hp
  · rename_i a b
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨w, _, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨c, _, hp⟩ := List.mem_flatMap.mp hp
      exact fieldTransfer_sound_at (.floatClass w c) hp ν η
    · split at hp
      · rename_i hs
        obtain ⟨form, _, hp⟩ := List.mem_flatMap.mp hp
        exact fieldTransfer_sound_at
          (.regexPatternArg (form := form) (cs := cs) (a := a) (b := b)
            (patternA := some a) (patternB := some b)
            (Or.inl rfl) (Or.inl rfl)) hp ν η
      · simp at hp
  · simp at hp

theorem measuredCandidates_sound_at {a b p} (hp : p ∈ measuredCandidates a b)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν p).interpret ι η = true := by
  unfold measuredCandidates at hp
  split at hp
  · rename_i h
    obtain ⟨ha, hb, o, _, _, ia, ib⟩ := sameClosedObservation_sound (ι := ι) h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
    have bound (t : Term) (h : t.Closed) : termBind ν t = t := by
      have hh := Term.bind_congr (σ := ν) (τ := fun i => some (.var i))
        (Term.varsIn_mono h (fun i hi => by omega))
      simp only [termBind, hh, termBind?_id, Option.getD_some]
    have hai : a.interpret ι η = some o := (Term.interpret_closed ha η).trans ia
    have hbi : b.interpret ι η = some o := (Term.interpret_closed hb η).trans ib
    simp [predBind, termBind_measure, bound a ha, bound b hb,
      Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, hai, hbi]
  · simp at hp

/-- 置換はスロットの数を変えない。 -/
private theorem bindSlots_length (ν : ObservationEnv) (slots : List (Option Term)) :
    (bindSlots ν slots).length = slots.length := by
  induction slots with
  | nil => rfl
  | cons x xs ih => simp [bindSlots, ih]

/-- 要素を並べたリストの値の長さは、任意の置換像と全域の解釈でスロットの数に等しい。
閉性や要素の観測の成功を仮定しない。 -/
theorem listValueLength_sound_at (slots : List (Option Term))
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (.eq (.measure .listLength (.listValue slots)) (.integer slots.length))).interpret ι η = true := by
  simp [predBind, termBind_measure, termBind_listValue, Pred.interpret, Pred.atomValue, integerAs,
    observeAs, Term.interpret, Observation.measure, Observation.sort, bindSlots_length,
    interpretSlots_length]

private theorem bindSlots_lookup (ν : ObservationEnv) (xs : List (Option Term)) (i : Nat) :
    (bindSlots ν xs)[i]? = xs[i]?.map (slotBind ν) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [bindSlots, slotBind, ih]

private theorem alignTo_integer (o : Option Observation) :
    Observation.alignTo (some .integer) o =
      some (.integer (Observation.integerD o)) := by
  cases o with
  | none => rfl
  | some x =>
    cases x <;> simp [Observation.alignTo, Observation.integerD, Observation.default,
      Observation.sort]

private theorem integerAs_bind_integer (η : ObservationEnvModel) (ν : ObservationEnv) (c : Int) :
    integerAs ι η (termBind ν (.integer c)) = c := by
  simp only [termBind_integer, integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem integerAs_intDivApp (u : Term) (k : Int) (hk : k ≠ 0) :
    integerAs ι η (.app (.builtin .intDiv) intDivSig [some u, some (.integer k)]) =
      (integerAs ι η u).tdiv k := by
  rw [integerAs_eq_integerD, integerAs_eq_integerD]
  simp [Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval, symArgs, intDivSig,
    SortSlot.viewSort, SortSlot.resolve, Option.bind_some, alignTo_integer,
    Observation.default, Observation.integerD, Observation.sort, hk]

private theorem integerAs_intModApp (u : Term) (k : Int) (hk : k ≠ 0) :
    integerAs ι η (.app (.builtin .intMod) intDivSig [some u, some (.integer k)]) =
      (integerAs ι η u).tmod k := by
  rw [integerAs_eq_integerD, integerAs_eq_integerD]
  simp [Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval, symArgs, intDivSig,
    SortSlot.viewSort, SortSlot.resolve, Option.bind_some, alignTo_integer,
    Observation.default, Observation.integerD, Observation.sort, hk]

private theorem integerAs_bind_intDiv (η : ObservationEnvModel) (ν : ObservationEnv)
    (a : Term) (k : Int) (hk : k ≠ 0) :
    integerAs ι η (termBind ν (intDivApp a k)) =
      (integerAs ι η (termBind ν a)).tdiv k := by
  cases h : termBind? ν a with
  | none =>
    have hterm : termBind ν (intDivApp a k) =
        .app (.builtin .intDiv) intDivSig [none, some (.integer k)] := by
      simp [intDivApp, termBind_app, bindSlots, slotBind, termBind?, h]
    have hb : termBind ν a = .integer 0 := by simp [termBind, h]
    rw [hterm, hb, integerAs_eq_integerD, integerAs_eq_integerD]
    simp [Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval, symArgs, intDivSig,
      SortSlot.viewSort, SortSlot.resolve, Observation.alignTo, Observation.default,
      Observation.integerD, Observation.sort, hk, Int.zero_tdiv]
  | some u =>
    have hterm : termBind ν (intDivApp a k) =
        .app (.builtin .intDiv) intDivSig [some u, some (.integer k)] := by
      simp [intDivApp, termBind_app, bindSlots, slotBind, termBind?, h]
    have hub : termBind ν a = u := by simp [termBind, h]
    rw [hterm, hub]
    exact integerAs_intDivApp u k hk

private theorem integerAs_bind_intMod (η : ObservationEnvModel) (ν : ObservationEnv)
    (a : Term) (k : Int) (hk : k ≠ 0) :
    integerAs ι η (termBind ν (intModApp a k)) =
      (integerAs ι η (termBind ν a)).tmod k := by
  cases h : termBind? ν a with
  | none =>
    have hterm : termBind ν (intModApp a k) =
        .app (.builtin .intMod) intDivSig [none, some (.integer k)] := by
      simp [intModApp, termBind_app, bindSlots, slotBind, termBind?, h]
    have hb : termBind ν a = .integer 0 := by simp [termBind, h]
    rw [hterm, hb, integerAs_eq_integerD, integerAs_eq_integerD]
    simp [Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval, symArgs, intDivSig,
      SortSlot.viewSort, SortSlot.resolve, Observation.alignTo, Observation.default,
      Observation.integerD, Observation.sort, hk, Int.zero_tmod]
  | some u =>
    have hterm : termBind ν (intModApp a k) =
        .app (.builtin .intMod) intDivSig [some u, some (.integer k)] := by
      simp [intModApp, termBind_app, bindSlots, slotBind, termBind?, h]
    have hub : termBind ν a = u := by simp [termBind, h]
    rw [hterm, hub]
    exact integerAs_intModApp u k hk

private theorem tmod_bounds_int (a k : Int) (hk : k ≠ 0) :
    (0 ≤ a → 0 ≤ a.tmod k ∧ a.tmod k ≤ Int.ofNat (k.natAbs - 1)) ∧
    (a < 0 → -(Int.ofNat (k.natAbs - 1)) ≤ a.tmod k ∧ a.tmod k ≤ 0) := by
  have hposNat : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hbpos : (0 : Int) < (k.natAbs : Int) := by exact_mod_cast hposNat
  have hsub : Int.ofNat (k.natAbs - 1) = (k.natAbs : Int) - 1 := by
    have h := Int.ofNat_sub (m := 1) (n := k.natAbs) (by omega)
    simpa using h
  have hnorm : ∀ x : Int, x.tmod k = x.tmod (k.natAbs : Int) := by
    intro x
    by_cases hk0 : 0 ≤ k
    · rw [show (k.natAbs : Int) = k from Int.ofNat_natAbs_of_nonneg hk0]
    · have hkneg : k ≤ 0 := by omega
      rw [show (k.natAbs : Int) = -k from Int.ofNat_natAbs_of_nonpos hkneg, Int.tmod_neg]
  constructor
  · intro ha0
    constructor
    · rw [hnorm a]
      exact Int.tmod_nonneg (k.natAbs : Int) ha0
    · have hlt : a.tmod (k.natAbs : Int) < (k.natAbs : Int) :=
        Int.tmod_lt_of_pos a hbpos
      have hhi := Int.le_sub_one_of_lt hlt
      rwa [hnorm a, hsub]
  · intro han
    have hapos : 0 ≤ -a := by omega
    have hlo : 0 ≤ (-a).tmod k := by
      rw [hnorm (-a)]
      exact Int.tmod_nonneg (k.natAbs : Int) hapos
    have hhi : (-a).tmod k ≤ Int.ofNat (k.natAbs - 1) := by
      have hlt : (-a).tmod (k.natAbs : Int) < (k.natAbs : Int) :=
        Int.tmod_lt_of_pos (-a) hbpos
      have hle := Int.le_sub_one_of_lt hlt
      rwa [hnorm (-a), hsub]
    rw [Int.neg_tmod] at hlo hhi
    constructor
    · rw [hsub]
      omega
    · omega

/-- 定数の除数の商と余りの関係は、任意の置換像と環境で成り立つ。 -/
theorem divModCandidates_sound_at (k : Int) (a : Term) (hk : k ≠ 0)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (divModPredicate k a)).interpret ι η = true := by
  have hdiv := integerAs_bind_intDiv (ι := ι) η ν a k hk
  have hmod := integerAs_bind_intMod (ι := ι) η ν a k hk
  have hrel : integerAs ι η (termBind ν a) =
      k * (integerAs ι η (termBind ν a)).tdiv k +
        (integerAs ι η (termBind ν a)).tmod k :=
    (Int.mul_tdiv_add_tmod _ _).symm
  have hkpos : (0 : Int) < Int.ofNat k.natAbs := by
    simpa using (Int.natAbs_pos.mpr hk)
  have hbound := tmod_bounds_int (integerAs ι η (termBind ν a)) k hk
  have hbound' :
      (0 ≤ integerAs ι η (termBind ν a) ∧
        0 ≤ (integerAs ι η (termBind ν a)).tmod k ∧
        (integerAs ι η (termBind ν a)).tmod k ≤ Int.ofNat (k.natAbs - 1)) ∨
      (integerAs ι η (termBind ν a) < 0 ∧
        -(Int.ofNat (k.natAbs - 1)) ≤ (integerAs ι η (termBind ν a)).tmod k ∧
        (integerAs ι η (termBind ν a)).tmod k ≤ 0) := by
    by_cases hn : 0 ≤ integerAs ι η (termBind ν a)
    · exact .inl ⟨hn, (hbound.1 hn).1, (hbound.1 hn).2⟩
    · exact .inr ⟨by omega, (hbound.2 (by omega)).1, (hbound.2 (by omega)).2⟩
  simp only [divModPredicate, predBind, Pred.interpret, Pred.atomValue,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    integerAs_bind_add, integerAs_bind_neg, integerAs_bind_scale,
    integerAs_bind_integer, hdiv, hmod]
  exact ⟨hrel, hbound'⟩


section
variable {ι : SymbolModel} {η : ObservationEnvModel}

private theorem bindSlots_drop (ν : ObservationEnv) (xs : List (Option Term)) (n : Nat) :
    bindSlots ν (xs.drop n) = (bindSlots ν xs).drop n := by
  induction xs generalizing n with
  | nil => simp [bindSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases x <;> simp [bindSlots, slotBind, ih]

private theorem bindSlots_take (ν : ObservationEnv) (xs : List (Option Term)) (n : Nat) :
    bindSlots ν (xs.take n) = (bindSlots ν xs).take n := by
  induction xs generalizing n with
  | nil => simp [bindSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases x <;> simp [bindSlots, slotBind, ih]

private theorem interpretSlots_drop (xs : List (Option Term)) (n : Nat) :
    interpretSlots ι η (xs.drop n) = (interpretSlots ι η xs).drop n := by
  induction xs generalizing n with
  | nil => simp [interpretSlots]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases x <;> simp [interpretSlots, ih]

private theorem interpretSlots_take (xs : List (Option Term)) (n : Nat) :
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
private def listSlotsOf : Observation → List (Option Observation)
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

private theorem integerAs_measure_listLength (t : Term) :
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

private theorem integerAs_integer_value (n : Int) :
    integerAs ι η (.integer n) = n := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem integerAs_measure_listLength_listValue (root : List (Option Term)) :
    integerAs ι η (.measure .listLength (.listValue root)) = (root.length : Int) := by
  rw [integerAs_eq_integerD]
  simp [Term.interpret, Observation.measure, Observation.integerD, interpretSlots_length]

private def listSliceSlotResult (ι : SymbolModel) (η : ObservationEnvModel) (sx sa sb : Option Term) : Observation :=
  match sx, sa, sb with
  | some x, some a, some b =>
      let xs := listSlotsOf (observeAs ι η .list x)
      let ai := integerAs ι η a
      let bi := integerAs ι η b
      if 0 ≤ ai ∧ ai ≤ bi ∧ bi ≤ (xs.length : Int) then
        .listValue ((xs.drop ai.toNat).take (bi - ai).toNat)
      else .listValue []
  | _, _, _ => .listValue []

private theorem interpret_listSlice_slots (sx sa sb : Option Term) :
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

private theorem integerAs_add_term (a b : Term) :
    integerAs ι η (.add a b) = integerAs ι η a + integerAs ι η b := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem integerAs_neg_term (a : Term) :
    integerAs ι η (.neg a) = -integerAs ι η a := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem interpret_listSlice_listValue (root : List (Option Term)) (lo hi : Int)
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

private def listAtSlotResult (ι : SymbolModel) (η : ObservationEnvModel) (sort : «Sort») (sx si : Option Term) : Observation :=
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

private theorem interpret_listAt_slots (sort : «Sort») (data : Option (DataName × ErasedTyList))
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

private theorem termBind?_stableInteger (ν : ObservationEnv) (t : Term) :
    termBind? ν (stableInteger t) = some (stableInteger (termBind ν t)) := by
  simp [stableInteger, termBind?, termBind, termBind_add, termBind_integer]

private theorem termBind_listSliceTerm (ν : ObservationEnv) (x a b : Term) :
    termBind ν (listSliceTerm x a b) =
      .app (.builtin .listSlice) listSliceSig [termBind? ν x, termBind? ν a, termBind? ν b] := by
  simp [listSliceTerm, termBind_app, bindSlots, slotBind]

private theorem termBind_listAtTerm (ν : ObservationEnv) (sort : «Sort») (x i : Term) :
    termBind ν (listAtTerm sort x i) =
      .app (.builtin .listAt) (listAtSig sort) [termBind? ν x, termBind? ν i] := by
  simp [listAtTerm, termBind_app, bindSlots, slotBind]

private theorem integerAs_stableInteger (t : Term) :
    integerAs ι η (stableInteger t) = integerAs ι η t := by
  simp only [stableInteger, integerAs_eq_integerD, Term.interpret, Observation.integerD]
  simp

private theorem observeAs_list_slots (t : Term) :
    observeAs ι η .list t = .listValue (listSlotsOf (observeAs ι η .list t)) := by
  obtain ⟨xs, hxs⟩ := observeAs_listValue (ι := ι) (η := η) t
  rw [hxs]
  rfl

private theorem observeAs_list_of_interpret {t : Term} {ys : List (Option Observation)}
    (h : t.interpret ι η = some (.listValue ys)) :
    observeAs ι η .list t = .listValue ys := by
  simp [observeAs, h, Observation.sort]

private theorem integerAs_integer_zero : integerAs ι η (.integer 0) = 0 := by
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

private theorem observeAs_list_sliceWhole (x : Term) (ν : ObservationEnv) :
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

private theorem termBind?_listSliceTerm (ν : ObservationEnv) (x a b : Term) :
    termBind? ν (listSliceTerm x a b) = some (termBind ν (listSliceTerm x a b)) := by
  simp [listSliceTerm, termBind?, termBind_app, bindSlots, slotBind]

private theorem termBind?_add (ν : ObservationEnv) (a b : Term) :
    termBind? ν (.add a b) = some (termBind ν (.add a b)) := by
  simp [termBind?, termBind, termBind_add]

private theorem integerAs_measure_listLength_interpret {t : Term} {ys : List (Option Observation)}
    (ht : t.interpret ι η = some (.listValue ys)) :
    integerAs ι η (.measure .listLength t) = (ys.length : Int) := by
  rw [integerAs_eq_integerD]
  simp [ht, Term.interpret, Observation.measure, Observation.integerD]

private theorem length_take_drop_of_bounds {α : Type} (xs : List α) {a b : Int}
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

private theorem getElem?_take_drop_of_bounds {α : Type} (xs : List α) {a b i : Int}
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

private theorem integerAs_measure_listSliceTerm (x a b : Term) (ν : ObservationEnv) :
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

private theorem listSliceLengthCandidates_sound_at (x a b : Term)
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

private theorem listAtSliceCandidates_sound_at (sort : «Sort»)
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

private theorem listSliceWholeCandidates_sound_at (x : Term)
    (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (listSliceWholePredicate x)).interpret ι η = true := by
  unfold listSliceWholePredicate
  have hboth := observeAs_list_sliceWhole (ι := ι) (η := η) x ν
  simp [predBind, Pred.interpret, Pred.atomValue, hboth, Observation.structEq_refl]

private theorem alignTo_string_observeAs (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    Observation.alignTo (some .string) (t.interpret ι η) =
      some (observeAs ι η .string t) := by
  unfold observeAs Observation.alignTo
  cases t.interpret ι η <;> simp [Observation.default]

private def regexStringSlotValue (ι : SymbolModel) (η : ObservationEnvModel)
    (slot : Option Term) : Observation :=
  match slot with
  | none => .string ""
  | some t => observeAs ι η .string t

private theorem regexStringSlotValue_string (ι : SymbolModel) (η : ObservationEnvModel)
    (slot : Option Term) :
    ∃ s : String, regexStringSlotValue ι η slot = .string s := by
  cases slot with
  | none => exact ⟨"", rfl⟩
  | some t =>
    generalize h : observeAs ι η .string t = o
    have ho := observeAs_sort (ι := ι) η .string t
    rw [h] at ho
    cases o <;> simp only [Observation.sort, reduceCtorEq] at ho <;> try contradiction
    rename_i s
    exact ⟨s, by rw [regexStringSlotValue, h]⟩

private theorem symArgs_regexMatch_two (ι : SymbolModel) (η : ObservationEnvModel)
    (x y : Option Term) :
    symArgs ι η [.fixed .string, .fixed .string] [x, y] =
      [some (regexStringSlotValue ι η x), some (regexStringSlotValue ι η y)] := by
  cases x <;> cases y <;>
    simp [symArgs, regexStringSlotValue, SortSlot.viewSort, alignTo_string_observeAs]

private theorem symArgs_regexPattern_one (ι : SymbolModel) (η : ObservationEnvModel)
    (x : Option Term) :
    symArgs ι η [.fixed .string] [x] =
      [some (regexStringSlotValue ι η x)] := by
  cases x <;>
    simp [symArgs, regexStringSlotValue, SortSlot.viewSort, alignTo_string_observeAs]

private theorem regexMatchAtomSlots_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (x y : Option Term) :
    (regexMatchAtomSlots x y).interpret ι η =
      match regexStringSlotValue ι η x, regexStringSlotValue ι η y with
      | .string text, .string pattern => Regex.matchesPattern pattern text
      | _,_ => false := by
  obtain ⟨sx, hsx⟩ := regexStringSlotValue_string ι η x
  obtain ⟨sy, hsy⟩ := regexStringSlotValue_string ι η y
  simp only [regexMatchAtomSlots, regexMatchAtomSlotsForm, regexMatchTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, Pred.interpret, Pred.atomValue,
    regexMatchSig, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
    symArgs_regexMatch_two, hsx, hsy, SortSlot.resolve, Observation.alignTo,
    observeAs, Observation.compare, Comparison.fromEqLt, Observation.sort]
  by_cases hm : Regex.matchesPattern sy sx <;> simp [hm, Pred.interpret, Pred.atomValue,
    regexMatchAtomSlotsForm, RegexAtomForm.comparison, RegexAtomForm.constant,
    regexMatchTermSlots, regexMatchSig, Term.interpret, SymbolModel.applyRef,
    LogicBuiltin.eval, symArgs_regexMatch_two, hsx, hsy, SortSlot.resolve,
    Observation.alignTo, observeAs, Observation.compare, Comparison.fromEqLt,
    Observation.sort]

private theorem regexPatternAtomSlots_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (x : Option Term) :
    (regexPatternAtomSlots x).interpret ι η =
      match regexStringSlotValue ι η x with
      | .string pattern => Regex.isValidPattern pattern
      | _ => false := by
  obtain ⟨sx, hsx⟩ := regexStringSlotValue_string ι η x
  simp only [regexPatternAtomSlots, regexPatternAtomSlotsForm, regexPatternTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, Pred.interpret, Pred.atomValue,
    regexPatternSig, Term.interpret, SymbolModel.applyRef, LogicBuiltin.eval,
    symArgs_regexPattern_one, hsx, SortSlot.resolve, Observation.alignTo,
    observeAs, Observation.compare, Comparison.fromEqLt, Observation.sort]
  by_cases hm : Regex.isValidPattern sx <;> simp [hm, Pred.interpret, Pred.atomValue,
    regexPatternAtomSlotsForm, RegexAtomForm.comparison, RegexAtomForm.constant,
    regexPatternTermSlots, regexPatternSig, Term.interpret, SymbolModel.applyRef,
    LogicBuiltin.eval, symArgs_regexPattern_one, hsx, SortSlot.resolve,
    Observation.alignTo, observeAs, Observation.compare, Comparison.fromEqLt,
    Observation.sort]

private theorem regexStringSlotValue_termBind (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (t : Term) :
    regexStringSlotValue ι η (termBind? ν t) =
      observeAs ι η .string (termBind ν t) := by
  cases ht : termBind? ν t with
  | none =>
    have hbind : termBind ν t = .integer 0 := by simp [termBind, ht]
    simp [regexStringSlotValue, ht, hbind, observeAs, Term.interpret,
      Observation.sort, Observation.default]
  | some v =>
    have hbind : termBind ν t = v := by simp [termBind, ht]
    simp [regexStringSlotValue, ht, hbind]

private theorem predBind_regexMatchAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (text pattern : Term) :
    (predBind ν (regexMatchAtom text pattern)).interpret ι η =
      (regexMatchAtom (termBind ν text) (termBind ν pattern)).interpret ι η := by
  rw [regexMatchAtom_bind]
  rw [show regexMatchAtom (termBind ν text) (termBind ν pattern) =
      regexMatchAtomSlots (some (termBind ν text)) (some (termBind ν pattern)) from rfl]
  rw [regexMatchAtomSlots_interpret, regexMatchAtomSlots_interpret]
  rw [regexStringSlotValue_termBind, regexStringSlotValue_termBind]
  simp [regexStringSlotValue]

private theorem predBind_regexPatternAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) (pattern : Term) :
    (predBind ν (regexPatternAtom pattern)).interpret ι η =
      (regexPatternAtom (termBind ν pattern)).interpret ι η := by
  rw [regexPatternAtom_bind]
  rw [show regexPatternAtom (termBind ν pattern) =
      regexPatternAtomSlots (some (termBind ν pattern)) from rfl]
  rw [regexPatternAtomSlots_interpret, regexPatternAtomSlots_interpret]
  rw [regexStringSlotValue_termBind]
  simp [regexStringSlotValue]

private theorem regexMatchAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (text pattern : Term) :
    (regexMatchAtom text pattern).interpret ι η =
      match observeAs ι η .string text, observeAs ι η .string pattern with
      | .string textValue, .string patternValue => Regex.matchesPattern patternValue textValue
      | _,_ => false := by
  have h := regexMatchAtomSlots_interpret ι η (some text) (some pattern)
  simpa [regexMatchAtom, regexMatchAtomForm, regexMatchAtomSlots,
    regexMatchAtomSlotsForm, regexMatchTerm, regexMatchTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, regexStringSlotValue] using h

private theorem regexPatternAtom_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (pattern : Term) :
    (regexPatternAtom pattern).interpret ι η =
      match observeAs ι η .string pattern with
      | .string patternValue => Regex.isValidPattern patternValue
      | _ => false := by
  have h := regexPatternAtomSlots_interpret ι η (some pattern)
  simpa [regexPatternAtom, regexPatternAtomForm, regexPatternAtomSlots,
    regexPatternAtomSlotsForm, regexPatternTerm, regexPatternTermSlots,
    RegexAtomForm.comparison, RegexAtomForm.constant, regexStringSlotValue] using h

private theorem predBind_implies_interpret (ι : SymbolModel) (η : ObservationEnvModel)
    (ν : ObservationEnv) {p q p' q' : Pred}
    (hp : (predBind ν p).interpret ι η = p'.interpret ι η)
    (hq : (predBind ν q).interpret ι η = q'.interpret ι η) :
    (predBind ν (implies p q)).interpret ι η = (implies p' q').interpret ι η := by
  unfold implies
  simp only [predBind, Pred.interpret]
  rw [hp, hq]

private theorem predBind_regexMatchAtom_interpret_bool (ι : SymbolModel)
    (η : ObservationEnvModel) (ν : ObservationEnv) (text pattern : Term) :
    (predBind ν (regexMatchAtom text pattern)).interpret ι η =
      match observeAs ι η .string (termBind ν text),
            observeAs ι η .string (termBind ν pattern) with
      | .string textValue, .string patternValue => Regex.matchesPattern patternValue textValue
      | _,_ => false := by
  rw [predBind_regexMatchAtom_interpret, regexMatchAtom_interpret]

private theorem predBind_regexPatternAtom_interpret_bool (ι : SymbolModel)
    (η : ObservationEnvModel) (ν : ObservationEnv) (pattern : Term) :
    (predBind ν (regexPatternAtom pattern)).interpret ι η =
      match observeAs ι η .string (termBind ν pattern) with
      | .string patternValue => Regex.isValidPattern patternValue
      | _ => false := by
  rw [predBind_regexPatternAtom_interpret, regexPatternAtom_interpret]

private theorem predBind_regexLengthBoundPredicate (ν : ObservationEnv) (text : Term)
    (lo : Nat) (hi : Option Nat) :
    predBind ν (regexLengthBoundPredicate text lo hi) =
      regexLengthBoundPredicate (termBind ν text) lo hi := by
  unfold regexLengthBoundPredicate
  cases hi <;> simp [predBind, termBind_measure]

private theorem predBind_regexConjunction_atoms (ν : ObservationEnv) (text : Term)
    (ps : List String) :
    (predBind ν (regexConjunction (ps.map fun p => regexMatchAtom text (.string p)))).interpret ι η =
      (regexConjunction (ps.map fun p => regexMatchAtom (termBind ν text) (.string p))).interpret ι η := by
  induction ps with
  | nil => simp [regexConjunction, predBind, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simpa [regexConjunction] using
        predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
    | cons q qs =>
      have hp := predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
      have hp' : (predBind ν (regexMatchAtom text (.string p))).interpret ι η =
          (regexMatchAtom (termBind ν text) (.string p)).interpret ι η := by
        simpa using hp
      have hleft : regexConjunction
          ((p :: q :: qs).map fun s => regexMatchAtom text (.string s)) =
          .and (regexMatchAtom text (.string p))
            (regexConjunction ((q :: qs).map fun s => regexMatchAtom text (.string s))) := rfl
      have hright : regexConjunction
          ((p :: q :: qs).map fun s => regexMatchAtom (termBind ν text) (.string s)) =
          .and (regexMatchAtom (termBind ν text) (.string p))
            (regexConjunction ((q :: qs).map fun s =>
              regexMatchAtom (termBind ν text) (.string s))) := rfl
      rw [hleft, hright]
      change ((predBind ν (regexMatchAtom text (.string p))).interpret ι η &&
          (predBind ν (regexConjunction ((q :: qs).map fun s =>
            regexMatchAtom text (.string s)))).interpret ι η) =
        ((regexMatchAtom (termBind ν text) (.string p)).interpret ι η &&
          (regexConjunction ((q :: qs).map fun s =>
            regexMatchAtom (termBind ν text) (.string s))).interpret ι η)
      rw [hp', ih]

private theorem predBind_regexDisjunction_atoms (ν : ObservationEnv) (text : Term)
    (ps : List String) :
    (predBind ν (regexDisjunction (ps.map fun p => regexMatchAtom text (.string p)))).interpret ι η =
      (regexDisjunction (ps.map fun p => regexMatchAtom (termBind ν text) (.string p))).interpret ι η := by
  induction ps with
  | nil => simp [regexDisjunction, predBind, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simpa [regexDisjunction] using
        predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
    | cons q qs =>
      have hp := predBind_regexMatchAtom_interpret (ι := ι) (η := η) ν text (.string p)
      have hp' : (predBind ν (regexMatchAtom text (.string p))).interpret ι η =
          (regexMatchAtom (termBind ν text) (.string p)).interpret ι η := by
        simpa using hp
      have hleft : regexDisjunction
          ((p :: q :: qs).map fun s => regexMatchAtom text (.string s)) =
          .or (regexMatchAtom text (.string p))
            (regexDisjunction ((q :: qs).map fun s => regexMatchAtom text (.string s))) := rfl
      have hright : regexDisjunction
          ((p :: q :: qs).map fun s => regexMatchAtom (termBind ν text) (.string s)) =
          .or (regexMatchAtom (termBind ν text) (.string p))
            (regexDisjunction ((q :: qs).map fun s =>
              regexMatchAtom (termBind ν text) (.string s))) := rfl
      rw [hleft, hright]
      change ((predBind ν (regexMatchAtom text (.string p))).interpret ι η ||
          (predBind ν (regexDisjunction ((q :: qs).map fun s =>
            regexMatchAtom text (.string s)))).interpret ι η) =
        ((regexMatchAtom (termBind ν text) (.string p)).interpret ι η ||
          (regexDisjunction ((q :: qs).map fun s =>
            regexMatchAtom (termBind ν text) (.string s))).interpret ι η)
      rw [hp', ih]

private theorem predBind_charactersBytesBoundPredicate (ν : ObservationEnv) (text : Term)
    (lo hi : Char) :
    predBind ν (charactersBytesBoundPredicate text lo hi) =
      charactersBytesBoundPredicate (termBind ν text) lo hi := by
  unfold charactersBytesBoundPredicate
  simp [predBind, termBind_measure, termBind_scale]

private theorem regexConjunction_interpret_all (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} (h : (regexConjunction ps).interpret ι η = true) :
    ∀ p ∈ ps, p.interpret ι η = true := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    cases ps with
    | nil =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hnil
      · simpa [regexConjunction] using h
      · cases hnil
    | cons r rs =>
      simp only [regexConjunction, Pred.interpret, Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact h.1
      · exact ih h.2 q hmem

private theorem regexConjunction_interpret_of_all (ι : SymbolModel) (η : ObservationEnvModel)
    (ps : List Pred) (h : ∀ p ∈ ps, p.interpret ι η = true) :
    (regexConjunction ps).interpret ι η = true := by
  induction ps with
  | nil => simp [regexConjunction, Pred.interpret, Pred.atomValue]
  | cons p ps ih =>
    cases ps with
    | nil => simpa [regexConjunction] using h p (by simp)
    | cons q qs =>
      have hp := h p (by simp)
      have htail : ∀ r ∈ (q :: qs), r.interpret ι η = true := by
        intro r hr; exact h r (List.mem_cons_of_mem p hr)
      simp [regexConjunction, Pred.interpret, hp, ih htail]

private theorem regexDisjunction_interpret_true_mem (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} (h : (regexDisjunction ps).interpret ι η = true) :
    ∃ p ∈ ps, p.interpret ι η = true := by
  induction ps with
  | nil => simp [regexDisjunction, Pred.interpret, Pred.atomValue] at h
  | cons p ps ih =>
    cases ps with
    | nil =>
      refine ⟨p, by simp, ?_⟩
      simpa [regexDisjunction] using h
    | cons q qs =>
      simp only [regexDisjunction, Pred.interpret, Bool.or_eq_true] at h
      rcases h with hp | htail
      · exact ⟨p, by simp, hp⟩
      · obtain ⟨r, hr, htrue⟩ := ih htail
        exact ⟨r, List.mem_cons_of_mem p hr, htrue⟩

private theorem regexDisjunction_interpret_of_mem (ι : SymbolModel) (η : ObservationEnvModel)
    {ps : List Pred} {p : Pred} (hp : p ∈ ps) (h : p.interpret ι η = true) :
    (regexDisjunction ps).interpret ι η = true := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    cases qs with
    | nil =>
      rcases List.mem_cons.mp hp with rfl | hnil
      · simpa [regexDisjunction] using h
      · cases hnil
    | cons r rs =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [regexDisjunction, Pred.interpret, h]
      · have htail := ih hmem
        simp [regexDisjunction, Pred.interpret, htail]

private theorem observeAs_string_literal (ι : SymbolModel) (η : ObservationEnvModel)
    (s : String) : observeAs ι η .string (.string s) = .string s := by
  simp [observeAs, Term.interpret, Observation.sort]

private theorem observeAs_string_exists (ι : SymbolModel) (η : ObservationEnvModel) (t : Term) :
    ∃ s : String, observeAs ι η .string t = .string s := by
  have h := regexStringSlotValue_string ι η (some t)
  simpa [regexStringSlotValue] using h

private theorem parsePatterns_forward {ps : List String} {rs : List Regex}
    (h : parsePatterns ps = some rs) :
    ∀ p ∈ ps, ∃ r ∈ rs, Regex.parse p = some r := by
  induction ps generalizing rs with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    cases hp : Regex.parse p with
    | none => simp [parsePatterns, hp] at h
    | some r0 =>
      cases ht : parsePatterns ps with
      | none => simp [parsePatterns, hp, ht] at h
      | some rtail =>
        simp only [parsePatterns, hp, ht, Option.some.injEq] at h
        subst h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨r0, by simp, hp⟩
        · obtain ⟨r, hr, hqr⟩ := ih ht q hmem
          exact ⟨r, List.mem_cons_of_mem r0 hr, hqr⟩

private theorem parsePatterns_backward {ps : List String} {rs : List Regex}
    (h : parsePatterns ps = some rs) :
    ∀ r ∈ rs, ∃ p ∈ ps, Regex.parse p = some r := by
  induction ps generalizing rs with
  | nil =>
    simp only [parsePatterns, Option.some.injEq] at h
    subst h
    intro r hr; cases hr
  | cons p ps ih =>
    cases hp : Regex.parse p with
    | none => simp [parsePatterns, hp] at h
    | some r0 =>
      cases ht : parsePatterns ps with
      | none => simp [parsePatterns, hp, ht] at h
      | some rtail =>
        simp only [parsePatterns, hp, ht, Option.some.injEq] at h
        subst h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨p, by simp, hp⟩
        · obtain ⟨q, hq, hqr⟩ := ih ht r hmem
          exact ⟨q, List.mem_cons_of_mem p hq, hqr⟩

private theorem matchesPattern_of_parse {pattern text : String} {r : Regex}
    (hp : Regex.parse pattern = some r) :
    Regex.matchesPattern pattern text = true ↔ Regex.Matches r text.toList := by
  unfold Regex.matchesPattern
  rw [hp, Regex.matchesString_spec]

private theorem matchesPattern_false_of_parse {pattern text : String} {r : Regex}
    (hp : Regex.parse pattern = some r) :
    Regex.matchesPattern pattern text = false ↔ ¬ Regex.Matches r text.toList := by
  have h := matchesPattern_of_parse (pattern := pattern) (text := text) hp
  cases hm : Regex.matchesPattern pattern text with
  | false =>
    constructor
    · intro _ hM; have := h.mpr hM; simp [hm] at this
    · intro _; rfl
  | true =>
    constructor
    · intro hfalse; simp at hfalse
    · intro hM; exact absurd (h.mp hm) hM

private theorem stringCharacters_projection (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    integerAs ι η (.measure .stringCharacters t) =
      match observeAs ι η .string t with
      | .string s => (s.toList.length : Int)
      | _ => 0 := by
  simp only [integerAs_eq_integerD, Term.interpret, observeAs]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> rfl

private theorem stringBytes_projection (ι : SymbolModel) (η : ObservationEnvModel)
    (t : Term) :
    integerAs ι η (.measure .stringBytes t) =
      match observeAs ι η .string t with
      | .string s => (s.utf8ByteSize : Int)
      | _ => 0 := by
  simp only [integerAs_eq_integerD, Term.interpret, observeAs]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> rfl

private theorem integerAs_scale_term (ι : SymbolModel) (η : ObservationEnvModel)
    (c : Int) (t : Term) :
    integerAs ι η (.scale c t) = c * integerAs ι η t := by
  simp [integerAs_eq_integerD, Term.interpret, Observation.integerD]

private theorem regexMatchAtom_mem_map {text : Term} {p : String} {ps : List String}
    (hp : p ∈ ps) :
    regexMatchAtom text (.string p) ∈
      ps.map (fun s => regexMatchAtom text (.string s)) :=
  List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem implies_interpret_true (ι : SymbolModel) (η : ObservationEnvModel)
    {p q : Pred} (h : p.interpret ι η = true → q.interpret ι η = true) :
    (implies p q).interpret ι η = true := by
  unfold implies
  cases hp : p.interpret ι η with
  | false => simp [Pred.interpret, hp]
  | true => have hq := h hp; simp [Pred.interpret, hp, hq]

private theorem charactersIn_interpret_eq_true (ι : SymbolModel) (η : ObservationEnvModel)
    (text : Term) (lo hi : Char) (s : String)
    (hobs : observeAs ι η .string text = .string s) :
    (Pred.interpret ι η (.charactersIn text lo hi) = true) ↔
      ∀ c ∈ s.toList, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  simp [Pred.interpret, Pred.atomValue, hobs, List.all_eq_true, decide_eq_true_eq]

private theorem regexLengthBoundPredicate_interpret_eq (ι : SymbolModel)
    (η : ObservationEnvModel) (text : Term) (lo : Nat) (hi : Option Nat)
    (s : String) (hobs : observeAs ι η .string text = .string s) :
    (regexLengthBoundPredicate text lo hi).interpret ι η = true ↔
      lo ≤ s.toList.length ∧ (∀ n, hi = some n → s.toList.length ≤ n) := by
  unfold regexLengthBoundPredicate
  cases hi with
  | none =>
    simp [Pred.interpret, Pred.atomValue, integerAs_integer_value,
      stringCharacters_projection, hobs]
  | some upper =>
    simp [Pred.interpret, Pred.atomValue, integerAs_integer_value,
      stringCharacters_projection, hobs]

private theorem charactersBytesBoundPredicate_true (ι : SymbolModel)
    (η : ObservationEnvModel) (text : Term) (lo hi : Char) (s : String)
    (hobs : observeAs ι η .string text = .string s)
    (hchars : ∀ c ∈ s.toList, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat) :
    (charactersBytesBoundPredicate text lo hi).interpret ι η = true := by
  have hbytes := Regex.string_characters_utf8_bounds s hchars
  unfold charactersBytesBoundPredicate
  simp [Pred.interpret, Pred.atomValue, integerAs_scale_term, stringCharacters_projection,
    stringBytes_projection, hobs]
  constructor
  · exact_mod_cast hbytes.1
  · exact_mod_cast hbytes.2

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

/-- 参照した事実の列で、始点から終点まで dataEq の等式をつなぐ。
各段の向きは、今の端点が事実の左辺と構造で一致すれば左から右、右辺と一致すれば右から左とする。 -/
def dataEqChainCheck (Φ : List Pred) : Term → List Nat → Term → Bool
  | a, [], b => termEq a b
  | a, i :: is, b =>
    match Φ[i]? with
    | some (.dataEq x y) =>
      if termEq a x then dataEqChainCheck Φ y is b
      else if termEq a y then dataEqChainCheck Φ x is b
      else false
    | _ => false

/-- 鎖の検査が通り、Φ の全ての事実が真なら、両端は深い見方で等しい。 -/
theorem dataEqChainCheck_sound_at {Φ : List Pred} {a b : Term} {is : List Nat}
    (h : dataEqChainCheck Φ a is b = true) (ν : ObservationEnv) (η : ObservationEnvModel)
    (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
    dataSeeG ι η (termBind ν a) = dataSeeG ι η (termBind ν b) := by
  induction is generalizing a with
  | nil =>
    simp only [dataEqChainCheck] at h
    rw [(termEq_spec a b).mp h]
  | cons i is ih =>
    cases hi : Φ[i]? with
    | none => simp [dataEqChainCheck, hi] at h
    | some p =>
      cases p with
      | obsEq s x y =>
        cases s with
        | data =>
            simp only [dataEqChainCheck, hi] at h
            have hfact : (predBind ν (.dataEq x y)).interpret ι η = true :=
              facts _ (List.mem_of_getElem? hi)
            have hxy : dataSeeG ι η (termBind ν x) = dataSeeG ι η (termBind ν y) :=
              (Observation.structEq_spec _ _).mp (by
                simpa [predBind, Pred.interpret, Pred.atomValue] using hfact)
            by_cases hx : termEq a x = true
            · rw [if_pos hx] at h
              have hax : a = x := (termEq_spec a x).mp hx
              rw [hax]
              exact hxy.trans (ih h)
            · by_cases hy : termEq a y = true
              · rw [if_neg hx, if_pos hy] at h
                have hay : a = y := (termEq_spec a y).mp hy
                rw [hay]
                exact hxy.symm.trans (ih h)
              · rw [if_neg hx, if_neg hy] at h
                cases h
        | _ => simp [dataEqChainCheck, hi] at h
      | _ => simp [dataEqChainCheck, hi] at h

private theorem chainCheck_cons_map (x : Pred) (fs : List Pred) {a' : Term}
    {idxs : List Nat} {b : Term} :
    dataEqChainCheck (x :: fs) a' (idxs.map (· + 1)) b =
      dataEqChainCheck fs a' idxs b := by
  induction idxs generalizing fs a' with
  | nil => rfl
  | cons i idxs ih =>
    simp only [List.map_cons, dataEqChainCheck, List.getElem?_cons_succ]
    split
    · split
      · exact ih fs
      · split
        · exact ih fs
        · rfl
    · rfl

/-- 参照した事実だけを並べた列で、番号を振り直しても検査が通る。 -/
theorem dataEqChainCheck_reindex {Φ : List Pred} {a b : Term} {is : List Nat}
    (h : dataEqChainCheck Φ a is b = true) :
    ∃ (fs : List Pred) (idxs : List Nat),
      (∀ f ∈ fs, f ∈ Φ ∧ f.conjuncts = [f]) ∧ fs.length = is.length ∧
        idxs.length = is.length ∧ dataEqChainCheck fs a idxs b = true := by
  induction is generalizing a with
  | nil =>
    refine ⟨[], [], by simp, rfl, rfl, ?_⟩
    simpa [dataEqChainCheck] using h
  | cons i is ih =>
    cases hi : Φ[i]? with
    | none => simp [dataEqChainCheck, hi] at h
    | some p =>
      cases p with
      | obsEq s x y =>
        cases s with
        | data =>
            simp only [dataEqChainCheck, hi] at h
            have hmem : ∀ f ∈ ([.dataEq x y] : List Pred), f ∈ Φ ∧ f.conjuncts = [f] := by
              intro f hf
              simp only [List.mem_singleton] at hf
              subst hf
              exact ⟨List.mem_of_getElem? hi, by simp [Pred.conjuncts]⟩
            by_cases hx : termEq a x = true
            · rw [if_pos hx] at h
              obtain ⟨fs, idxs, hfs, hlen, hilen, hcheck⟩ := ih h
              refine ⟨.dataEq x y :: fs, 0 :: idxs.map (· + 1), ?_, by simp [hlen], ?_, ?_⟩
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf
                · exact hmem _ (by simp)
                · exact hfs f hf
              · simp [hilen]
              · simp only [dataEqChainCheck, List.getElem?_cons_zero, hx, if_true]
                rw [chainCheck_cons_map]
                exact hcheck
            · by_cases hy : termEq a y = true
              · rw [if_neg hx, if_pos hy] at h
                obtain ⟨fs, idxs, hfs, hlen, hilen, hcheck⟩ := ih h
                refine ⟨.dataEq x y :: fs, 0 :: idxs.map (· + 1), ?_, by simp [hlen], ?_, ?_⟩
                · intro f hf
                  rcases List.mem_cons.mp hf with rfl | hf
                  · exact hmem _ (by simp)
                  · exact hfs f hf
                · simp [hilen]
                · simp only [dataEqChainCheck, List.getElem?_cons_zero]
                  rw [if_neg hx, if_pos hy, chainCheck_cons_map]
                  exact hcheck
              · rw [if_neg hx, if_neg hy] at h
                cases h
        | _ => simp [dataEqChainCheck, hi] at h
      | _ => simp [dataEqChainCheck, hi] at h

/-- 既存の閉じた二種類は、引数・参照の未使用欄を含む旧の成功を保つ。
開いた補題の参照は現在のΦの先行する原子だけを読む。 -/
def PreparedLeaf.checkRaw (_L : LogicDefs) (_A : ResultScope) (_S : List SortSlot) (Φ : List Pred)
    (l : PreparedLeaf) : Bool :=
  match l.lemma with
  | .closed => l.predicate.closedTrue
  | .lengthNonnegative => l.predicate.closedTrue && match l.predicate with
      | .le (.integer 0) (.measure .listLength _) => true | _ => false
  | .sameObservation =>
      match l.references with
      | [] => (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate)
      | [i] => match Φ[i]?, l.arguments with
          | some p, [t,u] => termEq t u && predEq p l.predicate &&
              match p with | .and _ _ | .or _ _ | .not _ => false | _ => true
          | _, _ => false
      | _ => false
  | .valueSlotTransfer s cs i p =>
      l.references.isEmpty && match l.arguments with
      | [u] => ValueSlot.transferCheck Φ s cs i p u l.predicate
      | _ => false
  | .dataEqChain => l.arguments.isEmpty && !l.references.isEmpty &&
      match l.predicate with
      | .dataEq a b => dataEqChainCheck Φ a l.references b
      | _ => false
  | _ => l.references.isEmpty &&
      (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate)

theorem PreparedLeaf.raw_sound_at {L : LogicDefs} {A : ResultScope} {S : List SortSlot} {Φ : List Pred}
    {l : PreparedLeaf} (h : PreparedLeaf.checkRaw L A S Φ l = true) (ν : ObservationEnv) (η : ObservationEnvModel)
    (_hK : ReflectLeavesHold L A S ι ν η) (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
    (predBind ν l.predicate).interpret ι η = true := by
  have candidates (hc : (BuiltinSchema.candidates l.lemma l.arguments).any (predEq l.predicate) = true) :
      (predBind ν l.predicate).interpret ι η = true := by
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hc
    have heq := (predEq_spec l.predicate p).mp he
    rw [heq]
    exact BuiltinSchema.candidates_sound_at hp ν η
  unfold PreparedLeaf.checkRaw at h
  split at h
  · exact Pred.closedTrue_sound_at h ν η
  · simp only [Bool.and_eq_true] at h
    exact Pred.closedTrue_sound_at h.1 ν η
  · split at h
    · exact candidates h
    · split at h
      · rename_i p t u hi hargs
        simp only [Bool.and_eq_true] at h
        have he := (predEq_spec p l.predicate).mp h.1.2
        rw [←he]
        exact facts p (List.mem_of_getElem? hi)
      · cases h
    · cases h
  · simp only [Bool.and_eq_true] at h
    split at h
    · exact ValueSlot.transferCheck_sound h.2 facts
    · simp at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, -⟩, hpred⟩ := h
    split at hpred
    · rename_i a b hp
      rw [hp]
      simp only [predBind, Pred.interpret, Pred.atomValue, ↓reduceIte, Observation.structEq_spec]
      exact dataEqChainCheck_sound_at hpred ν η facts
    · cases hpred
  · simp only [Bool.and_eq_true] at h
    exact candidates h.2

def PreparedLeaf.check (l : PreparedLeaf) : Bool :=
  l.predicate.closedTrue && match l.lemma, l.predicate with
    | .closed, _ => true
    | .lengthNonnegative, .le (.integer 0) (.measure .listLength _) => true
    | _,_ => false


end Benitoite.Release.Refinement
