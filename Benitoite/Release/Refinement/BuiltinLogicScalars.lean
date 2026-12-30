import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ValueSlotSound
import Benitoite.Release.Refinement.LogicDefs

/-! # 有限な論理補題の健全性: スカラー・欄・measure・リストの値の長さ・整数の商と余りの候補 -/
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
theorem bindSlots_length (ν : ObservationEnv) (slots : List (Option Term)) :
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

theorem bindSlots_lookup (ν : ObservationEnv) (xs : List (Option Term)) (i : Nat) :
    (bindSlots ν xs)[i]? = xs[i]?.map (slotBind ν) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [bindSlots, slotBind, ih]

theorem alignTo_integer (o : Option Observation) :
    Observation.alignTo (some .integer) o =
      some (.integer (Observation.integerD o)) := by
  cases o with
  | none => rfl
  | some x =>
    cases x <;> simp [Observation.alignTo, Observation.integerD, Observation.default,
      Observation.sort]

theorem integerAs_bind_integer (η : ObservationEnvModel) (ν : ObservationEnv) (c : Int) :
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

end BuiltinSchema

end Benitoite.Release.Refinement
