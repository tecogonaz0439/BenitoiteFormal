import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ValueSlotSound
import Benitoite.Release.Refinement.LogicDefs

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
    · exact fieldTransfer_sound_at (.charactersIn _ _) hp ν η
    · simp at hp
  · obtain ⟨w, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨c, _, hp⟩ := List.mem_flatMap.mp hp
    exact fieldTransfer_sound_at (.floatClass w c) hp ν η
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
    split at hp
    · rename_i hcond
      simp only [List.mem_singleton] at hp
      subst p
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨haClosed, hbClosed⟩, hna⟩, hnb⟩, hobsEq⟩ := hcond
      have hsee0 : dataSeeG ι (fun _ => none) a = dataSeeG ι (fun _ => none) b := by
        rw [dataSeeG_model_irrel (ι' := SymbolModel.empty) hna,
          dataSeeG_model_irrel (ι' := SymbolModel.empty) hnb]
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
    (facts : ∀ p ∈ Φ, (predBind ν p).interpret ι η = true) :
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
