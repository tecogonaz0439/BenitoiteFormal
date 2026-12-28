import Benitoite.Release.Refinement.MathReadingPatternBindMeaning

/-!
# 腕の照合の事実

`match` の腕の検査（`Check.checkArmsAt`）は、腕の本体に照合した事実（`pathFacts` の `matchedTests`）を、次の腕に除外の
事実（`pathFacts` の `excludedTests`）を足す。ここでは、写しの照合の条件（`reflectAlternatives?`）が真なら照合した事実が、
偽なら除外の事実が、照合する値の項について真であることを示す（`matchedFacts_true`・`excludedFacts_true`）。事実は検査の
文脈の変数 0 について書かれるので、変数 0 の解釈が照合する値の項の解釈であることを前提に置く
（`PathTest.predicate_interpret_congr`）。

- `Pattern.patternTest_true`: パターンの照合の条件が真なら、パターンの根の判定（`patternTest?`）は真である。
- `Pattern.excludedTest_true`: パターンの照合の条件が偽なら、パターンの除外の判定（`excludedTest?`）は真である。構成子と
  record の除外の判定は全ての欄が `_` か変数のときだけ作られ、そのとき欄の照合の条件は真なので、構成子の判定が偽である。
- 選択肢を複数持つ腕は、選択肢ごとの照合の条件の選言（束縛を持たない選択肢の列）を読む。変数を束縛する選択肢を複数持つ
  腕（`reflectAltSelections?`）は、選ぶ条件のどれかが真なら照合した事実を、選ぶ条件の選言が偽なら除外の事実を得る
  （`matchedFacts_true_selections`・`excludedFacts_true_selections`）。
- 照合する値の項が無い場合は、写しが成り立つ選択肢は `_` と変数だけなので、照合した事実も除外の事実も空である
  （`pathTests_none`）。項の有無を問わない形は `_opt` の名前で置く。
- 欄の事実（`fieldFacts`）は扱わない。
-/
namespace Benitoite.Release.Refinement.Surface

/-- 整数の定数の項の整数としての読み。 -/
theorem integerAs_integer_const {ι : SymbolModel} {η : ObservationEnvModel} (k : Int) :
    integerAs ι η (.integer k) = k := by
  simp [integerAs, observeAs, Term.interpret, Observation.sort]

/-- パターンの照合の条件が真なら、パターンの根の判定（`patternTest?`）の述語も、照合する値の項について真である。 -/
theorem Pattern.patternTest_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term}
    {a : Ty} {m : Pred} {bs : List (Option Term × Ty)} {test : PathTest} :
    (p : Pattern) → p.reflectMatch? B (some st) a = some (m, bs) → m.interpret ι η = true →
      patternTest? p.toCore = some test → (test.predicate st).interpret ι η = true
  | .wild, _, _, ht => by simp [Pattern.toCore, patternTest?] at ht
  | .var, _, _, ht => by simp [Pattern.toCore, patternTest?] at ht
  | .unit, _, _, ht => by
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [PathTest.predicate, PathLiteral.predicate, Pred.interpret, Pred.atomValue, observeAs]
      cases h : st.interpret ι η with
      | none => simp [Term.interpret, Observation.sort, Observation.default, Observation.compare,
          Comparison.fromEqLt]
      | some o =>
        cases o <;> simp [Term.interpret, Observation.sort, Observation.default, Observation.compare,
          Comparison.fromEqLt]
  | .integer n, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact hm
  | .negInt n, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact hm
  | .boolean b, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact hm
  | .character c, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact hm
  | .string s, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, patternTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact hm
  | .range lo hi, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.bind_some] at hr
      cases lo <;> cases hi <;>
        simp only [Pattern.toCore, Const.legacy, patternTest?, Option.some.injEq, reduceCtorEq] at ht <;>
        simp only [Const.reflectInt?, Option.some.injEq, Prod.mk.injEq] at hr <;>
        (try (obtain ⟨rfl, _⟩ := hr)) <;> subst ht <;> exact hm
  | .con x c ps, hr, hm, ht => by
      simp only [Pattern.toCore, patternTest?, Option.some.injEq] at ht
      subst ht
      rw [Pattern.reflectMatch?, Option.bind_some] at hr
      obtain ⟨⟨d', fs⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p0, bs0⟩, _, hr⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      exact (reflectAnd_interpret hm).1
  | .record c n positions ps, hr, hm, ht => by
      simp only [Pattern.toCore, patternTest?, Option.some.injEq] at ht
      subst ht
      rw [Pattern.reflectMatch?, Option.bind_some] at hr
      obtain ⟨⟨d', fs⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
      try dsimp only at hr
      split at hr
      · obtain ⟨⟨p0, bs0⟩, _, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        exact (reflectAnd_interpret hm).1
      · cases hr
  | .list before rest after, hr, hm, ht => by
      rw [Pattern.reflectMatch?, Option.bind_some] at hr
      split at hr
      · obtain ⟨⟨p1, b1⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨⟨p2, b2⟩, _, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        have hlen := (reflectAnd_interpret hm).1
        simp only [Pattern.toCore, Pattern.toCoreList_eq_map] at ht
        rcases before with _ | ⟨b0, before⟩ <;> rcases after with _ | ⟨a0, after⟩ <;> rcases rest with _ | r <;>
          simp [patternTest?, nonemptyPattern] at ht <;> subst ht <;>
          simp only [Pred.interpret, Pred.atomValue, decide_eq_true_eq, integerAs_integer_const,
            PathTest.predicate] at hlen ⊢ <;> simp only [List.length_cons, List.length_nil] at hlen <;> omega
      · cases hr

/-- リストの長さの項の整数としての読みは負でない（リストでない値の長さは 0 に読む）。 -/
theorem integerAs_listLength_nonneg {ι : SymbolModel} {η : ObservationEnvModel} (t : Term) :
    0 ≤ integerAs ι η (.measure .listLength t) := by
  simp only [integerAs, observeAs, Term.interpret]
  cases h : t.interpret ι η with
  | none => simp [Observation.sort]
  | some o =>
    cases o <;> simp [Observation.measure, Observation.sort]

/-- 構成子の欄の列の照合で、どの子も `_` か変数なら、照合の条件は真である。 -/
theorem Pattern.reflectMatchFields?_irrefutable {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Term} {d : DataName} {c : ConName} :
    (k : Nat) → (fs : List Ty) → (ps : List Pattern) → {pr : Pred} → {bs : List (Option Term × Ty)} →
    Pattern.reflectMatchFields? B s d c k fs ps = some (pr, bs) →
    (∀ p ∈ ps, p = .wild ∨ p = .var) → pr.interpret ι η = true
  | _, [], [], _, _, hr, _ => by
      rw [Pattern.reflectMatchFields?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      rfl
  | _, [], _ :: _, _, _, hr, _ => by simp [Pattern.reflectMatchFields?] at hr
  | _, _ :: _, [], _, _, hr, _ => by simp [Pattern.reflectMatchFields?] at hr
  | k, F :: fs, p :: ps, _, _, hr, hall => by
      unfold Pattern.reflectMatchFields? at hr
      obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      refine reflectAnd_interpret_of ?_
        (Pattern.reflectMatchFields?_irrefutable (k + 1) fs ps h2 (fun q hq => hall q (List.mem_cons_of_mem _ hq)))
      rcases hall p List.mem_cons_self with rfl | rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1]; rfl
      · obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
        simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; rfl

/-- `_` と変数だけが、核への写しで `irrefutableField` を満たす。 -/
theorem Pattern.irrefutableField_toCore : (p : Pattern) → irrefutableField p.toCore = true → p = .wild ∨ p = .var
  | .wild, _ => .inl rfl
  | .var, _ => .inr rfl
  | .unit, h | .integer _, h | .negInt _, h | .boolean _, h | .character _, h | .string _, h | .range _ _, h
  | .list _ _ _, h | .con _ _ _, h | .record _ _ _ _, h => by simp [Pattern.toCore, irrefutableField] at h

/-- record のパターンの書いた欄の照合で、どの子も `_` か変数なら、照合の条件は真である。 -/
theorem Pattern.reflectMatchRecord?_irrefutable {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Term} {d : DataName} {c : ConName} {fs : List Ty} :
    (positions : List Nat) → (ps : List Pattern) → {pr : Pred} → {rbs : List (Nat × List (Option Term × Ty))} →
    Pattern.reflectMatchRecord? B s d c fs positions ps = some (pr, rbs) →
    (∀ p ∈ ps, p = .wild ∨ p = .var) → pr.interpret ι η = true
  | [], [], _, _, hr, _ => by
      rw [Pattern.reflectMatchRecord?] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      rfl
  | [], _ :: _, _, _, hr, _ => by simp [Pattern.reflectMatchRecord?] at hr
  | _ :: _, [], _, _, hr, _ => by simp [Pattern.reflectMatchRecord?] at hr
  | j :: js, p :: ps, _, _, hr, hall => by
      rw [Pattern.reflectMatchRecord?] at hr
      obtain ⟨F, _, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      refine reflectAnd_interpret_of ?_
        (Pattern.reflectMatchRecord?_irrefutable js ps h2 (fun q hq => hall q (List.mem_cons_of_mem _ hq)))
      rcases hall p List.mem_cons_self with rfl | rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1]; rfl
      · obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h1
        simp only [Pattern.reflectMatch?, Option.some.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; rfl

/-- パターンの照合の条件が偽なら、パターンの除外の判定（`excludedTest?`）の述語は、照合する値の項について真である。
構成子と record のパターンの除外の判定は、全ての欄が `_` か変数のときだけ作られ、そのとき欄の照合の条件は真なので、
構成子の判定が偽である。 -/
theorem Pattern.excludedTest_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term}
    {a : Ty} {m : Pred} {bs : List (Option Term × Ty)} {test : PathTest} :
    (p : Pattern) → p.reflectMatch? B (some st) a = some (m, bs) → m.interpret ι η = false →
      excludedTest? p.toCore = some test → (test.predicate st).interpret ι η = true
  | .wild, _, _, ht => by simp [Pattern.toCore, excludedTest?] at ht
  | .var, _, _, ht => by simp [Pattern.toCore, excludedTest?] at ht
  | .unit, hr, hm, _ => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp [Pred.interpret, Pred.atomValue] at hm
  | .integer n, hr, hm, ht | .negInt n, hr, hm, ht | .boolean n, hr, hm, ht | .character n, hr, hm, ht
  | .string n, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, _⟩ := hr
      simp only [Pattern.toCore, excludedTest?, pathLiteral?, Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [PathTest.predicate, PathLiteral.predicate, Pred.interpret, Bool.not_eq_true']
      exact hm
  | .range lo hi, hr, hm, ht => by
      simp only [Pattern.reflectMatch?, Option.bind_some] at hr
      cases lo <;> cases hi <;>
        simp only [Pattern.toCore, Const.legacy, excludedTest?, Option.some.injEq, reduceCtorEq] at ht <;>
        simp only [Const.reflectInt?, Option.some.injEq, Prod.mk.injEq] at hr <;>
        (try (obtain ⟨rfl, _⟩ := hr)) <;> subst ht <;>
        simp only [PathTest.predicate, Pred.interpret, Bool.not_eq_true'] <;> exact hm
  | .con x c ps, hr, hm, ht => by
      simp only [Pattern.toCore, excludedTest?] at ht
      split at ht
      · next hirr =>
        simp only [Option.some.injEq] at ht
        subst ht
        rw [Pattern.reflectMatch?, Option.bind_some] at hr
        obtain ⟨⟨d', fs⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨⟨p0, bs0⟩, hf, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        have hp0 := Pattern.reflectMatchFields?_irrefutable (ι := ι) (η := η) 0 fs ps hf (fun p hp => by
          rw [Pattern.toCoreList_eq_map, List.all_eq_true] at hirr
          exact Pattern.irrefutableField_toCore p (hirr _ (List.mem_map_of_mem hp)))
        simp only [PathTest.predicate, Pred.interpret, Bool.not_eq_true']
        cases hc : (Pred.constructorIs st c).interpret ι η with
        | false => exact hc
        | true => rw [reflectAnd_interpret_of hc hp0] at hm; cases hm
      · cases ht
  | .record c n positions ps, hr, hm, ht => by
      have hpos := Pattern.reflectMatch?_record_positions hr
      simp only [Pattern.toCore, excludedTest?] at ht
      split at ht
      · next hirr =>
        simp only [Option.some.injEq] at ht
        subst ht
        rw [Pattern.reflectMatch?, Option.bind_some] at hr
        obtain ⟨⟨d', fs⟩, _, hr⟩ := Option.bind_eq_some_iff.mp hr
        try dsimp only at hr
        split at hr
        · obtain ⟨⟨p0, bs0⟩, hf, hr⟩ := Option.map_eq_some_iff.mp hr
          simp only [Prod.mk.injEq] at hr
          obtain ⟨rfl, _⟩ := hr
          have hp0 := Pattern.reflectMatchRecord?_irrefutable (ι := ι) (η := η) positions ps hf (fun p hp => by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
            have hkp : k < positions.length := by rw [hpos.1]; exact hk
            have hw := hpos.toCore_written hkp
            rw [List.getElem?_eq_getElem hk, Option.map_some, ← Pattern.toCoreList_eq_map] at hw
            rw [List.all_eq_true] at hirr
            exact Pattern.irrefutableField_toCore _ (hirr _ (List.mem_of_getElem? hw)))
          simp only [PathTest.predicate, Pred.interpret, Bool.not_eq_true']
          cases hc : (Pred.constructorIs st c).interpret ι η with
          | false => exact hc
          | true => rw [reflectAnd_interpret_of hc hp0] at hm; cases hm
        · cases hr
      · cases ht
  | .list before rest after, hr, hm, ht => by
      rw [Pattern.reflectMatch?, Option.bind_some] at hr
      split at hr
      · obtain ⟨⟨p1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨⟨p2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        simp only [Pattern.toCore, Pattern.toCoreList_eq_map] at ht
        rcases before with _ | ⟨b0, before⟩ <;> rcases after with _ | ⟨a0, after⟩ <;> rcases rest with _ | r <;>
          simp [excludedTest?] at ht
        subst ht
        simp only [Pattern.reflectMatchElems?, Option.some.injEq, Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, _⟩ := h1
        obtain ⟨rfl, _⟩ := h2
        simp only [reflectAnd, Pred.interpret, Pred.atomValue, decide_eq_false_iff_not, integerAs_integer_const,
          List.length_nil] at hm
        simp only [PathTest.predicate, Pred.interpret, Pred.atomValue, decide_eq_true_eq, integerAs_integer_const]
        have := integerAs_listLength_nonneg (ι := ι) (η := η) st
        omega
      · cases hr

/-- 解釈が等しい二つの項は、どの sort へそろえても等しい。 -/
theorem observeAs_congr {ι : SymbolModel} {η η' : ObservationEnvModel} {t u : Term} {s : «Sort»}
    (h : t.interpret ι η = u.interpret ι η') : observeAs ι η s t = observeAs ι η' s u := by
  simp only [observeAs, h]

theorem integerAs_congr {ι : SymbolModel} {η η' : ObservationEnvModel} {t u : Term}
    (h : t.interpret ι η = u.interpret ι η') : integerAs ι η t = integerAs ι η' u := by
  simp only [integerAs, observeAs_congr h]

/-- 判定の述語の解釈は、判定する項の解釈だけで決まる。 -/
theorem PathTest.predicate_interpret_congr {ι : SymbolModel} {η η' : ObservationEnvModel} {t u : Term}
    (h : t.interpret ι η = u.interpret ι η') :
    (test : PathTest) → (test.predicate t).interpret ι η = (test.predicate u).interpret ι η'
  | .constructor c | .excluded c => by
      simp only [PathTest.predicate, Pred.interpret, Pred.atomValue]
      rw [observeAs_congr h]
  | .nonempty => by
      simp only [PathTest.predicate, Pred.interpret, Pred.atomValue]
      have hm : (Term.measure .listLength t).interpret ι η = (Term.measure .listLength u).interpret ι η' := by
        simp only [Term.interpret, h]
      rw [integerAs_congr hm]; rfl
  | .empty => by
      simp only [PathTest.predicate, Pred.interpret, Pred.atomValue]
      have hm : (Term.measure .listLength t).interpret ι η = (Term.measure .listLength u).interpret ι η' := by
        simp only [Term.interpret, h]
      rw [integerAs_congr hm]; rfl
  | .literal lit => by
      cases lit <;> simp only [PathTest.predicate, PathLiteral.predicate, Pred.interpret, Pred.atomValue]
      · rw [integerAs_congr h]; rfl
      all_goals (rw [observeAs_congr h]; rfl)
  | .integerRange lo hi => by
      simp only [PathTest.predicate, Pred.interpret, Pred.atomValue]
      rw [integerAs_congr h]; rfl
  | .characterRange lo hi => by
      simp only [PathTest.predicate, Pred.interpret, Pred.atomValue]
      rw [observeAs_congr h]; rfl
  | .negated test => by
      simp only [PathTest.predicate, Pred.interpret]
      rw [PathTest.predicate_interpret_congr h test]
  | .either l r => by
      simp only [PathTest.predicate, Pred.interpret]
      rw [PathTest.predicate_interpret_congr h l, PathTest.predicate_interpret_congr h r]

/-- `Option` の `mapM` の結果の各要素は、ある要素の像である。 -/
theorem mapM_mem_of_some {α β : Type} {f : α → Option β} :
    (xs : List α) → {ys : List β} → xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      cases hy
  | x :: xs, ys, h, y, hy => by
      rw [List.mapM_cons] at h
      obtain ⟨y0, hy0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨zs, hzs, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, hy0⟩
      · obtain ⟨x', hx', hf⟩ := mapM_mem_of_some xs hzs y hy
        exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

/-- 選択肢の列の照合の写し（`reflectAlternatives?`）の条件が真なら、どれかの選択肢の照合の条件が真である。 -/
theorem reflectAlternatives?_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Option Term} {a : Ty} {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B s a alts = some (c, bs)) (hc : c.interpret ι η = true) :
    ∃ alt ∈ alts, ∃ m bs', alt.pat.reflectMatch? B s a = some (m, bs') ∧ m.interpret ι η = true := by
  match alts, h with
  | [alt], h =>
    exact ⟨alt, List.mem_singleton_self _, c, bs, h, hc⟩
  | [], h | _ :: _ :: _, h =>
    unfold reflectAlternatives? at h
    obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      obtain ⟨p, hp, hpt⟩ := (reflectOrList_interpret _).mp hc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨alt, halt, hfa⟩ := mapM_mem_of_some _ hrs r hr
      exact ⟨alt, halt, r.1, r.2, hfa, hpt⟩
    · cases h

/-- 選択肢の列の照合の写しの条件が偽なら、どの選択肢の照合も成り立ち、その条件は偽である。 -/
theorem reflectAlternatives?_false {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Option Term} {a : Ty} {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B s a alts = some (c, bs)) (hc : c.interpret ι η = false) :
    ∀ alt ∈ alts, ∃ m bs', alt.pat.reflectMatch? B s a = some (m, bs') ∧ m.interpret ι η = false := by
  match alts, h with
  | [alt], h =>
    intro alt' halt'
    rw [List.mem_singleton] at halt'
    subst halt'
    exact ⟨c, bs, h, hc⟩
  | [], h | _ :: _ :: _, h =>
    unfold reflectAlternatives? at h
    obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      intro alt halt
      obtain ⟨r, hr, hfa⟩ := mapM_some_of_mem hrs alt halt
      refine ⟨r.1, r.2, hfa, ?_⟩
      cases hrt : r.1.interpret ι η with
      | false => rfl
      | true =>
        have := (reflectOrList_interpret (ι := ι) (η := η) _).mpr ⟨r.1, List.mem_map_of_mem hr, hrt⟩
        rw [hc] at this
        cases this
    · cases h

/-- 選択肢の列の判定（`alternativesTest`。選択肢ごとの判定の選言）は、照合の条件が真の選択肢があれば真である。 -/
theorem alternativesTest_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term} {a : Ty} :
    (alts : List Alternative) → {T : PathTest} → alternativesTest (Alternative.toCoreList alts) = some T →
    ∀ alt ∈ alts, ∀ m bs, alt.pat.reflectMatch? B (some st) a = some (m, bs) → m.interpret ι η = true →
      (T.predicate st).interpret ι η = true
  | [], _, h, _, _, _, _, _, _ => by simp [Alternative.toCoreList, alternativesTest] at h
  | [a0], _, h, alt, halt, m, bs, hr, hm => by
      rw [List.mem_singleton] at halt
      subst halt
      exact Pattern.patternTest_true _ hr hm h
  | a0 :: a1 :: rest, T, h, alt, halt, m, bs, hr, hm => by
      simp only [Alternative.toCoreList, List.map_cons] at h
      rw [alternativesTest.eq_3 _ _ (by simp)] at h
      obtain ⟨t1, ht1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T2, hT2, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq] at h
      subst h
      simp only [PathTest.predicate, Pred.interpret, Bool.or_eq_true]
      rcases List.mem_cons.mp halt with rfl | halt
      · exact .inl (Pattern.patternTest_true _ hr hm ht1)
      · exact .inr (alternativesTest_true (a1 :: rest) hT2 alt halt m bs hr hm)

/-- 腕の照合した判定（`matchedTests`）は、照合の条件が真の選択肢があれば真である。 -/
theorem matchedTests_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term} {a : Ty}
    {alts : List Alternative} {alt : Alternative} (halt : alt ∈ alts) {m : Pred} {bs : List (Option Term × Ty)}
    (hr : alt.pat.reflectMatch? B (some st) a = some (m, bs)) (hm : m.interpret ι η = true) :
    ∀ T ∈ matchedTests (Alternative.toCoreList alts), (T.predicate st).interpret ι η = true := by
  intro T hT
  match alts, halt, hT with
  | a0 :: rest, halt, hT =>
    simp only [Alternative.toCoreList, List.map_cons, matchedTests] at hT
    split at hT
    · cases hT
    · next test htest =>
      split at hT
      · next hall =>
        simp only [List.mem_singleton] at hT
        subst hT
        rcases List.mem_cons.mp halt with rfl | halt
        · exact Pattern.patternTest_true _ hr hm htest
        · rw [List.all_eq_true] at hall
          have := hall _ (List.mem_map_of_mem halt)
          simp only [beq_iff_eq] at this
          exact Pattern.patternTest_true _ hr hm this
      · have hT' : alternativesTest (Alternative.toCoreList (a0 :: rest)) = some T := by
          simpa [Alternative.toCoreList] using hT
        exact alternativesTest_true (a0 :: rest) hT' alt halt m bs hr hm

/-- 腕の除外の判定（`excludedTests`）は、どの選択肢の照合の条件も偽なら真である。 -/
theorem excludedTests_true {ι : SymbolModel} {η : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term} {a : Ty}
    {alts : List Alternative}
    (hall : ∀ alt ∈ alts, ∃ m bs, alt.pat.reflectMatch? B (some st) a = some (m, bs) ∧ m.interpret ι η = false) :
    ∀ T ∈ excludedTests (Alternative.toCoreList alts), (T.predicate st).interpret ι η = true := by
  intro T hT
  simp only [excludedTests, Alternative.toCoreList, List.mem_filterMap, List.mem_map] at hT
  obtain ⟨_, ⟨alt, halt, rfl⟩, hT⟩ := hT
  obtain ⟨m, bs, hr, hm⟩ := hall alt halt
  exact Pattern.excludedTest_true _ hr hm hT

/-- 腕の照合の事実: 選択肢の列の照合の写しの条件が真で、検査の文脈の変数 0 の解釈が照合する値の項の解釈なら、腕の
本体に足す照合した事実（`pathFacts` の `matchedTests`）は真である。 -/
theorem matchedFacts_true {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term} {a : Ty}
    {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B (some st) a alts = some (c, bs)) (hc : c.interpret ι η = true)
    (hv : (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (matchedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  intro f hf
  simp only [pathFacts, List.mem_map] at hf
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨alt, halt, m, bs', hr, hm⟩ := reflectAlternatives?_true h hc
  rw [PathTest.predicate_interpret_congr hv]
  exact matchedTests_true halt hr hm T hT

/-- 腕の除外の事実: 選択肢の列の照合の写しの条件が偽で、検査の文脈の変数 0 の解釈が照合する値の項の解釈なら、次の
腕に足す除外の事実（`pathFacts` の `excludedTests`）は真である。 -/
theorem excludedFacts_true {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term} {a : Ty}
    {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B (some st) a alts = some (c, bs)) (hc : c.interpret ι η = false)
    (hv : (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (excludedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  intro f hf
  simp only [pathFacts, List.mem_map] at hf
  obtain ⟨T, hT, rfl⟩ := hf
  rw [PathTest.predicate_interpret_congr hv]
  exact excludedTests_true (reflectAlternatives?_false h hc) T hT

/-- 選ぶ条件の列（`reflectSelectConds`）のある条件が真なら、その選択肢の照合の条件も真である。 -/
theorem reflectSelectConds_true {ι : SymbolModel} {η : ObservationEnvModel} {β : Type} :
    (np : Pred) → (ms : List (Pred × β)) → ∀ r ∈ reflectSelectConds np ms, r.1.interpret ι η = true →
      ∃ x ∈ ms, x.1.interpret ι η = true
  | _, [] => by simp [reflectSelectConds]
  | np, (m, b) :: rest => by
      intro r hr hrt
      simp only [reflectSelectConds, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨(m, b), List.mem_cons_self, (reflectAnd_interpret hrt).1⟩
      · obtain ⟨x, hx, hxt⟩ := reflectSelectConds_true _ rest r hr hrt
        exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

/-- 前の否定の連言 `np` が真で、選ぶ条件の列のどれもが偽なら、どの選択肢の照合の条件も偽である。 -/
theorem reflectSelectConds_false {ι : SymbolModel} {η : ObservationEnvModel} {β : Type} :
    (np : Pred) → (ms : List (Pred × β)) → np.interpret ι η = true →
      (∀ r ∈ reflectSelectConds np ms, r.1.interpret ι η = false) → ∀ x ∈ ms, x.1.interpret ι η = false
  | _, [], _, _ => by simp
  | np, (m, b) :: rest, hnp, hall => by
      have hm : m.interpret ι η = false := by
        cases hmt : m.interpret ι η with
        | false => rfl
        | true =>
          have := hall (reflectAnd m np, b) (by simp [reflectSelectConds])
          rw [reflectAnd_interpret_of hmt hnp] at this
          cases this
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · refine reflectSelectConds_false _ rest ?_ (fun r hr => hall r (by
          simp only [reflectSelectConds, List.mem_cons]; exact .inr hr)) x hx
        exact reflectAnd_interpret_of hnp (by rw [reflectNot_interpret, hm]; rfl)

/-- 変数を束縛する選択肢を複数持つ腕の照合した事実: 選ぶ条件のどれかが真で、検査の文脈の変数 0 の解釈が照合する値の
項の解釈なら、照合した事実は真である。 -/
theorem matchedFacts_true_selections {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv} {st : Term}
    {a : Ty} {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (h : reflectAltSelections? B (some st) a alts = some sel) {r : Pred × List (Option Term × Ty)} (hr : r ∈ sel)
    (hrt : r.1.interpret ι η = true) (hv : (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (matchedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  intro f hf
  simp only [pathFacts, List.mem_map] at hf
  obtain ⟨T, hT, rfl⟩ := hf
  unfold reflectAltSelections? at h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x, hx, hxt⟩ := reflectSelectConds_true _ ms r hr hrt
  obtain ⟨alt, halt, hfa⟩ := mapM_mem_of_some _ hms x hx
  obtain ⟨⟨m, bs⟩, hmb, hfa⟩ := Option.bind_eq_some_iff.mp hfa
  obtain ⟨bs', _, rfl⟩ := Option.map_eq_some_iff.mp hfa
  rw [PathTest.predicate_interpret_congr hv]
  exact matchedTests_true halt hmb hxt T hT

/-- 変数を束縛する選択肢を複数持つ腕の除外の事実: 選ぶ条件の選言が偽で、検査の文脈の変数 0 の解釈が照合する値の項の
解釈なら、除外の事実は真である。 -/
theorem excludedFacts_true_selections {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv}
    {st : Term} {a : Ty} {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (h : reflectAltSelections? B (some st) a alts = some sel)
    (hc : (reflectOrList (sel.map Prod.fst)).interpret ι η = false)
    (hv : (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (excludedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  intro f hf
  simp only [pathFacts, List.mem_map] at hf
  obtain ⟨T, hT, rfl⟩ := hf
  unfold reflectAltSelections? at h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h
  have hsel : ∀ r ∈ reflectSelectConds .truth ms, r.1.interpret ι η = false := by
    intro r hr
    cases hrt : r.1.interpret ι η with
    | false => rfl
    | true =>
      have := (reflectOrList_interpret (ι := ι) (η := η) _).mpr ⟨r.1, List.mem_map_of_mem hr, hrt⟩
      rw [hc] at this
      cases this
  have hmsf := reflectSelectConds_false .truth ms rfl hsel
  rw [PathTest.predicate_interpret_congr hv]
  refine excludedTests_true (B := B) (a := a) (fun alt halt => ?_) T hT
  obtain ⟨x, hx, hfa⟩ := mapM_some_of_mem hms alt halt
  obtain ⟨⟨m, bs⟩, hmb, hfa⟩ := Option.bind_eq_some_iff.mp hfa
  obtain ⟨bs', _, rfl⟩ := Option.map_eq_some_iff.mp hfa
  exact ⟨m, bs, hmb, hmsf _ hx⟩

/-- 照合する値の項が無い照合の写しが成り立つパターン（`_` と変数）は、根の判定も除外の判定も持たない。 -/
theorem Pattern.reflectMatch?_none_tests {B : ReflectBodyEnv} {a : Ty} {r : Pred × List (Option Term × Ty)} :
    (p : Pattern) → p.reflectMatch? B none a = some r →
      patternTest? p.toCore = none ∧ excludedTest? p.toCore = none
  | .wild, _ | .var, _ => by simp [Pattern.toCore, patternTest?, excludedTest?]
  | .unit, h | .integer _, h | .negInt _, h | .boolean _, h | .character _, h | .string _, h | .range _ _, h
  | .con _ _ _, h | .record _ _ _ _, h | .list _ _ _, h => by
      simp [Pattern.reflectMatch?] at h

/-- 照合する値の項が無いとき、写しが成り立つ選択肢の列の照合した事実と除外の事実は空である。 -/
theorem pathTests_none {B : ReflectBodyEnv} {a : Ty} {alts : List Alternative}
    (h : ∀ alt ∈ alts, ∃ r, alt.pat.reflectMatch? B none a = some r) :
    matchedTests (Alternative.toCoreList alts) = [] ∧ excludedTests (Alternative.toCoreList alts) = [] := by
  constructor
  · match alts, h with
    | [], _ => rfl
    | a0 :: rest, h =>
      obtain ⟨r, hr⟩ := h a0 List.mem_cons_self
      have := (Pattern.reflectMatch?_none_tests a0.pat hr).1
      simp only [Alternative.toCoreList, List.map_cons, matchedTests, Alternative.toCore, this]
  · simp only [excludedTests, Alternative.toCoreList, List.filterMap_eq_nil_iff, List.mem_map]
    rintro _ ⟨alt, halt, rfl⟩
    obtain ⟨r, hr⟩ := h alt halt
    exact (Pattern.reflectMatch?_none_tests alt.pat hr).2

/-- 選択肢の列の照合の写しが成り立てば、どの選択肢の照合の写しも成り立つ。 -/
theorem reflectAlternatives?_each {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {c : Pred} {bs : List (Option Term × Ty)} (h : reflectAlternatives? B s a alts = some (c, bs)) :
    ∀ alt ∈ alts, ∃ r, alt.pat.reflectMatch? B s a = some r := by
  match alts, h with
  | [alt], h =>
    intro alt' halt'
    rw [List.mem_singleton] at halt'
    subst halt'
    exact ⟨_, h⟩
  | [], h | _ :: _ :: _, h =>
    unfold reflectAlternatives? at h
    obtain ⟨rs, hrs, _⟩ := Option.bind_eq_some_iff.mp h
    intro alt halt
    obtain ⟨r, _, hfa⟩ := mapM_some_of_mem hrs alt halt
    exact ⟨r, hfa⟩

/-- 変数を束縛する選択肢を複数持つ腕の写しが成り立てば、どの選択肢の照合の写しも成り立つ。 -/
theorem reflectAltSelections?_each {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {sel : List (Pred × List (Option Term × Ty))} (h : reflectAltSelections? B s a alts = some sel) :
    ∀ alt ∈ alts, ∃ r, alt.pat.reflectMatch? B s a = some r := by
  unfold reflectAltSelections? at h
  obtain ⟨ms, hms, _⟩ := Option.map_eq_some_iff.mp h
  intro alt halt
  obtain ⟨x, _, hfa⟩ := mapM_some_of_mem hms alt halt
  obtain ⟨r, hr, _⟩ := Option.bind_eq_some_iff.mp hfa
  exact ⟨r, hr⟩

/-- 腕の照合した事実（照合する値の項が無い場合を含む形）。項が無ければ事実は空である。 -/
theorem matchedFacts_true_opt {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv} {s : Option Term}
    {a : Ty} {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B s a alts = some (c, bs)) (hc : c.interpret ι η = true)
    (hv : ∀ st, s = some st → (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (matchedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  cases s with
  | none =>
    rw [(pathTests_none (reflectAlternatives?_each h)).1]
    simp [pathFacts]
  | some st => exact matchedFacts_true h hc (hv st rfl)

/-- 腕の除外の事実（照合する値の項が無い場合を含む形）。 -/
theorem excludedFacts_true_opt {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv} {s : Option Term}
    {a : Ty} {alts : List Alternative} {c : Pred} {bs : List (Option Term × Ty)}
    (h : reflectAlternatives? B s a alts = some (c, bs)) (hc : c.interpret ι η = false)
    (hv : ∀ st, s = some st → (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (excludedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  cases s with
  | none =>
    rw [(pathTests_none (reflectAlternatives?_each h)).2]
    simp [pathFacts]
  | some st => exact excludedFacts_true h hc (hv st rfl)

/-- 変数を束縛する選択肢を複数持つ腕の照合した事実（照合する値の項が無い場合を含む形）。 -/
theorem matchedFacts_true_selections_opt {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Option Term} {a : Ty} {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (h : reflectAltSelections? B s a alts = some sel) {r : Pred × List (Option Term × Ty)} (hr : r ∈ sel)
    (hrt : r.1.interpret ι η = true) (hv : ∀ st, s = some st → (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (matchedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  cases s with
  | none =>
    rw [(pathTests_none (reflectAltSelections?_each h)).1]
    simp [pathFacts]
  | some st => exact matchedFacts_true_selections h hr hrt (hv st rfl)

/-- 変数を束縛する選択肢を複数持つ腕の除外の事実（照合する値の項が無い場合を含む形）。 -/
theorem excludedFacts_true_selections_opt {ι : SymbolModel} {η η' : ObservationEnvModel} {B : ReflectBodyEnv}
    {s : Option Term} {a : Ty} {alts : List Alternative} {sel : List (Pred × List (Option Term × Ty))}
    (h : reflectAltSelections? B s a alts = some sel)
    (hc : (reflectOrList (sel.map Prod.fst)).interpret ι η = false)
    (hv : ∀ st, s = some st → (Term.var 0).interpret ι η' = st.interpret ι η) :
    ∀ f ∈ pathFacts (some (.var 0)) (excludedTests (Alternative.toCoreList alts)), f.interpret ι η' = true := by
  cases s with
  | none =>
    rw [(pathTests_none (reflectAltSelections?_each h)).2]
    simp [pathFacts]
  | some st => exact excludedFacts_true_selections h hc (hv st rfl)

end Benitoite.Release.Refinement.Surface
