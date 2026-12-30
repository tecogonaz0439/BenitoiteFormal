import Benitoite.Release.Refinement.ReflectLeafSorts

/-!
# 葉 `appCongr` の健全性と、反射的な結論の健全性

- 反射的な結論（`ReflectLeaf.reflexiveConcl`）は、置換の像の二つの項の解釈が等しければ真である
  （`ReflectLeaf.reflexiveConcl_sound`）。等しさ・反射的な sort の比較・観測の一致・欄の関係（`fieldRelation`）の
  どれも、二つの項を解釈・sort へそろえた見方・深い見方（`dataSeeG_eq_normalizeData` で解釈から決まる）でだけ読む。
  `unfold` の葉もこの補題で結論を読む。
- 葉 `appCongr` の前件の一つの位置の等しさ（`ReflectLeaf.slotEqOk`）が置換の像で真なら、その位置の実引数の解釈は、
  署名の位置の見方へそろえて等しい（`ReflectLeaf.slotEqOk_sound`）。見方の無い固定の sort の位置は、両辺が表の下で
  その sort を持つことを検査が求めるので、sort の表に合う環境で解釈そのものが等しい。
- 前件が置換の像で真なら、二つの適用の引数の観測の列は等しく（`ReflectLeaf.congrOk_symArgs`）、適用の値も等しい。
  読む変数が表の観測を持つ位置にある実引数の置換の像は、項を持つ（`termBind?_eq_some_of_observed`）。
- 葉 `appCongr` は、どの記号の意味でも、置換が sort を保ち環境が sort の表に合えば成り立つ
  （`ReflectLeaf.congrCheck_sound`）。定義の表と範囲を読まない。
-/
namespace Benitoite.Release.Refinement

section
variable {ι : SymbolModel} {η : ObservationEnvModel}

/-! ## 見方の補題 -/

/-- sort へそろえた解釈は、sort へそろえた見方である。 -/
theorem alignTo_interpret_some (s : «Sort») (t : Term) :
    Observation.alignTo (some s) (t.interpret ι η) = some (observeAs ι η s t) := by
  simp only [observeAs]
  cases t.interpret ι η <;> rfl

/-- 整数へそろえた見方は、整数の読みの整数である。 -/
theorem observeAs_integer_eq (t : Term) : observeAs ι η .integer t = .integer (integerAs ι η t) := by
  have hs := observeAs_hasSort (ι := ι) η .integer t
  simp only [integerAs]
  generalize observeAs ι η .integer t = o at hs ⊢
  cases o <;> simp_all [Observation.sort]

/-- data へそろえた見方は、深い見方である。 -/
theorem observeAs_data_eq_dataSeeG (t : Term) : observeAs ι η .data t = dataSeeG ι η t := by
  rw [dataSeeG_eq_normalizeData]
  simp only [observeAs, normalizeData, Observation.atSort]
  cases t.interpret ι η <;> rfl

/-- 解釈が sort `s` の観測なら、それは sort `s` へそろえた見方である。 -/
theorem interpret_eq_observeAs_of_sort {t : Term} {o : Observation} {s : «Sort»} (h : t.interpret ι η = some o)
    (hs : o.sort = s) : t.interpret ι η = some (observeAs ι η s t) := by
  simp only [observeAs, h, hs, ↓reduceIte]

/-- 文字・真偽値・文字列・unit の sort の二つの観測の `compare … eq` が真なら、二つは等しい。 -/
theorem Observation.eq_of_compare_eq {s : «Sort»}
    (hs : s = .character ∨ s = .boolean ∨ s = .string ∨ s = .unit) {x y : Observation} (hx : x.sort = s)
    (hy : y.sort = s) (h : x.compare .eq y = true) : x = y := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    cases x <;> cases y <;> simp_all [Observation.sort, Observation.compare, Comparison.fromEqLt]

/-- 等しさの比較が反射的な sort の観測は、自身と `compare … eq` で等しい。 -/
theorem Observation.compare_eq_refl {s : «Sort»} {o : Observation} (hs : ReflectLeaf.reflexiveCompareSort s = true)
    (ho : o.sort = s) : o.compare .eq o = true := by
  subst ho
  cases o <;> simp_all [ReflectLeaf.reflexiveCompareSort, Observation.sort, Observation.compare, Comparison.fromEqLt]

/-- 読む変数が表の観測を持つ位置にある項の置換の像は、項を持つ。 -/
theorem termBind?_eq_some_of_observed {ν : ObservationEnv} {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {t : Term} (h : t.readVarsIn? (SortSlot.observedAt? S₀) = true) : termBind? ν t = some (termBind ν t) := by
  cases t with
  | var i =>
    simp only [Term.readVarsIn?, SortSlot.observedAt?] at h
    cases hi : S₀[i]? with
    | none => simp [hi] at h
    | some σ =>
      have hσ : σ ≠ .unobserved := by
        intro he
        subst he
        simp [hi] at h
      obtain ⟨u, hu, -⟩ := hν i σ hi hσ
      simp [termBind, termBind?, hu]
  | _ => rfl

/-- 述語の読む変数の条件は、連言の各項に移る。 -/
theorem Pred.readVarsIn?_of_mem_conjuncts {Q : Nat → Bool} :
    (p : Pred) → p.readVarsIn? Q = true → ∀ q ∈ p.conjuncts, q.readVarsIn? Q = true
  | .truth, _, q, hq => by simp [Pred.conjuncts] at hq
  | .and p₁ p₂, h, q, hq => by
    simp only [Pred.readVarsIn?, Bool.and_eq_true] at h
    simp only [Pred.conjuncts, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Pred.readVarsIn?_of_mem_conjuncts p₁ h.1 q hq
    · exact Pred.readVarsIn?_of_mem_conjuncts p₂ h.2 q hq
  | .falsity, h, q, hq | .eq _ _, h, q, hq | .le _ _, h, q, hq | .lt _ _, h, q, hq | .compare _ _ _ _, h, q, hq
  | .floatClass _ _ _, h, q, hq | .decimalRepresented _, h, q, hq | .charactersIn _ _ _, h, q, hq
  | .member _ _ _, h, q, hq | .constructorIs _ _, h, q, hq | .obsEq _ _ _, h, q, hq | .or _ _, h, q, hq
  | .not _, h, q, hq => by
    simp only [Pred.conjuncts, List.mem_singleton] at hq
    subst hq
    exact h

/-! ## 反射的な結論 -/

namespace ReflectLeaf

/-- 反射的な結論は、置換の像の二つの項の解釈が等しければ真である。 -/
theorem reflexiveConcl_sound {ν : ObservationEnv} {res : SortSlot} {lhs rhs : Term} {c : Pred}
    (h : reflexiveConcl res lhs rhs c = true)
    (he : (termBind ν lhs).interpret ι η = (termBind ν rhs).interpret ι η) :
    (predBind ν c).interpret ι η = true := by
  have hobs : ∀ s, observeAs ι η s (termBind ν lhs) = observeAs ι η s (termBind ν rhs) := by
    intro s
    simp only [observeAs, he]
  have hsee : dataSeeG ι η (termBind ν lhs) = dataSeeG ι η (termBind ν rhs) := by
    rw [dataSeeG_eq_normalizeData, dataSeeG_eq_normalizeData, he]
  have hmeas : ∀ m, integerAs ι η (.measure m (termBind ν lhs)) = integerAs ι η (.measure m (termBind ν rhs)) := by
    intro m
    simp only [integerAs, observeAs, Term.interpret, he]
  unfold reflexiveConcl at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · simp only [Bool.and_eq_true, termEq_spec] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [predBind, Pred.interpret, Pred.atomValue, integerAs, hobs, decide_true]
    · rename_i s _ _
      simp only [Bool.and_eq_true, termEq_spec] at h
      obtain ⟨⟨hs, rfl⟩, rfl⟩ := h
      simp only [predBind, Pred.interpret, Pred.atomValue]
      rw [hobs s]
      exact Observation.compare_eq_refl hs (observeAs_hasSort η s _)
    · rename_i s _ _
      simp only [Bool.and_eq_true, termEq_spec] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [predBind, Pred.interpret, Pred.atomValue]
      split
      · rw [hsee]
        exact Observation.structEq_refl _
      · rw [hobs s]
        exact Observation.structEq_refl _
    · cases h
  · split at h
    · rename_i s
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [(predEq_spec _ _).mp h, fieldRelation_bind]
        exact fieldRelation_of_observeAs_eq (fun _ => hobs s) (fun m _ => hmeas m) (fun _ => hsee)
      · split at h
        · rename_i m _ _
          rw [(predEq_spec _ _).mp h]
          simp only [fieldRelation, predBind, termBind_measure, Pred.interpret, Pred.atomValue, hmeas m,
            decide_true]
        · cases h
    · cases h

/-! ## 葉 `appCongr` -/

/-- 前件の一つの位置の等しさが読む実引数は、等しさの述語の読む変数を読む。 -/
theorem slotEqOk_readVars {S₀ : List SortSlot} {σ : SortSlot} {a b : Term} {p : Pred} {Q : Nat → Bool}
    (h : slotEqOk S₀ σ a b p = true) (hp : p.readVarsIn? Q = true) :
    a.readVarsIn? Q = true ∧ b.readVarsIn? Q = true := by
  unfold slotEqOk at h
  split at h
  · simp only [Bool.and_eq_true, termEq_spec] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa only [Pred.readVarsIn?, Bool.and_eq_true] using hp
  · simp only [Bool.and_eq_true, termEq_spec] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h
    simpa only [Pred.readVarsIn?, Bool.and_eq_true] using hp
  · simp only [Bool.and_eq_true, termEq_spec] at h
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, -⟩ := h
    simpa only [Pred.readVarsIn?, Bool.and_eq_true] using hp
  · cases h

/-- 前件の一つの位置の等しさが置換の像で真なら、その位置の実引数の解釈は、署名の位置の見方へそろえて等しい。 -/
theorem slotEqOk_sound {S₀ S : List SortSlot} {ν : ObservationEnv} (hν : ν.SortPreserving S₀ S)
    (hη : η.WellSorted ι S) {σ : SortSlot} {a b : Term} {p : Pred} (h : slotEqOk S₀ σ a b p = true)
    (hp : (predBind ν p).interpret ι η = true) :
    Observation.alignTo σ.viewSort ((termBind ν a).interpret ι η) =
      Observation.alignTo σ.viewSort ((termBind ν b).interpret ι η) := by
  unfold slotEqOk at h
  split at h
  · simp only [Bool.and_eq_true, termEq_spec] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [predBind, Pred.interpret, Pred.atomValue, decide_eq_true_eq] at hp
    simp only [SortSlot.viewSort, alignTo_interpret_some, observeAs_integer_eq, hp]
  · rename_i s s' _ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, termEq_spec] at h
    obtain ⟨⟨⟨rfl, hs⟩, rfl⟩, rfl⟩ := h
    simp only [predBind, Pred.interpret, Pred.atomValue] at hp
    have hs' : s = .character ∨ s = .boolean ∨ s = .string ∨ s = .unit := by
      rcases hs with ((h | h) | h) | h <;> simp [h]
    have hv : SortSlot.viewSort (.fixed s) = some s := by
      rcases hs' with rfl | rfl | rfl | rfl <;> rfl
    rw [hv, alignTo_interpret_some, alignTo_interpret_some,
      Observation.eq_of_compare_eq hs' (observeAs_hasSort η s _) (observeAs_hasSort η s _) hp]
  · rename_i s s' _ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, termEq_spec] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hview⟩ := h
    simp only [predBind, Pred.interpret, Pred.atomValue] at hp
    cases hvs : SortSlot.viewSort (.fixed s) with
    | some v =>
      have hvs' : v = s := by
        cases s <;> simp [SortSlot.viewSort] at hvs <;> first | exact hvs.symm | rfl
      subst hvs'
      rw [alignTo_interpret_some, alignTo_interpret_some]
      by_cases hd : v = .data
      · subst hd
        rw [ite_eq_left rfl] at hp
        rw [observeAs_data_eq_dataSeeG, observeAs_data_eq_dataSeeG, (Observation.structEq_spec _ _).mp hp]
      · rw [ite_eq_right hd] at hp
        rw [(Observation.structEq_spec _ _).mp hp]
    | none =>
      rw [hvs] at hview
      simp only [Option.isSome_none, Bool.false_eq_true, false_or, Term.sortsAs?_iff] at hview
      have hd : s ≠ .data := by
        intro he
        subst he
        simp [SortSlot.viewSort] at hvs
      rw [ite_eq_right hd] at hp
      have hab := (Observation.structEq_spec _ _).mp hp
      have hsort : ∀ t : Term, t.SortsAs S₀ s →
          (termBind ν t).interpret ι η = some (observeAs ι η s (termBind ν t)) := by
        intro t ht
        obtain ⟨u, hu, hus⟩ := Term.sortsAs_bind hν ht
        have hb : termBind ν t = u := by simp [termBind, hu]
        obtain ⟨o, ho, hos⟩ := Term.interpret_sort_of_sortsAs hη u s hus
        rw [hb]
        exact interpret_eq_observeAs_of_sort ho hos
      simp only [Observation.alignTo]
      rw [hsort _ hview.1, hsort _ hview.2, hab]
  · cases h

/-- 一つ目の実引数の後ろの観測の列が等しければ、引数の観測の列は等しい。 -/
theorem symArgs_cons_congr (ss : List SortSlot) (x : Option Term) {xs ys : List (Option Term)}
    (h : symArgs ι η ss.tail xs = symArgs ι η ss.tail ys) : symArgs ι η ss (x :: xs) = symArgs ι η ss (x :: ys) := by
  cases x <;> simp only [symArgs, h]

/-- 前件の各位置の等しさが置換の像で真なら、二つの適用の引数の観測の列は等しい。 -/
theorem congrOk_symArgs {S₀ S : List SortSlot} {ν : ObservationEnv} (hν : ν.SortPreserving S₀ S)
    (hη : η.WellSorted ι S) (σs : List SortSlot) :
    ∀ (xs ys : List (Option Term)) (ps : List Pred), congrOk S₀ σs xs ys ps = true →
      (∀ p ∈ ps, (predBind ν p).interpret ι η = true) →
      (∀ p ∈ ps, p.readVarsIn? (SortSlot.observedAt? S₀) = true) →
      symArgs ι η σs (bindSlots ν xs) = symArgs ι η σs (bindSlots ν ys) := by
  induction σs with
  | nil =>
    intro xs ys ps h _ _
    cases xs <;> cases ys <;> cases ps <;> simp [congrOk] at h ⊢
  | cons σ σs ih =>
    intro xs ys ps h hps hrs
    cases xs with
    | nil => cases ys <;> cases ps <;> simp [congrOk] at h
    | cons x xs =>
      cases ys with
      | nil => cases ps <;> simp [congrOk] at h
      | cons y ys =>
        cases x with
        | none =>
          cases y with
          | none =>
            simp only [congrOk] at h
            exact symArgs_cons_congr _ _ (ih xs ys ps h hps hrs)
          | some _ => simp [congrOk] at h
        | some a =>
          cases y with
          | none => simp [congrOk] at h
          | some b =>
            simp only [congrOk] at h
            by_cases hab : termEq a b = true
            · rw [ite_eq_left hab] at h
              have he := (termEq_spec a b).mp hab
              subst he
              exact symArgs_cons_congr _ _ (ih xs ys ps h hps hrs)
            · rw [ite_eq_right hab] at h
              cases ps with
              | nil => cases h
              | cons p ps =>
                simp only [Bool.and_eq_true] at h
                obtain ⟨hp, h⟩ := h
                have hrp := hrs p (List.mem_cons_self ..)
                obtain ⟨ra, rb⟩ := slotEqOk_readVars hp hrp
                simp only [bindSlots, slotBind, termBind?_eq_some_of_observed hν ra,
                  termBind?_eq_some_of_observed hν rb, symArgs, List.head?_cons, List.tail_cons]
                congr 1
                · exact slotEqOk_sound hν hη hp (hps p (List.mem_cons_self ..))
                · exact ih xs ys ps h (fun q hq => hps q (List.mem_cons_of_mem _ hq))
                    (fun q hq => hrs q (List.mem_cons_of_mem _ hq))

/-- 適用の項のスロットが取れるなら、項はその関数と署名の適用である。 -/
theorem appSlots?_eq_some {f : FunName} {sig : SymbolSig} {t : Term} {xs : List (Option Term)}
    (h : appSlots? f sig t = some xs) : t = .app (.defined f) sig xs := by
  unfold appSlots? at h
  split at h
  · split at h
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      cases h
      rfl
    · cases h
  · cases h

/-- 葉 `appCongr` の健全性: 検査に通った葉の述語の置換の像は、置換が sort を保ち、環境が sort の表に合えば真である。
定義の表と範囲を読まないので、どの記号の意味でも成り立つ。 -/
theorem congrCheck_sound {S₀ S : List SortSlot} {ν : ObservationEnv} (hν : ν.SortPreserving S₀ S)
    (hη : η.WellSorted ι S) {f : FunName} {d : LogicDef} {ts : List ErasedTy} {l : PreparedLeaf}
    (h : congrCheck S₀ f d ts l = true) : (predBind ν l.predicate).interpret ι η = true := by
  unfold congrCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hread⟩, h⟩ := h
  generalize l.arguments = A at h
  generalize l.predicate = P at h hread ⊢
  split at h
  · rename_i app₁ app₂ pre c
    cases hx : appSlots? f (d.sig.substTypeAt 0 ts) app₁ with
    | none => simp [hx] at h
    | some xs =>
      cases hy : appSlots? f (d.sig.substTypeAt 0 ts) app₂ with
      | none => simp [hx, hy] at h
      | some ys =>
        simp only [hx, hy, Bool.and_eq_true] at h
        obtain ⟨⟨-, hcongr⟩, hconcl⟩ := h
        simp only [Pred.readVarsObserved?, Pred.readVarsIn?, Bool.and_eq_true] at hread
        simp only [predBind, Pred.interpret, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hpre : (predBind ν pre).interpret ι η = true
        · right
          have hps := (Pred.interpret_conjuncts_at pre ν η).mp hpre
          have hrs := Pred.readVarsIn?_of_mem_conjuncts pre hread.1
          have hsym := congrOk_symArgs hν hη _ xs ys pre.conjuncts hcongr hps hrs
          refine reflexiveConcl_sound hconcl ?_
          rw [appSlots?_eq_some hx, appSlots?_eq_some hy]
          simp only [termBind_app, Term.interpret, hsym]
        · left
          simpa using hpre
  · simp at h

end ReflectLeaf
end

end Benitoite.Release.Refinement
