import Benitoite.Release.Refinement.PreparedLeafSyntax
import Benitoite.Release.Refinement.ObservationDataSize
import Benitoite.Release.Refinement.FieldRelationSyntax
import Benitoite.Release.Refinement.ObservationInfo
import Benitoite.Release.Refinement.BuiltinFacts
import Benitoite.Release.Refinement.TermStructuralEq

/-!
# 値の大きさの葉の行の検査と健全性

値の大きさの葉の行（`DataSizeLeafKind`）の述語を葉の引数から一意に作り（`DataSizeLeaf.predicate`）、検査
（`DataSizeLeaf.check`）は葉の述語がそれと構文で等しいことを求める。参照は読まない。`D s t` は値の大きさの記号の適用
`.app (.builtin .dataSize) (dataSizeSig s) [some t]` である（`s` は data か list）。

- `nonnegative s`（引数 `[t]`）: `0 ≤ D s t`。
- `field ref c`（引数 `[t]`、`c` は空でない名前、欄の結果の sort は data か list）:
  `¬constructorIs(t, c) ∨ D ref.result (field ref t) < D .data t`。
- `listAt s resultData`（引数 `[l, i]`、`s` は data か list で、署名 `listAtSig s resultData` は整形式）:
  `¬(0 ≤ i ∧ i < List.length(l)) ∨ D s (listAt(l, i)) < D .list l`。署名の整形式は、核の別の葉
  （`listAtSlice`）と形成の検査が `listAt` の署名に課す条件と同じである。
- `listSlice`（引数 `[l, a, b]`）: `¬(0 ≤ a ∧ a ≤ b ∧ b ≤ List.length(l) ∧ b - a < List.length(l)) ∨
  D .list (listSlice(l, a, b)) < D .list l`。`b - a` は `.add b (.neg a)` と書く。

組込みの記号 `dataSize`・`listAt`・`listSlice` は記号の意味に依らない（`SymbolModel.applyRef` の組込みの枝）ので、
健全性（`DataSizeLeaf.check_sound`）はどの記号の意味・置換・環境でも成り立つ。置換の像を持たない変数の引数は、
値の大きさの適用のスロットでは値の無い位置（`none`）に、ほかの位置では整数の 0 に潰れる。どちらの場合も前件が偽に
なるか、左辺の大きさが 0 で右辺が空でない値の大きさになる。
-/
namespace Benitoite.Release.Refinement
namespace DataSizeLeaf

/-- 値の大きさの記号の適用（引数の sort `s` の署名）。 -/
def size (s : «Sort») (t : Term) : Term := .app (.builtin .dataSize) (dataSizeSig s) [some t]

/-- 値の大きさの葉が読む sort（data と list）。 -/
def sizeSort : «Sort» → Bool
  | .data | .list => true
  | _ => false

/-- 葉の行と葉の引数から作る述語。形の合わない引数では作らない。 -/
def predicate : DataSizeLeafKind → List Term → Option Pred
  | .nonnegative s, [t] => if sizeSort s then some (.le (.integer 0) (size s t)) else none
  | .field ref c, [t] =>
      if c != "" && sizeSort ref.result then
        some (.or (.not (.constructorIs t c)) (.lt (size ref.result (.field ref t)) (size .data t)))
      else none
  | .listAt s rd, [l, i] =>
      if sizeSort s && decide (listAtSig s rd).WellFormed then
        some (.or (.not (.and (.le (.integer 0) i) (.lt i (.measure .listLength l))))
          (.lt (size s (listAtTerm s l i rd)) (size .list l)))
      else none
  | .listSlice, [l, a, b] =>
      some (.or (.not (.and (.le (.integer 0) a) (.and (.le a b) (.and (.le b (.measure .listLength l))
          (.lt (.add b (.neg a)) (.measure .listLength l))))))
        (.lt (size .list (listSliceTerm l a b)) (size .list l)))
  | _, _ => none

/-- 値の大きさの葉の検査: 参照を持たず、葉の述語が行と引数から作る述語に構文で等しい。 -/
def check (k : DataSizeLeafKind) (l : PreparedLeaf) : Bool :=
  l.references.isEmpty && match predicate k l.arguments with
    | some p => predEq l.predicate p
    | none => false

/-! ## 解釈の補題 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel}

theorem alignTo_observeAs (s : «Sort») (t : Term) :
    Observation.alignTo (some s) (t.interpret ι η) = some (observeAs ι η s t) := by
  unfold observeAs
  cases t.interpret ι η <;> rfl

theorem integerAs_eq_integerD (t : Term) : integerAs ι η t = Observation.integerD (t.interpret ι η) := by
  unfold integerAs observeAs
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> simp [Observation.sort, Observation.integerD, Observation.default]

theorem alignTo_integer (t : Term) :
    Observation.alignTo (some .integer) (t.interpret ι η) = some (.integer (integerAs ι η t)) := by
  rw [integerAs_eq_integerD]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> simp [Observation.alignTo, Observation.sort, Observation.integerD, Observation.default]

theorem integerAs_of_interpret {t : Term} {n : Int} (h : t.interpret ι η = some (.integer n)) :
    integerAs ι η t = n := by
  rw [integerAs_eq_integerD, h]; rfl

theorem evalDataSize_of_sort {o : Observation} (h : o.sort = .data ∨ o.sort = .list) :
    LogicBuiltin.evalDataSize [some o] = some (.integer (o.dataSize : Int)) := by
  cases o <;> simp_all [Observation.sort, LogicBuiltin.evalDataSize]

theorem viewSort_of_sizeSort {s : «Sort»} (hs : sizeSort s = true) : SortSlot.viewSort (.fixed s) = some s := by
  cases s <;> simp_all [sizeSort, SortSlot.viewSort]

/-- 値の大きさの適用は、引数のスロットが項を持てば、引数を sort `s` へそろえた観測の大きさを値に持つ。 -/
theorem interpret_size_some {s : «Sort»} (hs : sizeSort s = true) (t : Term) :
    (Term.app (.builtin .dataSize) (dataSizeSig s) [some t]).interpret ι η =
      some (.integer ((observeAs ι η s t).dataSize : Int)) := by
  have hs' : (observeAs ι η s t).sort = .data ∨ (observeAs ι η s t).sort = .list := by
    rw [observeAs_sort]; cases s <;> simp_all [sizeSort]
  simp only [Term.interpret, symArgs, dataSizeSig, List.head?_cons, Option.bind_some, viewSort_of_sizeSort hs,
    alignTo_observeAs, SymbolModel.applyRef, evalDataSize_of_sort hs', SortSlot.resolve]
  simp [Observation.alignTo, Observation.sort]

/-- 値の大きさの適用は、引数のスロットが値を持たなければ 0 を値に持つ。 -/
theorem interpret_size_none (s : «Sort») :
    (Term.app (.builtin .dataSize) (dataSizeSig s) [none]).interpret ι η = some (.integer 0) := by
  simp only [Term.interpret, symArgs, dataSizeSig, List.head?_cons, Option.bind_some, SymbolModel.applyRef,
    SortSlot.resolve]
  split <;> simp [LogicBuiltin.evalDataSize, Observation.alignTo, Observation.default]

/-- 値の大きさの適用は、どのスロットでも負でない整数を値に持つ。 -/
theorem integerAs_size_nonneg {s : «Sort»} (hs : sizeSort s = true) (x : Option Term) :
    0 ≤ integerAs ι η (.app (.builtin .dataSize) (dataSizeSig s) [x]) := by
  cases x with
  | none => rw [integerAs_of_interpret (interpret_size_none s)]; exact Int.le_refl 0
  | some t => rw [integerAs_of_interpret (interpret_size_some hs t)]; exact Int.natCast_nonneg _

/-- リストの長さの measure は、項の値がリストの値ならその長さ、ほかでは 0 である。 -/
theorem integerAs_listLength (t : Term) :
    integerAs ι η (.measure .listLength t) = match t.interpret ι η with
      | some (.listValue xs) => (xs.length : Int)
      | _ => 0 := by
  rw [integerAs_eq_integerD]
  simp only [Term.interpret]
  cases h : t.interpret ι η with
  | none => rfl
  | some o => cases o <;> rfl

/-- リストの長さの measure が正なら、項の値は空でないリストの値である。 -/
theorem listValue_of_listLength_pos {t : Term} (h : 0 < integerAs ι η (.measure .listLength t)) :
    ∃ xs, t.interpret ι η = some (.listValue xs) ∧ integerAs ι η (.measure .listLength t) = xs.length ∧ xs ≠ [] := by
  rw [integerAs_listLength] at h ⊢
  split at h
  · rename_i xs hx
    refine ⟨xs, hx, rfl, ?_⟩
    intro he; subst he; simp at h
  · exact absurd h (Int.lt_irrefl 0)

/-- 像を持たない変数の項は整数の 0 に潰れ、リストの長さの measure は 0 である。 -/
theorem termBind_of_none {ν : ObservationEnv} {t : Term} (h : termBind? ν t = none) : termBind ν t = .integer 0 := by
  simp [termBind, h]

theorem termBind_of_some {ν : ObservationEnv} {t u : Term} (h : termBind? ν t = some u) : termBind ν t = u := by
  simp [termBind, h]

theorem integerAs_sub (x y : Term) : integerAs ι η (.add x (.neg y)) = integerAs ι η x - integerAs ι η y := by
  rw [integerAs_eq_integerD, integerAs_eq_integerD, integerAs_eq_integerD]
  simp only [Term.interpret, Observation.integerD]
  omega

theorem alignTo_some_sort {s : «Sort»} {x : Option Observation} {o : Observation}
    (h : Observation.alignTo (some s) x = some o) : o.sort = s := by
  cases x with
  | none =>
    simp only [Observation.alignTo, Option.some.injEq] at h
    subst h; exact Observation.default_sort s
  | some v =>
    simp only [Observation.alignTo, Option.some.injEq] at h
    subst h
    by_cases hv : v.sort = s <;> simp [hv, Observation.default_sort]

/-- 前件の否定と結論の選言は、前件が真なら結論が真のとき真である。 -/
theorem or_not_of_imp {p q : Pred} (h : p.interpret ι η = true → q.interpret ι η = true) :
    (Pred.or (.not p) q).interpret ι η = true := by
  simp only [Pred.interpret]
  cases hp : p.interpret ι η <;> simp_all

/-- 値の大きさの適用の値は、引数の項の値を sort `s` へそろえた観測が `o` なら、`o` の大きさである。 -/
theorem integerAs_size_of {s : «Sort»} (hs : sizeSort s = true) {t : Term} {o : Observation}
    (h : Observation.alignTo (some s) (t.interpret ι η) = some o) :
    integerAs ι η (.app (.builtin .dataSize) (dataSizeSig s) [some t]) = (o.dataSize : Int) := by
  rw [integerAs_of_interpret (interpret_size_some hs t)]
  rw [alignTo_observeAs, Option.some.injEq] at h
  rw [h]

end

/-! ## 健全性 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel}

theorem nonnegative_sound {s : «Sort»} (hs : sizeSort s = true) (t : Term) (ν : ObservationEnv) :
    (predBind ν (.le (.integer 0) (size s t))).interpret ι η = true := by
  simp only [predBind, size, bindSlots, slotBind, Pred.interpret, Pred.atomValue, termBind, termBind?,
    Option.getD_some]
  have h0 : integerAs ι η (.integer 0) = 0 := integerAs_of_interpret rfl
  rw [h0]
  exact decide_eq_true (integerAs_size_nonneg hs _)

theorem field_sound {ref : FieldRef} {c : ConName} (hc : c ≠ "") (hr : sizeSort ref.result = true) (t : Term)
    (ν : ObservationEnv) :
    (predBind ν (.or (.not (.constructorIs t c)) (.lt (size ref.result (.field ref t)) (size .data t)))).interpret ι η =
      true := by
  simp only [predBind, size, termBind_app, bindSlots, slotBind]
  simp only [Pred.interpret, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hct : (Pred.constructorIs (termBind ν t) c).interpret ι η = true
  · right
    obtain ⟨xs, hx, hobs⟩ := Pred.constructorIs_observeAs hct hc
    cases hb : termBind? ν t with
    | none =>
      rw [termBind_of_none hb] at hx
      simp [Term.interpret] at hx
    | some u =>
      rw [termBind_of_some hb] at hx hobs
      have hfield : termBind? ν (.field ref t) = some (.field ref u) := by simp [termBind?, hb]
      rw [hfield]
      have hproj : (Term.field ref u).interpret ι η = some ((Observation.dataValue c xs).projectField ref) := by
        simp only [Term.interpret, interpretPath_eq_projectPath, hx, projectPath]
      have hpsort : ((Observation.dataValue c xs).projectField ref).sort = ref.result :=
        Observation.projectField_sort _ ref
      have hobsField : observeAs ι η ref.result (.field ref u) = (Observation.dataValue c xs).projectField ref := by
        simp [observeAs, hproj, hpsort]
      simp only [Pred.atomValue, decide_eq_true_eq]
      rw [integerAs_of_interpret (interpret_size_some hr _), integerAs_of_interpret (interpret_size_some rfl _),
        hobsField, hobs]
      exact Int.ofNat_lt.mpr (Observation.dataSize_projectField_lt hc ref)
  · left
    simpa [Pred.interpret] using hct

theorem listAt_sound {s : «Sort»} (hs : sizeSort s = true) (rd : Option (DataName × ErasedTyList)) (l i : Term)
    (ν : ObservationEnv) :
    (predBind ν (.or (.not (.and (.le (.integer 0) i) (.lt i (.measure .listLength l))))
      (.lt (size s (listAtTerm s l i rd)) (size .list l)))).interpret ι η = true := by
  simp only [predBind]
  apply or_not_of_imp
  intro hpre
  simp only [Pred.interpret, Pred.atomValue, Bool.and_eq_true, decide_eq_true_eq] at hpre ⊢
  obtain ⟨h0, hi⟩ := hpre
  rw [integerAs_of_interpret (t := termBind ν (.integer 0)) rfl] at h0
  simp only [termBind_measure] at hi
  obtain ⟨xs, hxs, hlen, hne⟩ := listValue_of_listLength_pos (by omega : 0 < integerAs ι η
    (.measure .listLength (termBind ν l)))
  rw [hlen] at hi
  simp only [size, listAtTerm, termBind_app, bindSlots, slotBind, termBind?]
  cases hl : termBind? ν l with
  | none =>
    rw [termBind_of_none hl] at hxs
    simp [Term.interpret] at hxs
  | some l' =>
    rw [termBind_of_some hl] at hxs
    have hR : Observation.alignTo (some .list) (l'.interpret ι η) = some (.listValue xs) := by
      simp [hxs, Observation.alignTo, Observation.sort]
    rw [integerAs_size_of rfl hR]
    cases hib : termBind? ν i with
    | none =>
      have hL : Observation.alignTo (some s) ((Term.app (.builtin .listAt) (listAtSig s rd) [some l', none]).interpret ι η) =
          some (Observation.default s) := by
        simp [Term.interpret, symArgs, listAtSig, SortSlot.viewSort, SymbolModel.applyRef, LogicBuiltin.evalListAt,
          Observation.alignTo, SortSlot.resolve, Observation.default_sort]
      rw [integerAs_size_of hs hL, Observation.dataSize_default]
      exact_mod_cast Observation.dataSize_list_pos hne
    | some i' =>
      rw [termBind_of_some hib] at h0 hi
      have hL : (Term.app (.builtin .listAt) (listAtSig s rd) [some l', some i']).interpret ι η =
          Observation.alignTo (some s) (LogicBuiltin.evalListAt [some (.listValue xs), some (.integer (integerAs ι η i'))]) := by
        simp only [Term.interpret, symArgs, listAtSig, List.head?_cons, Option.bind_some, List.tail_cons,
          SymbolModel.applyRef, SortSlot.resolve]
        rw [show SortSlot.viewSort (.fixed .list) = some .list from rfl,
          show SortSlot.viewSort (.fixed .integer) = some .integer from rfl, hR, alignTo_integer]
      cases ho : Observation.alignTo (some s)
          (LogicBuiltin.evalListAt [some (.listValue xs), some (.integer (integerAs ι η i'))]) with
      | none => cases h : LogicBuiltin.evalListAt [some (.listValue xs), some (.integer (integerAs ι η i'))] <;>
          simp [h, Observation.alignTo] at ho
      | some o =>
        have hL' : Observation.alignTo (some s) ((Term.app (.builtin .listAt) (listAtSig s rd) [some l', some i']).interpret ι η) =
            some o := by
          rw [hL, ho]; simp [Observation.alignTo, alignTo_some_sort ho]
        rw [integerAs_size_of hs hL']
        exact_mod_cast Observation.dataSize_listAt_lt h0 hi (some s) ho

theorem listSlice_sound (l a b : Term) (ν : ObservationEnv) :
    (predBind ν (.or (.not (.and (.le (.integer 0) a) (.and (.le a b) (.and (.le b (.measure .listLength l))
        (.lt (.add b (.neg a)) (.measure .listLength l))))))
      (.lt (size .list (listSliceTerm l a b)) (size .list l)))).interpret ι η = true := by
  simp only [predBind]
  apply or_not_of_imp
  intro hpre
  simp only [Pred.interpret, Pred.atomValue, Bool.and_eq_true, decide_eq_true_eq] at hpre ⊢
  obtain ⟨ha, hab, hb, hlt⟩ := hpre
  rw [integerAs_of_interpret (t := termBind ν (.integer 0)) rfl] at ha
  simp only [termBind_measure, termBind_add, termBind_neg] at hb hlt
  rw [integerAs_sub] at hlt
  obtain ⟨xs, hxs, hlen, hne⟩ := listValue_of_listLength_pos (by omega : 0 < integerAs ι η
    (.measure .listLength (termBind ν l)))
  rw [hlen] at hb hlt
  simp only [size, listSliceTerm, termBind_app, bindSlots, slotBind, termBind?]
  cases hl : termBind? ν l with
  | none =>
    rw [termBind_of_none hl] at hxs
    simp [Term.interpret] at hxs
  | some l' =>
    rw [termBind_of_some hl] at hxs
    have hR : Observation.alignTo (some .list) (l'.interpret ι η) = some (.listValue xs) := by
      simp [hxs, Observation.alignTo, Observation.sort]
    rw [integerAs_size_of rfl hR]
    have hpos := Observation.dataSize_list_pos hne
    have hempty : ∀ x y : Option Term, (x = none ∨ y = none) →
        Observation.alignTo (some .list) ((Term.app (.builtin .listSlice) listSliceSig [some l', x, y]).interpret ι η) =
          some (.listValue []) := by
      intro x y hxy
      rcases hxy with rfl | rfl
      · cases y <;> simp [Term.interpret, symArgs, listSliceSig, SortSlot.viewSort, SymbolModel.applyRef,
          LogicBuiltin.eval, Observation.alignTo, SortSlot.resolve, Observation.default, Observation.sort]
      · cases x <;> simp [Term.interpret, symArgs, listSliceSig, SortSlot.viewSort, SymbolModel.applyRef,
          LogicBuiltin.eval, Observation.alignTo, SortSlot.resolve, Observation.default, Observation.sort]
    cases hab' : termBind? ν a with
    | none =>
      rw [integerAs_size_of rfl (hempty _ _ (.inl rfl))]
      exact_mod_cast hpos
    | some a' =>
      cases hbb : termBind? ν b with
      | none =>
        rw [integerAs_size_of rfl (hempty _ _ (.inr rfl))]
        exact_mod_cast hpos
      | some b' =>
        rw [termBind_of_some hab'] at ha hab hlt
        rw [termBind_of_some hbb] at hab hb hlt
        obtain ⟨ys, hys, hlt'⟩ := Observation.dataSize_listSlice_lt ha hab hb hlt
        have hL : Observation.alignTo (some .list)
            ((Term.app (.builtin .listSlice) listSliceSig [some l', some a', some b']).interpret ι η) =
              some (.listValue ys) := by
          simp only [Term.interpret, symArgs, listSliceSig, List.head?_cons, Option.bind_some, List.tail_cons,
            SymbolModel.applyRef, SortSlot.resolve]
          rw [show SortSlot.viewSort (.fixed .list) = some .list from rfl,
            show SortSlot.viewSort (.fixed .integer) = some .integer from rfl, hR, alignTo_integer, alignTo_integer, hys]
          simp [Observation.alignTo, Observation.sort]
        rw [integerAs_size_of rfl hL]
        exact_mod_cast hlt'

/-- 行と引数から作った述語は、どの記号の意味・置換・環境でも真である。 -/
theorem predicate_sound {k : DataSizeLeafKind} {ts : List Term} {p : Pred} (h : predicate k ts = some p)
    (ν : ObservationEnv) : (predBind ν p).interpret ι η = true := by
  unfold predicate at h
  split at h
  · split at h
    · rename_i hs; cases h; exact nonnegative_sound hs _ ν
    · cases h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact field_sound hc.1 hc.2 _ ν
    · cases h
  · split at h
    · rename_i hs; cases h; exact listAt_sound (Bool.and_eq_true_iff.mp hs).1 _ _ _ ν
    · cases h
  · cases h; exact listSlice_sound _ _ _ ν
  · cases h

/-- 検査に通った値の大きさの葉は、どの記号の意味・置換・環境でも成り立つ。 -/
theorem check_sound {k : DataSizeLeafKind} {l : PreparedLeaf} (h : check k l = true) (ν : ObservationEnv) :
    (predBind ν l.predicate).interpret ι η = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i p hp
    rw [(predEq_spec _ _).mp h]
    exact predicate_sound hp ν
  · cases h

end

end DataSizeLeaf
end Benitoite.Release.Refinement
