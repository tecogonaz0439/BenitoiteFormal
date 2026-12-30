import Benitoite.Release.Refinement.ClosedEvaluation

/-!
# 値の大きさ（`Observation.dataSize`）の観測の層

data とリストの値の大きさ `Observation.dataSize` の観測の層の補題を置く。組込みの記号 `dataSize` は記号の意味に依らない
（`SymbolModel.applyRef` の `.builtin .dataSize` の枝）ので、ここの補題は記号の意味と環境を問わない。値の大きさの葉
（`DataSizeLeaf.lean`）の健全性と、停止の義務の measure の減少が使う。

- 欄とリストの要素: 名前の空でない構成子の値の欄、リストの値の要素の大きさは、元の値より小さい。どの sort の既定値の
  大きさも 0 で、欄の射影（`Observation.projectField`）の値の大きさは元の値より小さい。
- `dataSizeListAt`: 範囲の中の位置（`0 ≤ i < List.length(l)`）の `listAt(l, i)` の値の大きさは、`l` の値より小さい
  （`Observation.dataSize_listAt_lt`。全域のモデルの `LogicBuiltin.evalListAt` で読む）。要素の観測が無いときや、
  結果の sort へそろえて既定値に落ちるときも、既定値の大きさは 0 で、空でないリストの値の大きさは 1 以上なので小さい。
- `dataSizeListSlice`: 真の部分列の `listSlice(l, a, b)`（`0 ≤ a ≤ b ≤ List.length(l)` かつ `b - a < List.length(l)`）の
  値の大きさは、`l` の値より小さい（`Observation.dataSize_listSlice_lt`）。リストのパターンが出す
  `listSlice(s, n, len - m)`（`len + 0` を含む）はこの形である。
- `dataSizeField`: 構成子の名前が空でない `constructorIs(t, c)` が真なら、`t` の data の見方は既定値でない
  （`Pred.constructorIs_observeAs`）。欄の射影の値の大きさは元の値より小さい（`Observation.dataSize_projectField_lt`
  につなぐ `Pred.constructorIs_projectField_lt`）。
-/
namespace Benitoite.Release.Refinement

/-! ## 欄とリストの要素の大きさ -/

/-- 欄の値の大きさは、欄の列の大きさの和を超えない。 -/
theorem Observation.dataSize_le_slots : (xs : List (Option Observation)) → ∀ (j : Nat) (o : Observation),
    xs[j]? = some (some o) →
    o.dataSize ≤ Observation.dataSizeSlots xs
  | [], j, o, h => by simp at h
  | x :: xs, 0, o, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Observation.dataSizeSlots]
    omega
  | x :: xs, j + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h
    have := Observation.dataSize_le_slots xs j o h
    cases x <;> simp only [Observation.dataSizeSlots] <;> omega

private theorem dataSize_ite_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]
private theorem dataSize_ite_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- 名前の空でない構成子の値の大きさは、1 と欄の列の大きさの和である。 -/
theorem Observation.dataSize_dataValue {c : ConName} (hc : c ≠ "") (xs : List (Option Observation)) :
    (Observation.dataValue c xs).dataSize = 1 + Observation.dataSizeSlots xs := by
  have hb : ¬ (c == "") = true := by simpa using hc
  simp only [Observation.dataSize]
  rw [dataSize_ite_neg hb]

/-- 名前の空でない構成子の値の欄の大きさは、構成子の値の大きさより小さい。 -/
theorem Observation.dataSize_field_lt {c : ConName} {xs : List (Option Observation)} {j : Nat} {o : Observation}
    (hc : c ≠ "") (h : xs[j]? = some (some o)) : o.dataSize < (Observation.dataValue c xs).dataSize := by
  have := Observation.dataSize_le_slots xs j o h
  rw [Observation.dataSize_dataValue hc]
  omega

/-- リストの値の要素の大きさは、リストの値の大きさより小さい。 -/
theorem Observation.dataSize_elem_lt {xs : List (Option Observation)} {j : Nat} {o : Observation}
    (h : xs[j]? = some (some o)) : o.dataSize < (Observation.listValue xs).dataSize := by
  have := Observation.dataSize_le_slots xs j o h
  have hj : j < xs.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [Observation.dataSize]
  omega

/-- 名前の空でない構成子の値のリストの欄の要素の大きさは、構成子の値の大きさより小さい。 -/
theorem Observation.dataSize_field_elem_lt {c : ConName} {xs ys : List (Option Observation)} {j k : Nat}
    {o : Observation} (hc : c ≠ "") (hf : xs[j]? = some (some (.listValue ys))) (he : ys[k]? = some (some o)) :
    o.dataSize < (Observation.dataValue c xs).dataSize :=
  Nat.lt_trans (Observation.dataSize_elem_lt he) (Observation.dataSize_field_lt hc hf)

/-- どの sort の既定値の大きさも 0 である（data の既定値 `dataValue "" []` とリストの既定値 `listValue []` を含む）。 -/
theorem Observation.dataSize_default (s : «Sort») : (Observation.default s).dataSize = 0 := by
  cases s with
  | target t => cases t <;> rfl
  | _ => rfl

/-- 欄の射影（設計の葉 `dataSizeField`）: 名前の空でない構成子の値を欄へ射影した値の大きさは、元の値より小さい。欄が
欠けるか、構成子が違うか、欄の sort が合わずに既定値に落ちる場合も、既定値の大きさが 0 なので成り立つ。 -/
theorem Observation.dataSize_projectField_lt {c : ConName} {xs : List (Option Observation)} (hc : c ≠ "")
    (r : FieldRef) : ((Observation.dataValue c xs).projectField r).dataSize < (Observation.dataValue c xs).dataSize := by
  have hpos : 0 < (Observation.dataValue c xs).dataSize := by
    rw [Observation.dataSize_dataValue hc]; omega
  have hd : (Observation.default r.result).dataSize < (Observation.dataValue c xs).dataSize := by
    rw [Observation.dataSize_default]; exact hpos
  simp only [Observation.projectField]
  by_cases h1 : c = r.constructor
  · rw [dataSize_ite_pos h1]
    cases hx : xs[r.position]? with
    | none => exact hd
    | some ox =>
      cases ox with
      | none => exact hd
      | some x =>
        by_cases h2 : x.sort = r.result
        · show (if x.sort = r.result then x else Observation.default r.result).dataSize < _
          rw [dataSize_ite_pos h2]; exact Observation.dataSize_field_lt hc hx
        · show (if x.sort = r.result then x else Observation.default r.result).dataSize < _
          rw [dataSize_ite_neg h2]; exact hd
  · rw [dataSize_ite_neg h1]; exact hd

/-- 欄の列の大きさの和は、先頭を除いた列の和より小さくならない。 -/
theorem Observation.dataSizeSlots_tail_le (xs : List (Option Observation)) :
    Observation.dataSizeSlots xs.tail ≤ Observation.dataSizeSlots xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs => cases x <;> simp only [List.tail_cons, Observation.dataSizeSlots] <;> omega

/-- リストの末尾（設計の葉 `dataSizeListSlice` の `listSlice(l, 1, List.length(l))`）: 空でないリストの値の先頭を
除いた値の大きさは、元の値より小さい。 -/
theorem Observation.dataSize_tail_lt {xs : List (Option Observation)} (h : xs ≠ []) :
    (Observation.listValue xs.tail).dataSize < (Observation.listValue xs).dataSize := by
  have := Observation.dataSizeSlots_tail_le xs
  have hl : xs.tail.length + 1 = xs.length := by
    cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  simp only [Observation.dataSize]
  omega

/-- 組込みの `listSlice` の観測の形（`LogicBuiltin.eval .listSlice`）で、空でないリストの `listSlice(l, 1, List.length(l))`
の値の大きさは、元のリストの値より小さい。 -/
theorem Observation.dataSize_listSlice_one_lt {xs : List (Option Observation)} (h : xs ≠ []) :
    ∃ ys, LogicBuiltin.eval .listSlice [some (.listValue xs), some (.integer 1), some (.integer xs.length)] =
      some (.listValue ys) ∧ (Observation.listValue ys).dataSize < (Observation.listValue xs).dataSize := by
  have hpos : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => simp
  refine ⟨(xs.drop 1).take (((xs.length : Int) - 1).toNat), ?_, ?_⟩
  · have hc : (0 : Int) ≤ 1 ∧ (1 : Int) ≤ (xs.length : Int) ∧ (xs.length : Int) ≤ (xs.length : Int) := by omega
    simp only [LogicBuiltin.eval]
    rw [dataSize_ite_pos hc]
    rfl
  · have htake : (xs.drop 1).take (((xs.length : Int) - 1).toNat) = xs.tail := by
      rw [List.drop_one]
      apply List.take_of_length_le
      simp only [List.length_tail]
      omega
    rw [htake]
    exact Observation.dataSize_tail_lt h

/-! ## 部分列の大きさ -/

theorem Observation.dataSizeSlots_drop : (n : Nat) → (xs : List (Option Observation)) →
    Observation.dataSizeSlots (xs.drop n) ≤ Observation.dataSizeSlots xs
  | 0, xs => by simp
  | _ + 1, [] => by simp
  | n + 1, x :: xs => by
    have := Observation.dataSizeSlots_drop n xs
    cases x <;> simp only [List.drop_succ_cons, Observation.dataSizeSlots] <;> omega

theorem Observation.dataSizeSlots_take : (n : Nat) → (xs : List (Option Observation)) →
    Observation.dataSizeSlots (xs.take n) ≤ Observation.dataSizeSlots xs
  | 0, xs => by simp [Observation.dataSizeSlots]
  | _ + 1, [] => by simp
  | n + 1, x :: xs => by
    have := Observation.dataSizeSlots_take n xs
    cases x <;> simp only [List.take_succ_cons, Observation.dataSizeSlots] <;> omega

/-! ## `listAt` -/

theorem Observation.filterTarget_eq_some {x : Option Observation} {o : Observation}
    (h : Observation.filterTarget x = some o) : x = some o := by
  unfold Observation.filterTarget at h
  split at h
  · split at h
    · exact h
    · cases h
  · exact h

/-- 空でないリストの値の大きさは 1 以上である。 -/
theorem Observation.dataSize_list_pos {xs : List (Option Observation)} (h : xs ≠ []) :
    0 < (Observation.listValue xs).dataSize := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => simp only [Observation.dataSize, List.length_cons]; omega

/-- 設計の葉 `dataSizeListAt`: 範囲の中の位置の `listAt(l, i)` の全域のモデルの値（`LogicBuiltin.evalListAt`）を、どの
見方へそろえても（そろえずに渡しても）、その大きさは `l` の値より小さい。要素の観測が無いときにそろえた既定値も含む。 -/
theorem Observation.dataSize_listAt_lt {xs : List (Option Observation)} {i : Int} (h0 : 0 ≤ i)
    (hi : i < (xs.length : Int)) (v : Option «Sort») {o : Observation}
    (h : Observation.alignTo v (LogicBuiltin.evalListAt [some (.listValue xs), some (.integer i)]) = some o) :
    o.dataSize < (Observation.listValue xs).dataSize := by
  have hne : xs ≠ [] := by
    intro he; subst he; simp at hi; omega
  have hpos := Observation.dataSize_list_pos hne
  have helem : ∀ o', LogicBuiltin.evalListAt [some (.listValue xs), some (.integer i)] = some o' →
      o'.dataSize < (Observation.listValue xs).dataSize := by
    intro o' he
    simp only [LogicBuiltin.evalListAt, h0, hi, and_self, ↓reduceIte] at he
    cases hx : xs[i.toNat]? with
    | none => rw [hx] at he; cases he
    | some x =>
      rw [hx] at he
      simp only [Option.join_some] at he
      subst he
      exact Observation.dataSize_elem_lt hx
  cases v with
  | none =>
    simp only [Observation.alignTo] at h
    exact helem o h
  | some s =>
    cases he : LogicBuiltin.evalListAt [some (.listValue xs), some (.integer i)] with
    | none =>
      rw [he] at h
      simp only [Observation.alignTo, Option.some.injEq] at h
      subst h
      rw [Observation.dataSize_default]; exact hpos
    | some o' =>
      rw [he] at h
      simp only [Observation.alignTo, Option.some.injEq] at h
      subst h
      split
      · exact helem o' he
      · rw [Observation.dataSize_default]; exact hpos

/-! ## `listSlice` -/

/-- 設計の葉 `dataSizeListSlice` の一般の形: 真の部分列の `listSlice(l, a, b)` は値を持ち、その大きさは `l` の値より
小さい。 -/
theorem Observation.dataSize_listSlice_lt {xs : List (Option Observation)} {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (xs.length : Int)) (hlt : b - a < (xs.length : Int)) :
    ∃ ys, LogicBuiltin.eval .listSlice [some (.listValue xs), some (.integer a), some (.integer b)] =
      some (.listValue ys) ∧ (Observation.listValue ys).dataSize < (Observation.listValue xs).dataSize := by
  refine ⟨(xs.drop a.toNat).take (b - a).toNat, ?_, ?_⟩
  · simp only [LogicBuiltin.eval, ha, hab, hb, and_self, ↓reduceIte]
  · have h1 := Observation.dataSizeSlots_take (b - a).toNat (xs.drop a.toNat)
    have h2 := Observation.dataSizeSlots_drop a.toNat xs
    have hl : ((xs.drop a.toNat).take (b - a).toNat).length ≤ (b - a).toNat := List.length_take_le _ _
    simp only [Observation.dataSize]
    omega

/-- リストのパターンの `listSlice(s, n, len - m)`（`n` は先頭の要素の数、`m` は末尾の要素の数、`len` は長さ）は、
`n + m ≥ 1` で `n + m ≤ len` なら真の部分列であり、大きさが小さい（`[first, ..rest]` は `n = 1`・`m = 0`）。 -/
theorem Observation.dataSize_listSlice_pattern_lt {xs : List (Option Observation)} {n m : Nat}
    (hnm : 1 ≤ n + m) (hle : n + m ≤ xs.length) :
    ∃ ys, LogicBuiltin.eval .listSlice
        [some (.listValue xs), some (.integer n), some (.integer ((xs.length : Int) - m))] =
      some (.listValue ys) ∧ (Observation.listValue ys).dataSize < (Observation.listValue xs).dataSize :=
  Observation.dataSize_listSlice_lt (by omega) (by omega) (by omega) (by omega)

/-! ## `constructorIs` と欄の射影 -/

/-- 構成子の名前が空でない `constructorIs(t, c)` が真なら、`t` の値は構成子 `c` の data の値であり、data の見方は
既定値（名前の空な値）に落ちていない。 -/
theorem Pred.constructorIs_observeAs {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") :
    ∃ xs, t.interpret ι η = some (.dataValue c xs) ∧ observeAs ι η .data t = .dataValue c xs := by
  simp only [Pred.interpret, Pred.atomValue] at h
  cases hv : t.interpret ι η with
  | none =>
    simp [observeAs, hv, Observation.default] at h
    exact absurd (by first | exact h | exact h.symm) hc
  | some o =>
    by_cases hs : o.sort = .data
    · cases o with
      | dataValue d xs =>
        simp [observeAs, hv, Observation.sort] at h
        subst h
        exact ⟨xs, rfl, by simp [observeAs, hv, Observation.sort]⟩
      | _ => simp [Observation.sort] at hs
    · simp [observeAs, hv, hs, Observation.default] at h
      exact absurd (by first | exact h | exact h.symm) hc

/-- 設計の葉 `dataSizeField` の述語の層: 構成子の名前が空でない `constructorIs(t, c)` が真なら、`t` の data の見方を
どの欄へ射影した値の大きさも、元の値より小さい。 -/
theorem Pred.constructorIs_projectField_lt {ι : SymbolModel} {η : ObservationEnvModel} {t : Term} {c : ConName}
    (h : (Pred.constructorIs t c).interpret ι η = true) (hc : c ≠ "") (r : FieldRef) :
    ((observeAs ι η .data t).projectField r).dataSize < (observeAs ι η .data t).dataSize := by
  obtain ⟨xs, _, he⟩ := Pred.constructorIs_observeAs h hc
  rw [he]
  exact Observation.dataSize_projectField_lt hc r

end Benitoite.Release.Refinement
