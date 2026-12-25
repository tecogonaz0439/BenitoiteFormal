import Benitoite.Release.Refinement.MathReadingSound

/-!
# `dataSize` の葉の観測の層

停止の義務の設計の葉（`dataSizeField`・`dataSizeListAt`・`dataSizeListSlice`）を、組込みの論理関数の観測の形
（`LogicBuiltin.eval`）と、述語 `constructorIs` の読みから示す。

- `dataSizeListAt`: 範囲の中の位置（`0 ≤ i < List.length(l)`）の `listAt(l, i)` の値の大きさは、`l` の値より小さい
  （`Observation.dataSize_listAt_lt`）。要素が整形式でない範囲の対象で値を持たないときや、結果の sort へそろえて
  既定値に落ちるときも、既定値の大きさは 0 で、空でないリストの値の大きさは 1 以上なので小さい。
- `dataSizeListSlice`: 真の部分列の `listSlice(l, a, b)`（`0 ≤ a ≤ b ≤ List.length(l)` かつ `b - a < List.length(l)`）の
  値の大きさは、`l` の値より小さい（`Observation.dataSize_listSlice_lt`）。リストのパターンが出す
  `listSlice(s, n, len - m)`（`len + 0` を含む）はこの形である。
- `dataSizeField`: 構成子の名前が空でない `constructorIs(t, c)` が真なら、`t` の data の見方は既定値でない
  （`Pred.constructorIs_observeAs`）。欄の射影の値の大きさは元の値より小さい（`Observation.dataSize_projectField_lt`
  につなぐ `Pred.constructorIs_projectField_lt`）。
-/
namespace Benitoite.Release.Refinement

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

/-- 設計の葉 `dataSizeListAt`: 範囲の中の位置の `listAt(l, i)` の値を、どの見方へそろえても（そろえずに渡しても）、
その大きさは `l` の値より小さい。組込みの値が無い（整形式でない範囲の対象）ときにそろえた既定値も含む。 -/
theorem Observation.dataSize_listAt_lt {xs : List (Option Observation)} {i : Int} (h0 : 0 ≤ i)
    (hi : i < (xs.length : Int)) (v : Option «Sort») {o : Observation}
    (h : Observation.alignTo v (LogicBuiltin.eval .listAt [some (.listValue xs), some (.integer i)]) = some o) :
    o.dataSize < (Observation.listValue xs).dataSize := by
  have hne : xs ≠ [] := by
    intro he; subst he; simp at hi; omega
  have hpos := Observation.dataSize_list_pos hne
  have helem : ∀ o', LogicBuiltin.eval .listAt [some (.listValue xs), some (.integer i)] = some o' →
      o'.dataSize < (Observation.listValue xs).dataSize := by
    intro o' he
    simp only [LogicBuiltin.eval, h0, hi, and_self, ↓reduceIte] at he
    have hj := Observation.filterTarget_eq_some he
    cases hx : xs[i.toNat]? with
    | none => rw [hx] at hj; cases hj
    | some x =>
      rw [hx] at hj
      simp only [Option.join_some] at hj
      subst hj
      exact Observation.dataSize_elem_lt hx
  cases v with
  | none =>
    simp only [Observation.alignTo] at h
    exact helem o h
  | some s =>
    cases he : LogicBuiltin.eval .listAt [some (.listValue xs), some (.integer i)] with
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

/-! ## 例 -/

namespace DataSizeLeafExample

/-- `[Node(2, []), Node(3, [])]`。 -/
def two : List (Option Observation) :=
  [some (.dataValue "Node" [some (.integer 2), some (.listValue [])]),
    some (.dataValue "Node" [some (.integer 3), some (.listValue [])])]

/-- `listAt(l, 1)` の値は `l` より小さい（そろえない場合と data へそろえる場合）。 -/
example : ∃ o, Observation.alignTo none (LogicBuiltin.eval .listAt [some (.listValue two), some (.integer 1)]) =
    some o ∧ o.dataSize < (Observation.listValue two).dataSize :=
  ⟨_, rfl, by decide⟩

/-- 範囲の外の位置 2 では組込みの値が無く、data へそろえた既定値の大きさは 0 である。 -/
example : Observation.alignTo (some .data) (LogicBuiltin.eval .listAt [some (.listValue two), some (.integer 2)]) =
    some (.dataValue "" []) := rfl

/-- `[a, b, ..rest]` の `listSlice(l, 2, len - 0)` と、`[..rest, last]` の `listSlice(l, 0, len - 1)` の値は小さい。 -/
example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 2), some (.integer 2)] =
    some (.listValue []) := rfl

example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 0), some (.integer 1)] =
    some (.listValue [two.head!]) := rfl

/-- 部分列でない `listSlice(l, 0, len)` の値は元の値と同じ大きさである（真の部分列の条件 `b - a < len` が要る）。 -/
example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 0), some (.integer 2)] =
    some (.listValue two) := rfl

end DataSizeLeafExample

end Benitoite.Release.Refinement
