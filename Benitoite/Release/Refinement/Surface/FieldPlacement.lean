import Benitoite.Release.Refinement.Surface.Basic

/-! ソース順の値を宣言の位置へ並べる構文上の性質。値の型付けには依存しない。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 位置が一意なら、検索は同じソース位置の値を返す。値の型には依存しない。 -/
theorem fieldAt_getElem {α : Type} {positions : List Nat} {vs : List α} {k : Nat}
    (hn : positions.Nodup) (hl : vs.length = positions.length) (hk : k < positions.length) :
    fieldAt positions[k] positions vs = some (vs[k]'(by omega)) := by
  induction positions generalizing vs k with
  | nil => simp at hk
  | cons j js ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
          cases k with
          | zero => simp [fieldAt]
          | succ k =>
              have hk' : k < js.length := by simpa using hk
              have he : js[k] ≠ j := by
                intro he
                exact hj (he ▸ List.getElem_mem hk')
              simpa only [List.getElem_cons_succ, fieldAt, ite_eq_right he] using
                ih hn (by simpa using hl) hk'

/-- 宣言位置への並べ替えは、元のソース位置の値そのものを保持する。 -/
theorem recordFields_getElem {α : Type} {n : Nat} {positions : List Nat} {vs : List α}
    (fallback : α) (hp : positions.Perm (List.range n)) (hl : vs.length = positions.length)
    {k : Nat} (hk : k < positions.length) :
    (recordFields n positions vs fallback)[positions[k]]? = some (vs[k]'(by omega)) := by
  have hi : positions[k] < n := List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hk))
  have hf := fieldAt_getElem (hp.nodup_iff.mpr List.nodup_range) hl hk
  simp [recordFields, hi, hf]


/-- 位置の列に無い欄の検索は none（書かなかった欄）。 -/
theorem fieldAt_eq_none_of_not_mem {α : Type} {i : Nat} :
    {positions : List Nat} → {vs : List α} → i ∉ positions → fieldAt i positions vs = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | j :: js, v :: vs, h => by
      have hj : i ≠ j := fun e => h (e ▸ List.mem_cons_self ..)
      have hjs : i ∉ js := fun hm => h (List.mem_cons_of_mem _ hm)
      simp only [fieldAt, hj, ite_false]
      exact fieldAt_eq_none_of_not_mem hjs

/-- 宣言の順への並べ替え（一部の欄の指定）: 位置が重複せず、値と同じ数で、どの位置も欄の数より小さければ、書いた位置の
欄には同じソース位置の値が置かれる。全ての欄の並べ替え（`Perm`）は求めない。 -/
theorem recordFields_getElem_written {α : Type} {n : Nat} {positions : List Nat} {vs : List α}
    (fallback : α) (hn : positions.Nodup) (hl : vs.length = positions.length) (hr : ∀ i ∈ positions, i < n)
    {k : Nat} (hk : k < positions.length) :
    (recordFields n positions vs fallback)[positions[k]]? = some (vs[k]'(by omega)) := by
  have hi : positions[k] < n := hr _ (List.getElem_mem hk)
  have hf := fieldAt_getElem hn hl hk
  simp [recordFields, hi, hf]

/-- 書かなかった欄（範囲の中で位置の列に無い欄）には fallback が置かれる。 -/
theorem recordFields_getElem_unwritten {α : Type} {n : Nat} {positions : List Nat} {vs : List α}
    (fallback : α) {i : Nat} (hi : i < n) (hm : i ∉ positions) :
    (recordFields n positions vs fallback)[i]? = some fallback := by
  simp [recordFields, hi, fieldAt_eq_none_of_not_mem hm]

/-- 宣言の順に並べた列の長さは欄の数。 -/
theorem recordFields_length {α : Type} (n : Nat) (positions : List Nat) (vs : List α) (fallback : α) :
    (recordFields n positions vs fallback).length = n := by
  simp [recordFields]

/-- ソースのパターンの列の核への写しは、要素ごとの写し。 -/
theorem Pattern.toCoreList_eq_map : (ps : List Pattern) → Pattern.toCoreList ps = ps.map Pattern.toCore
  | [] => by simp [Pattern.toCoreList]
  | p :: ps => by simp [Pattern.toCoreList, Pattern.toCoreList_eq_map ps]

/-- record のパターンの核への写し: 宣言の順の構成子のパターンで、書かなかった欄は `_`。 -/
theorem Pattern.toCore_record (c : ConName) (n : Nat) (positions : List Nat) (ps : List Pattern) :
    (Pattern.record c n positions ps).toCore =
      .con c (recordFields n positions (ps.map Pattern.toCore) .wild) := by
  simp [Pattern.toCore, Pattern.toCoreList_eq_map]

/-- record のパターンの欄の対応（書いた欄）: 位置の条件 `RecordPatPositionsOk` の下で、書いた位置の欄の核のパターンは、
対応する子の核のパターンである。 -/
theorem RecordPatPositionsOk.toCore_written {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : RecordPatPositionsOk n positions ps.length) {k : Nat} (hk : k < positions.length) :
    (recordFields n positions (ps.map Pattern.toCore) .wild)[positions[k]]? = ps[k]?.map Pattern.toCore := by
  obtain ⟨hl, _, hn, hr⟩ := h
  have hl' : (ps.map Pattern.toCore).length = positions.length := by simp [hl]
  rw [recordFields_getElem_written Pat.wild hn hl' hr hk]
  have hk' : k < ps.length := by omega
  simp [List.getElem?_eq_getElem hk']

/-- record のパターンの欄の対応（書かなかった欄）: 範囲の中で位置の列に無い欄の核のパターンは `_` で、束縛を作らない
（`.wild` の束縛の型の列は空。`CheckPatterns.patTy_wild`）。 -/
theorem RecordPatPositionsOk.toCore_unwritten {n : Nat} {positions : List Nat} {ps : List Pattern}
    {i : Nat} (hi : i < n) (hm : i ∉ positions) :
    (recordFields n positions (ps.map Pattern.toCore) .wild)[i]? = some .wild :=
  recordFields_getElem_unwritten Pat.wild hi hm

end Benitoite.Release.Refinement.Surface
