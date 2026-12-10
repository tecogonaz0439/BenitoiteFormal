import Benitoite.Release.Refinement.RangeScopeCapture
import Benitoite.Release.Refinement.RangeState

/-! # 実行時の範囲閉性の構築と部分構造

コードの形成から得た条件を、捕捉と状態の構築に渡すための補題である。
-/
namespace Benitoite.Release.Refinement
noncomputable section

theorem Val.RangesScopedList.mem {nr : Nat} {vs : List Val} (h : Val.RangesScopedList nr vs)
    {v : Val} (hv : v ∈ vs) : v.RangesScoped nr := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 hv

theorem Val.rangesScopedList_iff {nr : Nat} {vs : List Val} :
    Val.RangesScopedList nr vs ↔ ∀ v ∈ vs, v.RangesScoped nr := by
  constructor
  · intro h v hv; exact h.mem hv
  · intro h
    induction vs with
    | nil => trivial
    | cons v vs ih => exact ⟨h v List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

theorem Val.RangesScopedList.append {nr : Nat} {vs ws : List Val}
    (h : Val.RangesScopedList nr vs) (hw : Val.RangesScopedList nr ws) :
    Val.RangesScopedList nr (vs ++ ws) := by
  apply Val.rangesScopedList_iff.mpr
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h.mem hv
  · exact hw.mem hv

theorem Capture.rangesClosed_empty_scope : Capture.empty.RangesClosed := True.intro

theorem Capture.RangesClosed.extend_scope {cap : Capture} (h : cap.RangesClosed) {v : Val}
    (hv : v.RangesScoped 0) : (cap.extend v).RangesClosed := by
  cases cap with
  | mk vs => exact ⟨hv, h⟩

theorem Capture.RangesClosed.extendMany_scope {cap : Capture} (h : cap.RangesClosed) {vs : List Val}
    (hv : Val.RangesScopedList 0 vs) : (cap.extendMany vs).RangesClosed := by
  induction vs generalizing cap with
  | nil => exact h
  | cons v vs ih => exact ih (h.extend_scope hv.1) hv.2

theorem Closure.RangesClosed.capture {q : Closure} (h : q.RangesClosed) :
    q.capture.RangesClosed := by
  cases q with
  | mk cap body => exact h.1

theorem Closure.RangesClosed.code {q : Closure} (h : q.RangesClosed) :
    q.code.RangesScoped 0 := by
  cases q with
  | mk cap body => exact h.2

theorem Closure.pure_rangesClosed {m : Comp} (h : m.RangesScoped 0) :
    (Closure.pure m).RangesClosed := ⟨Capture.rangesClosed_empty_scope, h⟩

theorem Closure.RangesClosed.apply_scope {q : Closure} (h : q.RangesClosed) {vs : List Val}
    (hv : Val.RangesScopedList 0 vs) : (q.apply vs).RangesClosed := by
  cases q with
  | mk cap m => exact ⟨h.1.extendMany_scope hv, h.2⟩

theorem Arm.RangesScopedList.member {nr : Nat} {arms : List Arm} (h : Arm.RangesScopedList nr arms)
    {arm : Arm} (hm : arm ∈ arms) : Arm.RangesScopedList nr [arm] := by
  induction arms with
  | nil => cases hm
  | cons a arms ih =>
    cases a with
    | mk alts guard body =>
      cases guard <;> rcases List.mem_cons.mp hm with heq | htail
      · subst arm; exact ⟨h.1,h.2.1,True.intro⟩
      · exact ih h.2.2 htail
      · subst arm; exact ⟨h.1,h.2.1,True.intro⟩
      · exact ih h.2.2 htail

theorem Arm.RangesScopedList.lookup {nr : Nat} {arms : List Arm} (h : Arm.RangesScopedList nr arms)
    {i : Nat} {arm : Arm} (hi : arms[i]? = some arm) : Arm.RangesScopedList nr [arm] :=
  h.member (List.mem_of_getElem? hi)

/-- 呼出しの注釈にある型引数の範囲閉性は、実行用の辞書値の形成から得る。 -/
theorem Val.RangesScoped.dict_types {i ts vs} (h : (Val.dict i ts vs).RangesScoped 0) :
    ∀ a ∈ ts, a.RangesScoped 0 := h.1

/-- raise の結果注釈の閉性を、計算の範囲閉性から取り出す。 -/
theorem Comp.RangesScoped.raise_result {T E ws}
    (h : (Comp.app (.raise T E) ws).RangesScoped 0) : T.RangesScoped 0 := h.1.1

/-- メソッドの辞書に保存された実装の型引数の閉性。 -/
theorem Comp.RangesScoped.method_dict_types {i us vs xs m ts es ws rs}
    (h : (Comp.meth (.dict i us vs xs) m ts es ws rs).RangesScoped 0) :
    ∀ a ∈ us, a.RangesScoped 0 := h.1.1

end
end Benitoite.Release.Refinement
