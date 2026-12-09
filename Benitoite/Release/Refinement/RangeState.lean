import Benitoite.Release.Refinement.RangeScope
import Benitoite.Release.Refinement.RuntimeSyntax

/-! # 実行状態の範囲閉性

型付けとは別に、閉包・継続・ストアに保存された全ての実行用の値を検査する。
-/
namespace Benitoite.Release.Refinement

/-- 継続の枠に保存したコードと値の範囲閉性。 -/
def Frame.RangesClosed : Frame → Prop
  | .letF q => q.RangesClosed
  | .release v => v.RangesScoped 0
  | .handleF cap cs => cap.RangesClosed ∧ Clause.RangesScopedList 0 cs
  | .guardF v cap arms _ body => v.RangesScoped 0 ∧ cap.RangesClosed ∧
      Arm.RangesScopedList 0 arms ∧ body.RangesClosed
  | .mark | .update _ | .drop _ => True

/-- 継続の全ての枠の範囲閉性。 -/
def Cont.RangesClosed (k : Cont) : Prop := ∀ f ∈ k, f.RangesClosed

/-- セルに保存された値・コード・継続の範囲閉性。 -/
def Cell.RangesClosed : Cell → Prop
  | .builder (.list vs) => Val.RangesScopedList 0 vs
  | .val v | .done v => v.RangesScoped 0
  | .thunk q => q.RangesClosed
  | .cont k => k.RangesClosed
  | .builder _ | .used => True

/-- ストアの全てのセルの範囲閉性。 -/
def Store.RangesClosed (μ : Store) : Prop := ∀ l c, μ l = some c → c.RangesClosed

/-- 実行用のコード・値・継続・ストアの範囲閉性。 -/
def State.RangesClosed : State → Prop
  | .run q k μ => q.RangesClosed ∧ k.RangesClosed ∧ μ.RangesClosed
  | .matchRun v cap arms _ k μ => v.RangesScoped 0 ∧ cap.RangesClosed ∧
      Arm.RangesScopedList 0 arms ∧ k.RangesClosed ∧ μ.RangesClosed
  | .error _ k μ | .exit _ _ k μ => k.RangesClosed ∧ μ.RangesClosed

theorem Cont.rangesClosed_nil : Cont.RangesClosed [] := by intro f hf; cases hf

theorem Cont.RangesClosed.cons {k : Cont} (h : k.RangesClosed) {f : Frame}
    (hf : f.RangesClosed) : Cont.RangesClosed (f :: k) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact h g hg

theorem Cont.RangesClosed.tail {f : Frame} {k : Cont} (h : Cont.RangesClosed (f :: k)) :
    k.RangesClosed := fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem Cont.RangesClosed.head {f : Frame} {k : Cont} (h : Cont.RangesClosed (f :: k)) :
    f.RangesClosed := h f List.mem_cons_self

theorem Cont.RangesClosed.append {k l : Cont} (h : k.RangesClosed) (hl : l.RangesClosed) :
    Cont.RangesClosed (k ++ l) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf
  · exact hl f hf

theorem Store.rangesClosed_empty : Store.empty.RangesClosed := by intro l c hc; cases hc

theorem Store.RangesClosed.set {μ : Store} (h : μ.RangesClosed) (l : Nat) {c : Cell}
    (hc : c.RangesClosed) : (μ.set l c).RangesClosed := by
  intro j d hd
  unfold Store.set at hd
  split at hd
  · cases hd; exact hc
  · exact h j d hd

end Benitoite.Release.Refinement
