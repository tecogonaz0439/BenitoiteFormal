import Benitoite.Release.Refinement.MathReadingScopeHolds
import Benitoite.Release.Refinement.MathReadingShiftV

/-!
# 結果の篩の範囲の型の主張の成り立ちと、葉の行の前提を与える仮定

範囲 `ResultScope` の型の主張 `typed` の成り立ち（`ClaimsHoldAt`）と、その範囲の移しの補題を置く。主張の成り立ちは
環境に依り、範囲の関数の結果の篩の成り立ち（`ScopeHoldsAt`）とは別の述語にする。

導出の健全性 `Entails.sound` は葉の行の前提 `ScopeLeaves` を受ける。帰納法で範囲を広げる部分型の健全性は、範囲の
成り立ち・主張の成り立ち・sort の表に合う環境からその前提を与える仮定（`ScopeLeavesFrom`）を受ける。定義の表が空なら、
この仮定は成り立つ（`ScopeLeavesFrom.nil`）。
-/
namespace Benitoite.Release.Refinement

/-- 記号の意味 `ι` と環境 `η` での範囲 `A` の型の主張の成り立ち: 主張 `(t, a)` の項 `t` の値は、型 `a` の数学の意味を
満たす。 -/
def ClaimsHoldAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) (A : ResultScope) :
    Prop :=
  ∀ t a, (t, a) ∈ A.typed → MathMeaning cons ι η a (t.interpret ι η)

/-- 型の主張の無い範囲では、主張は成り立つ。 -/
theorem ClaimsHoldAt.of_typed_nil {cons ι η} {A : ResultScope} (h : A.typed = []) : ClaimsHoldAt cons ι η A := by
  intro t a hm
  rw [h] at hm
  cases hm

/-- 空の範囲の主張は成り立つ。 -/
theorem ClaimsHoldAt.empty (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel) :
    ClaimsHoldAt cons ι η .empty :=
  ClaimsHoldAt.of_typed_nil rfl

/-- 自己の変数を束縛した下では、範囲を一つずらしても主張は成り立つ。 -/
theorem ClaimsHoldAt.shift {cons ι η A} (o : Option Observation) (h : ClaimsHoldAt cons ι η A) :
    ClaimsHoldAt cons ι (η.withSelf o) (A.shiftV 1 0) := by
  intro t' a' hm
  obtain ⟨⟨t, a⟩, hmem, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [Term.interpret_shift_withSelf]
  exact (h t a hmem).shift_withSelf o

/-- 自己の変数に型 `a` の意味を満たす観測を置いた環境では、型 `a` の自己の主張を足した範囲の主張は成り立つ。 -/
theorem ClaimsHoldAt.extend {cons ι η A a o} (h : ClaimsHoldAt cons ι η A) (ho : MathMeaning cons ι η a o) :
    ClaimsHoldAt cons ι (η.withSelf o) (A.extend a) := by
  intro t' a' hm
  rw [ResultScope.extend_typed] at hm
  rcases List.mem_cons.mp hm with he | hm
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hv : (Term.var 0).interpret ι (η.withSelf o) = o := by
      simp [Term.interpret, ObservationEnvModel.withSelf]
    rw [hv]
    exact ho.shift_withSelf o
  · exact h.shift o t' a' hm

/-- 葉の行の前提を、範囲の成り立ち・主張の成り立ち・sort の表に合う環境から与える仮定。 -/
def ScopeLeavesFrom (cons : ConName → Option ConDecl) (L : LogicDefs) (ι : SymbolModel) : Prop :=
  ∀ (A : ResultScope) (S : List SortSlot) (η : ObservationEnvModel), η.WellSorted ι S →
    ScopeHoldsAt cons L ι η A → ClaimsHoldAt cons ι η A → ScopeLeaves L A S ι η

/-- 定義の表が空なら、仮定は成り立つ。 -/
theorem ScopeLeavesFrom.nil (cons : ConName → Option ConDecl) (ι : SymbolModel) : ScopeLeavesFrom cons [] ι :=
  fun A S η _ _ _ => ScopeLeaves.nil A S ι η

end Benitoite.Release.Refinement
