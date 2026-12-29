import Benitoite.Release.Refinement.ReflectLeafCheck
import Benitoite.Release.Refinement.LogicScope

/-!
# 導出の中の全ての検査の範囲で、葉の行の実例が成り立つこと

導出 `Entails` の `checkedAt` は、検査の範囲 `A₀` と sort の表 `S₀` を、置換 `ν` で導出の範囲 `A` と表 `S` に結んで
（`ResultScope.Linked`・`ObservationEnv.SortPreserving`）検査済みの含意を使う。`ScopeLeaves L A S ι η` は、そのように
結ばれる全ての検査の範囲と置換で `ReflectLeavesHold` が成り立つことである。導出の帰納法は `η` を変えないので、
導出の健全性はこの前提を外で一度受ければ足りる。
-/
namespace Benitoite.Release.Refinement

/-- 導出の範囲と表に結ばれる全ての検査の範囲と置換で、葉の行の実例が成り立つ。 -/
def ScopeLeaves (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (ι : SymbolModel)
    (η : ObservationEnvModel) : Prop :=
  ∀ A₀ S₀ ν, A₀.Linked ν A → ObservationEnv.SortPreserving ν S₀ S → ReflectLeavesHold L A₀ S₀ ι ν η

/-- 定義の表が空なら、前提は成り立つ。 -/
theorem ScopeLeaves.nil (A : ResultScope) (S : List SortSlot) (ι : SymbolModel) (η : ObservationEnvModel) :
    ScopeLeaves [] A S ι η :=
  fun A₀ S₀ ν _ _ => ReflectLeavesHold.nil A₀ S₀ ι ν η

end Benitoite.Release.Refinement
