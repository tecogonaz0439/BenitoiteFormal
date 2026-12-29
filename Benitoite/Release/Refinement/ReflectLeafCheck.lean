import Benitoite.Release.Refinement.BuiltinSchema
import Benitoite.Release.Refinement.ValueSlotSound
import Benitoite.Release.Refinement.LogicDefs

/-!
# 利用者の関数の定義を読む葉の行と、その実例が成り立つという前提

利用者の関数の定義を読む葉の行 `ReflectLeafKind`、その検査 `ReflectLeaf.check`、核の健全性が受ける前提
`ReflectLeavesHold` を置く。`ReflectLeavesHold L A S ι ν η` は、検査に通った行の葉の実例について、仮定の置換の像が
真なら葉の述語の置換の像も真であることである。核の健全性の定理（`PreparedLeaf.raw_sound_at` から
`CertificateKernel.check_sound` まで）はこの前提を一つ受けて渡す。前提の中身は、記号の意味と定義の表の意味を読む
上の層で示す。

今の検査はどの行も受けない（常に `false`）。行の検査を足すまでは、前提はどの表でも成り立つ
（`ReflectLeavesHold.noRows`）。証明書の葉は、まだこの行を指さない。
-/
namespace Benitoite.Release.Refinement

/-- 利用者の関数の定義を読む葉の行。`unfold f clause` は関数 `f` の節 `clause` の定義の式、`appResult f typeArgs` は
範囲の関数の適用の結果の篩、`appResultRec f typeArgs` は本体の検査の範囲で measure の小さい引数での同じ成分の関数の
結果の篩、`appCongr f typeArgs` は等しい引数の適用の値が等しいことである。`typeArgs` は型引数の篩を消した型の列である。 -/
inductive ReflectLeafKind where
  | unfold (f : FunName) (clause : Nat)
  | appResult (f : FunName) (typeArgs : List ErasedTy)
  | appResultRec (f : FunName) (typeArgs : List ErasedTy)
  | appCongr (f : FunName) (typeArgs : List ErasedTy)

/-- 葉の行の検査。今はどの行も受けない。 -/
def ReflectLeaf.check (_L : LogicDefs) (_A : ResultScope) (_S : List SortSlot) (_Φ : List Pred)
    (_k : ReflectLeafKind) (_l : PreparedLeaf) : Bool :=
  false

/-- 核の健全性が受ける前提: 検査に通った行の葉の実例は、仮定の置換の像が真なら、葉の述語の置換の像も真である。 -/
def ReflectLeavesHold (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (ι : SymbolModel)
    (ν : ObservationEnv) (η : ObservationEnvModel) : Prop :=
  ∀ Φ k l, ReflectLeaf.check L A S Φ k l = true → (∀ p ∈ Φ, (predBind ν p).interpret ι η = true) →
    (predBind ν l.predicate).interpret ι η = true

/-- 定義の表が空なら、前提は成り立つ。 -/
theorem ReflectLeavesHold.nil (A : ResultScope) (S : List SortSlot) (ι : SymbolModel) (ν : ObservationEnv)
    (η : ObservationEnvModel) : ReflectLeavesHold [] A S ι ν η := by
  intro _ _ _ h
  simp [ReflectLeaf.check] at h

/-- 行の検査を足すまでは、前提はどの表でも成り立つ（行の検査を足すときに外す）。 -/
theorem ReflectLeavesHold.noRows (L : LogicDefs) (A : ResultScope) (S : List SortSlot) (ι : SymbolModel)
    (ν : ObservationEnv) (η : ObservationEnvModel) : ReflectLeavesHold L A S ι ν η := by
  intro _ _ _ h
  simp [ReflectLeaf.check] at h

end Benitoite.Release.Refinement
