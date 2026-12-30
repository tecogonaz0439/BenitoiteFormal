import Benitoite.Release.Refinement.Types
import Benitoite.Release.Refinement.LogicSymbol

/-! # 利用者の関数の定義を読む葉の行

葉の行の型 `ReflectLeafKind` を置く。検査（`ReflectLeaf.check`）と、核の健全性が受ける前提は `ReflectLeafCheck.lean`
に置く。 -/
namespace Benitoite.Release.Refinement

/-- 利用者の関数の定義を読む葉の行。`unfold f clause` は関数 `f` の節 `clause` の定義の式、`appResult f typeArgs` は
範囲の関数の適用の結果の篩、`appResultRec f typeArgs` は本体の検査の範囲で measure の小さい引数での同じ成分の関数の
結果の篩、`appCongr f typeArgs` は等しい引数の適用の値が等しいことである。`typeArgs` は型引数の篩を消した型の列である。 -/
inductive ReflectLeafKind where
  | unfold (f : FunName) (clause : Nat)
  | appResult (f : FunName) (typeArgs : List ErasedTy)
  | appResultRec (f : FunName) (typeArgs : List ErasedTy)
  | appCongr (f : FunName) (typeArgs : List ErasedTy)

end Benitoite.Release.Refinement
