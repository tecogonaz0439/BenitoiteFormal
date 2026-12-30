import Benitoite.Release.Refinement.Types
import Benitoite.Release.Refinement.LogicSymbol

/-! # 値の大きさの葉の行

data の構造の再帰の measure（値の大きさ `dataSize`）が減ることを述べる葉の行の型 `DataSizeLeafKind` を置く。検査と
健全性は `DataSizeLeaf.lean` に置く。 -/
namespace Benitoite.Release.Refinement

/-- 値の大きさの葉の行。`nonnegative s` は値の大きさが負でないこと、`field ref c` は構成子 `c` の値の欄の射影の大きさが
元の値より小さいこと、`listAt s resultData` は範囲の中の位置のリストの要素の大きさがリストより小さいこと、`listSlice` は
真の部分列の大きさがリストより小さいことである。 -/
inductive DataSizeLeafKind where
  | nonnegative (sort : «Sort»)
  | field (ref : FieldRef) (constructor : ConName)
  | listAt (sort : «Sort») (resultData : Option (DataName × ErasedTyList))
  | listSlice
  deriving DecidableEq

end Benitoite.Release.Refinement
