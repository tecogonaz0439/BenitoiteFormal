import Benitoite.Release.Refinement.CertificateSyntax
import Benitoite.Release.Refinement.ValueSlotSyntax
import Benitoite.Release.Refinement.Regex
import Benitoite.Release.Refinement.ReflectLeafKind
import Benitoite.Release.Refinement.DataSizeLeafKind

/-! # 登録済みの論理補題を指定する有限データ -/
namespace Benitoite.Release.Refinement

private def slotPredicateDecidableEq (p q : Pred) : Decidable (p = q) :=
  if h : predEq p q = true then isTrue ((predEq_spec p q).mp h)
  else isFalse (fun he => h ((predEq_spec p q).mpr he))
local instance : DecidableEq Pred := slotPredicateDecidableEq

inductive BuiltinLemma where
  | closed | lengthNonnegative | measureNonnegative | booleanApart
  | compareComplement | charactersSubset | constructorApart | sameObservation
  | scalarOrder | characterCodeRange | characterCompare | floatCompareClass
  | fieldAtom (sort : «Sort») (constructors : List ConName)
  | measured
  | valueBindingRefl (sort : «Sort») (constructors : List ConName)
  | valueSlotTransfer (sort : «Sort») (constructors : List ConName) (index : Nat) (source : Pred)
  /-- 要素を並べたリストの値の長さは、要素（スロット）の数である。スロットは束縛の変数を含んでよい。 -/
  | listValueLength
  | dataEqRefl | dataEqChain | dataEqClosed
  | dataEqFieldCongr (ref : FieldRef) (constructors : List ConName)
  | dataEqConstructedField (ref : FieldRef) (constructors : List ConName)
  /-- 定数の除数による整数の商と余りの関係。第二引数が 0 でない整数の定数のときだけ開く。 -/
  | divMod
  /-- 部分リストの長さと、その要素と元のリストの要素の関係。 -/
  | listSliceLength
  | listAtSlice (sort : «Sort») (constructors : List ConName)
      (resultData : Option (DataName × ErasedTyList))
  | listSliceWhole
  /-- 正規表現の正負のパターンに同時に一致する文字列が無いことの証人。 -/
  | regexUnsat (pos neg : List String) (witness : List RegexState)
  /-- 一致する文字列の長さの界。 -/
  | regexLength (pattern : String)
  /-- 一致する文字列の文字の範囲。 -/
  | regexChars (pattern : String) (lo hi : Char)
  /-- 文字の範囲から UTF-8 のバイト数の界。 -/
  | charactersBytes (lo hi : Char)
  /-- 一致が真ならパターンは正しい。 -/
  | regexPatternOfMatch
  /-- 利用者の関数の定義を読む葉の行（`ReflectLeafKind`）。検査は定義の表と範囲を読む（`ReflectLeaf.check`）。 -/
  | reflect (row : ReflectLeafKind)
  /-- 値の大きさの葉の行（`DataSizeLeafKind`）。どの記号の意味でも成り立つ。 -/
  | dataSize (row : DataSizeLeafKind)
  deriving DecidableEq

structure PreparedLeaf where
  predicate : Pred
  lemma : BuiltinLemma
  arguments : List Term
  references : List Nat

end Benitoite.Release.Refinement
