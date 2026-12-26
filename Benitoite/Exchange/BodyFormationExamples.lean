import Benitoite.Exchange.BodyFormation

/-! # 本体の形成と従来の変換が異なる入力

`BodyFormation.formedBlock` は全域の定義であり、呼ぶパターンの変換 `Pattern.toSurface` も全域なので、全ての入力で
止まる。従来の変換 `Block.toSurface` は `partial def` なので、二つの結果の一致は証明していない。二つは同じ構成子へ
写すが、本体の形成は型と効果の原子が形成の原子の一覧にあることを確かめ、一覧にない原子を持つ入力を断る。従来の
変換はこれを確かめない。その入力を具体の値で示す。

形成は全域なので、具体の本体の形成の結果をカーネルの評価で定理として示せる。ガードのある腕とない腕を持つ照合の
本体を例にする。 -/
namespace Benitoite.Exchange.BodyFormationExamples
open BodyFormation

private def builtins : Benitoite.Release.Refinement.Builtins where
  sig := fun _ => none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => False
  refGet := "get"
  refSet := "set"

/-- 原子の一覧 `atoms` と空の組み込みの表の形成の文脈。 -/
private def context (atoms : List Benitoite.Release.Refinement.Atom) : Context :=
  ⟨{ atoms := atoms, ctors := fun _ => [] }, builtins, fun _ _ h => by cases h⟩

private def io : Benitoite.Release.Refinement.Atom := .name "IO" (.fixed .top)

/-- 潜在効果 `IO` を持つラムダ `function() -> Unit with IO { () }` を値とする本体。 -/
private def ioLambda : Block :=
  .last (.lam [] [] (.base "Unit") [.name "IO" (.fixed .top)] (.last .unit))

private def formed (atoms : List Benitoite.Release.Refinement.Atom) (b : Block) : Bool :=
  (formedBlock (context atoms) {} b).toBool

private def converted (b : Block) : Bool := (b.toSurface {}).toBool

-- 原子 `IO` が一覧にあれば、本体の形成も従来の変換も成功する。
#guard formed [io] ioLambda && converted ioLambda

-- 原子 `IO` が一覧になければ、本体の形成は断り、従来の変換は成功する。
#guard !formed [] ioLambda && converted ioLambda
#guard match formedBlock (context []) {} ioLambda with
  | .error e => e == "effect atom is not in the formation atom list"
  | .ok _ => false

/-- `match true { x if x => (); _ => () }`。一つ目の腕はパターンの束縛をガードに使い、二つ目の腕はガードを持たない。 -/
private def guarded : Block :=
  .last (.matchE (.base "Unit") (.literal (.boolean true))
    [.mk [{pat := .var, slots := [0]}] (some (.local 0)) (.last .unit),
     .mk [{pat := .wild, slots := []}] none (.last .unit)])

/-- ガードのある腕とない腕を持つ照合の本体は、原子の空の一覧の下で形成に成功する。 -/
theorem guarded_formed : formed [] guarded = true := by
  decide +kernel

end Benitoite.Exchange.BodyFormationExamples
