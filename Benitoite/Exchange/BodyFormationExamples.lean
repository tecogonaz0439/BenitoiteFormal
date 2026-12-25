import Benitoite.Exchange.BodyFormation

/-! # 本体の形成と従来の変換が異なる入力

`BodyFormation.formedBlock` は全域の定義であり、全ての入力で止まる。従来の変換 `Block.toSurface` は `partial def`
なので、二つの結果の一致は証明していない。二つは同じ構成子へ写すが、本体の形成は型と効果の原子が形成の原子の
一覧にあることを確かめ、一覧にない原子を持つ入力を断る。従来の変換はこれを確かめない。その入力を具体の値で示す。 -/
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

end Benitoite.Exchange.BodyFormationExamples
