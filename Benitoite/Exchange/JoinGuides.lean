import Benitoite.Exchange.BodyWalk

/-! 交換の本体の `.ite`・`.elseIf` に書かれた結合の型の案内を、検査器と同じ経路の番号で集める。
経路の番号は `CheckOpenInfer` の子の番号（`child path n`）に合わせ、
歩き方は `Exchange.BodyWalk` を `ConstantProofSteps` と共有する。 -/
namespace Benitoite.Exchange.JoinGuides

open Benitoite.Exchange

private def handler : BodyWalk.Handlers (List Nat × Ty) := {
  join := fun path join =>
    match join with
    | some ty => [(path, ty)]
    | none => [] }

def block (body : Block) : List (List Nat × Ty) :=
  BodyWalk.block handler [] body

/-- 収集した案内の経路が重複しないことを確かめる（木の走査なので常に重複しない）。 -/
def validateBlock (body : Block) : Except String Unit := do
  let entries := block body
  let keys := entries.map Prod.fst
  unless keys.eraseDups.length == keys.length do
    throw "join guide paths are not unique"

private def sampleJoinBlock : Block :=
  .last (.ite (.local 0) (.last (.local 1)) (.last (.local 2)) (some (.base "Integer")))

private def sampleAndBlock : Block :=
  .last (.and (.local 0) (.ite (.local 1) (.last (.local 2))
    (.last (.local 3)) (some (.base "Integer"))))

private def sampleElseIfBlock : Block :=
  .last (.elseIf (.local 0) (.last (.local 1))
    (.elseIf (.local 2) (.last (.local 3)) (.local 4) (some (.base "Integer")))
    (some (.base "Integer")))

private def sampleCallBlock : Block :=
  .last (.call (.funName "f" [] [] []) [] [0, 1] [
    .local 0,
    .ite (.local 1) (.last (.local 2)) (.last (.local 3)) (some (.base "Integer"))])

#guard (block sampleJoinBlock).map Prod.fst == [[0]]
#guard (block sampleAndBlock).map Prod.fst == [[0, 1]]
#guard (block sampleElseIfBlock).map Prod.fst == [[0], [0, 2]]
#guard (block sampleCallBlock).map Prod.fst == [[0, 0, 0]]
#guard (validateBlock sampleJoinBlock).isOk
#guard (validateBlock sampleAndBlock).isOk
#guard (validateBlock sampleElseIfBlock).isOk

end Benitoite.Exchange.JoinGuides
