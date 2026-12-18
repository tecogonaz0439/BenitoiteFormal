import Benitoite.Exchange.Syntax
import Benitoite.Exchange.BodyWalk
import Std.Data.HashMap

/-! # 定数の展開位置と宣言元の上限

検査器と推論器の子の番号を用いる。名前を展開した位置に宣言元の上限を置き、
初期値の中の参照は子 0 以下で別の宣言として扱う。表層の式は変更しない。
-/
namespace Benitoite.Exchange.ConstantProofSteps

abbrev Occurrences := List (List Nat × Option Nat)

private def firstIndex {α β : Type} [BEq α] [Hashable α] (rows : List (α × β)) :
    Std.HashMap α β :=
  rows.foldr (fun row index => index.insert row.1 row.2) ∅

private abbrev Constants := Std.HashMap String ConstantEntry

private def blockWith (constants : Constants) (path : List Nat) (body : Block) : Occurrences :=
  let handler : BodyWalk.Handlers (List Nat × Option Nat) := {
    constant := fun path name =>
      match constants[name]? with
      | none => []
      | some c => [(path, c.effectiveProofSteps)]
    constantBody := fun name => constants[name]?.map (·.body) }
  BodyWalk.block handler path body

/-- 展開が循環・欠落なしと確認された後で、検査器と同じ一覧から本体の開始位置を選ぶ。 -/
def collect (input : Input) (bodyKey : String → Except String String)
    (defs impls methods : List String) : Except String Occurrences := do
  if input.constants.isEmpty then return []
  for c in input.constants do
    if let some n := c.effectiveProofSteps then
      unless 0 < n && n ≤ 18446744073709551615 do
        throw s!"effective proof step limit must be in 1..u64::MAX: {c.name}"
  let constants := firstIndex (input.constants.map fun c => (c.name, c))
  let defIndices := firstIndex defs.zipIdx
  let implIndices := firstIndex impls.zipIdx
  let methodIndices := firstIndex methods.zipIdx
  let entries : List Occurrences ← input.definitions.mapM fun row => do
    let .inScope source _ := row.scope | return []
    let path ← match source.implementation, source.method with
      | none, none => do
        let key ← bodyKey row.name
        pure (defIndices[key]?.map fun n => [0, n, 1])
      | some i, some m => pure (do
        let n ← implIndices[i]?
        let j ← methodIndices[m]?
        some [1, n, 1, j])
      | _, _ => pure none
    return (path.map (fun p => blockWith constants p source.body)).getD []
  return entries.flatten

/-- 篩付きの and の右辺を再推論する位置 26 は、再検査では通常の右辺の位置 1 になる。
本体の番号にはこの変換を適用しない。 -/
def lookup (rows : Occurrences) : List Nat → Option (Option Nat) :=
  if rows.isEmpty then fun _ => none
  else
    let index := firstIndex rows
    fun path =>
      match index[path]? with
      | some steps => some steps
      | none =>
        let actual := BodyWalk.normalizePath path
        if actual == path then none else index[actual]?

end Benitoite.Exchange.ConstantProofSteps
