import Benitoite.Release.Refinement.MathReadingSound
import Benitoite.Release.Refinement.ObservationDataSize

/-!
# `dataSize` の葉の観測の層の例

値の大きさの観測の層の補題（`ObservationDataSize.lean`）が読む、組込みの論理関数の観測の形（`LogicBuiltin.eval`）の例を
置く。
-/
namespace Benitoite.Release.Refinement

/-! ## 例 -/

namespace DataSizeLeafExample

/-- `[Node(2, []), Node(3, [])]`。 -/
def two : List (Option Observation) :=
  [some (.dataValue "Node" [some (.integer 2), some (.listValue [])]),
    some (.dataValue "Node" [some (.integer 3), some (.listValue [])])]

/-- `listAt(l, 1)` の値は `l` より小さい（そろえない場合と data へそろえる場合）。 -/
example : ∃ o, Observation.alignTo none (LogicBuiltin.evalListAt [some (.listValue two), some (.integer 1)]) =
    some o ∧ o.dataSize < (Observation.listValue two).dataSize :=
  ⟨_, rfl, by decide⟩

/-- 範囲の外の位置 2 では組込みの値が無く、data へそろえた既定値の大きさは 0 である。 -/
example : Observation.alignTo (some .data) (LogicBuiltin.evalListAt [some (.listValue two), some (.integer 2)]) =
    some (.dataValue "" []) := rfl

/-- `[a, b, ..rest]` の `listSlice(l, 2, len - 0)` と、`[..rest, last]` の `listSlice(l, 0, len - 1)` の値は小さい。 -/
example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 2), some (.integer 2)] =
    some (.listValue []) := rfl

example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 0), some (.integer 1)] =
    some (.listValue [two.head!]) := rfl

/-- 部分列でない `listSlice(l, 0, len)` の値は元の値と同じ大きさである（真の部分列の条件 `b - a < len` が要る）。 -/
example : LogicBuiltin.eval .listSlice [some (.listValue two), some (.integer 0), some (.integer 2)] =
    some (.listValue two) := rfl

end DataSizeLeafExample

end Benitoite.Release.Refinement
