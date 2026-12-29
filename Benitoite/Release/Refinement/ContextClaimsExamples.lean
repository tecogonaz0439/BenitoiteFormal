import Benitoite.Release.Refinement.ContextClaims
import Benitoite.Release.Refinement.Surface.TypeSubstSafeSorts

/-! # 文脈の型の主張の列と範囲の写しの例

範囲の写し（`shiftV`・`extend`・`bind`・`substTypeAt`）が計算でき、文脈の主張の列が値の無い位置を飛ばすことを
確かめる。 -/
namespace Benitoite.Release.Refinement
namespace ContextClaimsExamples

/-- 自己を束縛し、値を置換で写し、型の代入を当てた範囲。 -/
def sample : ResultScope :=
  ((ResultScope.extend ResultScope.empty (.list (.base .integer))).bind (fun i => some (.var (i+3)))).substTypeAt 0 []

#guard sample.typed.length == 1
#guard (sample.typed.map (fun p => p.1.noApp)) == [true]
#guard ((ResultScope.extend ⟨["f"], some (["g"], .var 0), []⟩ (.base .integer)).recursion.map (·.1)) == some ["g"]
#guard List.zipWith termEq ((Ctx.claims [some (.base .integer), none, some (.base .boolean)]).map Prod.fst)
  [.var 0, .var 2] == [true, true]
#guard (Ctx.claims [none, none]).length == 0

end ContextClaimsExamples
end Benitoite.Release.Refinement
