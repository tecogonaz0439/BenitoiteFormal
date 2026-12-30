import Benitoite.Release.Refinement.Surface.ReflectFragment
import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.LogicReflectRowCheck

/-!
# 具体化した行の結果の表

型変数の位置の条件の計算できる判定と、定義の表の行の表と具体化は `LogicReflectRowCheck.lean` に置く。ここでは、
具体化した結果の表の形を示す。
-/

namespace Benitoite.Release.Refinement

/-- 具体化した結果の表は、具体化した結果の位置と具体化した引数の表である。 -/
theorem LogicDef.instResultTable_eq (c : Nat) (ts : List ErasedTy) (r : LogicDef) :
    r.instResultTable c ts = (r.ret.reflectSlot).substTypeAt c ts :: r.instArgTable c ts := rfl

end Benitoite.Release.Refinement
