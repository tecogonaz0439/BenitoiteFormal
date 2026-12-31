import Benitoite.Release.Refinement.Surface.Rules

/-! # 表層の型付けの規則の例

表層の型付けの判断が `Surface.Typing` で固定した判断の型と一致することを確かめる例。
-/

namespace Benitoite.Release.Refinement.Surface

/-! `Surface.Typing` で固定した判断の型と一致する。 -/
example : ExprJudgment := HasTypeQ
example : ExprsJudgment := HasTypesQ
example : EachJudgment := HasEachQ
/-- 穴を持つ引数の判断は、固定の式の型の列を持つ。穴の型は式の構文に付いている。 -/
example : HoleArgsJudgment := HasFixedQ
example : DictJudgment := DictEv.HasType
example : ArmsJudgment := HasArmsQ
example : ClausesJudgment := HasClausesQ
example : BlockJudgment := HasBlockQ

end Benitoite.Release.Refinement.Surface
