import Benitoite.Release.Refinement.Surface.ReflectTypedOperators

/-! # 本体の写しの言明が読む検査器の組の、事実の組の束

本体の写しの言明（`Expr.ReflectTypedAtFor` など）は、検査器の組 `ReflectChecker` についての規則ごとの分解の事実を、
機能ごとの小さな組で受け取る。核の組（`ReflectChecker.CoreSpec`。案内の層、括弧、式のブロック、ブロックの最後の式）、
制御の組（`ReflectChecker.ControlSpec`。末尾の `return`、定数の式、否定、条件分岐）、ブロックの組
（`ReflectChecker.BlockSpec`。空のブロック、束縛、値を捨てる文、束縛と値を捨てる最後の文）は `ReflectTypedSafe.lean`、演算子の組（`ReflectChecker.OpSpec`。符号の反転と二項演算）は `ReflectTypedOperators.lean` に
置き、閉じた経路の検査器（`Check.reflectChecker`）についてそこで示した。ここでは組を束ねる（`ReflectChecker.Spec`）。
開いた経路の検査器は `ReflectCheckerOpen.lean`。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-- 本体の写しの言明が使う、規則ごとの分解の事実の組の束。各証明は束でなく自分が使う組だけを受け取る。 -/
structure ReflectChecker.Spec (K : ReflectChecker) : Prop where
  core : K.CoreSpec
  control : K.ControlSpec
  block : K.BlockSpec
  ops : K.OpSpec

/-- 閉じた経路の検査器は、規則ごとの分解の事実を満たす。 -/
theorem Check.reflectChecker_spec : Check.reflectChecker.Spec where
  core := Check.reflectChecker_coreSpec
  control := Check.reflectChecker_controlSpec
  block := Check.reflectChecker_blockSpec
  ops := Check.reflectChecker_opSpec

end Benitoite.Release.Refinement.Surface
