import Benitoite.Release.Refinement.Surface.ReflectTypedOperators

/-! # 本体の写しの言明が読む検査器の組の、事実の組の束

本体の写しの言明（`Expr.ReflectTypedAtFor` など）は、検査器の組 `ReflectChecker` についての規則ごとの分解の事実を、
機能ごとの小さな組で受け取る。核の組（`ReflectChecker.CoreSpec`。案内の層、括弧、式のブロック、ブロックの最後の式）、
制御の組（`ReflectChecker.ControlSpec`。末尾の `return`、定数の式、否定、条件分岐）、ブロックの組
（`ReflectChecker.BlockSpec`。空のブロック、束縛、値を捨てる文、束縛と値を捨てる最後の文）は `ReflectTypedSafe.lean`、演算子の組（`ReflectChecker.OpSpec`。符号の反転と二項演算）は `ReflectTypedOperators.lean`、呼出しの組
（`ReflectChecker.CallSpec`。式の列の分解と、呼出しの式の規則）は `ReflectCall.lean`、葉の組（`ReflectChecker.LeafSpec`。
局所の参照と真偽値の文字）と短絡の演算の組（`ReflectChecker.ShortSpec`）は `ReflectTypedSafe.lean`、定数の葉と引数の無い
構成子の組（`ReflectChecker.LiteralSpec`）と分岐と値を捨てる文の組（`ReflectChecker.BranchSpec`。`else if` の連鎖、
`else` の無い条件分岐、値を捨てる文）は `ReflectTypedRest.lean`、パターンの束縛の組（`ReflectChecker.PatSpec`）は
`ReflectPatternBindings.lean`、腕の組（`ReflectChecker.ArmsSpec`。腕の列と `match` の式）は `ReflectArms.lean`、
data の構築の組（`ReflectChecker.DataSpec`。構成子の呼出し、record の構成と更新、リストの構成）とパイプの組
（`ReflectChecker.PipeSpec`。右辺が名前・呼出し・構成子の呼出し・構成子の値のパイプ）は `ReflectCall.lean` に置き、閉じた経路の検査器（`Check.reflectChecker`）についてそこで示した。ここでは組を束ねる（`ReflectChecker.Spec`）。
開いた経路の検査器は `ReflectCheckerOpen.lean`。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-- 本体の写しの言明が使う、規則ごとの分解の事実の組の束。各証明は束でなく自分が使う組だけを受け取る。 -/
structure ReflectChecker.Spec (K : ReflectChecker) : Prop where
  core : K.CoreSpec
  control : K.ControlSpec
  block : K.BlockSpec
  ops : K.OpSpec
  call : K.CallSpec
  leaf : K.LeafSpec
  literal : K.LiteralSpec
  short : K.ShortSpec
  branch : K.BranchSpec
  pat : K.PatSpec
  arms : K.ArmsSpec
  data : K.DataSpec
  pipe : K.PipeSpec

/-- 閉じた経路の検査器は、規則ごとの分解の事実を満たす。 -/
theorem Check.reflectChecker_spec : Check.reflectChecker.Spec where
  core := Check.reflectChecker_coreSpec
  control := Check.reflectChecker_controlSpec
  block := Check.reflectChecker_blockSpec
  ops := Check.reflectChecker_opSpec
  call := Check.reflectChecker_callSpec
  leaf := Check.reflectChecker_leafSpec
  literal := Check.reflectChecker_literalSpec
  short := Check.reflectChecker_shortSpec
  branch := Check.reflectChecker_branchSpec
  pat := Check.reflectChecker_patSpec
  arms := Check.reflectChecker_armsSpec
  data := Check.reflectChecker_dataSpec
  pipe := Check.reflectChecker_pipeSpec

end Benitoite.Release.Refinement.Surface
