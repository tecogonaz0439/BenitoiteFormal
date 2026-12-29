import Benitoite.Release.Refinement.MathReadingCallsCovered

/-!
# 呼出しの写しの子の停止の義務

読む位置の同じ成分の呼出しの対応（`LogicDefs.CallCovered`）は、写しの義務（範囲の変数を消したもの）が行の停止の義務の列に
あることを前提に、任意の部分式の写しで言える（`Expr.reflectCases?_callsCovered`）。本体の意味の導出で、名前付き関数の呼出し
とパイプの形の腕に、子の写しの義務が行の義務の列にあることを渡すために、次を置く。

- `ReflectSlotOut.ObligationsIn`: 写しの義務が列にあること。
- 呼出しの写し（`reflectCallOut?`）の結果の義務が列にあれば、子の写しの義務も列にある。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 写しの義務（範囲の変数を消したもの）が、義務の列 `ds`（行の停止の義務）にある。 -/
def ReflectSlotOut.ObligationsIn (ds : List MetricObligation) (o : ReflectSlotOut) : Prop :=
  ∀ ob ∈ o.obligations, ob.eraseRanges ∈ ds

/-- 呼出しの写しの結果の義務が列にあれば、子の写しの義務も列にある。 -/
theorem reflectCallOut?_obligationsIn {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {g : Expr}
    {positions : List Nat} {srcs : List Expr} {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (h : reflectCallOut? B E path g positions srcs os = some o) {ds : List MetricObligation}
    (hin : o.ObligationsIn ds) : ∀ o' ∈ os, o'.ObligationsIn ds :=
  fun o' ho' ob hob => hin ob (reflectCallOut?_obligations_sub h o' ho' ob hob)

/-- 呼出しの写しの同じ成分の呼出しの対応: 写しの義務が行の義務の列にあれば、経路の条件が真のとき、写しの場合の列の
読む位置の同じ成分の呼出し（呼出しそのものの適用を含む）は、行の停止の義務に対応する。 -/
theorem Expr.reflectCases?_callCovered_of_obligationsIn {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : LogicDef} {ι : SymbolModel}
    {η : ObservationEnvModel} {formation' : CheckFormation.Input}
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d) {e : Expr} {E : ReflectTermEnv}
    {path : List Pred} {g : Check.Guide} {o : ReflectSlotOut} (hE : E.sigOf = p.reflectCallSig)
    (hL : E.LocalsCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) path)
    (h : e.reflectCases? (p.reflectBodyEnv formation' U f) E path g = some o) (hin : o.ObligationsIn d.obligations)
    (hpath : ∀ q ∈ path, q.interpret ι η = true) :
    ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases :=
  Expr.reflectCases?_callsCovered hd e E path g o hE hL h hin hpath

end Benitoite.Release.Refinement.Surface
