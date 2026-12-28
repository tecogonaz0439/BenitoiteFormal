import Benitoite.Release.Refinement.MathReadingCallsCovered

/-!
# 呼出しの写しの子の停止の義務

読む位置の同じ成分の呼出しの対応（`LogicDefs.CallCovered`）は、写しの義務（範囲の変数を消したもの）が行の停止の義務の列に
あることを前提に、任意の部分式の写しで言える（`Expr.reflectCases?_callsCovered`）。本体の意味の導出で、名前付き関数の呼出し
とパイプの形の腕に、子の写しの義務が行の義務の列にあることを渡すために、次を置く。

- `ReflectSlotOut.ObligationsIn`: 写しの義務が列にあること。
- 呼出しの写し（`reflectCallOut?`）の結果の義務が列にあれば、子の写しの義務も列にある。
- 名前付き関数の直接の呼出しと、右が名前付き関数（引数の無い形と呼出しの形）のパイプの写しで、結果の義務が列にあれば、
  左と引数の列の写しの義務も列にある。引数の列の写しの、写す位置の引数の写しは、結果の列の要素である。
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

/-- 引数の列の写しで、写す引数（値を飛ばさない位置）の写しは、結果の列の要素である。 -/
theorem Exprs.reflectCasesList?_cons_translate {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {skipValues : Bool} {plans : List ReflectArgPlan} {e : Expr} {rest : Exprs} {g : Check.Guide}
    {os : List ReflectSlotOut} (h : (Exprs.cons e rest).reflectCasesList? B E path skipValues plans g = some os)
    (hskip : (skipValues && e.argValueOf?.isSome) = false) (hplan : ReflectArgPlan.headOf plans = .translate) :
    ∃ gs o os', g.reflectChildren [.Types_cons, .Each_cons] 2 = some gs ∧
      e.reflectCases? B E path (reflectChild gs 0) = some o ∧
      rest.reflectCasesList? B E path skipValues plans.tail (reflectChild gs 1) = some os' ∧ os = o :: os' := by
  unfold Exprs.reflectCasesList? at h
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, hplan] at h
  obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨gs, o, os', hgs, ho, hos', rfl⟩

/-- 引数の列の写しの全ての要素の義務が列にあれば、列の後ろの写しの全ての要素の義務も列にある（結果は要素の先頭を
足した列）。 -/
theorem Exprs.reflectCasesList?_obligationsIn_tail {os os' : List ReflectSlotOut} {o : ReflectSlotOut}
    {ds : List MetricObligation} (h : os = o :: os') (hin : ∀ x ∈ os, x.ObligationsIn ds) :
    o.ObligationsIn ds ∧ ∀ x ∈ os', x.ObligationsIn ds := by
  subst h
  exact ⟨hin o List.mem_cons_self, fun x hx => hin x (List.mem_cons_of_mem _ hx)⟩

/-- 名前付きの関数の直接の呼出しの写し: 結果の義務が列にあれば、引数の列の写しの全ての要素の義務も列にある。 -/
theorem Expr.reflectCases?_call_obligationsIn {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {f : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs} {g : Check.Guide}
    {o : ReflectSlotOut} (h : (Expr.call f labels positions args).reflectCases? B E path g = some o)
    {ds : List MetricObligation} (hin : o.ObligationsIn ds) :
    ∃ gs os, reflectCallGuide? f positions args g = some gs ∧
      args.reflectCasesList? B E path true (reflectArgPlans f positions args.reflectList) (reflectChild gs 0) =
        some os ∧ reflectCallOut? B E path f positions args.reflectList os = some o ∧
      ∀ o' ∈ os, o'.ObligationsIn ds := by
  unfold Expr.reflectCases? at h
  obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨gs, os, hgs, hos, h, reflectCallOut?_obligationsIn h hin⟩

/-- パイプの右が名前付きの関数（引数の無い形）の写し: 結果の義務が列にあれば、左の写しの義務も列にある。 -/
theorem Expr.reflectCases?_pipeFun_obligationsIn {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {l : Expr} {fn : FunName} {ts : List Ty} {es : List Eff} {rs : List RangeIx} {g : Check.Guide}
    {o : ReflectSlotOut} (h : (Expr.pipe l (.funName fn ts es rs)).reflectCases? B E path g = some o)
    {ds : List MetricObligation} (hin : o.ObligationsIn ds) :
    ∃ gs ol, g.reflectChildren [.E_PipeApplyDirect] 1 = some gs ∧
      l.reflectCases? B E path (reflectChild gs 0) = some ol ∧
      reflectCallOut? B E path (.funName fn ts es rs) [0] [l] [ol] = some o ∧ ol.ObligationsIn ds := by
  unfold Expr.reflectCases? at h
  obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨gs, ol, hgs, hol, h, reflectCallOut?_obligationsIn h hin ol List.mem_cons_self⟩

/-- パイプの右が名前付きの関数の呼出しの写し: 結果の義務が列にあれば、左と引数の列の写しの義務も列にある。 -/
theorem Expr.reflectCases?_pipeCall_obligationsIn {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred}
    {l f : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs} {g : Check.Guide}
    {o : ReflectSlotOut} (h : (Expr.pipe l (.call f labels positions args)).reflectCases? B E path g = some o)
    {ds : List MetricObligation} (hin : o.ObligationsIn ds) :
    ∃ gs ol os, g.reflectChildren [.E_PipeCallDirect] 2 = some gs ∧
      l.reflectCases? B E path (reflectChild gs 0) = some ol ∧
      args.reflectCasesList? B E path false (reflectArgPlans f positions args.reflectList) (reflectChild gs 1) =
        some os ∧
      reflectCallOut? B E path f (0 :: positions) (l :: args.reflectList) (ol :: os) = some o ∧
      ol.ObligationsIn ds ∧ ∀ o' ∈ os, o'.ObligationsIn ds := by
  unfold Expr.reflectCases? at h
  obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
  have hin' := reflectCallOut?_obligationsIn h hin
  exact ⟨gs, ol, os, hgs, hol, hos, h, hin' ol List.mem_cons_self,
    fun o' ho' => hin' o' (List.mem_cons_of_mem _ ho')⟩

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
