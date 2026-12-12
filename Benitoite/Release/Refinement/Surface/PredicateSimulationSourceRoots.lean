import Benitoite.Release.Refinement.Surface.PredicateSimulationCongruence

/-! # 成功した判定の単純な引数とgetter列の剛性 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

private theorem values_eq_of_simple_aux {source rows} {args : List Val}
    (hP : ∀ {value target}, Value source rows value target → target ∈ args → value = target)
    {vs ws} (related : Values source rows vs ws) (hmem : ∀ w ∈ ws, w ∈ args) : vs = ws := by
  induction ws generalizing vs with
  | nil => cases related; rfl
  | cons w ws ih =>
    cases related with
    | cons head tail =>
      rw [hP head (hmem _ List.mem_cons_self),
        ih tail (fun x hx => hmem x (List.mem_cons_of_mem _ hx))]

private theorem simple_value_equal {source rows value target} (related : Value source rows value target)
    (simple : SimpleValue target) : value = target := by
  induction simple generalizing value with
  | var i => cases related; rfl
  | constant c => cases related; rfl
  | con hargs ih =>
    cases related with
    | con fields =>
      exact congrArg (Val.con _ _)
        (values_eq_of_simple_aux (fun rel mem => ih _ mem rel) fields (fun w hw => hw))
  | list hargs ih =>
    cases related with
    | list fields =>
      exact congrArg Val.list
        (values_eq_of_simple_aux (fun rel mem => ih _ mem rel) fields (fun w hw => hw))

private theorem simple_return_equal {source rows computation value}
    (related : Code source rows computation (.ret value)) (simple : SimpleValue value) : computation = .ret value := by
  cases related with
  | ret related => exact congrArg Comp.ret (simple_value_equal related simple)

private theorem getter_call_equal {source rows computation} (step : PredicateAccessorTargets.Step)
    (related : Code source rows computation (getterCall step)) : computation = getterCall step := by
  cases related with
  | app function arguments =>
    cases function
    cases arguments with
    | cons value rest => cases value; cases rest; rfl

/-- 単純な根からなるgetterの脱糖は、コード対応の右側に現れたとき元の計算と同じである。 -/
theorem GetterCode.rigid {source rows computation target root steps}
    (getters : GetterCode source target root steps) (simple : SimpleValue root)
    (related : Code source rows computation target) : computation = target := by
  induction getters generalizing computation with
  | value value => exact simple_return_equal related simple
  | @accessor step body root steps field missing accessor declaration selected sort count child ih =>
    cases related with
    | letIn head tail =>
      congr 1
      · exact ih simple head
      · exact getter_call_equal step tail

  | @direct step root field missing accessor declaration selected sort count =>
    cases related with
    | app function arguments =>
      cases function
      cases arguments with
      | cons value rest =>
        cases rest
        rw [simple_value_equal value simple]

/-- 解決後の全引数が単純な値を返すなら、元の引数の計算も同じreturnの列である。 -/
theorem Codes.simple_returns {source rows computations values}
    (related : Codes source rows computations (values.map Comp.ret)) (simple : SimpleValues values) :
    computations = values.map Comp.ret := by
  induction values generalizing computations with
  | nil => cases related; rfl
  | cons value values ih =>
    cases related with
    | cons head tail =>
      have first := simple_return_equal head (simple value List.mem_cons_self)
      have rest := ih tail (fun value member => simple value (List.mem_cons_of_mem _ member))
      simp only [List.map_cons]
      rw [first, rest]

/-- 成功した投影の固定条件とgetter列は、元の引数の計算でも同じままである。 -/
theorem ProjectionArguments.rigid {source rows root steps computations targets symbolic}
    (arguments : ProjectionArguments source root steps targets symbolic) (simple : SimpleValue root)
    (related : Codes source rows computations targets) : computations = targets := by
  induction arguments generalizing computations with
  | nil => cases related; rfl
  | constant value tail ih =>
    cases related with
    | cons head rest =>
      have first := simple_return_equal head (SimpleValue.constant value)
      have others := ih rest
      rw [first, others]
  | target getter tail ih =>
    cases related with
    | cons head rest =>
      have first := getter.rigid simple head
      have others := ih rest
      rw [first, others]

theorem GetterCode.not_return {source computation root steps v}
    (getter : GetterCode source computation root steps) (nonempty : steps ≠ []) : computation ≠ .ret v := by
  cases getter with
  | value => exact False.elim (nonempty rfl)
  | accessor => intro h; cases h
  | direct => intro h; cases h

/-- getter の計算は、引数の位置の値（return か、値の要素だけのリストのリテラルの束縛の連鎖）の脱糖でない。 -/
theorem GetterCode.not_argValueComp {source computation root steps v}
    (getter : GetterCode source computation root steps) (nonempty : steps ≠ []) : computation ≠ argValueComp v := by
  cases getter with
  | value => exact False.elim (nonempty rfl)
  | accessor =>
    intro h
    cases v
    case list ws =>
      cases ws with
      | nil => simp [argValueComp, sequence, letChain] at h
      | cons w ws => cases ws <;> simp [argValueComp, sequence, letChain, getterCall] at h
    all_goals simp [argValueComp] at h
  | direct =>
    intro h
    cases v
    case list ws =>
      cases ws with
      | nil => simp [argValueComp, sequence, letChain] at h
      | cons w ws => simp [argValueComp, sequence, letChain] at h
    all_goals simp [argValueComp] at h

theorem ProjectionArguments.returns_no_target {source root steps computations symbolic} {values : List Val}
    (arguments : ProjectionArguments source root steps computations symbolic) (nonempty : steps ≠ [])
    (returns : computations = values.map argValueComp) : (.var 0 : Val) ∉ symbolic := by
  induction arguments generalizing values with
  | nil => simp
  | constant v tail ih =>
    cases values with
    | nil => cases returns
    | cons value values =>
      have he := List.cons.inj returns
      simpa only [List.mem_cons, reduceCtorEq, false_or] using ih he.2
  | target getter tail ih =>
    cases values with
    | nil => cases returns
    | cons value values => exact False.elim (getter.not_argValueComp nonempty (List.cons.inj returns).1)

theorem ProjectionArguments.select_plans {source root steps arguments symbolic computations}
    (op : OpPrim) (h : ProjectionArguments source root steps computations symbolic)
    (code : desugarExprs op arguments = computations) (nonempty : steps ≠ []) :
    ProjectionPlans source root steps (arguments.compilePlan (desugarExprs op arguments)) symbolic := by
  cases arguments with
  | nil => cases h <;> cases code; exact .nil
  | cons e es =>
    cases h with
    | nil => cases code
    | constant c tail =>
      have pair := List.cons.inj code
      have rest := ProjectionArguments.select_plans op tail pair.2 nonempty
      cases he : e.argValueOf? with
      | none =>
        simpa only [Exprs.compilePlan,Exprs.argPlan,he,desugarExprs,List.zipWith_cons_cons,pair.1] using ProjectionPlans.constant c rest
      | some v =>
        have same : v = .const c := argValueComp_eq_ret ((desugar_argValueOf (op := op) he).symm.trans pair.1)
        subst v
        simpa only [Exprs.compilePlan,Exprs.argPlan,he,desugarExprs,List.zipWith_cons_cons] using ProjectionPlans.direct c rest
    | target getter tail =>
      have pair := List.cons.inj code
      have rest := ProjectionArguments.select_plans op tail pair.2 nonempty
      cases he : e.argValueOf? with
      | none =>
        simpa only [Exprs.compilePlan,Exprs.argPlan,he,desugarExprs,List.zipWith_cons_cons,pair.1] using ProjectionPlans.target getter rest
      | some v => exact False.elim (getter.not_argValueComp nonempty (pair.1.symm.trans (desugar_argValueOf (op := op) he)))
termination_by structural arguments

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
