import Benitoite.Release.Refinement.Surface.PredicateSimulationSourceRoots
import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectionInputs
import Benitoite.Release.Refinement.Surface.PredicateSimulationSourceShape

/-! # 値の引数を持つ元の公開呼出しの脱糖 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateRows PredicateResponse
noncomputable section

/-- 括弧を除いた各引数の構文が、同じソース順の値を直接返す。 -/
inductive ArgumentValues : Exprs → List Val → Prop
  | nil : ArgumentValues .nil []
  | cons {expression value rest values} :
      (PredicateCalls.stripParens expression).valueOf? = some value → ArgumentValues rest values →
      ArgumentValues (.cons expression rest) (value :: values)

/-- 元の解析が受け入れた全引数は、直接値の構文の形を持つ。 -/
theorem ArgumentValues.simple {arguments values} (parsed : ArgumentValues arguments values) : SimpleValues values := by
  induction parsed with
  | nil => intro value member; cases member
  | cons found tail ih =>
    intro value member
    rcases List.mem_cons.mp member with same | member
    · cases same; exact SimpleValue.of_valueOf found
    · exact ih value member

private theorem expression_unchanged {expression value}
    (isValue : (PredicateCalls.stripParens expression).valueOf? = some value)
    (rows : PredicateProjection.Table.Rows) (source : Program) :
    PredicateProjectionCalls.resolveExpr rows source expression = expression := by
  cases expression
  case paren expression => exact congrArg Expr.paren (expression_unchanged (expression := expression) isValue rows source)
  all_goals exact value_source_unchanged isValue rows source
termination_by structural expression

/-- 値だけの元の引数列は、再帰的な解決でも変わらない。 -/
theorem ArgumentValues.unchanged {arguments values} (parsed : ArgumentValues arguments values)
    (rows : PredicateProjection.Table.Rows) (source : Program) :
    PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) arguments = arguments := by
  induction parsed with
  | nil => rfl
  | cons value tail ih =>
    change Exprs.cons (PredicateProjectionCalls.resolveExpr rows source _) _ = _
    rw [expression_unchanged value rows source, ih]

/-- 値だけの元の引数列は、ソース順のreturnの列に脱糖する。 -/
theorem ArgumentValues.desugar {arguments values} (parsed : ArgumentValues arguments values) (op : OpPrim) :
    desugarExprs op arguments = values.map Comp.ret := by
  induction parsed with
  | nil => rfl
  | cons value tail ih =>
    simp only [desugarExprs, List.map_cons, ih]
    rw [← PredicateCalls.stripParens_desugar, desugar_valueOf value]

theorem resolveExprs_values (rows : PredicateProjection.Table.Rows) (source : Program) (args : Exprs) :
    (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args).values? = args.values? := by
  cases args with
  | nil => rfl
  | cons e es =>
    simp only [PredicateCalls.resolveExprsWith, Exprs.values_nil, Exprs.values_cons, ← resolveExprs_values rows source es]
    rw [show (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows source) e).argValueOf? = e.argValueOf?
      from resolveExpr_argValueOf rows source e]
termination_by structural args

theorem resolveExprs_planShape (rows : PredicateProjection.Table.Rows) (source : Program) (args : Exprs) :
    planShape (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args) = planShape args := by
  cases args with
  | nil => rfl
  | cons e es =>
    simp only [PredicateCalls.resolveExprsWith,planShape_cons,resolveExprs_planShape rows source es]
    rw [show (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows source) e).argValueOf? = e.argValueOf?
      from resolveExpr_argValueOf rows source e]
termination_by structural args

private theorem selected_name {name api} (selected : PredicateCalls.apiOfName name = some api) : api.name = name := by
  unfold PredicateCalls.apiOfName at selected
  split at selected <;> cases selected <;> rfl

/-- 直接値の位置を保存した公開callの脱糖。 -/
theorem source_call_planned_desugar {api name labels positions arguments computations}
    (op : OpPrim) (position : Position) (selected : PredicateCalls.apiOfName name = some api)
    (argumentsCode : desugarExprs op arguments = computations) (count : positions.length = api.inputs.length)
    (legacy : callValues? (.primName name [] [] []) arguments = none) :
    desugarExpr op position (.call (.primName name [] [] []) labels positions arguments) =
      plannedCall api positions (arguments.compilePlan computations) := by
  rw [desugarExpr]
  simp only [desugarCall,legacy,directCallee,callArgs,sequenceArgs,CallHead.rename,CallHead.apply,
    Val.rename,Val.renameList,List.map_nil,List.nil_append,Nat.zero_add,argumentsCode]
  rw [← selected_name selected,count]
  rfl

/-- 旧脱糖の正確形は、全引数を評価する計画の場合の系として保つ。 -/
theorem source_call_desugar {api name labels positions arguments computations}
    (op : OpPrim) (position : Position) (selected : PredicateCalls.apiOfName name = some api)
    (argumentsCode : desugarExprs op arguments = computations) (count : computations.length = api.inputs.length)
    (legacy : callValues? (.primName name [] [] []) arguments = none)
    (positionCount : positions.length = api.inputs.length)
    (evaluates : arguments.compilePlan computations = computations.map ArgPlan.evaluate) :
    desugarExpr op position (.call (.primName name [] [] []) labels positions arguments) =
      sourceCall api positions computations := by
  rw [source_call_planned_desugar op position selected argumentsCode positionCount legacy,evaluates]
  simp only [plannedCall,argEvals_evaluate,argValues_evaluate,sourceCall]

theorem scalar_plans_of_returns {arguments values} (op : OpPrim)
    (returned : desugarExprs op arguments = values.map Comp.ret) :
    ScalarPlans (arguments.compilePlan (desugarExprs op arguments)) values := by
  cases arguments with
  | nil =>
    cases values with
    | nil => exact .nil
    | cons v vs => cases returned
  | cons e es =>
    cases values with
    | nil => cases returned
    | cons v vs =>
      have pair := List.cons.inj returned
      have rest := scalar_plans_of_returns op pair.2
      cases he : e.argValueOf? with
      | none =>
        simpa only [Exprs.compilePlan,Exprs.argPlan,he,desugarExprs,List.zipWith_cons_cons,pair.1] using ScalarPlans.evaluate v rest
      | some w =>
        have eq : w = v := argValueComp_eq_ret ((desugar_argValueOf (op := op) he).symm.trans pair.1)
        subst w
        simpa only [Exprs.compilePlan,Exprs.argPlan,he,desugarExprs,List.zipWith_cons_cons] using ScalarPlans.direct v rest
termination_by structural arguments

/-- 解決後に単純な値を返す引数へのコード対応から、元callの同じ内部行への対応を得る。 -/
theorem scalar_resolved_arguments_code {source rows api name labels positions arguments resolvedArguments values entry target value key output}
    (op : OpPrim) (position : Position) (selected : PredicateCalls.apiOfName name = some api)
    (allowed : CallOk api.names api.inputs.length false labels positions)
    (parsed : ArgumentValues resolvedArguments values)
    (argumentsRelated : Codes source rows (desugarExprs op arguments) (desugarExprs op resolvedArguments))
    (count : values.length = api.inputs.length) (lookup : rows.lookup key = some (.scalar entry))
    (inputs : ScalarInputs api entry (recordFields api.inputs.length positions values (.const .unit)) value)
    (isValue : (PredicateCalls.stripParens target).valueOf? = some value)
    (resolved : PredicateCalls.resolvedCall key entry target = some output) :
    Code source rows (desugarExpr op position (.call (.primName name [] [] []) labels positions arguments))
      (desugarExpr op position output) := by
  rw [parsed.desugar op] at argumentsRelated
  have originalArguments := argumentsRelated.simple_returns parsed.simple
  obtain ⟨actual, term, actualValue, observed, encoded, desugared, same⟩ :=
    PredicateCalls.resolvedCall_desugar resolved op position
  have equal : actual = value := Option.some.inj (actualValue.symm.trans isValue)
  subst actual
  cases hv : callValues? (.primName name [] [] []) arguments with
  | none =>
    have positionCount : positions.length = api.inputs.length := by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_range] using allowed.2.2.2.1.length_eq
    rw [source_call_planned_desugar op position selected rfl positionCount hv, desugared]
    exact .scalarPlanned lookup count (scalar_plans_of_returns op originalArguments) inputs parsed.simple (.refl value)
  | some vs =>
    obtain ⟨_, _, extracted⟩ := callValues_eq_some hv
    have equalReturns : vs.map argValueComp = values.map Comp.ret :=
      (Exprs.values_desugar extracted op).symm.trans originalArguments
    have equalValues : vs = values := argValueComps_eq_rets equalReturns
    subst vs
    rw [desugarExpr, desugarCall_values (by rfl) hv, desugared]
    have lengthValues : positions.length = api.inputs.length := by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_range] using allowed.2.2.2.1.length_eq
    rw [lengthValues, ← selected_name selected]
    exact .scalarValues lookup count inputs parsed.simple (.refl value)

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
