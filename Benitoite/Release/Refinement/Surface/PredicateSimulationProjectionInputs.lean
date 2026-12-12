import Benitoite.Release.Refinement.Surface.CheckPreparation
import Benitoite.Release.Refinement.SurfaceLibrary
import Benitoite.Release.Refinement.Surface.PredicateSimulationScalarInputs

/-! # getterの元の脱糖と、宣言に照合した欄の列 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateAccessorTargets
noncomputable section

/-- getter呼出しの、引数を一つ束縛した後の本体。 -/
def getterCall (step : PredicateAccessorTargets.Step) : Comp :=
  .app (.fnRef step.function (shiftTs 1 step.types) [] []) [.var 0]

/-- 元のgetter名・構成子・欄の位置を、同じsourceの表へ照合した呼出しの列。 -/
inductive GetterCode (source : Program) : Comp → Val → List PredicateAccessorTargets.Step → Prop
  | value (v) : GetterCode source (.ret v) v []
  | accessor {step : PredicateAccessorTargets.Step} {body root steps field} :
      source.defs step.function = none → source.accessors step.function = some (step.constructor, step.position) →
      source.cons step.constructor = some step.declaration →
      step.declaration.args[step.position]? = some field → field.sort? = some step.sort →
      step.types.length = step.declaration.ntys → GetterCode source body root steps →
      GetterCode source (.letIn body (getterCall step)) root (steps ++ [step])
  | direct {step : PredicateAccessorTargets.Step} {root field} :
      source.defs step.function = none → source.accessors step.function = some (step.constructor, step.position) →
      source.cons step.constructor = some step.declaration →
      step.declaration.args[step.position]? = some field → field.sort? = some step.sort →
      step.types.length = step.declaration.ntys →
      GetterCode source (.app (.fnRef step.function step.types [] []) [root]) root [step]


-- 全値の getter は受け手を再束縛せずに呼ぶ。
/-- 同じsourceが生成したgetterを実行時の定義表が保持する。 -/
structure GetterEnvironment (source : Program) (P : Refinement.Program) : Prop where
  constructors : ∀ constructor declaration, source.cons constructor = some declaration → P.cons constructor = some declaration
  lookup : ∀ function constructor position declaration,
    source.defs function = none → source.accessors function = some (constructor, position) →
    source.cons constructor = some declaration → P.defs function =
      some (accessorDef constructor declaration position
        (accessorConstructors source.dataConstructors declaration position))

/-- 通常の脱糖は、sourceのgetter表と同じ定義を生成する。 -/
theorem getter_environment (source : Program) (op : OpPrim) : GetterEnvironment source (desugarProgram op source) where
  constructors := by intro constructor declaration found; exact found
  lookup := by
    intro function constructor position declaration missing accessor found
    simp [desugarProgram, Program.lookupFun, missing, accessor, found]

/-- 同じbaseを結合しても、元のsourceが生成したgetterのlookupを保持する。 -/
theorem GetterEnvironment.link {source program : Program} {op : OpPrim}
    (environment : GetterEnvironment source (desugarProgram op program)) (base : Refinement.Program) :
    GetterEnvironment source (linkProgram base op program) where
  constructors := environment.constructors
  lookup := by
    intro function constructor position declaration missing accessor found
    exact link_lookup (environment.lookup function constructor position declaration missing accessor found)

private theorem accessor_desugar (op : OpPrim) (position : Position) (step : PredicateAccessorTargets.Step)
    (labels : List (Option String)) (receiver : Expr)
    (legacy : callValues? (.funName step.function step.types [] []) (.cons receiver .nil) = none) :
    desugarExpr op position (.call (.funName step.function step.types [] []) labels [0] (.cons receiver .nil)) =
      .letIn (desugarExpr op .other receiver) (getterCall step) := by
  have hnone : receiver.argValueOf? = none := by
    cases h : receiver.argValueOf? with
    | none => rfl
    | some v => simp [callValues?,directCallee,Exprs.values_cons,h] at legacy
  simp only [desugarExpr, desugarCall, legacy, directCallee, callArgs, sequenceArgs,
    Exprs.compilePlan, Exprs.argPlan, hnone, desugarExprs, List.zipWith_cons_cons, List.zipWith_nil_left,List.zipWith_nil_right,
    argEvals, argValues, letChain,
    List.length_nil, List.length_cons, Nat.zero_add, Nat.add_zero, List.nil_append,
    List.range_succ,List.range_zero,List.map_cons, List.map_nil, CallHead.rename, CallHead.apply,
    Val.rename, Val.renameList, getterCall, shiftTs, recordFields, fieldAt]

  congr 2
  · exact Comp.rename_identity _
  · congr 1
    apply List.map_congr_left
    intro type _
    rw [Ty.shiftV_eq_renameTy]
    congr 1

/-- getter の解析の対象が引数の位置の値なら、値の式でも同じ値である。 -/
theorem Resolved.argValue_eq {source expression root value term steps}
    (resolved : Resolved source expression root value term steps) {w : Val}
    (hw : expression.argValueOf? = some w) : expression.valueOf? = some w := by
  induction resolved with
  | value found =>
    have hEq : w = _ := Expr.argValueOf_of_valueOf hw found
    subst hEq
    exact found
  | paren _ child ih =>
    exact ih (by simpa only [Expr.argValueOf?] using hw)
  | accessor => simp [Expr.argValueOf?, Expr.valueOf?] at hw

/-- 値の式として読めるgetterの解析は、根の値そのものであり、getterの段を持たない。 -/
theorem Resolved.value_shape {source expression root value term steps}
    (resolved : Resolved source expression root value term steps) {v : Val} (hv : expression.valueOf? = some v) :
    value = v ∧ steps = [] := by
  induction resolved with
  | value found => exact ⟨Option.some.inj (found.symm.trans hv), rfl⟩
  | paren _ child ih => exact ih (by simpa only [Expr.valueOf?] using hv)
  | accessor => cases hv

/-- 実際のgetter解析の証拠から、元の全呼出しの脱糖の列を得る。 -/
theorem getter_source_code {source expression root value term steps}
    (resolved : Resolved source expression root value term steps) (op : OpPrim) (position : Position) :
    GetterCode source (desugarExpr op position expression) value steps := by
  induction resolved generalizing position with
  | value value term =>
    rw [desugar_valueOf value]
    exact .value _
  | paren _ child ih => exact ih position
  | @accessor step labels receiver root value term steps field missing accessor found fieldFound sort count allowed child ih =>
    cases hv : receiver.argValueOf? with
    | none =>
      rw [accessor_desugar op position step labels receiver (by simp [callValues?, directCallee, Exprs.values_nil, Exprs.values_cons, hv])]
      exact .accessor missing accessor found fieldFound sort count (ih .other)
    | some v =>
      have shape : value = v ∧ steps = [] := Resolved.value_shape child (Resolved.argValue_eq child hv)
      rcases shape with ⟨rfl, rfl⟩
      have hvalues : callValues? (.funName step.function step.types [] []) (.cons receiver .nil) = some [value] := by
        simp [callValues?, directCallee, Exprs.values_nil, Exprs.values_cons, hv]
      simp only [desugarExpr, desugarCall_values (by rfl) hvalues]
      exact .direct missing accessor found fieldFound sort count


mutual
  theorem fieldValue_source_unchanged {expression value}
      (isValue : expression.fieldValueOf? = some value)
      (rows : PredicateProjection.Table.Rows) (source : Program) :
      PredicateProjectionCalls.resolveExpr rows source expression = expression := by
    cases expression with
    | paren expression =>
      change Expr.paren (PredicateProjectionCalls.resolveExpr rows source expression) =
        .paren expression
      rw [fieldValue_source_unchanged (by simpa only [Expr.fieldValueOf?] using isValue) rows source]
    | conCall c ts args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at isValue
      obtain ⟨vs, hvs, rfl⟩ := isValue
      change Expr.conCall c ts
          (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args) =
        Expr.conCall c ts args
      rw [fieldValues_source_unchanged hvs rows source]
    | record c ts positions args =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at isValue
      obtain ⟨vs, hvs, rfl⟩ := isValue
      change Expr.record c ts positions
          (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args) =
        Expr.record c ts positions args
      rw [fieldValues_source_unchanged hvs rows source]
    | list ty es =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at isValue
      obtain ⟨vs, hvs, rfl⟩ := isValue
      change Expr.list ty
          (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) es) =
        Expr.list ty es
      rw [elementValues_source_unchanged hvs rows source]
    | _ => first | rfl | simp [Expr.fieldValueOf?] at isValue
  termination_by structural expression

  theorem fieldValues_source_unchanged {expressions values}
      (hs : expressions.fieldValues? = some values)
      (rows : PredicateProjection.Table.Rows) (source : Program) :
      PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source)
        expressions = expressions := by
    cases expressions with
    | nil => rfl
    | cons e es =>
      cases he : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, he] at hs
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, he, hr] at hs
        | some rest =>
          simp [Exprs.fieldValues?, he, hr] at hs
          subst hs
          change Exprs.cons (PredicateProjectionCalls.resolveExpr rows source e)
              (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) es) =
            Exprs.cons e es
          rw [fieldValue_source_unchanged he rows source,
            fieldValues_source_unchanged hr rows source]
  termination_by structural expressions

  theorem elementValues_source_unchanged {expressions values}
      (hs : expressions.elementValues? = some values)
      (rows : PredicateProjection.Table.Rows) (source : Program) :
      PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source)
        expressions = expressions := by
    cases expressions with
    | nil => rfl
    | cons e es =>
      cases he : e.valueOf? with
      | none => simp [Exprs.elementValues?, he] at hs
      | some v =>
        cases hr : es.elementValues? with
        | none => simp [Exprs.elementValues?, he, hr] at hs
        | some rest =>
          simp [Exprs.elementValues?, he, hr] at hs
          subst hs
          change Exprs.cons (PredicateProjectionCalls.resolveExpr rows source e)
              (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) es) =
            Exprs.cons e es
          rw [fieldValue_source_unchanged (Expr.fieldValueOf_of_valueOf he) rows source,
            elementValues_source_unchanged hr rows source]
  termination_by structural expressions
end

/-- valueOf?が受け入れる構文自体は、再帰的な判定の呼出しを持たない。 -/
theorem value_source_unchanged {expression value} (isValue : expression.valueOf? = some value)
    (rows : PredicateProjection.Table.Rows) (source : Program) :
    PredicateProjectionCalls.resolveExpr rows source expression = expression := by
  cases expression
  case paren expression =>
    change Expr.paren (PredicateProjectionCalls.resolveExpr rows source expression) = .paren expression
    rw [value_source_unchanged (expression := expression) (by simpa only [Expr.valueOf?] using isValue) rows source]
  case conCall =>
    exact fieldValue_source_unchanged (Expr.fieldValueOf_of_valueOf isValue) rows source
  case record =>
    exact fieldValue_source_unchanged (Expr.fieldValueOf_of_valueOf isValue) rows source
  all_goals first | rfl | cases isValue
termination_by structural expression

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
