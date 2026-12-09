import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectionArgumentsControl

/-! # 混在する公開判定の引数の具体的な管理経路 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateResponse PredicateRows
noncomputable section

private theorem capture_empty (cap : Capture) : cap.extendMany [] = cap := rfl

private theorem simple_tail {v values} (simple : SimpleValues (v :: values)) : SimpleValues values :=
  fun w hw => simple w (List.mem_cons_of_mem _ hw)

theorem PlanValues.close {plans values evaluated} (h : PlanValues plans values evaluated)
    (simple : SimpleValues values) (cap : Capture) (before : List Val) :
    closeVals (cap.extendMany (before ++ closeVals cap evaluated))
      (argValues (before.length + evaluated.length) plans) = closeVals cap values := by
  induction h generalizing before with
  | nil => rfl
  | @direct plans values evaluated v tail ih =>
    have hv := (simple v List.mem_cons_self).close_shiftMany cap (before ++ closeVals cap evaluated)
    have count : (before ++ closeVals cap evaluated).length = before.length + evaluated.length := by
      simp only [List.length_append,closeVals_length]
    rw [count] at hv
    simp only [argValues,closeVals]
    rw [hv,ih (simple_tail simple)]
  | @evaluate plans values evaluated m v tail ih =>
    have current : cap.extendMany (before ++ closeVals cap (v :: evaluated)) =
        (cap.extendMany (before ++ [closeVal cap v])).extendMany (closeVals cap evaluated) := by
      rw [← Capture.extendMany_append]
      simp only [closeVals,List.append_assoc,List.singleton_append]
    have head : (cap.extendMany (before ++ closeVals cap (v :: evaluated))).env (argEvals plans).length = closeVal cap v := by
      rw [tail.count,current]
      have latest : cap.extendMany (before ++ [closeVal cap v]) = (cap.extendMany before).extend (closeVal cap v) := by
        rw [Capture.extendMany_append]; rfl
      rw [latest]
      simpa only [closeVals_length,Nat.zero_add,Capture.extend_env_zero] using
        Capture.extendMany_env_old ((cap.extendMany before).extend (closeVal cap v)) (closeVals cap evaluated) 0
    simp only [closeVals] at head
    simp only [argValues,closeVals,closeVal]
    rw [head]
    have rest := ih (simple_tail simple) (before ++ [closeVal cap v])
    have capture : before ++ closeVals cap (v :: evaluated) = (before ++ [closeVal cap v]) ++ closeVals cap evaluated := by
      simp only [closeVals,List.append_assoc,List.singleton_append]
    simp only [closeVals] at capture
    rw [capture]
    simpa only [List.length_append,List.length_singleton,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1] using
      congrArg (List.cons (closeVal cap v)) rest

theorem simple_returns_path {source} (values : List Val) (simple : SimpleValues values)
    (cap : Capture) (before : List Val) (body : Comp) (k : Cont) (μ : Store) :
    AdministrativePath source
      (.run (.mk (cap.extendMany before) (letChain before.length (values.map Comp.ret) body)) k μ)
      (.run (.mk (cap.extendMany (before ++ closeVals cap values)) body) k μ) := by
  induction values generalizing before with
  | nil => simpa only [List.map_nil,letChain,closeVals,List.append_nil] using
      AdministrativePath.nil (.run (.mk (cap.extendMany before) body) k μ)
  | cons v vs ih =>
    have view : (.mk (cap.extendMany before) ((Comp.ret v).rename (· + before.length)) : Closure).view =
        .ret (closeVal cap v) := by
      change Comp.ret (closeVal (cap.extendMany before) (v.rename (· + before.length))) = _
      rw [(simple v List.mem_cons_self).close_shiftMany cap before]
    refine .cons (.letIn _ _ _ _ _) (.cons (.returnValue view) ?_)
    have capture : (cap.extendMany before).extend (closeVal cap v) = cap.extendMany (before ++ [closeVal cap v]) := by
      rw [Capture.extendMany_append]; rfl
    change AdministrativePath source
      (.run (.mk ((cap.extendMany before).extend (closeVal cap v)) (letChain (before.length+1) (vs.map Comp.ret) body)) k μ) _
    rw [capture]
    have rest := ih (simple_tail simple) (before ++ [closeVal cap v])
    simpa only [List.length_append,List.length_singleton,closeVals,List.append_assoc,List.singleton_append] using rest

private theorem planned_body_view {api : API} {positions plans values evaluated}
    (h : PlanValues plans values evaluated) (simple : SimpleValues values) (cap : Capture) :
    (.mk (cap.extendMany (closeVals cap evaluated))
      (.app (.prim api.name [] [] [])
        (recordFields api.inputs.length positions (argValues (argEvals plans).length plans) (.const .unit))) : Closure).view =
      .app (.prim api.name [] [] []) (recordFields api.inputs.length positions (closeVals cap values) (.const .unit)) := by
  have vals := h.close simple cap []
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at vals
  rw [← h.count] at vals
  have fields := recordFields_map (closeVal (cap.extendMany (closeVals cap evaluated))) api.inputs.length positions
    (argValues (argEvals plans).length plans) (.const .unit)
  change Comp.app (.prim api.name [] [] [])
    (closeVals (cap.extendMany (closeVals cap evaluated)) (recordFields _ _ _ _)) = _
  have mapClose (cap : Capture) (vs : List Val) : vs.map (closeVal cap) = closeVals cap vs := by
    induction vs <;> simp_all [closeVals]
  congr 1
  calc
    closeVals (cap.extendMany (closeVals cap evaluated)) (recordFields _ _ _ _) =
        recordFields api.inputs.length positions
          (closeVals (cap.extendMany (closeVals cap evaluated)) (argValues (argEvals plans).length plans)) (.const .unit) := by
      simpa only [mapClose,closeVal] using fields
    _ = _ := by rw [vals]

theorem ScalarPlans.plannedCall_path {source api positions plans values} (h : ScalarPlans plans values)
    (simple : SimpleValues values) (cap : Capture) (k : Cont) (μ : Store) :
    ∃ result, AdministrativePath source (.run (.mk cap (plannedCall api positions plans)) k μ) (.run result k μ) ∧
      result.view = .app (.prim api.name [] [] [])
        (recordFields api.inputs.length positions (closeVals cap values) (.const .unit)) := by
  obtain ⟨evaluated,selected,computations⟩ := h.evaluations
  let body : Comp := .app (.prim api.name [] [] [])
    (recordFields api.inputs.length positions (argValues (argEvals plans).length plans) (.const .unit))
  have path := simple_returns_path (source := source) evaluated (selected.simple_evaluated simple) cap [] body k μ
  simp only [List.length_nil,List.nil_append,capture_empty] at path
  refine ⟨_,?_,planned_body_view selected simple cap⟩
  simpa only [plannedCall,computations,body,capture_empty] using path

private theorem ProjectionPlans.answers {source root steps plans symbolic}
    (h : ProjectionPlans source root steps plans symbolic) (constant : Const) :
    ∃ evaluated, ProjectionArguments source root steps (argEvals plans) evaluated ∧
      PlanValues plans (projectionValues constant symbolic) (projectionValues constant evaluated) := by
  induction h with
  | nil => exact ⟨[],.nil,.nil⟩
  | direct c tail ih =>
    obtain ⟨evaluated,args,vals⟩ := ih
    exact ⟨evaluated,args,.direct (.const c) vals⟩
  | constant c tail ih =>
    obtain ⟨evaluated,args,vals⟩ := ih
    exact ⟨.const c :: evaluated,.constant c args,.evaluate _ (.const c) vals⟩
  | target getter tail ih =>
    obtain ⟨evaluated,args,vals⟩ := ih
    exact ⟨.var 0 :: evaluated,.target getter args,.evaluate _ (.const constant) vals⟩

private theorem ProjectionPlans.simple {source root steps plans symbolic}
    (h : ProjectionPlans source root steps plans symbolic) (constant : Const) : SimpleValues (projectionValues constant symbolic) := by
  induction h with
  | nil => intro v hv; cases hv
  | direct c tail ih | constant c tail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .constant _
    · exact ih v hv
  | target getter tail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .constant _
    · exact ih v hv

private theorem ProjectionPlans.closed {source root steps plans symbolic}
    (h : ProjectionPlans source root steps plans symbolic) (constant : Const) (cap : Capture) :
    closeVals cap (projectionValues constant symbolic) = projectionValues constant symbolic := by
  induction h with
  | nil => rfl
  | direct c tail ih | constant c tail ih => exact congrArg (List.cons (Val.const c)) ih
  | target getter tail ih => exact congrArg (List.cons (Val.const constant)) ih

theorem ProjectionPlans.plannedCall_path {source rows Q targetB Ψ root steps plans symbolic}
    (h : ProjectionPlans source root steps plans symbolic)
    (targetCons : ∀ c d, source.cons c = some d → Q.cons c = some d)
    (simple : SimpleValue root) (cap : Capture) (target : Val) (type : Ty)
    (typed : HasTypeVQ Q targetB Ψ Qempty [] [] [] target type)
    (related : Value source rows (closeVal cap root) target) (constant : Const)
    (read : MatchFacts.readPath target (steps.map PredicateAccessorTargets.Step.reference) = some (.const constant))
    (entry : Entry) (leafType : Ty)
    (leafTyped : HasTypeVQ Q targetB Ψ Qempty [] [] [] (.const constant) leafType)
    (scalar : leafType.norm.core = .base entry.input)
    (api : API) (positions : List Nat) (k : Cont) (μ : Store) :
    ∃ result, AdministrativePath source (.run (.mk cap (plannedCall api positions plans)) k μ) (.run result k μ) ∧
      result.view = .app (.prim api.name [] [] [])
        (recordFields api.inputs.length positions (projectionValues constant symbolic) (.const .unit)) := by
  obtain ⟨evaluated,args,vals⟩ := h.answers constant
  let body : Comp := .app (.prim api.name [] [] [])
    (recordFields api.inputs.length positions (argValues (argEvals plans).length plans) (.const .unit))
  have path := args.return_path targetCons simple cap target type typed related constant read entry leafType leafTyped scalar [] body k μ
  simp only [List.length_nil,List.nil_append,capture_empty] at path
  have closed := args.close_results cap constant
  have view := planned_body_view (api := api) (positions := positions) vals (h.simple constant) cap
  rw [closed] at view
  rw [h.closed constant cap] at view
  exact ⟨_,path,view⟩

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
