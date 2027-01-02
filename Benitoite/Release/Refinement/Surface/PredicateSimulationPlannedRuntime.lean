import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectedSteps
import Benitoite.Release.Refinement.Surface.PredicateSimulationPlannedControl

/-! # 混在する公開判定と生成行の実行の対応 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
open PredicateRows PredicateResponse PredicateProjection
noncomputable section

theorem projectedPlanned_root_ready {source rows P Q B σ effect api projection key positions plans symbolic root receiver
    steps cap cap' types k l μ ν}
    (program : ProgramRel source rows P Q)
    (wellFormed : Q.WellFormed) (wellTyped : Q.WellTyped (Check.predicateOverlay B rows))
    (core : (Check.predicateOverlay B rows).CoreAssumptions Q) (variance : Q.VarianceValid)
    (valid : Valid Q projection) (lookup : rows.lookup key = some (.projected projection))
    (route : projection.route = steps.map PredicateAccessorTargets.Step.reference)
    (arguments : ProjectionPlans source root steps plans symbolic)
    (inputs : ScalarInputs api projection.entry (recordFields api.inputs.length positions symbolic (.const .unit)) (.var 0))
    (simple : SimpleValue root) (captures : Captures source rows cap cap') (related : Value source rows root receiver)
    (typed : StateTyE Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν)) :
    ∃ constant declared result,
      AdministrativePath source (.run (.mk cap (plannedCall api positions plans)) k μ) (.run result k μ) ∧
      result.view = .app (.prim api.name [] [] []) declared ∧
      ScalarInputs api projection.entry declared (.const constant) ∧
      MatchFacts.readPath (closeVal cap' receiver) projection.route = some (.const constant) := by
  obtain ⟨Ψ,R,a,e,signature,r,ef,store,closure,found,ranges,admissible,instantiated,actualArguments,le,covers⟩ :=
    typed.primitive_contract_inputs (b := key) (ts := types.map cap'.closeTy) (es := []) (rs := [])
      (ws := [closeVal cap' receiver]) wellFormed wellTyped core (by rfl)
  have same : signature = projection.signature :=
    Option.some.inj (found.symm.trans (projected_overlay_signature lookup))
  subst signature
  rw [PredicateProjection.instantiated] at actualArguments
  cases actualArguments with
  | param annotation receiverTyped rest =>
    obtain ⟨leafType,path,scalar⟩ := valid.path
    have actualPath := path.substAt wellFormed 0 (types.map cap'.closeTy) []
    obtain ⟨leaf,read,leafTyped⟩ := actualPath.select variance wellFormed.logic receiverTyped.V_Normal
    have scalarType : ((leafType.substAt 0 (types.map cap'.closeTy) []).norm).norm.core = .base projection.entry.input := by
      simpa only [Ty.norm_idem] using scalar_subst scalar (types.map cap'.closeTy)
    obtain ⟨constant,rfl,ok,tag⟩ := leafTyped.canonical_scalar scalarType
    have targetCons : ∀ constructor declaration,
        source.cons constructor = some declaration → Q.cons constructor = some declaration := by
      intro constructor declaration selected
      rw [← program.types.cons]
      exact program.getters.constructors constructor declaration selected
    have getterRead : MatchFacts.readPath (closeVal cap' receiver)
        (steps.map PredicateAccessorTargets.Step.reference) = some (.const constant) := by
      rw [← route]
      exact read
    obtain ⟨result,control,view⟩ := arguments.plannedCall_path targetCons simple cap (closeVal cap' receiver)
      _ receiverTyped (related.close captures) constant getterRead projection.entry _ leafTyped scalarType api positions k μ
    exact ⟨constant,_,result,control,view,inputs.projection_values,read⟩

theorem projectedPlanned_root_forward {source rows P Q B σ effect api projection key positions plans symbolic root receiver
    steps cap cap' types k l μ ν label destination} [StandardModel.RowLookup B]
    (program : ProgramRel source rows P Q)
    (wellFormed : Q.WellFormed) (wellTyped : Q.WellTyped (Check.predicateOverlay B rows))
    (effects : Q.EffectsOk (Check.predicateOverlay B rows))
    (core : (Check.predicateOverlay B rows).CoreAssumptions Q) (pathEnvironment : σ.Valid)
    (variance : Q.VarianceValid) (valid : Valid Q projection)
    (lookup : rows.lookup key = some (.projected projection))
    (route : projection.route = steps.map PredicateAccessorTargets.Step.reference)
    (arguments : ProjectionPlans source root steps plans symbolic)
    (inputs : ScalarInputs api projection.entry (recordFields api.inputs.length positions symbolic (.const .unit)) (.var 0))
    (count : types.length = projection.ntys) (simple : SimpleValue root)
    (captures : Captures source rows cap cap') (related : Value source rows root receiver)
    (continuation : ContRel source rows k l) (store : StoreRel source rows μ ν)
    (typed : StateTyE Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν))
    (avoid : NoGeneratedKeys rows (.run (.mk cap (plannedCall api positions plans)) k μ))
    (actual : Step P B σ (.run (.mk cap (plannedCall api positions plans)) k μ) label destination) :
    ForwardResult source rows Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap (plannedCall api positions plans)) k μ)
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν) label destination := by
  obtain ⟨constant,declared,result,path,view,actualInputs,read⟩ := projectedPlanned_root_ready program wellFormed wellTyped core
    variance valid lookup route arguments inputs simple captures related typed
  cases path with
  | nil =>
    exact projected_application_forward P Q B σ wellFormed wellTyped effects core pathEnvironment variance valid
      lookup view actualInputs count read continuation store typed avoid actual
  | cons first rest =>
    exact ForwardResult.administrative program.getters first
      (.administrative rest (.projectedApplication lookup view actualInputs count read continuation store)) avoid typed actual

theorem projectedPlanned_root_backward {source rows P Q B σ effect api projection key positions plans symbolic root receiver
    steps cap cap' types k l μ ν label destination} [StandardModel.RowLookup B]
    (program : ProgramRel source rows P Q)
    (wellFormed : Q.WellFormed) (wellTyped : Q.WellTyped (Check.predicateOverlay B rows))
    (effects : Q.EffectsOk (Check.predicateOverlay B rows))
    (core : (Check.predicateOverlay B rows).CoreAssumptions Q) (pathEnvironment : σ.Valid)
    (variance : Q.VarianceValid) (valid : Valid Q projection)
    (lookup : rows.lookup key = some (.projected projection))
    (route : projection.route = steps.map PredicateAccessorTargets.Step.reference)
    (arguments : ProjectionPlans source root steps plans symbolic)
    (inputs : ScalarInputs api projection.entry (recordFields api.inputs.length positions symbolic (.const .unit)) (.var 0))
    (count : types.length = projection.ntys) (simple : SimpleValue root)
    (captures : Captures source rows cap cap') (related : Value source rows root receiver)
    (continuation : ContRel source rows k l) (store : StoreRel source rows μ ν)
    (typed : StateTyE Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν))
    (avoid : NoGeneratedKeys rows (.run (.mk cap (plannedCall api positions plans)) k μ))
    (actual : Step Q (Check.predicateOverlay B rows) σ
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν) label destination) :
    BackwardResult source rows P Q B (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap (plannedCall api positions plans)) k μ)
      (.run (.mk cap' (.app (.prim key types [] []) [receiver])) l ν) label destination := by
  obtain ⟨constant,declared,result,path,view,actualInputs,read⟩ := projectedPlanned_root_ready program wellFormed wellTyped core
    variance valid lookup route arguments inputs simple captures related typed
  have matched := projected_application_backward P Q B σ wellFormed wellTyped effects core pathEnvironment variance valid
    lookup view actualInputs count read continuation store typed (path.noMint avoid) actual
  exact matched.prepend program.getters path


theorem scalarPlanned_root_forward {source rows P Q B σ effect api entry key positions plans values value target
    cap cap' k l μ ν label destination} [StandardModel.RowLookup B]
    (program : ProgramRel source rows P Q)
    (wellFormed : Q.WellFormed) (wellTyped : Q.WellTyped (Check.predicateOverlay B rows))
    (effects : Q.EffectsOk (Check.predicateOverlay B rows))
    (core : (Check.predicateOverlay B rows).CoreAssumptions Q) (pathEnvironment : σ.Valid)
    (lookup : rows.lookup key = some (.scalar entry)) (selection : ScalarPlans plans values)
    (inputs : ScalarInputs api entry (recordFields api.inputs.length positions values (.const .unit)) value)
    (simple : SimpleValues values) (captures : Captures source rows cap cap') (related : Value source rows value target)
    (continuation : ContRel source rows k l) (store : StoreRel source rows μ ν)
    (typed : StateTyE Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap' (.app (.prim key [] [] []) [target])) l ν))
    (avoid : NoGeneratedKeys rows (.run (.mk cap (plannedCall api positions plans)) k μ))
    (actual : Step P B σ (.run (.mk cap (plannedCall api positions plans)) k μ) label destination) :
    ForwardResult source rows Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap (plannedCall api positions plans)) k μ)
      (.run (.mk cap' (.app (.prim key [] [] []) [target])) l ν) label destination := by
  obtain ⟨result,path,view⟩ := selection.plannedCall_path (source := source) simple cap k μ
  cases path with
  | nil =>
    exact scalarApplication_forward_invariant P Q B σ wellFormed wellTyped effects core pathEnvironment
      lookup view (inputs.close cap) (related.close captures) continuation store typed avoid actual
  | cons first rest =>
    exact ForwardResult.administrative program.getters first
      (.administrative rest (.scalarApplication lookup view (inputs.close cap) (related.close captures) continuation store))
      avoid typed actual

theorem scalarPlanned_root_backward {source rows P Q B σ effect api entry key positions plans values value target
    cap cap' k l μ ν label destination} [StandardModel.RowLookup B]
    (program : ProgramRel source rows P Q)
    (wellFormed : Q.WellFormed) (wellTyped : Q.WellTyped (Check.predicateOverlay B rows))
    (effects : Q.EffectsOk (Check.predicateOverlay B rows))
    (core : (Check.predicateOverlay B rows).CoreAssumptions Q) (pathEnvironment : σ.Valid)
    (lookup : rows.lookup key = some (.scalar entry)) (selection : ScalarPlans plans values)
    (inputs : ScalarInputs api entry (recordFields api.inputs.length positions values (.const .unit)) value)
    (simple : SimpleValues values) (captures : Captures source rows cap cap') (related : Value source rows value target)
    (continuation : ContRel source rows k l) (store : StoreRel source rows μ ν)
    (typed : StateTyE Q (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap' (.app (.prim key [] [] []) [target])) l ν))
    (avoid : NoGeneratedKeys rows (.run (.mk cap (plannedCall api positions plans)) k μ))
    (actual : Step Q (Check.predicateOverlay B rows) σ
      (.run (.mk cap' (.app (.prim key [] [] []) [target])) l ν) label destination) :
    BackwardResult source rows P Q B (Check.predicateOverlay B rows) σ effect
      (.run (.mk cap (plannedCall api positions plans)) k μ)
      (.run (.mk cap' (.app (.prim key [] [] []) [target])) l ν) label destination := by
  obtain ⟨result,path,view⟩ := selection.plannedCall_path (source := source) simple cap k μ
  have matched := scalarApplication_backward_invariant P Q B σ wellFormed wellTyped effects core pathEnvironment
    lookup view (inputs.close cap) (related.close captures) continuation store typed (path.noMint avoid) actual
  exact matched.prepend program.getters path

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
