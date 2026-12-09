import Benitoite.Release.Refinement.ExternalRangeWitness
import Benitoite.Release.Refinement.Model
import Benitoite.Release.Refinement.BuiltinResponseTransport
import Benitoite.Release.Refinement.ClosureTyping
import Benitoite.Release.Refinement.HandlerEffects
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.Preparation

/-! # 範囲閉性を失う外部正常応答の型付きの開始

元の外部の三条件を満たす具体的な表でも、宣言内の未使用型引数の閉性は別に必要になる。
許容条件へ署名の範囲閉性を加える前の、無条件の型付き反例は結果の記録へ保存した。
現在の構築は許容の証拠を明示的に受け取り、末尾で新条件がそれを排除することを検査する。
-/
namespace Benitoite.Release.Refinement.ExternalRangeWitness
noncomputable section

def witnessBuiltins : Builtins := ExternalModel.builtins program Model.builtins (fun _ _ => False)

theorem witness_core : witnessBuiltins.CoreAssumptions program := by
  have fields := ExternalModel.typing_fields program Model.builtins (fun _ _ => False)
  have conditions : ModelScopeConditions program witnessBuiltins :=
    (Model.scopeConditions program).of_responses fields rfl rfl rfl rfl rfl
  apply conditions.core
  · constructor
    · intro Ψ f d ts vs a e out obs _ found args response
      have source := args.of_fields fields.symm
      have result := response.2 Ψ d a e found source
      exact ⟨result.1.of_fields fields,result.2⟩
    · intro Ψ f d ts vs a e _ _ _
      exact ⟨.err "External",[],ExternalModel.response_err program Model.builtins f ts vs _⟩
    · intro Ψ f d ts vs a e out obs _ _ _ response
      exact response.1
  · intro Ψ v o _ resource
    exact Bool.noConfusion resource
  · constructor
    · intro Ψ b sg ts es rs ws a e v hs hk args hw reply
      cases reply
    · intro Ψ b sg ts es rs ws a e v obs hs hk args hw reply
      cases reply

private theorem result_ann : Ty.Annotation program [] [] result :=
  ⟨signature_wf.annotation.wf.1,signature_wf.annotation.sorted.1,signature_wf.annotation.declared.1⟩

/-- 符号化した正常応答を持つ開始状態は、強化後の状態の型付けも満たす。 -/
theorem source_typed (allowed : ExternalCallAdmissible program witnessBuiltins [] signature [])
    (σ : PathEnv) : StateTyE program witnessBuiltins σ Eff.empty source := by
  have args := arguments witnessBuiltins StoreTy.empty allowed
  have body : HasTypeC program witnessBuiltins StoreTy.empty [] [] [] none
      (.externalCall ⟨0⟩ [] []) result Eff.empty :=
    .C_External (by simp [program,Program.externalFunction]) signature_wf args.admissible args.arguments
  have closure := ClosureTy.pure body signature_wf.annotation (by intro r h; cases h)
    (show result.Normal from rfl) (by intro r h; cases h)
  have refl : Eff.Sub Eff.empty Eff.empty := ⟨fun _ h => h,fun _ h => h⟩
  refine ⟨StoreTy.empty,none,result,result,Eff.empty,Eff.empty,StoreOk.empty _ _ _,closure,refl,
    .K_Empty refl result_ann,?_,?_,?_,?_,source_ranges⟩
  · trivial
  · simp [Closure.pure,Closure.ClosedAt,Capture.empty,Capture.Closed,captureSlotsClosed,
      Comp.ClosedAt,Val.ClosedList,Capture.values]
  · intro f hf; cases hf
  · intro l c hc; cases hc

theorem program_typed : program.WellTyped witnessBuiltins := by
  refine ⟨⟨?_,?_⟩,external_wf,?_,?_⟩
  · intro d info hi; cases hi
  · intro c cd hl
    by_cases hc : c = "Phantom.Make"
    · subst c
      simp only [program,↓reduceIte,Option.some.injEq] at hl
      cases hl
      exact ⟨(by intro info hi; cases hi),(by intro a ha; cases ha)⟩
    · simp [program,hc] at hl
  · intro f d hd; cases hd
  · intro i d hd; cases hd

theorem program_effects : program.EffectsOk witnessBuiltins := by
  refine ⟨?_,?_,?_⟩
  · intro l os o hl _; cases hl
  · intro o d hd; cases hd
  · intro l os hl; cases hl

theorem source_state (allowed : ExternalCallAdmissible program witnessBuiltins [] signature [])
    (σ : PathEnv) (hσ : σ.Valid) : StateTy program witnessBuiltins σ source :=
  ⟨hσ,Eff.empty,⟨rfl,by intro a ha; cases ha⟩,source_typed allowed σ⟩

theorem destination_not_typed (σ : PathEnv) : ¬ StateTy program witnessBuiltins σ destination := by
  rintro ⟨_,Eb,_,h⟩
  exact destination_not_scoped h.rangesClosed

/-- 現在の外部の三条件のままでは、型付き状態の範囲閉性を保つ保存は成立しない。 -/
theorem preservation_obstruction (allowed : ExternalCallAdmissible program witnessBuiltins [] signature [])
    (σ : PathEnv) (hσ : σ.Valid) :
    ¬ (∀ s event t, StateTy program witnessBuiltins σ s →
      Step program witnessBuiltins σ s event t → StateTy program witnessBuiltins σ t) := by
  intro preservation
  exact destination_not_typed σ (preservation source none destination (source_state allowed σ hσ)
    (step Model.builtins (fun _ _ => False) σ))

def environment : PathEnv := ⟨[],[],[],some [],some [],some []⟩

theorem environment_valid : environment.Valid := by decide

/-- 必要な起点は全て束縛され、開始の準備の条件もこの例を排除しない。 -/
theorem source_prepared : InitialPrepared program witnessBuiltins environment source := by
  refine ⟨⟨environment_valid,?_⟩⟩
  intro requirement _
  cases requirement with
  | base b => cases b <;> exact ⟨[],rfl⟩
  | secrets => rfl

/-- δ と IO の正常値の閉性を強めても、この表の外部受信は制限されない。 -/
theorem witness_delta_ranges {name ts es rs ws out}
    (h : witnessBuiltins.delta name ts es rs ws = some out) : out.RangesClosed := by
  cases h

theorem witness_io_ranges {name ts es ws out obs}
    (h : witnessBuiltins.ioResponse name ts es ws out obs) : out.RangesClosed :=
  False.elim h

/-- 保存の前提一式、型付きの開始、実際の遷移と、型付かない遷移先を同時に構成する。 -/
theorem fully_typed_counterexample_of_admissible
    (allowed : ExternalCallAdmissible program witnessBuiltins [] signature []) :
    program.WellFormed ∧ program.WellTyped witnessBuiltins ∧ program.EffectsOk witnessBuiltins ∧
    witnessBuiltins.CoreAssumptions program ∧
    StateTy program witnessBuiltins environment source ∧
    Step program witnessBuiltins environment source none destination ∧
    ¬ StateTy program witnessBuiltins environment destination :=
  ⟨program_wf,program_typed,program_effects,witness_core,source_state allowed environment environment_valid,
    step Model.builtins (fun _ _ => False) environment,destination_not_typed environment⟩

/-- 署名の閉性を許容の前提に加えた後は、反例の型付きの開始を構成できない。 -/
theorem witness_call_rejected : ¬ ExternalCallAdmissible program witnessBuiltins [] signature [] :=
  call_rejected witnessBuiltins

end
end Benitoite.Release.Refinement.ExternalRangeWitness
