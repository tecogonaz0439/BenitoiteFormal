import Benitoite.Release.Refinement.LeafInputs
import Benitoite.Release.Refinement.BuilderStateLeaves

/-! # 同じ実行の有限な状態の保存 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 既存の全実行葉へ、同じ宣言・表・起点・状態の証拠と、同じ最終の結果型 A を分配する。 -/
theorem StateTyR.step_preserved {P B σ Eb A source event dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.CoreAssumptions P) (hσ : σ.Valid)
    (state : StateTyR P B σ Eb A source) (step : Step P B σ source event dest) :
    StateTyR P B σ Eb A dest := by
  have hsub := hB.toSubstitutionAssumptions
  have hval := hB.values
  cases step
  all_goals
    first
    | (apply And.left; apply And.right; apply StateTyR.store_reply <;> first | assumption | (constructor <;> assumption))
    | (apply And.left; apply And.right; apply StateTyR.control_leaf <;> first | assumption | (constructor <;> assumption))
    | (apply And.right; apply StateTyR.external_value_all <;> assumption)
    | (apply And.right; apply StateTyR.external_error_all <;> assumption)
    | (apply And.right; apply StateTyR.issue_path_bases_all <;> assumption)
    | (apply And.right; apply StateTyR.at_ok_all <;> assumption)
    | (apply And.right; apply StateTyR.at_error_all <;> assumption)
    | (apply And.right; apply StateTyR.at_prepare_error_all <;> assumption)
    | (apply And.right; apply StateTyR.primitive_value_all <;> assumption)
    | (apply And.right; apply StateTyR.io_value_all <;> assumption)
    | (apply And.right; apply StateTyR.io_error_all <;> assumption)
    | (apply And.right; apply StateTyR.force_done_all <;> assumption)
    | (apply And.right; apply StateTyR.builder_new <;> assumption)
    | (apply StateTyR.builder_new <;> assumption)
    | (apply And.right; apply StateTyR.builder_operation <;> assumption)
    | (apply StateTyR.builder_operation <;> assumption)
    | (apply And.right; apply StateTyR.builder_error <;> assumption)
    | (apply StateTyR.builder_error <;> assumption)
    | (apply And.right; apply StateTyR.let_step <;> assumption)
    | (apply StateTyR.let_step <;> assumption)
    | (apply And.right; apply StateTyR.return_step <;> assumption)
    | (apply StateTyR.return_step <;> assumption)
    | (apply And.right; apply StateTyR.lambda_beta_all <;> assumption)
    | (apply StateTyR.lambda_beta_all <;> assumption)
    | (apply And.right; apply StateTyR.fun_step_ranges <;> assumption)
    | (apply StateTyR.fun_step_ranges <;> assumption)
    | (apply And.right; apply StateTyR.method_step_ranges <;> assumption)
    | (apply StateTyR.method_step_ranges <;> assumption)
    | (apply And.right; apply StateTyR.super_step_ranges <;> assumption)
    | (apply StateTyR.super_step_ranges <;> assumption)
    | (apply And.right; apply StateTyR.if_true <;> assumption)
    | (apply StateTyR.if_true <;> assumption)
    | (apply And.right; apply StateTyR.if_false <;> assumption)
    | (apply StateTyR.if_false <;> assumption)
    | (apply And.right; apply StateTyR.match_start <;> assumption)
    | (apply StateTyR.match_start <;> assumption)
    | (apply And.right; apply StateTyR.match_skip <;> assumption)
    | (apply StateTyR.match_skip <;> assumption)
    | (apply And.right; apply StateTyR.match_body <;> assumption)
    | (apply StateTyR.match_body <;> assumption)
    | (apply And.right; apply StateTyR.match_guard <;> assumption)
    | (apply StateTyR.match_guard <;> assumption)
    | (apply And.right; apply StateTyR.guard_true <;> assumption)
    | (apply StateTyR.guard_true <;> assumption)
    | (apply And.right; apply StateTyR.guard_false <;> assumption)
    | (apply StateTyR.guard_false <;> assumption)
    | (apply And.right; apply StateTyR.err_pop_guard <;> assumption)
    | (apply StateTyR.err_pop_guard <;> assumption)
    | (apply And.right; apply StateTyR.exit_pop_guard <;> assumption)
    | (apply StateTyR.exit_pop_guard <;> assumption)
    | (apply And.right; apply StateTyR.mark_step <;> assumption)
    | (apply StateTyR.mark_step <;> assumption)
    | (apply And.right; apply StateTyR.handle_step <;> assumption)
    | (apply StateTyR.handle_step <;> assumption)
    | (apply And.right; apply StateTyR.handler_return <;> assumption)
    | (apply StateTyR.handler_return <;> assumption)
    | (apply And.right; apply StateTyR.operation_all_ranges <;> assumption)
    | (apply StateTyR.operation_all_ranges <;> assumption)
    | (apply And.right; apply StateTyR.operation_failure <;> assumption)
    | (apply StateTyR.operation_failure <;> assumption)
    | (apply And.right; apply StateTyR.operation_primitive <;> assumption)
    | (apply StateTyR.operation_primitive <;> assumption)
    | (apply And.right; apply StateTyR.resume_all <;> assumption)
    | (apply StateTyR.resume_all <;> assumption)
    | (apply And.right; apply StateTyR.resume_used <;> assumption)
    | (apply StateTyR.resume_used <;> assumption)
    | (apply And.right; apply StateTyR.drop_used_all <;> assumption)
    | (apply StateTyR.drop_used_all <;> assumption)
    | (apply And.right; apply StateTyR.drop_release_all <;> assumption)
    | (apply StateTyR.drop_release_all <;> assumption)
    | (apply And.right; apply StateTyR.escape_drop_used <;> assumption)
    | (apply StateTyR.escape_drop_used <;> assumption)
    | (apply And.right; apply StateTyR.escape_drop_release <;> assumption)
    | (apply StateTyR.escape_drop_release <;> assumption)
    | (apply And.right; apply StateTyR.error_drop <;> assumption)
    | (apply StateTyR.error_drop <;> assumption)
    | (apply And.right; apply StateTyR.exit_drop <;> assumption)
    | (apply StateTyR.exit_drop <;> assumption)
    | (apply And.right; apply StateTyR.err_drop_rel <;> assumption)
    | (apply StateTyR.err_drop_rel <;> assumption)
    | (apply And.right; apply StateTyR.exit_drop_rel <;> assumption)
    | (apply StateTyR.exit_drop_rel <;> assumption)
    | (apply And.right; apply StateTyR.error_handler <;> assumption)
    | (apply StateTyR.error_handler <;> assumption)
    | (apply And.right; apply StateTyR.exit_handler <;> assumption)
    | (apply StateTyR.exit_handler <;> assumption)
    | (apply And.right; apply StateTyR.error_release <;> assumption)
    | (apply StateTyR.error_release <;> assumption)
    | (apply And.right; apply StateTyR.error_release_failure <;> assumption)
    | (apply StateTyR.error_release_failure <;> assumption)
    | (apply And.right; apply StateTyR.exit_release <;> assumption)
    | (apply StateTyR.exit_release <;> assumption)
    | (apply And.right; apply StateTyR.exit_release_failure <;> assumption)
    | (apply StateTyR.exit_release_failure <;> assumption)
    | (apply And.right; apply StateTyR.return_release <;> assumption)
    | (apply StateTyR.return_release <;> assumption)
    | (apply And.right; apply StateTyR.return_release_failure <;> assumption)
    | (apply StateTyR.return_release_failure <;> assumption)
    | (apply And.right; apply StateTyR.escape_release <;> assumption)
    | (apply StateTyR.escape_release <;> assumption)
    | (apply And.right; apply StateTyR.escape_release_failure <;> assumption)
    | (apply StateTyR.escape_release_failure <;> assumption)
    | (apply And.right; apply StateTyR.use_all <;> assumption)
    | (apply StateTyR.use_all <;> assumption)

/-- 結果型を固定した `StateTyR.step_preserved` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.step_preserved {P B σ Eb source event dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.CoreAssumptions P) (hσ : σ.Valid)
    (state : StateTyE P B σ Eb source) (step : Step P B σ source event dest) :
    StateTyE P B σ Eb dest := by
  obtain ⟨A, state⟩ := state.exists_result
  exact StateTyR.toE (StateTyR.step_preserved hP hPB hdecl hB hσ state step)

/-- 一段の保存を同じ有限の Steps に沿って反復する。 -/
theorem StateTyE.steps_preserved {P B σ Eb source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.CoreAssumptions P) (hσ : σ.Valid)
    (state : StateTyE P B σ Eb source) (trace : Steps P B σ source events dest) :
    StateTyE P B σ Eb dest := by
  revert state
  induction trace with
  | nil => intro state; exact state
  | cons step rest ih =>
    intro state
    exact ih (state.step_preserved hP hPB hdecl hB hσ step)

/-- 一段の保存を、同じ最終の結果型 A のまま同じ有限の Steps に沿って反復する。 -/
theorem StateTyR.steps_preserved {P B σ Eb A source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.CoreAssumptions P) (hσ : σ.Valid)
    (state : StateTyR P B σ Eb A source) (trace : Steps P B σ source events dest) :
    StateTyR P B σ Eb A dest := by
  revert state
  induction trace with
  | nil => intro state; exact state
  | cons step rest ih =>
    intro state
    exact ih (state.step_preserved hP hPB hdecl hB hσ step)

section ConfigPreservation

/-- 資源の応答を読む呼出しと、自動解放の枠を除く一段を識別する。
資源の IO をハンドラへ渡す一段は、事象を出さず、応答を読まない。 -/
def State.NoResourceReply (s : State) (label : Option Event) : Prop :=
  match s with
  | .run q k _ =>
    match q.view with
    | .app (.prim b ..) _ =>
      match ResourceOperation.lookup b with
      | none => True
      | some (.io _) => label = none
      | some (.call _) => False
    | .ret _ | .escape _ => k.NoReleaseHead
    | _ => True
  | .error _ k _ | .exit _ _ k _ => k.NoReleaseHead
  | .matchRun .. => True

private theorem adequate_argument {σ ws w} (args : adequateVals σ ws) (member : w ∈ ws) :
    w.Adequate σ := by
  induction ws with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact args.1
    · exact ih args.2 member

/-- 状態付き IO の実際の応答から、同じストアと継続の下で終点を型付けする。
資源操作の登録がない場合は、応答の契約から得た表の同一性も返す。 -/
theorem ConfigTyR.io_reply_preserved {P B σ Eb A reply q k μ R R' b ts es ws sg out obs}
    {rs : List RangeExpr}
    (hP : P.WellFormed) (hPB : P.WellTyped B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A (.run q k μ, R))
    (view : q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) ws)
    (sig : B.sig b = some sg)
    (response : reply.ioResponse b (Ty.normTys ts) (es.map Eff.norm) ws R out obs R') :
    (match out with
      | .val v => ConfigTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ, R')
      | .err r => ConfigTyR P B σ Eb A (.error [r] k μ, R')
      | .exit n => ConfigTyR P B σ Eb A (.exit n [] k μ, R')) ∧
    (ResourceOperation.lookup b = none → R' = R) := by
  obtain ⟨state, wf⟩ := typed
  obtain ⟨Ψ, Re, a, z, e, _, store, closure, _, cont, adequate, closed, kClosed, μClosed, ranges⟩ := state
  obtain ⟨r, ef, args, le, _⟩ :=
    closure.primitive_view_inputs hP hPB hB.toCoreAssumptions store.wf store.sorted store.declared
      ranges.1 closed view sig
  obtain ⟨_, valueTy, valueAdequate, valueRanges, _, wf', resource⟩ :=
    hB.statefulResponses.io_valid Ψ b sg _ _ rs ws r ef R out obs R' trivial sig args wf response
  refine ⟨?_, fun key => ?_⟩
  · cases out with
    | val v =>
      have argAdequate := Closure.view_adequate adequate
      rw [view] at argAdequate
      have argRanges := ranges.1.view
      rw [view] at argRanges
      exact ⟨reply_value_state_result store cont args.arguments.resultAnnotation args.result.2 le
        valueTy.1 valueTy.2 (valueAdequate σ hσ (fun _ hw => adequate_argument argAdequate.2 hw))
        kClosed μClosed (valueRanges v argRanges.2 rfl) ranges.2.1 ranges.2.2, wf'⟩
    | err _ | exit _ =>
      exact ⟨⟨Ψ, Re, a, z, e, store, cont, kClosed, μClosed, ranges.2⟩, wf'⟩
  · simpa only [key] using resource

/-- 結果型を固定した `ConfigTyR.io_reply_preserved` から、結果型を存在量化した形を得る。 -/
theorem ConfigTyE.io_reply_preserved {P B σ Eb reply q k μ R R' b ts es ws sg out obs}
    {rs : List RangeExpr}
    (hP : P.WellFormed) (hPB : P.WellTyped B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyE P B σ Eb (.run q k μ, R))
    (view : q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) ws)
    (sig : B.sig b = some sg)
    (response : reply.ioResponse b (Ty.normTys ts) (es.map Eff.norm) ws R out obs R') :
    (match out with
      | .val v => ConfigTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ, R')
      | .err r => ConfigTyE P B σ Eb (.error [r] k μ, R')
      | .exit n => ConfigTyE P B σ Eb (.exit n [] k μ, R')) ∧
    (ResourceOperation.lookup b = none → R' = R) := by
  obtain ⟨A, typed⟩ := typed.exists_result
  obtain ⟨dest, sameTable⟩ := ConfigTyR.io_reply_preserved hP hPB hB hσ typed view sig response
  refine ⟨?_, sameTable⟩
  cases out <;> exact ConfigTyR.toE dest

private theorem resource_reply_preserved {P B σ Eb A reply q k μ R R' b ts es ws sg out relErr}
    {rs : List RangeExpr}
    (hP : P.WellFormed) (hPB : P.WellTyped B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A (.run q k μ, R))
    (view : q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) ws)
    (sig : B.sig b = some sg)
    (response : reply.resourceResponse b (Ty.normTys ts) (es.map Eff.norm) rs ws R out relErr R') :
    match out with
    | .val v => ConfigTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ, R')
    | .err r => ConfigTyR P B σ Eb A (.error [r] k μ, R')
    | .exit _ => False := by
  obtain ⟨state, wf⟩ := typed
  obtain ⟨Ψ, Re, a, z, e, _, store, closure, _, cont, adequate, closed, kClosed, μClosed, ranges⟩ := state
  obtain ⟨r, ef, args, le, _⟩ :=
    closure.primitive_view_inputs hP hPB hB.toCoreAssumptions store.wf store.sorted store.declared
      ranges.1 closed view sig
  obtain ⟨⟨fn, _, valid⟩, valueTy, valueAdequate, valueRanges, wf'⟩ :=
    hB.statefulResponses.resource_valid Ψ b sg _ _ rs ws r ef R out relErr R' trivial sig args wf response
  cases out with
  | val v =>
    have argAdequate := Closure.view_adequate adequate
    rw [view] at argAdequate
    have argRanges := ranges.1.view
    rw [view] at argRanges
    exact ⟨reply_value_state_result store cont args.arguments.resultAnnotation args.result.2 le
      valueTy.1 valueTy.2 (valueAdequate σ hσ (fun _ hw => adequate_argument argAdequate.2 hw))
      kClosed μClosed (valueRanges v argRanges.2 rfl) ranges.2.1 ranges.2.2, wf'⟩
  | err _ =>
    exact ⟨⟨Ψ, Re, a, z, e, store, cont, kClosed, μClosed, ranges.2⟩, wf'⟩
  | exit n =>
    cases fn with
    | close kind =>
      obtain ⟨_, _, noExit⟩ := valid.close_args
      exact noExit n rfl
    | request => exact valid.request_result.2.2 n rfl

private theorem no_resource_io_key {q k μ b ts es rs ws out obs}
    (view : q.view = .app (.prim b ts es rs) ws)
    (ordinary : (State.run q k μ).NoResourceReply (some (.io b ws out obs))) :
    ResourceOperation.lookup b = none := by
  simp only [State.NoResourceReply, view] at ordinary
  cases key : ResourceOperation.lookup b with
  | none => rfl
  | some op =>
    rw [key] at ordinary
    cases op with
    | io _ => cases ordinary
    | call _ => exact ordinary.elim

private theorem config_step_preserved {P B σ Eb A reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A source) (step : ConfigStep P B σ reply source label dest) :
    ConfigTyR P B σ Eb A dest ∧
      (source.state.NoResourceReply label → dest.resources = source.resources) := by
  have core := hB.toCoreAssumptions
  cases step with
  | E_Ordinary _ step | E_InternalPrim _ _ _ step =>
    exact ⟨⟨typed.1.step_preserved hP hPB hdecl core hσ step, typed.2⟩, fun _ => rfl⟩
  | E_Prim view sig kind _ response =>
    exact ⟨⟨(typed.1.primitive_value_all hP hPB core hσ view sig kind response).2, typed.2⟩, fun _ => rfl⟩
  | E_Err =>
    exact ⟨⟨typed.1.error_from_run, typed.2⟩, fun _ => rfl⟩
  | E_IO view sig _ _ response | E_IOErr view sig _ _ response | E_Exit view sig _ _ response =>
    obtain ⟨destTy, sameTable⟩ := ConfigTyR.io_reply_preserved hP hPB hB hσ typed view sig response
    exact ⟨destTy, fun ordinary => sameTable (no_resource_io_key view ordinary)⟩
  | E_OpPrim view sig kind split clause fresh =>
    exact ⟨⟨typed.1.operation_primitive hP hPB core hdecl view sig kind split clause fresh, typed.2⟩, fun _ => rfl⟩
  | E_Use view =>
    exact ⟨⟨(typed.1.use_all hP hPB core view).2, typed.2⟩, fun _ => rfl⟩
  | E_Resume view saved =>
    exact ⟨⟨typed.1.resume_all hP hPB core view saved, typed.2⟩, fun _ => rfl⟩
  | E_ResumeErr view used =>
    exact ⟨⟨(typed.1.resume_used view used).2, typed.2⟩, fun _ => rfl⟩
  | E_Drop view used =>
    exact ⟨⟨(typed.1.drop_used_all hP hPB core view used).2, typed.2⟩, fun _ => rfl⟩
  | E_DropRel view saved =>
    exact ⟨⟨(typed.1.drop_release_all hdecl hP hPB core view saved).2, typed.2⟩, fun _ => rfl⟩
  | E_EscDrop view used =>
    exact ⟨⟨(typed.1.escape_drop_used hP hPB core view used).2, typed.2⟩, fun _ => rfl⟩
  | E_EscDropRel view saved =>
    exact ⟨⟨(typed.1.escape_drop_release hdecl hP hPB core view saved).2, typed.2⟩, fun _ => rfl⟩
  | E_ErrDrop used =>
    exact ⟨⟨(typed.1.error_drop used).2, typed.2⟩, fun _ => rfl⟩
  | E_ErrDropRel saved =>
    exact ⟨⟨(typed.1.err_drop_rel hdecl core saved).2, typed.2⟩, fun _ => rfl⟩
  | E_ExitDrop used =>
    exact ⟨⟨(typed.1.exit_drop used).2, typed.2⟩, fun _ => rfl⟩
  | E_ExitDropRel saved =>
    exact ⟨⟨(typed.1.exit_drop_rel hdecl core saved).2, typed.2⟩, fun _ => rfl⟩
  | E_ResourceClose view sig _ key response | E_ResourceCloseErr view sig _ key response
  | E_ResourceRequest view sig _ key response | E_ResourceRequestErr view sig _ key response =>
    refine ⟨resource_reply_preserved hP hPB hB hσ typed view sig response, ?_⟩
    intro ordinary
    simp only [Config.state, State.NoResourceReply, view, key] at ordinary
  | E_Release view response | E_EscRel view response =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · split
      · first
        | exact typed.1.return_release_typed hP hPB core view
        | exact typed.1.escape_release_typed hP hPB core view
      · exact typed.1.run_release_error_typed
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _, cont, _⟩, wf⟩ := typed
      exact cont.stateful_release_response_wf hB wf response
    · intro ordinary
      simp only [Config.state, State.NoResourceReply, view, Cont.NoReleaseHead] at ordinary
  | E_ErrRel response | E_ExitRel response =>
    refine ⟨⟨?_, ?_⟩, fun ordinary => ordinary.elim⟩
    · split <;> first
      | exact typed.1.error_release_typed _
      | exact typed.1.exit_release_typed _
    · obtain ⟨⟨_, _, _, _, _, _, cont, _⟩, wf⟩ := typed
      exact cont.stateful_release_response_wf hB wf response

/-- 通常の構成遷移は、末尾効果を固定した型付けと資源表の同一性を保つ。 -/
theorem ConfigTyR.ordinary_step_preserved {P B σ Eb A reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A source) (step : ConfigStep P B σ reply source label dest)
    (ordinary : source.state.NoResourceReply label) :
    ConfigTyR P B σ Eb A dest ∧ dest.resources = source.resources := by
  obtain ⟨destTy, sameTable⟩ := config_step_preserved hP hPB hdecl hB hσ typed step
  exact ⟨destTy, sameTable ordinary⟩

/-- 結果型を固定した `ConfigTyR.ordinary_step_preserved` から、結果型を存在量化した形を得る。 -/
theorem ConfigTyE.ordinary_step_preserved {P B σ Eb reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyE P B σ Eb source) (step : ConfigStep P B σ reply source label dest)
    (ordinary : source.state.NoResourceReply label) :
    ConfigTyE P B σ Eb dest ∧ dest.resources = source.resources := by
  obtain ⟨A, typed⟩ := typed.exists_result
  exact And.imp ConfigTyR.toE (fun x => x) (ConfigTyR.ordinary_step_preserved hP hPB hdecl hB hσ typed step ordinary)

/-- 一段の構成遷移は、末尾効果を固定した型付けと終点の資源表の整形式を保つ。 -/
theorem ConfigTyR.step_preserved {P B σ Eb A reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A source) (step : ConfigStep P B σ reply source label dest) :
    ConfigTyR P B σ Eb A dest :=
  (config_step_preserved hP hPB hdecl hB hσ typed step).1

/-- 結果型を固定した `ConfigTyR.step_preserved` から、結果型を存在量化した形を得る。 -/
theorem ConfigTyE.step_preserved {P B σ Eb reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyE P B σ Eb source) (step : ConfigStep P B σ reply source label dest) :
    ConfigTyE P B σ Eb dest := by
  obtain ⟨A, typed⟩ := typed.exists_result
  exact ConfigTyR.toE (ConfigTyR.step_preserved hP hPB hdecl hB hσ typed step)

/-- 各段の終点の構成を次の段に渡し、事象を実行順に並べる有限列。 -/
inductive ConfigSteps (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses) :
    Config → List Event → Config → Prop
  | nil {c} : ConfigSteps P B σ reply c [] c
  | cons {c d f label events} : ConfigStep P B σ reply c label d →
      ConfigSteps P B σ reply d events f → ConfigSteps P B σ reply c (label.toList ++ events) f

/-- 有限列の各段で、同じ末尾効果と実際の終点の資源表について保存を適用する。 -/
theorem ConfigTyE.steps_preserved {P B σ Eb reply source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyE P B σ Eb source) (trace : ConfigSteps P B σ reply source events dest) :
    ConfigTyE P B σ Eb dest := by
  revert typed
  induction trace with
  | nil => exact id
  | cons step _ ih =>
    intro typed
    exact ih (typed.step_preserved hP hPB hdecl hB hσ step)

/-- 有限列の各段で、同じ末尾効果・同じ最終の結果型と実際の終点の資源表について保存を適用する。 -/
theorem ConfigTyR.steps_preserved {P B σ Eb A reply source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (typed : ConfigTyR P B σ Eb A source) (trace : ConfigSteps P B σ reply source events dest) :
    ConfigTyR P B σ Eb A dest := by
  revert typed
  induction trace with
  | nil => exact id
  | cons step _ ih =>
    intro typed
    exact ih (typed.step_preserved hP hPB hdecl hB hσ step)

/-- 一段の保存は、始点の末尾効果と起点の妥当性を引き継ぐ。 -/
theorem ConfigTy.step_preserved {P B σ reply source label dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (typed : ConfigTy P B σ source) (step : ConfigStep P B σ reply source label dest) :
    ConfigTy P B σ dest := by
  obtain ⟨⟨valid, Eb, builtinOnly, state⟩, wf⟩ := typed
  obtain ⟨state', wf'⟩ :=
    ConfigTyE.step_preserved hP hPB hdecl hB valid (Eb := Eb) ⟨state, wf⟩ step
  exact ⟨⟨valid, Eb, builtinOnly, state'⟩, wf'⟩

/-- 有限列でも、始点の末尾効果と起点の妥当性を引き継ぐ。 -/
theorem ConfigTy.steps_preserved {P B σ reply source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (typed : ConfigTy P B σ source) (trace : ConfigSteps P B σ reply source events dest) :
    ConfigTy P B σ dest := by
  obtain ⟨⟨valid, Eb, builtinOnly, state⟩, wf⟩ := typed
  obtain ⟨state', wf'⟩ :=
    ConfigTyE.steps_preserved hP hPB hdecl hB valid (Eb := Eb) ⟨state, wf⟩ trace
  exact ⟨⟨valid, Eb, builtinOnly, state'⟩, wf'⟩

end ConfigPreservation

private theorem mark_reader {P B σ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P) (hσ : σ.Valid)
    (ops : P.ops = fun _ => none) (effects : P.effects = fun _ => none) :
    ∃ source dest, P.EffectsOk B ∧ StateTyE P B σ Eff.empty source ∧
      Steps P B σ source [] dest ∧ StateTyE P B σ Eff.empty dest := by
  have hdecl : Program.EffectsOk P B := by
    refine ⟨?_,?_,?_⟩
    · intro l os o h ho; rw [effects] at h; cases h
    · intro o od h; rw [ops] at h; cases h
    · intro l os h; rw [effects] at h; cases h
  have ha : Ty.Annotation P [] [] (.base .unit) := ⟨trivial,trivial,trivial⟩
  have hq := ClosureTy.pure (B := B) (Ψ := StoreTy.empty) (R := some (.base .unit))
    (.C_Return (.V_Const (c := .unit) (by trivial))) ha.done_empty
    (by intro r hr; cases hr; trivial) rfl (by intro r hr; cases hr; rfl)
  have hk := ContTy.K_Mark (ContTy.K_Empty (R := none) (P := P) (B := B) (σ := σ)
    (Ψ := StoreTy.empty) (show Eff.Sub Eff.empty Eff.empty from ⟨fun _ h => h,fun _ h => h⟩) ha) ha
  have hs : StateTyE P B σ Eff.empty
      (.run (Closure.pure (.ret (.const .unit))) [.mark] Store.empty) :=
    ⟨StoreTy.empty,some (.base .unit),.base .unit,.base .unit,Eff.empty,Eff.empty,
      StoreOk.empty P B σ,hq,⟨fun _ h => h,fun _ h => h⟩,hk,by trivial,by trivial,
      (by intro f hf; cases List.mem_singleton.mp hf; trivial),(by intro l c h; cases h),
      ⟨Closure.pure_rangesClosed trivial,
        Cont.rangesClosed_nil.cons (f := .mark) trivial,Store.rangesClosed_empty⟩⟩
  have ht : Steps P B σ (.run (Closure.pure (.ret (.const .unit))) [.mark] Store.empty) []
      (.run (Closure.pure (.ret (.const .unit))) [] Store.empty) := .cons (.E_Mark rfl) .nil
  have hd := hs.steps_preserved hP hPB hdecl hB hσ ht
  exact ⟨_,_,hdecl,hs,ht,hd⟩


/-- 具体の表の効果宣言の対応を計算し、mark の実遷移へ保存を適用する。 -/
theorem concrete_finite_preservation :
    ∃ P B σ source dest,
      P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧ B.CoreAssumptions P ∧ B.LegacyKinds ∧ σ.Valid ∧
      StateTyE P B σ Eff.empty source ∧ Steps P B σ source [] dest ∧
      StateTyE P B σ Eff.empty dest := by
  obtain ⟨σ,hσ,hP,hPB,hB,_⟩ := NormalReplyExamples.concrete_normal_replies
  obtain ⟨source,dest,hdecl,hs,ht,hd⟩ := mark_reader hP hPB hB hσ rfl rfl
  exact ⟨_,_,σ,source,dest,hP,hPB,hdecl,hB,NormalReplyExamples.model_legacyKinds,hσ,hs,ht,hd⟩

end
end Benitoite.Release.Refinement
