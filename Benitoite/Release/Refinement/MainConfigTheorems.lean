import Benitoite.Release.Refinement.MainConfigTargets
import Benitoite.Release.Refinement.MainConfigStepSound
import Benitoite.Release.Refinement.ReturnMeaning

/-! # 主な定理の公開の言明と、資源を扱わない旧の模型の埋込み

設計書 01-12「Properties to verify」の性質 2（進行と保存）と性質 3（エフェクトの健全性・対象健全性）の公開の言明を、資源表を
含む構成（`Config`）の上で一つの束 `ProgramGuarantees` にまとめ、プログラムの三検査と状態付きの信頼条件
`Builtins.StatefulCoreAssumptions` から同じ P/B/σ/応答表について一度に供給する（`program_guarantees`）。

| 性質 | 言明 | 証明 |
|---|---|---|
| 進行 | `ConfigProgressStatement` | `config_progress`（`MainProgress`） |
| 一段・有限列の保存 | `ConfigPreservationStatement`・`ConfigStepsPreservationStatement` | `config_preservation`・`config_steps_preservation`（`MainTheorems`） |
| 開始の型付け | 空の資源表の開始の構成 | `config_initial_typing`（`MainTheorems`） |
| 正常な返却値の型（保存の系） | `ConfigReturnMeaningStatement` | `config_return_meaning`（`ReturnMeaning`） |
| 実行関数の健全性 | `ConfigStepSoundStatement` | `config_step_sound`（`MainConfigStepSound`） |
| エフェクトの健全性 | `ConfigEffectSoundnessStatement` | `config_effect_soundness`・`config_effect_soundness_resources`（`MainConfigEffects`）、`config_effect_soundness_noLamNames` |
| 対象健全性 | `ConfigStepTargetStatement`・`ConfigReachableTargetStatement`・`ConfigReachableTargetEventStatement` | `config_step_target_sound`・`config_reachable_target_sound`・`config_reachable_target_sound_event`（`MainConfigTargets`） |

資源を扱わない旧の模型（専用の二区分・資源の正規鍵・四資源の不透明型を持たない表）は、資源表を保つ応答表
`Builtins.legacyResponses` で構成の上に埋め込める。この応答表の下の構成の一段と、旧の関係 `Step` の一段は、資源表を
保ったまま同じラベルで一対一に対応する（`ConfigStep.of_legacy`・`ConfigStep.to_legacy`）。状態付きの信頼条件は従前の
信頼条件と対象の条件から得る（`Builtins.legacyStatefulCore`）。したがって、構成の主定理から、旧の模型の進行・保存・
エフェクトの健全性・対象健全性を同じ前提で取り出せる（`ProgramGuarantees.legacy_*`）。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 公開の言明の束 -/

/-- ラムダ名を条件に含めない閉じ方から、構成のエフェクトの健全性の同じ二条件を得る。名前の整形式は型付けから供給し、
範囲閉性は別に要求する。 -/
theorem config_effect_soundness_noLamNames (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (q : Closure) (a : Ty) (hq : ClosureTy P B StoreTy.empty [] none q a Eff.empty)
    (had : q.Adequate σ) (hc : q.ClosedNoLamNames 0)
    (hp : InitialPrepared P B σ (.run q [] Store.empty)) (hranges : q.RangesClosed) :
    ∀ evs c, ConfigSteps P B σ reply (Config.initial q) evs c →
      (∀ ev c', ¬ ConfigStep P B σ reply c (some ev) c') ∧ ¬ UnhandledOp c.state :=
  config_effect_soundness P B σ reply hP hPB hdecl hB q a hq
    (StartCondition.of_typed_noLamNames hq had hc hp hranges)

/-- プログラム全体の検査と状態付きの信頼条件を供給した後の、同じ P/B/σ/応答表での主定理の結論。開始・応答の選択・
環境の条件は各欄に残す。 -/
structure ProgramGuarantees (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop where
  progress : ∀ c, ConfigTy P B σ c → c.state.Final ∨ ∃ l c', ConfigStep P B σ reply c l c'
  preservation : ∀ c l c', ConfigTy P B σ c → ConfigStep P B σ reply c l c' → ConfigTy P B σ c'
  steps_preservation : ∀ c evs c', ConfigTy P B σ c → ConfigSteps P B σ reply c evs c' → ConfigTy P B σ c'
  step_sound : ∀ (oracle : StatefulOracle) (externalOracle : ExternalOracle) (fresh : Store → Nat),
    ConfigStepSelection B reply oracle externalOracle fresh →
    ∀ c l c', ConfigTy P B σ c → configStep P B σ oracle externalOracle fresh c = some (l, c') →
      ConfigStep P B σ reply c l c'
  initial_typing : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
    ConfigTyE P B σ ε (Config.initial q)
  effect_soundness : ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
    ∀ evs c, ConfigSteps P B σ reply (Config.initial q) evs c →
      (∀ ev c', ¬ ConfigStep P B σ reply c (some ev) c') ∧ ¬ UnhandledOp c.state
  effect_soundness_resources : ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty →
    StartCondition P B σ q → ∀ evs c, ConfigSteps P B σ reply (Config.initial q) evs c →
      evs = [] ∧ c.resources = ResourceState.empty
  step_target_sound : ∀ Eb c c' b ws o obs, ConfigTyE P B σ Eb c →
    ConfigStep P B σ reply c (some (.io b ws o obs)) c' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t
  reachable_target_sound : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
    ∀ evs c c' b ws o obs, ConfigSteps P B σ reply (Config.initial q) evs c →
      ConfigStep P B σ reply c (some (.io b ws o obs)) c' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t
  reachable_target_sound_event : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε →
    StartCondition P B σ q →
    ∀ evs c c' ev, ConfigSteps P B σ reply (Config.initial q) evs c → ConfigStep P B σ reply c (some ev) c' →
      ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
        Eff.Allows σ B.effKind ε l t
  effect_soundness_noLamNames : ∀ q a,
    ClosureTy P B StoreTy.empty [] none q a Eff.empty → q.Adequate σ → q.ClosedNoLamNames 0 →
    InitialPrepared P B σ (.run q [] Store.empty) → q.RangesClosed → ∀ evs c,
    ConfigSteps P B σ reply (Config.initial q) evs c →
      (∀ ev c', ¬ ConfigStep P B σ reply c (some ev) c') ∧ ¬ UnhandledOp c.state
  return_meaning : ∀ q A e, ClosureTy P B StoreTy.empty [] none q A e → StartCondition P B σ q →
    ∀ evs c v, ConfigSteps P B σ reply (Config.initial q) evs c → c.state.NormalReturn v →
      Ty.Annotation P [] [] A ∧ ValueMeaning P (fun _ => none) A v

/-- 主定理の各前提を、同じ P/B/応答表について一度供給する。 -/
theorem program_guarantees {P : Program} {B : Builtins} {reply : Builtins.StatefulResponses}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (σ : PathEnv) : ProgramGuarantees P B σ reply where
  progress := config_progress P B σ reply hP hPB hdecl hB
  preservation := config_preservation P B σ reply hP hPB hdecl hB
  steps_preservation := config_steps_preservation P B σ reply hP hPB hdecl hB
  step_sound := fun oracle externalOracle fresh hsel =>
    config_step_sound P B σ reply oracle externalOracle fresh hP hPB hB hsel
  initial_typing := fun _ _ _ hq hstart => config_initial_typing hP hPB hB.toCoreAssumptions hq hstart
  effect_soundness := config_effect_soundness P B σ reply hP hPB hdecl hB
  effect_soundness_resources := fun _ _ hq hstart =>
    config_effect_soundness_resources hP hPB hdecl hB hq hstart
  step_target_sound := config_step_target_sound P B σ reply hP hPB hdecl hB
  reachable_target_sound := config_reachable_target_sound P B σ reply hP hPB hdecl hB
  reachable_target_sound_event := config_reachable_target_sound_event P B σ reply hP hPB hdecl hB
  effect_soundness_noLamNames := config_effect_soundness_noLamNames P B σ reply hP hPB hdecl hB
  return_meaning := config_return_meaning P B σ reply hP hPB hdecl hB

/-! ## 資源を扱わない旧の模型の埋込み -/

/-- 旧の模型の応答を、資源表を保つ状態付きの応答として読む応答表。資源関数の応答を持たず、IO は旧の応答、自動解放は
旧の解放の結果を `.released` として返す。 -/
def Builtins.legacyResponses (B : Builtins) : Builtins.StatefulResponses where
  resourceResponse := fun _ _ _ _ _ _ _ _ _ => False
  ioResponse := fun b ts es ws R out obs R' => B.ioResponse b ts es ws out obs ∧ R' = R
  releaseResponse := fun v R out R' => R' = R ∧ ∃ err, out = .released err ∧ B.releaseResponse v err

/-- 旧の関係の一段は、`legacyResponses` の下で、同じラベルと同じ資源表の構成の一段になる。純粋な区分の組込みの段には、
資源の正規鍵がないことを使う。 -/
theorem ConfigStep.of_legacy {P B σ s label s' R} (pure : B.PureResourceFree)
    (step : Step P B σ s label s') :
    ConfigStep P B σ B.legacyResponses (s, R) label (s', R) := by
  have copy := step
  cases step with
  | E_IO view sig kind noHandler response => exact .E_IO view sig kind noHandler ⟨response, rfl⟩
  | E_IOErr view sig kind noHandler response => exact .E_IOErr view sig kind noHandler ⟨response, rfl⟩
  | E_Exit view sig kind noHandler response => exact .E_Exit view sig kind noHandler ⟨response, rfl⟩
  | E_Release view response => exact .E_Release (out := .released none) view ⟨rfl, none, rfl, response⟩
  | E_RelErr view response => exact .E_Release (out := .released (some _)) view ⟨rfl, _, rfl, response⟩
  | E_EscRel view response => exact .E_EscRel (out := .released none) view ⟨rfl, none, rfl, response⟩
  | E_EscRelErr view response => exact .E_EscRel (out := .released (some _)) view ⟨rfl, _, rfl, response⟩
  | E_ErrRel response => exact .E_ErrRel (out := .released none) ⟨rfl, none, rfl, response⟩
  | E_ErrRelErr response => exact .E_ErrRel (out := .released (some _)) ⟨rfl, _, rfl, response⟩
  | E_ExitRel response => exact .E_ExitRel (out := .released none) ⟨rfl, none, rfl, response⟩
  | E_ExitRelErr response => exact .E_ExitRel (out := .released (some _)) ⟨rfl, _, rfl, response⟩
  | _ => exact ConfigStep.of_step pure (by simp [Event.Ordinary]) copy

/-- `legacyResponses` の下の構成の一段は、旧の関係の同じラベルの一段であり、資源表を変えない。 -/
theorem ConfigStep.to_legacy {P B σ c label c'}
    (step : ConfigStep P B σ B.legacyResponses c label c') :
    Step P B σ c.state label c'.state ∧ c'.resources = c.resources := by
  cases step with
  | E_Ordinary _ old => exact ⟨old, rfl⟩
  | E_InternalPrim _ _ _ old => exact ⟨old, rfl⟩
  | E_Prim view sig kind _ response => exact ⟨.E_Prim view sig kind response, rfl⟩
  | E_Err view sig kind _ response => exact ⟨.E_Err view sig kind response, rfl⟩
  | E_ResourceClose _ _ _ _ response => exact False.elim response
  | E_ResourceCloseErr _ _ _ _ response => exact False.elim response
  | E_ResourceRequest _ _ _ _ response => exact False.elim response
  | E_ResourceRequestErr _ _ _ _ response => exact False.elim response
  | E_IO view sig kind noHandler response =>
    obtain ⟨old, same⟩ := response
    exact ⟨.E_IO view sig kind noHandler old, same⟩
  | E_IOErr view sig kind noHandler response =>
    obtain ⟨old, same⟩ := response
    exact ⟨.E_IOErr view sig kind noHandler old, same⟩
  | E_Exit view sig kind noHandler response =>
    obtain ⟨old, same⟩ := response
    exact ⟨.E_Exit view sig kind noHandler old, same⟩
  | E_OpPrim view sig kind split found fresh => exact ⟨.E_OpPrim view sig kind split found fresh, rfl⟩
  | E_Use view => exact ⟨.E_Use view, rfl⟩
  | E_Release view response =>
    obtain ⟨same, err, rfl, old⟩ := response
    cases err with
    | none => exact ⟨.E_Release view old, same⟩
    | some r => exact ⟨.E_RelErr view old, same⟩
  | E_EscRel view response =>
    obtain ⟨same, err, rfl, old⟩ := response
    cases err with
    | none => exact ⟨.E_EscRel view old, same⟩
    | some r => exact ⟨.E_EscRelErr view old, same⟩
  | E_ErrRel response =>
    obtain ⟨same, err, rfl, old⟩ := response
    cases err with
    | none => exact ⟨.E_ErrRel old, same⟩
    | some r => exact ⟨.E_ErrRelErr old, same⟩
  | E_ExitRel response =>
    obtain ⟨same, err, rfl, old⟩ := response
    cases err with
    | none => exact ⟨.E_ExitRel old, same⟩
    | some r => exact ⟨.E_ExitRelErr old, same⟩
  | E_Resume view cell => exact ⟨.E_Resume view cell, rfl⟩
  | E_ResumeErr view cell => exact ⟨.E_ResumeErr view cell, rfl⟩
  | E_Drop view cell => exact ⟨.E_Drop view cell, rfl⟩
  | E_DropRel view cell => exact ⟨.E_DropRel view cell, rfl⟩
  | E_EscDrop view cell => exact ⟨.E_EscDrop view cell, rfl⟩
  | E_EscDropRel view cell => exact ⟨.E_EscDropRel view cell, rfl⟩
  | E_ErrDrop cell => exact ⟨.E_ErrDrop cell, rfl⟩
  | E_ErrDropRel cell => exact ⟨.E_ErrDropRel cell, rfl⟩
  | E_ExitDrop cell => exact ⟨.E_ExitDrop cell, rfl⟩
  | E_ExitDropRel cell => exact ⟨.E_ExitDropRel cell, rfl⟩

/-- 旧の関係の有限列は、`legacyResponses` の下で、同じ事象列と同じ資源表の構成の有限列になる。 -/
theorem ConfigSteps.of_legacy {P B σ s evs s' R} (pure : B.PureResourceFree)
    (steps : Steps P B σ s evs s') :
    ConfigSteps P B σ B.legacyResponses (s, R) evs (s', R) := by
  induction steps with
  | nil => exact .nil
  | cons step _ ih => exact .cons (ConfigStep.of_legacy pure step) ih

/-- `legacyResponses` の下の構成の有限列は、旧の関係の同じ事象列の有限列であり、資源表を変えない。 -/
theorem ConfigSteps.to_legacy {P B σ c evs c'}
    (steps : ConfigSteps P B σ B.legacyResponses c evs c') :
    Steps P B σ c.state evs c'.state ∧ c'.resources = c.resources := by
  induction steps with
  | nil => exact ⟨.nil, rfl⟩
  | cons step _ ih =>
    obtain ⟨old, same⟩ := step.to_legacy
    exact ⟨.cons old ih.1, ih.2.trans same⟩

/-- 資源を扱わない旧の模型の表は、`legacyResponses` について状態付きの信頼条件を満たす。条件は、従前の信頼条件と
対象の条件、署名を持つ名前が資源の正規鍵でないこと、専用の二区分を持たないこと、資源の不透明型が四資源の型でない
ことである。 -/
theorem Builtins.legacyStatefulCore {P : Program} {B : Builtins}
    (core : B.CoreAssumptions P) (targets : B.TargetAgreement P)
    (unclassified : ∀ b s, B.sig b = some s → ResourceOperation.lookup b = none)
    (kinds : B.LegacyKinds)
    (noKind : ∀ o, B.isResource o = true → ∀ kind : ResourceKind, o ≠ kind.opaqueName) :
    B.StatefulCoreAssumptions P B.legacyResponses where
  toCoreAssumptions := core
  resource_kind := by
    intro b s sig
    rw [unclassified b s sig]
    exact kinds b s sig
  resource_shape := by
    intro b s fn sig key
    rw [unclassified b s sig] at key
    cases key
  statefulResponses := {
    resource_exists := by
      intro Ψ b sg ts es rs ws a e R fn _ sig key _ _
      rw [unclassified b sg sig] at key
      cases key
    resource_valid := by
      intro Ψ b sg ts es rs ws a e R out err R' _ sig _ _ response
      exact False.elim response
    io_exists := by
      intro Ψ b sg ts es rs ws a e R _ sig kind args _
      have key := unclassified b sg sig
      obtain ⟨out, obs, R', lifted⟩ :=
        core.responses.nonResourceIO_exists B.legacyResponses R key sig kind args
      exact ⟨out, obs, R', (Builtins.StatefulResponses.withNonResourceIO_iff key).mp lifted⟩
    io_valid := by
      intro Ψ b sg ts es rs ws a e R out obs R' _ sig args wf response
      have key := unclassified b sg sig
      have lifted : (B.legacyResponses.withNonResourceIO B).ioResponse b ts es ws R out obs R' :=
        (Builtins.StatefulResponses.withNonResourceIO_iff key).mpr response
      simpa only [key] using
        core.responses.nonResourceIO_valid core.toNormalRangeAssumptions targets key sig args wf lifted
    release_exists := by
      intro Ψ v o R _ typed resource _
      obtain ⟨err, released⟩ := core.release_exists Ψ v o typed resource
      exact ⟨.released err, R, rfl, err, rfl, released⟩
    release_valid := by
      intro Ψ v o R out R' _ typed resource wf response
      obtain ⟨same, err, result, released⟩ := response
      subst same
      exact ⟨Or.inr ⟨noKind o resource, rfl, err, result, released⟩, wf⟩ }

namespace ProgramGuarantees

variable {P : Program} {B : Builtins} {σ : PathEnv}

/-- 構成の進行から、旧の模型の進行を得る。旧の状態に空の資源表を添えて構成の進行を適用し、遷移を旧の関係へ戻す。 -/
theorem legacy_progress (g : ProgramGuarantees P B σ B.legacyResponses) :
    ∀ s, StateTy P B σ s → s.Final ∨ ∃ l s', Step P B σ s l s' := by
  intro s hs
  rcases g.progress (s, ResourceState.empty) ⟨hs, ResourceWF.empty P B⟩ with final | ⟨l, c', step⟩
  · exact .inl final
  · exact .inr ⟨l, c'.state, step.to_legacy.1⟩

/-- 構成の保存から、旧の模型の保存を得る。 -/
theorem legacy_preservation (g : ProgramGuarantees P B σ B.legacyResponses) (pure : B.PureResourceFree) :
    ∀ s l s', StateTy P B σ s → Step P B σ s l s' → StateTy P B σ s' := fun s l s' hs step =>
  (g.preservation (s, ResourceState.empty) l (s', ResourceState.empty) ⟨hs, ResourceWF.empty P B⟩
    (ConfigStep.of_legacy pure step)).1

/-- 構成の有限列の保存から、旧の模型の有限列の保存を得る。 -/
theorem legacy_steps_preservation (g : ProgramGuarantees P B σ B.legacyResponses)
    (pure : B.PureResourceFree) :
    ∀ s evs s', StateTy P B σ s → Steps P B σ s evs s' → StateTy P B σ s' := fun s evs s' hs steps =>
  (g.steps_preservation (s, ResourceState.empty) evs (s', ResourceState.empty) ⟨hs, ResourceWF.empty P B⟩
    (ConfigSteps.of_legacy pure steps)).1

/-- 構成のエフェクトの健全性から、旧の模型のエフェクトの健全性を得る。 -/
theorem legacy_effect_soundness (g : ProgramGuarantees P B σ B.legacyResponses)
    (pure : B.PureResourceFree) :
    ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
      ∀ evs s, Steps P B σ (.run q [] Store.empty) evs s →
        (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s := by
  intro q a hq hstart evs s steps
  obtain ⟨silent, unhandled⟩ :=
    g.effect_soundness q a hq hstart evs (s, ResourceState.empty) (ConfigSteps.of_legacy pure steps)
  exact ⟨fun ev s' step => silent ev (s', ResourceState.empty) (ConfigStep.of_legacy pure step), unhandled⟩

/-- 構成の一段の対象健全性から、旧の模型の一段の対象健全性を得る。旧の言明の `TargetAgreement` と `σ.Valid` は
使わない。 -/
theorem legacy_step_target_sound (g : ProgramGuarantees P B σ B.legacyResponses)
    (pure : B.PureResourceFree) :
    ∀ Eb s s' b ws o obs, StateTyE P B σ Eb s → Step P B σ s (some (.io b ws o obs)) s' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t :=
  fun Eb s s' b ws o obs h step =>
    g.step_target_sound Eb (s, ResourceState.empty) (s', ResourceState.empty) b ws o obs
      ⟨h, ResourceWF.empty P B⟩ (ConfigStep.of_legacy pure step)

/-- 構成の到達先の対象健全性から、旧の模型の到達先の対象健全性を得る。 -/
theorem legacy_reachable_target_sound (g : ProgramGuarantees P B σ B.legacyResponses)
    (pure : B.PureResourceFree) :
    ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs s s' b ws o obs, Steps P B σ (.run q [] Store.empty) evs s →
        Step P B σ s (some (.io b ws o obs)) s' →
        ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t :=
  fun q a ε hq hstart evs s s' b ws o obs steps step =>
    g.reachable_target_sound q a ε hq hstart evs (s, ResourceState.empty) (s', ResourceState.empty) b ws o obs
      (ConfigSteps.of_legacy pure steps) (ConfigStep.of_legacy pure step)

end ProgramGuarantees

/-- 資源を扱わない旧の模型の表について、構成の主定理だけから旧の進行・保存・エフェクトの健全性・対象健全性を得る。 -/
theorem nonresource_guarantees {P : Program} {B : Builtins}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (core : B.CoreAssumptions P) (targets : B.TargetAgreement P)
    (unclassified : ∀ b s, B.sig b = some s → ResourceOperation.lookup b = none)
    (kinds : B.LegacyKinds)
    (noKind : ∀ o, B.isResource o = true → ∀ kind : ResourceKind, o ≠ kind.opaqueName) (σ : PathEnv) :
    ProgramGuarantees P B σ B.legacyResponses ∧
    (∀ s, StateTy P B σ s → s.Final ∨ ∃ l s', Step P B σ s l s') ∧
    (∀ s l s', StateTy P B σ s → Step P B σ s l s' → StateTy P B σ s') ∧
    (∀ s evs s', StateTy P B σ s → Steps P B σ s evs s' → StateTy P B σ s') ∧
    (∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
      ∀ evs s, Steps P B σ (.run q [] Store.empty) evs s →
        (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s) ∧
    (∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs s s' b ws o obs, Steps P B σ (.run q [] Store.empty) evs s →
        Step P B σ s (some (.io b ws o obs)) s' →
        ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t) := by
  have hB := Builtins.legacyStatefulCore core targets unclassified kinds noKind
  have pure : B.PureResourceFree := fun b s sig _ => unclassified b s sig
  have g := program_guarantees hP hPB hdecl hB σ
  exact ⟨g, g.legacy_progress, g.legacy_preservation pure, g.legacy_steps_preservation pure,
    g.legacy_effect_soundness pure, g.legacy_reachable_target_sound pure⟩

/-- 資源を持たない旧の模型 `ExternalModels.model` は、埋込みの条件を満たす。 -/
example {P} (hP : P.WellFormed) (hPB : P.WellTyped (ExternalModels.model P))
    (hd : P.EffectsOk (ExternalModels.model P)) (σ : PathEnv) :
    ProgramGuarantees P (ExternalModels.model P) σ (ExternalModels.model P).legacyResponses :=
  (nonresource_guarantees hP hPB hd (ExternalModels.model_core P) (ExternalModels.model_scope P).toTargetAgreement
    (fun _ _ => ScopeModels.model_sig_unclassified) Model.legacyKinds
    (fun _ resource => Bool.noConfusion resource) σ).1

/-- 旧の抽象資源 `File.Handle` だけを持つ旧の模型 `ExternalModels.targets` も、埋込みの条件を満たす。 -/
example {P} (decls : ScopeDeclarations.HasFile P) (hP : P.WellFormed)
    (hPB : P.WellTyped (ExternalModels.targets P)) (hd : P.EffectsOk (ExternalModels.targets P)) (σ : PathEnv) :
    ProgramGuarantees P (ExternalModels.targets P) σ (ExternalModels.targets P).legacyResponses := by
  refine (nonresource_guarantees hP hPB hd (ExternalModels.targets_core P decls)
    (ExternalModels.targets_scope P decls).toTargetAgreement
    (fun _ _ => ScopeModels.targets_sig_unclassified) ModelTargets.legacyKinds ?_ σ).1
  intro o resource kind
  rw [ScopeModels.targets_resource_name resource]
  cases kind <;> decide

/-- 専用の close の区分を持つ表は、旧の模型の埋込みの条件 `LegacyKinds` を満たさない。完成表の資源関数は埋込みの
範囲の外であり、構成の主定理が直接扱う。 -/
example {B : Builtins} {sg : PrimSig} (sig : B.sig "File.closeReader" = some sg)
    (kind : sg.kind = .resourceClose) : ¬ B.LegacyKinds :=
  fun legacy => (legacy _ _ sig).1 kind

end
end Benitoite.Release.Refinement
