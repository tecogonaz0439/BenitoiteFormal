import Benitoite.Release.Refinement.MainStepSound
import Benitoite.Release.Refinement.MainTargets
import Benitoite.Release.Refinement.StartLamNames
import Benitoite.Release.Refinement.Model

/-! # 構成の保存と、資源表を読まない旧の関係の補題

設計書 01-12「Properties to verify」の性質 2 のうち、資源表を含む構成（`Config`）の一段と有限列の保存を
`ConfigPreservationStatement`・`ConfigStepsPreservationStatement` として述べ、`FiniteStepPreservation` の
`ConfigTy.step_preserved`・`ConfigTy.steps_preserved` で閉じる。開始の構成の型付けは `config_initial_typing` である。

`legacy_` で始まる定理は、資源表を持たない旧の関係 `Step`・`Steps` についての補題である。公開の主定理ではない。
構成の遷移は、資源表に依らない状態の一段を旧の関係から作る（`ConfigStep.E_Ordinary`・`E_InternalPrim`）ので、
構成の主定理の証明と、資源を扱わない旧の模型の埋込み（`MainConfigTheorems`）がこれらを使う。旧の進行は、専用の
二区分を持たない表（`Builtins.LegacyKinds`）に限る。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 構成の一段の保存。型が付いた構成から遷移した先の構成も、資源表の整形式を含めて型が付く。 -/
def ConfigPreservationStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ c l c', ConfigTy P B σ c → ConfigStep P B σ reply c l c' → ConfigTy P B σ c'

/-- 構成の有限列の保存。 -/
def ConfigStepsPreservationStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ c evs c', ConfigTy P B σ c → ConfigSteps P B σ reply c evs c' → ConfigTy P B σ c'

/-- 構成の一段の保存の証明。 -/
theorem config_preservation (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigPreservationStatement P B σ reply := by
  intro hP hPB hdecl hB c l c' hc step
  exact ConfigTy.step_preserved hP hPB hdecl hB hc step

/-- 構成の有限列の保存の証明。 -/
theorem config_steps_preservation (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigStepsPreservationStatement P B σ reply := by
  intro hP hPB hdecl hB c evs c' hc steps
  exact ConfigTy.steps_preserved hP hPB hdecl hB hc steps

/-- 旧の関係の保存。型が付いた状態から旧の関係で遷移した先の状態も型が付く。 -/
theorem legacy_preservation (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P →
      ∀ s l s', StateTy P B σ s → Step P B σ s l s' → StateTy P B σ s' := by
  intro hP hPB hdecl hB s l s' hs hst
  obtain ⟨hσ,Eb,hEb,h⟩ := hs
  exact ⟨hσ,Eb,hEb,h.step_preserved hP hPB hdecl hB hσ hst⟩

/-- 旧の関係の有限列の保存。 -/
theorem legacy_steps_preservation (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P →
      ∀ s evs s', StateTy P B σ s → Steps P B σ s evs s' → StateTy P B σ s' := by
  intro hP hPB hdecl hB s evs s' hs hst
  obtain ⟨hσ,Eb,hEb,h⟩ := hs
  exact ⟨hσ,Eb,hEb,h.steps_preserved hP hPB hdecl hB hσ hst⟩

/-- 旧の関係の進行。専用の二区分を持たない表で、型が付いた状態は終端であるか、旧の関係の遷移を持つ。 -/
theorem legacy_progress (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P → B.LegacyKinds →
      ∀ s, StateTy P B σ s → s.Final ∨ ∃ l s', Step P B σ s l s' := by
  intro hP hPB hdecl hB legacy s hs
  obtain ⟨hσ,Eb,hEb,h⟩ := hs
  exact h.progress hP hPB hdecl hB legacy hσ hEb

/-- 旧の実行関数の健全性。選択の条件を満たす旧の実行関数が型が付いた状態について返す遷移は、旧の関係の遷移である。 -/
theorem legacy_step_sound (P : Program) (B : Builtins) (σ : PathEnv) (oracle : Oracle)
    (externalOracle : ExternalOracle) (rel : Val → Option ErrKind) (fresh : Store → Nat) :
    P.WellFormed → P.WellTyped B → B.CoreAssumptions P → StepSelection B oracle externalOracle rel fresh →
      ∀ s l s', StateTy P B σ s → step P B σ oracle externalOracle rel fresh s = some (l, s') →
        Step P B σ s l s' := by
  intro hP hPB hB hsel s l s' hs hstep
  obtain ⟨_,Eb,_,h⟩ := hs
  exact h.step_sound hP hPB hB hsel hstep

/-- 開始の状態の型付け。開始の閉包の効果を継続の末尾に固定する。開始の構成の型付け `config_initial_typing` の
状態の成分である。 -/
theorem state_initial_typing (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → B.CoreAssumptions P →
      ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
        StateTyE P B σ ε (.run q [] Store.empty) := by
  intro _ _ _ q a ε hq hstart
  have ha := hq.annotation
  exact ⟨StoreTy.empty,none,a,a,ε,ε,StoreOk.empty P B σ,hq,⟨fun _ h => h,fun _ h => h⟩,
    .K_Empty ⟨fun _ h => h,fun _ h => h⟩ ⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩,
    hstart.adequate,hstart.closed,(by intro f hf; cases hf),(by intro l c h; cases h),
    ⟨hstart.rangesClosed,Cont.rangesClosed_nil,Store.rangesClosed_empty⟩⟩

/-- 開始の構成は、閉包の効果を継続の末尾に持ち、資源表は空である。 -/
theorem config_initial_typing {P B σ q a e}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (typed : ClosureTy P B StoreTy.empty [] none q a e) (start : StartCondition P B σ q) :
    ConfigTyE P B σ e (Config.initial q) :=
  ConfigTyE.initial (state_initial_typing P B σ hP hPB hB q a e typed start)

/-- 旧の関係の一段の対象健全性。継続の末尾に効果 Eb を固定した状態の IO の事象の観測の対象は、その操作の名前の
Eb の原子が σ の下で許す。 -/
theorem legacy_step_target_sound (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P → B.TargetAgreement P → σ.Valid →
      ∀ Eb s s' b ws o obs, StateTyE P B σ Eb s → Step P B σ s (some (.io b ws o obs)) s' →
        ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t := by
  intro hP hPB hdecl hB ht _ Eb s s' b ws o obs h hst
  exact h.io_target_sound hP hPB hdecl hB ht hst

/-- 旧の関係の到達先の対象健全性。 -/
theorem legacy_reachable_target_sound (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P → B.TargetAgreement P →
      ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
        ∀ evs s s' b ws o obs, Steps P B σ (.run q [] Store.empty) evs s →
          Step P B σ s (some (.io b ws o obs)) s' →
          ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t := by
  intro hP hPB hdecl hB ht q a ε hq hstart evs s s' b ws o obs hsteps hst
  have hσ := hstart.prepared.ready.1
  have h0 := state_initial_typing P B σ hP hPB hB q a ε hq hstart
  exact legacy_step_target_sound P B σ hP hPB hdecl hB ht hσ ε s s' b ws o obs
    (h0.steps_preserved hP hPB hdecl hB hσ hsteps) hst

/-- 旧の関係の到達先の対象健全性の、事象の種類によらない形。 -/
theorem legacy_reachable_target_sound_event (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P → B.TargetAgreement P →
      ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
        ∀ evs s s' ev, Steps P B σ (.run q [] Store.empty) evs s → Step P B σ s (some ev) s' →
          ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
            Eff.Allows σ B.effKind ε l t := by
  intro hP hPB hdecl hB ht q a ε hq hstart evs s s' ev hsteps hst t htm
  cases ev with
  | io b ws o obs =>
    obtain ⟨e,l,hsig,hop,hall⟩ :=
      legacy_reachable_target_sound P B σ hP hPB hdecl hB ht q a ε hq hstart evs s s' b ws o obs hsteps hst
    exact ⟨b,ws,o,obs,e,l,rfl,hsig,hop,hall t htm⟩
  | release v r => simp [Event.targets] at htm
  | pathBases b ρ => simp [Event.targets] at htm

/-- 具体の表の型付きの状態について、旧の関係の進行・保存・実行関数の健全性を同時に適用する。実行関数は合成表と空の
場所の選択（`Builtins.selected_stepSelection`）を使う。 -/
example : ∃ P B σ s, StateTy P B σ s ∧ (s.Final ∨ ∃ l s', Step P B σ s l s') ∧
    ∀ l s', step P B σ B.selectOracle B.selectExternal B.selectRelease Store.selectFresh s = some (l,s') →
      Step P B σ s l s' ∧ StateTy P B σ s' := by
  obtain ⟨P,B,σ,source,_,hP,hPB,hdecl,hB,legacy,hσ,hs,_,_⟩ := concrete_finite_preservation
  have hty : StateTy P B σ source := ⟨hσ,Eff.empty,⟨rfl,fun _ h => by cases h⟩,hs⟩
  refine ⟨P,B,σ,source,hty,legacy_progress P B σ hP hPB hdecl hB legacy source hty,fun l s' hstep => ?_⟩
  have hst := legacy_step_sound P B σ _ _ _ _ hP hPB hB (B.selected_stepSelection) source l s' hty hstep
  exact ⟨hst,legacy_preservation P B σ hP hPB hdecl hB source l s' hty hst⟩

/-- 単位の値を返す閉包から始める状態は、起点の範囲を何も辿らない。 -/
private theorem unit_start_ready {P B} {σ : PathEnv} (hσ : σ.Valid) :
    σ.Ready P B (.run (Closure.pure (.ret (.const .unit))) [] Store.empty) := by
  refine ⟨hσ,fun r hr => ?_⟩
  have inv : ∀ {n}, PreparationNode.Reachable P B
      (.state (.run (Closure.pure (.ret (.const .unit))) [] Store.empty)) n →
      n = .state (.run (Closure.pure (.ret (.const .unit))) [] Store.empty) ∨
      n = .closure (Closure.pure (.ret (.const .unit))) ∨ n = .capture Capture.empty ∨
      n = .comp (.ret (.const .unit)) ∨ n = .val (.const .unit) := by
    intro n h
    induction h with
    | root => exact .inl rfl
    | child _ hc ih =>
      rcases ih with rfl | rfl | rfl | rfl | rfl
      · rcases hc with rfl | ⟨f,hf,_⟩ | ⟨l,c,hl,_⟩
        · exact .inr (.inl rfl)
        · cases hf
        · cases hl
      · rcases hc with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
      · obtain ⟨v,hv,_⟩ := hc
        cases hv
      · cases hc
        exact .inr (.inr (.inr (.inr rfl)))
      · cases hc
  cases hr with
  | base h => rcases inv h with h | h | h | h | h <;> cases h
  | secrets h => rcases inv h with h | h | h | h | h <;> cases h

/-- 開始の条件を満たす閉包がある。具体の表で、単位の値を返す閉包は、ラムダ名の整形式を外した閉じ方から開始の
条件を満たし、開始の状態は型が付く。 -/
example : ∃ P B σ q a, P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧ B.CoreAssumptions P ∧
    ClosureTy P B StoreTy.empty [] none q a Eff.empty ∧ StartCondition P B σ q ∧
    StateTyE P B σ Eff.empty (.run q [] Store.empty) := by
  obtain ⟨P,B,σ,_,_,hP,hPB,hdecl,hB,_,hσ,_⟩ := concrete_finite_preservation
  have ha : Ty.Annotation P [] [] (.base .unit) := ⟨trivial,trivial,trivial⟩
  have hm : HasTypeC P B StoreTy.empty [] [] [] none (.ret (.const .unit)) (.base .unit) Eff.empty :=
    .C_Return (.V_Const (c := .unit) (by trivial))
  have hq := ClosureTy.pure hm ha.done_empty (by intro r hr; cases hr) rfl (by intro r hr; cases hr)
  have hp : InitialPrepared P B σ (.run (Closure.pure (.ret (.const .unit))) [] Store.empty) :=
    ⟨unit_start_ready hσ⟩
  have hstart := StartCondition.of_noLamNames hm trivial trivial hp trivial
  exact ⟨P,B,σ,_,_,hP,hPB,hdecl,hB,hq,hstart,state_initial_typing P B σ hP hPB hB _ _ _ hq hstart⟩

/-- 宣言を持たないプログラム。 -/
private def emptyProgram : Program where
  defs := fun _ => none
  cons := fun _ => none
  ops := fun _ => none
  effects := fun _ => none
  classes := fun _ => none
  impls := fun _ => none

/-- 参照二行と起点発行一行の表と、宣言を持たないプログラムは、到達先の対象健全性の前提をすべて同時に満たし、
単位の値を返す閉包から始めた実行に定理を適用できる。開始の条件は、閉包の型付けとラムダ名の整形式を外した閉じ方から
得る。 -/
example : ∃ (P : Program) (B : Builtins) (σ : PathEnv) (q : Closure) (a : Ty),
    P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧ B.CoreAssumptions P ∧ B.TargetAgreement P ∧
    ClosureTy P B StoreTy.empty [] none q a Eff.empty ∧ StartCondition P B σ q ∧
    ∀ evs s s' b ws o obs, Steps P B σ (.run q [] Store.empty) evs s →
      Step P B σ s (some (.io b ws o obs)) s' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eff.empty l t := by
  let σ : PathEnv := ⟨[],[],[],none,none,none⟩
  have hσ : σ.Valid := by simp [PathEnv.Valid,σ,Scope.Domain.PathWordWF]
  have hP : emptyProgram.WellFormed :=
    ⟨(by intro f d h; cases h),(by intro c cd h; cases h),(by intro o od h; cases h),
      (by intro cl cd h; cases h),(by intro i id h; cases h),(by intro d info h; cases h),
      ⟨by simp [emptyProgram],by intro key decl h; cases h⟩,rfl⟩
  have hPB : emptyProgram.WellTyped Model.builtins :=
    ⟨⟨(by intro d info h; cases h),(by intro c cd h; cases h)⟩,⟨by simp [emptyProgram],by intro key decl h; cases h⟩,
      (by intro f d h; cases h),(by intro i id h; cases h)⟩
  have hdecl : emptyProgram.EffectsOk Model.builtins :=
    ⟨by intro l os o h; simp [emptyProgram] at h,by intro o od h; simp [emptyProgram] at h,
      by intro l os h; simp [emptyProgram] at h⟩
  have hB : Model.builtins.CoreAssumptions emptyProgram :=
    (Model.scopeConditions emptyProgram).core
      ⟨by intro _ _ _ _ _ _ _ _ _ _ h; simp [Program.externalFunction,emptyProgram] at h,
        by intro _ _ _ _ _ _ _ _ h; simp [Program.externalFunction,emptyProgram] at h,
        by intro _ _ _ _ _ _ _ _ _ _ h; simp [Program.externalFunction,emptyProgram] at h⟩
      (by intro Ψ v o _ h; cases h) (Model.normalRanges emptyProgram)
  have ht := Model.targetAgreement emptyProgram
  have ha : Ty.Annotation emptyProgram [] [] (.base .unit) := ⟨trivial,trivial,trivial⟩
  have hm : HasTypeC emptyProgram Model.builtins StoreTy.empty [] [] [] none (.ret (.const .unit))
      (.base .unit) Eff.empty := .C_Return (.V_Const (c := .unit) (by trivial))
  have hq := ClosureTy.pure hm ha.done_empty (by intro r hr; cases hr) rfl (by intro r hr; cases hr)
  have hstart := StartCondition.of_typed_noLamNames (σ := σ) hq ⟨trivial,trivial⟩ trivial ⟨unit_start_ready hσ⟩ ⟨trivial,trivial⟩
  exact ⟨emptyProgram,Model.builtins,σ,_,_,hP,hPB,hdecl,hB,ht,hq,hstart,
    fun evs s s' b ws o obs hs hst =>
      legacy_reachable_target_sound _ _ σ hP hPB hdecl hB ht _ _ _ hq hstart evs s s' b ws o obs hs hst⟩

end
end Benitoite.Release.Refinement
