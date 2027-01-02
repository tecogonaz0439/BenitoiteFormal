import Benitoite.Release.Refinement.StandardModelComposedRows
import Benitoite.Release.Refinement.MainConfigTheorems
import Benitoite.Release.Refinement.ExternalModelComposition

/-! # 利用者のプログラムへの主定理の適用

宣言の一覧、標準の宣言の包含、追加宣言の検査と仮定側の表の契約・応答の契約から、完成した同じ表と同じ応答表で、資源表を
含む構成の主定理の束 `ProgramGuarantees`（`MainConfigTheorems`）を適用する（設計書 01-12「Properties to verify」、07-04
「Correspondence with 01-12」）。開始・応答の選択・環境の条件は各欄に残す。

`LegacyProgramGuarantees` は、資源表を持たない旧の関係 `Step`・`Steps` についての結論の束である。公開の主定理ではない。
表層の検査の受理から完成表へ至る系（`SurfaceLibrary` とその例）と区間の報告の接続（`IntervalReport`）が、構成の束への
切り替えまでこの束を読む。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 旧の関係の結論の束。プログラム全体の検査と状態を持たない応答の信頼条件を供給した後の、同じ P/B/σ での旧の関係の
進行（専用の二区分を持たない表に限る）・保存・実行関数の健全性・開始の型付け・エフェクトの健全性・対象健全性である。 -/
structure LegacyProgramGuarantees (P : Program) (B : Builtins) (σ : PathEnv) : Prop where
  progress : B.LegacyKinds → ∀ s, StateTy P B σ s → s.Final ∨ ∃ l s', Step P B σ s l s'
  preservation : ∀ s l s', StateTy P B σ s → Step P B σ s l s' → StateTy P B σ s'
  steps_preservation : ∀ s evs s', StateTy P B σ s → Steps P B σ s evs s' → StateTy P B σ s'
  step_sound : ∀ (oracle : Oracle) (externalOracle : ExternalOracle) (rel : Val → Option ErrKind) (fresh : Store → Nat),
    StepSelection B oracle externalOracle rel fresh →
    ∀ s l s', StateTy P B σ s → step P B σ oracle externalOracle rel fresh s = some (l, s') → Step P B σ s l s'
  initial_typing : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      StateTyE P B σ ε (.run q [] Store.empty)
  effect_soundness : ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
      ∀ evs s, Steps P B σ (.run q [] Store.empty) evs s →
        (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s
  step_target_sound : σ.Valid →
    ∀ Eb s s' b ws o obs, StateTyE P B σ Eb s → Step P B σ s (some (.io b ws o obs)) s' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t
  reachable_target_sound : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs s s' b ws o obs, Steps P B σ (.run q [] Store.empty) evs s →
        Step P B σ s (some (.io b ws o obs)) s' →
        ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t
  reachable_target_sound_event : ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs s s' ev, Steps P B σ (.run q [] Store.empty) evs s → Step P B σ s (some ev) s' →
        ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
          Eff.Allows σ B.effKind ε l t
  effect_soundness_noLamNames : ∀ q a,
    ClosureTy P B StoreTy.empty [] none q a Eff.empty → q.Adequate σ → q.ClosedNoLamNames 0 →
    InitialPrepared P B σ (.run q [] Store.empty) → q.RangesClosed → ∀ evs s,
    Steps P B σ (.run q [] Store.empty) evs s →
      (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s

/-- 旧の関係の結論の各前提を、同じ P/B について一度供給する。 -/
theorem legacy_program_guarantees {P : Program} {B : Builtins} (hP : P.WellFormed) (hPB : P.WellTyped B)
    (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P) (ht : B.TargetAgreement P) (σ : PathEnv) :
    LegacyProgramGuarantees P B σ where
  progress := legacy_progress P B σ hP hPB hdecl hB
  preservation := legacy_preservation P B σ hP hPB hdecl hB
  steps_preservation := legacy_steps_preservation P B σ hP hPB hdecl hB
  step_sound := fun oracle externalOracle rel fresh =>
    legacy_step_sound P B σ oracle externalOracle rel fresh hP hPB hB
  initial_typing := state_initial_typing P B σ hP hPB hB
  effect_soundness := legacy_effect_soundness P B σ hP hPB hdecl hB
  step_target_sound := legacy_step_target_sound P B σ hP hPB hdecl hB ht
  reachable_target_sound := legacy_reachable_target_sound P B σ hP hPB hdecl hB ht
  reachable_target_sound_event := legacy_reachable_target_sound_event P B σ hP hPB hdecl hB ht
  effect_soundness_noLamNames := legacy_effect_soundness_noLamNames P B σ hP hPB hdecl hB

namespace StandardModel

/-- 合成プログラムの宣言表の上の外部宣言の整形式は、含む利用者のプログラムの宣言表の上でも成り立つ。逆は成り立たない。
利用者の data を使う外部宣言は、利用者のプログラムの上でだけ整形式である。 -/
theorem Includes.externalWF {externals P} (hI : Includes externals P)
    (hw : (program externals).ExternalWF) : P.ExternalWF := hw.ofExtends hI.extends_

/-- 完成した表の三検査と Core・対象条件。追加宣言の義務、外部宣言の構造検証、data 宣言の一覧は別に受ける。外部宣言の
構造検証は、利用者の data を含む P の宣言表の上で受ける。 -/
theorem included_premises {L : NameLists} (hL : L.WF) {externals P} (T : DataTable P)
    {A : AssumedTable} (hI : Includes externals P) (hc : Completion L T A)
    (hw : P.ExternalWF) (hadd : Program.Additions (program externals) P (complete L T A)) :
    P.WellFormed ∧ P.WellTyped (complete L T A) ∧ P.EffectsOk (complete L T A) ∧
      (complete L T A).CoreAssumptions P ∧ (complete L T A).TargetAgreement P := by
  have core := completion_core L externals hL P T A hI hadd.logic hc
  exact ⟨included_wellFormed hI hw hadd,
    included_typed hL T hI (complete_agree L T A) hw hadd,
    included_effectsOk hI hadd, core⟩

/-- 同じ完成表のプログラムの三検査と、構成上の遷移の信頼条件および対象条件。 -/
theorem included_stateful_premises {L : NameLists} (hL : L.WF) {externals P} (T : DataTable P)
    {A : AssumedTable} (hI : Includes externals P) (hc : Completion L T A)
    (ioNames_eq : L.io = ioNames) (stateNames_eq : L.state = stateNames)
    (resourceNames_eq : L.resources = resourceNames) {reply : Builtins.StatefulResponses}
    (responses : CompletedResponseContract P (complete L T A) reply)
    (hw : P.ExternalWF) (hadd : Program.Additions (program externals) P (complete L T A)) :
    P.WellFormed ∧ P.WellTyped (complete L T A) ∧ P.EffectsOk (complete L T A) ∧
      Builtins.StatefulCoreAssumptions P (complete L T A) (completeResponses L T A reply) ∧
      Builtins.TargetAgreement P (complete L T A) := by
  exact ⟨included_wellFormed hI hw hadd,
    included_typed hL T hI (complete_agree L T A) hw hadd,
    included_effectsOk hI hadd,
    completion_stateful_core hL T hI hadd.logic hc ioNames_eq stateNames_eq resourceNames_eq responses⟩

/-- 標準の宣言を含む利用者のプログラムへの系。合成表全体の証拠と仮定側の契約・応答の契約から、同じ完成した表と同じ
完成した応答表で構成の主定理を使う。外部宣言の構造検証は P の宣言表の上で受ける。 -/
theorem included_guarantees {L : NameLists} (hL : L.WF) {externals P} (T : DataTable P)
    {A : AssumedTable} (hI : Includes externals P) (hc : Completion L T A)
    (ioNames_eq : L.io = ioNames) (stateNames_eq : L.state = stateNames)
    (resourceNames_eq : L.resources = resourceNames) {reply : Builtins.StatefulResponses}
    (responses : CompletedResponseContract P (complete L T A) reply)
    (hw : P.ExternalWF) (hadd : Program.Additions (program externals) P (complete L T A))
    (σ : PathEnv) : ProgramGuarantees P (complete L T A) σ (completeResponses L T A reply) := by
  obtain ⟨hP,hPB,hdecl,hB,_⟩ :=
    included_stateful_premises hL T hI hc ioNames_eq stateNames_eq resourceNames_eq responses hw hadd
  exact program_guarantees hP hPB hdecl hB σ

/-- 旧の前提の形（合成プログラムの宣言表の上の外部宣言の構造検証）からも、`Includes.externalWF` で同じ結論を得る。 -/
example {L : NameLists} (hL : L.WF) {externals P} (T : DataTable P)
    {A : AssumedTable} (hI : Includes externals P) (hc : Completion L T A)
    (ioNames_eq : L.io = ioNames) (stateNames_eq : L.state = stateNames)
    (resourceNames_eq : L.resources = resourceNames) {reply : Builtins.StatefulResponses}
    (responses : CompletedResponseContract P (complete L T A) reply)
    (hw : (program externals).ExternalWF) (hadd : Program.Additions (program externals) P (complete L T A))
    (σ : PathEnv) : ProgramGuarantees P (complete L T A) σ (completeResponses L T A reply) :=
  included_guarantees hL T hI hc ioNames_eq stateNames_eq resourceNames_eq responses (hI.externalWF hw) hadd σ

/-- 旧の関係の結論の束を、同じ完成した表で使う。状態を持たない応答の信頼条件と対象の条件だけを使い、資源関数の応答は
読まない。表層の検査の受理から完成表へ至る系が、構成の束への切り替えまで使う。 -/
theorem included_legacy_guarantees {L : NameLists} (hL : L.WF) {externals P} (T : DataTable P)
    {A : AssumedTable} (hI : Includes externals P) (hc : Completion L T A)
    (hw : P.ExternalWF) (hadd : Program.Additions (program externals) P (complete L T A))
    (σ : PathEnv) : LegacyProgramGuarantees P (complete L T A) σ := by
  obtain ⟨hP,hPB,hdecl,hB,ht⟩ := included_premises hL T hI hc hw hadd
  exact legacy_program_guarantees hP hPB hdecl hB ht σ

/-- 形式化の外の名前には署名を付けない。 -/
theorem complete_outside {L : NameLists} (hL : L.WF) {P} (T : DataTable P) (A : AssumedTable)
    {b : PrimName} (hb : b ∈ L.outside) : (complete L T A).sig b = none := by
  obtain ⟨hnc,hna⟩ := hL.outside b hb
  simp [complete, ExternalModel.builtins, completeBase, hnc, hna]

/-- 内部名は追加した利用者の定義の名前にならない。 -/
theorem Includes.getFront_fresh {externals P} (hI : Includes externals P) {d : Def}
    (hnew : (program externals).defs "%List.getFront" = none) : P.defs "%List.getFront" ≠ some d := by
  intro hd
  exact hI.internal _ _ hnew hd (by simpa only [String.startsWith_string_iff] using (show "%".toList <+: "%List.getFront".toList from ⟨"List.getFront".toList, rfl⟩))

/-- 合成側の各構成子は同じ名前・宣言で利用者の一覧に含まれる。順序自体は DataTable が指定し、δ が同じ順序を読む。 -/
theorem Includes.constructor_entry {externals P} (hI : Includes externals P) (T : DataTable P)
    {c : ConName} {cd : ConDecl} (hc : (program externals).cons c = some cd) :
    (T.declarations.flatMap StandardKeyTyping.DataDecl.entries).lookup c = some cd := by
  have h := hI.extends_.cons c cd hc
  rw [T.cons_eq] at h
  exact h

/-- 完成した表の合成側の δ は、利用者の宣言の一覧の構成子順で作る。 -/
theorem complete_delta {L : NameLists} (hL : L.WF) {P} (T : DataTable P) (A : AssumedTable)
    (row : Primitive) : (complete L T A).delta row.name = row.deltaWith T.keyNames row.name := by
  have hm := hL.composedAll row.name (by simp [baseBuiltins, signature, primitive_lookup])
  change (if row.name ∈ L.composed then T.base.delta row.name else A.delta row.name) = _
  rw [ite_eq_left hm]
  change (primitive row.name).elim _ _ = _
  rw [primitive_lookup]
  rfl

end StandardModel

/-- model の表に P の外部応答と抽象の解放を付け、資源関数と資源の IO の応答を任意の `reply` に任せた模型への適用。 -/
example {P} (hP : P.WellFormed) (hPB : P.WellTyped (ExternalModels.model P))
    (hd : P.EffectsOk (ExternalModels.model P)) (reply : Builtins.StatefulResponses) (σ : PathEnv) :
    ProgramGuarantees P (ExternalModels.model P) σ (ScopeModels.statefulResponses reply (ExternalModels.model P)) :=
  program_guarantees hP hPB hd (ExternalModels.model_stateful P reply) σ

/-- targets の表への同じ適用。 -/
example {P} (decls : ScopeDeclarations.HasFile P) (hP : P.WellFormed) (hPB : P.WellTyped (ExternalModels.targets P))
    (hd : P.EffectsOk (ExternalModels.targets P)) (reply : Builtins.StatefulResponses) (σ : PathEnv) :
    ProgramGuarantees P (ExternalModels.targets P) σ
      (ScopeModels.statefulResponses reply (ExternalModels.targets P)) :=
  program_guarantees hP hPB hd (ExternalModels.targets_stateful P decls reply) σ

/-- http の表への同じ適用。 -/
example {P} (decls : ScopeDeclarations.HasHttp P) (hP : P.WellFormed) (hPB : P.WellTyped (ExternalModels.http P))
    (hd : P.EffectsOk (ExternalModels.http P)) (reply : Builtins.StatefulResponses) (σ : PathEnv) :
    ProgramGuarantees P (ExternalModels.http P) σ (ScopeModels.statefulResponses reply (ExternalModels.http P)) :=
  program_guarantees hP hPB hd (ExternalModels.http_stateful P decls reply) σ

end
end Benitoite.Release.Refinement
