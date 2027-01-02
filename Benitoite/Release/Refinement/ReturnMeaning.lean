import Benitoite.Release.Refinement.MainTheorems
import Benitoite.Release.Refinement.TypedMeaning
import Benitoite.Release.Refinement.CoverageRefinement

/-! # 開始時の結果型を正常な返却値が満たすこと

設計書 01-12「Properties to verify」の性質 2 の保存は、型が付いた構成から遷移した先の構成も型が付くことを述べる。
状態の型付け `StateTyE` は継続の最終の結果型を状態ごとに存在量化するので、保存の言明からは、開始の閉包の型と
正常な返却の値を結べない。ここでは、最終の結果型を添字に固定した `StateTyR`・`ConfigTyR`（`StateTyping`）と、
その保存 `ConfigTyR.steps_preserved`（`FiniteStepPreservation`）を使って、次を述べる。

- 正常な返却 `State.NormalReturn s v` は、継続が空で値 `v` を返す実行の状態である。`State.Final` の第一の腕で
  あり、失敗（`error`）と終了（`exit`）の状態、操作や組み込みの呼出しで止まった状態（未処理のエフェクトを含む）、
  照合の途中の状態を含まない（`State.final_iff`・`State.NormalReturn.not_error`・`not_exit`・`not_app`）。
  未処理のエフェクトで止まった状態（核の述語 `UnhandledOp`）でないことも、同じ述語で述べる
  （`State.NormalReturn.not_unhandledOp`）。
- 開始の構成は、開始の閉包の型 `A` を最終の結果型に固定して型付く（`ConfigTyR.initial_typing`）。
- `StateTyR … A` で型付いた正常な返却の値は、閉じた型 `A` の意味 `ValueMeaning` を満たす
  （`StateTyR.normalReturn_meaning`）。
- `config_return_meaning` は、開始の閉包が型 `A` で型付き、構成の有限列が正常な返却に至るなら、`A` が閉じた型
  （`Ty.Annotation P [] [] A`）であり、返却値が `A` の意味を満たすことを述べる。前提は構成の保存
  （`config_steps_preservation`）と開始の型付け（`config_initial_typing`）の前提と同じである。`A` が篩型
  `{v: a | p}` のときは、返却値が `a` の意味と述語 `p` を満たす（`config_return_refinement`）。
- 主な定理の束 `ProgramGuarantees`（`MainConfigTheorems`）は、この言明を欄 `return_meaning` に持つ。

ここでの開始の閉包は核の閉包である。表層の `main` の結果型は `Unit` か `Result[Unit,String]` に限られる
（`Surface.MainReturn`）ので、篩型の読み方が意味を持つのは、篩型の結果を持つ関数の呼出しなどの核の開始の閉包である。
空虚でない例は `ReturnMeaningExamples` に置く。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 正常な返却。継続が空で、値 `v` を返す実行の状態である（`State.Final` の第一の腕）。 -/
def State.NormalReturn (s : State) (v : Val) : Prop :=
  ∃ q μ, s = .run q [] μ ∧ q.view = .ret v

/-- 正常な返却の状態は終端である。 -/
theorem State.NormalReturn.final {s : State} {v : Val} (h : s.NormalReturn v) : s.Final := by
  obtain ⟨q, μ, rfl, hv⟩ := h
  exact ⟨v, hv⟩

/-- 終端の状態は、正常な返却、継続が空の失敗、継続が空の終了のどれかである。 -/
theorem State.final_iff {s : State} :
    s.Final ↔ (∃ v, s.NormalReturn v) ∨ (∃ errors μ, s = .error errors [] μ) ∨
      (∃ code errors μ, s = .exit code errors [] μ) := by
  constructor
  · intro h
    cases s with
    | run q k μ =>
      cases k with
      | nil =>
        obtain ⟨v, hv⟩ := h
        exact .inl ⟨v, q, μ, rfl, hv⟩
      | cons _ _ => exact h.elim
    | matchRun => exact h.elim
    | error errors k μ =>
      cases k with
      | nil => exact .inr (.inl ⟨errors, μ, rfl⟩)
      | cons _ _ => exact h.elim
    | exit code errors k μ =>
      cases k with
      | nil => exact .inr (.inr ⟨code, errors, μ, rfl⟩)
      | cons _ _ => exact h.elim
  · rintro (⟨v, h⟩ | ⟨errors, μ, rfl⟩ | ⟨code, errors, μ, rfl⟩)
    · exact State.NormalReturn.final h
    · trivial
    · trivial

/-- 失敗の状態は正常な返却でない。 -/
theorem State.NormalReturn.not_error {errors k μ v} : ¬ (State.error errors k μ).NormalReturn v := by
  rintro ⟨_, _, h, _⟩
  cases h

/-- 終了の状態は正常な返却でない。 -/
theorem State.NormalReturn.not_exit {code errors k μ v} :
    ¬ (State.exit code errors k μ).NormalReturn v := by
  rintro ⟨_, _, h, _⟩
  cases h

/-- 照合の途中の状態は正常な返却でない。 -/
theorem State.NormalReturn.not_matchRun {w cap arms next k μ v} :
    ¬ (State.matchRun w cap arms next k μ).NormalReturn v := by
  rintro ⟨_, _, h, _⟩
  cases h

/-- 呼出しで止まった実行の状態は正常な返却でない。ユーザ定義の操作・失敗の送出・組み込みの IO と exit の呼出しは
どれも `app` の形なので、未処理のエフェクトで止まった状態はここに含まれる。 -/
theorem State.NormalReturn.not_app {q k μ f ws v} (hv : q.view = .app f ws) :
    ¬ (State.run q k μ).NormalReturn v := by
  rintro ⟨q', _, h, hret⟩
  cases h
  rw [hv] at hret
  cases hret

/-- 正常な返却の状態は、未処理のエフェクトで止まった状態（核の述語 `UnhandledOp`）でない。 -/
theorem State.NormalReturn.not_unhandledOp {s : State} {v : Val} (h : s.NormalReturn v) : ¬ UnhandledOp s := by
  obtain ⟨q, μ, rfl, hv⟩ := h
  simp [UnhandledOp, hv]

/-- 開始の状態は、開始の閉包の型 `A` を最終の結果型に固定して型付く。末尾の効果は開始の閉包の効果である。 -/
theorem StateTyR.initial_typing {P B σ q A e}
    (typed : ClosureTy P B StoreTy.empty [] none q A e) (start : StartCondition P B σ q) :
    StateTyR P B σ e A (.run q [] Store.empty) := by
  have ha := typed.annotation
  exact StateTyR.run_iff.mpr ⟨StoreTy.empty,none,A,e,e,StoreOk.empty P B σ,typed,⟨fun _ h => h,fun _ h => h⟩,
    .K_Empty ⟨fun _ h => h,fun _ h => h⟩ ⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩,
    start.adequate,start.closed,(by intro f hf; cases hf),(by intro l c h; cases h),
    ⟨start.rangesClosed,Cont.rangesClosed_nil,Store.rangesClosed_empty⟩⟩

/-- 開始の構成は、開始の閉包の型を最終の結果型に固定して型付き、資源表は空である。 -/
theorem ConfigTyR.initial_typing {P B σ q A e}
    (typed : ClosureTy P B StoreTy.empty [] none q A e) (start : StartCondition P B σ q) :
    ConfigTyR P B σ e A (Config.initial q) :=
  ⟨StateTyR.initial_typing typed start, ResourceWF.empty P B⟩

/-- 最終の結果型 `A` を固定して型付いた正常な返却の値は、閉じた型 `A` の意味を満たす。変性の妥当性は主定理の前提
`P.WellTyped B` の欄 `variance` から得る。 -/
theorem StateTyR.normalReturn_meaning {P B σ Eb A s v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A s) (returned : s.NormalReturn v) :
    Ty.Annotation P [] [] A ∧ ValueMeaning P (fun _ => none) A v := by
  obtain ⟨q, μ, rfl, hv⟩ := returned
  obtain ⟨Ψ,R,a,e,e1,hs,hq,_,hk,_,_,_,_,hranges⟩ := StateTyR.run_iff.mp h
  have hva := hq.ret_view_typed hP hPB hB hs.wf hs.sorted hs.declared hranges.1 hv
  obtain ⟨hle,_,_,hA⟩ := hk.nil_inv rfl
  exact ⟨hA, typed_value_meaning_closed hPB.variance hP.logic (HasTypeVQ.V_SubS hva hle hA.wf hA.sorted hA.declared)⟩

/-- 開始の閉包が型 `A` で型付いた実行が正常な返却に至るなら、`A` は閉じた型であり、返却値は `A` の意味を満たす。
正常な返却は `State.NormalReturn` であり、失敗・終了・未処理のエフェクトで止まった状態を含まない。前提は構成の
保存と開始の型付けの前提と同じである。 -/
def ConfigReturnMeaningStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ q A e, ClosureTy P B StoreTy.empty [] none q A e → StartCondition P B σ q →
      ∀ evs c v, ConfigSteps P B σ reply (Config.initial q) evs c → c.state.NormalReturn v →
        Ty.Annotation P [] [] A ∧ ValueMeaning P (fun _ => none) A v

/-- 開始時の型を正常な返却値が満たすことの証明。 -/
theorem config_return_meaning (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigReturnMeaningStatement P B σ reply := by
  intro hP hPB hdecl hB q A e typed start evs c v trace returned
  have hσ := start.prepared.ready.1
  have h0 := ConfigTyR.initial_typing (σ := σ) typed start
  exact (h0.steps_preserved hP hPB hdecl hB hσ trace).1.normalReturn_meaning
    hP hPB hB.toCoreAssumptions returned

/-- 開始の閉包の型が篩型 `{v: a | p}` のとき、正常な返却値は `a` の意味と述語 `p` を満たす。閉包の型付けの結果型は、
捕捉で閉じる `closeTyAt` を通って正規形になる（`Ty.subst_values_of_wf_zero`）ので、この前提が満たせるのは `{v: a | p}` が正規形の
ときである。正規形でない篩型の表記（入れ子の篩、述語が `truth` の篩など）は、`config_return_meaning` と
`ValueMeaning.norm_iff` で読む。 -/
theorem config_return_refinement {P B σ reply q a p e evs c v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (typed : ClosureTy P B StoreTy.empty [] none q (.refined a p) e) (start : StartCondition P B σ q)
    (trace : ConfigSteps P B σ reply (Config.initial q) evs c) (returned : c.state.NormalReturn v) :
    ValueMeaning P (fun _ => none) a v ∧ p.interpret SymbolModel.empty (selfModel (fun _ => none) v) = true :=
  ValueMeaning.refined_iff.mp
    (config_return_meaning P B σ reply hP hPB hdecl hB q _ e typed start evs c v trace returned).2

end
end Benitoite.Release.Refinement
