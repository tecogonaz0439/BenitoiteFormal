import Benitoite.Release.Refinement.StepLeafSelection
import Benitoite.Release.Refinement.ExternalModelTransport
import Benitoite.Release.Refinement.Preparation
import Benitoite.Release.Refinement.EffectFacts
import Benitoite.Release.Refinement.StandardModelCore
import Benitoite.Release.Refinement.StandardModelProgram
import Benitoite.Release.Refinement.StandardModelWellFormed

/-! # 主な定理の言明の共通部分

設計書 01-12「Properties to verify」の性質 2（進行と保存）と性質 3（エフェクトの健全性・対象健全性）の言明が共有する定義と、
資源表を含む構成の進行の言明 `ConfigProgressStatement` を置く。主な定理は、計算・継続・ストアの状態と資源表の組である
構成（`Config`）の上で述べる。ほかの言明は、構成の遷移と有限列を定める章の後に置く（保存は `MainTheorems`、
エフェクトの健全性は `MainConfigEffects`、対象健全性は `MainConfigTargets`、実行関数の健全性は `MainConfigStepSound`）。
公開の言明の一覧と、利用者のプログラムへの適用は `MainConfigTheorems` と `StandardModelApplication` が持つ。

- 終端の状態は `⟨return V, [], μ⟩`、`error(r̄, [], μ)`、`exit(n, r̄, [], μ)` である（`State.Final`）。照合の途中の状態
  `matchRun` は終端でない。構成の終端は、その状態の成分の終端である。
- 実行を始める状態は、閉じた閉包を空の継続と空のストアで始めたものである。開始の条件は閉じ方・σ に由来する保持値の
  適格性・開始の状態が要る起点の束縛（`InitialPrepared`）・範囲閉性であり、起点の束縛を全状態の不変条件には加えない。
  開始の構成の資源表は空である（`Config.initial`）。
- 抽象の外部呼出しの応答の存在は、外部宣言の表の構造検証と、型付きの実引数を前提に取る（`ExternalAssumptions`）。
  そのため、外部呼出しの状態の進行と、実行関数の外部の分岐の健全性は、プログラムの整形式と型付けを前提に読む。
- 実行関数が返す遷移が関係の遷移であること（計算から関係への向き）だけを述べる。関係のすべての遷移を返す
  完全性、error・exit を消す保証、正常応答の存在は述べない。
- `StepSelection` は、資源表を読まない状態の遷移を従前の実行関数 `step` で求めるときの選択の条件である。構成の実行関数の
  選択の条件 `ConfigStepSelection` は、この条件を資源表に依らない状態へ渡す。
-/
namespace Benitoite.Release.Refinement
noncomputable section

open Scope.Domain (Target)

/-- 終端の状態。値を返して継続が空の実行、継続が空の失敗と終了である。 -/
def State.Final : State → Prop
  | .run q [] _ => ∃ v, q.view = .ret v
  | .error _ [] _ => True
  | .exit _ _ [] _ => True
  | _ => False

/-- 事象が観測した対象。IO の事象だけが観測を持つ。 -/
def Event.targets : Event → List Target
  | .io _ _ _ obs => obs
  | .release _ _ | .pathBases _ _ => []

/-- 実行を始める閉包の条件。閉包は閉じており、保持値は σ に由来し、開始の状態が要る起点の束縛を σ が持つ
（`InitialPrepared` は `σ.Valid` を含む）。範囲の添字は閉包全体で閉じている。 -/
structure StartCondition (P : Program) (B : Builtins) (σ : PathEnv) (q : Closure) : Prop where
  adequate : q.Adequate σ
  closed : q.ClosedAt 0
  prepared : InitialPrepared P B σ (.run q [] Store.empty)
  rangesClosed : q.RangesClosed

/-- 実行関数が選ぶ応答・新しい場所の条件。IO・外部呼出し・解放の応答は、関係に応答があるときはその一つを選ぶ。
新しい場所は、有限なストアの中身のない場所を選ぶ。 -/
structure StepSelection (B : Builtins) (oracle : Oracle) (externalOracle : ExternalOracle)
    (rel : Val → Option ErrKind) (fresh : Store → Nat) : Prop where
  io : ∀ b ts es ws o obs, B.ioResponse b ts es ws o obs →
    B.ioResponse b ts es ws (oracle b ts es ws).1 (oracle b ts es ws).2
  external : ∀ f ts ws o obs, B.externalResponse f ts ws o obs →
    B.externalResponse f ts ws (externalOracle f ts ws).1 (externalOracle f ts ws).2
  release : ∀ v r, B.releaseResponse v r → B.releaseResponse v (rel v)
  fresh : ∀ μ : Store, (∃ n, ∀ l, n ≤ l → μ l = none) → μ (fresh μ) = none

/-- 資源表を含む進行。任意の型付き構成は終端であるか、状態付きの遷移を持つ。 -/
def ConfigProgressStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ c, ConfigTy P B σ c → c.state.Final ∨ ∃ l c', ConfigStep P B σ reply c l c'

/-- 合成表から選んだ応答と、空の場所の選択は、実行関数の選択の条件を満たす。 -/
theorem Builtins.selected_stepSelection (B : Builtins) :
    StepSelection B B.selectOracle B.selectExternal B.selectRelease Store.selectFresh where
  io b ts es ws o obs h := Builtins.selectOracle_response ⟨o, obs, h⟩
  external f ts ws o obs h := Builtins.selectExternal_response ⟨o, obs, h⟩
  release v r h := Builtins.selectRelease_response ⟨r, h⟩
  fresh μ h := by
    obtain ⟨n, hn⟩ := h
    have he : ∃ l, μ l = none := ⟨n, hn n (Nat.le_refl n)⟩
    simp only [Store.selectFresh, dite_eq_left he]
    exact Classical.choose_spec he

/-- 合成プログラムと合成表は、外部宣言の表の構造検証の下で、整形式・型付け・状態を持たない応答の信頼条件・対象の
条件を満たす。完成表の状態付きの信頼条件は、この結論と仮定側の応答の契約から `StandardModel.completion_stateful_core`
が作る（効果の検査の前提は利用者のプログラムへの収集で供給する）。 -/
theorem StandardModel.statement_premises (externals : List (ExternalKey × ExternalDecl))
    (hw : (StandardModel.program externals).ExternalWF) :
    (StandardModel.program externals).WellFormed ∧
      (StandardModel.program externals).WellTyped (StandardModel.builtins (StandardModel.program externals)) ∧
      Builtins.CoreAssumptions (StandardModel.program externals)
        (StandardModel.builtins (StandardModel.program externals)) ∧
      Builtins.TargetAgreement (StandardModel.program externals)
        (StandardModel.builtins (StandardModel.program externals)) :=
  ⟨StandardModel.program_wellFormed externals hw, StandardModel.program_typed externals hw,
    StandardModel.core externals, StandardModel.targets externals⟩

/-- 継続が空の失敗は終端であり、照合の途中の状態は終端でない。 -/
example (rs : List ErrKind) (μ : Store) : (State.error rs [] μ).Final := trivial
example (v : Val) (cap : Capture) (μ : Store) : ¬ (State.matchRun v cap [] 0 [] μ).Final := id

/-- 解放の事象は観測を持たず、IO の事象は自身の観測を持つ。 -/
example (v : Val) : (Event.release v none).targets = [] := rfl
example (b : PrimName) (ws : List Val) (o : Outcome) (obs : List Target) :
    (Event.io b ws o obs).targets = obs := rfl

end
end Benitoite.Release.Refinement
