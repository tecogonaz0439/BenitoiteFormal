import Benitoite.Interval.BudgetAnalyze

/-!
# 返却の域と未対応の印

停止は印に含めない。独立入力では、子の二つの印を一緒に保存し、親の印を復元する
（設計書 01-12「Saving and guaranteeing independent inputs in interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Budget

def Context.ValidFlags (ctx : Context) : Prop := ctx.returnUnknown = true → ctx.unsupported = true

def IndependentResult.ValidFlags (entry : IndependentResult) : Prop :=
  entry.returnUnknown = true → entry.unsupported = true

theorem unsupported_validFlags (leaf : Bool) (limits : Limits) (ctx : Context) :
    (unsupportedWith leaf limits ctx).2.ValidFlags := fun _ => rfl

theorem callUnknown_validFlags (merged : CallReturns) (limits : Limits) (ctx : Context) :
    (callUnknown merged limits ctx).2.ValidFlags := fun _ => rfl

theorem scan_validFlags (work : BudgetScan.Scan α) (limits : Limits) (ctx : Context)
    (valid : ctx.ValidFlags) : (scan work limits ctx).2.ValidFlags := by
  have flags := (scan_preserves_saved work limits ctx).2.2.2
  unfold Context.ValidFlags
  rw [flags.1, flags.2]
  exact valid

/-- 忘却の途中で停止しても、子の保存行と復帰後の親の双方で含意が成り立つ。 -/
theorem captureIndependent_validFlags (input : IndependentInput) (env : AbstractEnv)
    (work : AbstractEnv → Analysis BaseApprox) (limits : Limits) (parent : Context)
    (valid : parent.ValidFlags)
    (child : ∀ initial ctx, ctx.ValidFlags → (work initial limits ctx).2.ValidFlags) :
    let final := (captureIndependent input env work limits parent).2
    final.ValidFlags ∧ ∃ entry rest, final.independentRev = entry :: rest ∧ entry.ValidFlags := by
  let start := { parent with warningsRev := [], unsupported := false, returnUnknown := false }
  have readyValid := scan_validFlags (BudgetScan.forgetEnv env) limits start (by intro h; cases h)
  change (prepareIndependent env limits start).2.ValidFlags at readyValid
  unfold captureIndependent
  dsimp only
  cases prep : prepareIndependent env limits start with
  | mk outcome ready =>
    rw [prep] at readyValid
    cases outcome with
    | error => exact ⟨valid, _, _, rfl, readyValid⟩
    | ok initial => exact ⟨valid, _, _, rfl, child initial ready readyValid⟩

end Benitoite.Interval.BudgetAnalysis
