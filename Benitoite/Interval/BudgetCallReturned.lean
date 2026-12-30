import Benitoite.Interval.BudgetIndependentHead

/-!
# 通常の呼出しで直接の子が返す値の所属

選んだ子より前の入力については次キーだけを使い、選んだ子については保存直後の
成功値に帰納法の仮定を適用する。後続の入力は返却域を狭めない。
（設計書 01-12「Saving and guaranteeing independent inputs in interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface Benitoite.Release Budget

private def visit (fuel : Nat) (env : AbstractEnv) (e : Expr) : Analysis Unit :=
  independentWith (.expr e) env (fun initial => expr fuel initial e)

private theorem step_contains {fuel env key source rest value}
    (covered : SuccessAt key (expr fuel (forget env) source) (fun a => a.returned.Contains value) ∨
      SuccessAt (advanceKey key (surfaceSize source)) rest (fun a : CallReturns => a.returned.Contains value)) :
    SuccessAt key (callStep (visit fuel env source) rest) (fun a => a.returned.Contains value) := by
  intro limits ctx start merged ok
  subst key
  simp only [callStep, bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, StateT.bind] at ok
  cases run : visit fuel env source limits ctx with
  | mk result middle =>
    rw [run] at ok
    cases result with
    | error => cases ok
    | ok doneValue =>
      cases doneValue
      simp only [ExceptT.bindCont] at ok
      cases tail : rest limits middle with
      | mk result final =>
        rw [tail] at ok
        cases result with
        | error => cases ok
        | ok last =>
          cases ok
          apply BaseValueApprox.join_contains
          rcases covered with first | later
          · left
            have success : (visit fuel env source limits ctx).1 = .ok () := by rw [run]
            obtain ⟨entry, more, head, _, approx, saved, inside⟩ :=
              independentWith_result (.expr source) env (fun initial => expr fuel initial source)
                limits ctx first success
            change (visit fuel env source limits ctx).2.independentRev = _ at head
            rw [run] at head
            change middle.independentRev = entry :: more at head
            change (savedReturn middle.independentRev).returned.Contains value
            simpa only [head, savedReturn, saved] using inside
          · right
            have walk := independentWith_walk (.expr source) env (fun initial => expr fuel initial source)
              (surfacePreorder source) (fun initial => (analysis_walk fuel).1 initial source)
            exact later limits middle (walk.success run).1 last (by rw [tail])

private theorem direct_step {fuel env key source sources child rest value}
    (direct : DirectChildAt key (source :: sources) child)
    (covered : SuccessAt child.key (expr fuel (forget env) child.source)
      (fun a => a.returned.Contains value))
    (later : DirectChildAt (advanceKey key (surfaceSize source)) sources child →
      SuccessAt (advanceKey key (surfaceSize source)) rest (fun a : CallReturns => a.returned.Contains value)) :
    SuccessAt key (callStep (visit fuel env source) rest) (fun a => a.returned.Contains value) := by
  apply step_contains
  cases direct with
  | here => exact Or.inl covered
  | later tail => exact Or.inr (later tail)

private theorem args_contains {fuel env key sources child value} (depth : Nat)
    (direct : DirectChildAt key (exprsChildren sources) child)
    (covered : SuccessAt child.key (expr fuel (forget env) child.source)
      (fun a => a.returned.Contains value)) :
    SuccessAt key (callArgs (visit fuel env) depth sources) (fun a => a.returned.Contains value) := by
  induction depth generalizing key sources with
  | zero => exact (success_throw _ _).at _
  | succ depth ih =>
    rw [callArgs.eq_def]
    apply successAt_scope
    refine successAt_before (scan (BudgetScan.tick .classification)) (fun _ => ?_)
    simp only [advanceKey_zero]
    cases sources with
    | nil => cases direct
    | cons source rest => exact direct_step direct covered (fun tail => ih tail)

theorem callChildren_contains {fuel env root callee sources child value}
    (direct : DirectCallChild root callee sources child)
    (covered : SuccessAt child.key (expr fuel (forget env) child.source)
      (fun a => a.returned.Contains value)) :
    SuccessAt (childKey root []) (callChildren (expr fuel) fuel env callee sources >>= callUnknown)
      (fun a => a.returned.Contains value) := by
  have children : SuccessAt (childKey root []) (callChildren (expr fuel) fuel env callee sources)
      (fun a => a.returned.Contains value) := by
    cases fuel with
    | zero => exact (success_throw _ _).at _
    | succ depth => exact direct_step direct covered (fun tail => args_contains depth tail covered)
  intro limits ctx start approx ok
  simp only [bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, StateT.bind] at ok
  cases run : callChildren (expr fuel) fuel env callee sources limits ctx with
  | mk result final =>
    rw [run] at ok
    cases result with
    | error => cases ok
    | ok merged =>
      rw [success_callUnknown merged limits final approx ok]
      exact children limits ctx start merged (by rw [run])

end Benitoite.Interval.BudgetAnalysis
