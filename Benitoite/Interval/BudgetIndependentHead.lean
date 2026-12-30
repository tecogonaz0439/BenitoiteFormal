import Benitoite.Interval.BudgetNormal

/-!
# 保存直後の独立入力の成功値

親の次のキーと忘却後の環境で示した事後条件を、保存列の先頭に適用する。
（設計書 01-12「Saving and guaranteeing independent inputs in interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface Benitoite.Release Budget

/-- 忘却の成功値は forget と一致し、警告列・保存入力・次キーは変えない。 -/
theorem prepareIndependent_spec (env : AbstractEnv) (limits : Limits) (ctx : Context) :
    (prepareIndependent env limits ctx).2.warningsRev = ctx.warningsRev ∧
    (prepareIndependent env limits ctx).2.independentRev = ctx.independentRev ∧
    (prepareIndependent env limits ctx).2.next = ctx.next ∧
    ∀ initial, (prepareIndependent env limits ctx).1 = .ok initial → initial = forget env := by
  unfold prepareIndependent
  cases run : scan (BudgetScan.forgetEnv env) limits ctx with
  | mk outcome final =>
    have saved := scan_preserves_saved (BudgetScan.forgetEnv env) limits ctx
    have inputs : final.independentRev = ctx.independentRev := by
      unfold scan at run
      cases h : (BudgetScan.forgetEnv env).run limits ctx.budget <;> simp [h] at run <;>
        cases run <;> rfl
    have same := success_scan_agrees _ _ (BudgetScan.forgetEnv_agrees env)
    cases outcome with
    | error reason =>
      exact ⟨by simpa only [run] using saved.1, inputs,
        by simpa only [run] using saved.2.2.1, by intro value ok; cases ok⟩
    | ok initial =>
      exact ⟨by simpa only [run] using saved.1, inputs,
        by simpa only [run] using saved.2.2.1, fun value ok => by
          cases ok; exact same limits ctx initial (by simp [run])⟩

theorem captureIndependent_result (input : IndependentInput) (env : AbstractEnv)
    (work : AbstractEnv → Analysis BaseApprox) (limits : Limits) (parent : Context)
    {post : BaseApprox → Prop} (spec : SuccessAt parent.next (work (forget env)) post) :
    let output := captureIndependent input env work limits parent
    ∃ entry rest, output.2.independentRev = entry :: rest ∧
      entry.input = input ∧ entry.key = parent.next ∧
      output.1 = entry.result.map (fun _ => ()) ∧
      ∀ approx, entry.result = .ok approx → post approx := by
  let child := { parent with warningsRev := [], unsupported := false, returnUnknown := false }
  have same := prepareIndependent_spec env limits child
  unfold captureIndependent
  dsimp only
  cases prepared : prepareIndependent env limits child with
  | mk outcome ready =>
    rw [prepared] at same
    dsimp only
    cases outcome with
    | error reason => exact ⟨_, _, rfl, rfl, rfl, rfl, by intro a h; cases h⟩
    | ok initial =>
      have eq := same.2.2.2 initial rfl
      subst initial
      exact ⟨_, _, rfl, rfl, rfl, rfl, spec limits ready same.2.2.1⟩

theorem independentWith_result (input : IndependentInput) (env : AbstractEnv)
    (work : AbstractEnv → Analysis BaseApprox) (limits : Limits) (parent : Context)
    {post : BaseApprox → Prop} (spec : SuccessAt parent.next (work (forget env)) post) :
    (independentWith input env work limits parent).1 = .ok () →
    ∃ entry rest, (independentWith input env work limits parent).2.independentRev = entry :: rest ∧
      entry.key = parent.next ∧ ∃ approx, entry.result = .ok approx ∧ post approx := by
  unfold independentWith scope
  have frame := (scan_preserves_saved (BudgetScan.allocate .stackFrame) limits parent).2.2.1
  cases h : scan (BudgetScan.allocate .stackFrame) limits parent with
  | mk status entered =>
    rw [h] at frame
    cases status with
    | error => intro ok; cases ok
    | ok =>
      simp only [bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, StateT.bind]
      have saved := (scan_preserves_saved (BudgetScan.allocate .auxiliary .saved) limits entered).2.2.1
      cases s : scan (BudgetScan.allocate .auxiliary .saved) limits entered with
      | mk status ready =>
        rw [s] at saved
        cases status with
        | error => intro ok; cases ok
        | ok =>
          have key : ready.next = parent.next := Eq.trans saved frame
          obtain ⟨entry, rest, head, _, start, outcome, valid⟩ :=
            captureIndependent_result input env work limits ready (spec.rekey key)
          simp only [ExceptT.bindCont]
          cases run : captureIndependent input env work limits ready with
          | mk result final =>
            rw [run] at head outcome
            intro ok
            refine ⟨entry, rest, head, start.trans key, ?_⟩
            cases v : entry.result with
            | error => rw [v] at outcome; cases outcome; cases ok
            | ok approx => exact ⟨approx, rfl, valid approx v⟩

end Benitoite.Interval.BudgetAnalysis
