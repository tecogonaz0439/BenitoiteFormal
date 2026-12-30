import Benitoite.Interval.BudgetLeaves

/-!
# 未認定の通常の呼出しの返却域

呼び先と各引数の解析直後に、保存した一行から返却の成分だけを読む。
親の正常値・失敗可能性と、子の警告の保存先は変えない。
（設計書 01-12「Saving and guaranteeing independent inputs in interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface Benitoite.Release Budget

structure CallReturns where
  returned : BaseValueApprox := .empty
  unknown : Bool := false

def CallReturns.join (first rest : CallReturns) : CallReturns :=
  ⟨first.returned.join rest.returned, first.unknown || rest.unknown⟩

/-- 保存後に成功していなければ全値域を選ぶ。通常の停止は visit からそのまま返す。 -/
def savedReturn : List IndependentResult → CallReturns
  | entry :: _ => match entry.result with
    | .ok approx => ⟨approx.returned, entry.returnUnknown⟩
    | .error _ => ⟨.unknown, true⟩
  | [] => ⟨.unknown, true⟩

def callStep (visit : Analysis Unit) (rest : Analysis CallReturns) : Analysis CallReturns :=
  visit >>= fun _ limits ctx =>
    let first := savedReturn ctx.independentRev
    let (tail, final) := rest limits ctx
    (tail.map first.join, final)

/-- childExprs と同じく、空の末尾にも一枠と一分類を計上する。 -/
def callArgs (visit : Expr → Analysis Unit) : Nat → Exprs → Analysis CallReturns
  | 0, _ => throw .depth
  | fuel + 1, sources => scope fun _ => do
    scan (BudgetScan.tick .classification)
    match sources with
    | .nil => pure {}
    | .cons source rest => callStep (visit source) (callArgs visit fuel rest)

def callChildren (runExpr : AbstractEnv → Expr → Analysis BaseApprox)
    (fuel : Nat) (env : AbstractEnv) (callee : Expr) (sources : Exprs) : Analysis CallReturns :=
  match fuel with
  | 0 => throw .depth
  | fuel + 1 =>
    let visit := fun e => independentWith (.expr e) env (fun initial => runExpr initial e)
    callStep (visit callee) (callArgs visit fuel sources)

def callUnknown (merged : CallReturns) : Analysis BaseApprox := do
  let value ← unsupportedWith (!merged.unknown)
  pure { value with returned := merged.returned }

/-- 値を捨てると、成否・停止理由と予算・番号・保存列を含む状態全体が一致する。 -/
def DropsTo (work : Analysis α) (original : Analysis Unit) : Prop :=
  ∀ limits ctx, original limits ctx =
    ((work limits ctx).1.map (fun _ => ()), (work limits ctx).2)

theorem DropsTo.context {work : Analysis α} {original} (h : DropsTo work original)
    (limits : Limits) (ctx : Context) : (work limits ctx).2 = (original limits ctx).2 := by
  rw [h]

private theorem drops_before (first : Analysis Unit) {work : Analysis α} {original}
    (h : DropsTo work original) : DropsTo (first >>= fun _ => work) (first >>= fun _ => original) := by
  intro limits ctx
  simp only [bind, ReaderT.bind, ExceptT.bind, ExceptT.mk, StateT.bind]
  cases first limits ctx with
  | mk result middle => cases result with
    | error => rfl
    | ok => exact h limits middle

private theorem drops_scope {work : Unit → Analysis α} {original : Unit → Analysis Unit}
    (h : DropsTo (work ()) (original ())) : DropsTo (scope work) (scope original) := by
  intro limits ctx
  unfold scope
  cases scan (BudgetScan.allocate .stackFrame) limits ctx with
  | mk result entered => cases result with
    | error => rfl
    | ok =>
      dsimp only
      rw [h limits entered]
      cases work () limits entered; rfl

private theorem drops_step (visit : Analysis Unit) {rest original} (h : DropsTo rest original) :
    DropsTo (callStep visit rest) (visit >>= fun _ => original) := by
  unfold callStep
  apply drops_before
  intro limits ctx
  rw [h]
  dsimp only
  cases rest limits ctx with
  | mk result final => cases result <;> rfl

private theorem drops_args (visit : Expr → Analysis Unit) (fuel : Nat) (sources : Exprs) :
    DropsTo (callArgs visit fuel sources) (childExprs visit fuel sources) := by
  induction fuel generalizing sources with
  | zero => intro limits ctx; rfl
  | succ fuel ih =>
    rw [callArgs.eq_def, childExprs.eq_def]
    apply drops_scope
    apply drops_before
    cases sources with
    | nil => intro limits ctx; rfl
    | cons source rest => exact drops_step _ (ih rest)

theorem callChildren_drops (runExpr runBlock fuel env callee labels positions sources) :
    DropsTo (callChildren runExpr fuel env callee sources)
      (unknownChildren runExpr runBlock fuel env (.call callee labels positions sources)) := by
  cases fuel with
  | zero => intro limits ctx; rfl
  | succ fuel => exact drops_step _ (drops_args _ fuel sources)

end Benitoite.Interval.BudgetAnalysis
