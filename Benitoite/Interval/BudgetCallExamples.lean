import Benitoite.Interval.BudgetReturned

/-!
# 未認定の呼出しでの早期返却と別本体

直接の子のキー、入れ子での保存順、既存の予算、返却先の境界を確かめる
（設計書 01-12「Saving and guaranteeing independent inputs in interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis.CallExamples
open Benitoite.Surface Benitoite.Release

private def key : OperationKey := ⟨"Example.call", 0⟩
private def env := AbstractEnv.ofLocals []
private def run (source : Expr) := analyzeExpr {} {} 64 env key source
private def fn : Expr := .funName "Example.identity" [] []
private def call (arg : Expr) : Expr := .call fn [none] [0] (.cons arg .nil)
private def seven : Expr := .returnE (.base .integer) (.literal (.integer ⟨7, by decide⟩))
private def nine : Expr := .returnE (.base .integer) (.literal (.integer ⟨9, by decide⟩))
private def after (e : Expr) : Expr := .block (.discard e (.last seven))
private def early : Expr := .ite (.local 0) (.last nine) (.last (.literal (.integer ⟨0, by decide⟩)))
private def two : Expr := .call fn [some "y", some "x"] [1, 0] (.cons (.paren seven) (.cons nine .nil))
private def concrete : ConcreteEnv := ⟨[], [], fun _ => none⟩

-- 引数名の順に並べ替えない。呼び先が一出現、最初の引数が三出現なので次のキーは 5。
example : EvalPartial concrete ⟨two, .base .integer, key⟩ (.returned (.integer ⟨9, by decide⟩)) [] :=
  .unknownCallReturned _ _ _ _ _ _ _ ⟨nine, ⟨key.definition, 5⟩⟩ (.base .integer) _ []
    (Or.inr (Or.inr rfl)) (.later (.later .here))
    (.returnE _ _ _ _ (.base .integer) _ _ (.integer _ _ ⟨9, by decide⟩))

private def abrupt : Expr := .call seven [none] [0] (.cons nine .nil)
example : EvalPartial concrete ⟨abrupt, .base .integer, key⟩ (.returned (.integer ⟨7, by decide⟩)) [] :=
  .unknownCallReturned _ _ _ _ _ _ _ ⟨seven, childKey key []⟩ (.base .integer) _ []
    (Or.inr (Or.inr rfl)) .here
    (.returnE _ _ _ _ (.base .integer) _ _ (.integer _ _ ⟨7, by decide⟩))

private def nested : Nat → Expr
  | 0 => nine
  | n + 1 => call (nested n)

private def boundaries : List Expr := [
  .partialCall fn ["x"] (.hole none 0 (.base .integer) .nil) (.base .integer) .empty,
  .handleE (.last nine) .nil, .pipe .unit fn, .lam [] [] (.base .integer) .empty (.last nine),
  .block (.discard (.handleE (.last .unit) .nil) (.last .unit))]

#guard
  let cases : List (Expr × Interval .integer64 × List Nat) := [
    (call early, normalize 9 9, [2, 1]), (call (call early), normalize 9 9, [2, 4, 3, 1]),
    (two, normalize 7 9, [5, 2, 1]), (abrupt, normalize 7 9, [3, 1]),
    (call .unit, .bottom, [2, 1]), (after (call .unit), normalize 7 7, [3, 2]),
    (after (call early), normalize 7 9, [3, 2]), (after (call (call early)), normalize 7 9, [3, 5, 4, 2])]
  cases.all fun (e, expected, order) =>
    let r := run e
    r.coverage == .unsupported && !r.context.returnUnknown && r.returned.integer == expected &&
      r.context.independentRev.map (·.key.surfacePreorder) == order

-- 別本体や保護本体の 9 を直接合わせず、子の途中で立った印も親に残す。
#guard boundaries.all fun e =>
  let r := run (after (call e))
  r.context.unsupported && r.context.returnUnknown && r.returned.integer == top &&
    r.approx.returned.integer == normalize 7 7

#guard
  let r := analyzeExpr {} {} 256 env key (nested 100)
  r.returned.integer == normalize 9 9 && r.approx.integer == top && r.approx.mayFail &&
    r.context.next.surfacePreorder == 202 && r.context.independentRev.length == 200 &&
    decide (r.context.budget.body = ⟨804, 0, 402, 704⟩)

-- 呼び先の独立入力が深さで停止すると、親も同じ理由で停止する。
#guard
  let r := analyzeExpr {} {} 2 env key (call .unit)
  r.coverage == .stopped .depth && r.returned.integer == top &&
    (r.context.independentRev.map (·.result.isOk)) == [false]

-- 固定引数と構成子の引数は独立に解析するが、通常の呼出しのように合流しない。
private def nonOrdinary : List Expr := [
  .partialCall (.funName "Example.pair" [] []) ["second"]
    (.expr (some "first") 0 early (.hole (some "second") 1 (.base .integer) .nil)) (.base .integer) .empty,
  .conCall "Example.Color.Rgb" [] (.cons early (.cons (.literal (.integer ⟨0, by decide⟩))
    (.cons (.literal (.integer ⟨0, by decide⟩)) .nil)))]

#guard
  let reports := nonOrdinary.map fun source => run (after source)
  let saved := reports.map fun r => r.context.independentRev.map fun child =>
    (child.key.surfacePreorder, child.result.toOption.map (·.returned.integer))
  saved = [[(3, some (normalize 9 9)), (2, some .bottom)],
           [(8, some .bottom), (7, some .bottom), (2, some (normalize 9 9))]] ∧
    (reports.all fun r => r.context.unsupported && r.context.returnUnknown &&
      r.approx.returned.integer == normalize 7 7 && r.returned.integer == top &&
      r.approx.warnings.isEmpty) = true

end Benitoite.Interval.BudgetAnalysis.CallExamples
