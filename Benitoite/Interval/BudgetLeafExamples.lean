import Benitoite.Interval.BudgetReturnFlags

/-!
# 葉の深さと返却の域

値域外の表層数値では子の走査に入らない。ほかの未対応の葉では、子がなくても
深さを確かめる（設計書 01-12「Budgeted expressions and flow for interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface Benitoite.Release

private def key : OperationKey := ⟨"Example.leaf", 0⟩
private def env := AbstractEnv.ofLocals []
private def run (fuel : Nat) := analyzeExpr {} {} fuel env key
private def seven : Expr := .returnE (.base .integer) (.literal (.integer ⟨7, by decide⟩))

#guard [Expr.literal (.integer8 128), .negInteger8 129].all fun source =>
  let result := run 1 source
  result.coverage == .unsupported && result.context.unsupported && !result.context.returnUnknown &&
    result.approx.rangeKind .integer8 == top .integer8 && result.approx.mayFail &&
    result.returned.rangeKind .integer8 == .bottom && (run 0 source).coverage == .stopped .depth

#guard [Expr.funName "identity" [] [], .literal (.string "text"), .literal (.byte 1)].all fun source =>
  let stopped := run 1 source
  let leaf := run 2 source
  let body := run 12 (.block (.discard source (.last seven)))
  stopped.coverage == .stopped .depth && !stopped.context.returnUnknown &&
    stopped.returned.integer == top && leaf.coverage == .unsupported && !leaf.context.returnUnknown &&
    leaf.returned.integer == .bottom && body.coverage == .unsupported && !body.context.returnUnknown &&
    body.returned.integer == normalize 7 7

#guard
  let source := Expr.block (.discard (.list (.base .integer) .nil) (.discard (.literal (.string "text")) (.last seven)))
  let body := run 16 source
  body.context.unsupported && body.context.returnUnknown && body.returned.integer == top

end Benitoite.Interval.BudgetAnalysis
