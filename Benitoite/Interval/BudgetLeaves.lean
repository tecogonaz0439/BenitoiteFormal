import Benitoite.Interval.BudgetChildren

/-!
# 子を持たない未対応の式

名前と字句はそれ自体では返却しない。未対応の印を残し、既に見た式の返却の印は消さない
（設計書 01-12「Budgeted expressions and flow for interval analysis」）。
-/
namespace Benitoite.Interval.BudgetAnalysis
open Benitoite.Surface

def childlessValue : Expr → Bool
  | .funName .. | .funDicts .. | .methName .. | .primName .. | .opName .. | .opDicts ..
  | .raise .. | .nullCon .. | .conValue .. | .literal .. | .negInt .. | .negInteger8 ..
  | .negInteger16 .. | .negInteger32 .. | .negFloat .. | .negDecimal .. | .negFloat32 .. => true
  | _ => false

/-- 葉とそれ以外で、正常値・失敗可能性・番号・予算の扱いは共通である。 -/
def unsupportedWith (leaf : Bool) : Analysis BaseApprox := do
  modify fun ctx => { ctx with unsupported := true, returnUnknown := ctx.returnUnknown || !leaf }
  pure baseUnknown

abbrev unsupported := unsupportedWith false
abbrev unsupportedLeaf := unsupportedWith true

end Benitoite.Interval.BudgetAnalysis
