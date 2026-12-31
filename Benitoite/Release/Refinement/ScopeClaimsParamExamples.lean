import Benitoite.Release.Refinement.ReferenceCalls

/-!
# 関数の型の仮引数で積む型の主張の例

`TelLe.param` は、後の比べの範囲に、仮引数の変数の型 `b` の主張（`A.extend b`）と、`b` の上位の型の列 `cs` の
主張（`withSelf cs`）を積む。ここでは、関数を引数に取る関数（`useSum`）と関数を返す関数（`forget`）の比べに
当たる形を作り、正規化の起きる代入（`TelLe.bind`・`TelLe.norm`）と、部分型で狭める分解
（`TelClosure.param_inputs`）に通す。
-/
namespace Benitoite.Release.Refinement.ScopeClaimsParamExamples
open Benitoite.Release.Refinement

/-- 非負の整数（`Integer{v | 0 <= v}`）。 -/
def nonnegInt : Ty := .refined (.base .integer) (.le (.integer 0) (.var 0))
/-- 非負の整数の列（`List[Integer{v | 0 <= v}]`）。 -/
def nonnegList : Ty := .list nonnegInt
/-- 整数の列（`nonnegList` の上位の型）。 -/
def intList : Ty := .list (.base .integer)

/-- 結果の篩を忘れる比べ（`function(xs: List[Integer{v | 0 <= v}]) -> Integer{v | 0 <= v}` から
`function(xs: List[Integer{v | 0 <= v}]) -> Integer`）。主張の列は空である。 -/
theorem param_forget (P : Program) :
    TelLe P [] .empty [] [] (.param "xs" nonnegList (.done nonnegInt Eff.empty))
      (.param "xs" nonnegList (.done (.base .integer) Eff.empty)) :=
  .param (cs := []) .refl (fun _ hc => nomatch hc) (.done .forget (Eff.Covers.refl _ _ _))

/-- 同じ比べで、仮引数の変数に上位の型 `intList` の主張も積む。 -/
theorem param_forget_claim (P : Program) :
    TelLe P [] .empty [] [] (.param "xs" nonnegList (.done nonnegInt Eff.empty))
      (.param "xs" nonnegList (.done (.base .integer) Eff.empty)) :=
  .param (cs := [intList]) .refl
    (fun c hc => by cases List.mem_singleton.mp hc; exact .list .forget)
    (.done .forget (Eff.Covers.refl _ _ _))

/-- 正規化の起きる恒等の代入に通す（`TelLe.bind` の `param` の枝は、主張の列の先頭に仮引数の像を足す）。 -/
theorem param_forget_claim_norm (P : Program) :
    TelLe P [] .empty [] []
      (Tel.norm (.param "xs" nonnegList (.done nonnegInt Eff.empty)))
      (Tel.norm (.param "xs" nonnegList (.done (.base .integer) Eff.empty))) :=
  (param_forget_claim P).norm

/-- 推移閉包から、同じ先頭名と仮引数の部分型と後続の関係を取り出す。 -/
theorem param_forget_claim_inputs (P : Program) :
    ∃ b v, Tel.param "xs" nonnegList (.done (.base .integer) Eff.empty) = .param "xs" b v ∧
      Ty.LeQ P [] .empty [] [] b nonnegList ∧
      TelClosure P [] .empty (Ctx.extend [] b) ([].map Pred.lift) (.done nonnegInt Eff.empty) v :=
  TelClosure.param_inputs (.tail .refl (param_forget_claim P))

end Benitoite.Release.Refinement.ScopeClaimsParamExamples
