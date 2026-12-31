import Benitoite.Release.Refinement.ClosedClaims

/-!
# 閉じた主張の例

`predBind` は述語の中の署名を変えないが、変数の像の項が型変数を持つ署名の適用なら、像の述語はその署名を持つ。

範囲に積んでよい主張の型（`Ty.claimable`）は、閉じていて（型変数、関数・継続の形、篩の述語の署名の型変数を持たない）、
観測を持つ型である。`ResultScope.closedPart` は範囲の主張をそれらに絞り、使える関数と measure の項は変えない。
-/
namespace Benitoite.Release.Refinement

/-- 一般には等式にならない: 変数の像の項が型変数を持つ署名の適用なら、像の述語はその署名を持つ。 -/
def sigT0 : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, [.tvar 0]⟩

example : (Pred.le (.integer 0) (.var 0)).allSigs? (SymbolSig.tvarsBelow? 0) = true := rfl
theorem predBind_brings_sig :
    (predBind (fun _ => some (.app (.defined "f") sigT0 [some (.var 0)])) (.le (.integer 0) (.var 0))).allSigs?
      (SymbolSig.tvarsBelow? 0) = false := rfl

namespace ClosedClaimsExample

/-- 0 以上の整数。 -/
def natTy : Ty := .refined (.base .integer) (.le (.integer 0) (.var 0))

/-- 篩の述語が、型変数を持つ署名の記号を適用する整数。 -/
def sigTy : Ty := .refined (.base .integer) (.le (.integer 0) (.app (.defined "f") sigT0 [some (.var 0)]))

/-- 整数から整数への関数。 -/
def fnTy : Ty := .fn ["x"] [.base .integer] (.base .integer) (.mk (fun _ => false) [])

-- 積める: 閉じた篩型、その列、閉じた型の写像。
example : natTy.claimable = true := rfl
example : (Ty.list natTy).claimable = true := rfl
example : (Ty.map (.base .string) natTy).claimable = true := rfl

-- 積めない: 型変数、型変数を要素に持つ列、署名に型変数を持つ篩の述語、関数。
example : (Ty.tvar 0).claimable = false := rfl
example : (Ty.list (.tvar 0)).claimable = false := rfl
example : sigTy.claimable = false := rfl
example : fnTy.claimable = false := rfl
example : (Ty.list fnTy).claimable = false := rfl

-- 閉じているが観測を持たない型も積めない。
example : Ty.pathBases.closedObs = true := rfl
example : Ty.pathBases.claimable = false := rfl

/-- 積める主張と積めない主張を並べた範囲。 -/
def mixedScope : ResultScope :=
  ⟨["sumTo"], some (["sumTo"], .var 0),
    [(.var 0, natTy), (.var 1, .tvar 0), (.var 2, sigTy), (.var 3, .list natTy), (.var 4, fnTy)]⟩

-- 閉じた部分は、積める主張だけを元の順に残す。
example : mixedScope.closedPart.typed = [(.var 0, natTy), (.var 3, .list natTy)] := rfl
-- 使える関数と measure の項は変えない。
example : mixedScope.closedPart.allowed = mixedScope.allowed := rfl
example : mixedScope.closedPart.recursion = mixedScope.recursion := rfl
-- 閉じた部分をもう一度とっても変わらない。
example : mixedScope.closedPart.closedPart = mixedScope.closedPart := rfl

-- 自己の主張は、自己の変数（番号 0）に、一つずらした型で積む。
example : (ResultScope.empty.withSelf [natTy]).typed = [(.var 0, natTy.shiftV 1 0)] := rfl
example : (ResultScope.empty.withSelf [natTy, Ty.tvar 0]).closedPart.typed = [(.var 0, natTy.shiftV 1 0)] := rfl
-- ずらすのは篩の外の変数（篩の中では番号 1 以上）だけで、篩の自己の変数（番号 0）は変えない。
example : (ResultScope.empty.withSelf [.refined (.base .integer) (.le (.var 1) (.var 0))]).typed =
    [(.var 0, .refined (.base .integer) (.le (.var 2) (.var 0)))] := rfl

end ClosedClaimsExample

end Benitoite.Release.Refinement
