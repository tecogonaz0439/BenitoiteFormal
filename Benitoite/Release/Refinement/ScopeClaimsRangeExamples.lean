import Benitoite.Release.Refinement.Shift
import Benitoite.Release.Refinement.RangeSubst
import Benitoite.Release.Refinement.CertificateReflectExamples

/-!
# 範囲変数を含む型の主張を読む部分型の例

表が空でない導出で、範囲変数を含む型の主張を読んで結果の篩を入れ（`Ty.LeQ.introduce`）、範囲の具体化
（`Ty.LeQ.instR`）と値の変数のずらし（`Ty.LeQ.shiftV`）に通す。

- 表は、`countPaths(xs: List[Scope.PathIn[Top]]) -> Integer{r | 0 <= r}` の一行である（単相）。
- 文脈は `xs: List[Scope.PathIn[R]]`（`R` は範囲変数 0）で、範囲は `xs` の型の主張を持つ。list の位置の実引数は
  範囲の主張を求めるので、結果の篩を読む核の検査は、この主張を読んで通る。主張を抜くと検査は断る。
- 範囲の具体化 `R := data` の後は、主張の型が `List[Scope.PathIn[data]]` に書き換わる。
-/
namespace Benitoite.Release.Refinement.ScopeClaimsRangeExamples
open Benitoite.Release.Refinement

def int : Ty := .base .integer
/-- `List[Scope.PathIn[ix]]`。 -/
def pathListTy (ix : RangeIx) : Ty := .list (.scoped "Scope.PathIn" .path ix)
def cpSig : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, []⟩
def nonNeg : Pred := .le (.integer 0) (.var 0)
/-- `countPaths(xs: List[Scope.PathIn[Top]]) -> Integer{r | 0 <= r}`。 -/
def countPathsTable : LogicDefs :=
  [("countPaths", CertificateReflectExamples.row cpSig 0 [pathListTy (.fixed .top)] int
    [⟨.truth, .integer 0⟩] nonNeg)]
def cpApp (t : Term) : Term := .app (.defined "countPaths") cpSig [some t]

/-- 文脈 `xs: List[Scope.PathIn[R]]`。 -/
def Γ : Ctx := [some (pathListTy (.rvar 0))]
/-- `xs` の型の主張を持つ範囲。 -/
def A : ResultScope := ⟨["countPaths"], none, [(.var 0, pathListTy (.rvar 0))]⟩
/-- 同じ範囲から主張を抜いたもの。 -/
def A₀ : ResultScope := ⟨["countPaths"], none, []⟩
/-- 自己の変数の下で `0 <= countPaths(xs)`。 -/
def goal : Pred := .le (.integer 0) (cpApp (.var 1))
def cpCert : Certificate :=
  CertificateReflectExamples.resultCert
    ⟨Benitoite.Release.Refinement.BuiltinSchema.implies .truth goal, .reflect (.appResult "countPaths" []), [cpApp (.var 1)], []⟩

/-- 核の検査は、範囲変数を含む型の主張（番号をずらした `xs` の主張）を読んで通る。 -/
theorem cp_checked :
    CertificateKernel.check countPathsTable ((A.extend int).withSelf []).closedPart
      (Ctx.sortTable (some int :: Γ)) .truth goal cpCert = true := by decide

-- 主張を抜いた範囲では、list の位置の実引数の主張が無いので断る。
#guard !CertificateKernel.check countPathsTable ((A₀.extend int).withSelf []).closedPart
  (Ctx.sortTable (some int :: Γ)) .truth goal cpCert

/-- 主張を読む照会で、整数に結果の篩を入れる。 -/
theorem cp_intro (P : Program) : Ty.LeQ P countPathsTable A Γ [] int (.refined int goal) :=
  .introduce (cs := []) (fun _ hc => nomatch hc)
    (by simp [goal, cpApp, cpSig, Γ, int, pathListTy, Pred.Sorted, Term.HasSort, Term.Shape, Term.References,
      Term.VarsIn, varsInSlots, varsInSlot, Ctx.Readable, Ordinary, Ty.core])
    (Entails.checked cp_checked .truth)

/-- 範囲を具体化する `R := data`。 -/
def dataPath : RangeExpr := .absolute (.path (.tree ["data"]))

/-- 範囲の具体化を通す。行き先の範囲は、主張の型の範囲を同じく具体化したものである。 -/
theorem cp_inst (P : Program) :
    Ty.LeQ P countPathsTable (A.rawBind (.rangesOnly [dataPath])) (Γ.mapRanges (rangeAt 0 [dataPath])) []
      (int.instR [dataPath]) ((Ty.refined int goal).instR [dataPath]) :=
  (cp_intro P).instR [dataPath]

/-- 具体化した範囲の主張の型は `List[Scope.PathIn[data]]` である。 -/
theorem cp_inst_claims :
    (A.rawBind (.rangesOnly [dataPath])).typed = [(.var 0, pathListTy (.fixed dataPath))] := rfl

/-- 表が空でない導出を、値の変数のずらし（改名の置換の `rawBind`）にも通す。 -/
theorem cp_shift (P : Program) :
    Ty.LeQ P countPathsTable ((A.rawBind (.rangesOnly [dataPath])).shiftV 1 0)
      ((Γ.mapRanges (rangeAt 0 [dataPath])).shiftV 1 0) []
      ((int.instR [dataPath]).shiftV 1 0) (((Ty.refined int goal).instR [dataPath]).shiftV 1 0) :=
  (cp_inst P).shiftV 1 0

end Benitoite.Release.Refinement.ScopeClaimsRangeExamples
