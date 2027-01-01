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

/-! ## 要素の sort が合わない主張は読まない

`xs` の主張の型を `List[String]` にした範囲では、list の位置の実引数が求める要素の sort（道の範囲）が合わないので、
核の検査は断る。この主張は積んでよい型のもの（`Ty.claimable`）なので、`closedPart` で落ちたのではない。 -/
/-- `xs` に `List[String]` の主張を付けた範囲。 -/
def Astr : ResultScope := ⟨["countPaths"], none, [(.var 0, .list (.base .string))]⟩

#guard Ty.claimable (.list (.base .string))
#guard ((Astr.extend int).withSelf []).closedPart.typed.length = 2
#guard !CertificateKernel.check countPathsTable ((Astr.extend int).withSelf []).closedPart
  (Ctx.sortTable (some int :: Γ)) .truth goal cpCert

/-! ## 仮引数の主張（`TelLe.param`）を範囲の具体化に通す

関数の型 `(xs: List[Scope.PathIn[R]]) -> Integer` を、`(xs: List[Scope.PathIn[R]]) -> Integer{r | 0 <= countPaths(xs)}`
の部分型にする。外の範囲は主張を持たず、`TelLe.param` が仮引数 `xs` の型の主張を生み、後の型の比べがその主張を読む。
その後に、関数の型ごと `R := data` で具体化する（`TelLe.instR`・`TelClosure.instR`・`Ty.LeQ.instR`）。 -/
/-- 主張を持たない外の範囲。 -/
def A₁ : ResultScope := ⟨["countPaths"], none, []⟩
def weakTel : Tel := .param "xs" (pathListTy (.rvar 0)) (.done int Eff.empty)
def strongTel : Tel := .param "xs" (pathListTy (.rvar 0)) (.done (.refined int goal) Eff.empty)

/-- 仮引数を束縛した範囲は、`xs` の型の主張を持つ範囲 `A` になる。 -/
theorem param_scope : (A₁.extend (pathListTy (.rvar 0))).withSelf [] = A := rfl
/-- 仮引数を束縛した文脈は `Γ` になる。 -/
theorem param_ctx : Ctx.extend [] (pathListTy (.rvar 0)) = Γ := rfl

/-- `TelLe.param` が生んだ主張を、後の型の比べ（例 1 の `cp_intro`）が読む。 -/
theorem tel_param (P : Program) : TelLe P countPathsTable A₁ [] [] weakTel strongTel := by
  have h : TelLe P countPathsTable ((A₁.extend (pathListTy (.rvar 0))).withSelf [])
      (Ctx.extend [] (pathListTy (.rvar 0))) [] (.done int Eff.empty) (.done (.refined int goal) Eff.empty) := by
    rw [param_scope, param_ctx]
    exact .done (cp_intro P) (Eff.Covers.refl _ _ _)
  exact .param (cs := []) .refl (fun _ hc => nomatch hc) h

/-- 関数の型の比べ。 -/
theorem fn_le (P : Program) :
    Ty.LeQ P countPathsTable A₁ [] [] (.dependentFn weakTel) (.dependentFn strongTel) :=
  .dependentFn (.tail .refl (tel_param P))

/-- 仮引数の比べを `R := data` で具体化する。 -/
theorem tel_inst (P : Program) :
    TelLe P countPathsTable (A₁.rawBind (.rangesOnly [dataPath])) (Ctx.mapRanges [] (rangeAt 0 [dataPath])) []
      (weakTel.instR [dataPath]) (strongTel.instR [dataPath]) :=
  (tel_param P).instR [dataPath]

/-- 具体化した仮引数の型は `List[Scope.PathIn[data]]` である（正規化の前の形）。`TelLe.param` はこの型の主張を生む。 -/
theorem weakTel_inst : ∃ u, weakTel.instR [dataPath] = Tel.norm (.param "xs" (pathListTy (.fixed dataPath)) u) := by
  rw [Tel.instR_eq_bind]; exact ⟨_, rfl⟩

/-- 閉包の形でも具体化する。 -/
theorem tel_closure_inst (P : Program) :
    TelClosure P countPathsTable (A₁.rawBind (.rangesOnly [dataPath])) (Ctx.mapRanges [] (rangeAt 0 [dataPath])) []
      (weakTel.instR [dataPath]) (strongTel.instR [dataPath]) :=
  (TelClosure.tail .refl (tel_param P)).instR [dataPath]

/-- 関数の型ごと具体化する。 -/
theorem fn_inst (P : Program) :
    Ty.LeQ P countPathsTable (A₁.rawBind (.rangesOnly [dataPath])) (Ctx.mapRanges [] (rangeAt 0 [dataPath])) []
      ((Ty.dependentFn weakTel).instR [dataPath]) ((Ty.dependentFn strongTel).instR [dataPath]) :=
  (fn_le P).instR [dataPath]

end Benitoite.Release.Refinement.ScopeClaimsRangeExamples
