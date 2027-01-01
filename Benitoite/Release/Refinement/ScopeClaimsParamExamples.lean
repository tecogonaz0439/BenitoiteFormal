import Benitoite.Release.Refinement.ReferenceCalls
import Benitoite.Release.Refinement.CertificateReflectExamples

/-!
# 関数の型の仮引数で積む型の主張の例

`TelLe.param` は、後の比べの範囲に、仮引数の変数の型 `b` の主張（`A.extend b`）と、`b` の上位の型の列 `cs` の
主張（`withSelf cs`）を積む。ここでは、関数を引数に取る関数（`useSum`）と関数を返す関数（`forget`）の比べに
当たる形を作り、正規化の起きる代入（`TelLe.bind`・`TelLe.norm`）と、部分型で狭める分解
（`TelClosure.param_inputs`）に通す。

後半は、表が空でない導出の二段の推移閉包を分解する例である（表は
`total(xs: List[Integer{v | 0 <= v}]) -> Integer{v | 0 <= v}` の一行）。一段目と二段目のどちらかが仮引数を
正の整数の列に狭め、もう一方が結果の篩を、仮引数の型の主張を読んで入れる。
- 2A: 一段目が狭め、二段目が主張の列 `cs := [nonnegList]` の主張を読む（狭めた仮引数の型の主張では検査が断る）。
- 2B: 一段目が仮引数の型の主張を読み、二段目が狭める。分解は、主張を読む導出を狭めた仮引数の型の下へ移す
  （`rawBindWith` の照会の写しと、元の仮引数の型を主張の列に残すこと）。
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
    ∃ b v cs, Tel.param "xs" nonnegList (.done (.base .integer) Eff.empty) = .param "xs" b v ∧
      Ty.LeQ P [] .empty [] [] b nonnegList ∧ (∀ c ∈ cs, Ty.LeQ P [] .empty [] [] b c) ∧
      TelClosure P [] ((ResultScope.empty.extend b).withSelf cs) (Ctx.extend [] b) ([].map Pred.lift)
        (.done nonnegInt Eff.empty) v :=
  TelClosure.param_inputs (.tail .refl (param_forget_claim P))

/-! ## 表が空でない二段の狭め -/

def int : Ty := .base .integer
/-- 正の整数（`Integer{v | 0 < v}`）と、その列。 -/
def posInt : Ty := .refined int (.lt (.integer 0) (.var 0))
def posList : Ty := .list posInt
def tSig : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, []⟩
/-- `total(xs: List[Integer{v | 0 <= v}]) -> Integer{v | 0 <= v}`。 -/
def totalTable : LogicDefs :=
  [("total", CertificateReflectExamples.row tSig 0 [nonnegList] int [⟨.truth, .integer 0⟩]
    (.le (.integer 0) (.var 0)))]
def totalApp (t : Term) : Term := .app (.defined "total") tSig [some t]
/-- 使える関数に `total` を持つ範囲。 -/
def Aallow : ResultScope := ⟨["total"], none, []⟩
/-- 自己の変数の下で `0 <= total(xs)`。 -/
def goalT : Pred := .le (.integer 0) (totalApp (.var 1))
def totalCert : Certificate :=
  CertificateReflectExamples.resultCert
    ⟨Benitoite.Release.Refinement.BuiltinSchema.implies .truth goalT, .reflect (.appResult "total" []),
      [totalApp (.var 1)], []⟩
/-- `0 < v` から `0 <= v`（線形の反証）。 -/
def posCert : Certificate :=
  .refute (.consume (.consume (.consume (.derive (.combine [(0,1),(1,1)] ⟨[0,0],-2⟩) (.closeLinear 2)))))

theorem pos_nonneg_checked :
    CertificateKernel.check totalTable ((Aallow.extend int).withSelf []).closedPart (Ctx.sortTable [some int])
      (.lt (.integer 0) (.var 0)) (.le (.integer 0) (.var 0)) posCert = true := by decide

/-- 正の整数の列は、非負の整数の列の部分型である。 -/
theorem pos_le_nonneg (P : Program) : Ty.LeQ P totalTable Aallow [] [] posList nonnegList :=
  .list (.refine (cs := []) .refl (fun _ hc => nomatch hc)
    (by simp [Pred.Sorted, Term.HasSort, Term.Shape, Term.References, Term.VarsIn, Ctx.Readable, Ordinary,
      Ty.core, int, Ty.HasSort, Ty.sort?])
    (by simp [Pred.Sorted, Term.HasSort, Term.Shape, Term.References, Term.VarsIn, Ctx.Readable, Ordinary,
      Ty.HasSort, Ty.sort?])
    (Entails.checked pos_nonneg_checked (.hyp List.mem_cons_self)))

/-- 結果の篩を読む核の検査は、非負の整数の列の主張（番号 1）を読んで通る。 -/
theorem total_checked :
    CertificateKernel.check totalTable
      ((((Aallow.extend posList).withSelf [nonnegList]).extend int).withSelf []).closedPart
      (Ctx.sortTable (some int :: Ctx.extend [] posList)) .truth goalT totalCert = true := by decide

-- 狭めた仮引数の型（正の整数の列）の主張だけでは、仮引数の篩が合わないので断る。
#guard !CertificateKernel.check totalTable
  ((((Aallow.extend posList).withSelf []).extend int).withSelf []).closedPart
  (Ctx.sortTable (some int :: Ctx.extend [] posList)) .truth goalT totalCert

theorem total_checked_nonneg :
    CertificateKernel.check totalTable
      ((((Aallow.extend nonnegList).withSelf []).extend int).withSelf []).closedPart
      (Ctx.sortTable (some int :: Ctx.extend [] nonnegList)) .truth goalT totalCert = true := by decide

private theorem goalT_sorted_pos : goalT.Sorted (Ctx.extend [] posList) (some int) := by
  simp [goalT, totalApp, tSig, posList, posInt, int, Pred.Sorted, Term.HasSort, Term.Shape, Term.References,
    Term.VarsIn, varsInSlots, varsInSlot, Ctx.Readable, Ctx.extend, Ordinary, Ty.shiftV, Ty.core]

private theorem goalT_sorted_nonneg : goalT.Sorted (Ctx.extend [] nonnegList) (some int) := by
  simp [goalT, totalApp, tSig, nonnegList, nonnegInt, int, Pred.Sorted, Term.HasSort, Term.Shape, Term.References,
    Term.VarsIn, varsInSlots, varsInSlot, Ctx.Readable, Ctx.extend, Ordinary, Ty.shiftV, Ty.core]

/-- 2A の一段目: 仮引数を正の整数の列に狭める。 -/
theorem narrow_first (P : Program) :
    TelLe P totalTable Aallow [] [] (.param "xs" nonnegList (.done int Eff.empty))
      (.param "xs" posList (.done int Eff.empty)) :=
  .param (cs := []) (pos_le_nonneg P) (fun _ hc => nomatch hc) (.done .refl (Eff.Covers.refl _ _ _))

/-- 2A の二段目: 主張の列 `[nonnegList]` の主張を読んで、結果に篩を入れる。 -/
theorem read_second (P : Program) :
    TelLe P totalTable Aallow [] [] (.param "xs" posList (.done int Eff.empty))
      (.param "xs" posList (.done (.refined int goalT) Eff.empty)) :=
  .param (cs := [nonnegList]) .refl
    (fun c hc => by cases List.mem_singleton.mp hc; exact pos_le_nonneg P)
    (.done (.introduce (cs := []) (fun _ hc => nomatch hc) goalT_sorted_pos
      (Entails.checked total_checked .truth)) (Eff.Covers.refl _ _ _))

/-- 2A: 二段の推移閉包を分解する。 -/
theorem two_step_narrow_read (P : Program) :
    ∃ b v cs, Tel.param "xs" posList (.done (.refined int goalT) Eff.empty) = .param "xs" b v ∧
      Ty.LeQ P totalTable Aallow [] [] b nonnegList ∧ (∀ c ∈ cs, Ty.LeQ P totalTable Aallow [] [] b c) ∧
      TelClosure P totalTable ((Aallow.extend b).withSelf cs) (Ctx.extend [] b) ([].map Pred.lift)
        (.done int Eff.empty) v :=
  TelClosure.param_inputs (.tail (.tail .refl (narrow_first P)) (read_second P))

/-- 2B の一段目: 仮引数の型（非負の整数の列）の主張を読んで、結果に篩を入れる。 -/
theorem read_first (P : Program) :
    TelLe P totalTable Aallow [] [] (.param "xs" nonnegList (.done int Eff.empty))
      (.param "xs" nonnegList (.done (.refined int goalT) Eff.empty)) :=
  .param (cs := []) .refl (fun _ hc => nomatch hc)
    (.done (.introduce (cs := []) (fun _ hc => nomatch hc) goalT_sorted_nonneg
      (Entails.checked total_checked_nonneg .truth)) (Eff.Covers.refl _ _ _))

/-- 2B の二段目: 仮引数を正の整数の列に狭める。 -/
theorem narrow_second (P : Program) :
    TelLe P totalTable Aallow [] [] (.param "xs" nonnegList (.done (.refined int goalT) Eff.empty))
      (.param "xs" posList (.done (.refined int goalT) Eff.empty)) :=
  .param (cs := []) (pos_le_nonneg P) (fun _ hc => nomatch hc) (.done .refl (Eff.Covers.refl _ _ _))

/-- 2B: 主張を読む一段目の導出を、二段目の狭めた仮引数の型の下へ移して分解する。 -/
theorem two_step_read_narrow (P : Program) :
    ∃ b v cs, Tel.param "xs" posList (.done (.refined int goalT) Eff.empty) = .param "xs" b v ∧
      Ty.LeQ P totalTable Aallow [] [] b nonnegList ∧ (∀ c ∈ cs, Ty.LeQ P totalTable Aallow [] [] b c) ∧
      TelClosure P totalTable ((Aallow.extend b).withSelf cs) (Ctx.extend [] b) ([].map Pred.lift)
        (.done int Eff.empty) v :=
  TelClosure.param_inputs (.tail (.tail .refl (read_first P)) (narrow_second P))

end Benitoite.Release.Refinement.ScopeClaimsParamExamples
