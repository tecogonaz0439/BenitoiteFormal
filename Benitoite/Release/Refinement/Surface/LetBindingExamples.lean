import Benitoite.Release.Refinement.Surface.LetBindingSource
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

namespace Benitoite.Release.Refinement.Surface.LetBindingExamples
open LetBindingSource Check CheckSubtyping
set_option maxHeartbeats 2400000

private def int : Ty := .base .integer
private def positive : Ty := .refined int (.lt (.integer 0) (.var 0))
private def five : Expr := .literal (.integer ⟨5, by decide⟩)
private def zero : Expr := .literal (.integer ⟨0, by decide⟩)
private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def needPositive : FunDecl := {
  tparams := [], neffs := 0, names := ["n"], params := [positive],
  ret := .base .unit, eff := Eff.empty }
private def input : Check.Input := {
  D := {funs := fun f => if f = "needPositive" then some needPositive else none, cons := fun _ => none}
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun _ => []}, proofSteps := 100 }
private def call (e : Expr) : Expr :=
  .call (.funName "needPositive" [] []) [some "n"] [0] (.cons e .nil)
private def numericProof : ExchangeCertificate := {
  certificate := .substitute (.lt (.integer 0) (.var 0)) (.integer 5) (.var 0)
    (.symm (.hyp 2)) (.leaf ⟨.lt (.integer 0) (.integer 5), .closed, [], []⟩) .integer
  actions := [] }
private def proved : Check.Input := {input with logicCertificates := fun path _ => if path = [1,0,1] then some numericProof else none}
private def inferred : LetSourceInfo := ⟨.inferred,.named⟩
private def body (e : Expr) (info : LetSourceInfo := inferred) : Block :=
  completeLet input.D.dataConstructors info .bind int e (.last (call (.local 0)))
private def checked (q : Check.Input) (b : Block) : Bool :=
  (Check.checkBlock q [] [] [] none .other [] b).toBool
private def checkedOpen (q : Check.Input) (b : Block) : Bool :=
  match CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} [] [] [] [] [] none .tail [] b (.base .unit) Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt q [] [] [] [] [] none .tail [] b (.base .unit) Eff.empty
      (CheckFinite.guide q.formation.atoms s.guide)

theorem positive_let : checked proved (body five) = true ∧ checked proved (body zero) = false := by cbv
theorem positive_let_open : checkedOpen proved (body five) = true ∧ checkedOpen proved (body zero) = false := by cbv

private def unusedProofInput : Check.Input := {input with logicCertificates := fun path _ => if path = [0] then some {certificate := .use 99, actions := []} else none}

/-- 元の入力で未使用だった証明書を、新しい反射性の問い合わせに転用しない。 -/
theorem unused_certificate_preserved :
    checked unusedProofInput (.bind .bind int five (.last .unit)) = true ∧
    checked unusedProofInput (completeLet input.D.dataConstructors inferred .bind int five (.last .unit)) = true := by cbv

mutual
  private def damageRefl : Check.Guide → Check.Guide
    | .node .E_Refine h children => .node .E_Refine {h with proofs := [{certificate := .use 999, actions := []}]} children
    | .node rule h children => .node rule h (damageChildren children)
    | g => g
  private def damageChildren : List Check.Guide → List Check.Guide
    | [] => []
    | g :: gs => damageRefl g :: damageChildren gs
end

private def independentRecheck : Bool :=
  let b := completeLet input.D.dataConstructors inferred .bind int five (.last .unit)
  match CheckInfer.inferBlock input {logic := input.logicCertificates} [] [] [] [] [] none .other [] b with
  | .error _ => false
  | .ok s =>
      let g := CheckFinite.guide input.formation.atoms s.guide
      Check.checkBlockAt input [] [] [] [] [] none .other [] b s.type s.effect g &&
        !Check.checkBlockAt input [] [] [] [] [] none .other [] b s.type s.effect
          (CheckFinite.guide input.formation.atoms (damageRefl s.guide))

/-- 自動生成もE_Refineの反射性の葉を改ざんすればB_Bindの再検査で断る。 -/
theorem letBinding_checked : independentRecheck = true := by cbv

end Benitoite.Release.Refinement.Surface.LetBindingExamples
