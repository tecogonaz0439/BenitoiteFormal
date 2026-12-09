import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials

/-! # 依存する名前付き引数の実受理

f(n: Integer, x: Integer{v | v<n})へ、ソース順x,nで渡す。
全値の直接呼び出しでは、元の値で具体化した1<2を外部証明書で検査する。
-/
namespace Benitoite.Release.Refinement.Surface.ValueBindingAcceptanceExamples
open Check CheckSubtyping
set_option maxHeartbeats 4000000
private def int : Ty := .base .integer
private def one : Expr := .literal (.integer ⟨1,by decide⟩)
private def two : Expr := .literal (.integer ⟨2,by decide⟩)
private def three : Expr := .literal (.integer ⟨3,by decide⟩)
private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def decl : FunDecl := {
  tparams := [], neffs := 0, names := ["n","x"],
  params := [int,.refined int (.lt (.var 0) (.var 1))], ret := .base .unit, eff := Eff.empty }
private def call (x : Expr) : Expr :=
  .call (.funName "f" [] []) [some "x",some "n"] [1,0] (.cons x (.cons two .nil))
/-- 元の値で依存列を具体化し、1<2だけを閉評価する。 -/
private def numeric : ExchangeCertificate := {
  certificate := .leaf ⟨.lt (.integer 1) (.integer 2), .closed, [], []⟩
  actions := [] }
private def input : Check.Input := {
  D := {funs := fun f => if f = "f" then some decl else none, cons := fun _ => none},
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun _ => []}, proofSteps := 1000,
  logicCertificates := fun path _ => if path.reverse.take 2 = [1,2] then some numeric else none }
private def closed (e : Expr) : Bool := (Check.checkExpr input [] [] [] none .other [] e).toBool
private def opened (e : Expr) : Bool :=
  match CheckOpenInfer.inferBlockExpected input {logic := input.logicCertificates}
      [] [] [] [] [] none .tail [] (.last e) (.base .unit) Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt input [] [] [] [] [] none .tail [] (.last e)
      (.base .unit) Eff.empty (CheckFinite.guide [] s.guide)

/-- 同じ契約と証明書で、並べ替えた1<2を受理し、3<2とwrong sortを拒否する。 -/
theorem dependent_named :
    closed (call one) = true ∧ opened (call one) = true ∧
    (match Check.checkExpr input [] [] [] none .other [] (call three) with
     | .error error => error.kind = .rejected | .ok _ => False) ∧
    opened (call three) = false ∧
    closed (call (.literal (.boolean true))) = false := by cbv

private def materials (x : Expr) : CheckTables.Materials := {defs := [
  ("f",{toFunDecl := decl, body := .last .unit}),
  ("main",{
    tparams := [], neffs := 0, names := [], params := [], ret := .base .unit,
    eff := Eff.empty, body := .last (call x)})]}
private def accept : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100,100⟩,⟨100,100⟩⟩, methodKey := fun i m => i ++ "." ++ m }
private def programAccepted (x : Expr) : Bool :=
  let m := materials x
  (CheckAccept.checkProgramAccepted (m.input input) accept m.program).toBool

/-- 同じ有限表と実定義をプログラム全体の実入口へ渡す。 -/
theorem dependent_program : programAccepted one = true ∧ programAccepted three = false := by cbv
end Benitoite.Release.Refinement.Surface.ValueBindingAcceptanceExamples
