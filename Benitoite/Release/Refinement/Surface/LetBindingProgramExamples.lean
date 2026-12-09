import Benitoite.Release.Refinement.Surface.LetBindingCompletion
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

namespace Benitoite.Release.Refinement.Surface.LetBindingProgramExamples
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
private def proved : Check.Input := {input with logicCertificates := fun path _ => if path.reverse.take 3 = [1,0,1] then some numericProof else none}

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

private def material : CheckTables.Materials := {defs := [
  ("needPositive",{toFunDecl := needPositive, body := .empty}),
  ("main",{
    tparams := [], neffs := 0, names := [], params := [], ret := .base .unit, eff := Eff.empty,
    body := .bind .bind int five (.last (call (.local 0)))})]}
private def source : ProgramSource := {functions := fun f => if f = "main" then [([],inferred)] else []}
private def completed : Program := completeProgram source material.program
private def acceptance : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100,100⟩,⟨100,100⟩⟩, methodKey := fun i m => i ++ "." ++ m}

/-- 補完した同じプログラムを、型付けと必須の判定を含む実受理入口へ渡す。 -/
theorem completed_program_accepted :
    CheckAccept.checkProgramAccepted (material.input proved) acceptance completed = .ok () := by cbv

end Benitoite.Release.Refinement.Surface.LetBindingProgramExamples
