import Benitoite.Release.Refinement.StandardOperatorPrecisionModel
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials

namespace Benitoite.Release.Refinement.Surface.OperatorPrecisionExamples
open StandardOperatorPrecision
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section

private def completed : Builtins :=
  StandardModel.complete StandardModel.nameLists (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions

/-- 実入口が読む完成表の同じ行を使う。 -/
private theorem integer_lookup :
    completed.sig "%Integer.add.refined" = some (Entry.add .integer64).signature :=
  StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.add .integer64)
private theorem float_lookup :
    completed.sig "%Float32.greater.refined" = some (Entry.order .float32 .gt).signature :=
  StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .float32 .gt)
attribute [local cbv_opaque] completed StandardModel.complete
attribute [local cbv_eval] integer_lookup float_lookup

private def one : Expr := .literal (.integer ⟨1,by decide⟩)
private def two : Expr := .literal (.integer ⟨2,by decide⟩)
private def add (left right : Expr) : Expr :=
  .call (.primName "%Integer.add.refined" [] [] []) [some "left",some "right"] [0,1] (.cons left (.cons right .nil))
private def nanCompare : Expr :=
  .call (.primName "%Float32.greater.refined" [] [] []) [some "left",some "right"] [0,1]
    (.cons (.literal (.float32 2143289344)) (.cons (.literal (.float32 0)) .nil))
private def intResult : Ty := (Entry.add .integer64).result (.integer 1) (.integer 2)
private def floatResult : Ty := (Entry.order .float32 .gt).result (.float32 2143289344) (.float32 0)
private def declarations : Declarations := {funs := fun _ => none,cons := fun _ => none}
private def input : Check.Input := {
  D := declarations,
  builtinSource := .custom completed,
  admitsDec := fun name _ ts => (dispatch name).isSome && ts.isEmpty,
  opPrim := fun _ _ => none,formation := {atoms := StandardSupport.atoms,ctors := fun _ => []},proofSteps := 1000 }

/-- 完成表の全署名の有限支持と、精密名だけの許容判定を独立に証明する。 -/
theorem input_sound : input.Sound := by
  refine ⟨⟨?_,?_⟩,⟨⟨?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro c cd h; cases h
  · intro c cd h; cases h
  · intro i d h; cases h
  · intro f d h; cases h
  · intro b sg h; exact StandardSupport.complete _ _ h
  · intro o d h; cases h
  · intro c cd m ms h; cases h
  · intro f d h; cases h
  · intro C a p h; cases h
  · intro b sg C ts lookup _ accepted
    change ((dispatch b).isSome && ts.isEmpty) = true at accepted
    obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp accepted
    cases selected : dispatch b with
    | none => simp [selected] at hd
    | some entry =>
      have name : b = entry.name := of_decide_eq_true (List.find?_some (p := fun e : Entry => decide (b = e.name)) selected)
      subst b
      have same : sg = entry.signature := Option.some.inj
        (lookup.symm.trans (StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ entry))
      subst sg
      cases ts with
      | nil => rfl
      | cons _ _ => cases ht
  · intro b rs h; cases h
  · intro o t b ts h; cases h

private def inferredAs (body : Expr) (target : Ty) : Bool :=
  match Check.checkExpr input [] [] [] none .other [] body with
  | .error _ => false
  | .ok (a,e) => CheckCompare.rawTyEq input.formation.atoms a target &&
      CheckCompare.rawEffEq input.formation.atoms e Eff.empty

/-- 値の二引数を閉じた精密型と、wrong sortの拒否を実入口で確認する。 -/
theorem inferred_types :
    inferredAs (add one two) intResult = true ∧ inferredAs nanCompare floatResult = true ∧
    (Check.checkExpr input [] [] [] none .other [] (add (.literal (.boolean true)) two)).toBool = false := by cbv

private def opened (body : Expr) (result : Ty) : Bool :=
  match CheckOpenInfer.inferBlockExpected input {logic := input.logicCertificates}
      [] [] [] [] [] none .tail [] (.last body) result Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt input [] [] [] [] [] none .tail [] (.last body)
      result Eff.empty (CheckFinite.guide [] s.guide)

theorem open_calls : opened (add one two) intResult = true ∧ opened nanCompare floatResult = true ∧
    opened (add (.literal (.boolean true)) two) intResult = false := by cbv

private def material (body : Expr) (result : Ty) : CheckTables.Materials := {defs := [
  ("main",{
    tparams := [],neffs := 0,names := [],params := [],ret := result,
    eff := Eff.empty,body := .last body})]}
private def required : CheckAccept.AcceptInput := {
  ok := "Ok",rules := fun _ => none,limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,methodKey := fun i m => i ++ "." ++ m }
private def accepted (body : Expr) (result : Ty) : Bool :=
  let m := material body result
  (CheckAccept.checkProgramAccepted (m.input input) required m.program).toBool

/-- 同じ表の精密な呼出しを、実定義と全プログラムの受理まで検査する。 -/
theorem programs : accepted (add one two) intResult = true ∧ accepted nanCompare floatResult = true ∧
    accepted (add (.literal (.boolean true)) two) intResult = false := by cbv

/-- 完成表の同じ実δで、あふれ・NaN・正常な整数を区別する。 -/
theorem replies :
    completed.delta (Entry.add .integer8).name [] [] [] [.const (.integer8 127),.const (.integer8 1)] = some (.err "IntegerOverflow") ∧
    completed.delta (Entry.order .float32 .gt).name [] [] [] [.const (.float32 2143289344),.const (.float32 0)] = some (.val (.const (.boolean false))) ∧
    completed.delta (Entry.add .integer64).name [] [] [] [.const (.integer ⟨1,by decide⟩),.const (.integer ⟨2,by decide⟩)] =
      some (.val (.const (.integer ⟨3,by decide⟩))) := by
  unfold completed
  constructor
  · rw [StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.add .integer8)]
    rfl
  constructor
  · rw [StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.order .float32 .gt)]
    rfl
  · rw [StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.add .integer64)]
    rfl

/-- NaNのgreaterが偽でも、lessOrEqualが真になるとは限らない。 -/
theorem nan_boundary :
    (Pred.not (.compare .float32 .gt (.float32 2143289344) (.float32 0))).interpret SymbolModel.empty (fun _ => none) = true ∧
    (Pred.compare .float32 .le (.float32 2143289344) (.float32 0)).interpret SymbolModel.empty (fun _ => none) = false := by decide

end
end Benitoite.Release.Refinement.Surface.OperatorPrecisionExamples
