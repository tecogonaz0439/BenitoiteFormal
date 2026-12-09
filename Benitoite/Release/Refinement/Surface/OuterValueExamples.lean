import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer
import Benitoite.Release.Refinement.Surface.CheckOuterValuesFree
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials

/-! # 呼び出しの結果を元の値で閉じる例

推論した結果型を期待する独立の型と比較し、同じ案内を実検査器へ渡す。
-/
namespace Benitoite.Release.Refinement.Surface.OuterValueExamples
open Check CheckSubtyping CheckOuterValues
set_option maxHeartbeats 4000000

private def int : Ty := .base .integer
private def one : Expr := .literal (.integer ⟨1, by decide⟩)
private def two : Expr := .literal (.integer ⟨2, by decide⟩)
private def equalTo (u : Term) : Ty := .refined int (.eq (.var 0) u)
private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def identity : FunDecl := {
  tparams := [], neffs := 0, names := ["n"], params := [int],
  ret := equalTo (.var 1), eff := Eff.empty }
private def sum : FunDecl := {
  tparams := [], neffs := 0, names := ["a","b"], params := [int,int],
  ret := equalTo (.add (.var 2) (.var 1)), eff := Eff.empty }
private def nanIdentity : FunDecl := {
  tparams := [], neffs := 0, names := ["n"], params := [.base .float32],
  ret := .refined (.base .float32) (.floatClass .binary32 .nan (.var 1)), eff := Eff.empty }
private def input : Check.Input := {
  D := {funs := fun f => if f = "id" then some identity else
          if f = "sum" then some sum else if f = "nan" then some nanIdentity else none,
        cons := fun _ => none},
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun _ => []}, proofSteps := 1000 }
private def call (e : Expr) : Expr := .call (.funName "id" [] []) [some "n"] [0] (.cons e .nil)
private def checked (q : Check.Input) (Γ : Ctx) (e : Expr) (target : Ty) : Bool :=
  match Check.checkExpr q [] Γ [] none .other [] e with
  | .error _ => false
  | .ok (a,_) => CheckCompare.normTyEq [] a target
private def checkedOpen (q : Check.Input) (Γ : Ctx) (e : Expr) (target : Ty) (allowed : Eff := Eff.empty) : Bool :=
  match CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates}
      [] [] [] Γ [] none .tail [] (.last e) target allowed with
  | .error _ => false
  | .ok s => CheckCompare.normTyEq [] s.type target &&
      CheckOpen.checkBlockAt q [] [] [] Γ [] none .tail [] (.last e)
        target allowed (CheckFinite.guide [] s.guide)
private def checkedExpected (q : Check.Input) (e : Expr) (target : Ty) (allowed : Eff) : Bool :=
  match CheckInfer.inferBlockExpected q {} [] [] [] [] [] none .tail [] (.last e) target allowed with
  | .error _ => false
  | .ok s => Check.checkBlockAt q [] [] [] [] [] none .tail [] (.last e) target allowed (CheckFinite.guide [] s.guide)

private def inferredLegacy (e : Expr) (target : Ty) : Bool :=
  match CheckInfer.inferExpr input {closeValues := false}
      [] [] [] [] [] none .other [] e with
  | .error _ => false
  | .ok s => CheckCompare.normTyEq [] s.type target &&
      Check.checkExprAt input [] [] [] [] [] none .other [] e s.type s.effect s.guide

/-- 値1へ戻した篩が、実際の推論結果として外へ出る。 -/
theorem literal_result :
    checked input [] (call one) (equalTo (.integer 1)) = true ∧
    checkedOpen input [] (call one) (equalTo (.integer 1)) = true ∧
    inferredLegacy (.pipe one (.funName "id" [] [])) int = true := by cbv

/-- 元の局所0を新しい引数0と取り違えず、結果の自己束縛の下へ戻す。 -/
theorem caller_local :
    checked input [some int] (call (.local 0)) (equalTo (.var 1)) = true ∧
    checkedOpen input [some int] (call (.local 0)) (equalTo (.var 1)) = true := by cbv

private def namedSum : Expr := .call (.funName "sum" [] [])
  [some "b",some "a"] [1,0] (.cons one (.cons two .nil))
/-- 型の契約順とソース順を分け、二つの元の値を一度だけ置く。 -/
theorem named_result :
    checked input [] namedSum (equalTo (.add (.integer 2) (.integer 1))) = true ∧
    checkedOpen input [] namedSum (equalTo (.add (.integer 2) (.integer 1))) = true := by cbv

/-- 値の式でない引数では頂上の層を除く。プログラム自体は引き続き受理する。 -/
theorem non_value_drops :
    checked input [] (call (.block (.last one))) int = true ∧
    checked input [] (call (.block (.last one))) (equalTo (.integer 1)) = false := by cbv

/-- pipeの左辺にも、同じ元の項を使う。 -/
theorem pipe_result :
    checked input [] (.pipe one (.funName "id" [] [])) (equalTo (.integer 1)) = true ∧
    checkedOpen input [] (.pipe one (.funName "id" [] [])) (equalTo (.integer 1)) = true := by cbv

/-- 自動生成の葉は外部の問い合わせ表を読まない。 -/
theorem external_table_independent :
    checked {input with logicCertificates := fun path _ => if path = [18] then some {certificate := .use 999, actions := []} else none}
      [] (call one) (equalTo (.integer 1)) = true := by cbv

/-- NaNをIEEE等号から導かず、既存のFloat観測関係で移す。 -/
theorem nan_result :
    checked input [] (.call (.funName "nan" [] []) [some "n"] [0]
      (.cons (.literal (.float32 0x7fc00001)) .nil))
      (.refined (.base .float32) (.floatClass .binary32 .nan (.float32 0x7fc00001))) = true := by cbv

private def dynamic : Expr := .call (.local 0) [some "n"] [0] (.cons one .nil)
private def dynamicType : Ty := .dependentFn (.param "n" int (.done (equalTo (.var 1)) Eff.empty))
/-- 動的calleeの余分のスロットはnoneとして区別する。 -/
theorem dynamic_result :
    checked input [some dynamicType] dynamic (equalTo (.integer 1)) = true ∧
    checkedOpen input [some dynamicType] dynamic (equalTo (.integer 1)) = true ∧
    checked input [some dynamicType] (.pipe one (.local 0)) (equalTo (.integer 1)) = true := by cbv

private def pipedSum (f : Expr) : Expr :=
  .pipe two (.call f [some "b"] [1] (.cons one .nil))
private def sumType : Ty := .dependentFn (.param "a" int (.param "b" int
  (.done (equalTo (.add (.var 2) (.var 1))) Eff.empty)))
/-- 引数を持つpipeの直接・動的calleeも同じ閉じ方を使う。 -/
theorem piped_call_result :
    checked input [] (pipedSum (.funName "sum" [] []))
      (equalTo (.add (.integer 2) (.integer 1))) = true ∧
    checked input [some sumType] (pipedSum (.local 0))
      (equalTo (.add (.integer 2) (.integer 1))) = true := by cbv

private def material : CheckTables.Materials := {defs := [
  ("id",{toFunDecl := identity, body := .last (.local 0)}),
  ("main",{
    tparams := [], neffs := 0, names := [], params := [], ret := equalTo (.integer 1), eff := Eff.empty,
    body := .bind .bind (equalTo (.integer 1)) (call one) (.last (.local 0))})]}
private def acceptance : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100,100⟩,⟨100,100⟩⟩, methodKey := fun i m => i ++ "." ++ m}

/-- 実際の推論型で束縛し、続きの局所に独立の期待型R(1)を要求する。 -/
private def inferredProgram : Option Program := do
  let (a,_) ← (Check.checkExpr input [] [] [] none .other [] (call one)).toOption
  let main ← material.program.defs "main"
  pure ({material with defs := [("id",{toFunDecl := identity, body := .last (.local 0)}),
    ("main",{main with body := .bind .bind a (call one) (.last (.local 0))})]}).program

theorem program_accepted :
    (match inferredProgram with
     | none => false
     | some p => (CheckAccept.checkProgramAccepted (material.input input) acceptance p).toBool) = true := by cbv

/-- 結果の型を保ち、効果だけを広げる場合も生成済みの移送を使う。 -/
theorem effect_widening :
    checkedExpected input (call one) (equalTo (.integer 1)) (Eff.singleFail int) = true ∧
    checkedOpen input [] (call one) (equalTo (.integer 1)) (Eff.singleFail int) = true := by cbv

/-- 元の局所を含む二引数でも、像を別の引数の値で二重に置き換えない。 -/
theorem named_original_local :
    checked input [some int]
      (.call (.funName "sum" [] []) [some "b",some "a"] [1,0]
        (.cons (.local 0) (.cons two .nil)))
      (equalTo (.add (.integer 2) (.var 1))) = true := by cbv

/-- 従来の束縛を使うpipeでは、閉じ方の証拠の予算が無くても基の型で受理する。 -/
theorem low_budget_fallback :
    checked {input with proofSteps := 0} [] (.pipe one (.funName "id" [] [])) int = true := by cbv

end Benitoite.Release.Refinement.Surface.OuterValueExamples
