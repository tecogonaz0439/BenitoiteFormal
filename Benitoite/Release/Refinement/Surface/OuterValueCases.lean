import Benitoite.Release.Refinement.Surface.CheckOuterValuesSound
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

namespace Benitoite.Release.Refinement.Surface.OuterValueCases
open Check CheckSubtyping CheckOuterValues
set_option maxHeartbeats 4000000
private def int : Ty := .base .integer
private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def input : Check.Input := {
  D := {
    funs := fun _ => none, cons := fun c => if c = "First" ∨ c = "Second" then some {data := "Choice", ntys := 0, args := []} else none,
    dataConstructors := fun d => if d = "Choice" then ["Second","First"] else []},
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun d => if d = "Choice" then ["Second","First"] else []},
  proofSteps := 1000 }
private def observation (arg result : Ty) (predicate : Pred) : Bool :=
  let decl : FunDecl := {
    tparams := [], neffs := 0, names := ["x"], params := [arg],
    ret := .refined result predicate, eff := Eff.empty}
  let q := {input with D := {input.D with funs := fun f => if f = "observe" then some decl else none}}
  let e := Expr.call (.funName "observe" [] []) [some "x"] [0] (.cons (.local 0) .nil)
  let target := Ty.refined result predicate
  let checkedClosed := match Check.checkExpr q [] [some arg] [] none .other [] e with
    | .error _ => false
    | .ok (a,_) => CheckCompare.normTyEq [] a target
  let opened := match CheckOpenInfer.inferBlockExpected q {} [] [] [] [some arg] [] none .tail [] (.last e) target Eff.empty with
    | .error _ => false
    | .ok s => CheckOpen.checkBlockAt q [] [] [] [some arg] [] none .tail [] (.last e)
        target Eff.empty (CheckFinite.guide [] s.guide)
  checkedClosed && opened

/-- 測度の観測だけを使い、要素や欄の同一性を仮定しない。 -/
theorem measurements :
    observation (.base .character) int (.eq (.var 0) (.measure .characterCode (.var 1))) = true ∧
    observation (.base .string) int (.eq (.var 0) (.measure .stringBytes (.var 1))) = true ∧
    observation (.base .string) int (.eq (.var 0) (.measure .stringCharacters (.var 1))) = true ∧
    observation (.list int) int (.eq (.var 0) (.measure .listLength (.var 1))) = true ∧
    observation .bytes int (.eq (.var 0) (.measure .bytesLength (.var 1))) = true ∧
    observation (.map int int) int (.eq (.var 0) (.measure .mapSize (.var 1))) = true ∧
    observation (.set int) int (.eq (.var 0) (.measure .setSize (.var 1))) = true := by cbv

/-- and/or/not、左右の直接の比較位置、文字域、Floatの分類とdataの宣言順。 -/
theorem scalar_and_data :
    observation (.base .string) (.base .unit) (.charactersIn (.var 1) 'a' 'z') = true ∧
    observation (.base .character) (.base .unit) (.compare .character .lt (.var 1) (.character 'd')) = true ∧
    observation (.base .decimal) (.base .unit) (.compare .decimal .le (.decimal 3 0) (.var 1)) = true ∧
    observation (.base .float) (.base .unit) (.floatClass .binary64 .negativeZero (.var 1)) = true ∧
    observation (.base .float32) (.base .unit) (.or (.floatClass .binary32 .nan (.var 1))
      (.not (.compare .float32 .eq (.var 1) (.float32 0)))) = true ∧
    observation (.data "Choice" []) (.base .unit) (.constructorIs (.var 1) "First") = true := by cbv

private def slot (i : Nat) (s : «Sort») (u : Term) : Slot := ⟨i,some s,[],some u⟩
/-- 番号の異なる元の二つの値を再適用せず、元のlocal2を残す。 -/
theorem simultaneous_original_images :
    replaceLayer [slot 1 .integer (.var 4),slot 2 .integer (.integer 7)]
      (.eq (.var 1) (.var 2)) = .eq (.var 4) (.integer 7) ∧
    replaceLayer [slot 2 .integer (.integer 7),slot 1 .integer (.var 4)]
      (.eq (.var 1) (.var 2)) = .eq (.var 4) (.integer 7) := by cbv

/-- 条件外の原子を一つ含む層は全体を除く。他の層と範囲はそのまま保つ。 -/
theorem whole_layer_drop :
    outerTypeWithValues input.D 1 [.base .decimal] [some (.decimal 2 0)]
      (.refined int (.and (.le (.integer 0) (.var 0)) (.decimalRepresented (.var 1)))) = int ∧
    outerTypeWithValues input.D 1 [.base .decimal] [some (.decimal 2 0)]
      (.refined (.refined int (.le (.integer 0) (.var 0))) (.decimalRepresented (.var 1))) =
      .refined int (.le (.integer 0) (.var 0)) := by
  constructor
  · cbv
  · simp [outerTypeWithValues, outerValues?, eligible, closeLayers, slots,
      retainableLayer, Slot.retainable, ValueSlot.retainableAt, bindingRelationEnabled,
      valueSlotsFree, transferLayer, transferred, replaceLayer, simultaneousImage, input, int,
      Ty.core, Ty.sort?, ValueSlot.predFree, Pred.VarsIn, Term.VarsIn, predBind,
      termBind, termBind?, Ty.renameValues, unshiftValue, valueUp]

/-- fieldを読む整数位置は移送し、memberと列挙外のdata判定は移送しない。 -/
theorem rejected_positions :
    ValueSlot.retainableAt .data ["First","Second"] 1 (.eq (.var 0) (.field ⟨"Choice","First",0,.integer⟩ (.var 1))) = true ∧
    ValueSlot.retainableAt .data ["First","Second"] 1 (.constructorIs (.var 1) "Missing") = false ∧
    ValueSlot.retainableAt .list [] 1 (.member .path (.var 1) .top) = false := by cbv

/-- 頂上より内側の正の位置の層も、値の項で置き換えて閉じる（設計書 02-05「Closing call result
types」）。負の位置でスロットを読む型は閉じず、元の閉じ方に戻る。自身のbinderは保護する。 -/
theorem nested_polar_and_binders :
    outerTypeWithValues input.D 1 [int] [some (.integer 1)]
      (.list (.refined int (.eq (.var 0) (.var 1)))) =
      .list (.refined int (.eq (.var 0) (.integer 1))) ∧
    outerTypeWithValues input.D 1 [int] [none]
      (.list (.refined int (.eq (.var 0) (.var 1)))) = .list int ∧
    (outerValues? input.D 1 [int] [some (.integer 1)]
      (.fn ["y"] [.refined int (.lt (.var 1) (.var 0))] int Eff.empty)).isSome = false ∧
    valueSlotsFree 1 0 (.dependentFn (.param "own" int
      (.done (.refined int (.eq (.var 0) (.var 1))) Eff.empty))) = true := by cbv

private def closes (arg ret target : Ty) (e : Expr) : Bool :=
  let decl : FunDecl := {
    tparams := [], neffs := 0, names := ["x"], params := [arg],
    ret := ret, eff := Eff.empty}
  let q := {input with D := {input.D with funs := fun f => if f = "observe" then some decl else none}}
  let checkedClosed := match Check.checkExpr q [] [some arg] [] none .other [] e with
    | .error _ => false
    | .ok (a,_) => CheckCompare.normTyEq [] a target
  let opened := match CheckOpenInfer.inferBlockExpected q {} [] [] [] [some arg] [] none .tail [] (.last e) target Eff.empty with
    | .error _ => false
    | .ok s => CheckOpen.checkBlockAt q [] [] [] [some arg] [] none .tail [] (.last e)
        target Eff.empty (CheckFinite.guide [] s.guide)
  checkedClosed && opened

private def valueCall : Expr := Expr.call (.funName "observe" [] []) [some "x"] [0] (.cons (.local 0) .nil)
private def blockCall : Expr :=
  Expr.call (.funName "observe" [] []) [some "x"] [0] (.cons (.block (.last (.local 0))) .nil)
/-- 関数の結果（正）は値の引数で置き換え、値でない引数では除く。関数の引数の引数（二度の反転で正）
も同じく閉じる。どちらも検査器が極性付きの証明書を再検査して受理する。 -/
theorem polar_closing_checked :
    closes int (.list (.refined int (.eq (.var 0) (.var 1))))
      (.list (.refined int (.eq (.var 0) (.var 1)))) valueCall = true ∧
    closes int (.list (.refined int (.eq (.var 0) (.var 1)))) (.list int) blockCall = true ∧
    closes int (.fn ["y"] [int] (.refined int (.eq (.var 0) (.var 1))) Eff.empty)
      (.dependentFn (.param "y" int (.done (.refined int (.eq (.var 0) (.var 2))) Eff.empty))) valueCall = true ∧
    closes int (.fn ["y"] [int] (.refined int (.eq (.var 0) (.var 1))) Eff.empty)
      (.fn ["y"] [int] int Eff.empty) blockCall = true ∧
    closes int (.fn ["f"] [.fn ["z"] [.refined int (.eq (.var 0) (.var 1))] int Eff.empty] int Eff.empty)
      (.dependentFn (.param "f" (.dependentFn (.param "z" (.refined int (.eq (.var 0) (.var 1)))
        (.done int Eff.empty))) (.done int Eff.empty))) valueCall = true ∧
    closes int (.fn ["f"] [.fn ["z"] [.refined int (.eq (.var 0) (.var 1))] int Eff.empty] int Eff.empty)
      (.fn ["f"] [.fn ["z"] [int] int Eff.empty] int Eff.empty) blockCall = true := by cbv

/-- 値番号だけを置換する。開いた範囲変数をTopへ置き換えない。 -/
theorem open_ranges :
    outerTypeWithValues input.D 1 [int] [some (.integer 1)]
      (.refined (.scoped "Scope.PathIn" .path (.rvar 0)) (.eq (.integer 1) (.var 1))) =
      .refined (.scoped "Scope.PathIn" .path (.rvar 0)) (.eq (.integer 1) (.integer 1)) := by cbv

/-- 元の関係が無い葉、別の値に差し替えた葉、保持対象外の葉を拒否する。 -/
theorem forged_transfer :
    (PreparedLeaf.mk (.eq (.var 0) (.integer 1)) (.valueSlotTransfer .integer [] 1 (.eq (.var 0) (.var 1)))
      [.integer 1] []).checkRaw [] .empty [] [.eq (.var 0) (.var 1)] = false ∧
    (PreparedLeaf.mk (.eq (.var 0) (.integer 2)) (.valueSlotTransfer .integer [] 1 (.eq (.var 0) (.var 1)))
      [.integer 2] []).checkRaw [] .empty [] [.eq (.var 0) (.var 1), .eq (.var 1) (.integer 1)] = false ∧
    (PreparedLeaf.mk (.decimalRepresented (.decimal 1 0)) (.valueSlotTransfer .decimal [] 1 (.decimalRepresented (.var 1)))
      [.decimal 1 0] []).checkRaw [] .empty [] [.decimalRepresented (.var 1), fieldRelation .decimal [] none (.var 1) (.decimal 1 0)] = false := by cbv

private def rangeCall : Bool :=
  let base := Ty.scoped "Scope.PathIn" .path (.rvar 0)
  let decl : FunDecl := {
    tparams := [], neffs := 0, names := ["n"], params := [int], rangeParams := [.path],
    ret := .refined base (.eq (.integer 1) (.var 1)), eff := Eff.empty}
  let q : Check.Input := {input with
    D := {input.D with funs := fun f => if f = "range" then some decl else none},
    formation := {input.formation with rangeKinds := [.path]}}
  let e := Expr.call (.funName "range" [] [] [.rvar 0]) [some "n"] [0]
    (.cons (.literal (.integer ⟨1,by decide⟩)) .nil)
  let target := Ty.refined base (.eq (.integer 1) (.integer 1))
  match CheckOpenInfer.inferExprFuel 64 q {} [] [] [] [] [] none .other [] e with
  | .error _ => false
  | .ok s => CheckCompare.normTyEq [] s.type target &&
      CheckOpen.checkExprAt q [] [] [] [] [] none .other [] e s.type s.effect (CheckFinite.guide [] s.guide)

theorem open_range_call : rangeCall = true := by cbv

end Benitoite.Release.Refinement.Surface.OuterValueCases
