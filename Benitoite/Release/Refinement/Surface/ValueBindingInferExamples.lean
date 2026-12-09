import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

/-! # 指定位置の関係導入と独立再検査 -/
namespace Benitoite.Release.Refinement.Surface.ValueBindingInferExamples
open Check CheckSubtyping CheckValueBinding
set_option maxHeartbeats 1800000

private def positive : Ty := .refined (.base .integer) (.lt (.integer 0) (.var 0))
private def one : Expr := .literal (.integer ⟨1, by decide⟩)
private def zero : Expr := .literal (.integer ⟨0, by decide⟩)
private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def positiveDecl : FunDecl := {
  tparams := [], neffs := 0, names := ["n"], params := [positive],
  ret := .base .unit, eff := Eff.empty }
private def input : Check.Input := {
  D := {funs := fun f => if f = "needPositive" then some positiveDecl else
          if f = "named" then some {positiveDecl with names := ["n","z"], params := [positive,.base .integer]} else
          if f = "plain" then some {positiveDecl with params := [.base .integer]} else none,
        cons := fun c => if c = "Pair" then some {data := "Pair", ntys := 0, args := [positive,.base .integer]} else none,
        dataConstructors := fun d => if d = "Pair" then ["Pair"] else []}
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun d => if d = "Pair" then ["Pair"] else []}, proofSteps := 100 }
private def call (e : Expr) : Expr :=
  .call (.funName "needPositive" [] []) [some "n"] [0] (.cons e .nil)

/-- 数値の含意だけに外部の証明書を使う。関係の導入には供給しない。 -/
private def positiveProof : ExchangeCertificate := {
  certificate := .substitute (.lt (.integer 0) (.var 0)) (.integer 1) (.var 0)
    (.symm (.hyp 2)) (.leaf ⟨.lt (.integer 0) (.integer 1), .closed, [], []⟩) .integer
  actions := [] }
private def proved : Check.Input := {input with logicCertificates := fun path _ => if path = [1] ∨ path = [0,1] then some positiveProof else none}

/-- 全値の分岐では、元の定数について閉じた含意を検査する。 -/
private def directCertificate : ExchangeCertificate := {
  certificate := .leaf ⟨.lt (.integer 0) (.integer 1), .closed, [], []⟩
  actions := [] }
private def directProved : Check.Input :=
  {input with logicCertificates := fun path _ => if path = [1] ∨ path = [0,1] then some directCertificate else none}

private def checkedWith (mode : BindingMode) (q : Check.Input) (e : Expr) : Bool :=
  match CheckInfer.inferExpr q {logic := q.logicCertificates, bindingMode := mode}
      [] [] [] [] [] none .other [] e with
  | .error _ => false
  | .ok s => Check.checkExprAt q [] [] [] [] [] none .other [] e
      (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
      (CheckFinite.guide q.formation.atoms s.guide)

private def checkedOpen (q : Check.Input) (e : Expr) (target : Ty := .base .unit) : Bool :=
  match CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates}
      [] [] [] [] [] none .tail [] (.last e) target Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt q [] [] [] [] [] none .tail [] (.last e)
      target Eff.empty (CheckFinite.guide q.formation.atoms s.guide)

private def named (positions : List Nat) : Expr :=
  .call (.funName "named" [] []) (if positions = [1,0] then [some "z",some "n"] else [some "n",some "z"]) positions (.cons zero (.cons one .nil))
private def record (positions : List Nat) : Expr :=
  .record "Pair" [] positions (.cons zero (.cons one .nil))

/-- 全値の直接呼び出しは関係の候補の有無によらず元の1を受理し、0を拒否する。 -/
theorem positive_call :
    checkedWith .related directProved (call one) = true ∧
    checkedWith .ordinary directProved (call one) = true ∧
    checkedWith .related directProved (call zero) = false := by cbv

theorem public_entry :
    (Check.checkExpr directProved [] [] [] none .other [] (call one)).toBool = true ∧
    (Check.checkExpr directProved [] [] [] none .other [] (call zero)).toBool = false := by cbv

/-- ソース順のスロットを保ったまま、契約順へ並べ替える。 -/
theorem named_arguments :
    checkedWith .related directProved (named [1,0]) = true ∧
    checkedWith .related directProved (named [0,1]) = false := by cbv

/-- 要素と欄にも同じRを使い、0を正の整数として受理しない。 -/
theorem elements_and_fields :
    checkedWith .related proved (.list positive (.cons one .nil)) = true ∧
    checkedWith .related proved (.list positive (.cons zero .nil)) = false ∧
    checkedWith .related proved (record [1,0]) = true ∧
    checkedWith .related proved (record [0,1]) = false := by cbv

/-- 開いた側でも案内を生成し、独立したCheckOpenで再検査する。 -/
theorem open_positive_call :
    checkedOpen directProved (call one) = true ∧ checkedOpen directProved (call zero) = false := by cbv

theorem open_arguments_elements_fields :
    checkedOpen directProved (named [1,0]) = true ∧
    checkedOpen proved (.list positive (.cons one .nil)) (.list positive) = true ∧
    checkedOpen proved (record [1,0]) (.data "Pair" []) = true ∧
    checkedOpen proved (record [0,1]) (.data "Pair" []) = false := by cbv

/-- 値の式でない右辺には、リテラルへの関係を推測で加えない。 -/
theorem non_value :
    checkedWith .related proved (call (.block (.last one))) = false ∧
    checkedOpen proved (call (.block (.last one))) = false := by cbv

/-- 導入の追加予算が足りない場合も、旧い成功を失わせない。 -/
theorem low_budget_legacy :
    checkedWith .related {input with proofSteps := 0}
      (.call (.funName "plain" [] []) [some "n"] [0] (.cons one .nil)) = true := by cbv

/-- pipeの左辺も同じ一回の束縛として扱う。 -/
theorem pipe_argument :
    checkedWith .related proved (.pipe one (.funName "needPositive" [] [])) = true ∧
    checkedWith .related proved (.pipe zero (.funName "needPositive" [] [])) = false := by cbv

private def sequenceChecks (mode : BindingMode) (Γ : Ctx) (es : Exprs)
    (types : List Ty) (terms : List (Option Term)) : Prop :=
  match CheckInfer.inferExprsFuel 32 mode input {} [] [] [] Γ [] none [] es with
  | .error _ => False
  | .ok s => s.types = types ∧ s.terms = terms ∧
      Check.checkTypesAt input [] [] [] Γ [] none [] es s.types Eff.empty (s.build Eff.empty) = true

/-- 型と元の項をソース順に同じ長さで保持する。 -/
theorem sequence_order :
    sequenceChecks .related [] (.cons zero (.cons one .nil))
      [valueBindingType (.base .integer) [] (.integer 0), valueBindingType (.base .integer) [] (.integer 1)]
      [some (.integer 0),some (.integer 1)] := by
  cbv
  exact ⟨rfl,rfl,True.intro⟩

/-- builder等に指定するordinaryは元の型を使い、項の代入候補も作らない。 -/
theorem ordinary_sequence :
    sequenceChecks .ordinary [] (.cons one .nil) [.base .integer] [none] := by cbv

/-- sortを持たない関数の局所は強化しない。 -/
theorem function_local :
    let a := Ty.fn ["x"] [.base .integer] (.base .integer) Eff.empty
    sequenceChecks .related [some a] (.cons (.local 0) .nil) [a] [none] := by cbv

/-- NaNの元の項を使って反射性を生成する。IEEE等号単独へ置き換えない。 -/
theorem nan32_element :
    sequenceChecks .related [] (.cons (.literal (.float32 0x7fc00001)) .nil)
      [valueBindingType (.base .float32) [] (.float32 0x7fc00001)]
      [some (.float32 0x7fc00001)] := by cbv

/-- 両候補が成功しない予算の停止を、成功にも通常の拒否にも変えない。 -/
theorem budget_unknown :
    match Check.checkExpr {proved with proofSteps := 0} [] [] [] none .other [] (.pipe one (.funName "needPositive" [] [])) with
    | .ok _ => False
    | .error e => e.kind = .unknown := by cbv

private def ownerOrder : Bool :=
  let q : Check.Input := {input with
    D := {funs := fun _ => none,
          cons := fun c => if c = "Second" ∨ c = "First" then
            some {data := "Choice", ntys := 0, args := []} else none,
          dataConstructors := fun d => if d = "Choice" then ["Second","First"] else []},
    formation := {atoms := [], ctors := fun d => if d = "Choice" then ["Second","First"] else []}}
  let Γ := [some (Ty.data "Choice" [])]
  let es := Exprs.cons (.local 0) .nil
  match CheckInfer.inferExprsFuel 32 .related q {} [] [] [] Γ [] none [] es with
  | .error _ => false
  | .ok s =>
    CheckArguments.tysEq [] s.types [valueBindingType (.data "Choice" []) ["Second","First"] (.var 0)] &&
    !(CheckArguments.tysEq [] s.types [valueBindingType (.data "Choice" []) ["First","Second"] (.var 0)]) &&
    Check.checkTypesAt q [] [] [] Γ [] none [] es s.types Eff.empty (s.build Eff.empty)

/-- 所有元の全件を宣言順に使う。字順への整列で代用しない。 -/
theorem owner_constructor_order : ownerOrder = true := by cbv

private def staleInput : Check.Input := {input with
  logicCertificates := fun path _ => if path = [22,1] then
    some {certificate := .use 4, actions := []} else none}
private def staleCall : Expr :=
  .pipe (.local 0) (.call (.funName "named" [] []) [some "z"] [1] (.cons zero .nil))
private def staleCandidate (mode : BindingMode) : Bool :=
  match CheckInfer.inferExprFuel 64 staleInput {logic := staleInput.logicCertificates, bindingMode := mode}
      [] [] [] [some positive] [] none .other [] staleCall with
  | .error _ => false
  | .ok s => Check.checkExprAt staleInput [] [] [] [some positive] [] none .other [] staleCall
      s.type s.effect s.guide

/-- 従来の束縛を使うpipeで、前提の追加でuseの番号がずれても同じ証明書を旧候補へ再生する。 -/
theorem nonempty_certificate_legacy :
    staleCandidate .ordinary = true ∧ staleCandidate .related = false ∧
    (Check.checkExpr staleInput [] [some positive] [] none .other [] staleCall).toBool = true := by cbv

end Benitoite.Release.Refinement.Surface.ValueBindingInferExamples
