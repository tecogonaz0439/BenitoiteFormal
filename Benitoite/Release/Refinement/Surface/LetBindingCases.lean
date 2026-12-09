import Benitoite.Release.Refinement.Surface.LetBindingCompletion
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer

namespace Benitoite.Release.Refinement.Surface.LetBindingCases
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
  D := {
    funs := fun f => if f = "needPositive" then some needPositive else
      if f = "plain" then some {needPositive with params := [int]} else
      if f = "value" then some {needPositive with names := [], params := [], ret := int} else
      if f = "precise" then some {needPositive with names := [], params := [], ret := .refined int (.eq (.var 0) (.integer 5))} else none, cons := fun c => if c = "Box" then some {data := "Box", ntys := 0, args := [int]} else none,
    dataConstructors := fun d => if d = "Box" then ["Box"] else []}
  builtinSource := .custom builtins, opPrim := fun _ _ => none,
  formation := {atoms := [], ctors := fun d => if d = "Box" then ["Box"] else []}, proofSteps := 100 }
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
private def checkedOpen (q : Check.Input) (b : Block) (target : Ty := .base .unit) (Γ : Ctx := []) : Bool :=
  match CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} [] [] [] Γ [] none .tail [] b target Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt q [] [] [] Γ [] none .tail [] b target Eff.empty
      (CheckFinite.guide q.formation.atoms s.guide)

/-- 明示注釈・由来のない入力は元の束縛型を保つ。 -/
theorem written_and_legacy :
    checked proved (body five ⟨.written,.named⟩) = false ∧
    checked proved (body five ⟨.legacy,.named⟩) = false ∧
    checked input (.lastBind .bind positive zero) = false := by cbv

/-- 元の右辺が非値なら、名前の束縛であっても関係を追加しない。 -/
theorem non_value_rhs :
    checked proved (body (.block (.last five))) = false ∧
    checked proved (body (.constE int five)) = false ∧
    checked proved (body (.call (.funName "value" [] []) [] [] .nil)) = false := by cbv

/-- 括弧で囲んだ値 `(5)` は、括弧の脱糖が中の式の脱糖と同じなので値であり（`Expr.valueOf?`）、括弧の無い `5` と
同じく束縛に関係を付ける（設計書 01-12「Desugaring from the surface language」）。 -/
theorem paren_value_rhs :
    checked proved (body (.paren five)) = true ∧
    checked proved (body (.paren (.paren five))) = true := by cbv

private def eqFive : Ty := .refined int (.eq (.var 0) (.integer 5))
/-- 非値の既存の精密な型と、書かれた精密な注釈は消さない。 -/
theorem existing_refinement :
    checked proved (completeLet input.D.dataConstructors ⟨.written,.named⟩ .bind eqFive five (.last (call (.local 0)))) = true ∧
    checked proved (completeLet input.D.dataConstructors inferred .bind eqFive
      (.call (.funName "precise" [] []) [] [] .nil) (.last (call (.local 0)))) = true := by cbv

private def aliasProof : ExchangeCertificate := {
  certificate := .substitute (.lt (.integer 0) (.var 0)) (.integer 5) (.var 0)
    (.trans (.var 1) (.symm (.hyp 5)) (.symm (.hyp 2)))
    (.leaf ⟨.lt (.integer 0) (.integer 5), .closed, [], []⟩) .integer
  actions := [] }
private def aliasInput : Check.Input := {input with logicCertificates := fun path _ => if path = [1,1,0,1] then some aliasProof else none}
private def aliasBody (kind : BindKind) : Block :=
  completeBlock input.D.dataConstructors [([],inferred),([1],inferred)] []
    (.bind .bind int five (.bind kind int (.local 0) (.last (call (.local 0)))))
/-- 別名とshadowの右辺は、束縛前の元の変数を参照する。整数の移送には外部証明書を使う。 -/
theorem alias_and_shadow :
    checked aliasInput (aliasBody .bind) = true ∧ checked aliasInput (aliasBody .shadow) = true ∧
    checkedOpen aliasInput (aliasBody .shadow) = true := by cbv

theorem alias_relation_index :
    completeLetType input.D.dataConstructors inferred int (.local 0) =
      .refined int (.eq (.var 0) (.var 1)) := by rfl

private def patternBody : Block :=
  .bindPat .bind (.con none "Box" [.var]) (.data "Box" [])
    (.conCall "Box" [] (.cons five .nil)) (.last (call (.local 0)))
/-- パターンの欄の型へ元のリテラルとの関係を推測で付けない。 -/
theorem pattern_excluded :
    completeBlock input.D.dataConstructors [([],inferred)] [] patternBody = patternBody ∧
    checked input patternBody = false ∧
    checked input (.lastPat .bind .unit (.base .unit) .unit) = true := by cbv

/-- builderの位置を普通名に読み替えない。定数の内部も走査しない。 -/
theorem builder_and_constant_excluded :
    completeBlock input.D.dataConstructors [([],inferred)] [] (.builderBind .string (.last .unit)) =
      .builderBind .string (.last .unit) ∧
    checked input (.builderBind .string (.last .unit)) = true ∧
    checked input (.builderBind .string (.last (.local 0))) = false ∧
    completeExpr input.D.dataConstructors [([0,0],inferred)] []
      (.constE (.base .unit) (.block (.bind .bind int five (.last .unit)))) =
      .constE (.base .unit) (.block (.bind .bind int five (.last .unit))) := by cbv

private def savedLocal (q : Check.Input) (a seed : Ty) : Bool :=
  (Check.checkBlock q [] [some a] [] none .other []
    (completeLet q.D.dataConstructors inferred .bind seed (.local 0) (.last .unit))).toBool
/-- 13sortを、外部の反射性証明書なしで保存する。 -/
theorem supported_sorts :
    [int,.base .character,.base .float,.base .float32,.base .decimal,.base .boolean,
      .base .string,.base .unit,.list int,.bytes,.map int int,.set int,.data "Box" []].all
      (fun a => savedLocal input a a) = true := by cbv

/-- 右辺が既に精密な型を持つ場合も、導入元への適合を検査してから関係を付ける。 -/
theorem float_precise_alias :
    savedLocal input (.refined (.base .float) (.floatClass .binary64 .finite (.var 0))) (.base .float) = true ∧
    savedLocal input (.refined (.base .float32) (.floatClass .binary32 .finite (.var 0))) (.base .float32) = true := by cbv

theorem nan_and_signed_zero :
    checked input (completeLastLet input.D.dataConstructors inferred .bind (.base .float32)
      (.literal (.float32 0x7fc00001))) = true ∧
    checked input (.lastBind .bind (valueBindingType (.base .float32) [] (.float32 0x80000000))
      (.literal (.float32 0))) = false := by cbv

/-- メタデータだけでは誤ったseedや別の元の値を正当化できない。 -/
theorem forged_binding_rejected :
    checked input (completeLastLet input.D.dataConstructors inferred .bind (.base .boolean) five) = false ∧
    checked input (.lastBind .bind (valueBindingType int [] (.integer 0)) five) = false := by cbv

private def pathTy : Ty := .opaque "Scope.PathIn" (.rvar 0)
private def rangeInput : Check.Input := {proved with formation := {proved.formation with rangeKinds := [.path]}}
private def rangeBody : Block := completeLet input.D.dataConstructors inferred .bind int five
  (.discard (call (.local 0)) (.last (.local 1)))
/-- 実際にrvar 0を持つ引数・結果の間でも、値番号だけを一段ずらす。 -/
theorem open_range : checkedOpen rangeInput rangeBody pathTy [some pathTy] = true := by cbv

private def correlation : Ty := .refined (.base .boolean) (.lt (.integer 0) (.var 1))
private def boolContext : Ctx := Ctx.extend (Ctx.extend [] int) correlation
private def boolSource : Ty := ((boolContext[0]?).join).getD (.base .boolean)
private def boolBody (nested : Bool) : Block :=
  let r := (relation? input.D.dataConstructors boolSource (.local 0)).getD .truth
  let t := if nested then Ty.refined boolSource r else completeLetType input.D.dataConstructors inferred boolSource (.local 0)
  .bind .bind t (.local 0) (.last (.ite (.local 0) (.lastBind .bind positive (.local 2)) .empty))
set_option cbv.maxSteps 8000000 in
/-- 一層の連言と入れ子の両方で、元のBoolの真の枝の事実を保持する。 -/
theorem bool_layers :
    (Check.checkBlock input [] boolContext [] none .other [] (boolBody false)).toBool = true ∧
    (Check.checkBlock input [] boolContext [] none .other [] (boolBody true)).toBool = true ∧
    checkedOpen input (boolBody false) (.base .unit) boolContext = true := by
  constructor
  · cbv
  constructor
  · cbv
  · cbv

private def joinBody : Block := completeBlock input.D.dataConstructors [([],inferred),([1],inferred)] []
  (.bind .bind int five (.bind .bind int zero
    (.last (.call (.funName "plain" [] []) [some "n"] [0]
      (.cons (.ite (.local 2) (.last (.local 1)) (.last (.local 0))) .nil)))))
/-- 5と0のRが両方向とも包含しなくても、共通のIntegerへ決定的に忘れる。 -/
theorem join_completed_values :
    (Check.checkBlock input [] [some (.base .boolean)] [] none .other [] joinBody).toBool = true ∧
    checkedOpen input joinBody (.base .unit) [some (.base .boolean)] = true := by cbv

private def effectInput : Check.Input := {input with
  D := {input.D with effects := fun l => if l = "E" ∨ l = "F" then some [] else none},
  formation := {input.formation with atoms := [.name "E" (.fixed .top),.name "F" (.fixed .top)]}}
private def latent (l : String) : Ty := .fn [] [] (.base .unit) (Eff.single l)
private def joinedFunctions : Bool :=
  match Check.checkExpr effectInput [] [some (latent "E"),some (latent "F")] [] none .other []
      (.ite (.literal (.boolean true)) (.last (.local 0)) (.last (.local 1))) with
  | .ok (.fn _ _ _ ef,_) => Eff.atoms ef (.name "E" (.fixed .top)) && Eff.atoms ef (.name "F" (.fixed .top))
  | _ => false
/-- coreが異なる関数型では、従来の潜在効果の結合を保つ。 -/
theorem function_effect_join : joinedFunctions = true := by cbv

private def guardContext : Ctx := Ctx.extend [] (.refined (.base .boolean) .truth)
private def guardSource : Ty := ((guardContext[0]?).join).getD (.base .boolean)
private def guardBody (nested : Bool) : Block :=
  let r := (relation? input.D.dataConstructors guardSource (.local 0)).getD .truth
  let t := if nested then Ty.refined guardSource r else completeLetType input.D.dataConstructors (⟨.inferred,.named⟩ : LetSourceInfo) guardSource (.local 0)
  .bind .bind t (.local 0) (.last (.matchE (.base .unit) .unit
    (.cons [⟨.wild,[]⟩] (some (.local 1))
      (.lastBind .bind (.refined (.base .unit) (.compare .boolean .eq (.boolean true) (.var 3))) .unit)
      (.cons [⟨.wild,[]⟩] none .empty .nil))))
set_option cbv.maxSteps 8000000 in
/-- guardが真なら元のBoolの値も真であることを腕の本体で要求する。 -/
theorem guard_layers :
    (Check.checkBlock input [] guardContext [] none .other [] (guardBody false)).toBool = true ∧
    (Check.checkBlock input [] guardContext [] none .other [] (guardBody true)).toBool = true ∧
    checkedOpen input (guardBody true) (.base .unit) guardContext = true := by cbv

end Benitoite.Release.Refinement.Surface.LetBindingCases
