import Benitoite.Release.Refinement.StandardOperatorPrecisionModel
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials

namespace Benitoite.Release.Refinement.Surface.OperatorInferenceExamples
open StandardOperatorPrecision
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section

private def completed : Builtins :=
  StandardModel.complete StandardModel.nameLists (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions

private theorem add_lookup : completed.sig "%Integer.add.refined" = some (Entry.add .integer64).signature :=
  StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.add .integer64)
private theorem sub_lookup : completed.sig "%Integer.subtract.refined" = some (Entry.subtract .integer64).signature :=
  StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.subtract .integer64)
private theorem neg_lookup : completed.sig "%Integer.negate.refined" = some (Entry.negate .integer64).signature :=
  StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.negate .integer64)
attribute [local cbv_opaque] completed StandardModel.complete
attribute [local cbv_eval] add_lookup sub_lookup neg_lookup
private def one : Expr := .literal (.integer ⟨1,by decide⟩)
private def two : Expr := .literal (.integer ⟨2,by decide⟩)
private def yes : Expr := .literal (.boolean true)
private def int : Ty := .base .integer
private def add (x y : Expr) : Expr := .binary .add int x y
private def sub (x y : Expr) : Expr := .binary .sub int x y
private def neg (x : Expr) : Expr := .neg int x
private def addResult : Ty := (Entry.add .integer64).result (.integer 1) (.integer 2)
private def subResult : Ty := (Entry.subtract .integer64).result (.integer 2) (.integer 1)
private def negResult : Ty := (Entry.negate .integer64).result (.integer 1) (.integer 0)
private def select : OpPrim
  | .binary .add, .base .integer => some ("%Integer.add.refined", [])
  | .binary .sub, .base .integer => some ("%Integer.subtract.refined", [])
  | .neg, .base .integer => some ("%Integer.negate.refined", [])
  | _, _ => none
private def declarations : Declarations := {funs := fun _ => none,cons := fun _ => none}
private def input : Check.Input := {
  D := declarations,
  builtinSource := .custom completed,
  admitsDec := fun name _ ts => (dispatch name).isSome && ts.isEmpty,
  opPrim := select,formation := {atoms := StandardSupport.atoms,ctors := fun _ => []},proofSteps := 1000 }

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
  · intro o t b ts h ht
    change select o t = some (b,ts) at h
    unfold select at h
    split at h <;> cases h <;> trivial

private def inferredAs (body : Expr) (target : Ty) : Bool :=
  match Check.checkExpr input [] [] [] none .other [] body with
  | .error _ => false
  | .ok (a,e) => CheckCompare.rawTyEq input.formation.atoms a target &&
      CheckCompare.rawEffEq input.formation.atoms e Eff.empty

/-- 型列の補完から独立検査までを通る。算術の計算値への一般の含意は要求しない。 -/
theorem inferred_types :
    inferredAs (add one two) addResult = true ∧
    inferredAs (sub two one) subResult = true ∧
    inferredAs (neg one) negResult = true ∧
    (Check.checkExpr input [] [] [] none .other [] (add yes one)).toBool = false ∧
    (Check.checkExpr input [] [] [] none .other [] (sub one yes)).toBool = false ∧
    (Check.checkExpr input [] [] [] none .other [] (neg yes)).toBool = false := by cbv

private def opened (body : Expr) (result : Ty) : Bool :=
  match CheckOpenInfer.inferBlockExpected input {logic := input.logicCertificates}
      [] [] [] [] [] none .tail [] (.last body) result Eff.empty with
  | .error _ => false
  | .ok s => CheckOpen.checkBlockAt input [] [] [] [] [] none .tail [] (.last body)
      result Eff.empty (CheckFinite.guide input.formation.atoms s.guide)

theorem open_operators :
    opened (add one two) addResult = true ∧ opened (sub two one) subResult = true ∧
    opened (neg one) negResult = true ∧ opened (add yes one) int = false ∧
    opened (sub one yes) int = false ∧ opened (neg yes) int = false := by cbv

private def material (body : Expr) (result : Ty) : CheckTables.Materials := {defs := [
  ("main",{
    tparams := [],neffs := 0,names := [],params := [],ret := result,
    eff := Eff.empty,body := .last body})]}
private def required : CheckAccept.AcceptInput := {
  ok := "Ok",rules := fun _ => none,limits := ⟨⟨100,100⟩,⟨100,100⟩⟩,methodKey := fun i m => i ++ "." ++ m }
private def accepted (body : Expr) (result : Ty) : Bool :=
  let m := material body result
  (CheckAccept.checkProgramAccepted (m.input input) required m.program).toBool

/-- 実プログラムの入口で加算・減算・負号の受理と拒否を検査する。 -/
theorem programs :
    accepted (add one two) addResult = true ∧ accepted (sub two one) subResult = true ∧
    accepted (neg one) negResult = true ∧ accepted (add yes one) int = false ∧
    accepted (sub one yes) int = false ∧ accepted (neg yes) int = false := by cbv

mutual
private def explicitTypes : Check.Guide → Bool
  | .node .E_Binary h _ => match h.typeLists with | [[_,_]] => true | _ => false
  | .node .E_Neg h _ => match h.typeLists with | [[_]] => true | _ => false
  | .node _ _ gs => explicitTypesList gs
  | _ => false
private def explicitTypesList : List Check.Guide → Bool
  | [] => false
  | g :: gs => explicitTypes g || explicitTypesList gs
end
private def corruptTypes : Check.Guide → Check.Guide
  | .node .E_Binary h gs => .node .E_Binary {h with typeLists := [[.base .boolean,int]]} gs
  | .node .E_Neg h gs => .node .E_Neg {h with typeLists := [[.base .boolean]]} gs
  | .node r h gs => .node r h (gs.map corruptTypes)
  | g => g
private def generated (body : Expr) (corrupt : Bool) : Bool :=
  match CheckInfer.inferExpr input {logic := input.logicCertificates} [] [] [] [] [] none .other [] body with
  | .error _ => false
  | .ok s =>
      let g := if corrupt then corruptTypes s.guide else s.guide
      explicitTypes s.guide && Check.checkExprAt input [] [] [] [] [] none .other [] body
        s.type s.effect (CheckFinite.guide input.formation.atoms g)
private def openGenerated (body : Expr) (target : Ty) (corrupt : Bool) : Bool :=
  match CheckOpenInfer.inferBlockExpected input {logic := input.logicCertificates}
      [] [] [] [] [] none .tail [] (.last body) target Eff.empty with
  | .error _ => false
  | .ok s =>
      let g := if corrupt then corruptTypes s.guide else s.guide
      explicitTypes s.guide && CheckOpen.checkBlockAt input [] [] [] [] [] none .tail [] (.last body)
        target Eff.empty (CheckFinite.guide input.formation.atoms g)

/-- 推論器の出力自身を使い、正しい型列の受理と型列だけの改ざんの拒否を対照する。 -/
theorem generated_boundary :
    generated (add one two) false = true ∧ generated (add one two) true = false ∧
    generated (sub two one) false = true ∧ generated (sub two one) true = false ∧
    generated (neg one) false = true ∧ generated (neg one) true = false ∧
    openGenerated (add one two) addResult false = true ∧ openGenerated (add one two) addResult true = false ∧
    openGenerated (sub two one) subResult false = true ∧ openGenerated (sub two one) subResult true = false ∧
    openGenerated (neg one) negResult false = true ∧ openGenerated (neg one) negResult true = false := by cbv

/-- 計算する子は値でないため、そのスロットに依る層を外へ持ち出さない。 -/
theorem nonvalues :
    inferredAs (add (neg one) two) int = true ∧ inferredAs (sub two (neg one)) int = true ∧
    inferredAs (neg (add one two)) int = true ∧
    opened (add (neg one) two) int = true ∧ opened (neg (sub two one)) int = true ∧
    accepted (add (neg one) two) int = true ∧ accepted (neg (sub two one)) int = true := by cbv

/-- B5: 同じ完成表の旧名と精密名を、選択だけ変えて対照する。 -/
private theorem Integer_greater_old : completed.sig "%Integer.greater" = some (StandardOrderResponse.signature .integer64) := by
  rfl
attribute [local cbv_eval] Integer_greater_old
private theorem Integer_greater_precise : completed.sig "%Integer.greater.refined" = some (Entry.order .integer64 .gt).signature := by
  exact StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .integer64 .gt)
attribute [local cbv_eval] Integer_greater_precise
private theorem Float_greater_old : completed.sig "%Float.greater" = some (StandardOrderResponse.signature .float64) := by
  rfl
attribute [local cbv_eval] Float_greater_old
private theorem Float_greater_precise : completed.sig "%Float.greater.refined" = some (Entry.order .float64 .gt).signature := by
  exact StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .float64 .gt)
attribute [local cbv_eval] Float_greater_precise
private theorem Float_lessOrEqual_old : completed.sig "%Float.lessOrEqual" = some (StandardOrderResponse.signature .float64) := by
  rfl
attribute [local cbv_eval] Float_lessOrEqual_old
private theorem Float_lessOrEqual_precise : completed.sig "%Float.lessOrEqual.refined" = some (Entry.order .float64 .le).signature := by
  exact StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .float64 .le)
attribute [local cbv_eval] Float_lessOrEqual_precise
private theorem Float32_greater_old : completed.sig "%Float32.greater" = some (StandardOrderResponse.signature .float32) := by
  rfl
attribute [local cbv_eval] Float32_greater_old
private theorem Float32_greater_precise : completed.sig "%Float32.greater.refined" = some (Entry.order .float32 .gt).signature := by
  exact StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .float32 .gt)
attribute [local cbv_eval] Float32_greater_precise
private theorem Float32_lessOrEqual_old : completed.sig "%Float32.lessOrEqual" = some (StandardOrderResponse.signature .float32) := by
  rfl
attribute [local cbv_eval] Float32_lessOrEqual_old
private theorem Float32_lessOrEqual_precise : completed.sig "%Float32.lessOrEqual.refined" = some (Entry.order .float32 .le).signature := by
  exact StandardOperatorPrecision.complete_lookup StandardModel.nameLists_wf _ _ (.order .float32 .le)
attribute [local cbv_eval] Float32_lessOrEqual_precise

private theorem Integer_add_old : completed.sig "%Integer.add" = some (StandardArithmeticResponse.API.signature .integer64 .add) := by rfl
attribute [local cbv_eval] Integer_add_old
private theorem Integer_subtract_old : completed.sig "%Integer.subtract" = some (StandardArithmeticResponse.API.signature .integer64 .subtract) := by rfl
attribute [local cbv_eval] Integer_subtract_old
private theorem Integer_negate_old : completed.sig "%Integer.negate" = some (StandardArithmeticResponse.API.signature .integer64 .negate) := by rfl
attribute [local cbv_eval] Integer_negate_old

private def zero : Expr := .literal (.integer ⟨0,by decide⟩)
private def positive : Ty := .refined int (.lt (.integer 0) (.var 0))
private def nonpositive : Ty := .refined int (.le (.var 0) (.integer 0))
private def gt (a : Ty) (x y : Expr) : Expr := .binary .gt a x y
private def operatorSelect (precise : Bool) : OpPrim := fun op t => match op,t with
  | .binary .gt,.base .integer => some (if precise then "%Integer.greater.refined" else "%Integer.greater",[])
  | .binary .gt,.base .float => some (if precise then "%Float.greater.refined" else "%Float.greater",[])
  | .binary .le,.base .float => some (if precise then "%Float.lessOrEqual.refined" else "%Float.lessOrEqual",[])
  | .binary .gt,.base .float32 => some (if precise then "%Float32.greater.refined" else "%Float32.greater",[])
  | .binary .le,.base .float32 => some (if precise then "%Float32.lessOrEqual.refined" else "%Float32.lessOrEqual",[])
  | .binary .add,.base .integer => some (if precise then "%Integer.add.refined" else "%Integer.add",[])
  | .binary .sub,.base .integer => some (if precise then "%Integer.subtract.refined" else "%Integer.subtract",[])
  | .neg,.base .integer => some (if precise then "%Integer.negate.refined" else "%Integer.negate",[])
  | _,_ => none
private def operatorInput (precise : Bool) (limit : Nat := 1000) : Check.Input :=
  {input with
    proofSteps := limit,functionSteps := fun _ => limit,methodSteps := fun _ _ => limit,
    admitsDec := fun b _ ts => ts.isEmpty && ((dispatch b).isSome || decide
      (b = "%Integer.greater" ∨ b = "%Integer.add" ∨ b = "%Integer.subtract" ∨ b = "%Integer.negate" ∨
       b = "%Float.greater" ∨ b = "%Float.lessOrEqual" ∨ b = "%Float32.greater" ∨ b = "%Float32.lessOrEqual")),
    opPrim := operatorSelect precise }

/-- 比較する両表の支持と許容は、予算によらず同じ実署名に照合する。 -/
theorem operatorInput_sound (precise : Bool) (limit : Nat) : (operatorInput precise limit).Sound := by
  refine ⟨input_sound.formation,input_sound.tables,input_sound.sat,?_,input_sound.ranges,?_⟩
  · intro b sg C ts lookup support accepted
    change (ts.isEmpty && ((dispatch b).isSome || decide
      (b = "%Integer.greater" ∨ b = "%Integer.add" ∨ b = "%Integer.subtract" ∨ b = "%Integer.negate" ∨
       b = "%Float.greater" ∨ b = "%Float.lessOrEqual" ∨ b = "%Float32.greater" ∨ b = "%Float32.lessOrEqual"))) = true at accepted
    obtain ⟨ht,hn⟩ := Bool.and_eq_true_iff.mp accepted
    rcases Bool.or_eq_true_iff.mp hn with hp | ho
    · exact input_sound.admits b sg C ts lookup support (Bool.and_eq_true_iff.mpr ⟨hp,ht⟩)
    · rcases of_decide_eq_true ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have same : sg = StandardOrderResponse.signature .integer64 := Option.some.inj (lookup.symm.trans Integer_greater_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardArithmeticResponse.API.signature .integer64 .add := Option.some.inj (lookup.symm.trans Integer_add_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardArithmeticResponse.API.signature .integer64 .subtract := Option.some.inj (lookup.symm.trans Integer_subtract_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardArithmeticResponse.API.signature .integer64 .negate := Option.some.inj (lookup.symm.trans Integer_negate_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardOrderResponse.signature .float64 := Option.some.inj (lookup.symm.trans Float_greater_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardOrderResponse.signature .float64 := Option.some.inj (lookup.symm.trans Float_lessOrEqual_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardOrderResponse.signature .float32 := Option.some.inj (lookup.symm.trans Float32_greater_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
      · have same : sg = StandardOrderResponse.signature .float32 := Option.some.inj (lookup.symm.trans Float32_lessOrEqual_old)
        subst sg
        cases ts with | nil => rfl | cons _ _ => cases ht
  · intro o t b ts h ht
    change operatorSelect precise o t = some (b,ts) at h
    unfold operatorSelect at h
    split at h <;> cases h <;> trivial

private def programMaterial (parameters : List (String × Ty)) (body : Expr) (result : Ty)
    (opened : Bool := false) : CheckTables.Materials := {defs := [("main",{
  tparams := [],neffs := 0,names := parameters.map Prod.fst,params := parameters.map Prod.snd,
  rangeParams := if opened then [.path] else [],ret := result,eff := Eff.empty,body := .last body})]}
private def programAccepted (q : Check.Input) (parameters : List (String × Ty)) (body : Expr)
    (result : Ty) (opened : Bool := false) : Bool :=
  let m := programMaterial parameters body result opened
  (CheckAccept.checkProgramAccepted (m.input q) required m.program).toBool
private def trueArm : Expr := .ite (gt int (.local 0) zero) (.last (.local 0)) (.last one)
private def falseArm : Expr := .ite (gt int (.local 0) zero) (.last one) (.last (.local 0))
private def nonpositiveArm : Expr := .ite (gt int (.local 0) zero) (.last zero) (.last (.local 0))
private def floatMaterial (small nonpositive opened : Bool) : CheckTables.Materials := Id.run do
  let a := Ty.base (if small then .float32 else .float)
  let sort : «Sort» := if small then .float32 else .float64
  let z := if small then Term.float32 0 else Term.float64 0
  let zeroTy := Ty.refined a (.compare sort .eq (.var 0) z)
  let pred := if nonpositive then Pred.compare sort .le (.var 0) (.var 1)
    else Pred.not (.compare sort .gt (.var 0) (.var 1))
  let body := Expr.ite (gt a (.local 1) (.local 0)) (.last .unit)
    (.bind .bind (.refined a pred) (.local 1) (.last .unit))
  return programMaterial [("x",a),("zero",zeroTy)] body (.base .unit) opened
private def floatAccepted (precise small nonpositive opened : Bool) : Bool :=
  let m := floatMaterial small nonpositive opened
  (CheckAccept.checkProgramAccepted (m.input (operatorInput precise)) required m.program).toBool

/-- Floatの偽の枝はnot greaterを与え、NaNを除かずlessOrEqualへ強めない。 -/
theorem float_false_branches :
    floatAccepted true true false false = true ∧ floatAccepted false true false false = false ∧
    floatAccepted true true true false = false ∧
    floatAccepted true false false false = true ∧ floatAccepted false false false false = false ∧
    floatAccepted true false true false = false ∧
    floatAccepted true true false true = true ∧ floatAccepted true false false true = true ∧
    floatAccepted true true true true = false ∧ floatAccepted true false true true = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

private def budgetTypeIs (limit : Nat) (expected : Ty) : Bool :=
  match Check.checkExpr (operatorInput true limit) [] [] [] none .other [] (add one two) with
  | .error _ => false
  | .ok (a,_) => CheckCompare.rawTyEq input.formation.atoms a expected

private def branchTrueProof : Certificate :=
  (Certificate.refute
          ((((Refutation.closeAtom 6 5).consume.cases
                                            (Refutation.builtin
                                                {
                                                  predicate :=
                                                    Pred.compare «Sort».boolean Comparison.eq (Term.boolean true)
                                                      (Term.boolean true),
                                                  lemma := BuiltinLemma.closed, arguments := [], references := [] }
                                                (Refutation.closeAtom 7 5).consume).consume).consume.cases
                                      ((Refutation.derive
                                                (LinearStep.combine [(1, 1), (5, 1)]
                                                  {
                                                    coefficients := List.replicate 6 0,
                                                    bound := -1 })
                                                (Refutation.closeLinear 7)).consume.cases
                                          (Refutation.derive
                                              (LinearStep.combine [(1, 1), (5, 1)]
                                                {
                                                  coefficients := List.replicate 6 0,
                                                  bound := -1 })
                                              (Refutation.closeLinear
                                                7)).consume).consume).consume.consume.consume.consume.consume.consume.consume.consume.consume.cases
                (Refutation.closeAtom 4
                                  0).consume.consume.consume.consume.consume.consume.consume.consume).consume.consume)

private def branchFalseProof : Certificate :=
  (Certificate.refute
          ((Refutation.builtin
                                    {
                                      predicate :=
                                        ((Pred.compare «Sort».boolean Comparison.eq (Term.var 0) (Term.boolean true)).and
                                            (Pred.compare «Sort».boolean Comparison.eq (Term.var 0)
                                              (Term.boolean false))).not,
                                      lemma := BuiltinLemma.booleanApart, arguments := [Term.var 0], references := [] }
                                    ((Refutation.closeAtom 0 5).consume.cases
                                      (Refutation.closeAtom 4
                                          5).consume)).consume.consume.consume.consume.consume.consume.consume.consume.cases
                (((Refutation.closeAtom 6 5).consume.cases
                                          (Refutation.derive
                                              (LinearStep.combine [(1, 1), (6, 1)]
                                                {
                                                  coefficients := List.replicate 6 0,
                                                  bound := -1 })
                                              (Refutation.closeLinear 7)).consume).consume.cases
                                    ((Refutation.builtin
                                              {
                                                predicate :=
                                                  (Pred.compare «Sort».boolean Comparison.eq (Term.boolean false)
                                                      (Term.boolean true)).not,
                                                lemma := BuiltinLemma.closed, arguments := [], references := [] }
                                              (Refutation.closeAtom 6 7).consume).consume.cases
                                        (Refutation.derive
                                            (LinearStep.combine [(1, 1), (6, 1)]
                                              {
                                                coefficients := List.replicate 6 0,
                                                bound := -1 })
                                            (Refutation.closeLinear
                                              7)).consume).consume).consume.consume.consume.consume.consume.consume.consume.consume.consume).consume.consume)

private def positiveLocalProof : Certificate :=
  (Certificate.refute
          ((Refutation.derive
                                  (LinearStep.combine [(3, 1), (4, 1)]
                                    { coefficients := List.replicate 5 0,
                                      bound := -1 })
                                  (Refutation.closeLinear 5)).consume.consume.consume.consume.cases
                      (Refutation.builtin
                                {
                                  predicate :=
                                    Pred.compare «Sort».boolean Comparison.eq (Term.boolean true) (Term.boolean true),
                                  lemma := BuiltinLemma.closed, arguments := [], references := [] }
                                (Refutation.closeAtom 5
                                    2).consume).consume.consume.consume.consume).consume.consume.consume.consume.consume)


private def boolCertificates (path : List Nat) (index : Nat) : Option CheckSubtyping.ExchangeCertificate :=
  if path.reverse.take 2 = [0,1] ∧ index = 1 then some ⟨branchTrueProof,[]⟩
  else if path.reverse.take 2 = [0,1] ∧ index = 2 then some ⟨branchFalseProof,[]⟩ else none
private def positiveInput (precise : Bool) : Check.Input :=
  {operatorInput precise with
    logicCertificates := fun path i =>
      if (path.reverse.take 4 = [0,1,0,1]) then some ⟨positiveLocalProof,[]⟩ else boolCertificates path i }
private def boolInput (precise : Bool) : Check.Input :=
  {operatorInput precise with logicCertificates := boolCertificates}

/-- 同じ有限証明書を両表へ渡し、精密な比較の真の枝で0<xを使用する。 -/
theorem integer_true_branch :
    programAccepted (positiveInput true) [("x",int)] trueArm positive = true ∧
    programAccepted (positiveInput false) [("x",int)] trueArm positive = false ∧
    programAccepted (positiveInput true) [("x",int)] trueArm positive true = true ∧
    programAccepted (boolInput true) [("x",int)] falseArm positive = false := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals cbv

private def nonpositiveLocalProof : Certificate :=
  (Certificate.refute
          ((Refutation.builtin
                                  {
                                    predicate :=
                                      (Pred.compare «Sort».boolean Comparison.eq (Term.boolean false)
                                          (Term.boolean true)).not,
                                    lemma := BuiltinLemma.closed, arguments := [], references := [] }
                                  (Refutation.closeAtom 2 5).consume).consume.consume.consume.consume.cases
                      (Refutation.derive
                                (LinearStep.combine [(3, 1), (4, 1)]
                                  { coefficients := List.replicate 5 0,
                                    bound := -1 })
                                (Refutation.closeLinear
                                  5)).consume.consume.consume.consume).consume.consume.consume.consume.consume)

private def incrementProof : Certificate :=
  (Certificate.refute
          (Refutation.derive
                                                                      (LinearStep.combine
                                                                        [(1, 1), (7, 1), (11, 1), (14, 1)]
                                                                        {
                                                                          coefficients := List.replicate 16 0,
                                                                          bound := Int.negSucc 0 })
                                                                      (Refutation.closeLinear
                                                                        15)).consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume)

private def decrementProof : Certificate :=
  (Certificate.refute
          (Refutation.derive
                                                                      (LinearStep.combine
                                                                        [(0, 1), (7, 1), (10, 1), (14, 1)]
                                                                        {
                                                                          coefficients := List.replicate 16 0,
                                                                          bound := Int.negSucc 0 })
                                                                      (Refutation.closeLinear
                                                                        15)).consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume.consume)


private def nonpositiveInput (precise : Bool) : Check.Input :=
  {operatorInput precise with
    logicCertificates := fun path i =>
      if (path.reverse.take 4 = [0,2,0,1]) then some ⟨nonpositiveLocalProof,[]⟩ else boolCertificates path i }
private def stepUp : Ty := .refined int (.lt (.var 1) (.var 0))
private def stepDown : Ty := .refined int (.lt (.var 0) (.var 1))
private def negative : Ty := .refined int (.eq (.var 0) (.neg (.var 1)))
private def arithmeticInput (precise : Bool) (subtract : Bool) : Check.Input :=
  {operatorInput precise with
    logicCertificates := fun path index =>
      if (path.reverse.take 3 = [19,0,1] ∧ index = 0) then
        some ⟨if subtract then decrementProof else incrementProof,[]⟩ else none }

/-- Integerの偽の枝ではx<=0が成り立つ。Floatの反例と混同しない。 -/
theorem integer_false_branch :
    programAccepted (nonpositiveInput true) [("x",int)] nonpositiveArm nonpositive = true ∧
    programAccepted (nonpositiveInput false) [("x",int)] nonpositiveArm nonpositive = false ∧
    programAccepted (nonpositiveInput true) [("x",int)] nonpositiveArm nonpositive true = true := by
  refine ⟨?_,?_,?_⟩
  all_goals cbv

/-- 加減算の一般の含意には固定した外部証明書を使い、負号の等式は自動で移す。 -/
theorem integer_arithmetic :
    programAccepted (arithmeticInput true false) [("x",int)] (add (.local 0) one) stepUp = true ∧
    programAccepted (arithmeticInput false false) [("x",int)] (add (.local 0) one) stepUp = false ∧
    programAccepted (arithmeticInput true true) [("x",int)] (sub (.local 0) one) stepDown = true ∧
    programAccepted (arithmeticInput false true) [("x",int)] (sub (.local 0) one) stepDown = false ∧
    programAccepted (operatorInput true) [("x",int)] (neg (.local 0)) negative = true ∧
    programAccepted (operatorInput false) [("x",int)] (neg (.local 0)) negative = false ∧
    programAccepted (arithmeticInput true false) [("x",int)] (add (.local 0) zero) stepUp = false ∧
    programAccepted (arithmeticInput true false) [("x",int)] (add (.local 0) one) stepUp true = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

private def budgetObservation (limit : Nat) : Bool × Bool × Bool × Bool :=
  (budgetTypeIs limit int,budgetTypeIs limit addResult,
   programAccepted (operatorInput true limit) [] (add one two) int,
   programAccepted (operatorInput true limit) [] (add one two) addResult)
private def primaryChecked (limit : Nat) : Bool :=
  let q := operatorInput true limit
  match CheckInfer.inferExprFuel 64 q {logic := q.logicCertificates} [] [] [] [] [] none .other [] (add one two) with
  | .error _ => false
  | .ok s => Check.checkExprAt q [] [] [] [] [] none .other [] (add one two)
      (CheckFinite.ty q.formation.atoms s.type) (CheckFinite.eff q.formation.atoms s.effect)
      (CheckFinite.guide q.formation.atoms s.guide)
private def legacySelected (limit : Nat) : Bool :=
  let q := operatorInput true limit
  match CheckInfer.inferExpr q {logic := q.logicCertificates} [] [] [] [] [] none .other [] (add one two) with
  | .ok s => match s.guide with | .node .E_Binary h _ => h.typeLists.isEmpty | _ => false
  | _ => false

/-- 0は内部入力の対照。明示した定義のproofSteps=0を許す例ではない。 -/
theorem budget_boundaries :
    budgetObservation 0 = (true,false,true,false) ∧
    budgetObservation 2 = (true,false,true,false) ∧
    budgetObservation 3 = (true,false,true,false) ∧
    budgetObservation 4 = (false,true,true,true) ∧
    programAccepted (operatorInput true 2) [] (add one two) int true = true ∧
    programAccepted (operatorInput true 2) [] (add one two) addResult true = false ∧
    programAccepted (operatorInput true 4) [] (add one two) addResult true = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

/-- 同じ低予算で通常の候補は失敗するが、省略型列の旧候補と公開入口は成功する。 -/
theorem budget_compatibility :
    primaryChecked 2 = false ∧ primaryChecked 4 = true ∧
    legacySelected 2 = true ∧ legacySelected 4 = false := by cbv

private def headReady (precise : Bool) (op : Operator) (type : Ty) (opened : Bool := false) : Bool :=
  let q := operatorInput precise
  match q.opPrim op type with
  | none => false
  | some (b,ts) =>
    let e := Expr.primName b ts [] []
    let h : Check.Hints := {heads := [.plain]}
    (if opened then CheckOpen.head q [] [] [] [] e h 0 else Check.head q [] [] [] [] e h 0).isSome
private def mismatchReason (precise : Bool) : Bool :=
  match Check.checkExpr (operatorInput precise) [] [] [] none .other [] (add yes one) with
  | .error e => decide (e.kind = .rejected ∧ e.reason = "type or certificate check failed")
  | _ => false
private def wrongSortIsolated (opened : Bool) : Bool := Id.run do
  let q := operatorInput false
  let .ok s := CheckInfer.inferExprFuel 64 q {} [] [] [] [] [] none .other [] (add yes one) | return false
  let .node .E_Binary h [left,right] := CheckFinite.guide q.formation.atoms s.guide | return false
  let [l,u] := h.tys 0 | return false
  let e := Expr.primName "%Integer.add" [] [] []
  let head := if opened then CheckOpen.head q [] [] [] [] e h 0 else Check.head q [] [] [] [] e h 0
  let some (sg,_) := head | return false
  let children := if opened then
      CheckOpen.checkExprAt q [] [] [] [] [] none .other [] yes l Eff.empty left &&
        CheckOpen.checkExprAt q [] [] [] [] [] none .other [] one u Eff.empty right
    else Check.checkExprAt q [] [] [] [] [] none .other [] yes l Eff.empty left &&
        Check.checkExprAt q [] [] [] [] [] none .other [] one u Eff.empty right
  let formed := if opened then CheckOpen.annotation q [] [] [] l && CheckOpen.annotation q [] [] [] u
    else Check.annotation q [] [] [] l && Check.annotation q [] [] [] u
  let fits := if opened then CheckOpen.valsTel q [] [] 2 (bindParams [] [l,u]) [] [] (boundVars 2)
      (Tel.shiftV 2 0 sg) (h.ty 0) (h.eff 0) h 0
    else Check.valsTel q [] [] 2 (bindParams [] [l,u]) [] [] (boundVars 2)
      (Tel.shiftV 2 0 sg) (h.ty 0) (h.eff 0) h 0
  return formed && children && !fits

/-- 同じ実head・支持・形成・子を保ち、primitiveへの型の不適合で拒否する。 -/
theorem wrong_sort_boundary :
    headReady false (.binary .add) int = true ∧ headReady true (.binary .add) int = true ∧
    headReady false (.binary .add) int true = true ∧ headReady true (.binary .add) int true = true ∧
    mismatchReason false = true ∧ mismatchReason true = true ∧
    wrongSortIsolated false = true ∧ wrongSortIsolated true = true ∧
    programAccepted (operatorInput false) [] (add yes one) int = false ∧
    programAccepted (operatorInput true) [] (add yes one) int = false ∧
    programAccepted (operatorInput false) [] (add yes one) int true = false ∧
    programAccepted (operatorInput true) [] (add yes one) int true = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

private theorem Float32_greater_delta_old : completed.delta "%Float32.greater" =
    (StandardOrderResponse.table StandardModel.signatureBase).delta "%Float32.greater" := by
  have h := StandardModel.complete_delta StandardModel.nameLists_wf
    (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions .p029
  exact h.trans (by rfl)
private theorem Float32_greater_delta_precise : completed.delta "%Float32.greater.refined" =
    (Entry.order .float32 .gt).delta "%Float32.greater.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.order .float32 .gt)
attribute [local cbv_eval] Float32_greater_delta_old Float32_greater_delta_precise
private theorem Float32_lessOrEqual_delta_old : completed.delta "%Float32.lessOrEqual" =
    (StandardOrderResponse.table StandardModel.signatureBase).delta "%Float32.lessOrEqual" := by
  have h := StandardModel.complete_delta StandardModel.nameLists_wf
    (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions .p032
  exact h.trans (by rfl)
private theorem Float32_lessOrEqual_delta_precise : completed.delta "%Float32.lessOrEqual.refined" =
    (Entry.order .float32 .le).delta "%Float32.lessOrEqual.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.order .float32 .le)
attribute [local cbv_eval] Float32_lessOrEqual_delta_old Float32_lessOrEqual_delta_precise
private theorem Float_greater_delta_old : completed.delta "%Float.greater" =
    (StandardOrderResponse.table StandardModel.signatureBase).delta "%Float.greater" := by
  have h := StandardModel.complete_delta StandardModel.nameLists_wf
    (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions .p020
  exact h.trans (by rfl)
private theorem Float_greater_delta_precise : completed.delta "%Float.greater.refined" =
    (Entry.order .float64 .gt).delta "%Float.greater.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.order .float64 .gt)
attribute [local cbv_eval] Float_greater_delta_old Float_greater_delta_precise
private theorem Float_lessOrEqual_delta_old : completed.delta "%Float.lessOrEqual" =
    (StandardOrderResponse.table StandardModel.signatureBase).delta "%Float.lessOrEqual" := by
  have h := StandardModel.complete_delta StandardModel.nameLists_wf
    (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions .p023
  exact h.trans (by rfl)
private theorem Float_lessOrEqual_delta_precise : completed.delta "%Float.lessOrEqual.refined" =
    (Entry.order .float64 .le).delta "%Float.lessOrEqual.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.order .float64 .le)
attribute [local cbv_eval] Float_lessOrEqual_delta_old Float_lessOrEqual_delta_precise
private theorem Integer_add_delta_old : completed.delta "%Integer.add" = StandardScalar.integerDelta "%Integer.add" := by rfl
private theorem Integer_add_delta_precise : completed.delta "%Integer.add.refined" =
    (Entry.add .integer64).delta "%Integer.add.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.add .integer64)
attribute [local cbv_eval] Integer_add_delta_old Integer_add_delta_precise
private theorem Integer_negate_delta_old : completed.delta "%Integer.negate" = StandardScalar.integerDelta "%Integer.negate" := by rfl
private theorem Integer_negate_delta_precise : completed.delta "%Integer.negate.refined" =
    (Entry.negate .integer64).delta "%Integer.negate.refined" :=
  StandardOperatorPrecision.complete_delta StandardModel.nameLists_wf _ _ (.negate .integer64)
attribute [local cbv_eval] Integer_negate_delta_old Integer_negate_delta_precise
attribute [local cbv_opaque] completed StandardModel.complete
private def expectedReplies : List (Option Outcome × Option Outcome) :=
  [(some (.val (.const (.boolean false))),some (.val (.const (.boolean false)))),
   (some (.val (.const (.boolean false))),some (.val (.const (.boolean true)))),
   (some (.val (.const (.boolean false))),some (.val (.const (.boolean true)))),
   (some (.val (.const (.boolean true))),some (.val (.const (.boolean false)))),
   (some (.val (.const (.boolean false))),some (.val (.const (.boolean true)))),
   (some (.val (.const (.boolean true))),some (.val (.const (.boolean false))))]
private def f32Replies (precise : Bool) : List (Option Outcome × Option Outcome) :=
  ([2143289344,0,2147483648,2139095040,4286578688,1065353216] : List UInt32).map fun bits =>
    (completed.delta (if precise then "%Float32.greater.refined" else "%Float32.greater") [] [] [] [.const (.float32 bits),.const (.float32 0)],
     completed.delta (if precise then "%Float32.lessOrEqual.refined" else "%Float32.lessOrEqual") [] [] [] [.const (.float32 bits),.const (.float32 0)])
private def f64Replies (precise : Bool) : List (Option Outcome × Option Outcome) :=
  ([9221120237041090560,0,9223372036854775808,9218868437227405312,18442240474082181120,4607182418800017408] : List UInt64).map fun bits =>
    (completed.delta (if precise then "%Float.greater.refined" else "%Float.greater") [] [] [] [.const (.float64 bits),.const (.float64 0)],
     completed.delta (if precise then "%Float.lessOrEqual.refined" else "%Float.lessOrEqual") [] [] [] [.const (.float64 bits),.const (.float64 0)])
/-- 実完成表の旧名と精密名はNaN・±0・±∞・1で同じ応答を返す。 -/
theorem float_actual_replies : f32Replies false = expectedReplies ∧ f32Replies true = expectedReplies ∧
    f64Replies false = expectedReplies ∧ f64Replies true = expectedReplies := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals cbv
/-- 正常応答の契約はオーバーフローのStopを排除しない。 -/
theorem integer_actual_stop : completed.delta "%Integer.add" [] [] [] [.const (.integer ⟨9223372036854775807,by decide⟩),.const (.integer ⟨1,by decide⟩)] = some (.err "IntegerOverflow") ∧
    completed.delta "%Integer.add.refined" [] [] [] [.const (.integer ⟨9223372036854775807,by decide⟩),.const (.integer ⟨1,by decide⟩)] = some (.err "IntegerOverflow") ∧
    completed.delta "%Integer.negate" [] [] [] [.const (.integer ⟨-9223372036854775808,by decide⟩)] = some (.err "IntegerOverflow") ∧
    completed.delta "%Integer.negate.refined" [] [] [] [.const (.integer ⟨-9223372036854775808,by decide⟩)] = some (.err "IntegerOverflow") := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals cbv

private def maxInteger : Expr := .literal (.integer ⟨9223372036854775807,by decide⟩)
private def overflowResult : Ty := (Entry.add .integer64).result (.integer 9223372036854775807) (.integer 1)

/-- 旧名の基本型と精密名の基本型への忘却を保ち、精密な正常応答型をStopにも付ける。 -/
theorem old_and_precise_programs :
    programAccepted (operatorInput false) [("x",int)] (add (.local 0) one) int = true ∧
    programAccepted (operatorInput true) [("x",int)] (add (.local 0) one) int = true ∧
    programAccepted (operatorInput false) [] (add one two) addResult = false ∧
    programAccepted (operatorInput true) [] (add one two) addResult = true ∧
    programAccepted (operatorInput false) [] (add maxInteger one) int = true ∧
    programAccepted (operatorInput false) [] (add maxInteger one) overflowResult = false ∧
    programAccepted (operatorInput true) [] (add maxInteger one) overflowResult = true ∧
    programAccepted (operatorInput true) [] (add maxInteger one) overflowResult true = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

end
end Benitoite.Release.Refinement.Surface.OperatorInferenceExamples
