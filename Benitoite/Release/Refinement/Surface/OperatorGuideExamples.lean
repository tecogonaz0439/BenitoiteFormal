import Benitoite.Release.Refinement.StandardOperatorPrecisionModel
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenSound

namespace Benitoite.Release.Refinement.Surface.OperatorGuideExamples
open Check CheckInfer
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section

private def completed : Builtins :=
  StandardModel.complete StandardModel.nameLists (StandardModel.dataTable []) StandardModel.ApplicationExamples.noAssumptions
private theorem add_lookup : completed.sig "%Integer.add" =
    some (StandardArithmeticResponse.API.signature .integer64 .add) := by rfl
private theorem neg_lookup : completed.sig "%Integer.negate" =
    some (StandardArithmeticResponse.API.signature .integer64 .negate) := by rfl
attribute [local cbv_opaque] completed StandardModel.complete
attribute [local cbv_eval] add_lookup neg_lookup

private def select : OpPrim
  | .binary .add, .base .integer => some ("%Integer.add", [])
  | .neg, .base .integer => some ("%Integer.negate", [])
  | _, _ => none
private def declarations : Declarations := {funs := fun _ => none,cons := fun _ => none}
private def input (ks : List Scope.Domain.Kind := []) : Check.Input := {
  D := declarations,builtinSource := .custom completed,opPrim := select,
  admitsDec := fun b _ ts => decide (b = "%Integer.add" ∨ b = "%Integer.negate") && ts.isEmpty,
  formation := {atoms := StandardSupport.atoms,ctors := fun _ => [],rangeKinds := ks},proofSteps := 1000 }

theorem input_sound (ks : List Scope.Domain.Kind) : (input ks).Sound := by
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
    change (decide (b = "%Integer.add" ∨ b = "%Integer.negate") && ts.isEmpty) = true at accepted
    obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp accepted
    rcases of_decide_eq_true hd with rfl | rfl
    · have same : sg = StandardArithmeticResponse.API.signature .integer64 .add :=
        Option.some.inj (lookup.symm.trans add_lookup)
      subst sg
      cases ts with | nil => rfl | cons _ _ => cases ht
    · have same : sg = StandardArithmeticResponse.API.signature .integer64 .negate :=
        Option.some.inj (lookup.symm.trans neg_lookup)
      subst sg
      cases ts with | nil => rfl | cons _ _ => cases ht
  · intro b rs h; cases h
  · intro o t b ts hop ht
    change select o t = some (b,ts) at hop
    unfold select at hop
    split at hop <;> cases hop <;> trivial

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def one : Expr := .literal (.integer ⟨1,by decide⟩)
private def yes : Expr := .literal (.boolean true)
private def literal : Guide := .node .E_Literal {} []
private def localGuide : Guide := .node .E_Local {} []
private def add (x y : Expr) : Expr := .binary .add int x y
private def neg (x : Expr) : Expr := .neg int x

/-- 実署名から候補を作る。部分型の候補も両checkerで再検査する。 -/
private def guide (Γ : Ctx) (unary : Bool) (types : List Ty) (result : Ty)
    (children : List Guide) : Guide := Id.run do
  let q := input []
  let b := if unary then "%Integer.negate" else "%Integer.add"
  let headExpr := Expr.primName b [] [] []
  let some hg := inferHeadGuide q [] Γ [] headExpr | return .unknown
  let h : Hints := {heads := [hg]}
  let some (sg,_) := Check.head q [] [] Γ [] headExpr h 0 | return .unknown
  let k := if unary then 1 else 2
  let env := bindParams Γ types
  let some (r,ec,gs) := inferValsTel q {} [] Γ k env [] [] (boundVars k) (Tel.shiftV k 0 sg) | return .unknown
  return .node (if unary then .E_Neg else .E_Binary)
    {types := [r],typeLists := [types],effects := [ec],arguments := [gs],heads := [hg],
      subtypes := [inferLe q {} env [] [] 0 r (result.shiftV k 0)]} children

private def retag (types : List Ty) : Guide → Guide
  | .node r h children => .node r {h with typeLists := [types]} children
  | _ => .unknown
private def legacy : Guide → Guide
  | .node r h children => .node r {h with typeLists := []} children
  | _ => .unknown
private def closed (Γ : Ctx) (e : Expr) (a : Ty) (g : Guide) : Bool :=
  Check.checkExprAt (input []) [] [] [] Γ [] none .other [] e a Eff.empty (CheckFinite.guide StandardSupport.atoms g)
private def opened (Γ : Ctx) (e : Expr) (a : Ty) (g : Guide) : Bool :=
  CheckOpen.checkExprAt (input [.path]) [] [] [] Γ [] none .other [] e a Eff.empty (CheckFinite.guide StandardSupport.atoms g)
private def both (Γ : Ctx) (e : Expr) (a : Ty) (g : Guide) : Bool :=
  closed Γ e a g && opened Γ e a g
private def rejects (Γ : Ctx) (e : Expr) (a : Ty) (g : Guide) : Bool :=
  !closed Γ e a g && !opened Γ e a g

/-- 有限化した全ての案内は、両入力が要求する同じ支持を持つ。 -/
theorem guides_supported (g : Guide) :
    (CheckFinite.guide StandardSupport.atoms g).Support StandardSupport.atoms :=
  CheckFinite.guide_support _ _

private def binaryGood : Guide := guide [] false [int,int] int [literal,literal]
private def negGood : Guide := guide [] true [int] int [literal]

/-- 明示した型列、旧省略形、子の篩、tとは異なる結果aを実checkerで受理する。 -/
theorem positives :
    both [] (add one one) int binaryGood = true ∧
    both [] (neg one) int negGood = true ∧
    both [] (add one one) int (legacy binaryGood) = true ∧
    both [] (neg one) int (legacy negGood) = true ∧
    both [some (.refined int (.eq (.var 0) (.integer 1)))] (add (.local 0) one) int
      (guide [some (.refined int (.eq (.var 0) (.integer 1)))] false [.refined int (.eq (.var 0) (.integer 1)),int] int [localGuide,literal]) = true ∧
    both [] (neg one) (.refined int (.le (.var 0) (.var 0)))
      (guide [] true [int] (.refined int (.le (.var 0) (.var 0))) [literal]) = true := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals cbv

/-- 長さの誤りは、同じ実署名と子の案内を保って型列だけを変えて拒否する。 -/
theorem arity_rejections :
    rejects [] (add one one) int (retag [] binaryGood) = true ∧
    rejects [] (add one one) int (retag [int] binaryGood) = true ∧
    rejects [] (add one one) int (retag [int,int,int] binaryGood) = true ∧
    rejects [] (neg one) int (retag [] negGood) = true ∧
    rejects [] (neg one) int (retag [int,int] negGood) = true := by cbv

private def wrongLeft : Guide := guide [] false [bool,int] int [literal,literal]
private def wrongRight : Guide := guide [] false [int,bool] int [literal,literal]
private def wrongNeg : Guide := guide [] true [bool] int [literal]

/-- 実際の子はその型で検査できても、Integerのprimitiveへの適合を欠けば拒否する。 -/
theorem compatibility_rejections :
    closed [] (add yes one) int wrongLeft = false ∧ opened [] (add yes one) int wrongLeft = false ∧
    closed [] (add one yes) int wrongRight = false ∧ opened [] (add one yes) int wrongRight = false ∧
    closed [] (neg yes) int wrongNeg = false ∧ opened [] (neg yes) int wrongNeg = false := by cbv

/-- 子の式のsortの取り違えも両checkerで拒否する。 -/
theorem sort_rejections :
    closed [] (add yes one) int binaryGood = false ∧
    opened [] (add yes one) int binaryGood = false ∧
    closed [] (neg yes) int negGood = false ∧
    opened [] (neg yes) int negGood = false := by cbv

private def hints : Guide → Hints
  | .node _ h _ => h | _ => {}
private def shape (unary : Bool) : Guide → Bool
  | .node .E_Binary _ [_,_] => !unary
  | .node .E_Neg _ [_] => unary
  | _ => false
private def headReady (unary : Bool) (g : Guide) : Bool :=
  let b := if unary then "%Integer.negate" else "%Integer.add"
  (Check.head (input []) [] [] [] [] (.primName b [] [] []) (hints g) 0).isSome &&
  (CheckOpen.head (input [.path]) [] [] [] [] (.primName b [] [] []) (hints g) 0).isSome
private def fitsAt (Γ : Ctx) (unary : Bool) (types : List Ty) (g : Guide) (opened : Bool) : Bool :=
  let q := input (if opened then [.path] else [])
  let b := if unary then "%Integer.negate" else "%Integer.add"
  let h := hints (CheckFinite.guide StandardSupport.atoms g)
  let head := if opened then CheckOpen.head q [] [] Γ [] (.primName b [] [] []) h 0
    else Check.head q [] [] Γ [] (.primName b [] [] []) h 0
  match head with
  | none => false
  | some (sg,_) =>
    let k := if unary then 1 else 2
    if opened then CheckOpen.valsTel q [] [] k (bindParams Γ types) [] []
      (boundVars k) (Tel.shiftV k 0 sg) (h.ty 0) (h.eff 0) h 0
    else Check.valsTel q [] [] k (bindParams Γ types) [] []
      (boundVars k) (Tel.shiftV k 0 sg) (h.ty 0) (h.eff 0) h 0

private def fits := fitsAt []

/-- 名前・支持・形成と子の検査を満たし、primitiveへの適合だけが失敗する。 -/
theorem compatibility_boundary :
    shape false wrongLeft = true ∧ shape false wrongRight = true ∧ shape true wrongNeg = true ∧
    headReady false wrongLeft = true ∧ headReady false wrongRight = true ∧ headReady true wrongNeg = true ∧
    Check.annotation (input []) [] [] [] bool = true ∧ Check.annotation (input []) [] [] [] int = true ∧
    CheckOpen.annotation (input [.path]) [] [] [] bool = true ∧ CheckOpen.annotation (input [.path]) [] [] [] int = true ∧
    both [] yes bool literal = true ∧ both [] one int literal = true ∧
    fits false [bool,int] wrongLeft false = false ∧ fits false [bool,int] wrongLeft true = false ∧
    fits false [int,bool] wrongRight false = false ∧ fits false [int,bool] wrongRight true = false ∧
    fits true [bool] wrongNeg false = false ∧ fits true [bool] wrongNeg true = false := by cbv

/-- 結果aの精密化は、旧のt=aの構造比較では受理されない形である。 -/
theorem result_is_distinct :
    CheckCompare.rawTyEq StandardSupport.atoms int (.refined int (.le (.var 0) (.var 0))) = false := by cbv

/-- sortの誤りも、同じ名前と形成された型を保った子の不一致である。 -/
theorem sort_boundary : headReady false binaryGood = true ∧ headReady true negGood = true ∧
    fits false [int,int] binaryGood false = true ∧ fits false [int,int] binaryGood true = true ∧
    fits true [int] negGood false = true ∧ fits true [int] negGood true = true ∧
    closed [] yes int literal = false ∧ opened [] yes int literal = false := by cbv

private def illSorted : Ty := .refined int (boolCond (.var 0) true)
private def badCtx : Ctx := [some illSorted]
private def formationGuide : Guide := guide badCtx false [illSorted,int] int [localGuide,literal]
/-- 同じill-sorted型の局所の子とValsTelは通り、明示型列の形成だけで拒否する。 -/
theorem formation_boundary :
    headReady false formationGuide = true ∧
    both badCtx (.local 0) illSorted localGuide = true ∧
    fitsAt badCtx false [illSorted,int] formationGuide false = true ∧
    fitsAt badCtx false [illSorted,int] formationGuide true = true ∧
    Check.annotation (input []) [] badCtx [] illSorted = false ∧
    CheckOpen.annotation (input [.path]) [] badCtx [] illSorted = false ∧
    rejects badCtx (add (.local 0) one) int formationGuide = true := by cbv

end
end Benitoite.Release.Refinement.Surface.OperatorGuideExamples
