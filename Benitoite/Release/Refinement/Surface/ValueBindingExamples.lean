import Benitoite.Release.Refinement.Surface.CheckValueBinding
import Benitoite.Release.Refinement.ValueTermSubstitution
import Benitoite.Exchange.RefinedJson
import Benitoite.Release.Refinement.Surface.CheckInfer
import Benitoite.Release.Refinement.Surface.CheckNoRangeClauses

/-! # 値の束縛の関係・自動の葉・値の項置換の境界 -/
namespace Benitoite.Release.Refinement.Surface.ValueBindingExamples
open CheckValueBinding

private def sorts : List «Sort» :=
  [.integer, .character, .float64, .float32, .decimal, .boolean, .string, .unit,
   .list, .bytes, .map, .set, .data]

/-- 開いた同じ項の反射性は外部の証明書を読まずに生成する。 -/
example : sorts.all (fun s => bindingRelationEnabled s ["Left", "Right"] &&
    (bindingReflCertificate s ["Left", "Right"] (.var 7)).check [] .empty [] []
      (fieldRelation s ["Left", "Right"] none (.var 7) (.var 7))) = true := by decide

/-- 旧い閉評価の葉では開いたFloat項を証明できない。 -/
example : (PreparedLeaf.mk (floatFieldRelation .binary64 (.var 0) (.var 0))
    .closed [] []).checkRaw [] .empty [] [] = false := by decide
example : (bindingReflCertificate .float64 [] (.var 0)).check [] .empty [] []
    (floatFieldRelation .binary64 (.var 0) (.var 0)) = true := by decide
example : (bindingReflCertificate .float32 [] (.var 0)).check [] .empty [] []
    (floatFieldRelation .binary32 (.var 0) (.var 0)) = true := by decide

/-- FloatのIEEE等号だけにはNaNの反射性を与えない。偽の葉は拒否する。 -/
example : (PreparedLeaf.mk (.compare .float64 .eq (.var 0) (.var 0))
    (.valueBindingRefl .float64 []) [.var 0] []).checkRaw [] .empty [] [] = false := by decide
example : { bindingReflLeaf .float64 [] (.var 0) with arguments := [.var 1] }.checkRaw [] .empty [] [] = false := by decide

/-- rawの整数射影の等号だけでFloatの型を捏造しない。 -/
example (Γ : Ctx) : ¬(Pred.eq (.float64 0) (.float64 0)).Sorted Γ none := by
  simp [Pred.Sorted, Term.HasSort, Term.Shape]

/-- dataの葉は反射的でも、列の構成子の宣言照合は省けない。 -/
example {P : Refinement.Program} {C : TypeCtx} {Γ : Ctx} (h : P.cons "Missing" = none) :
    ¬(fieldRelation .data ["Missing"] none (.var 0) (.var 0)).Declared P C Γ none := by
  simp [fieldRelation, constructorFieldRelation, predicateIff, Pred.Declared, h]

/-- ±0を区別し、NaN payloadの同一性は要求しない。 -/
example : (floatFieldRelation .binary64 (.float64 0) (.float64 0x8000000000000000)).evalClosed =
    some false := by decide
example : (floatFieldRelation .binary64 (.float64 0x7ff8000000000001)
    (.float64 0x7ff8000000000002)).evalClosed = some true := by decide
example : (floatFieldRelation .binary32 (.float32 0) (.float32 0x80000000)).evalClosed =
    some false := by decide
example : (floatFieldRelation .binary32 (.float32 0x7fc00001)
    (.float32 0x7fc00002)).evalClosed = some true := by decide

private def positive : Pred := .lt (.integer 0) (.var 0)
private def intTy : Ty := .refined (.base .integer) positive
private def intRel : Pred := .eq (.var 0) (.var 1)

/-- Rは古い篩を消さず、一層の連言になる。 -/
example : valueBindingType intTy [] (.var 0) =
    .refined (.base .integer) (.and positive intRel) := by rfl

/-- 入れ子の導入の問いは新しい反射性の葉だけで閉じる。 -/
example : (bindingReflCertificate .integer [] (.var 0)).check [] .empty [] [positive]
    (intRel.open (.var 0)) = true := by decide

private def builtins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }

private def input : Check.Input := {
  D := {
    funs := fun _ => none
    cons := fun c => if c = "Left" ∨ c = "Right" then
      some {data := "Choice", ntys := 0, args := []} else none
    dataConstructors := fun d => if d = "Choice" then ["Left", "Right"] else [] }
  builtinSource := .custom builtins
  opPrim := fun _ _ => none
  formation := { atoms := [], ctors := fun d => if d = "Choice" then ["Left", "Right"] else [] }
  proofSteps := 10 }

/-- 通常の推論で得た局所の案内へ補助を適用し、既存の独立checkerへ渡す。 -/
private def checkedLocal (a : Ty) (claimed : Term := .var 0) (cs : List ConName := []) : Bool :=
  match CheckInfer.inferExpr input {} [] [] [] [some a] [] none .other [] (.local 0) with
  | .error _ => false
  | .ok child =>
    match bindingValueGuide? child.type cs claimed child.effect child.guide
        [.work .writeCertificate .node] with
    | none => false
    | some g => Check.checkExprAt input [] [] [] [some a] [] none .other [] (.local 0)
        (valueBindingType child.type cs claimed) child.effect g

/-- 一層の連言でも、元の整数の篩を持つ子を再利用して変換する。 -/
theorem checked_integer : checkedLocal intTy = true := by cbv
theorem checked_float64 : checkedLocal (.base .float) = true := by cbv
theorem checked_float32 : checkedLocal (.base .float32) = true := by cbv
example : checkedLocal (.refined (.base .float) (.floatClass .binary64 .finite (.var 0))) = true := by cbv
example : checkedLocal (.refined (.base .float32) (.floatClass .binary32 .finite (.var 0))) = true := by cbv
example : checkedLocal (.base .string) = true := by cbv
example : checkedLocal (.base .character) = true := by cbv
example : checkedLocal (.list (.base .integer)) = true := by cbv
example : checkedLocal (.base .decimal) = true := by cbv
example : checkedLocal (.base .boolean) = true := by cbv
example : checkedLocal (.base .unit) = true := by cbv
example : checkedLocal .bytes = true := by cbv
example : checkedLocal (.map (.base .integer) (.base .unit)) = true := by cbv
example : checkedLocal (.set (.base .integer)) = true := by cbv
theorem checked_data : checkedLocal (.data "Choice" []) (.var 0) ["Left", "Right"] = true := by cbv

/-- 元の式と異なる項との反射性や、偽の子の型は独立検査で拒否する。 -/
theorem reject_claimed_integer : checkedLocal intTy (.integer 5) = false := by cbv
theorem reject_claimed_float64 : checkedLocal (.base .float) (.float64 0) = false := by cbv

/-- 会計が止まった証拠を成功へ変えず、同じ証拠は十分な予算で再検査する。 -/
example : (bindingReflLogicCertificate .float64 [] (.var 0)
    [.work .writeCertificate .node]).result 0 []
      (floatFieldRelation .binary64 (.var 0) (.var 0)) =
        .unknown (some .stepsExhausted) := by decide
example : (bindingReflLogicCertificate .float64 [] (.var 0)
    [.work .writeCertificate .node]).result 1 []
      (floatFieldRelation .binary64 (.var 0) (.var 0)) = .proved := by decide

/-- dataの空列、target、sortなしの型は強化しない。通常の型は残る。 -/
example : valueBindingRelation? (.data "Empty" []) [] (.var 0) (.var 0) = none := by rfl
example : valueBindingType (.scoped "Scope.PathIn" .path (.rvar 2)) [] (.var 0) =
    .scoped "Scope.PathIn" .path (.rvar 2) := by rfl
example : valueBindingType (.fn [] [] (.base .unit) Eff.empty) [] (.var 0) =
    .fn [] [] (.base .unit) Eff.empty := by rfl
example : valueBindingType (.tvar 3) [] (.var 0) = .tvar 3 := by rfl

/-- 値の項の像へ再適用せず、selfと外側の変数を区別する。 -/
example : (Ty.refined (.base .integer) (.eq (.var 0) (.var 1))).substValueTerms
    (fun i => match i with | 0 => .var 1 | 1 => .integer 8 | n => .var n) =
    .refined (.base .integer) (.eq (.var 0) (.var 2)) := by rfl

/-- 開いた範囲の添字と行変数をそのまま残す。 -/
example (σ : Nat → Term) :
    (Ty.scoped "Scope.PathIn" .path (.rvar 3)).substValueTerms σ =
      .scoped "Scope.PathIn" .path (.rvar 3) := by rfl
example (σ : Nat → Term) : (Eff.row 3).substValueTerms σ = Eff.row 3 := by rfl
example (σ : Nat → Term) : (Ty.tvar 2).substValueTerms σ = .tvar 2 := by rfl

/-- Tel.paramと結果のrefinedの二つの束縛を越えた像。 -/
example : (Tel.param "x" (.base .integer)
    (.done (.refined (.base .integer) (.eq (.var 0) (.add (.var 1) (.var 2)))) (Eff.row 3))).substValueTerms
      (fun i => .add (.var i) (.integer 1)) =
    .param "x" (.base .integer)
      (.done (.refined (.base .integer) (.eq (.var 0) (.add (.var 1) (.add (.var 2) (.integer 1)))))
        (Eff.row 3)) := by rfl

/- 有限補題の新タグは既存のJSONの読者でも引数を失わない。 -/
#eval show IO Unit from do
  match (Lean.fromJson? (Lean.toJson (BuiltinLemma.valueBindingRefl .data ["Left", "Right"])) :
      Except String BuiltinLemma) with
  | .ok (.valueBindingRefl .data cs) =>
    unless cs == ["Left", "Right"] do
      throw (IO.userError "valueBindingRefl: constructors changed in JSON roundtrip")
  | .error e => throw (IO.userError e)
  | _ => throw (IO.userError "valueBindingRefl: lemma or sort changed in JSON roundtrip")

end Benitoite.Release.Refinement.Surface.ValueBindingExamples
