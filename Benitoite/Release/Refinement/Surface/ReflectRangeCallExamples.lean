import Benitoite.Release.Refinement.MathReadingCallArmPremises
import Benitoite.Release.Refinement.Surface.RangeFunctionExamples

/-! # 範囲の仮引数を持つ関数の直接の呼出しの腕の前提の例

範囲の仮引数を一つ持ち、仮引数の型が範囲の変数を読む関数（`RangeFunctionExamples.inspectDecl`）で、直接の呼出しの腕
（`Expr.MathMeaningAtIn.callReflect`）が受ける依存列の前提を確かめる。腕は、宣言の依存列が範囲の仮引数の下で整形式で
あることを受け、範囲の実引数で具体化した依存列の整形式と有限支持を腕の中で出す
（`CheckArguments.functionRangeTel_facts`）。 -/
namespace Benitoite.Release.Refinement.Surface.ReflectRangeCallExamples
open Scope.Domain RangeFunctionExamples

/-- 関数の依存列は、範囲の仮引数の下で整形式である（腕の前提 `hw` の形）。 -/
theorem inspect_wf (k : Kind) :
    (Ty.dependentFn (signatureTel (inspectDecl k).names (inspectDecl k).params (inspectDecl k).ret
      (inspectDecl k).eff)).WF (inspectDecl k).rangeParams.length 0 0 := by
  simp [inspectDecl, targetTy, signatureTel, Ty.WF, Tel.WF, RangeIx.WF, Eff.WF, Eff.empty, Ty.WFList, Eff.Canonical,
    Eff.norm, Ty.normTys]

/-- 範囲の変数を読む依存列は、範囲の変数の無い文脈では整形式でない。範囲の仮引数の下の整形式に替える前の腕の前提
（範囲の深さ 0 の整形式）は、この関数では偽である。 -/
theorem inspect_not_wf0 (k : Kind) :
    ¬ (Ty.dependentFn (signatureTel (inspectDecl k).names (inspectDecl k).params (inspectDecl k).ret
      (inspectDecl k).eff)).WF 0 0 0 := by
  simp [inspectDecl, targetTy, signatureTel, Ty.WF, Tel.WF, RangeIx.WF]

/-- 関数の依存列は、どの原子の一覧にも支持される（効果の原子を持たない）。 -/
theorem inspect_support (s : List Atom) (k : Kind) : (inspectDecl k).tel.Support (· ∈ s) := by
  simp [inspectDecl_tel, inspectTel, targetTy, Tel.Support, Ty.Support, Eff.Support, Eff.empty, Ty.SupportList]

/-- 種類に合う閉じた範囲 `r` を範囲の実引数にした呼出し: 具体化した依存列は範囲の変数を持たない整形式で、行の条件を保ち、
仮引数の型は `r` を読む対象型である。 -/
theorem inspect_inst (q : CheckFormation.Input) (k : Kind) (r : RangeExpr)
    (hfit : CheckArguments.rangesFit [r] [k] = true) (hr : ∀ a ∈ q.atoms, a.instR [r] ∈ q.atoms) :
    (Ty.dependentFn (CheckArguments.functionRangeTel q [r] (inspectDecl k).tel)).WF 0 0 0 ∧
      CheckArguments.functionRangeTel q [r] (inspectDecl k).tel = inspectTel k (.fixed r) := by
  have hw : (Ty.dependentFn (inspectDecl k).tel).WF [k].length 0 0 := by
    rw [inspectDecl_tel]
    simp [inspectTel, targetTy, Ty.WF, Tel.WF, RangeIx.WF, Eff.WF, Eff.empty, Ty.WFList, Eff.Canonical, Eff.norm,
      Ty.normTys]
  have hrw : (inspectDecl k).tel.RowsIn (· < 0) := by
    simp [inspectDecl_tel, inspectTel, targetTy, Tel.RowsIn, Ty.RowsIn, Eff.RowsIn, Eff.empty, Ty.RowsInList]
  obtain ⟨-, hw', -⟩ := CheckArguments.functionRangeTel_facts (inspect_support q.atoms k) hr hfit hw hrw
  refine ⟨hw', ?_⟩
  rw [CheckArguments.functionRangeTel_eq (inspect_support q.atoms k) hr]
  have hm : (mapRangeAtoms (rangeAt 0 [r]) fun _ => false) = fun _ => false := by
    funext x
    simp [mapRangeAtoms]
  simp [hm, rangeTel, Tel.instR, Tel.substRAt, Tel.mapRanges, inspectDecl_tel, inspectTel, targetTy, Tel.rawMapRanges,
    Ty.rawMapRanges, mapIx, rangeAt, Tel.norm, Ty.norm, Eff.rawMapRanges, Eff.empty, Eff.norm, Ty.normTys,
    mapRangesTys]

/-- 本体の中の呼出しの腕（`Expr.MathMeaningAtIn.callReflect_inBody_ofFacts`）が呼ばれる側の宣言に置く前提の組（`hfacts`）は、
この関数で成り立つ。依存列の整形式は範囲の仮引数の下で読む（範囲の深さ 0 では偽である。`inspect_not_wf0`）。 -/
theorem inspect_callArmFacts (k : Kind) :
    (inspectDecl k).dictParams = [] ∧ (inspectDecl k).params.length ≤ (inspectDecl k).names.length ∧
      (Ty.dependentFn (signatureTel (inspectDecl k).names (inspectDecl k).params (inspectDecl k).ret
        (inspectDecl k).eff)).WF (inspectDecl k).rangeParams.length (inspectDecl k).tparams.length 0 ∧
      (signatureTel (inspectDecl k).names (inspectDecl k).params (inspectDecl k).ret (inspectDecl k).eff).RowsIn
        (· < (inspectDecl k).neffs) ∧
      (∀ a ∈ (inspectDecl k).params, a.ReadPredsAt (fun _ _ => True)) ∧
      (inspectDecl k).ret.ReadPredsAt (fun _ _ => True) ∧
      (inspectDecl k).ret.WF (inspectDecl k).rangeParams.length (inspectDecl k).tparams.length
        (inspectDecl k).params.length := by
  refine ⟨rfl, by simp [inspectDecl], inspect_wf k, ?_, ?_, ?_, ?_⟩
  · simp [inspectDecl, targetTy, signatureTel, Tel.RowsIn, Ty.RowsIn, Eff.RowsIn, Eff.empty, Ty.RowsInList]
  · intro a ha
    simp only [inspectDecl, List.mem_singleton] at ha
    subst ha
    simp [targetTy, Ty.ReadPredsAt]
  · simp [inspectDecl, Ty.ReadPredsAt]
  · simp [inspectDecl, Ty.WF]

end Benitoite.Release.Refinement.Surface.ReflectRangeCallExamples
