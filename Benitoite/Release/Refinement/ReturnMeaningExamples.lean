import Benitoite.Release.Refinement.MainConfigTheorems
import Benitoite.Release.Refinement.CarrierFactsExamples
import Benitoite.Release.Refinement.SurfaceConfigTargetExamples

/-! # 正常な返却値の定理の具体例

`config_return_meaning`（`ReturnMeaning`）とその篩型の読み方 `config_return_refinement` の前提が、具体の入力で同時に
満たせることを示す。開始の閉包は値 127 を返す核の計算で、篩型 `{v: Integer8 | v ≤ 127}`
（`CarrierFactsExamples.upperType`）で型付ける。プログラムと状態付きの応答の表は、構成の対象健全性の例
（`Surface.ConfigTargetExamples.config_facts`）のものを使う。

- `typed`・`start`: 開始の閉包の型付けと開始の条件。篩が一つの原子の述語なので `upperType` は正規形であり
  （`upper_normal`）、閉包の型付けの結果型にできる。
- `returned`: 零段の実行の終点は正常な返却である。
- `return_refinement`: 前提が全て満たされ、結論は返却値 127 が述語 `v ≤ 127` を満たすことを述べる。
- `guarantees_return_meaning`: 同じ結論を、主な定理の束 `ProgramGuarantees` の欄 `return_meaning` から得る。
- `upper_false_1000`: 同じ述語は 1000 について偽であり、結論の述語の成分は自明に真ではない。
-/
namespace Benitoite.Release.Refinement.ReturnMeaningExamples
noncomputable section
open CarrierFactsExamples

abbrev P0 : Program := Surface.TargetObservedExamples.core "/data/a.txt"
abbrev B0 : Builtins := Surface.TargetObservedExamples.table "/data/a.txt"
abbrev σ0 : PathEnv := Surface.TargetReachExamples.environment

/-- 値 127 を返す計算。 -/
def body : Comp := .ret (.const (.integer8 127))

theorem upper_annotation0 (P : Program) : Ty.Annotation P [] [] upperType := by
  constructor
  · simp [upperType, upper, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore, Ty.core]
  · simp [upperType, upper, Ty.Sorted, Pred.Sorted, Term.HasSort, Term.Shape,
      Term.References, Term.VarsIn, Ctx.Readable, Ty.HasSort, Ty.sort?, Ordinary, Ty.core]
  · simp [upperType, upper, Ty.Declared, Pred.Declared, Term.Declared,
      Ctx.declarationSelf, Ctx.extend, Ctx.Readable, Ty.shiftV, Ordinary, Ty.core]

theorem body_typed : HasTypeC P0 B0 StoreTy.empty [] [] [] none body upperType Eff.empty := by
  have ha := upper_annotation0 P0
  exact .C_Return (.V_Sub₀ (.V_Const (by constructor <;> decide)) (integer8_upper_sub P0 [] [])
    ha.wf ha.sorted ha.declared)

/-- 篩が一つの原子の述語なので、`upperType` は正規形である。 -/
theorem upper_normal : upperType.Normal := by
  simp [Ty.Normal, Ty.Canonical, upperType, upper, Ty.norm, Ty.refineNorm, Ty.packRefinements,
    Ty.core, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts]

theorem typed : ClosureTy P0 B0 StoreTy.empty [] none (Closure.pure body) upperType Eff.empty :=
  ClosureTy.pure body_typed (upper_annotation0 P0).done_empty (by intro r h; cases h) upper_normal
    (by intro r h; cases h)

theorem start : StartCondition P0 B0 σ0 (Closure.pure body) := by
  refine StartCondition.of_noLamNames body_typed
    (by simp [body, Comp.Adequate, Val.Adequate])
    (by simp [body, Comp.ClosedNoLamNames, Val.ClosedNoLamNames])
    ⟨⟨by simp [PathEnv.Valid, Surface.TargetReachExamples.environment, Scope.Domain.PathWordWF],
      fun r _ => ?_⟩⟩
    (by simp [body, Comp.RangesScoped, Val.RangesScoped])
  cases r with
  | base b => cases b <;> exact ⟨[], rfl⟩
  | secrets => rfl

/-- 零段の実行の終点（開始の状態）は、値 127 の正常な返却である。 -/
theorem returned : (Config.initial (Closure.pure body)).state.NormalReturn (.const (.integer8 127)) :=
  ⟨_, _, rfl, rfl⟩

/-- 前提が全て満たされ、結論は篩の述語 `v ≤ 127` を返却値 127 について述べる。 -/
theorem return_refinement (reply : Builtins.StatefulResponses) :
    ValueMeaning P0 (fun _ => none) (.base .integer8) (.const (.integer8 127)) ∧
      upper.interpret SymbolModel.empty (selfModel (fun _ => none) (.const (.integer8 127))) = true := by
  obtain ⟨hf, hp, he, hc⟩ := Surface.ConfigTargetExamples.config_facts "/data/a.txt" reply
  exact config_return_refinement hf hp he hc typed start .nil returned

/-- 同じ結論を、主な定理の束 `ProgramGuarantees` の欄 `return_meaning` から得る。 -/
theorem guarantees_return_meaning (reply : Builtins.StatefulResponses) :
    Ty.Annotation P0 [] [] upperType ∧
      ValueMeaning P0 (fun _ => none) upperType (.const (.integer8 127)) := by
  obtain ⟨hf, hp, he, hc⟩ := Surface.ConfigTargetExamples.config_facts "/data/a.txt" reply
  exact (program_guarantees hf hp he hc σ0).return_meaning _ _ _ typed start _ _ _ .nil returned

/-- 同じ述語は 1000 について偽であり、結論の述語の成分は自明に真ではない。 -/
theorem upper_false_1000 :
    upper.interpret ι (selfModel (fun _ => none) (.const (.integer8 1000))) = false := by
  simp [upper, Pred.interpret, Pred.atomValue, integerAs, observeAs, selfModel,
    selfObservation, Val.toTerm?, Term.observe, Term.interpret, Observation.sort]

end
end Benitoite.Release.Refinement.ReturnMeaningExamples
