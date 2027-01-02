import Benitoite.Release.Refinement.StandardHigherPositions

/-! # 高階の型位置の例

高階の型位置の構文による受理と拒否、値と効果の位置の例を置く。
-/

namespace Benitoite.Release.Refinement.StandardHigherPositions
noncomputable section

example (P : Program) : Ty.LeQ P [] .empty OpenSubstitution.Δ OpenSubstitution.Ψ
   ((OpenSubstitution.source OpenSubstitution.inner).bind OpenSubstitution.θ)
   ((OpenSubstitution.source OpenSubstitution.outer).bind OpenSubstitution.θ) :=
 OpenSubstitution.all_open_derivation (A := .empty)
example : Eff.Covers OpenSubstitution.Δ OpenSubstitution.Ψ
   (Eff.bind OpenSubstitution.θ OpenSubstitution.outer) (Eff.bind OpenSubstitution.θ OpenSubstitution.inner) :=
 OpenSubstitution.all_open_covers
example (P : Program) (B : Builtins) (Ψ : StoreTy) (hlogic : P.logic = []) :
 HasTypeVQ P B Ψ Qempty [] [some (F I U)] [] (.var 0) (F R U) ∧
 ¬ HasTypeVQ P B Ψ Qempty [] [some (F R U)] [] (.var 0) (F I U) :=
 ⟨(callback_checked P B Ψ hlogic).2.2.1,(callback_checked P B Ψ hlogic).2.2.2⟩
example (P : Program) (B : Builtins) (Ψ : StoreTy) (hlogic : P.logic = []) :
 HasTypeVQ P B Ψ Qempty [] [some (F U R)] [] (.var 0) (F U I) ∧
 ¬ HasTypeVQ P B Ψ Qempty [] [some (F U I)] [] (.var 0) (F U R) :=
 ⟨(result_checked P B Ψ hlogic).2.2.1,(result_checked P B Ψ hlogic).2.2.2⟩
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
 HasTypeVQ P B Ψ Qempty [] [some (F U U)] [] (.var 0) (F U U (Eff.singleFail I)) ∧
 ¬ HasTypeVQ P B Ψ Qempty [] [some (F U U (Eff.singleFail I))] [] (.var 0) (F U U) :=
 ⟨(effect_checked P B Ψ).2.2.1,(effect_checked P B Ψ).2.2.2⟩
example (P : Program) (B : Builtins) (Ψ : StoreTy) (hlogic : P.logic = []) :
 HasTypeVQ P B Ψ Qempty [] [some (.list (F I R))] [] (.var 0) (.list (F R I)) ∧
 ¬ HasTypeVQ P B Ψ Qempty [] [some (.list (F R I))] [] (.var 0) (.list (F I R)) :=
 ⟨(list_checked P B Ψ hlogic).2.2.1,(list_checked P B Ψ hlogic).2.2.2⟩
example (B : Builtins) (Ψ : StoreTy) :
 HasTypeVQ StandardVariance.program B Ψ Qempty [] [some (.data "Option" [R])] [] (.var 0) (.data "Option" [I]) ∧
 ¬ HasTypeVQ StandardVariance.program B Ψ Qempty [] [some (.data "Option" [I])] [] (.var 0) (.data "Option" [R]) :=
 ⟨(option_checked B Ψ).2.2.1,(option_checked B Ψ).2.2.2⟩
example (B : Builtins) (Ψ : StoreTy) :
 HasTypeVQ consumerProgram B Ψ Qempty [] [some (.data "Consumer" [I])] [] (.var 0) (.data "Consumer" [R]) ∧
 ¬ HasTypeVQ consumerProgram B Ψ Qempty [] [some (.data "Consumer" [R])] [] (.var 0) (.data "Consumer" [I]) :=
 ⟨(consumer_checked B Ψ).2.2.1,(consumer_checked B Ψ).2.2.2⟩
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
 HasTypeVQ P B Ψ Qempty [] [some (.reference (F I U))] [] (.var 0) (.reference FunctionView) :=
 (reference_checked P B Ψ).2.2.1
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
 ¬ Eff.Covers [] [] (Eff.singleFail I) (Eff.singleFail R) := (fail_checked P B Ψ).2.1
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
 ¬ HasTypeVQ P B Ψ Qempty [] [some (F I U)] [] (.var 0) (.fn ["other"] [I] U Eff.empty) :=
 (names_arity_checked P B Ψ).2.2.2.2.1
example (P : Program) (B : Builtins) (Ψ : StoreTy) (hlogic : P.logic = []) :
 (∃ r e, HasTypeTelArgsQ P B Ψ Qempty [] [] [] [v2,v5] (depTel false) r e ∧
   Ty.ScopedLe P B [] [] [] r r25 ∧ Eff.Covers [] [] (Eff.singleFail r25) e) ∧
 (¬ HasTypeVQ P B Ψ Qempty [] [] [] (.const (.integer ⟨25,by decide⟩)) r52) ∧
 (¬ Eff.Covers [] [] (Eff.singleFail r52) (Eff.singleFail r25)) :=
 ⟨dep_apply P B Ψ,swapped_result_rejected P B Ψ hlogic,swapped_fail_rejected⟩
example (P : Program) :
 Ty.LeQ P [] .empty OpenSubstitution.Δ OpenSubstitution.Ψ
  (nSource.bind OpenSubstitution.θ) ((nonemptyType U).bind OpenSubstitution.θ) ∧
 ¬ Ty.LeQ P [] .empty nContext [] nSource (nonemptyType U) :=
 ⟨length_all_images (A := .empty) P,length_without_positive P⟩
-- 逆向きの拒否でも、両型を同じ実文脈で注釈として形成できる。
example (P : Program) (source t : Ty) (ht : t ∈ localTypes) :
 Ty.Annotation P [] [some source] t := local_annotations P source t ht
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
 (Ty.Annotation P [] [some (F U U (Eff.singleFail (F I U)))] (F U U (Eff.singleFail (F I U))) ∧
  Ty.Annotation P [] [some (F U U (Eff.singleFail (F I U)))] (F U U (Eff.singleFail FunctionView))) ∧
 (Ty.Annotation P [] [some (F U U (Eff.singleFail R))] (F U U (Eff.singleFail R)) ∧
  Ty.Annotation P [] [some (F U U (Eff.singleFail R))] (F U U (Eff.singleFail I))) ∧
 HasTypeVQ P B Ψ Qempty [] [some (F U U (Eff.singleFail (F I U)))] [] (.var 0) (F U U (Eff.singleFail FunctionView)) ∧
 ¬ HasTypeVQ P B Ψ Qempty [] [some (F U U (Eff.singleFail R))] [] (.var 0) (F U U (Eff.singleFail I)) :=
 ⟨⟨local_annotations P _ _ (by simp [localTypes]),local_annotations P _ _ (by simp [localTypes])⟩,
  ⟨local_annotations P _ _ (by simp [localTypes]),local_annotations P _ _ (by simp [localTypes])⟩,
  (fail_checked P B Ψ).2.2⟩

end
end Benitoite.Release.Refinement.StandardHigherPositions
