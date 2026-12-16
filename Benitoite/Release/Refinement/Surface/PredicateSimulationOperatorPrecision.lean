import Benitoite.Release.Refinement.Surface.PredicateSimulationFixedResponses
import Benitoite.Release.Refinement.Surface.PredicateSimulationConstantInputs
import Benitoite.Release.Refinement.StandardOperatorPrecisionResponse
import Benitoite.Release.Refinement.StandardEqualityPrecision
import Benitoite.Release.Refinement.StandardDivModPrecision

namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

/-- 精密な契約も同じ基本型の定数を受けるため、対応する実引数は一致する。 -/
theorem precision_inputs_equal {P B Ψ source rows ts es rs xs ys a e}
    (entry : StandardOperatorPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ys a e)
    (related : Values source rows xs ys) : xs = ys := by
  obtain ⟨_,_,_,_,left,right,lt,rt,hws,hl,hr,_,_,_,_,_,_,_⟩ := StandardOperatorPrecision.arguments entry typed
  have values : HasTypeVsQ P B Ψ Qempty [] [] [] ys
      (if entry.unary then [.base entry.input] else [.base entry.input,.base entry.input]) := by
    rw [hws]
    cases unary : entry.unary
    · exact .cons hl (.cons hr .nil)
    · exact .cons hl .nil
  apply constant_values_equal values _ related
  intro a ha
  cases unary : entry.unary <;> simp [unary] at ha <;> subst a <;> exact .base _

/-- 正常結果のcoreが基本型であることから、新しい内部名がないと分かる。 -/
theorem precision_reply_noMint {P B Ψ keys ts es rs values out a e}
    (entry : StandardOperatorPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs values a e)
    (reply : Outcome.Typed P B Ψ out a) : OutcomeAvoid keys out := by
  obtain ⟨_,_,_,_,_,_,lt,rt,_,_,_,_,_,_,_,_,_,ha⟩ := StandardOperatorPrecision.arguments entry typed
  cases out with
  | err _ | exit _ => trivial
  | val v =>
    have core : a.norm.core = .base entry.output := by
      rw [ha,StandardOperatorPrecision.Entry.result,Ty.refined_norm_core]
      rfl
    obtain ⟨c,rfl,_,_⟩ := reply.1.canonical_scalar core
    exact ValueAvoid.constant _ _

/-- スカラーの等号の精密な契約も同じ型の二つの定数を受けるため、対応する実引数は一致する。 -/
theorem equality_precision_inputs_equal {P B Ψ source rows ts es rs xs ys a e}
    (entry : StandardEqualityPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ys a e)
    (related : Values source rows xs ys) : xs = ys := by
  obtain ⟨_,_,_,_,left,right,lt,rt,hws,hl,hr,_,_,_,_,_,_,_⟩ := StandardEqualityPrecision.arguments entry typed
  have values : HasTypeVsQ P B Ψ Qempty [] [] [] ys [.base entry.kind.base,.base entry.kind.base] := by
    rw [hws]
    exact .cons hl (.cons hr .nil)
  apply constant_values_equal values _ related
  intro a ha
  simp at ha
  subst a
  exact .base _

/-- スカラーの等号の精密な結果のcoreは Boolean なので、新しい内部名がない。 -/
theorem equality_precision_reply_noMint {P B Ψ keys ts es rs values out a e}
    (entry : StandardEqualityPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs values a e)
    (reply : Outcome.Typed P B Ψ out a) : OutcomeAvoid keys out := by
  obtain ⟨_,_,_,_,_,_,lt,rt,_,_,_,_,_,_,_,_,_,ha⟩ := StandardEqualityPrecision.arguments entry typed
  cases out with
  | err _ | exit _ => trivial
  | val v =>
    have core : a.norm.core = .base .boolean := by
      rw [ha,StandardEqualityPrecision.Entry.result,Ty.refined_norm_core]
      rfl
    obtain ⟨c,rfl,_,_⟩ := reply.1.canonical_scalar core
    exact ValueAvoid.constant _ _

/-- 整数の商と余りの精密な契約も同じ型の二つの定数を受けるため、対応する実引数は一致する。 -/
theorem divMod_precision_inputs_equal {P B Ψ source rows ts es rs xs ys a e}
    (entry : StandardDivModPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs ys a e)
    (related : Values source rows xs ys) : xs = ys := by
  obtain ⟨_,_,_,_,left,right,lt,rt,hws,hl,hr,_,_,_,_,_,_,_,_⟩ :=
    StandardDivModPrecision.arguments entry typed
  have values : HasTypeVsQ P B Ψ Qempty [] [] [] ys [.base entry.base,.base entry.base] := by
    rw [hws]
    exact .cons hl (.cons hr .nil)
  apply constant_values_equal values _ related
  intro a ha
  simp at ha
  subst a
  exact .base _

/-- 整数の商と余りの精密な結果のcoreは基の整数型なので、新しい内部名がない。 -/
theorem divMod_precision_reply_noMint {P B Ψ keys ts es rs values out a e}
    (entry : StandardDivModPrecision.Entry)
    (typed : BuiltinArgs P B Ψ entry.name entry.signature ts es rs values a e)
    (reply : Outcome.Typed P B Ψ out a) : OutcomeAvoid keys out := by
  obtain ⟨_,_,_,_,_,_,lt,rt,_,_,_,_,_,_,_,_,_,ha⟩ :=
    StandardDivModPrecision.arguments entry typed
  cases out with
  | err _ | exit _ => trivial
  | val v =>
    have core : a.norm.core = .base entry.base := by
      rw [ha,StandardDivModPrecision.Entry.result,Ty.refined_norm_core]
      rfl
    obtain ⟨c,rfl,_,_⟩ := reply.1.canonical_scalar core
    exact ValueAvoid.constant _ _

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
