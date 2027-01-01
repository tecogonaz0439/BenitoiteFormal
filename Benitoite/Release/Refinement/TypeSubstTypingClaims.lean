import Benitoite.Release.Refinement.TypeSubstTypingMotives

/-! # 型の代入と型付け: 主張の列

構成子 `V_Sub`・`V_Refine`・`C_Sub` の主張の列を、型の代入の行き先へ移す。行き先の列は、写した列に文脈の変数の
主張を足した列（`Ctx.scope_substAt_le` の列）である。主張の値の型付けは、帰納法の仮定で写す。
-/

namespace Benitoite.Release.Refinement.S02Internal
variable {P : Program} {B : Builtins}

/-- 型の代入の行き先の主張の列。 -/
noncomputable abbrev substClaims (c : Nat) (ts : List Ty) (es : List Eff) (Γ : Ctx) (vs : List VClaim) :
    List VClaim :=
  vs.map (VClaim.substTyAt c ts es) ++ Ctx.varClaimsFrom (typeEnvAt c ts es) 0 Γ

/-- 主張の値に帰納法の仮定を当てる条件。行の像が空なら成り立つ。行の像が空でない場合は未解決である。 -/
theorem claims_code {es : List Eff} {src : Nat → Nat → Nat → Nat → Prop} {vs : List VClaim}
    (hc : TypeSubstCode es src) :
    ∀ x ∈ vs, TypeSubstCode es (fun nr nt ne nv => x.v.SourceScoped nr nt ne nv) := by
  rcases hc with hes | _
  · exact fun _ _ => Or.inl hes
  · exact TypeSubstCode.claims_open

/-- 主張の列の三つの前提を、型の代入の行き先へ移す。 -/
theorem claims_substAt {Ψ Q Q' C0 C1 Γ Φ ts es} {vs : List VClaim}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF) (hi : TypeSubstInput P B C0 C1 ts es)
    (hq : RowTransport Q Q' es)
    (hcs : ∀ x ∈ vs, TypeSubstCode es (fun nr nt ne nv => x.v.SourceScoped nr nt ne nv))
    (ihs : ∀ x ∈ vs, VGoal P B Ψ Q (C1 ++ C0) Γ Φ x.v x.d)
    (hsub : VClaims.SubOk P Γ Φ vs) (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    (∀ x ∈ substClaims C1.length ts es Γ vs,
        HasTypeVQ P B Ψ Q' C1 (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ x.v x.d) ∧
      VClaims.SubOk P (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ (substClaims C1.length ts es Γ vs) ∧
      (∀ x ∈ substClaims C1.length ts es Γ vs, x.v.toTerm? = some x.t) := by
  refine ⟨fun x hx => ?_, hsub.substAt hi.typeKinds.ordinary, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ihs y hy rfl hf hi (hcs y hy) hq
    · exact Ctx.varClaimsFrom_justified x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact VClaim.substTyAt_toTerm htv x hx
    · exact Ctx.varClaimsFrom_toTerm x hx

end Benitoite.Release.Refinement.S02Internal
