import Benitoite.Release.Refinement.AtDelta
import Benitoite.Release.Refinement.PublicNames

/-! # 純粋 δ と公開の核の At の同じ準備・応答 -/
namespace Benitoite.Release.Refinement
noncomputable section
namespace AtDelta
open Scope.Domain

/-- 型付きの閉じた三入力の形。δ の引数照合は、この場合に必ず成功する。 -/
theorem typed_inputs {P B Ψ bases pattern input}
    (hb : HasTypeVQ P B Ψ Qempty [] [] [] bases .pathBases)
    (hp : HasTypeVQ P B Ψ Qempty [] [] [] pattern (.base .string))
    (hi : HasTypeVQ P B Ψ Qempty [] [] [] input (.base .string)) :
    ∃ ρ p t, bases = .pathBases ρ ∧ pattern = .const (.string p) ∧ input = .const (.string t) := by
  obtain ⟨ρ,rfl⟩ := hb.canonical_pathBases rfl
  obtain ⟨p,rfl,_,htp⟩ := hp.canonical_scalar rfl
  obtain ⟨t,rfl,_,htt⟩ := hi.canonical_scalar rfl
  cases p <;> cases htp
  all_goals cases t <;> cases htt
  exact ⟨ρ,_,_,rfl,rfl,rfl⟩

/-- 同じ型付き入力の δ と専用の核は、成否・保持対象・診断の九欄が同じである。
核の Result の注釈は scoped、公開署名の注釈は opaque であり、payload を同一に保つ。 -/
theorem core_agrees {P B Ψ σ bases pattern input r k μ}
    (hk : B.valKind "Scope.PathIn" = some .path)
    (hc : B.valContent "Scope.PathIn" = none)
    (hb : HasTypeVQ P B Ψ Qempty [] [] [] bases .pathBases)
    (hp : HasTypeVQ P B Ψ Qempty [] [] [] pattern (.base .string))
    (hi : HasTypeVQ P B Ψ Qempty [] [] [] input (.base .string))
    (had : bases.Adequate σ) :
    ∃ c payload,
      delta "Scope.checkPathInAt" [] [] [r] [bases,pattern,input] =
        some (.val (.con c (ScopeDelta.checkTys r) [payload])) ∧
      Step P B σ (.run (.pure (PublicNames.checkPathInAt bases pattern input (.fixed r))) k μ) none
        (.run (.pure (.ret (.con c [.scoped "Scope.PathIn" .path (.fixed r),atErrorType] [payload]))) k μ) := by
  obtain ⟨ρ,p,t,rfl,rfl,rfl⟩ := typed_inputs hb hp hi
  have hpB : AtPrepare preparationTable Capture.empty .path "Scope.PathIn"
      (some (.pathBases ρ)) (.const (.string p)) (.const (.string t)) (.fixed r) =
      AtPrepare B Capture.empty .path "Scope.PathIn"
        (some (.pathBases ρ)) (.const (.string p)) (.const (.string t)) (.fixed r) :=
    AtPrepare.table_congr hk.symm hc.symm
  have hd : delta "Scope.checkPathInAt" [] [] [r]
      [.pathBases ρ,.const (.string p),.const (.string t)] =
      some (run (.fixed r) (.pathBases ρ) (.const (.string p)) (.const (.string t))) := by
    simp [delta,runArgs,runClosed_eq]
  rw [hd]
  unfold run
  rw [hpB]
  cases prep : AtPrepare B Capture.empty .path "Scope.PathIn"
      (some (.pathBases ρ)) (.const (.string p)) (.const (.string t)) (.fixed r) with
  | error detail =>
    refine ⟨"Result.Error",.atError detail,rfl,?_⟩
    exact Step.E_AtPrepareError (q := Closure.pure (PublicNames.checkPathInAt (.pathBases ρ)
      (.const (.string p)) (.const (.string t)) (.fixed r))) rfl prep
  | ok value =>
    rcases value with ⟨snapshot,pat,target,bound⟩
    have prepared : AtPrepared B Capture.empty .path "Scope.PathIn" (some (.pathBases ρ))
        (.const (.string p)) (.const (.string t)) (.fixed r) snapshot pat target bound := prep
    have eq : r = bound := RangeIx.fixed.inj prepared.fixed_index
    subst bound
    have current : ∀ s, snapshot = some s → s = σ := by
      intro s hs
      obtain ⟨b,hb,he⟩ := prepared.snapshot_source hs
      cases hb
      have same : ρ = s := by simpa only [closeVal,Val.pathBases.injEq] using he
      exact same ▸ had
    cases hat : checkAt snapshot .path pat target r with
    | ok target' =>
      refine ⟨"Result.Ok",.checkedAt r snapshot target' none,?_,?_⟩
      · simp only [hat]; rfl
      · simpa only [AtRequest,hc,ScopeDelta.resultShape,Closure.pure,Closure.capture,
          Capture.closeTy,substTyValues,atErrorType,Ty.bind_data,bindDataArgs,List.map_nil] using
        (Step.E_AtOk (P := P) (q := Closure.pure (PublicNames.checkPathInAt (.pathBases ρ)
          (.const (.string p)) (.const (.string t)) (.fixed r))) rfl prepared current hat)
    | error detail =>
      refine ⟨"Result.Error",.atError (AtError.fromCheck (.const (.string p))
        (.const (.string t)) snapshot pat target detail),?_,?_⟩
      · simp only [hat]; rfl
      · exact Step.E_AtError (q := Closure.pure (PublicNames.checkPathInAt (.pathBases ρ)
          (.const (.string p)) (.const (.string t)) (.fixed r))) rfl prepared current hat

end AtDelta
end
end Benitoite.Release.Refinement
