import Benitoite.Release.Refinement.ExternalCheck
import Benitoite.Release.Refinement.CanonicalValues
import Benitoite.Release.Refinement.ProgramWellFormed
import Benitoite.Release.Refinement.RangeScopeAlgebra
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.TelTyping

/-! # 許容された外部署名の具体化と、実応答の範囲閉性

外部の三条件は変更せず、宣言の構造と許容時の署名の範囲閉性から導く。
-/
namespace Benitoite.Release.Refinement
noncomputable section

mutual
  theorem ExternalCarrier.rangesScoped {P B Ψ v a} (h : ExternalCarrier P B Ψ v a)
      (hP : P.WellFormed) (ha : a.RangesScoped 0) : v.RangesScoped 0 := by
    match h with
    | .scalar hv =>
      obtain ⟨c,rfl,_,_⟩ := hv.canonical_scalar rfl
      trivial
    | .bytes hv =>
      obtain ⟨bs,rfl⟩ := hv.canonical_bytes rfl
      trivial
    | .handle hv =>
      obtain ⟨handle,us,rfl⟩ := hv.canonical_external rfl
      obtain ⟨td,lookup,_,_,count,_,_⟩ := hv.inv_externalHandle rfl
      have hu : us = [] := List.eq_nil_of_length_eq_zero
        (count.trans (hP.external.type_lookup lookup).2)
      subst us
      intro t ht
      cases ht
    | .list hv _ => exact hv.rangesScoped hP ha
    | .map hk hv _ _ _ _ => exact ⟨hk.rangesScoped hP ha.1,hv.rangesScoped hP ha.2⟩
    | .set hv _ _ => exact hv.rangesScoped hP ha
    | .data (cd := cd) (ts := ts) found _ _ _ fields _ =>
      have hts : ∀ t ∈ ts, t.RangesScoped 0 := rangesScopedTypes_iff.mp ha
      refine ⟨hts,fields.rangesScoped hP ?_⟩
      intro t ht
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ht
      exact Ty.bind_typeEnvAt_rangesScoped 0 ts [] a ((hP.cons _ cd found).2 a hm).1.2.2
        hts (by intro e he; cases he)
    | .refined hv _ => exact hv.rangesScoped hP ha
  theorem ExternalCarrierEach.rangesScoped {P B Ψ vs a} (h : ExternalCarrierEach P B Ψ vs a)
      (hP : P.WellFormed) (ha : a.RangesScoped 0) : Val.RangesScopedList 0 vs := by
    cases h with
    | nil => trivial
    | cons hv ht => exact ⟨hv.rangesScoped hP ha,ht.rangesScoped hP ha⟩
  theorem ExternalCarrierFields.rangesScoped {P B Ψ vs as} (h : ExternalCarrierFields P B Ψ vs as)
      (hP : P.WellFormed) (ha : ∀ a ∈ as, a.RangesScoped 0) : Val.RangesScopedList 0 vs := by
    cases h with
    | nil => trivial
    | cons hv ht =>
      exact ⟨hv.rangesScoped hP (ha _ List.mem_cons_self),
        ht.rangesScoped hP (fun a hm => ha a (List.mem_cons_of_mem _ hm))⟩
end

/-- 型注釈内部の値代入なので、実引数の値に追加の範囲条件は要らない。 -/
theorem HasTypeTelArgsQ.rangesScoped_result {P B Ψ Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e) (ht : t.RangesScoped 0) :
    a.RangesScoped 0 ∧ Eff.RangesScoped 0 e := by
  match h with
  | .done _ => exact ht
  | .param (rest := rest) (v := v) _ _ h =>
    apply h.rangesScoped_result
    exact Tel.norm_rangesScoped _
      ((Tel.rawBindValues_rangesScoped_iff 0 rest (Tel.argumentsEnv v).values).mpr ht.2)

theorem ExternalArgs.result_rangesScoped {P B Ψ d ts vs a e}
    (h : ExternalArgs P B Ψ d ts vs a e) (hd : d.WF P) :
    a.RangesScoped 0 ∧ Eff.RangesScoped 0 e := by
  have hn := h.admissible.types_nil hd
  subst ts
  apply h.arguments.rangesScoped_result
  exact Tel.bind_typeEnvAt_rangesScoped 0 [] [] d.parameters h.admissible.signatureRanges
    (by intro a ha; cases ha) (by intro e he; cases he)

theorem Outcome.Carrier.rangesClosed {P B Ψ out a} (h : Outcome.Carrier P B Ψ out a)
    (hP : P.WellFormed) (ha : a.RangesScoped 0) : out.RangesClosed := by
  cases out with
  | val v => exact h.1.rangesScoped hP ha
  | err _ | exit _ => trivial

/-- 外部正常応答の閉性は既存の三条件から従い、新しい信頼条件ではない。 -/
theorem Builtins.ExternalAssumptions.rangesClosed {P B Ψ f d ts vs a e out obs}
    (h : Builtins.ExternalAssumptions P B) (hP : P.WellFormed)
    (hd : P.externalFunction f = some d) (ha : ExternalArgs P B Ψ d ts vs a e)
    (hr : B.externalResponse f ts vs out obs) : out.RangesClosed := by
  have result := h.external_typed Ψ f d ts vs a e out obs hP.external hd ha hr
  exact result.1.rangesClosed hP (ha.result_rangesScoped (hP.external.function_lookup hd)).1

theorem Builtins.ExternalAssumptions.normalRange {P B Ψ f d ts vs a e out obs}
    (h : Builtins.ExternalAssumptions P B) (hP : P.WellFormed)
    (hd : P.externalFunction f = some d) (ha : ExternalArgs P B Ψ d ts vs a e)
    (hr : B.externalResponse f ts vs out obs) : out.RangesClosed :=
  h.rangesClosed hP hd ha hr

/-- 受信時の検査は値をそのまま認めるかエラーに替えるので、閉性を保存する。 -/
theorem externalCheckedOutcome_rangesClosed {P a out} (h : out.RangesClosed) :
    (externalCheckedOutcome P a out).RangesClosed := by
  cases out with
  | val v =>
    by_cases hc : externalCheck P v a = true
    · simpa only [externalCheckedOutcome,hc,↓reduceIte] using h
    · simp [externalCheckedOutcome,hc,Outcome.RangesClosed]
  | err _ | exit _ => trivial

end
end Benitoite.Release.Refinement
