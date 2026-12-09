import Benitoite.Release.Refinement.Surface.OpenSurfaceHandlers
import Benitoite.Release.Refinement.Surface.ClauseRangeContext
import Benitoite.Release.Refinement.Surface.ClauseNormalTransport
import Benitoite.Release.Refinement.RangeSourceProperties

/-! # 表層の節から核の全範囲具体化を構成する -/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

private theorem fit_append {us vs ks ls} (hu : RangesFit us ks) (hv : RangesFit vs ls) :
    RangesFit (us ++ vs) (ks ++ ls) := by
  refine ⟨by simp only [List.length_append, hu.1, hv.1], ?_, ?_⟩
  · intro i r k hi hk
    by_cases hil : i < us.length
    · rw [List.getElem?_append_left hil] at hi
      rw [List.getElem?_append_left (hu.1 ▸ hil)] at hk
      exact hu.2.1 i r k hi hk
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by have hlen := hu.1; omega)] at hk
      rw [← hu.1] at hk
      exact hv.2.1 _ _ _ hi hk
  · intro r hr
    rcases List.mem_append.mp hr with hi | hi
    · exact hu.2.2 r hi
    · exact hv.2.2 r hi

private theorem signature_ranges {ns ps r e nr} (hn : NamesWF ns ps)
    (hs : (signatureTel ns ps r e).RangesScoped nr) :
    (∀ a ∈ ps, a.RangesScoped nr) ∧ r.RangesScoped nr := by
  induction ns generalizing ps with
  | nil => cases ps <;> simp_all [NamesWF, signatureTel, Tel.RangesScoped]
  | cons n ns ih =>
    cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hh := ih (ps := ps) ⟨by have h := hn.1; simp only [List.length_cons] at h; omega, hn.2.of_cons⟩ hs.2
      exact ⟨by intro b hb; rcases List.mem_cons.mp hb with he | hm; exact he ▸ hs.1; exact hh.1 b hm, hh.2⟩

private theorem instantiated_signature_wf {od : OpDecl} {us : List RangeExpr}
    (hw : od.tel.WF od.rkinds.length od.tparams.length 0)
    (hu : RangesFit us od.rkinds) (hne : us ≠ []) :
    (od.instTel us).WF 0 od.tparams.length 0 := by
  have hh := Tel.rawMapRanges_norm_wf od.tel hw
    (ρ := rangeAt 0 us) (m := 0) (fun ix hi => by
      simpa only [mapIx_rangeAt] using RangeIx.wf_inst hi hu.1 hu.2.2)
  cases us with
  | nil => exact False.elim (hne rfl)
  | cons u us => exact hh

private theorem context_normal (rs : List RangeExpr) (hne : rs ≠ []) (Γ : Ctx) :
    ∀ (i : Nat) (a : Ty), (rangeCtx rs Γ)[i]? = some (some a) → a.norm = a := by
  cases rs with
  | nil => exact False.elim (hne rfl)
  | cons r rs =>
    intro i a ha
    simp only [rangeCtx, Ctx.mapRanges, List.getElem?_map] at ha
    obtain ⟨oa, _, he⟩ := Option.map_eq_some_iff.mp ha
    cases oa with
    | none => cases he
    | some a => cases he; exact Ty.norm_idem _

private theorem outer_shape {Γ : Ctx} {nr nt nv} (rs : List RangeExpr)
    (hΓ : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.WF nr nt nv) :
    ∀ (i : Nat) (a : Ty), (rangeCtx rs Γ)[i]? = some (some a) →
      a.Ordinary ∨ (∃ b t e, a = .cont b t e) ∨ a.norm = a := by
  cases rs with
  | nil =>
    intro i a ha
    have hw := hΓ i a ha
    cases a with
    | cont b t e => exact Or.inr (Or.inl ⟨b,t,e,rfl⟩)
    | refined b q => exact Or.inl hw.2.2
    | _ => exact Or.inl (by intro b t e he; cases he)
  | cons r rs => intro i a ha; exact Or.inr (Or.inr (context_normal _ (by simp) _ i a ha))

private theorem clauses_ranges_instR (rs : List RangeExpr) (o : OpRef) (n k nr : Nat) (m : Comp) (cs : List Clause) :
    Clause.instRList rs (.mk o n k m nr :: cs) =
      .mk o n k (match rs with | [] => m | _ => m.mapRangesN (liftRanges nr (rangeAt 0 rs))) nr ::
        Clause.instRList rs cs := by cases rs <;> rfl

/-- 有限な表層導出についての帰納仮定から、内側の全具体化を供給する。 -/
theorem clause_ranges_desugar {D : Declarations} {P B ks op Q Δ C Γ Φ R eb o od nr n ntys body cs t e δ ndicts}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hd : D.ops o = some od) (hl : od.rkinds.length = nr + 1)
    (hn : NamesWF od.names od.params) (hc : ndicts + n = od.params.length) (hk : ntys = od.tparams.length)
    (hsc : od.tel.RangesScoped od.rkinds.length) (hw : od.tel.WF od.rkinds.length od.tparams.length 0)
    (hΓwf : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.WF ks.length C.length Γ.length)
    (hΓ : ∀ a ∈ Γ, ∀ t, a = some t → t.RangesScoped ks.length)
    (ht : Ty.AnnotationR D.core ks C Γ t ∧ t.RangesScoped ks.length)
    (he : RowAnnotations D.core ks C Γ [e] ∧ e.RangesScoped ks.length)
    (hr : ∀ r, R = some r → Ty.AnnotationR D.core ks C Γ r ∧ r.RangesScoped ks.length)
    (hb : ∀ τ : Instance (od.rkinds ++ ks),
      BlockCore P B op Q [] ((od.sigR []).tparams ++ C)
        ((od.sigR []).context (Γ.mapRanges (fun i => .rvar (shiftIndex (nr + 1) 0 i)))
          (t.shiftR (nr + 1) 0) (Eff.shiftR (nr + 1) 0 e))
        (liftMany (od.params.length + 1) Φ)
        (R.map (fun r => (shiftTypes od.tparams.length 0 (r.shiftR (nr + 1) 0)).shiftV (od.params.length + 1) 0))
        .other body ((shiftTypes od.tparams.length 0 (t.shiftR (nr + 1) 0)).shiftV (od.params.length + 1) 0)
        δ τ.val)
    (hcov : ClauseCoverage.Covers (nr + 1)
      ((shiftRowsTypes od.tparams.length 0 (Eff.shiftR (nr + 1) 0 e)).shiftV (od.params.length + 1) 0) δ)
    (hrest : ClausesCore P B op Q Δ C Γ Φ R eb cs t e σ.val) :
    ClausesCore P B op Q Δ C Γ Φ R eb
      (.cons (.user o) n ntys body cs ndicts (nr + 1)) t e σ.val := by
  have hdp : P.ops o = some od := by simpa only [hR.ops] using hd
  unfold ClausesCore
  rw [desugarClauses, clauses_ranges_instR]
  apply HasTypeClausesQ.consRanges hdp hl hn hc hk
  · intro us hu
    exact od.sigR_wf us hn (instantiated_signature_wf hw hu (by intro h; have he := hu.1; simp only [h, List.length_nil, hl] at he; omega))
  · intro us hu
    have hlen : us.length = nr + 1 := hu.1.trans hl
    have hune : us ≠ [] := by intro h; simp only [h, List.length_nil] at hlen; omega
    have hsumne : us ++ σ.val ≠ [] := by simp [hune]
    have hsigw := od.sigR_wf us hn (instantiated_signature_wf hw hu hune)
    have hsr := signature_ranges hn hsc
    have ht0 := annotation (B := B) (annotation_sameTypes ht.1 hR.types) σ
    have hctx := clause_context_outer_inner od Γ t e us σ.val hune
      (by simpa only [hu.1] using hsr.1) (by simpa only [hu.1] using hsr.2)
      (by simpa only [σ.property.1] using hΓ)
      (by simpa only [σ.property.1] using ht.2)
      (by simpa only [σ.property.1] using he.2)
    have hh := hb ⟨us ++ σ.val, fit_append hu σ.property⟩
    have hh := HasTypeCQ.C_Eff (ε' := rangeEff (us ++ σ.val)
      ((shiftRowsTypes od.tparams.length 0 (Eff.shiftR (nr + 1) 0 e)).shiftV (od.params.length + 1) 0)) hh (by
      have hc := ClauseCoverage.instR (Γ := []) (Φ := []) hcov (us ++ σ.val) (by simp only [List.length_append]; omega)
      cases us with
      | nil => exact False.elim (hune rfl)
      | cons u us => exact hc)
    simp only [rangeTy_shiftV, rangeTy_shiftTypes, rangeEff_shiftV,
      rangeEff_shiftTypes, rangeLocal_nil, Option.map_map, Function.comp_def] at hh
    rw [← hideBuilders_empty] at hh
    have hh' := NormalContext.comp hh hA (by intro l a ha; cases ha)
      (by simpa only [hlen] using hctx)
      (context_normal _ hsumne _) (clause_shape_of_context hsigw (outer_shape σ.val hΓwf) _ _)
    have hbody : (match σ.val with
        | [] => desugarBlock op .other body
        | _ => (desugarBlock op .other body).mapRangesN (liftRanges (nr+1) (rangeAt 0 σ.val))).instR us =
        (desugarBlock op .other body).instR (us ++ σ.val) := by
      cases hv : σ.val with
      | nil => simp only [List.append_nil]
      | cons r rs => simpa only [hv, hlen] using Comp.instR_clause_outer_inner (desugarBlock op .other body) us σ.val hune
    rw [hbody]
    let sg := od.sigR us
    let Rt := R.map (rangeTy σ.val)
    have hret : ClauseNormalTransport.ReturnEq P C (rangeCtx σ.val Γ) (Rt.map Ty.norm) Rt := by
      constructor
      · simp only [Option.map_map, Function.comp_def, Ty.norm_idem]
      · intro a ha
        obtain ⟨r, hrr, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact annotation (B := B) (annotation_sameTypes (hr r hrr).1 hR.types) σ
    have hret' := hret.poly sg.tparams sg.params (some ((sg.continuation (rangeTy σ.val t) (rangeEff σ.val e)).shiftV 1 0))
    have hfinal := ClauseNormalTransport.comp_result
      (S := Rt.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0))
      (f := (shiftRowsTypes sg.tparams.length 0 (rangeEff σ.val e)).shiftV (sg.params.length+1) 0)
      hh' ?_ ?_ ?_ ?_
      (ClauseNormalTransport.annotation_clause ht0 sg (rangeTy σ.val t) (rangeEff σ.val e))
    · simpa only [sg, Rt, OpDecl.sigR_tparams, TypeCtx.values, List.length_map, OpDecl.sigR_params_length,
        Option.map_map, Function.comp_def] using hfinal
    · exact fun l b t e R h => by cases h
    · have hRn : R.map (fun x => (shiftTypes od.tparams.length 0
          (rangeTy (us ++ σ.val) (x.shiftR (nr+1) 0))).shiftV (od.params.length+1) 0) =
          R.map (fun x => (shiftTypes od.tparams.length 0 (rangeTy σ.val x).norm).shiftV (od.params.length+1) 0) := by
        cases h0 : R with
        | none => rfl
        | some r =>
          simp only [Option.map_some]
          rw [← hlen, rangeTy_shiftR_outer r us σ.val hune (by simpa only [σ.property.1] using (hr r h0).2)]
      rw [hRn]
      simpa only [sg, Rt, OpDecl.sigR_tparams, TypeCtx.values, List.length_map, OpDecl.sigR_params_length,
        OpSig.context, Ctx.extend, Option.map_map, Function.comp_def] using hret'
    · have htR := rangeTy_shiftR_outer t us σ.val hune (by simpa only [σ.property.1] using ht.2)
      simp only [← hlen, htR, sg, OpDecl.sigR_tparams, TypeCtx.values, List.length_map, OpDecl.sigR_params_length,
        Ty.norm_shiftV, Ty.norm_shiftTypes, Ty.norm_idem]
    · have heR := rangeEff_shiftR_outer e us σ.val hune (by simpa only [σ.property.1] using he.2)
      simp only [← hlen, heR, sg, OpDecl.sigR_tparams, TypeCtx.values, List.length_map, OpDecl.sigR_params_length,
        Eff.norm_shiftV, Eff.norm_shiftTypes, Eff.norm_idem]
  · exact hrest

end
end Benitoite.Release.Refinement.Surface.OpenSurface
