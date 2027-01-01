import Benitoite.Release.Refinement.AnnotationNormalizeTypingMaps
import Benitoite.Release.Refinement.CoreScopeNarrow

/-! # 核の照会の範囲と注釈の正規化

注釈の正規化の判断が主張の列 `vs` を運ぶための補題を置く。行き先の列は、元の列の値と型付けの型を正規化した
`VClaim.normV` の列に、元の文脈の値の位置の主張（積める型のものだけ）を、型付けの型を正規化して足したものである。
主張の項と型は変えないので、範囲は `vs ++ Ctx.vclaimsFrom 0 Γ` のものと同じである。
-/

namespace Benitoite.Release.Refinement

/-- 主張の値と型付けの型の正規化（主張の項と型は変えない）。 -/
noncomputable def VClaim.normV (x : VClaim) : VClaim := ⟨x.v.mapRangesN RangeIx.rvar, x.t, x.d.norm, x.c⟩

/-- 主張の型付けの型の正規化。 -/
noncomputable def VClaim.normD (x : VClaim) : VClaim := ⟨x.v, x.t, x.d.norm, x.c⟩

theorem Ctx.scope_congr_claims {P : Program} {Γ : Ctx} {vs ws : List VClaim}
    (h : VClaim.claims vs = VClaim.claims ws) : Ctx.scope P Γ vs = Ctx.scope P Γ ws := by
  simp only [Ctx.scope, h]

theorem Ctx.scope_normal_eq {P : Program} {Γ Δ : Ctx} (vs : List VClaim) :
    Ctx.scope P Δ (vs.map VClaim.normV ++ (Ctx.vclaimsFrom 0 Γ).map VClaim.normD) =
      Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ) :=
  Ctx.scope_congr_claims (by simp [VClaim.claims, VClaim.normV, VClaim.normD, Function.comp_def])

/-- 主張の値の範囲の添字の正規化（`mapRangesN RangeIx.rvar`。主張の項と型は変えない）。 -/
noncomputable def VClaim.rangesV (x : VClaim) : VClaim := ⟨x.v.mapRangesN RangeIx.rvar, x.t, x.d, x.c⟩

theorem Ctx.scope_rangesV_eq {P : Program} {Γ : Ctx} (vs : List VClaim) :
    Ctx.scope P Γ (vs.map VClaim.rangesV) = Ctx.scope P Γ vs :=
  Ctx.scope_congr_claims (by simp [VClaim.claims, VClaim.rangesV, Function.comp_def])

theorem VClaim.rangesV_norm {vs : List VClaim} (hdc : ∀ x ∈ vs, x.d.norm = x.c.norm) :
    ∀ x ∈ vs.map VClaim.rangesV, x.d.norm = x.c.norm := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hdc y hy

/-- 主張の値の範囲の添字の正規化は、型付けの型・主張の型・範囲を変えないので、部分型の条件を保つ。 -/
theorem VClaims.SubOk.rangesV {P : Program} {Γ : Ctx} {Φ : List Pred} {vs : List VClaim}
    (h : VClaims.SubOk P Γ Φ vs) : VClaims.SubOk P Γ Φ (vs.map VClaim.rangesV) :=
  VClaims.SubOk.map (fun x rest hl => by rw [Ctx.scope_rangesV_eq]; exact hl) h

theorem VClaim.rangesV_toTerm {vs : List VClaim} (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    ∀ x ∈ vs.map VClaim.rangesV, x.v.toTerm? = some x.t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [VClaim.rangesV, Val.toTerm?_mapRangesN, htv y hy]

namespace AnnotationNormalizeTyping

theorem NormalMap.le_scope {P : Program} {Γ Δ Φ a b} (h : NormalMap Γ Δ) {vs : List VClaim}
    (ha : Ty.LeQ P [] (Ctx.scope P Γ vs) Γ Φ a b) :
    Ty.LeQ P [] (Ctx.scope P Δ (vs.map VClaim.normV ++ (Ctx.vclaimsFrom 0 Γ).map VClaim.normD)) Δ Φ
      a.norm b.norm := by
  rw [Ctx.scope_normal_eq]
  have hx := ha.rawBind (renEnv id) (h.transport Φ) (B := Ctx.scope P Δ (vs ++ Ctx.vclaimsFrom 0 Γ))
    (by rw [ResultScope.rawBind_renEnv_id]; exact Ctx.scope_closed_le vs)
  simpa only [Ty.rawBind_id] using hx.norm

theorem NormalMap.entails_scope {P : Program} {Γ Δ Φ p} (h : NormalMap Γ Δ) {vs : List VClaim}
    (he : Entails [] (Ctx.scope P Γ vs).closedPart Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails [] (Ctx.scope P Δ (vs.map VClaim.normV ++ (Ctx.vclaimsFrom 0 Γ).map VClaim.normD)).closedPart
      Δ.sortTable (Δ.facts ++ Φ) p := by
  rw [Ctx.scope_normal_eq]
  simpa only [h.eq.facts] using (he.refine h.eq.sortMap.sortTable).mono_scopeLe (Ctx.scope_closed_le (Δ := Δ) vs)

/-- 主張の列の部分型を、注釈の正規化の下へ移す。型付けの型は正規化し、主張の型は `Ty.LeQ.convert` で戻す。 -/
theorem VClaims.SubOk.normal {P : Program} {Γ Δ : Ctx} {Φ : List Pred} (hm : NormalMap Γ Δ) :
    ∀ {vs : List VClaim}, VClaims.SubOk P Γ Φ vs →
      VClaims.SubOk P Δ Φ (vs.map VClaim.normV ++ (Ctx.vclaimsFrom 0 Γ).map VClaim.normD)
  | [], _ => by
    show VClaims.SubOk P Δ Φ ((Ctx.vclaimsFrom 0 Γ).map VClaim.normD)
    refine VClaims.SubOk.of_norm fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, a, rfl, _, _⟩ := Ctx.mem_vclaimsFrom hy
    simp only [VClaim.normD, Ty.norm_idem]
  | _ :: _, .cons hl hr =>
    .cons ((hm.le_scope hl).trans (.convert (Ty.norm_idem _))) (VClaims.SubOk.normal hm hr)

theorem NormalMap.vclaims_justified {P B Ψ Q C Γ Δ Φ} (hm : NormalMap Γ Δ) {vs : List VClaim}
    (hvs : ∀ x ∈ vs, HasTypeVQ P B Ψ Q C Δ Φ (x.v.mapRangesN RangeIx.rvar) x.d.norm)
    (hdc : VClaims.SubOk P Γ Φ vs) (htv : ∀ x ∈ vs, x.v.toTerm? = some x.t) :
    VClaims.Justified P B Ψ Q C Δ Φ (vs.map VClaim.normV ++ (Ctx.vclaimsFrom 0 Γ).map VClaim.normD) := by
  refine ⟨?_, VClaims.SubOk.normal hm hdc, ?_⟩ <;> intro x hx <;> rcases List.mem_append.mp hx with hx | hx <;>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  · exact hvs y hy
  · obtain ⟨i, a, rfl, hi, hc⟩ := Ctx.mem_vclaimsFrom hy
    simp only [Ty.claimable, Bool.and_eq_true] at hc
    obtain ⟨b, hb, he⟩ := hm.eq.lookup hi
    simp only [VClaim.normD, Nat.zero_add]
    rw [he]
    exact .V_Normal (.V_Var hb ((Ty.ordinary_norm _).mp (he ▸ (Ty.ordinary_norm _).mpr (Ty.ordinary_of_closedObs hc.1))))
  · simp only [VClaim.normV, Val.toTerm?_mapRangesN, htv y hy]
  · obtain ⟨i, a, rfl, _, _⟩ := Ctx.mem_vclaimsFrom hy
    rfl

end AnnotationNormalizeTyping

end Benitoite.Release.Refinement
