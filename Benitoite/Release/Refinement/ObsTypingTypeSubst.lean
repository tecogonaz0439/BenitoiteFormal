import Benitoite.Release.Refinement.TypeSubstFormation
import Benitoite.Release.Refinement.CoreScopeTypeSubst
import Benitoite.Release.Refinement.ModelConstraints
import Benitoite.Release.Refinement.ObsTypingConvert

/-! # 観測の像の型付けと型の代入

観測の像の型付け `ObsTyped` は、型の代入 `typeEnvAt` で保たれる。項は変わらないので、値の型付けと違い、代入の
源の範囲の条件（`TypeSubstCode`）を要らない。主張の列は、写した列に文脈の変数の主張を足した列へ移す。
-/

namespace Benitoite.Release.Refinement
variable {P : Program} {B : Builtins}

theorem Ty.NonObs.substAt {a : Ty} (h : a.NonObs) (c : Nat) (ts : List Ty) (es : List Eff) :
    (a.substAt c ts es).NonObs :=
  (Ty.nonObs_norm _).mpr (h.rawBind _)

/-- 型の代入の行き先の主張の列。 -/
noncomputable abbrev substClaims (c : Nat) (ts : List Ty) (es : List Eff) (Γ : Ctx) (vs : List VClaim) :
    List VClaim :=
  vs.map (VClaim.substTyAt c ts es) ++ Ctx.varClaimsFrom (typeEnvAt c ts es) 0 Γ

mutual
  theorem ObsTyped.substAt {Ψ : StoreTy} {C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) {C0 C1 ts es} (hC : C = C1 ++ C0)
      (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF) (hi : TypeSubstInput P B C0 C1 ts es) :
      ObsTyped P B C1 (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ t (a.substAt C1.length ts es) := by
    match h with
    | .O_Var hv ho =>
      subst hC
      exact .O_Var (by simp only [Ctx.bindTypes, List.getElem?_map, hv, Option.map_some]; rfl)
        (Ty.ordinary_bind ho _ (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary))
    | .O_Const (c := c) hv ht => subst hC; cases c <;> exact .O_Const hv ht
    | .O_Bytes hb => subst hC; exact .O_Bytes hb
    | .O_Con (cd := cd) (ts := us) hl hn hk hw hv ha =>
      have hh := ObsSlots.substAt hv hC hf hi
      subst hC
      have comm : (cd.args.map (Ty.subst us [])).map (Ty.substAt C1.length ts es) =
          cd.args.map (Ty.subst (us.map (Ty.substAt C1.length ts es)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => by
          simpa only [List.map_nil,Function.comp_def] using Ty.subst_substAt (hw a ha) us [] (by omega)
            ((hf.1.cons _ cd hl).2 a ha).1.2.1 C1.length ts es)
      rw [comm] at hh
      have ha' := ha.substAt hf hi
      dsimp only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] at ha' ⊢
      simp only [rawBindTys_eq_map,Ty.normTys_eq_map,List.map_map] at ha' ⊢
      exact .O_Con hl (by simpa using hn) (hk.substAt hi.typeKinds hi.rowKinds) hw hh ha'
    | .O_List hv hw hs hd =>
      have ih := ObsEach.substAt hv hC hf hi
      subst hC
      have ha := (Ty.Annotation.mk hw hs hd).substAt hf hi
      exact .O_List (by simpa only [Ty.substAt, substTypeAt, Ty.bind] using ih)
        ha.wf ha.sorted ha.declared
    | .O_Map (a := a) hks hvs hn hk ha hb =>
      have ihk := ObsEach.substAt hks hC hf hi
      have ihv := ObsEach.substAt hvs hC hf hi
      subst hC
      have ha' := ha.substAt hf hi
      have hb' := hb.substAt hf hi
      have hk' := hf.2.2.1.sat_subst C0 C1 a.norm _ ts es hk hi.typeWF hi.constraints hi.typeCount
      simp only [Ty.substAt_norm_source] at hk'
      have out := ObsTyped.O_Map ihk ihv hn
        (by simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using hk') ha' hb'
      simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] using out
    | .O_Set (a := a) hv hk ha =>
      have ih := ObsEach.substAt hv hC hf hi
      subst hC
      have ha' := ha.substAt hf hi
      have hk' := hf.2.2.1.sat_subst C0 C1 a.norm _ ts es hk hi.typeWF hi.constraints hi.typeCount
      simp only [Ty.substAt_norm_source] at hk'
      have out := ObsTyped.O_Set ih
        (by simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using hk') ha'
      simpa only [Ty.substAt,substTypeAt,Ty.bind,Ty.rawBind,Ty.norm] using out
    | .O_Checked hk hn hm hrwf htw => subst hC; exact .O_Checked hk hn hm hrwf htw
    | .O_CheckedRequest hk hn hv hg ht hm hrwf => subst hC; exact .O_CheckedRequest hk hn hv hg ht hm hrwf
    | .O_CheckedAt hw hrwf => subst hC; exact .O_CheckedAt hw hrwf
    | .O_AtError (detail := detail) hs =>
      subst hC
      simpa only [hs.errorType_eq, atErrorType, Ty.substAt, substTypeAt, Ty.bind,
        Ty.rawBind, Ty.norm, rawBindTys, Ty.normTys] using
        ObsTyped.O_AtError (B := B) (C := C1)
          (Γ := Γ.bindTypes (typeEnvAt C1.length ts es)) (Φ := Φ) (detail := detail) hs
    | .O_Normal hv => simpa only [Ty.substAt_norm_source] using ObsTyped.substAt hv hC hf hi
    | .O_Sub (vs := vs) hv hl hw hs hd hvs hsub =>
      have ih := ObsTyped.substAt hv hC hf hi
      have ihs := fun y (hy : y ∈ vs) => ObsTyped.substAt (hvs y hy) hC hf hi
      subst hC
      have ha := (Ty.Annotation.mk hw hs hd).substAt hf hi
      refine .O_Sub (vs := substClaims C1.length ts es Γ vs) ih
        (hl.substAt_scope _ _ _ hi.typeKinds.ordinary) ha.wf ha.sorted ha.declared (fun x hx => ?_)
        (hsub.substAt hi.typeKinds.ordinary)
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ihs y hy
      · exact Ctx.varClaimsFrom_justified x hx
    | .O_Refine (a := a) (t := t) (p := p) (vs := vs) hv has hs hw he hda hdp hvs hsub =>
      have ih := ObsTyped.substAt hv hC hf hi
      have ihs := fun y (hy : y ∈ vs) => ObsTyped.substAt (hvs y hy) hC hf hi
      subst hC
      have hm := Transport.types Γ Φ (typeEnvAt C1.length ts es) rfl
        (typeEnvAt_ordinary _ _ _ hi.typeKinds.ordinary)
      have ent : Entails P.logic (Ctx.scope P (Γ.bindTypes (typeEnvAt C1.length ts es)) (substClaims C1.length ts es Γ vs)).closedPart
          (Γ.bindTypes (typeEnvAt C1.length ts es)).sortTable ((Γ.bindTypes (typeEnvAt C1.length ts es)).facts ++ Φ)
          (p.open t) := by
        have h := hm.entails_closed he
        have hv : (typeEnvAt C1.length ts es).values = fun i => some (.var i) := rfl
        simp only [hv, predBind_id] at h
        exact h.mono_scopeLe (Ctx.scope_substAt_le vs)
      have out := ObsTyped.O_Normal (ObsTyped.O_Refine (vs := substClaims C1.length ts es Γ vs)
        ih (Ty.hasSort_bind has _)
        (hs.typeSubst hi) (by simpa only [Ctx.bindTypes,List.length_map] using hw) ent
        (hda.typeSubst hf hi) (hdp.typeSubst hf hi) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact ihs y hy
          · exact Ctx.varClaimsFrom_justified x hx)
        (hsub.substAt hi.typeKinds.ordinary))
      simpa only [Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm, typeEnvAt,
        upValues_id, predBind_id, Ty.norm_idem] using out
  termination_by structural h

  theorem ObsSlots.substAt {Ψ : StoreTy} {C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) {C0 C1 ts es} (hC : C = C1 ++ C0)
      (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF) (hi : TypeSubstInput P B C0 C1 ts es) :
      ObsSlots P B C1 (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ ss (as.map (Ty.substAt C1.length ts es)) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.substAt ht hC hf hi) (ObsSlots.substAt hs hC hf hi)
    | .consNone ho hs => exact .consNone (ho.substAt _ _ _) (ObsSlots.substAt hs hC hf hi)
  termination_by structural h

  theorem ObsEach.substAt {Ψ : StoreTy} {C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) {C0 C1 ts es} (hC : C = C1 ++ C0)
      (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF) (hi : TypeSubstInput P B C0 C1 ts es) :
      ObsEach P B C1 (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ ss (a.substAt C1.length ts es) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.substAt ht hC hf hi) (ObsEach.substAt hs hC hf hi)
    | .consNone ho hs => exact .consNone (ho.substAt _ _ _) (ObsEach.substAt hs hC hf hi)
  termination_by structural h
end

/-- 主張の列の前提を、型の代入の行き先へ移す。 -/
theorem claims_substAt {Ψ : StoreTy} {C0 C1 Γ Φ ts es} {vs : List VClaim}
    (hf : P.WellFormed ∧ P.WellTyped B ∧ B.CoreAssumptions P ∧ Ψ.WF) (hi : TypeSubstInput P B C0 C1 ts es)
    (hvs : ∀ x ∈ vs, ObsTyped P B (C1 ++ C0) Γ Φ x.t x.d) (hsub : VClaims.SubOk P Γ Φ vs) :
    (∀ x ∈ substClaims C1.length ts es Γ vs,
        ObsTyped P B C1 (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ x.t x.d) ∧
      VClaims.SubOk P (Γ.bindTypes (typeEnvAt C1.length ts es)) Φ (substClaims C1.length ts es Γ vs) := by
  refine ⟨fun x hx => ?_, hsub.substAt hi.typeKinds.ordinary⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hvs y hy).substAt rfl hf hi
  · exact Ctx.varClaimsFrom_justified x hx

end Benitoite.Release.Refinement
