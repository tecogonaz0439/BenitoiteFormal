import Benitoite.Release.Refinement.CoreScopeNormal

/-! # 観測の像の型付けと文脈の注釈の正規化

文脈の型を正規化した文脈 `NormalMap Γ Δ` の下で、観測の像の型付け `ObsTyped` は、型を正規化して保たれる。
項は変わらない。
-/

namespace Benitoite.Release.Refinement
namespace AnnotationNormalizeTyping

mutual
  theorem ObsTyped.normal {P B C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) {Δ} (hm : NormalMap Γ Δ) :
      ObsTyped P B C Δ Φ t a.norm := by
    match h with
    | .O_Var hi ho =>
      obtain ⟨b,hb,he⟩ := hm.eq.lookup hi
      rw [he]
      exact .O_Normal (.O_Var hb ((Ty.ordinary_norm _).mp (he ▸ (Ty.ordinary_norm _).mpr ho)))
    | .O_Const hc ht => exact (ObsTyped.O_Const hc ht).O_Normal
    | .O_Bytes hb => exact .O_Bytes hb
    | .O_Con (cd := cd) (ts := ts) hc hn hk hf hv ha =>
      have hx := ObsSlots.normal hv hm
      have he : (cd.args.map (Ty.subst ts [])).map Ty.norm = cd.args.map (Ty.subst (ts.map Ty.norm) []) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have he := (Ty.subst_norm_images_all a ts []).symm
        simpa only [Function.comp_def,List.map_nil,Ty.subst,Ty.substAt,substTypeAt,Ty.bind,Ty.norm_idem] using he
      rw [he] at hx
      simp only [Ty.norm,Ty.normTys_eq_map]
      exact .O_Con hc (by simpa only [List.length_map,Ty.normTys_eq_map] using hn)
        (by simpa only [Ty.normTys_eq_map] using hk.norm) hf hx
        (by simpa only [Ty.norm,Ty.normTys_eq_map] using hm.annotation (B := B) ha)
    | .O_List hv hf hs hd =>
      exact .O_List (ObsEach.normal hv hm) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared
    | .O_Map hk hv hn hs ha hb =>
      exact .O_Map (ObsEach.normal hk hm) (ObsEach.normal hv hm) hn (by simpa only [Ty.norm_idem] using hs)
        (hm.annotation (B := B) ha) (hm.annotation (B := B) hb)
    | .O_Set hv hs ha =>
      exact .O_Set (ObsEach.normal hv hm) (by simpa only [Ty.norm_idem] using hs) (hm.annotation (B := B) ha)
    | .O_Checked hk hc hr hrwf htw => exact .O_Checked hk hc hr hrwf htw
    | .O_CheckedRequest hk hc ht hg hr hm' hrwf => exact .O_CheckedRequest hk hc ht hg hr hm' hrwf
    | .O_CheckedAt ht hrwf => exact .O_CheckedAt ht hrwf
    | .O_AtError (detail := d) hs =>
      simpa only [hs.errorType_eq,atErrorType,Ty.norm,Ty.normTys] using
        ObsTyped.O_AtError (B := B) (C := C) (Γ := Δ) (Φ := Φ) (detail := d) hs
    | .O_Normal hv => simpa only [Ty.norm_idem] using ObsTyped.normal hv hm
    | .O_Sub hv hl hf hs hd hvs hdc =>
      obtain ⟨j1, j2⟩ := hm.vclaims_justified
        (fun x hx => ObsTyped.normal (hvs x hx) hm) hdc
      exact .O_Sub (ObsTyped.normal hv hm) (hm.le_scope hl) (hm.annotation (B := B) ⟨hf,hs,hd⟩).wf
        (hm.annotation (B := B) ⟨hf,hs,hd⟩).sorted (hm.annotation (B := B) ⟨hf,hs,hd⟩).declared j1 j2
    | .O_Refine hv hs hp hf he hd hpd hvs hdc =>
      obtain ⟨j1, j2⟩ := hm.vclaims_justified
        (fun x hx => ObsTyped.normal (hvs x hx) hm) hdc
      have hx := ObsTyped.O_Refine (ObsTyped.normal hv hm) ((Ty.hasSort_norm _ _).mpr hs)
        (Pred.Sorted.sortMap hm.eq.sortMap hp (fun _ h => (Ty.hasSort_norm _ _).mpr h)
          (fun h => (Ty.ordinary_norm _).mpr h))
        (by simpa only [hm.eq.length] using hf)
        (hm.entails_scope he)
        (hd.context (hm.eq.declaration (B := B))).norm
        (by simpa only [Ty.substV,Ty.bind,SubstEnv.valuesOnly,←Ty.rawSubstV_eq_rawBind,Ty.rawSubstV_id,upValues_id,predBind_id] using hpd.bind_values (hm.eq.declaration (B := B)))
        j1 j2
      simpa only [Ty.norm,Ty.norm_idem] using hx.O_Normal
  termination_by structural h

  theorem ObsSlots.normal {P B C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) {Δ} (hm : NormalMap Γ Δ) :
      ObsSlots P B C Δ Φ ss (as.map Ty.norm) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.normal ht hm) (ObsSlots.normal hs hm)
    | .consNone ho hs => exact .consNone ((Ty.nonObs_norm _).mpr ho) (ObsSlots.normal hs hm)
  termination_by structural h

  theorem ObsEach.normal {P B C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) {Δ} (hm : NormalMap Γ Δ) :
      ObsEach P B C Δ Φ ss a.norm := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.normal ht hm) (ObsEach.normal hs hm)
    | .consNone ho hs => exact .consNone ((Ty.nonObs_norm _).mpr ho) (ObsEach.normal hs hm)
  termination_by structural h
end

end AnnotationNormalizeTyping
end Benitoite.Release.Refinement
