import Benitoite.Release.Refinement.TypeShiftExchange
import Benitoite.Release.Refinement.PatternTypeShift
import Benitoite.Release.Refinement.CoreScopeTypeShift
import Benitoite.Release.Refinement.ObsTypingConvert

/-! # 観測の像の型付けと型の番号のずらし

観測の像の型付け `ObsTyped` は、型の変数の番号のずらしで保たれる。項は変わらない。
-/

namespace Benitoite.Release.Refinement

theorem Ty.NonObs.shiftTypes {a : Ty} (h : a.NonObs) (k c : Nat) : (Refinement.shiftTypes k c a).NonObs := by
  cases a <;> simp only [Refinement.shiftTypes, Ty.NonObs] at h ⊢
  case refined a p => exact Ty.NonObs.shiftTypes (a := a) h k c

mutual
  theorem ObsTyped.shift_types {P B C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) {C' Δ k c}
      (hA : Builtins.TypeAssumptions P B)
      (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length=C.length+k)
      (hm : TypeCtxMap k c Γ Δ) :
      ObsTyped P B C' Δ Φ t (shiftTypes k c a) := by
    match h with
    | .O_Var hi ho => exact .O_Var (hm.lookup _ _ hi) ((Ty.ordinary_shiftTypes _ _ _).mpr ho)
    | .O_Const (c := con) hc ht =>
      have he : shiftTypes k c con.type=con.type := by cases con <;> rfl
      rw [he]; exact .O_Const hc ht
    | .O_Bytes hb => exact .O_Bytes hb
    | .O_Con (cd := cd) (ts := ts) hc hl hk hw hv ha =>
      have hh := ObsSlots.shift_types hv hA hC hn hm
      have he : (cd.args.map (Ty.subst ts [])).map (shiftTypes k c)=
          cd.args.map (Ty.subst (ts.map (shiftTypes k c)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => Ty.subst_shiftTypes (hw a ha) ts [] (by omega) k c)
      rw [he] at hh
      simpa only [shiftTypes,shiftTypesList_eq_map] using
        ObsTyped.O_Con hc (by simpa using hl) (hk.shiftTypes hC) hw hh
          (by simpa only [shiftTypes,shiftTypesList_eq_map] using (hm.annotation hn ha hC))
    | .O_List hv hw hs hd =>
      exact .O_List (ObsEach.shift_types hv hA hC hn hm)
        (by simpa only [hn,hm.length] using Ty.wf_shiftTypes hw k c) (Ty.sorted_shiftTypes hs hm) (hd.shiftTypes hm hC)
    | .O_Map hv hw hl hs ha hb =>
      exact .O_Map (ObsEach.shift_types hv hA hC hn hm) (ObsEach.shift_types hw hA hC hn hm) hl
        (hA.sat_shiftTypes_raw hC ha ((hm.annotation hn ha hC)) hs) ((hm.annotation hn ha hC)) ((hm.annotation hn hb hC))
    | .O_Set hv hs ha =>
      exact .O_Set (ObsEach.shift_types hv hA hC hn hm)
        (hA.sat_shiftTypes_raw hC ha ((hm.annotation hn ha hC)) hs) ((hm.annotation hn ha hC))
    | .O_Checked hk hc ht hrwf htw => exact .O_Checked hk hc ht hrwf htw
    | .O_CheckedRequest hk hc hv hg ht he hrwf => exact .O_CheckedRequest hk hc hv hg ht he hrwf
    | .O_CheckedAt hw hrwf => exact .O_CheckedAt hw hrwf
    | .O_AtError (detail := d) hs =>
      simpa only [hs.errorType_eq,atErrorType,shiftTypes,shiftTypesList] using
        ObsTyped.O_AtError (C := C') (Γ := Δ) (Φ := Φ) (detail := d) hs
    | .O_Normal hv =>
      simpa only [Ty.norm_shiftTypes] using (ObsTyped.shift_types hv hA hC hn hm).O_Normal
    | .O_Sub (vs := vs) hv hl hw hs hd hvs hdc =>
      have hl' := hl.rawBind (.shiftTypes k c) hm.transport (Ctx.scope_shiftTypes_le (P := P) hm vs)
      simp only [Ty.rawBind_shiftTypes] at hl'
      exact .O_Sub (ObsTyped.shift_types hv hA hC hn hm) hl'
        (by simpa only [hn,hm.length] using Ty.wf_shiftTypes hw k c) (Ty.sorted_shiftTypes hs hm) (hd.shiftTypes hm hC)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact ObsTyped.shift_types (hvs y hy) hA hC hn hm)
        (hdc.shiftTypes hm)
    | .O_Refine hv hi hs hw he hda hdp hvs hdc =>
      exact .O_Refine (ObsTyped.shift_types hv hA hC hn hm)
        ((Ty.hasSort_shiftTypes _ _ _ _).mpr hi)
        (Pred.sorted_shiftTypes hs hm) (by simpa only [hm.length] using hw) (hm.entails_scope he)
        (hda.shiftTypes hm hC) (hdp.shiftTypes hm)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact ObsTyped.shift_types (hvs y hy) hA hC hn hm)
        (hdc.shiftTypes hm)
  termination_by structural h

  theorem ObsSlots.shift_types {P B C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) {C' Δ k c}
      (hA : Builtins.TypeAssumptions P B)
      (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length=C.length+k)
      (hm : TypeCtxMap k c Γ Δ) :
      ObsSlots P B C' Δ Φ ss (as.map (shiftTypes k c)) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.shift_types ht hA hC hn hm) (ObsSlots.shift_types hs hA hC hn hm)
    | .consNone ho hs => exact .consNone (ho.shiftTypes k c) (ObsSlots.shift_types hs hA hC hn hm)
  termination_by structural h

  theorem ObsEach.shift_types {P B C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) {C' Δ k c}
      (hA : Builtins.TypeAssumptions P B)
      (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length=C.length+k)
      (hm : TypeCtxMap k c Γ Δ) :
      ObsEach P B C' Δ Φ ss (shiftTypes k c a) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs => exact .consSome (ObsTyped.shift_types ht hA hC hn hm) (ObsEach.shift_types hs hA hC hn hm)
    | .consNone ho hs => exact .consNone (ho.shiftTypes k c) (ObsEach.shift_types hs hA hC hn hm)
  termination_by structural h
end

end Benitoite.Release.Refinement
