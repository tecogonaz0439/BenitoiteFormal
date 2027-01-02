import Benitoite.Release.Refinement.CoreScopeShift
import Benitoite.Release.Refinement.ObsTypingConvert

/-! # 観測の像の型付けと値の番号のずらし

観測の像の型付け `ObsTyped` は、値の変数の番号のずらしで保たれる。項は名前の付け替え `termBind` で移す。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 名前の付け替えは、欠けた像を作らない。 -/
theorem slotBind_renaming (ξ : Nat → Nat) (t : Term) :
    slotBind (fun i => some (.var (ξ i))) (some t) = some (termBind (fun i => some (.var (ξ i))) t) :=
  termBind?_renaming ξ t

/-- 定数の像は、項の束縛で変わらない。 -/
theorem termBind_const_toTerm {c : Const} {t : Term} (ht : (Val.const c).toTerm? = some t) (ν : ObservationEnv) :
    termBind ν t = t := by
  cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;> rfl

/-- `Scope.ScopeError.At` の像は、項の束縛で変わらない。 -/
theorem termBind_atError_toTerm (ν : ObservationEnv) (d : AtError) :
    termBind ν (.dataValue "Scope.ScopeError.At" [some d.publicTree.toTerm]) =
      .dataValue "Scope.ScopeError.At" [some d.publicTree.toTerm] := by
  simp only [termBind_dataValue, bindSlots, slotBind, ScopePublic.PublicTree.termBind_toTerm]

theorem Ty.NonObs.shiftV {a : Ty} (h : a.NonObs) (k c : Nat) : (a.shiftV k c).NonObs := by
  cases a <;> simp only [Ty.shiftV, Ty.NonObs] at h ⊢
  case refined a p => exact Ty.NonObs.shiftV (a := a) h k c

mutual
  theorem ObsTyped.shift_values {P B C Γ Φ t a} (h : ObsTyped P B C Γ Φ t a) {k c Δ Ξ}
      (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      ObsTyped P B C Δ Ξ (termBind (fun i => some (.var (shiftIndex k c i))) t) (a.shiftV k c) := by
    match h with
    | .O_Var hi ho => exact .O_Var (hm.lookup _ _ hi ho) ((Ty.ordinary_shiftV _ _ _).mpr ho)
    | .O_Const (c := con) hc ht =>
      have he : (Const.type con).shiftV k c = Const.type con := by
        cases con <;> rfl
      rw [he, termBind_const_toTerm ht]
      exact .O_Const hc ht
    | .O_Bytes hb => exact .O_Bytes hb
    | .O_Con (cd := cd) (ts := ts) hc hn hk hw hs ha =>
      have hh := ObsSlots.shift_values hs hA hm hf
      have he : (cd.args.map (Ty.subst ts [])).map (Ty.shiftV k c) =
          cd.args.map (Ty.subst (ts.map (Ty.shiftV k c)) []) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha => Ty.subst_shiftV_closed (hw a ha) ts k c)
      rw [he] at hh
      simp only [termBind_dataValue, Ty.shiftV, shiftVTys_eq_map]
      exact .O_Con hc (by simpa only [List.length_map] using hn) (hk.shift k c) hw hh
        (by simpa only [Ty.shiftV, shiftVTys_eq_map] using hm.annotation ha)
    | .O_List he hw hs hd =>
      exact .O_List (ObsEach.shift_values he hA hm hf) (hm.wf hw) (hm.sorted hs) (hm.declared hd)
    | .O_Map hk hv hn hs ha hb =>
      exact .O_Map (ObsEach.shift_values hk hA hm hf) (ObsEach.shift_values hv hA hm hf)
        (by simpa only [bindSlots_length] using hn)
        (hA.sat_shiftV_norm ha (hm.annotation ha) hs) (hm.annotation ha) (hm.annotation hb)
    | .O_Set hv hs ha =>
      exact .O_Set (ObsEach.shift_values hv hA hm hf) (hA.sat_shiftV_norm ha (hm.annotation ha) hs) (hm.annotation ha)
    | .O_Checked hk hc hm' hrwf htw => exact .O_Checked hk hc hm' hrwf htw
    | .O_CheckedRequest hk hc hv hg ht hm' hrwf => exact .O_CheckedRequest hk hc hv hg ht hm' hrwf
    | .O_CheckedAt hw hrwf => exact .O_CheckedAt hw hrwf
    | .O_AtError (shape := shape) (detail := d) hs =>
      rw [termBind_atError_toTerm]
      simpa only [hs.errorType_eq, atErrorType, Ty.shiftV, shiftVTys] using
        (ObsTyped.O_AtError (C := C) (Γ := Δ) (Φ := Ξ) (detail := d) hs)
    | .O_Normal hv =>
      simpa only [Ty.norm_shiftV] using (ObsTyped.shift_values hv hA hm hf).O_Normal
    | .O_Sub (vs := vs) hv hl hw hs hd hvs hdc =>
      have hl' := hl.rawBind (renEnv (shiftIndex k c)) (hm.transport hf)
        (B := Ctx.scope P Δ (vs.map (VClaim.shiftV k c))) (Ctx.scope_shift_le hm vs)
      change Ty.LeQ P P.logic _ Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
      rw [renameTy_shiftIndex] at hl'
      refine .O_Sub (vs := vs.map (VClaim.shiftV k c)) (ObsTyped.shift_values hv hA hm hf) hl'
        (hm.wf hw) (hm.sorted hs) (hm.declared hd) ?_ (hdc.shiftV hm (hm.transport hf))
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ObsTyped.shift_values (hvs y hy) hA hm hf
    | .O_Refine (a := a) (t := t) (p := p) (vs := vs) hv hi hs hw he hda hdp hvs hdc =>
      change ObsTyped P B C Δ Ξ _ (.refined (a.shiftV k c) (p.shiftV k (c+1)))
      refine .O_Refine (vs := vs.map (VClaim.shiftV k c)) (ObsTyped.shift_values hv hA hm hf)
        ((Ty.hasSort_shiftV _ _ _ _).mpr hi) ?_ ?_ ?_ (hm.declared hda) (hm.predDeclared hdp) ?_
        (hdc.shiftV hm (hm.transport hf))
      · simpa only [Pred.shiftV, ← upValues_shiftIndex] using
          Pred.sorted_bind hs (fun i => some (.var (shiftIndex k c i)))
            (fun sort hi => (Ty.hasSort_shiftV a k c sort).mpr hi)
            (fun hi => (Ty.ordinary_shiftV _ _ _).mpr hi) hm.values hm.references
      · simpa only [hm.length, Nat.add_assoc, Nat.add_right_comm Γ.length 1 k] using
          Pred.wf_shiftV hw k (c+1)
      · have he' := ((hm.transport hf).entails_closed he).mono_scopeLe (Ctx.scope_shift_le hm vs)
        simpa only [renEnv_values, predBind_open_renaming, termBind?, termBind, Pred.shiftV, ← upValues_shiftIndex] using he'
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ObsTyped.shift_values (hvs y hy) hA hm hf
  termination_by structural h

  theorem ObsSlots.shift_values {P B C Γ Φ ss as} (h : ObsSlots P B C Γ Φ ss as) {k c Δ Ξ}
      (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      ObsSlots P B C Δ Ξ (bindSlots (fun i => some (.var (shiftIndex k c i))) ss) (as.map (Ty.shiftV k c)) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs =>
      simp only [bindSlots, slotBind_renaming, List.map_cons]
      exact .consSome (ObsTyped.shift_values ht hA hm hf) (ObsSlots.shift_values hs hA hm hf)
    | .consNone hn hs =>
      simp only [bindSlots, slotBind, List.map_cons]
      exact .consNone (hn.shiftV k c) (ObsSlots.shift_values hs hA hm hf)
  termination_by structural h

  theorem ObsEach.shift_values {P B C Γ Φ ss a} (h : ObsEach P B C Γ Φ ss a) {k c Δ Ξ}
      (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k c Γ Δ)
      (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
      ObsEach P B C Δ Ξ (bindSlots (fun i => some (.var (shiftIndex k c i))) ss) (a.shiftV k c) := by
    match h with
    | .nil => exact .nil
    | .consSome ht hs =>
      simp only [bindSlots, slotBind_renaming]
      exact .consSome (ObsTyped.shift_values ht hA hm hf) (ObsEach.shift_values hs hA hm hf)
    | .consNone hn hs =>
      simp only [bindSlots, slotBind]
      exact .consNone (hn.shiftV k c) (ObsEach.shift_values hs hA hm hf)
  termination_by structural h
end

/-- 主張の列の観測の型付けを、値の番号のずらしの下へ移す。 -/
theorem VClaims.obs_shift_values {P B C Γ Φ k c Δ Ξ} {vs : List VClaim}
    (hvs : ∀ x ∈ vs, ObsTyped P B C Γ Φ x.t x.d) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k c Γ Δ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
    ∀ x ∈ vs.map (VClaim.shiftV k c), ObsTyped P B C Δ Ξ x.t x.d := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ObsTyped.shift_values (hvs y hy) hA hm hf

/-- 主張の列を範囲に持つ部分型を、値の番号のずらしの下へ移す（列もずらす）。 -/
theorem Ty.LeQ.shiftScoped {P k c Γ Δ Φ Ξ a b} {vs : List VClaim} (hm : ShiftMap k c Γ Δ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c))
    (hl : Ty.LeQ P P.logic (Ctx.scope P Γ vs) Γ Φ a b) :
    Ty.LeQ P P.logic (Ctx.scope P Δ (vs.map (VClaim.shiftV k c))) Δ Ξ (a.shiftV k c) (b.shiftV k c) := by
  have hl' := hl.rawBind (renEnv (shiftIndex k c)) (hm.transport hf)
    (B := Ctx.scope P Δ (vs.map (VClaim.shiftV k c))) (Ctx.scope_shift_le hm vs)
  change Ty.LeQ P P.logic _ Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
  rwa [renameTy_shiftIndex] at hl'

end Benitoite.Release.Refinement
