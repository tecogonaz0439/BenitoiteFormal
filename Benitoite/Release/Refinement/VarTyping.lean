import Benitoite.Release.Refinement.TypingStore

/-! # 文脈の対応の変数の型付け

狭めと文脈の正規化の対応 `ContextMap` は、元の文脈の変数を行き先の文脈で型付ける。その型付けは、行き先の変数の
型から、正規化と空の範囲の部分型だけで作る。この形は主張の列を持たないので、値の番号のずらしと型の番号のずらしで、
組み込みの制約の仮定なしに移る。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

/-- 変数 `i` を型 `a` で型付ける。文脈の型から、正規化と空の範囲の部分型で作る。 -/
inductive VarTyped (P : Program) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) : Nat → Ty → Prop where
  | var {i a} : Γ[i]? = some (some a) → a.Ordinary → VarTyped P C Γ Φ i a
  | normal {i a} : VarTyped P C Γ Φ i a → VarTyped P C Γ Φ i a.norm
  | sub {i a b} : VarTyped P C Γ Φ i a → Ty.LeQ P [] .empty Γ Φ a b →
      Ty.WF 0 C.length Γ.length b → Ty.Sorted Γ b → Ty.Declared P C Γ b → VarTyped P C Γ Φ i b

theorem VarTyped.toHasType {C Γ Φ i a} (h : VarTyped P C Γ Φ i a) {B Ψ Q} :
    HasTypeVQ P B Ψ Q C Γ Φ (.var i) a := by
  induction h with
  | var hi ho => exact .V_Var hi ho
  | normal _ ih => exact .V_Normal ih
  | sub _ hl hw hs hd ih => exact .V_Sub₀ ih hl hw hs hd

theorem VarTyped.shift_values {C Γ Φ i a} (h : VarTyped P C Γ Φ i a) {k c Δ Ξ}
    (hm : ShiftMap k c Γ Δ) (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
    VarTyped P C Δ Ξ (shiftIndex k c i) (a.shiftV k c) := by
  induction h with
  | var hi ho => exact .var (hm.lookup _ _ hi ho) ((Ty.ordinary_shiftV _ _ _).mpr ho)
  | normal _ ih => simpa only [Ty.norm_shiftV] using ih.normal
  | sub _ hl hw hs hd ih =>
    have hl' := hl.rawBind (renEnv (shiftIndex k c)) (hm.transport hf) (ScopeLe.refl _)
    change Ty.LeQ P [] .empty Δ Ξ (renameTy (shiftIndex k c) _) (renameTy (shiftIndex k c) _) at hl'
    rw [renameTy_shiftIndex] at hl'
    exact .sub ih hl' (hm.wf hw) (hm.sorted hs) (hm.declared hd)

/-- 条件を、それらを導ける条件の列へ置き換える。 -/
theorem VarTyped.weaken_conditions {C Γ Φ i a Ξ} (h : VarTyped P C Γ Φ i a)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) : VarTyped P C Γ Ξ i a := by
  have hh := h.shift_values (k := 0) (c := 0)
    ⟨rfl, by intro i a hi _; simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hi⟩
    (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact hf p hp)
  simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hh

theorem VarTyped.hide {C Γ Φ i a} (h : VarTyped P C Γ Φ i a) : VarTyped P C (hideConts Γ) Φ i a := by
  have hm : ShiftMap 0 0 Γ (hideConts Γ) := by
    constructor
    · simp [hideConts]
    · intro i a hi ho
      simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hideConts_lookup.mpr ⟨hi,ho⟩
  have hh := h.shift_values hm (Ξ := Φ) (fun p hp => by
    rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
  simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hh

theorem VarTyped.shift_types {C Γ Φ i a} (h : VarTyped P C Γ Φ i a) {C' Δ k c}
    (hn : C'.length=C.length+k) (hm : TypeCtxMap k c Γ Δ) (hC : TypeParamRenaming C C' (shiftIndex k c)) :
    VarTyped P C' Δ Φ i (shiftTypes k c a) := by
  induction h with
  | var hi ho => exact .var (hm.lookup _ _ hi) ((Ty.ordinary_shiftTypes _ _ _).mpr ho)
  | normal _ ih => simpa only [Ty.norm_shiftTypes] using ih.normal
  | sub _ hl hw hs hd ih =>
    exact .sub ih (hl.shiftTypes hm)
      (by simpa only [hn,hm.length] using Ty.wf_shiftTypes hw k c) (Ty.sorted_shiftTypes hs hm) (hd.shiftTypes hm hC)

end Benitoite.Release.Refinement
