import Benitoite.Release.Refinement.TypingShiftJudgments

/-! # 条件を弱める補題

閉包の型の格納の型を広げる補題と、型付けの判断の条件を弱める補題を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

theorem ClosureTy.store {P B store ps R q a e} (h : ClosureTy P B store ps R q a e) {store'}
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (hp : store.Extends store') :
    ClosureTy P B store' ps R q a e := by
  cases h with
  | mk hc hb hl heq hss hps hR ha he hsd hrd =>
    refine .mk (CaptureOk.store hc hA hw hp.preservesNormals) ?_
      (fun i kind hi => by obtain ⟨l,hr,ht⟩ := hl i kind hi; exact ⟨l,hr,hp l _ ht⟩)
      heq hss hps hR ha he hsd hrd
    have hh := HasTypeCQ.shift_values hb (k := 0) (c := 0) hA hw hp
      ⟨rfl,by intro i a hi; simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using hi⟩
      (LocalCtx.Shift.refl _) (Ξ := _) (fun p hp => by rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
    simpa only [Ty.shiftV_zero,Eff.shiftV_zero,shiftIndex_zero,Comp.rename_identity,
      show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),Option.map_id,id_eq] using hh

/-- 既存の導出の条件を、それらを導ける条件の列へ置き換える。 -/
theorem HasTypeVQ.weaken_conditions {P B store Q C Γ Φ v a Ξ}
    (h : HasTypeVQ P B store Q C Γ Φ v a)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) :
    HasTypeVQ P B store Q C Γ Ξ v a := by
  have hh := h.shift_values (k := 0) (c := 0) hA hw (StoreTy.PreservesNormals.refl _)
    ⟨rfl, by intro i a hi _; simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hi⟩
    (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact hf p hp)
  simpa only [shiftIndex_zero, Val.rename_identity, Ty.shiftV_zero] using hh

theorem HasTypeCQ.weaken_conditions {P B store Q C Γ Φ R m a e L Ξ}
    (h : HasTypeCQ P B store Q C Γ Φ R m a e L)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) :
    HasTypeCQ P B store Q C Γ Ξ R m a e L := by
  have hh := h.shift_values (k := 0) (c := 0) hA hw (StoreTy.Extends.refl _)
    ⟨rfl, by intro i a hi; simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hi⟩
    (LocalCtx.Shift.refl _) (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact hf p hp)
  simpa only [shiftIndex_zero, Comp.rename_identity, Ty.shiftV_zero, Eff.shiftV_zero,
    show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0), Option.map_id, id_eq] using hh

theorem ImageOk.weaken_conditions {P B store Q C Γ Φ R ν i a Ξ}
    (h : ImageOk P B store Q C Γ Φ R ν i a)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) :
    ImageOk P B store Q C Γ Ξ R ν i a := by
  cases h with
  | ordinary ho hv => exact .ordinary ho (hv.weaken_conditions hA hw hf)
  | hidden ho hc => exact .hidden ho hc
  | contLoc ha hb hc hd he hr => exact .contLoc ha hb hc hd he hr
  | contVar ha hb hc => exact .contVar ha hb hc

end Benitoite.Release.Refinement
