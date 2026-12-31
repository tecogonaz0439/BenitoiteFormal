import Benitoite.Release.Refinement.RangeCode
import Benitoite.Release.Refinement.Context.Declarations

/-! # 範囲の置換による注釈の宣言・ソート・種類の保存 -/
namespace Benitoite.Release.Refinement

noncomputable section

mutual
  private theorem obs_ranges (a : Ty) (ρ : Nat → RangeIx) :
      (a.rawMapRanges ρ).observationType = a.observationType := by
    cases a <;> simp only [Ty.rawMapRanges, Ty.observationType]
    all_goals first | rfl | exact obs_ranges _ ρ | rw [obs_ranges_tys]
  private theorem obs_ranges_tys (as : List Ty) (ρ : Nat → RangeIx) :
      observationTypes (mapRangesTys ρ as) = observationTypes as := by
    cases as <;> simp only [mapRangesTys, observationTypes, obs_ranges, obs_ranges_tys]
end

private theorem data_core_ranges {a : Ty} {d ts} (h : a.norm.core = .data d ts)
    (ρ : Nat → RangeIx) :
    (a.rawMapRanges ρ).norm.core = .data d (Ty.normTys (mapRangesTys ρ ts)) := by
  have hh := congrArg (fun t => (t.rawMapRanges ρ).norm) h
  simp only [Ty.core_norm, Ty.norm_rawMapRanges] at hh
  rw [Ty.core_norm, Ty.core_rawMapRanges, hh]
  rfl

mutual
private theorem data_ranges {P Γ t d ts} (h : Term.HasData P Γ t d ts)
    (ρ : Nat → RangeIx) : Term.HasData P (Γ.rawMapRanges ρ) t d ts := by
  match h with
  | .widen hr hs => exact .widen (data_ranges hr ρ) hs
  | .var (i := i) (a := a) hi hd =>
    have hl : (Γ.rawMapRanges ρ)[i]? = some (some (a.rawMapRanges ρ)) := by
      simp only [Ctx.rawMapRanges, List.getElem?_map, hi, Option.map_some]
    refine .widen (.var hl (data_core_ranges hd ρ)) ?_
    change TypeArgsLe P _ _ [] [] _ _ _
    rw [observationTypes_norm, obs_ranges_tys]
    simpa only [DataObservationLe, Ty.normTys_eq_map, mapRangesTys_eq_map, List.length_map] using
      DataObservationLe.refl P d ts
  | .value hc hd hn hl hs => exact .value hc hd hn hl (slots_fit_ranges hs ρ)
  | .field hr hc hd hn ha hw hs hv => exact .field (data_ranges hr ρ) hc hd hn ha hw hs hv
  | .app hr hf => exact .app hr hf
private theorem slots_fit_ranges {P Γ ts xs as} (h : Term.SlotsFit P Γ ts xs as)
    (ρ : Nat → RangeIx) : Term.SlotsFit P (Γ.rawMapRanges ρ) ts xs as := by
  match h with
  | .nil => exact .nil
  | .none h => exact .none (slots_fit_ranges h ρ)
  | .some hw hf h => exact .some hw (slot_fits_ranges hf ρ) (slots_fit_ranges h ρ)
private theorem slot_fits_ranges {P Γ t a} (h : Term.SlotFits P Γ t a)
    (ρ : Nat → RangeIx) : Term.SlotFits P (Γ.rawMapRanges ρ) t a := by
  have hm : SlotTypeMap Γ (Γ.rawMapRanges ρ) id := SlotTypeMap.ofObs fun i a hi =>
    ⟨a.rawMapRanges ρ, by simp only [Ctx.rawMapRanges, List.getElem?_map, hi, Option.map_some],
      obs_ranges a ρ⟩
  match h with
  | .data hc hd => exact .data hc (data_ranges hd ρ)
  | .sorted hs hne hsh => exact hm.sorted hs hne hsh
  | .var hx ho => exact hm.var hx ho
  | .rigid hn hf => exact hm.rigidFits hn hf
end

private theorem field_ranges {P C Γ t ref} (h : FieldRef.Declared P C Γ t ref)
    (ρ : Nat → RangeIx) : FieldRef.Declared P C (Γ.rawMapRanges ρ) t ref := by
  obtain ⟨ts,cd,a,ht,hc,hd,hn,ha,hw,hs⟩ := h
  exact ⟨ts,cd,a,data_ranges ht ρ,hc,hd,hn,ha,hw,hs⟩

mutual
  private theorem term_ranges {P C Γ t} (h : Term.Declared P C Γ t)
      (ρ : Nat → RangeIx) : Term.Declared P C (Γ.rawMapRanges ρ) t := by
    cases t <;> simp only [Term.Declared] at h ⊢
    all_goals first
      | trivial
      | exact term_ranges h ρ
      | exact ⟨term_ranges h.1 ρ, term_ranges h.2 ρ⟩
      | skip
    case var i =>
      obtain ⟨a,hi,ho⟩ := h
      exact ⟨a.rawMapRanges ρ, by simp [Ctx.rawMapRanges, List.getElem?_map, hi],
        (Ty.ordinary_rawMapRanges a ρ).mpr ho⟩
    case field ref t => exact ⟨term_ranges h.1 ρ, field_ranges h.2 ρ⟩
    case listValue xs => exact slots_ranges h ρ
    case setValue xs => exact slots_ranges h ρ
    case app _ _ xs => exact slots_ranges h ρ
    case mapValue ks vs => exact ⟨slots_ranges h.1 ρ, slots_ranges h.2 ρ⟩
    case dataValue c xs => exact ⟨slots_ranges h.1 ρ,h.2⟩
  private theorem slots_ranges {P C Γ xs} (h : declaredSlots P C Γ xs)
      (ρ : Nat → RangeIx) : declaredSlots P C (Γ.rawMapRanges ρ) xs := by
    cases xs with
    | nil => trivial
    | cons x xs =>
      refine ⟨?_,slots_ranges h.2 ρ⟩
      cases x with
      | none => trivial
      | some t => exact term_ranges h.1 ρ
end

private theorem pred_ranges {P C Γ self p} (h : Pred.Declared P C Γ self p)
    (ρ : Nat → RangeIx) :
    Pred.Declared P C (Γ.rawMapRanges ρ) (self.map (Ty.rawMapRanges ρ)) p := by
  have ctx : (Γ.rawMapRanges ρ).declarationSelf (self.map (Ty.rawMapRanges ρ)) =
      (Γ.declarationSelf self).rawMapRanges ρ := by
    cases self <;> simp only [Ctx.declarationSelf, Option.map, Ctx.rawMapRanges_extend]
  induction p <;> simp only [Pred.Declared, ctx] at h ⊢
  all_goals first
    | trivial
    | exact term_ranges h ρ
    | exact ⟨term_ranges h.1 ρ,term_ranges h.2 ρ⟩
    | exact ⟨by assumption,by assumption⟩
    | assumption
    | skip
  case constructorIs t c =>
    obtain ⟨ht,d,ts,cd,hd,hc,hn⟩ := h
    exact ⟨term_ranges ht ρ,d,ts,cd,data_ranges hd ρ,hc,hn⟩
  case and p q ih jh => exact ⟨ih h.1,jh h.2⟩
  case or p q ih jh => exact ⟨ih h.1,jh h.2⟩
  case not p ih => exact ih h

mutual
  theorem Ty.Declared.rawMapRanges {P C Γ a} (h : Ty.Declared P C Γ a)
      (ρ : Nat → RangeIx) : Ty.Declared P C (Γ.rawMapRanges ρ) (a.rawMapRanges ρ) := by
    cases a <;> simp only [Ty.rawMapRanges,Ty.Declared] at h ⊢
    case ctor c => cases c <;> exact h
    all_goals first
      | trivial | exact h
      | exact Ty.Declared.rawMapRanges h ρ
      | exact declaredTys_ranges h ρ
      | exact ⟨by simpa only [mapRangesTys_eq_map,List.length_map] using h.1,declaredTys_ranges h.2 ρ⟩
      | skip
    case fn ns ps r e => exact ⟨declaredTys_ranges h.1 ρ,h.2.1.rawMapRanges ρ,declaredEff_ranges h.2.2 ρ⟩
    case cont b t e => exact ⟨h.1.rawMapRanges ρ,h.2.1.rawMapRanges ρ,declaredEff_ranges h.2.2 ρ⟩
    case map a b => exact ⟨h.1.rawMapRanges ρ,h.2.rawMapRanges ρ⟩
    case dependentFn t => exact Tel.Declared.rawMapRanges h ρ
    case refined a p => exact ⟨h.1.rawMapRanges ρ,pred_ranges h.2 ρ⟩
  termination_by sizeOf a
  theorem Tel.Declared.rawMapRanges {P C Γ t} (h : Tel.Declared P C Γ t)
      (ρ : Nat → RangeIx) : Tel.Declared P C (Γ.rawMapRanges ρ) (t.rawMapRanges ρ) := by
    cases t with
    | done r e => exact ⟨h.1.rawMapRanges ρ,declaredEff_ranges h.2 ρ⟩
    | param n a t =>
      exact ⟨h.1.rawMapRanges ρ, by simpa only [Ctx.rawMapRanges_extend] using h.2.rawMapRanges ρ⟩
  termination_by sizeOf t
  private theorem declaredTys_ranges {P C Γ as} (h : declaredTys P C Γ as)
      (ρ : Nat → RangeIx) : declaredTys P C (Γ.rawMapRanges ρ) (mapRangesTys ρ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨h.1.rawMapRanges ρ,declaredTys_ranges h.2 ρ⟩
  termination_by sizeOf as
  private theorem declaredEff_ranges {P C Γ e} (h : declaredEff P C Γ e)
      (ρ : Nat → RangeIx) : declaredEff P C (Γ.rawMapRanges ρ) (Eff.rawMapRanges ρ e) := by
    cases e; exact declaredTys_ranges h ρ
  termination_by sizeOf e
end

private theorem pred_sorted_ranges {Γ : Ctx} {a : Ty} {p : Pred}
    (h : p.Sorted Γ (some a)) (ρ : Nat → RangeIx) :
    p.Sorted (Γ.rawMapRanges ρ) (some (a.rawMapRanges ρ)) := by
  have hm : Ctx.TypeMap Γ (Γ.rawMapRanges ρ) := Ctx.TypeMap.of_map Γ (Ty.rawMapRanges ρ)
    (fun a s h => (Ty.hasSort_rawMapRanges a ρ s).mpr h)
    (fun a h => (Ty.ordinary_rawMapRanges a ρ).mpr h)
    (fun a p h => by simpa only [Ty.assume_rawMapRanges] using h)
  simpa only [renEnv_values, id_eq, upValues_id, predBind_id] using
    Pred.sorted_bind h (renEnv id).values
      (fun s hi => (Ty.hasSort_rawMapRanges _ _ _).mpr hi)
      (fun hi => (Ty.ordinary_rawMapRanges _ _).mpr hi) hm.values hm.references

mutual
  theorem Ty.Sorted.rawMapRanges {Γ a} (h : Ty.Sorted Γ a) (ρ : Nat → RangeIx) :
      Ty.Sorted (Γ.rawMapRanges ρ) (a.rawMapRanges ρ) := by
    cases a <;> simp only [Ty.rawMapRanges,Ty.Sorted] at h ⊢
    all_goals first | trivial | exact Ty.Sorted.rawMapRanges h ρ | exact sortedTys_ranges h ρ | skip
    case fn ns ps r e => exact ⟨sortedTys_ranges h.1 ρ,h.2.1.rawMapRanges ρ,sortedEff_ranges h.2.2 ρ⟩
    case cont b t e => exact ⟨h.1.rawMapRanges ρ,h.2.1.rawMapRanges ρ,sortedEff_ranges h.2.2 ρ⟩
    case map a b => exact ⟨h.1.rawMapRanges ρ,h.2.rawMapRanges ρ⟩
    case refined a p => exact ⟨h.1.rawMapRanges ρ,pred_sorted_ranges h.2 ρ⟩
    case dependentFn t => exact Tel.Sorted.rawMapRanges h ρ
  theorem Tel.Sorted.rawMapRanges {Γ t} (h : Tel.Sorted Γ t) (ρ : Nat → RangeIx) :
      Tel.Sorted (Γ.rawMapRanges ρ) (t.rawMapRanges ρ) := by
    cases t with
    | done a e => exact ⟨h.1.rawMapRanges ρ,sortedEff_ranges h.2 ρ⟩
    | param n a t => exact ⟨h.1.rawMapRanges ρ,by simpa only [Ctx.rawMapRanges_extend] using h.2.rawMapRanges ρ⟩
  private theorem sortedTys_ranges {Γ as} (h : sortedTys Γ as) (ρ : Nat → RangeIx) :
      sortedTys (Γ.rawMapRanges ρ) (mapRangesTys ρ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨h.1.rawMapRanges ρ,sortedTys_ranges h.2 ρ⟩
  private theorem sortedEff_ranges {Γ e} (h : sortedEff Γ e) (ρ : Nat → RangeIx) :
      sortedEff (Γ.rawMapRanges ρ) (Eff.rawMapRanges ρ e) := by
    cases e; exact sortedTys_ranges h ρ
end

mutual
  theorem Ty.HasKind.rawMapRanges {P K a k} (h : Ty.HasKind P K a k) (ρ : Nat → RangeIx) :
      Ty.HasKind P K (a.rawMapRanges ρ) k := by
    cases k with
    | constructor n => cases a <;> exact h
    | value =>
      cases a <;> simp only [Ty.HasKind,Ty.rawMapRanges] at h ⊢
      all_goals first | trivial | exact h | exact Ty.HasKind.rawMapRanges h ρ | exact kindsList_ranges h ρ | skip
      case data d as => exact ⟨by simpa only [mapRangesTys_eq_map,List.length_map] using h.1,kindsList_ranges h.2 ρ⟩
      case tapp i as => exact ⟨by simpa only [mapRangesTys_eq_map,List.length_map] using h.1,kindsList_ranges h.2 ρ⟩
      case fn ns ps r e => exact ⟨by simpa only [NamesWF,mapRangesTys_eq_map,List.length_map] using h.1,
        kindsList_ranges h.2.1 ρ,h.2.2.1.rawMapRanges ρ,kindsEff_ranges h.2.2.2 ρ⟩
      case cont b t e => exact ⟨h.1.rawMapRanges ρ,h.2.1.rawMapRanges ρ,kindsEff_ranges h.2.2 ρ⟩
      case map a b => exact ⟨h.1.rawMapRanges ρ,h.2.rawMapRanges ρ⟩
      case dict cl a => obtain ⟨cd,hc,ha⟩ := h; exact ⟨cd,hc,ha.rawMapRanges ρ⟩
      case refined a p => exact ⟨h.1.rawMapRanges ρ,(Ty.ordinary_rawMapRanges a ρ).mpr h.2⟩
      case dependentFn t => exact kindsTel_ranges h ρ
  private theorem kindsList_ranges {P K as} (h : kindsList P K as) (ρ : Nat → RangeIx) :
      kindsList P K (mapRangesTys ρ as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨h.1.rawMapRanges ρ,kindsList_ranges h.2 ρ⟩
  private theorem kindsEff_ranges {P K e} (h : kindsEff P K e) (ρ : Nat → RangeIx) :
      kindsEff P K (Eff.rawMapRanges ρ e) := by
    cases e; exact kindsList_ranges h ρ
  private theorem kindsTel_ranges {P K t} (h : kindsTel P K t) (ρ : Nat → RangeIx) :
      kindsTel P K (t.rawMapRanges ρ) := by
    cases t with
    | done a e => exact ⟨h.1.rawMapRanges ρ,kindsEff_ranges h.2 ρ⟩
    | param n a t => exact ⟨h.1.rawMapRanges ρ,kindsTel_ranges h.2 ρ⟩
end

end
end Benitoite.Release.Refinement
