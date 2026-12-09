import Benitoite.Release.Refinement.SubstAgreement
import Benitoite.Release.Refinement.RangeSubst

/-! # 範囲写像と正規化からの値参照の反映 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem readable_images {Γ Δ : Ctx} (hm : ∀ i, Γ.Readable i → Δ.Readable i) :
    Term.ImageReferences Γ Δ (fun i => some (.var i)) := by
  intro i a hi ho t ht
  cases ht
  exact hm i ⟨a,hi,ho⟩

theorem Ty.References.readable_mono {Γ Δ a} (h : Ty.References Γ a)
    (hm : ∀ i, Γ.Readable i → Δ.Readable i) : Ty.References Δ a := by
  simpa only [Ty.rawSubstV_id] using h.rawSubstV (readable_images hm)

theorem Tel.References.readable_mono {Γ Δ t} (h : Tel.References Γ t)
    (hm : ∀ i, Γ.Readable i → Δ.Readable i) : Tel.References Δ t := by
  simpa only [Tel.rawSubstV_id] using h.rawSubstV (readable_images hm)

private theorem readable_extend {Γ : Ctx} {a : Ty} {i : Nat} :
    (Γ.extend a).Readable i ↔ match i with | 0 => a.Ordinary | j+1 => Γ.Readable j := by
  cases i with
  | zero =>
    change (∃ b, some (some (a.shiftV 1 0)) = some (some b) ∧ Ordinary b) ↔ a.Ordinary
    constructor
    · rintro ⟨b,hb,ho⟩
      cases Option.some.inj (Option.some.inj hb)
      exact (Ty.ordinary_shiftV _ _ _).mp ho
    · intro ho
      exact ⟨a.shiftV 1 0,rfl,(Ty.ordinary_shiftV _ _ _).mpr ho⟩
  | succ i =>
    simp only [Ctx.Readable,Ctx.extend,List.getElem?_cons_succ,List.getElem?_map]
    constructor
    · rintro ⟨b,hb,ho⟩
      obtain ⟨oa,ha,he⟩ := Option.map_eq_some_iff.mp hb
      cases oa with
      | none => cases he
      | some a => cases he; exact ⟨a,ha,(Ty.ordinary_shiftV _ _ _).mp ho⟩
    · rintro ⟨b,hb,ho⟩
      exact ⟨b.shiftV 1 0,by simp [hb],(Ty.ordinary_shiftV _ _ _).mpr ho⟩

private theorem readable_extend_change (Γ : Ctx) (a b : Ty)
    (ho : a.Ordinary → b.Ordinary) : ∀ i, (Γ.extend a).Readable i → (Γ.extend b).Readable i := by
  intro i hi
  cases i <;> simp only [readable_extend] at hi ⊢
  · exact ho hi
  · exact hi

private theorem pred_self_change {Γ : Ctx} {a b : Ty} {p : Pred}
    (h : p.References Γ (some a)) (ho : a.Ordinary → b.Ordinary) : p.References Γ (some b) := by
  apply Pred.varsIn_mono h
  intro i hi
  cases i with
  | zero =>
    obtain ⟨t,ht,hord⟩ := hi
    cases Option.some.inj ht
    exact ⟨b,rfl,ho hord⟩
  | succ i =>
    obtain ⟨t,ht,hord⟩ := hi
    exact ⟨t,ht,hord⟩

private theorem pred_of_conjuncts {Γ : Ctx} {self : Option Ty} (p : Pred)
    (h : ∀ q ∈ p.conjuncts, q.References Γ self) : p.References Γ self := by
  cases p with
  | truth => trivial
  | and p q =>
    exact ⟨pred_of_conjuncts p (fun r hr => h r (List.mem_append_left _ hr)),
      pred_of_conjuncts q (fun r hr => h r (List.mem_append_right _ hr))⟩
  | _ => exact h _ List.mem_cons_self

private theorem refs_rebuild {Γ : Ctx} (a : Ty) (hc : a.core.References Γ)
    (hp : ∀ p ∈ a.refinementPredicates, p.References Γ (some a.core)) : a.References Γ := by
  cases a with
  | refined a p =>
    exact ⟨refs_rebuild a hc (fun q hq => hp q (List.mem_append_left _ hq)),
      pred_of_conjuncts p (fun q hq => pred_self_change (hp q (List.mem_append_right _ hq))
        (by intro ho; simpa only [Ordinary,Ty.core,Ty.core_idem] using ho))⟩
  | _ => exact hc

private theorem refs_refine_rev {Γ a p} (h : (Ty.refineNorm a p).References Γ) :
    a.References Γ ∧ p.References Γ (some a) := by
  have hc : a.core.References Γ := by simpa only [Ty.core_refineNorm] using h.core
  have hp := h.predicates
  simp only [Ty.predicates_refineNorm,Ty.core_refineNorm] at hp
  refine ⟨refs_rebuild a hc (fun q hq => hp q (List.mem_append_left _ hq)),?_⟩
  exact pred_of_conjuncts p (fun q hq => pred_self_change (hp q (List.mem_append_right _ hq))
    (by intro ho; simpa only [Ordinary,Ty.core,Ty.core_idem] using ho))

private theorem refs_shift {Γ : Ctx} {a b : Ty} (h : a.References Γ) : (a.shiftV 1 0).References (Γ.extend b) := by
  have hh := h.rawSubstV (Δ := Γ.extend b) (ν := fun i => some (.var (i+1))) (by
    intro i t hi ho u hu
    cases hu
    exact readable_extend.mpr ⟨t,hi,ho⟩)
  simpa only [Ty.shiftV_eq_renameTy,renameTy_eq_rawSubstV,shiftIndex,Nat.not_lt_zero,Nat.add_sub_cancel,↓reduceIte] using hh

private theorem refs_list_shift {Γ : Ctx} {as : List Ty} {b : Ty} (h : referencesTys Γ as) :
    referencesTys (Γ.extend b) (shiftVTys 1 0 as) := by
  cases as with
  | nil => trivial
  | cons a as => exact ⟨refs_shift h.1,refs_list_shift h.2⟩

private theorem refs_toTel {Γ ns ps r e} (h : (Ty.fn ns ps r e).References Γ) :
    (Ty.toTel ns ps r e).References Γ := by
  induction ns generalizing Γ ps r e with
  | nil => cases ps <;> exact h.2
  | cons n ns ih => cases ps with
    | nil => exact h.2
    | cons a ps =>
      refine ⟨h.1.1,ih ?_⟩
      refine ⟨?_,refs_shift h.2.1,?_⟩
      · exact refs_list_shift h.1.2
      · cases e; exact refs_list_shift h.2.2

private theorem refs_fold_rev {Γ t} (h : (Ty.foldFn t).References Γ) : t.References Γ := by
  classical
  by_cases he : ∃ f : FnView, f.toTel = t
  · obtain ⟨f,rfl⟩ := he
    rw [Ty.foldFn_toTel] at h
    exact refs_toTel h
  · rw [Ty.foldFn_no_view he] at h
    exact h

private theorem refs_list_iff {Γ as} : referencesTys Γ as ↔ ∀ a ∈ as, a.References Γ := by
  induction as with
  | nil => simp [referencesTys]
  | cons a as ih => simp [referencesTys,ih]

mutual
  theorem Ty.References.of_norm {Γ : Ctx} {a : Ty} (h : a.norm.References Γ) : a.References Γ := by
    cases a <;> simp only [Ty.norm,Ty.References] at h ⊢
    all_goals first | trivial | exact Ty.References.of_norm h | exact referencesTys_of_norm h | skip
    case fn ns ps r e => exact ⟨referencesTys_of_norm h.1,Ty.References.of_norm h.2.1,referencesEff_of_norm h.2.2⟩
    case cont b t e => exact ⟨Ty.References.of_norm h.1,Ty.References.of_norm h.2.1,referencesEff_of_norm h.2.2⟩
    case map a b => exact ⟨Ty.References.of_norm h.1,Ty.References.of_norm h.2⟩
    case dependentFn t => exact Tel.References.of_norm (refs_fold_rev h)
    case refined a p =>
      have hh := refs_refine_rev h
      exact ⟨Ty.References.of_norm hh.1,pred_self_change hh.2 (fun ho => (Ty.ordinary_norm a).mp ho)⟩
  theorem Tel.References.of_norm {Γ : Ctx} {t : Tel} (h : (Tel.norm t).References Γ) : t.References Γ := by
    cases t with
    | done a e => exact ⟨Ty.References.of_norm h.1,referencesEff_of_norm h.2⟩
    | param n a t =>
      exact ⟨Ty.References.of_norm h.1,(Tel.References.of_norm h.2).readable_mono
        (readable_extend_change Γ a.norm a (fun ho => (Ty.ordinary_norm a).mp ho))⟩
  theorem referencesTys_of_norm {Γ : Ctx} {as : List Ty} (h : referencesTys Γ (Ty.normTys as)) : referencesTys Γ as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.References.of_norm h.1,referencesTys_of_norm h.2⟩
  theorem referencesEff_of_norm {Γ : Ctx} {e : Eff} (h : (Eff.norm e).References Γ) : e.References Γ := by
    cases e with
    | mk ats fs =>
      apply referencesTys_of_norm
      exact refs_list_iff.mpr (fun a ha => refs_list_iff.mp h a (Order.mem_sortUnique.mpr ha))
end

mutual
  theorem Ty.References.of_rawMapRanges {Γ : Ctx} (a : Ty) (ρ : Nat → RangeIx)
      (h : (a.rawMapRanges ρ).References Γ) : a.References Γ := by
    cases a <;> simp only [Ty.rawMapRanges,Ty.References] at h ⊢
    all_goals first | trivial | exact Ty.References.of_rawMapRanges _ ρ h | exact referencesTys_of_rawMapRanges _ ρ h | skip
    case fn ns ps r e => exact ⟨referencesTys_of_rawMapRanges _ ρ h.1,Ty.References.of_rawMapRanges _ ρ h.2.1,referencesEff_of_rawMapRanges _ ρ h.2.2⟩
    case cont b t e => exact ⟨Ty.References.of_rawMapRanges _ ρ h.1,Ty.References.of_rawMapRanges _ ρ h.2.1,referencesEff_of_rawMapRanges _ ρ h.2.2⟩
    case map a b => exact ⟨Ty.References.of_rawMapRanges _ ρ h.1,Ty.References.of_rawMapRanges _ ρ h.2⟩
    case dependentFn t => exact Tel.References.of_rawMapRanges t ρ h
    case refined a p => exact ⟨Ty.References.of_rawMapRanges _ ρ h.1,pred_self_change h.2 (fun ho => (Ty.ordinary_rawMapRanges a ρ).mp ho)⟩
  theorem Tel.References.of_rawMapRanges {Γ : Ctx} (t : Tel) (ρ : Nat → RangeIx)
      (h : (t.rawMapRanges ρ).References Γ) : t.References Γ := by
    cases t with
    | done a e => exact ⟨Ty.References.of_rawMapRanges a ρ h.1,referencesEff_of_rawMapRanges e ρ h.2⟩
    | param n a t =>
      exact ⟨Ty.References.of_rawMapRanges a ρ h.1,(Tel.References.of_rawMapRanges t ρ h.2).readable_mono
        (readable_extend_change Γ (a.rawMapRanges ρ) a (fun ho => (Ty.ordinary_rawMapRanges a ρ).mp ho))⟩
  theorem referencesTys_of_rawMapRanges {Γ : Ctx} (as : List Ty) (ρ : Nat → RangeIx)
      (h : referencesTys Γ (mapRangesTys ρ as)) : referencesTys Γ as := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.References.of_rawMapRanges a ρ h.1,referencesTys_of_rawMapRanges as ρ h.2⟩
  theorem referencesEff_of_rawMapRanges {Γ : Ctx} (e : Eff) (ρ : Nat → RangeIx)
      (h : (Eff.rawMapRanges ρ e).References Γ) : e.References Γ := by
    cases e with
    | mk ats fs => exact referencesTys_of_rawMapRanges fs ρ h
end

theorem Ty.References.of_mapRanges {Γ : Ctx} (a : Ty) (ρ : Nat → RangeIx)
    (h : (a.mapRanges ρ).References Γ) : a.References Γ :=
  Ty.References.of_rawMapRanges a ρ (Ty.References.of_norm h)

theorem Tel.References.of_mapRanges {Γ : Ctx} (t : Tel) (ρ : Nat → RangeIx)
    (h : (t.mapRanges ρ).References Γ) : t.References Γ :=
  Tel.References.of_rawMapRanges t ρ (Tel.References.of_norm h)

theorem Eff.References.of_mapRanges {Γ : Ctx} (e : Eff) (ρ : Nat → RangeIx)
    (h : (Eff.mapRanges ρ e).References Γ) : e.References Γ :=
  referencesEff_of_rawMapRanges e ρ (referencesEff_of_norm h)

end
end Benitoite.Release.Refinement
