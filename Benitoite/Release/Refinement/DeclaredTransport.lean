import Benitoite.Release.Refinement.Declared
import Benitoite.Release.Refinement.BindCongr
import Benitoite.Release.Refinement.ShiftCancellation

namespace Benitoite.Release.Refinement

noncomputable def bindDataArgs (ν : ObservationEnv) (ts : List Ty) : List Ty := ts.map (Ty.substV ν)

@[simp] theorem bindDataArgs_length (ν : ObservationEnv) (ts : List Ty) :
    (bindDataArgs ν ts).length = ts.length := List.length_map _

theorem bindDataArgs_eq_norm (ν : ObservationEnv) (ts : List Ty) :
    bindDataArgs ν ts = Ty.normTys (substVTys ν ts) := by
  simp only [bindDataArgs, substVTys_eq_map, Ty.normTys_eq_map, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind, Function.comp_def]

theorem Ty.norm_rawSubstV (a : Ty) (ν : ObservationEnv) :
    (a.norm.rawSubstV ν).norm = (a.rawSubstV ν).norm := by
  simp only [Ty.rawSubstV_eq_rawBind, Ty.norm_rawBind]

@[simp] theorem Ty.core_rawSubstV (a : Ty) (ν : ObservationEnv) :
    (a.rawSubstV ν).core = a.core.rawSubstV ν := by
  cases a <;> simp only [Ty.rawSubstV, Ty.core, Ty.core_rawSubstV]

theorem Ty.dataCore_substV {a : Ty} {d ts} (h : a.norm.core = .data d ts) (ν : ObservationEnv) :
    (a.rawSubstV ν).norm.core = .data d (bindDataArgs ν ts) := by
  have hh := congrArg (fun t => (t.rawSubstV ν).norm) h
  simp only [Ty.core_norm, Ty.norm_rawSubstV] at hh
  rw [Ty.core_norm, Ty.core_rawSubstV, hh]
  simp only [Ty.rawSubstV, Ty.norm, bindDataArgs_eq_norm]

theorem Ty.substV_of_wf_zero {nr nt a} (h : Ty.WF nr nt 0 a) (ν : ObservationEnv) : a.substV ν = a.norm := by
  simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind,
    Ty.rawSubstV_of_wf_zero h ν]

theorem Ty.substV_subst_closed {nt a} (h : Ty.WF 0 nt 0 a) (ts : List Ty) (ν : ObservationEnv) :
    (a.subst ts []).substV ν = a.subst (bindDataArgs ν ts) [] := by
  rw [bindDataArgs_eq_norm, Ty.subst_norm_images]
  have he := Ty.substAt_substV a 0 ts [] ν
  rw [Ty.substV_of_wf_zero h] at he
  change (a.subst ts []).substV ν = a.norm.subst _ [] at he
  rw [he, substVTys_eq_map]
  exact Ty.norm_rawBind _ a

@[simp] theorem bindSlots_length (ν : ObservationEnv) (xs : List (Option Term)) :
    (bindSlots ν xs).length = xs.length := by
  induction xs <;> simp_all [bindSlots]

@[simp] theorem Ty.observationType_substV (ν : ObservationEnv) (a : Ty) :
    (a.substV ν).observationType = a.observationType := by
  have h := Ty.observationType_rawSubstV a ν
  rw [Ty.rawSubstV_eq_rawBind] at h
  simpa only [Ty.substV, Ty.bind, Ty.observationType_norm, SubstEnv.valuesOnly] using h

theorem Ty.sort?_eq_of_observationType {a b : Ty} (h : a.observationType = b.observationType) :
    a.sort? = b.sort? := by
  rw [← Ty.sort?_observationType a, h, Ty.sort?_observationType]

theorem Ty.obsFlexible_iff_of_observationType {a b : Ty} (h : a.observationType = b.observationType) :
    a.ObsFlexible ↔ b.ObsFlexible := by
  unfold Ty.ObsFlexible; rw [h]

theorem Ty.hasSort_core (a : Ty) (sort : «Sort») : a.core.HasSort sort ↔ a.HasSort sort := by
  cases a <;> try rfl
  case refined a p => exact Ty.hasSort_core a sort

theorem Ty.hasSort_of_dataCore {a : Ty} {d ts} (h : a.norm.core = .data d ts) : a.HasSort .data := by
  have hh : a.norm.core.HasSort .data := by rw [h]; rfl
  exact (Ty.hasSort_norm _ _).mp ((Ty.hasSort_core _ _).mp hh)

theorem Ty.dataCore_of_hasSort_data {a : Ty} (h : a.HasSort .data) :
    ∃ d us, a.norm.core = .data d us := by
  cases a with
  | data d as => exact ⟨d, Ty.normTys as, by simp [Ty.norm, Ty.core]⟩
  | refined a p =>
    obtain ⟨d, us, hu⟩ := Ty.dataCore_of_hasSort_data (a := a) h
    exact ⟨d, us, by simpa only [Ty.norm, Ty.core_refineNorm] using hu⟩
  | base ι => cases ι <;> simp [Ty.HasSort, Ty.sort?] at h
  | _ => simp [Ty.HasSort, Ty.sort?] at h

theorem DataObservationLe.of_observationTypes {P d as bs}
    (h : observationTypes as = observationTypes bs) : DataObservationLe P d as bs := by
  have hr := DataObservationLe.refl P d as
  unfold DataObservationLe at hr ⊢
  rwa [← h]

theorem ErasedTyList.Fits.map {es : ErasedTyList} {as : List Ty} (h : es.Fits as) (f : Ty → Ty)
    (hf : ∀ (e : ErasedTy) (a : Ty), e.Fits a → e.Fits (f a)) : es.Fits (as.map f) := by
  induction as generalizing es with
  | nil => cases es <;> simp_all [ErasedTyList.Fits]
  | cons a as ih =>
    cases es with
    | nil => simp [ErasedTyList.Fits] at h
    | cons e es => exact ⟨hf e a h.1, ih h.2⟩

theorem ErasedTy.Fits.substV {e : ErasedTy} {a : Ty} (h : e.Fits a) (ν : ObservationEnv) :
    e.Fits (a.substV ν) := by
  cases e with
  | sort s | list _ | map _ _ | set _ => exact Ty.hasSort_bind h _
  | data d _ =>
    obtain ⟨us, hu⟩ := h
    exact ⟨_, by simpa only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind,
      Ty.norm_idem] using Ty.dataCore_substV hu ν⟩
  | tvar _ | other => trivial

/-- 欄の項の sort を、像が sort を保つ置換の下で移す。 -/
theorem Term.shape_bind_images {Γ Δ : Ctx} {ν : ObservationEnv}
    (hi : ∀ i a s, Γ[i]? = some (some a) → a.HasSort s → ∃ t, ν i = some t ∧ t.Shape Δ s) :
    ∀ {t : Term} {s : «Sort»}, t.Shape Γ s → ∃ u, termBind? ν t = some u ∧ u.Shape Δ s
  | .var i, s, h => by
    obtain ⟨a, ha, hs⟩ := h
    exact hi i a s ha hs
  | .field r a, _, h | .measure r a, _, h | .neg a, _, h | .scale r a, _, h => by
    obtain ⟨u, hu, hs⟩ := Term.shape_bind_images hi h.1
    exact ⟨_, rfl, by simpa only [Term.Shape, hu, Option.getD_some] using And.intro hs h.2⟩
  | .app f sig xs, _, h => ⟨.app f sig (bindSlots ν xs), rfl, h⟩
  | .add a b, _, h => by
    obtain ⟨u, hu, hs⟩ := Term.shape_bind_images hi h.1
    obtain ⟨v, hv, ht⟩ := Term.shape_bind_images hi h.2.1
    exact ⟨_, rfl, by simpa only [Term.Shape, hu, hv, Option.getD_some] using And.intro hs (And.intro ht h.2.2)⟩
  | .integer _, _, h | .character _, _, h | .float64 _, _, h | .float32 _, _, h | .decimal _ _, _, h
  | .boolean _, _, h | .unitValue, _, h | .string _, _, h | .listValue _, _, h | .bytesValue _, _, h
  | .mapValue _ _, _, h | .setValue _, _, h | .dataValue _ _, _, h | .targetValue _ _, _, h => ⟨_, rfl, h⟩

/-- 宣言照合に必要な名目と sort の情報。sort の保存とは別に型付きの像から導く。
`shaped` は sort を持つ変数の像がその sort を持つこと、`flexible` は型変数の型の変数の像が
同じ観測の型の変数であること（構成子の値の欄の照合が読む）。 -/
structure DataImages (P : Program) (Γ Δ : Ctx) (ν : ObservationEnv) : Prop where
  data : ∀ i a d ts, Γ[i]? = some (some a) → a.norm.core = .data d ts →
    Term.HasData P Δ (termBind ν (.var i)) d (bindDataArgs ν ts)
  shaped : ∀ i a s, Γ[i]? = some (some a) → a.HasSort s → ∃ t, ν i = some t ∧ t.Shape Δ s
  flexible : ∀ i a, Γ[i]? = some (some a) → a.ObsFlexible → ∀ t, ν i = some t →
    ∃ j b, t = .var j ∧ Δ[j]? = some (some b) ∧ b.observationType = a.observationType

@[simp] theorem observationTypes_bindDataArgs (ν : ObservationEnv) (ts : List Ty) :
    observationTypes (bindDataArgs ν ts) = observationTypes ts := by
  simp only [bindDataArgs_eq_norm, observationTypes_norm, observationTypes_rawSubstV]

theorem DataObservationLe.bindDataArgs {P d as bs} (h : DataObservationLe P d as bs) (ν : ObservationEnv) :
    DataObservationLe P d (bindDataArgs ν as) (bindDataArgs ν bs) := by
  simpa only [DataObservationLe, bindDataArgs_length, observationTypes_bindDataArgs] using h

theorem Ty.dataCore_substV' {a : Ty} {d ts} (h : a.norm.core = .data d ts) (ν : ObservationEnv) :
    (a.substV ν).norm.core = .data d (bindDataArgs ν ts) := by
  simpa only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind, Ty.norm_idem] using
    Ty.dataCore_substV h ν

mutual
  theorem Term.HasData.bind {P Γ Δ ν t d ts} (h : Term.HasData P Γ t d ts)
      (hm : DataImages P Γ Δ ν) :
      Term.HasData P Δ (termBind ν t) d (bindDataArgs ν ts) := by
    match h with
    | .widen hr hs => exact .widen (hr.bind hm) (hs.bindDataArgs ν)
    | .var hi hd => exact hm.data _ _ _ _ hi hd
    | .value hc hd hn hl hs =>
      simp only [termBind_dataValue]
      exact .value hc hd (by simpa only [bindDataArgs_length] using hn)
        (by simpa only [bindSlots_length] using hl) (hs.bind hm)
    | .field hr hc hd hn ha hw hs hv =>
      simp only [termBind_field]
      apply Term.HasData.field (hr.bind hm) hc hd (by simpa only [bindDataArgs_length] using hn) ha hw
      · rw [← Ty.substV_subst_closed hw]
        exact Ty.hasSort_bind hs (SubstEnv.valuesOnly ν)
      · rw [← Ty.substV_subst_closed hw]
        exact Ty.dataCore_substV' hv ν
    | .app hr hf =>
      simp only [termBind_app]
      exact .app hr (hf.map _ (fun e a he => he.substV ν))
  theorem Term.SlotsFit.bind {P Γ Δ ν ts xs as} (h : Term.SlotsFit P Γ ts xs as)
      (hm : DataImages P Γ Δ ν) :
      Term.SlotsFit P Δ (bindDataArgs ν ts) (bindSlots ν xs) as := by
    match h with
    | .nil => exact .nil
    | .none h => exact .none (h.bind hm)
    | .some (t := t) hw hf h =>
      cases hu : termBind? ν t with
      | none =>
        simp only [bindSlots, slotBind, hu]
        exact .none (h.bind hm)
      | some u =>
        simp only [bindSlots, slotBind, hu]
        refine .some (by simpa only [bindDataArgs_length] using hw) ?_ (h.bind hm)
        rw [← Ty.substV_subst_closed hw]
        exact hf.bind hm hu
  theorem Term.SlotFits.bind {P Γ Δ ν t u a} (h : Term.SlotFits P Γ t a)
      (hm : DataImages P Γ Δ ν) (hu : termBind? ν t = some u) :
      Term.SlotFits P Δ u (a.substV ν) := by
    match h with
    | .data hc hd =>
      have hh := hd.bind hm
      simp only [termBind, hu, Option.getD_some] at hh
      exact .data (Ty.dataCore_substV' hc ν) hh
    | .sorted hs hne hsh =>
      obtain ⟨u', hu', hsh'⟩ := Term.shape_bind_images hm.shaped hsh
      rw [hu] at hu'
      cases hu'
      exact .sorted (Ty.hasSort_bind hs _) hne hsh'
    | .var (x := x) (b := b) hx ho =>
      simp only [termBind?] at hu
      by_cases hfl : a.ObsFlexible
      · obtain ⟨j, b', rfl, hj, hb'⟩ := hm.flexible x b hx
          ((Ty.obsFlexible_iff_of_observationType ho).mpr hfl) u hu
        exact .var hj (by rw [hb', ho, Ty.observationType_substV])
      · cases hs : a.sort? with
        | none =>
          refine .rigid ?_ ?_
          · rw [← Ty.sort?_eq_of_observationType (Ty.observationType_substV ν a).symm]; exact hs
          · rwa [Ty.obsFlexible_iff_of_observationType (Ty.observationType_substV ν a)]
        | some s =>
          have hbs : b.HasSort s := by
            change b.sort? = some s
            rw [Ty.sort?_eq_of_observationType ho, hs]
          by_cases hsd : s = .data
          · subst hsd
            obtain ⟨d, us, hcu⟩ := Ty.dataCore_of_hasSort_data (a := a) hs
            obtain ⟨e, vs, hcv⟩ := Ty.dataCore_of_hasSort_data (a := b) hbs
            have hoa : a.observationType = .data d (observationTypes us) := by
              rw [← Ty.observationType_norm, ← Ty.observationType_core, hcu]; rfl
            have hob : b.observationType = .data e (observationTypes vs) := by
              rw [← Ty.observationType_norm, ← Ty.observationType_core, hcv]; rfl
            rw [ho, hoa] at hob
            obtain ⟨hde, hvs⟩ := Ty.data.inj hob
            subst hde
            have hh := hm.data x b _ vs hx hcv
            simp only [termBind_var, hu, Option.getD_some] at hh
            refine .data (Ty.dataCore_substV' hcu ν) (.widen hh ?_)
            apply DataObservationLe.of_observationTypes
            simp only [observationTypes_bindDataArgs, hvs]
          · obtain ⟨u', hu', hsh⟩ := hm.shaped x b s hx hbs
            rw [hu] at hu'
            cases hu'
            exact .sorted (Ty.hasSort_bind hs _) hsd hsh
    | .rigid hn hf =>
      refine .rigid ?_ ?_
      · rw [← Ty.sort?_eq_of_observationType (Ty.observationType_substV ν a).symm]; exact hn
      · rwa [Ty.obsFlexible_iff_of_observationType (Ty.observationType_substV ν a)]
end

theorem FieldRef.Declared.bind {P C Γ Δ ν t ref} (h : FieldRef.Declared P C Γ t ref)
    (hm : DataImages P Γ Δ ν) : FieldRef.Declared P C Δ (termBind ν t) ref := by
  obtain ⟨ts, cd, a, ht, hc, hd, hn, ha, hw, hs⟩ := h
  refine ⟨bindDataArgs ν ts, cd, a, ht.bind hm, hc, hd, ?_, ha, hw, ?_⟩
  · simpa only [bindDataArgs_length] using hn
  · rw [← Ty.substV_subst_closed hw]
    exact Ty.hasSort_bind hs (SubstEnv.valuesOnly ν)

structure DeclarationImages (P : Program) (C : TypeCtx) (Γ Δ : Ctx) (ν : ObservationEnv) : Prop where
  values : ∀ i a, Γ[i]? = some (some a) → Ordinary a →
    ∀ t, ν i = some t → Term.Declared P C Δ t
  data : DataImages P Γ Δ ν

mutual
  theorem Term.Declared.bind {P C Γ Δ ν t} (h : Term.Declared P C Γ t)
      (hm : DeclarationImages P C Γ Δ ν) : Term.Declared P C Δ (termBind ν t) := by
    cases t with
    | var i =>
      obtain ⟨a, ha, ho⟩ := h
      cases hv : ν i with
      | none => simp [termBind_var, hv, Term.Declared]
      | some t => simpa only [termBind_var, hv, Option.getD_some] using hm.values i a ha ho t hv
    | field ref t => exact ⟨Term.Declared.bind (t := t) h.1 hm, h.2.bind hm.data⟩
    | add a b => exact ⟨Term.Declared.bind (t := a) h.1 hm, Term.Declared.bind (t := b) h.2 hm⟩
    | neg t | scale _ t | measure _ t => exact Term.Declared.bind (t := t) h hm
    | listValue xs | setValue xs | app _ _ xs => exact declaredSlots_bind (xs := xs) h hm
    | mapValue ks vs => exact ⟨declaredSlots_bind (xs := ks) h.1 hm, declaredSlots_bind (xs := vs) h.2 hm⟩
    | dataValue c xs => exact ⟨declaredSlots_bind (xs := xs) h.1 hm, by simpa only [bindSlots_length] using h.2⟩
    | _ => trivial
  theorem declaredSlot_bind {P C Γ Δ ν x} (h : declaredSlot P C Γ x)
      (hm : DeclarationImages P C Γ Δ ν) : declaredSlot P C Δ (slotBind ν x) := by
    cases x with
    | none => trivial
    | some t =>
      cases hv : termBind? ν t with
      | none => simp only [slotBind, hv, declaredSlot]
      | some u =>
        have hh := Term.Declared.bind (t := t) h hm
        simpa only [slotBind, hv, declaredSlot, termBind, Option.getD_some] using hh
  theorem declaredSlots_bind {P C Γ Δ ν xs} (h : declaredSlots P C Γ xs)
      (hm : DeclarationImages P C Γ Δ ν) : declaredSlots P C Δ (bindSlots ν xs) := by
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨declaredSlot_bind (x := x) h.1 hm, declaredSlots_bind (xs := xs) h.2 hm⟩
end

theorem Ty.ordinary_of_dataCore {a : Ty} {d ts} (h : a.norm.core = .data d ts) : Ordinary a := by
  cases a <;> simp_all [Ty.norm, Ty.core, Ordinary]
  case refined a p =>
    apply Ty.ordinary_of_dataCore (a := a)
    simpa only [Ty.core_norm] using h

theorem Ty.dataCore_shiftV_iff (a : Ty) (k c : Nat) (d : DataName) (ts : List Ty) :
    (a.shiftV k c).norm.core = .data d ts ↔
      ∃ us, a.norm.core = .data d us ∧ ts = shiftVTys k c us := by
  rw [Ty.norm_shiftV, Ty.core_shiftV]
  cases hx : a.norm.core <;> simp only [Ty.shiftV,
    Ty.data.injEq] <;> try simp_all
  case data e us =>
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨us, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨vs, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

theorem bindDataArgs_norm (ν : ObservationEnv) (ts : List Ty) :
    Ty.normTys (bindDataArgs ν ts) = bindDataArgs ν ts := by
  rw [bindDataArgs_eq_norm, Ty.normTys_idem]

theorem bindDataArgs_up_shift (ν : ObservationEnv) (ts : List Ty) :
    bindDataArgs (upValues ν) (shiftVTys 1 0 ts) = shiftVTys 1 0 (bindDataArgs ν ts) := by
  simp only [bindDataArgs_eq_norm, shiftVTys_eq_map, substVTys_eq_map, Ty.normTys_eq_map, List.map_map]
  apply List.map_congr_left
  intro a _
  change ((a.shiftV 1 0).rawSubstV (upValues ν)).norm = (a.rawSubstV ν).norm.shiftV 1 0
  rw [Ty.rawSubstV_up, Ty.norm_shiftV]

theorem Ty.ObsFlexible.ordinary {a : Ty} (h : a.ObsFlexible) : Ordinary a := by
  intro b t e he
  have ho : a.observationType = (Ty.cont b t e).observationType := by
    rw [← Ty.observationType_core, he]
  unfold Ty.ObsFlexible at h
  rw [ho] at h
  simp [Ty.observationType] at h

@[simp] theorem Ty.observationType_normCore (a : Ty) : a.norm.core.observationType = a.observationType := by
  rw [Ty.observationType_core, Ty.observationType_norm]

@[simp] theorem Ty.obsFlexible_shiftV (a : Ty) (k c : Nat) : (a.shiftV k c).ObsFlexible ↔ a.ObsFlexible :=
  Ty.obsFlexible_iff_of_observationType (Ty.observationType_shiftV a k c)

theorem Term.shape_lift_extend {Δ : Ctx} {v : Term} {s : «Sort»} (b : Ty) (h : v.Shape Δ s) :
    (termBind (fun j => some (.var (j+1))) v).Shape (Δ.extend b) s := by
  obtain ⟨u, hu, hs⟩ := Term.shape_bind_images (Δ := Δ.extend b) (ν := fun j => some (.var (j+1)))
    (by
      intro j c s hj hc
      refine ⟨.var (j+1), rfl, c.shiftV 1 0, ?_, (Ty.hasSort_shiftV _ _ _ _).mpr hc⟩
      simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map, hj, Option.map_some]) h
  simpa only [termBind, hu, Option.getD_some] using hs

/-- 宣言照合のための、型注釈まで保つ改名。捕捉時に隠す継続は要求しない。 -/
structure DeclarationRenaming (Γ Δ : Ctx) (ξ : Nat → Nat) : Prop where
  lookup : ∀ i a, Γ[i]? = some (some a) → Ordinary a →
    Δ[ξ i]? = some (some (renameTy ξ a))

theorem DeclarationRenaming.images {P C Γ Δ ξ} (h : DeclarationRenaming Γ Δ ξ) :
    DeclarationImages P C Γ Δ (renEnv ξ).values := by
  constructor
  · intro i a hi ho t ht
    cases ht
    exact ⟨renameTy ξ a, h.lookup i a hi ho,
      Ty.ordinary_rawBind ho _ (by intro j; simp [renEnv])⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i a d ts hi hd
      simp only [renEnv_values, termBind_var, Option.getD_some]
      apply Term.HasData.var (h.lookup i a hi (Ty.ordinary_of_dataCore hd))
      simpa only [Ty.rawSubstV_eq_rawBind, renEnv_values, renameTy, renEnv] using Ty.dataCore_substV hd (renEnv ξ).values
    · intro i a s hi hs
      exact ⟨.var (ξ i), by simp [renEnv], renameTy ξ a, h.lookup i a hi hs.ordinary,
        Ty.hasSort_rawBind hs _⟩
    · intro i a hi hf t ht
      simp only [renEnv_values, Option.some.injEq] at ht
      subst t
      refine ⟨ξ i, renameTy ξ a, rfl, h.lookup i a hi hf.ordinary, ?_⟩
      simpa only [Ty.rawSubstV_eq_rawBind, renEnv_values, renameTy, renEnv] using
        Ty.observationType_rawSubstV a (renEnv ξ).values

theorem DeclarationRenaming.outer (Γ : Ctx) (a : Ty) :
    DeclarationRenaming Γ (Γ.extend a) (fun i => i+1) := by
  constructor
  intro i t hi _
  have he : renameTy (fun i => i+1) t = t.shiftV 1 0 := by
    have he : shiftIndex 1 0 = (fun i => i+1) := by funext i; simp [shiftIndex]
    rw [Ty.shiftV_eq_renameTy, he]
  simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map, hi, Option.map_some, he]

theorem bindDataArgs_shift_renaming {ts : List Ty} (hn : Ty.normTys ts = ts) :
    bindDataArgs (renEnv (fun i => i+1)).values ts = shiftVTys 1 0 ts := by
  rw [bindDataArgs_eq_norm]
  have he : substVTys (renEnv (fun i => i+1)).values ts = shiftVTys 1 0 ts := by
    simp only [substVTys_eq_map, shiftVTys_eq_map]
    apply List.map_congr_left
    intro a _
    rw [Ty.rawSubstV_eq_rawBind]
    have he : shiftIndex 1 0 = (fun i => i+1) := by funext i; simp [shiftIndex]
    rw [Ty.shiftV_eq_renameTy, he]
    rfl
  rw [he, Ty.normTys_shiftV, hn]

theorem DeclarationImages.extend {P C Γ Δ ν} (h : DeclarationImages P C Γ Δ ν) (a b : Ty) (ho : Ordinary a → Ordinary b)
    (hb : b.norm.core = (a.rawSubstV ν).norm.core) :
    DeclarationImages P C (Γ.extend a) (Δ.extend b) (upValues ν) := by
  constructor
  · intro i t hi htOrd u hu
    cases i with
    | zero =>
      cases hu
      simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
      cases hi
      exact ⟨b.shiftV 1 0, rfl,
        (Ty.ordinary_shiftV _ _ _).mpr (ho ((Ty.ordinary_shiftV _ _ _).mp htOrd))⟩
    | succ i =>
      simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
      cases hg : Γ[i]? with
      | none => simp [hg] at hi
      | some t => cases t with
        | none => simp [hg] at hi
        | some t =>
          simp only [hg, Option.map_some, Option.some.injEq] at hi
          cases hi
          simp only [upValues, Option.map_eq_some_iff] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          exact Term.Declared.bind (h.values i t hg ((Ty.ordinary_shiftV _ _ _).mp htOrd) v hv)
            (DeclarationRenaming.outer Δ b).images
  · have hob : b.observationType = a.observationType := by
      have hh := congrArg Ty.observationType hb
      simpa only [Ty.observationType_normCore, Ty.observationType_rawSubstV] using hh
    refine ⟨?_, ?_, ?_⟩
    · intro i t d ts hi hd
      cases i with
      | zero =>
        simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi
        obtain ⟨us, he, rfl⟩ := (Ty.dataCore_shiftV_iff a 1 0 d ts).mp hd
        simp only [upValues, termBind_var, Option.getD_some]
        apply Term.HasData.var rfl
        rw [bindDataArgs_up_shift, Ty.norm_shiftV, Ty.core_shiftV, hb, Ty.dataCore_substV he ν]
        rfl
      | succ i =>
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        cases hg : Γ[i]? with
        | none => simp [hg] at hi
        | some t => cases t with
          | none => simp [hg] at hi
          | some t =>
            simp only [hg, Option.map_some, Option.some.injEq] at hi
            cases hi
            obtain ⟨us, he, rfl⟩ := (Ty.dataCore_shiftV_iff t 1 0 d ts).mp hd
            have hh := h.data.data i t d us hg he
            cases hv : ν i with
            | none => simp only [termBind_var, hv, Option.getD_none] at hh; exact False.elim (hh.not_integer rfl)
            | some v =>
              simp only [termBind_var, hv, Option.getD_some] at hh
              have hl := hh.bind (DeclarationRenaming.images (C := C) (DeclarationRenaming.outer Δ b)).data
              rw [bindDataArgs_shift_renaming (bindDataArgs_norm ν us)] at hl
              simpa only [termBind_var, upValues, hv, Option.map_some, Option.getD_some,
                bindDataArgs_up_shift, renEnv_values] using hl
    · intro i t s hi hs
      cases i with
      | zero =>
        simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi
        refine ⟨.var 0, rfl, b.shiftV 1 0, rfl, ?_⟩
        rw [Ty.hasSort_shiftV] at hs ⊢
        change b.sort? = some s
        rw [Ty.sort?_eq_of_observationType hob]; exact hs
      | succ i =>
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        obtain ⟨ot, hot, he⟩ := Option.map_eq_some_iff.mp hi
        cases ot with
        | none => cases he
        | some t' =>
          cases he
          obtain ⟨v, hv, hsh⟩ := h.data.shaped i t' s hot ((Ty.hasSort_shiftV _ _ _ _).mp hs)
          exact ⟨_, by simp only [upValues, hv, Option.map_some], Term.shape_lift_extend b hsh⟩
    · intro i t hi hf u hu
      cases i with
      | zero =>
        simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi
        cases hu
        refine ⟨0, b.shiftV 1 0, rfl, rfl, ?_⟩
        simp only [Ty.observationType_shiftV, hob]
      | succ i =>
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        obtain ⟨ot, hot, he⟩ := Option.map_eq_some_iff.mp hi
        cases ot with
        | none => cases he
        | some t' =>
          cases he
          simp only [upValues, Option.map_eq_some_iff] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          obtain ⟨j, b', rfl, hj, hb'⟩ := h.data.flexible i t' hot ((Ty.obsFlexible_shiftV _ _ _).mp hf) v hv
          refine ⟨j+1, b'.shiftV 1 0, rfl, ?_, by simp only [Ty.observationType_shiftV, hb']⟩
          simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map, hj, Option.map_some]

theorem DeclarationImages.up {P C Γ Δ ν} (h : DeclarationImages P C Γ Δ ν) (a : Ty) :
    DeclarationImages P C (Γ.extend a) (Δ.extend (a.rawSubstV ν)) (upValues ν) :=
  h.extend a (a.rawSubstV ν) (fun ho => (Ty.ordinary_rawSubstV _ _).mpr ho) rfl

@[simp] theorem Ty.rawSubstV_id (a : Ty) : a.rawSubstV (fun i => some (.var i)) = a := by
  rw [Ty.rawSubstV_eq_rawBind]
  exact Ty.rawBind_id a
@[simp] theorem Tel.rawSubstV_id (t : Tel) : Tel.rawSubstV (fun i => some (.var i)) t = t := by
  rw [Tel.rawSubstV_eq_rawBind]
  exact Tel.rawBind_id t

@[simp] theorem bindDataArgs_id (ts : List Ty) : bindDataArgs (fun i => some (.var i)) ts = Ty.normTys ts := by
  rw [bindDataArgs_eq_norm, substVTys_eq_map]
  have he : Ty.rawSubstV (fun i => some (.var i)) = _root_.id := funext Ty.rawSubstV_id
  rw [he, List.map_id]

theorem Ty.dataCore_args_norm {a : Ty} {d ts} (h : a.norm.core = .data d ts) : Ty.normTys ts = ts := by
  have hh := congrArg Ty.norm h
  have hn : a.norm.core.norm = a.norm.core := by
    rw [← Ty.core_norm, Ty.norm_idem]
  rw [hn, h] at hh
  exact (Ty.data.inj hh.symm).2

theorem DeclarationImages.id (P : Program) (C : TypeCtx) (Γ : Ctx) :
    DeclarationImages P C Γ Γ (fun i => some (.var i)) := by
  constructor
  · intro i a hi ho t ht; cases ht; exact ⟨a, hi, ho⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i a d ts hi hd
      rw [bindDataArgs_id, Ty.dataCore_args_norm hd]
      exact .var hi hd
    · intro i a s hi hs; exact ⟨.var i, rfl, a, hi, hs⟩
    · intro i a hi _ t ht; cases ht; exact ⟨i, a, rfl, hi, rfl⟩

mutual
  theorem Pred.Declared.bind {P C Γ Δ ν self p} (h : Pred.Declared P C Γ self p)
      (hm : DeclarationImages P C Γ Δ ν) :
      Pred.Declared P C Δ (self.map (Ty.rawSubstV ν))
        (predBind (match self with | none => ν | some _ => upValues ν) p) := by
    cases self with
    | none =>
      cases p <;> simp only [Pred.Declared] at h <;> simp only [Option.map_none, predBind, Pred.Declared]
      all_goals first
        | trivial
        | exact Term.Declared.bind h hm
        | exact ⟨Term.Declared.bind h.1 hm, Term.Declared.bind h.2 hm⟩
        | exact ⟨Pred.Declared.bind h.1 hm, Pred.Declared.bind h.2 hm⟩
        | exact Pred.Declared.bind h hm
        | skip
      case constructorIs t c =>
        obtain ⟨ht, d, ts, cd, hd, hc, hn⟩ := h
        exact ⟨ht.bind hm, d, bindDataArgs ν ts, cd, hd.bind hm.data, hc, hn⟩
    | some a =>
      have hu := hm.up a
      cases p <;> simp only [Pred.Declared] at h <;> simp only [Option.map_some, predBind, Pred.Declared]
      all_goals first
        | trivial
        | exact Term.Declared.bind h hu
        | exact ⟨Term.Declared.bind h.1 hu, Term.Declared.bind h.2 hu⟩
        | exact ⟨Pred.Declared.bind h.1 hm, Pred.Declared.bind h.2 hm⟩
        | exact Pred.Declared.bind h hm
        | skip
      case constructorIs t c =>
        obtain ⟨ht, d, ts, cd, hd, hc, hn⟩ := h
        exact ⟨ht.bind hu, d, bindDataArgs (upValues ν) ts, cd, hd.bind hu.data, hc, hn⟩
end

mutual
  theorem Ty.Declared.rawSubstV {P C Γ Δ ν a} (h : Ty.Declared P C Γ a)
      (hm : DeclarationImages P C Γ Δ ν) : Ty.Declared P C Δ (a.rawSubstV ν) := by
    cases a with
    | base _ | bytes | «opaque» _ _ | «scoped» _ _ _ | pathBases | scopePattern _ | tvar _ => trivial
    | ctor c => cases c <;> exact h
    | list a | reference a | lazy a | set a | dict _ a => exact Ty.Declared.rawSubstV (a := a) h hm
    | data d as => exact ⟨by simpa only [substVTys_eq_map, List.length_map] using h.1,
        declaredTys_rawSubstV (as := as) h.2 hm⟩
    | external _ as => exact ⟨by simpa only [substVTys_eq_map, List.length_map] using h.1,
        declaredTys_rawSubstV (as := as) h.2 hm⟩
    | tapp _ as => exact ⟨by simpa only [substVTys_eq_map, List.length_map] using h.1, declaredTys_rawSubstV (as := as) h.2 hm⟩
    | dependentFn t => exact Tel.Declared.rawSubstV (t := t) h hm
    | fn ns ps r e => exact ⟨declaredTys_rawSubstV (as := ps) h.1 hm,
        Ty.Declared.rawSubstV (a := r) h.2.1 hm, declaredEff_rawSubstV (e := e) h.2.2 hm⟩
    | cont b t e => exact ⟨Ty.Declared.rawSubstV (a := b) h.1 hm,
        Ty.Declared.rawSubstV (a := t) h.2.1 hm, declaredEff_rawSubstV (e := e) h.2.2 hm⟩
    | map a b => exact ⟨Ty.Declared.rawSubstV (a := a) h.1 hm, Ty.Declared.rawSubstV (a := b) h.2 hm⟩
    | refined a p => exact ⟨Ty.Declared.rawSubstV (a := a) h.1 hm, Pred.Declared.bind h.2 hm⟩
  theorem Tel.Declared.rawSubstV {P C Γ Δ ν t} (h : Tel.Declared P C Γ t)
      (hm : DeclarationImages P C Γ Δ ν) : Tel.Declared P C Δ (Tel.rawSubstV ν t) := by
    cases t with
    | done r e => exact ⟨Ty.Declared.rawSubstV (a := r) h.1 hm, declaredEff_rawSubstV (e := e) h.2 hm⟩
    | param n a t => exact ⟨Ty.Declared.rawSubstV (a := a) h.1 hm, Tel.Declared.rawSubstV (t := t) h.2 (hm.up a)⟩
  theorem declaredTys_rawSubstV {P C Γ Δ ν as} (h : declaredTys P C Γ as)
      (hm : DeclarationImages P C Γ Δ ν) : declaredTys P C Δ (substVTys ν as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.Declared.rawSubstV (a := a) h.1 hm, declaredTys_rawSubstV (as := as) h.2 hm⟩
  theorem declaredEff_rawSubstV {P C Γ Δ ν e} (h : declaredEff P C Γ e)
      (hm : DeclarationImages P C Γ Δ ν) : declaredEff P C Δ (Eff.rawSubstV ν e) := by
    cases e with
    | mk atoms fs => exact declaredTys_rawSubstV (as := fs) h hm
end

theorem Ty.Declared.context {P C Γ Δ a} (h : Ty.Declared P C Γ a)
    (hm : DeclarationImages P C Γ Δ (fun i => some (.var i))) : Ty.Declared P C Δ a := by
  simpa only [Ty.rawSubstV_id] using h.rawSubstV hm

theorem Tel.Declared.context {P C Γ Δ t} (h : Tel.Declared P C Γ t)
    (hm : DeclarationImages P C Γ Δ (fun i => some (.var i))) : Tel.Declared P C Δ t := by
  simpa only [Tel.rawSubstV_id] using h.rawSubstV hm

theorem Pred.Declared.map {P C Γ Δ self other ν p} (h : Pred.Declared P C Γ self p)
    (hm : DeclarationImages P C (Γ.declarationSelf self)
      (Δ.declarationSelf other) ν) :
    Pred.Declared P C Δ other (predBind ν p) := by
  cases p with
  | truth | falsity => trivial
  | eq a b | le a b | lt a b | compare _ _ a b | obsEq _ a b => exact ⟨h.1.bind hm, h.2.bind hm⟩
  | floatClass _ _ a | decimalRepresented a | charactersIn a _ _ | member _ a _ => exact Term.Declared.bind h hm
  | constructorIs a c =>
    obtain ⟨ht, d, ts, cd, hd, hc, hn⟩ := h
    exact ⟨ht.bind hm, d, bindDataArgs ν ts, cd, hd.bind hm.data, hc, hn⟩
  | and p q | or p q => exact ⟨Pred.Declared.map (p := p) h.1 hm, Pred.Declared.map (p := q) h.2 hm⟩
  | not p => exact Pred.Declared.map (p := p) h hm

theorem DeclarationImages.normSelf (P : Program) (C : TypeCtx) (Γ : Ctx) (a : Ty) :
    DeclarationImages P C (Γ.extend a) (Γ.extend a.norm) (fun i => some (.var i)) := by
  have h := (DeclarationImages.id P C Γ).extend a a.norm
    (fun h => (Ty.ordinary_norm _).mpr h) (by simp only [Ty.norm_idem, Ty.rawSubstV_id])
  simpa only [upValues_id] using h

theorem Ty.Declared.dataConstructor {P C Γ a d ts} (h : Ty.Declared P C Γ a)
    (he : a.norm.core = .data d ts) :
    ∃ c cd, P.cons c = some cd ∧ cd.data = d ∧ cd.ntys = ts.length := by
  cases a with
  | refined a p =>
    apply Ty.Declared.dataConstructor (a := a) h.1
    simpa only [Ty.core_norm, Ty.core] using he
  | data name as =>
    obtain ⟨rfl, rfl⟩ := Ty.data.inj he
    obtain ⟨n, hn, hl⟩ := h.1
    obtain ⟨c, cd, hc, hd⟩ := hn.1
    exact ⟨c, cd, hc, hd, (hn.2 c cd hc hd).trans (hl.symm.trans (by simp [Ty.normTys_eq_map]))⟩
  | dependentFn t =>
    simp only [Ty.norm, Ty.core_foldFn] at he
    unfold Ty.foldFn at he
    split at he <;> cases he
  | _ => cases he

private theorem declaredSlots_none {P C Γ} (n : Nat) :
    declaredSlots P C Γ (List.replicate n none) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

/-- 値を一つ落とす置換。落とす変数の像は `o`（無くてもよい）。 -/
def dropOpt (o : Option Term) : ObservationEnv
  | 0 => o
  | i+1 => some (.var i)

theorem dropOpt_shift (o : Option Term) (i : Nat) : dropOpt o (shiftIndex 1 0 i) = some (.var i) := rfl

@[simp] theorem dropOpt_some (t : Term) : dropOpt (some t) = dropValue t := by
  funext i; cases i <;> rfl

private def declSortWitness : «Sort» → Term
  | .integer => .integer 0
  | .character => .character 'a'
  | .float64 => .float64 0
  | .float32 => .float32 0
  | .decimal => .decimal 0 0
  | .boolean => .boolean false
  | .unit => .unitValue
  | .string => .string ""
  | .list => .listValue []
  | .bytes => .bytesValue []
  | .map => .mapValue [] []
  | .set => .setValue []
  | .data => .dataValue "" []
  | .target .path => .targetValue none (.path [])
  | .target .host => .targetValue none (.host (.name []))
  | .target .endpoint => .targetValue none (.endpoint ⟨.name [], 0⟩)

private theorem declSortWitness_shape {P C} (Γ : Ctx) (s : «Sort») (hs : s ≠ .data) :
    (declSortWitness s).Shape Γ s ∧ (declSortWitness s).Declared P C Γ := by
  cases s
  case data => exact absurd rfl hs
  case target k => cases k <;> exact ⟨rfl, trivial⟩
  case map => exact ⟨rfl, trivial, trivial⟩
  all_goals exact ⟨rfl, trivial⟩

private theorem declaredDropWitness {P C Γ a} (h : Ty.Declared P C Γ a) :
    ∃ o : Option Term, (∀ t, o = some t → t.Declared P C Γ) ∧
      (∀ d ts, a.norm.core = .data d ts → ∃ t, o = some t ∧ Term.HasData P Γ t d ts) ∧
      (∀ s, a.HasSort s → ∃ t, o = some t ∧ t.Shape Γ s) ∧
      (a.ObsFlexible → o = none) := by
  classical
  by_cases he : ∃ d ts, a.norm.core = .data d ts
  · obtain ⟨d, ts, he⟩ := he
    obtain ⟨c, cd, hc, hd, hn⟩ := h.dataConstructor he
    have hs : a.HasSort .data := Ty.hasSort_of_dataCore he
    refine ⟨some (.dataValue c (List.replicate cd.args.length none)),
      ?_, ?_, ?_, ?_⟩
    · intro t ht; cases ht; exact ⟨declaredSlots_none _, cd, hc, List.length_replicate⟩
    · intro other us hu
      obtain ⟨rfl, rfl⟩ := Ty.data.inj (he.symm.trans hu)
      exact ⟨_, rfl, .value hc hd hn List.length_replicate (Term.SlotsFit.replicate_none _)⟩
    · intro s hs'
      cases Ty.hasSort_unique hs hs'
      exact ⟨_, rfl, rfl⟩
    · intro hf
      have ho : a.observationType = .data d (observationTypes ts) := by
        rw [← Ty.observationType_normCore, he]; rfl
      unfold Ty.ObsFlexible at hf; rw [ho] at hf; exact hf.elim
  · cases hso : a.sort? with
    | none =>
      refine ⟨none, by simp, ?_, ?_, fun _ => rfl⟩
      · intro d ts hd; exact False.elim (he ⟨d, ts, hd⟩)
      · intro s hs; change a.sort? = some s at hs; rw [hso] at hs; cases hs
    | some s =>
      have hsd : s ≠ .data := by
        rintro rfl
        exact he (Ty.dataCore_of_hasSort_data hso)
      refine ⟨some (declSortWitness s), ?_, ?_, ?_, ?_⟩
      · intro t ht; cases ht; exact (declSortWitness_shape (P := P) (C := C) Γ s hsd).2
      · intro d ts hd; exact False.elim (he ⟨d, ts, hd⟩)
      · intro r hr
        cases Option.some.inj (hso.symm.trans hr)
        exact ⟨_, rfl, (declSortWitness_shape (P := P) (C := C) Γ s hsd).1⟩
      · intro hf
        have hs' : a.observationType.sort? = some s := by rw [Ty.sort?_observationType]; exact hso
        unfold Ty.ObsFlexible at hf
        split at hf <;> simp_all [Ty.sort?]

theorem DeclarationImages.ofDropOpt {P C Γ a} {o : Option Term}
    (ht : ∀ t, o = some t → Term.Declared P C Γ t)
    (hd : ∀ d ts, a.norm.core = .data d ts → ∃ t, o = some t ∧ Term.HasData P Γ t d ts)
    (hs : ∀ s, a.HasSort s → ∃ t, o = some t ∧ t.Shape Γ s)
    (hf : a.ObsFlexible → ∀ t, o = some t →
      ∃ j b, t = .var j ∧ Γ[j]? = some (some b) ∧ b.observationType = a.observationType) :
    DeclarationImages P C (Γ.extend a) Γ (dropOpt o) := by
  have cancel : ∀ us, Ty.normTys us = us → bindDataArgs (dropOpt o) (shiftVTys 1 0 us) = us := by
    intro us hn
    rw [bindDataArgs_eq_norm, substVTys_shift_cancel _ (dropOpt_shift o), hn]
  constructor
  · intro i b hi ho u hu
    cases i with
    | zero => exact ht u hu
    | succ i =>
      cases hu
      simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
      obtain ⟨ob, hb, he⟩ := Option.map_eq_some_iff.mp hi
      cases ob with
      | none => cases he
      | some b => cases he; exact ⟨b, hb, (Ty.ordinary_shiftV _ _ _).mp ho⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i b d ts hi hb
      cases i with
      | zero =>
        cases Option.some.inj hi
        obtain ⟨us, he, rfl⟩ := (Ty.dataCore_shiftV_iff a 1 0 d ts).mp hb
        rw [cancel us (Ty.dataCore_args_norm he)]
        obtain ⟨t, rfl, hh⟩ := hd d us he
        simpa only [termBind_var, dropOpt, Option.getD_some] using hh
      | succ i =>
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        obtain ⟨ob, ho, he⟩ := Option.map_eq_some_iff.mp hi
        cases ob with
        | none => cases he
        | some b =>
          cases he
          obtain ⟨us, he, rfl⟩ := (Ty.dataCore_shiftV_iff b 1 0 d ts).mp hb
          rw [cancel us (Ty.dataCore_args_norm he)]
          simpa only [termBind_var, dropOpt, Option.getD_some] using Term.HasData.var ho he
    · intro i b s hi hb
      cases i with
      | zero =>
        cases Option.some.inj hi
        exact hs s ((Ty.hasSort_shiftV _ _ _ _).mp hb)
      | succ i =>
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        obtain ⟨ob, ho, he⟩ := Option.map_eq_some_iff.mp hi
        cases ob with
        | none => cases he
        | some b => cases he; exact ⟨.var i, rfl, b, ho, (Ty.hasSort_shiftV _ _ _ _).mp hb⟩
    · intro i b hi hb u hu
      cases i with
      | zero =>
        cases Option.some.inj hi
        obtain ⟨j, c, rfl, hj, hc⟩ := hf ((Ty.obsFlexible_shiftV _ _ _).mp hb) u hu
        exact ⟨j, c, rfl, hj, by rw [hc, Ty.observationType_shiftV]⟩
      | succ i =>
        cases hu
        simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
        obtain ⟨ob, ho, he⟩ := Option.map_eq_some_iff.mp hi
        cases ob with
        | none => cases he
        | some b => cases he; exact ⟨i, b, rfl, ho, by rw [Ty.observationType_shiftV]⟩

theorem DeclarationImages.drop {P C Γ a t} (ht : Term.Declared P C Γ t)
    (hd : ∀ d ts, a.norm.core = .data d ts → Term.HasData P Γ t d ts)
    (hs : ∀ s, a.HasSort s → t.Shape Γ s)
    (hf : a.ObsFlexible → ∃ j b, t = .var j ∧ Γ[j]? = some (some b) ∧ b.observationType = a.observationType) :
    DeclarationImages P C (Γ.extend a) Γ (dropValue t) := by
  have h := DeclarationImages.ofDropOpt (P := P) (C := C) (a := a) (o := some t)
    (fun u hu => by cases hu; exact ht) (fun d ts he => ⟨t, rfl, hd d ts he⟩)
    (fun s hs' => ⟨t, rfl, hs s hs'⟩) (fun hfl u hu => by cases hu; exact hf hfl)
  simpa only [dropOpt_some] using h

theorem Ty.Declared.shiftV_rev {P C Γ a b} (h : Ty.Declared P C (Γ.extend b) (a.shiftV 1 0))
    (hb : Ty.Declared P C Γ b) : Ty.Declared P C Γ a := by
  obtain ⟨o, ht, hd, hs, hf⟩ := declaredDropWitness hb
  have hh := h.rawSubstV (DeclarationImages.ofDropOpt ht hd hs (fun hfl t ht' => by rw [hf hfl] at ht'; cases ht'))
  rwa [Ty.substV_shift_cancel _ (dropOpt_shift o)] at hh

theorem declaredTys_shiftV_rev {P C Γ as b} (h : declaredTys P C (Γ.extend b) (shiftVTys 1 0 as))
    (hb : Ty.Declared P C Γ b) : declaredTys P C Γ as := by
  cases as with
  | nil => trivial
  | cons a as => exact ⟨Ty.Declared.shiftV_rev h.1 hb, declaredTys_shiftV_rev h.2 hb⟩

theorem declaredEff_shiftV_rev {P C Γ e b} (h : declaredEff P C (Γ.extend b) (e.shiftV 1 0))
    (hb : Ty.Declared P C Γ b) : declaredEff P C Γ e := by
  cases e; exact declaredTys_shiftV_rev h hb

theorem Ty.declared_of_toTel {P C Γ ns ps r e} (hn : NamesWF ns ps)
    (h : Tel.Declared P C Γ (Ty.toTel ns ps r e)) : Ty.Declared P C Γ (.fn ns ps r e) := by
  induction ns generalizing Γ ps r e with
  | nil => cases ps with
    | nil => exact ⟨trivial, h⟩
    | cons => simp [NamesWF] at hn
  | cons n ns ih => cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hn' : NamesWF ns (shiftVTys 1 0 ps) :=
        ⟨by simpa [NamesWF] using Nat.succ.inj hn.1, hn.2.of_cons⟩
      have hh := ih hn' h.2
      exact ⟨⟨h.1, declaredTys_shiftV_rev hh.1 h.1⟩,
        Ty.Declared.shiftV_rev hh.2.1 h.1, declaredEff_shiftV_rev hh.2.2 h.1⟩

theorem Ty.declared_foldFn {P C Γ t} (h : Tel.Declared P C Γ t) : Ty.Declared P C Γ (Ty.foldFn t) := by
  classical
  by_cases he : ∃ f : FnView, f.toTel = t
  · obtain ⟨f, rfl⟩ := he
    rw [Ty.foldFn_toTel]
    exact Ty.declared_of_toTel f.names_wf h
  · rw [Ty.foldFn_no_view he]; exact h

theorem Pred.Declared.conjuncts {P C Γ self p} (h : Pred.Declared P C Γ self p) :
    ∀ q ∈ p.conjuncts, Pred.Declared P C Γ self q := by
  cases p with
  | truth => intro q hq; cases hq
  | and p q =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact Pred.Declared.conjuncts h.1 r hr
    · exact Pred.Declared.conjuncts h.2 r hr
  | _ => intro q hq; cases List.mem_singleton.mp hq; exact h

theorem Pred.Declared.ofConjuncts {P C Γ self ps} (h : ∀ p ∈ ps, Pred.Declared P C Γ self p) :
    Pred.Declared P C Γ self (Pred.ofConjuncts ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => cases ps with
    | nil => exact h p List.mem_cons_self
    | cons q qs => exact ⟨h p List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem p hr))⟩

theorem Ty.Declared.core {P C Γ a} (h : Ty.Declared P C Γ a) : Ty.Declared P C Γ a.core := by
  cases a with
  | refined a p => exact Ty.Declared.core (a := a) h.1
  | _ => exact h

private theorem declared_coreSelf {P C Γ a p} (h : Pred.Declared P C Γ (some a) p) :
    Pred.Declared P C Γ (some a.core) p := by
  have hm := (DeclarationImages.id P C Γ).extend a a.core
    (fun ho => by simpa only [Ordinary, Ty.core_idem] using ho)
    (by simp only [Ty.core_norm, Ty.core_idem, Ty.rawSubstV_id])
  simpa only [upValues_id, predBind_id] using
    Pred.Declared.map (Δ := Γ) (other := some a.core) h hm

theorem Ty.Declared.predicates {P C Γ a} (h : Ty.Declared P C Γ a) :
    ∀ p ∈ a.refinementPredicates, Pred.Declared P C Γ (some a.core) p := by
  cases a with
  | refined a p =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Ty.Declared.predicates (a := a) h.1 q hq
    · exact Pred.Declared.conjuncts (declared_coreSelf h.2) q hq
  | _ => intro p hp; cases hp

theorem Ty.declared_refineNorm {P C Γ a p} (ha : Ty.Declared P C Γ a) (hp : Pred.Declared P C Γ (some a) p) :
    Ty.Declared P C Γ (a.refineNorm p) := by
  unfold Ty.refineNorm
  cases he : a.refinementPredicates ++ p.conjuncts with
  | nil => exact ha.core
  | cons q qs =>
    refine ⟨ha.core, Pred.Declared.ofConjuncts ?_⟩
    intro r hr
    rw [←he] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ha.predicates r hr
    · exact Pred.Declared.conjuncts (declared_coreSelf hp) r hr

private theorem declaredTys_iff {P C Γ as} : declaredTys P C Γ as ↔ ∀ a ∈ as, Ty.Declared P C Γ a := by
  induction as with
  | nil => simp [declaredTys]
  | cons a as ih => simp only [declaredTys, ih, List.mem_cons, forall_eq_or_imp]

mutual
  theorem Ty.Declared.norm {P C Γ a} (h : Ty.Declared P C Γ a) : Ty.Declared P C Γ a.norm := by
    cases a with
    | base _ | bytes | «opaque» _ _ | «scoped» _ _ _ | pathBases | scopePattern _ | tvar _ => trivial
    | ctor c => cases c <;> exact h
    | list a | reference a | lazy a | set a | dict _ a => exact Ty.Declared.norm (a := a) h
    | data d as => exact ⟨by simpa only [Ty.normTys_eq_map, List.length_map] using h.1, declaredTys_norm (as := as) h.2⟩
    | external _ as => exact ⟨by simpa only [Ty.normTys_eq_map, List.length_map] using h.1,
        declaredTys_norm (as := as) h.2⟩
    | tapp _ as => exact ⟨by simpa only [Ty.normTys_eq_map, List.length_map] using h.1, declaredTys_norm (as := as) h.2⟩
    | dependentFn t => exact Ty.declared_foldFn (Tel.Declared.norm (t := t) h)
    | fn ns ps r e => exact ⟨declaredTys_norm (as := ps) h.1, Ty.Declared.norm (a := r) h.2.1, declaredEff_norm (e := e) h.2.2⟩
    | cont b t e => exact ⟨Ty.Declared.norm (a := b) h.1, Ty.Declared.norm (a := t) h.2.1, declaredEff_norm (e := e) h.2.2⟩
    | map a b => exact ⟨Ty.Declared.norm (a := a) h.1, Ty.Declared.norm (a := b) h.2⟩
    | refined a p =>
      apply Ty.declared_refineNorm (Ty.Declared.norm (a := a) h.1)
      simpa only [predBind_id] using Pred.Declared.map (Δ := Γ) (other := some a.norm) h.2 (DeclarationImages.normSelf P C Γ a)
  theorem Tel.Declared.norm {P C Γ t} (h : Tel.Declared P C Γ t) : Tel.Declared P C Γ (Tel.norm t) := by
    cases t with
    | done r e => exact ⟨Ty.Declared.norm (a := r) h.1, declaredEff_norm (e := e) h.2⟩
    | param n a t => exact ⟨Ty.Declared.norm (a := a) h.1,
        (Tel.Declared.norm (t := t) h.2).context (DeclarationImages.normSelf P C Γ a)⟩
  theorem declaredTys_norm {P C Γ as} (h : declaredTys P C Γ as) : declaredTys P C Γ (Ty.normTys as) := by
    cases as with
    | nil => trivial
    | cons a as => exact ⟨Ty.Declared.norm (a := a) h.1, declaredTys_norm (as := as) h.2⟩
  theorem declaredEff_norm {P C Γ e} (h : declaredEff P C Γ e) : declaredEff P C Γ (Eff.norm e) := by
    cases e with
    | mk atoms fs => exact declaredTys_iff.mpr (fun a ha => declaredTys_iff.mp (declaredTys_norm (as := fs) h) a
        (Order.mem_sortUnique.mp ha))
end

theorem Ty.Declared.bind_values {P C Γ Δ ν a} (h : Ty.Declared P C Γ a)
    (hm : DeclarationImages P C Γ Δ ν) : Ty.Declared P C Δ (a.bind (SubstEnv.valuesOnly ν)) := by
  change Ty.Declared P C Δ (a.rawBind _).norm
  unfold SubstEnv.valuesOnly
  rw [← Ty.rawSubstV_eq_rawBind]
  exact (h.rawSubstV hm).norm

theorem Tel.Declared.bind_values {P C Γ Δ ν t} (h : Tel.Declared P C Γ t)
    (hm : DeclarationImages P C Γ Δ ν) : Tel.Declared P C Δ (Tel.bind (SubstEnv.valuesOnly ν) t) := by
  change Tel.Declared P C Δ (Tel.norm (Tel.rawBind _ t))
  unfold SubstEnv.valuesOnly
  rw [← Tel.rawSubstV_eq_rawBind]
  exact (h.rawSubstV hm).norm

theorem Pred.Declared.bind_values {P C Γ Δ ν a p} (h : Pred.Declared P C Γ (some a) p)
    (hm : DeclarationImages P C Γ Δ ν) :
    Pred.Declared P C Δ (some (a.substV ν)) (predBind (upValues ν) p) := by
  apply Pred.Declared.map h
  exact hm.extend a (a.substV ν) (fun h => Ty.ordinary_bind h _ (by intro i; simp [SubstEnv.valuesOnly]))
    (by simp only [Ty.substV, Ty.bind, SubstEnv.valuesOnly, ← Ty.rawSubstV_eq_rawBind, Ty.norm_idem])


/-! ## 項を変えずに型だけを写すときの欄の合い方 -/

/-- 文脈の sort を保つ写しの下で、項の sort は変わらない。 -/
theorem Term.Shape.mapCtx {Γ Δ : Ctx}
    (h : ∀ (i : Nat) (a : Ty) (s : «Sort»), Γ[i]? = some (some a) → a.HasSort s →
      ∃ b : Ty, Δ[i]? = some (some b) ∧ b.HasSort s) :
    {t : Term} → {s : «Sort»} → t.Shape Γ s → t.Shape Δ s
  | .var i, s, ⟨a, hi, hs⟩ => h i a s hi hs
  | .field _ t, _, ⟨ht, hs⟩ => ⟨Term.Shape.mapCtx h ht, hs⟩
  | .measure _ t, _, ⟨ht, hs⟩ => ⟨Term.Shape.mapCtx h ht, hs⟩
  | .add a b, _, ⟨ha, hb, hs⟩ => ⟨Term.Shape.mapCtx h ha, Term.Shape.mapCtx h hb, hs⟩
  | .neg a, _, ⟨ha, hs⟩ => ⟨Term.Shape.mapCtx h ha, hs⟩
  | .scale _ a, _, ⟨ha, hs⟩ => ⟨Term.Shape.mapCtx h ha, hs⟩
  | .integer _, _, hh | .character _, _, hh | .float64 _, _, hh | .float32 _, _, hh
  | .decimal _ _, _, hh | .boolean _, _, hh | .unitValue, _, hh | .string _, _, hh
  | .listValue _, _, hh | .bytesValue _, _, hh | .mapValue _ _, _, hh | .setValue _, _, hh
  | .dataValue _ _, _, hh | .targetValue _ _, _, hh => hh
  | .app _ _ _, _, hh => hh

/-- 項を変えずに、文脈と欄の型を `F` で写す。変数の型は観測の型が `F` の像と同じものへ移り、
`F` は観測の型の等しさ・sort・sort を持たない固い型を保つ。 -/
structure SlotTypeMap (Γ Δ : Ctx) (F : Ty → Ty) : Prop where
  lookup : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) →
    ∃ b : Ty, Δ[i]? = some (some b) ∧ b.observationType = (F a).observationType
  obs : ∀ a b : Ty, a.observationType = b.observationType → (F a).observationType = (F b).observationType
  sort : ∀ (a : Ty) s, a.HasSort s → (F a).HasSort s
  rigid : ∀ a : Ty, a.sort? = none → ¬ a.ObsFlexible → (F a).sort? = none ∧ ¬ (F a).ObsFlexible

/-- 型を変えずに文脈の型だけを、観測の型を保って写す。 -/
theorem SlotTypeMap.ofObs {Γ Δ : Ctx}
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) →
      ∃ b : Ty, Δ[i]? = some (some b) ∧ b.observationType = a.observationType) :
    SlotTypeMap Γ Δ id :=
  ⟨h, fun _ _ h => h, fun _ _ h => h, fun _ hn hf => ⟨hn, hf⟩⟩

theorem SlotTypeMap.shape {Γ Δ : Ctx} {F : Ty → Ty} (hm : SlotTypeMap Γ Δ F) {t : Term} {s : «Sort»}
    (h : t.Shape Γ s) : t.Shape Δ s :=
  Term.Shape.mapCtx (fun i a s hi hs => by
    obtain ⟨b, hb, ho⟩ := hm.lookup i a hi
    exact ⟨b, hb, by
      change b.sort? = some s
      rw [Ty.sort?_eq_of_observationType ho]; exact hm.sort a s hs⟩) h

theorem SlotTypeMap.sorted {P : Program} {Γ Δ : Ctx} {F : Ty → Ty} {t : Term} {a : Ty} {s : «Sort»} (hm : SlotTypeMap Γ Δ F) (hs : a.HasSort s) (hne : s ≠ .data)
    (hsh : t.Shape Γ s) : Term.SlotFits P Δ t (F a) :=
  .sorted (hm.sort a s hs) hne (hm.shape hsh)

theorem SlotTypeMap.var {P : Program} {Γ Δ : Ctx} {F : Ty → Ty} {x : Nat} {a b : Ty} (hm : SlotTypeMap Γ Δ F) (hx : Γ[x]? = some (some b))
    (ho : b.observationType = a.observationType) : Term.SlotFits P Δ (.var x) (F a) := by
  obtain ⟨b', hb', ho'⟩ := hm.lookup x b hx
  exact .var hb' (ho'.trans (hm.obs _ _ ho))

theorem SlotTypeMap.rigidFits {P : Program} {Γ Δ : Ctx} {F : Ty → Ty} {t : Term} {a : Ty} (hm : SlotTypeMap Γ Δ F) (hn : a.sort? = none)
    (hf : ¬ a.ObsFlexible) : Term.SlotFits P Δ t (F a) :=
  .rigid (hm.rigid a hn hf).1 (hm.rigid a hn hf).2

/-- 記号の結果の型引数の合い方は、sort と data の核を保つ写しの下で保たれる。 -/
theorem ErasedTy.Fits.mapTy {e : ErasedTy} {a : Ty} {F : Ty → Ty} (h : e.Fits a)
    (hs : ∀ (a : Ty) s, a.HasSort s → (F a).HasSort s)
    (hd : ∀ (a : Ty) d us, a.norm.core = .data d us → ∃ vs, (F a).norm.core = .data d vs) :
    e.Fits (F a) := by
  cases e with
  | sort s | list _ | map _ _ | set _ => exact hs _ _ h
  | data d _ => obtain ⟨us, hu⟩ := h; exact hd _ _ _ hu
  | tvar _ | other => trivial

/-- 固い型（sort も、型変数の観測も持たない型）は、型の束縛の下で固いままである。 -/
theorem Ty.rigid_rawBind (θ : SubstEnv) (a : Ty) (hn : a.sort? = none) (hf : ¬ a.ObsFlexible) :
    (a.rawBind θ).sort? = none ∧ ¬ (a.rawBind θ).ObsFlexible := by
  cases a
  case refined a p =>
    have := Ty.rigid_rawBind θ a (by simpa only [Ty.sort?] using hn)
      (by simpa only [Ty.ObsFlexible, Ty.observationType] using hf)
    simpa only [Ty.rawBind, Ty.sort?, Ty.ObsFlexible, Ty.observationType] using this
  case tvar => exact absurd trivial hf
  case tapp => exact absurd trivial hf
  case data => simp [Ty.sort?] at hn
  case base ι => exact ⟨by simpa only [Ty.rawBind] using hn, by simpa only [Ty.rawBind] using hf⟩
  all_goals simp_all [Ty.rawBind, Ty.sort?, Ty.ObsFlexible, Ty.observationType]

theorem Ty.rigid_bind (θ : SubstEnv) {a : Ty} (hn : a.sort? = none) (hf : ¬ a.ObsFlexible) :
    (a.bind θ).sort? = none ∧ ¬ (a.bind θ).ObsFlexible := by
  obtain ⟨h1, h2⟩ := Ty.rigid_rawBind θ a hn hf
  refine ⟨?_, ?_⟩
  · rw [Ty.bind, Ty.sort?_eq_of_observationType (Ty.observationType_norm _)]; exact h1
  · rwa [Ty.bind, Ty.obsFlexible_iff_of_observationType (Ty.observationType_norm _)]

end Benitoite.Release.Refinement
