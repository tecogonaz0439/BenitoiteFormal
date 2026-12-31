import Benitoite.Release.Refinement.TypedMeaningSlots

/-! # 値の意味: 経路の読み

項の経路の読みと、欄の束縛と開いた像の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace TypedMeaning

theorem interpretPath_of_toTerm {v : Val} {t : Term} (ht : v.toTerm? = some t)
    (hc : t.Closed) {rs : List FieldRef} (η : ObservationEnvModel) :
    interpretPath ι η rs t = projectPath rs (t.interpret ι η) := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t v with
  | ind n ih =>
    cases t with
    | field r' t' => exact (toTerm?_not_field ht).elim
    | dataValue c xs =>
      cases rs with
      | nil => exact interpretPath_nil _
      | cons r rs' =>
        by_cases hc2 : c = r.constructor
        · subst hc2
          cases hslot : xs[r.position]? with
          | none =>
            have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by
              intro a ha; simp [hslot] at ha
            have eL : interpretPath ι η (r :: rs') (.dataValue r.constructor xs) =
                some (Observation.default (fieldPathLastResult (r :: rs'))) := by
              simp [interpretPath, interpretPathSlot_eq_none hnone]
            have eR : projectPath (r :: rs')
                ((Term.dataValue r.constructor xs).interpret ι η) =
                some (Observation.default (fieldPathLastResult (r :: rs'))) := by
              cases rs' with
              | nil =>
                simp [projectPath, Term.interpret, Observation.projectField,
                  interpretSlots_lookup, hslot, fieldPathLastResult]
              | cons r2 rs2 =>
                have hproj1 : (Observation.dataValue r.constructor
                    (interpretSlots ι η xs)).projectField r =
                    Observation.default r.result := by
                  simp [Observation.projectField, interpretSlots_lookup, hslot]
                show projectPath (r :: r2 :: rs2)
                  (some (Observation.dataValue r.constructor (interpretSlots ι η xs))) = _
                show projectPath (r2 :: rs2)
                  (some ((Observation.dataValue r.constructor
                    (interpretSlots ι η xs)).projectField r)) = _
                rw [hproj1, projectPath_default (by simp : (r2 :: rs2) ≠ [])]
                rfl
            rw [eL, eR]
          | some slot =>
            cases slot with
            | none =>
              have hnone : ∀ a, xs[r.position]? ≠ some (some a) := by
                intro a ha; simp [hslot] at ha
              have eL : interpretPath ι η (r :: rs') (.dataValue r.constructor xs) =
                  some (Observation.default (fieldPathLastResult (r :: rs'))) := by
                simp [interpretPath, interpretPathSlot_eq_none hnone]
              have eR : projectPath (r :: rs')
                  ((Term.dataValue r.constructor xs).interpret ι η) =
                  some (Observation.default (fieldPathLastResult (r :: rs'))) := by
                cases rs' with
                | nil =>
                  simp [projectPath, Term.interpret, Observation.projectField,
                    interpretSlots_lookup, hslot, fieldPathLastResult]
                | cons r2 rs2 =>
                  have hproj1 : (Observation.dataValue r.constructor
                      (interpretSlots ι η xs)).projectField r =
                      Observation.default r.result := by
                    simp [Observation.projectField, interpretSlots_lookup, hslot]
                  show projectPath (r :: r2 :: rs2)
                    (some (Observation.dataValue r.constructor (interpretSlots ι η xs))) = _
                  show projectPath (r2 :: rs2)
                    (some ((Observation.dataValue r.constructor
                      (interpretSlots ι η xs)).projectField r)) = _
                  rw [hproj1, projectPath_default (by simp : (r2 :: rs2) ≠ [])]
                  rfl
              rw [eL, eR]
            | some a =>
              obtain ⟨w, hw⟩ := toTerm_slot_exists ht hslot
              have ha_closed : a.Closed := varsInSlots_slot hc hslot
              have hIH : interpretPath ι η rs' a = projectPath rs' (a.interpret ι η) :=
                ih (sizeOf a) (by
                  have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                  simp at hlt hn; omega) hw ha_closed rfl
              have hInt : a.interpret ι η = a.observe η := toTerm_interpret hw η
              obtain ⟨o, ho⟩ := value_observe_some hw ha_closed η
              have hprojo : (interpretSlots ι η xs)[r.position]? = some (some o) := by
                simp [interpretSlots_lookup, hslot, hInt, ho]
              by_cases hsort : o.sort = r.result
              · have haint : a.interpret ι η = some o := by rw [hInt, ho]
                have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                    some (interpretPath ι η rs' a) :=
                  interpretPathSlot_lookup_cons_of_sort_eq hslot haint hsort
                have hproj1 : (Observation.dataValue r.constructor
                    (interpretSlots ι η xs)).projectField r = o := by
                  simp [Observation.projectField, hprojo, hsort]
                show interpretPath ι η (r :: rs') (.dataValue r.constructor xs) =
                  projectPath (r :: rs')
                    ((Term.dataValue r.constructor xs).interpret ι η)
                simp only [interpretPath, hslot']
                show interpretPath ι η rs' a =
                  projectPath (r :: rs')
                    (some (Observation.dataValue r.constructor (interpretSlots ι η xs)))
                show interpretPath ι η rs' a =
                  projectPath rs'
                    (some ((Observation.dataValue r.constructor
                      (interpretSlots ι η xs)).projectField r))
                rw [hproj1, hIH, haint]
              · have haint : a.interpret ι η = some o := by rw [hInt, ho]
                have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
                    some (some (Observation.default (fieldPathLastResult (r :: rs')))) :=
                  interpretPathSlot_lookup_cons_of_sort_ne hslot haint hsort
                have hproj1 : (Observation.dataValue r.constructor
                    (interpretSlots ι η xs)).projectField r =
                    Observation.default r.result := by
                  simp [Observation.projectField, hprojo, hsort]
                show interpretPath ι η (r :: rs') (.dataValue r.constructor xs) =
                  projectPath (r :: rs')
                    ((Term.dataValue r.constructor xs).interpret ι η)
                simp only [interpretPath, hslot']
                show some (Observation.default (fieldPathLastResult (r :: rs'))) =
                  projectPath rs'
                    (some ((Observation.dataValue r.constructor
                      (interpretSlots ι η xs)).projectField r))
                rw [hproj1]
                cases rs' with
                | nil => rfl
                | cons r2 rs2 =>
                  rw [projectPath_default (by simp : (r2 :: rs2) ≠ [])]
                  rfl
        · have eL : interpretPath ι η (r :: rs') (.dataValue c xs) =
              some (Observation.default (fieldPathLastResult (r :: rs'))) := by
            simp [interpretPath, hc2]
          have eR : projectPath (r :: rs') ((Term.dataValue c xs).interpret ι η) =
              some (Observation.default (fieldPathLastResult (r :: rs'))) := by
            cases rs' with
            | nil =>
              simp [projectPath, Term.interpret, Observation.projectField, hc2,
                fieldPathLastResult]
            | cons r2 rs2 =>
              have hproj1 : (Observation.dataValue c (interpretSlots ι η xs)).projectField r =
                  Observation.default r.result := by
                simp [Observation.projectField, hc2]
              show projectPath (r :: r2 :: rs2)
                (some (Observation.dataValue c (interpretSlots ι η xs))) = _
              show projectPath (r2 :: rs2)
                (some ((Observation.dataValue c (interpretSlots ι η xs)).projectField r)) = _
              rw [hproj1, projectPath_default (by simp : (r2 :: rs2) ≠ [])]
              rfl
          rw [eL, eR]
    | _ =>
      exact interpretPath_other (by intro r' t' heq; cases heq)
        (by intro c xs heq; cases heq) rs

private theorem interpretPath_eq_of_view_some_value {v : Val} {t : Term}
    (ht : v.toTerm? = some t) (hc : t.Closed) {η : ObservationEnvModel}
    {rs : List FieldRef} {o : Observation} (hv : dataSeeView ι η rs t = some o) :
    interpretPath ι η rs t = some o := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing rs t v o with
  | ind n ih =>
    cases t with
    | field r' t' => exact (toTerm?_not_field ht).elim
    | dataValue c xs =>
      cases rs with
      | nil =>
        have hdata : ∀ (a : Term), (some a) ∈ xs → dataViewG ι η a = a.observe η := by
          intro a ha
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
          obtain ⟨w, hw⟩ := toTerm_slot_exists ht hi
          exact dataViewG_of_toTerm hw
        have hslots : dataViewSlots ι η xs = observeSlots η xs := by
          clear ht hn hc hv
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            cases x with
            | none =>
              simp only [dataViewSlots, observeSlots]
              exact congrArg _ (ihx (fun a ha => hdata a (List.mem_cons_of_mem _ ha)))
            | some a =>
              have hhead_data : dataViewG ι η a = a.observe η := hdata a (by simp)
              have hhead : (match dataSeeView ι η [] a with
                  | some o => some o
                  | none => a.interpret ι η) = a.observe η := by
                cases hva : dataSeeView ι η [] a with
                | some oa =>
                  have h1 : a.observe η = some oa := by
                    rw [← hhead_data]
                    simp [dataViewG, hva]
                  simp [hva, h1]
                | none =>
                  have h1 : a.interpret ι η = a.observe η := by
                    rw [← hhead_data]
                    simp [dataViewG, hva]
                  simp [hva, h1]
              simp only [dataViewSlots, observeSlots]
              congr 1
              exact ihx (fun a' ha' => hdata a' (List.mem_cons_of_mem _ ha'))
        have ho : o = .dataValue c (dataViewSlots ι η xs) := by
          simpa [dataSeeView] using hv.symm
        have hIS : interpretSlots ι η xs = observeSlots η xs :=
          interpretSlots_eq_observeSlots_of_valueForm η (Val.toTerm?_valueForm ht)
        rw [interpretPath_nil]
        simp [Term.interpret, ho, hslots, hIS]
      | cons r rs' =>
        obtain ⟨hc2, a, o', hslot, hview, hs, ho'⟩ :=
          dataSeeView_cons_dataValue_some (ι := ι) hv
        obtain ⟨w, hw⟩ := toTerm_slot_exists ht hslot
        have ha_closed : a.Closed := varsInSlots_slot hc hslot
        have hIH : interpretPath ι η rs' a = some o' :=
          ih (sizeOf a) (by
            have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
            simp at hlt hn; omega) hw ha_closed hview rfl
        have haint_sort : ∀ y, a.interpret ι η = some y → y.sort = r.result := by
          intro y hy
          have hys : y.sort = .data :=
            interpret_sort_data_of_dataSeeView_some hview hy
          have hos : o'.sort = .data :=
            (dataSeeView_some_sort_and_result (ι := ι) hview).1
          exact (hys.trans hos.symm).trans hs
        cases ha : a.interpret ι η with
        | none =>
          obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hview
          obtain ⟨x0, hx0, -⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hoa
          rw [interpretPath_nil, ha] at hx0
          cases hx0
        | some y =>
          have hy := haint_sort y ha
          have hslot' : interpretPathSlot ι η (r :: rs') xs r.position =
              some (interpretPath ι η rs' a) :=
            interpretPathSlot_lookup_cons_of_sort_eq hslot ha hy
          simp [interpretPath, hc2, hslot', hIH, ho']
    | _ => cases rs <;> simp [dataSeeView] at hv

theorem bindSlots_lookup_at (ν : ObservationEnv) (xs : List (Option Term))
    (i : Nat) :
    (bindSlots ν xs)[i]? = xs[i]?.map (slotBind ν) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases x <;> cases i <;> simp [bindSlots, slotBind, slotBind, ih]

theorem self_field {P B Ψ Q C Φ v a t η}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (valid : P.VarianceValid)
    (ht : v.toTerm? = some t) (hc : t.Closed) (r : FieldRef)
    (hd : r.Declared P C (Ctx.extend [] a) (.var 0)) :
    (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v) := by
  have hmodel := openObservation ht hc η
  have hval := (toTerm_interpret (ι := ι) ht η).trans hmodel
  cases t
  case' dataValue c xs =>
    have hIS : interpretSlots ι η xs = observeSlots η xs :=
      interpretSlots_eq_observeSlots_of_valueForm η (Val.toTerm?_valueForm ht)
    simp only [Term.observe] at hmodel
    by_cases he : c = r.constructor
    · subst he
      cases hi : xs[r.position]? with
      | none =>
        have hslot : interpretPathSlot ι η [r] xs r.position = none :=
          interpretPathSlot_eq_none (by intro a ha; simp [hi] at ha)
        simp [Term.interpret, interpretPath, hslot, projectPath, Observation.projectField, ← hmodel,
          observeSlots_lookup, hi, fieldPathLastResult, hIS]
      | some slot =>
        cases slot with
        | none =>
          have hslot : interpretPathSlot ι η [r] xs r.position = none :=
            interpretPathSlot_eq_none (by intro a ha; simp [hi] at ha)
          simp [Term.interpret, interpretPath, hslot, projectPath, Observation.projectField, ← hmodel,
            observeSlots_lookup, hi, fieldPathLastResult, hIS]
        | some argument =>
          obtain ⟨o, ho, hsort⟩ := self_slot_observed hv valid hd ht hi η
          have hoi : argument.interpret ι η = some o :=
            (Term.interpret_eq_observe_of_valueForm η
              (valueFormSlots_lookup (Val.toTerm?_valueForm ht) hi)).trans ho
          have hL : interpretPath ι η [r] (Term.dataValue r.constructor xs) =
              argument.interpret ι η :=
            Term.interpret_constructed_field rfl hi hoi hsort
          have hR : interpretPath ι (selfModel η v) [r] (Term.var 0) = some o := by
            simp only [interpretPath]
            rw [← hmodel]
            simp [projectPath, Observation.projectField, observeSlots_lookup, hi, ho, hsort]
          simp only [Term.interpret]
          rw [hL, hR, hoi]
    · simp [Term.interpret, interpretPath, projectPath, Observation.projectField, ← hmodel, he, fieldPathLastResult,
        hIS]
  all_goals
    simp only [interpretPath, Term.interpret, ← hval]
    try exact (toTerm?_not_field ht).elim

def openImage (t : Term) : ObservationEnv
  | 0 => some t
  | i+1 => some (.var i)

private theorem openImage_observes {v : Val} {t : Term} (ht : v.toTerm? = some t)
    (hc : t.Closed) (η : ObservationEnvModel) :
    ∀ i, ∃ u, openImage t i = some u ∧ u.observe η = selfModel η v i := by
  intro i
  cases i with
  | zero => exact ⟨t, rfl, openObservation ht hc η⟩
  | succ i => exact ⟨.var i, rfl, rfl⟩

theorem openSlot_bind {t u : Term} {v : Val} {η : ObservationEnvModel}
    (ht : v.toTerm? = some t) (hc : t.Closed) :
    termBind? (openImage t) u = some (termBind (openImage t) u) := by
  obtain ⟨x, hx, _⟩ := bridge_observe u (openImage t) η (selfModel η v) (openImage_observes ht hc η)
  simp [termBind, hx]

theorem interpretPath_eq_of_view_some_none {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) (rs : List FieldRef)
    (o : Observation)
    (hv : dataSeeView ι η rs (termBind (openImage t) u) = some o)
    (hvnone : dataSeeView ι (selfModel η v) rs u = none) :
    interpretPath ι η rs (termBind (openImage t) u) = some o := by
  generalize hn : sizeOf u = n
  induction n using Nat.strongRecOn generalizing rs o u with
  | ind n ih =>
    cases u with
    | var i =>
      cases i with
      | zero =>
        have hbind : termBind (openImage t) (.var 0) = t := by simp [openImage]
        rw [hbind] at hv ⊢
        exact interpretPath_eq_of_view_some_value ht hc hv
      | succ n =>
        simp [openImage] at hv
        cases rs <;> simp [dataSeeView] at hv
    | field r' u' =>
      simp only [termBind_field, dataSeeView] at hv hvnone
      simp only [termBind_field, interpretPath]
      exact ih (sizeOf u') (by simp at hn; omega) u' hu.1 (r' :: rs) o hv hvnone rfl
    | dataValue c xs =>
      cases rs with
      | nil => simp [dataSeeView] at hvnone
      | cons r rs' =>
        simp only [termBind_dataValue] at hv ⊢
        obtain ⟨hc2, aBind, o', hslotB, hviewB, hs, ho'⟩ :=
          dataSeeView_cons_dataValue_some (ι := ι) hv
        cases hslot : xs[r.position]? with
        | none => simp [bindSlots_lookup_at, hslot] at hslotB
        | some slot =>
          cases slot with
          | none => simp [bindSlots_lookup_at, slotBind, hslot] at hslotB
          | some slotTerm =>
            have haBind : aBind = termBind (openImage t) slotTerm := by
              have h1 : slotBind (openImage t) (some slotTerm) = some aBind := by
                have h2 := hslotB
                rw [bindSlots_lookup_at, hslot] at h2
                simpa using h2
              have h3 : slotBind (openImage t) (some slotTerm) =
                  some (termBind (openImage t) slotTerm) := by
                simp only [slotBind]
                exact openSlot_bind (η := η) ht hc
              rw [h3] at h1
              exact (Option.some.inj h1).symm
            subst haBind
            cases hviewS : dataSeeView ι (selfModel η v) rs' slotTerm with
            | none =>
              have ha_decl : Term.Declared P C (Ctx.extend [] a) slotTerm :=
                declaredSlots_slot hu.1 hslot
              have hIH : interpretPath ι η rs' (termBind (openImage t) slotTerm) = some o' :=
                ih (sizeOf slotTerm) (by
                have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
                simp at hlt hn; omega) slotTerm ha_decl rs' o' hviewB hviewS rfl
              have haint_sort : ∀ y, (termBind (openImage t) slotTerm).interpret ι η = some y →
                  y.sort = r.result := by
                intro y hy
                have hys : y.sort = .data :=
                  interpret_sort_data_of_dataSeeView_some hviewB hy
                have hos : o'.sort = .data :=
                  (dataSeeView_some_sort_and_result (ι := ι) hviewB).1
                exact (hys.trans hos.symm).trans hs
              cases ha : (termBind (openImage t) slotTerm).interpret ι η with
              | none =>
                obtain ⟨oa, hoa⟩ := dataSeeView_prefix_some (ι := ι) (rs₀ := []) hviewB
                obtain ⟨x0, hx0, -⟩ := interpretPath_some_of_dataSeeView_some (ι := ι) hoa
                rw [interpretPath_nil, ha] at hx0
                cases hx0
              | some y =>
                have hy := haint_sort y ha
                have hslot' : interpretPathSlot ι η (r :: rs') (bindSlots (openImage t) xs)
                    r.position =
                    some (interpretPath ι η rs' (termBind (openImage t) slotTerm)) :=
                  interpretPathSlot_lookup_cons_of_sort_eq hslotB ha hy
                simp [interpretPath, hc2, hslot', hIH, ho']
            | some o'' =>
              have hosB : o'.sort = .data :=
                (dataSeeView_some_sort_and_result (ι := ι) hviewB).1
              have hosS : o''.sort = .data :=
                (dataSeeView_some_sort_and_result (ι := ι) hviewS).1
              have hseq : o''.sort = r.result := (hosS.trans hosB.symm).trans hs
              have hsome : dataSeeView ι (selfModel η v) (r :: rs') (.dataValue c xs) =
                  some o'' := by
                simp [dataSeeView, hc2, dataViewSlot_lookup, hslot, hviewS, hseq]
              rw [hsome] at hvnone
              cases hvnone
    | _ =>
      cases rs <;> simp [termBind, termBind?, dataSeeView] at hv

end TypedMeaning
end
end Benitoite.Release.Refinement
