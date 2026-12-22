import Benitoite.Release.Refinement.RefinementObservation

namespace Benitoite.Release.Refinement

mutual
  theorem Term.observe_rename_model (t : Term) (f : Nat → Nat) (η : ObservationEnvModel) :
      ((termBind? (fun i => some (.var (f i))) t).getD (.integer 0)).observe η =
        t.observe (fun i => η (f i)) := by
    cases t with
    | app symbol sig args =>
      simp only [termBind?, Option.getD_some, Term.observe_app]
      cases symbol with
      | builtin b =>
        cases sig with
        | mk arguments result resultData typeArgs =>
          cases result with
          | fixed s =>
            simp [observeApp, observeAppArgs_rename_model η arguments args f]
          | tvar i | unobserved => rfl
      | defined name | param index => rfl
    | _ =>
      simp only [termBind?, Option.getD_some, Term.observe]
      all_goals first
        | rfl
        | simp only [Term.observe_rename_model, observeSlots_rename_model]
  theorem observeAppArgs_rename_model (η : ObservationEnvModel) (ss : List SortSlot)
      (xs : List (Option Term)) (f : Nat → Nat) :
      observeAppArgs η ss (bindSlots (fun i => some (.var (f i))) xs) =
        observeAppArgs (fun i => η (f i)) ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, observeAppArgs]
        rw [observeAppArgs_rename_model η ss.tail xs f]
      | some t =>
        simp only [bindSlots, slotBind, termBind?_renaming, observeAppArgs]
        simp only [termBind]
        rw [Term.observe_rename_model t f η]
        simp only [observeAppArgs_rename_model η ss.tail xs f]
  theorem observeSlots_rename_model (xs : List (Option Term)) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      observeSlots η (bindSlots (fun i => some (.var (f i))) xs) =
        observeSlots (fun i => η (f i)) xs := by
    cases xs with
    | nil => rfl
    | cons x xs => cases x with
      | none => simp only [bindSlots,slotBind,observeSlots]; rw [observeSlots_rename_model]
      | some t =>
        simp only [bindSlots,slotBind,termBind?_renaming,observeSlots]
        simp only [termBind]
        rw [Term.observe_rename_model,observeSlots_rename_model]
end

mutual
  theorem Term.interpret_rename_model (t : Term) (f : Nat → Nat) (η : ObservationEnvModel) :
      ((termBind? (fun i => some (.var (f i))) t).getD (.integer 0)).interpret ι η =
        t.interpret ι (fun i => η (f i)) := by
    cases t
    case field r t =>
      show interpretPath ι η [r] (termBind (fun i => some (.var (f i))) t) =
        interpretPath ι (fun i => η (f i)) [r] t
      exact interpretPath_rename_model [r] t f η
    all_goals
      simp only [termBind?, Option.getD_some, Term.interpret] <;>
        first | rfl | simp only [Term.interpret_rename_model, interpretSlots_rename_model,
          symArgs_rename_model]
  termination_by structural t

  theorem symArgs_rename_model (ss : List SortSlot) (xs : List (Option Term)) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      symArgs ι η ss (bindSlots (fun i => some (.var (f i))) xs) =
        symArgs ι (fun i => η (f i)) ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, symArgs]
        rw [symArgs_rename_model ss.tail xs f η]
      | some t =>
        simp only [bindSlots, slotBind, termBind?_renaming, symArgs]
        simp only [termBind]
        rw [Term.interpret_rename_model t f η, symArgs_rename_model ss.tail xs f η]
  termination_by structural xs

  theorem interpretSlots_rename_model (xs : List (Option Term)) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      interpretSlots ι η (bindSlots (fun i => some (.var (f i))) xs) =
        interpretSlots ι (fun i => η (f i)) xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, interpretSlots]
        rw [interpretSlots_rename_model xs f η]
      | some t =>
        simp only [bindSlots, slotBind, termBind?_renaming, interpretSlots]
        simp only [termBind]
        rw [Term.interpret_rename_model t f η, interpretSlots_rename_model xs f η]
  termination_by structural xs

  private theorem interpretFieldSlot_rename_model (xs : List (Option Term)) (i : Nat)
      (f : Nat → Nat) (η : ObservationEnvModel) :
      interpretFieldSlot ι η (bindSlots (fun j => some (.var (f j))) xs) i =
        interpretFieldSlot ι (fun j => η (f j)) xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => rfl
        | succ i => simpa only [bindSlots, slotBind, interpretFieldSlot] using
            interpretFieldSlot_rename_model xs i f η
      | some t =>
        simp only [bindSlots, slotBind, termBind?_renaming]
        cases i with
        | zero =>
          simp only [interpretFieldSlot, termBind]
          rw [Term.interpret_rename_model]
        | succ i => simpa only [interpretFieldSlot] using interpretFieldSlot_rename_model xs i f η
  termination_by structural xs

  theorem interpretPath_rename_model (rs : List FieldRef) (t : Term) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      interpretPath ι η rs (termBind (fun i => some (.var (f i))) t) =
        interpretPath ι (fun i => η (f i)) rs t := by
    cases t with
    | field r t =>
      simp only [termBind_field, interpretPath]
      exact interpretPath_rename_model (r :: rs) t f η
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [termBind_dataValue, interpretPath, interpretSlots_rename_model]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [termBind_dataValue, interpretPath, hc, ↓reduceIte,
            interpretPathSlot_rename_model]
        · simp [termBind_dataValue, interpretPath, hc]
    | add a b =>
      simp only [termBind_add, interpretPath]
      rw [show (termBind (fun i => some (.var (f i))) a).interpret ι η =
          a.interpret ι (fun i => η (f i)) from Term.interpret_rename_model a f η,
        show (termBind (fun i => some (.var (f i))) b).interpret ι η =
          b.interpret ι (fun i => η (f i)) from Term.interpret_rename_model b f η]
    | measure m t =>
      simp only [termBind_measure, interpretPath]
      rw [show (termBind (fun i => some (.var (f i))) t).interpret ι η =
        t.interpret ι (fun i => η (f i)) from Term.interpret_rename_model t f η]
    | neg a =>
      simp only [termBind_neg, interpretPath]
      rw [show (termBind (fun i => some (.var (f i))) a).interpret ι η =
        a.interpret ι (fun i => η (f i)) from Term.interpret_rename_model a f η]
    | scale c a =>
      simp only [termBind_scale, interpretPath]
      rw [show (termBind (fun i => some (.var (f i))) a).interpret ι η =
        a.interpret ι (fun i => η (f i)) from Term.interpret_rename_model a f η]
    | var i =>
      simp only [termBind_var, interpretPath, Option.getD_some]
    | listValue xs =>
      simp only [termBind_listValue, interpretPath, interpretSlots_rename_model]
    | setValue xs =>
      simp only [termBind_setValue, interpretPath, interpretSlots_rename_model]
    | mapValue ks vs =>
      simp only [termBind_mapValue, interpretPath, interpretSlots_rename_model]
    | app g sig xs =>
      simp only [termBind_app, interpretPath, symArgs_rename_model]
    | _ => rfl
  termination_by structural t

  private theorem interpretPathSlot_rename_model (rs : List FieldRef)
      (xs : List (Option Term)) (i : Nat) (f : Nat → Nat) (η : ObservationEnvModel) :
      interpretPathSlot ι η rs (bindSlots (fun j => some (.var (f j))) xs) i =
        interpretPathSlot ι (fun j => η (f j)) rs xs i := by
    cases xs with
    | nil => simp only [bindSlots, interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp only [bindSlots, slotBind, interpretPathSlot]
        | succ i => simpa only [bindSlots, slotBind, interpretPathSlot] using
            interpretPathSlot_rename_model rs xs i f η
      | some a =>
        cases i with
        | zero =>
          simp only [bindSlots, slotBind, termBind?_renaming, interpretPathSlot]
          cases rs with
          | nil =>
            exact congrArg some (Term.interpret_rename_model a f η)
          | cons r rs =>
            have hplain : (termBind (fun i => some (.var (f i))) a).interpret ι η =
                a.interpret ι (fun j => η (f j)) :=
              Term.interpret_rename_model a f η
            have hpath : interpretPath ι η rs (termBind (fun i => some (.var (f i))) a) =
                interpretPath ι (fun j => η (f j)) rs a :=
              interpretPath_rename_model rs a f η
            cases ha : (termBind (fun i => some (.var (f i))) a).interpret ι η with
            | none =>
              have ha2 : a.interpret ι (fun j => η (f j)) = none :=
                hplain.symm.trans ha
              simp [interpretPathSlot, ha, ha2, hpath]
            | some y =>
              have ha2 : a.interpret ι (fun j => η (f j)) = some y :=
                hplain.symm.trans ha
              by_cases hy : y.sort = r.result <;> simp [interpretPathSlot, ha, ha2, hy, hpath]
        | succ i => simpa only [bindSlots, slotBind, interpretPathSlot] using
            interpretPathSlot_rename_model rs xs i f η
  termination_by structural xs
end


mutual
  theorem dataSeeView_rename_model (rs : List FieldRef) (t : Term) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      dataSeeView ι η rs (termBind (fun i => some (.var (f i))) t) =
        dataSeeView ι (fun i => η (f i)) rs t := by
    cases t with
    | field r t =>
      simp only [termBind_field, dataSeeView]
      exact dataSeeView_rename_model (r :: rs) t f η
    | dataValue c xs =>
      cases rs with
      | nil =>
        simp only [termBind_dataValue, dataSeeView, dataViewSlots_rename_model]
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [termBind_dataValue, dataSeeView, hc, ↓reduceIte,
            dataViewSlot_rename_model]
        · simp [termBind_dataValue, dataSeeView, hc]
    | _ => cases rs <;> rfl
  termination_by structural t

  theorem dataViewSlots_rename_model (xs : List (Option Term)) (f : Nat → Nat)
      (η : ObservationEnvModel) :
      dataViewSlots ι η (bindSlots (fun j => some (.var (f j))) xs) =
        dataViewSlots ι (fun j => η (f j)) xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, dataViewSlots]
        rw [dataViewSlots_rename_model]
      | some t =>
        have hInt : (termBind (fun i => some (.var (f i))) t).interpret ι η =
            t.interpret ι (fun i => η (f i)) := Term.interpret_rename_model t f η
        simp only [bindSlots, slotBind, termBind?_renaming, dataViewSlots]
        rw [dataSeeView_rename_model, hInt, dataViewSlots_rename_model]
  termination_by structural xs

  theorem dataViewSlot_rename_model (rs : List FieldRef) (xs : List (Option Term))
      (i : Nat) (f : Nat → Nat) (η : ObservationEnvModel) :
      dataViewSlot ι η rs (bindSlots (fun j => some (.var (f j))) xs) i =
        dataViewSlot ι (fun j => η (f j)) rs xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero =>
        cases x with
        | none => rfl
        | some a =>
          simp only [bindSlots, slotBind, termBind?_renaming, dataViewSlot]
          exact dataSeeView_rename_model rs a f η
      | succ i =>
        cases x <;> simpa only [bindSlots, slotBind, dataViewSlot] using
          dataViewSlot_rename_model rs xs i f η
  termination_by structural xs
end

theorem dataViewG_rename_model (t : Term) (f : Nat → Nat) (η : ObservationEnvModel) :
    dataViewG ι η (termBind (fun i => some (.var (f i))) t) =
      dataViewG ι (fun i => η (f i)) t := by
  have hInt : (termBind (fun i => some (.var (f i))) t).interpret ι η =
      t.interpret ι (fun i => η (f i)) := Term.interpret_rename_model t f η
  cases hv : dataSeeView ι η [] (termBind (fun i => some (.var (f i))) t) with
  | none =>
    have hv' : dataSeeView ι (fun i => η (f i)) [] t = none := by
      rw [← dataSeeView_rename_model]
      exact hv
    simp [dataViewG, hv, hv', hInt]
  | some o =>
    have hv' : dataSeeView ι (fun i => η (f i)) [] t = some o := by
      rw [← dataSeeView_rename_model]
      exact hv
    simp [dataViewG, hv, hv']

theorem dataSeeG_rename_model (t : Term) (f : Nat → Nat) (η : ObservationEnvModel) :
    dataSeeG ι η (termBind (fun i => some (.var (f i))) t) =
      dataSeeG ι (fun i => η (f i)) t := by
  simp only [dataSeeG, dataViewG_rename_model]

theorem Pred.interpret_rename_model (p : Pred) (f : Nat → Nat) (η : ObservationEnvModel) :
    (predBind (fun i => some (.var (f i))) p).interpret ι η = p.interpret ι (fun i => η (f i)) := by
  cases p with
  | and p q | or p q => simp only [predBind,Pred.interpret,Pred.interpret_rename_model]
  | not p => simp only [predBind,Pred.interpret,Pred.interpret_rename_model]
  | obsEq _ a b =>
    simp only [predBind,Pred.interpret,Pred.atomValue,dataSeeG_rename_model]
    simp only [observeAs,termBind,Term.interpret_rename_model]
  | _ => simp only [predBind,Pred.interpret,Pred.atomValue,integerAs,observeAs,termBind,Term.interpret_rename_model] <;> rfl

theorem Pred.interpret_lift_self (p : Pred) (η : ObservationEnvModel) (v : Val) :
    p.lift.interpret ι (selfModel η v) = p.interpret ι η := by
  simpa only [Pred.lift,Pred.shiftV,shiftIndex,Nat.not_lt_zero,↓reduceIte,Nat.add_comm,selfModel]
    using p.interpret_rename_model (fun i => i+1) (selfModel η v)

end Benitoite.Release.Refinement
