import Benitoite.Release.Refinement.ObservationOrder
import Benitoite.Release.Refinement.Subst

namespace Benitoite.Release.Refinement

noncomputable def selfObservation (v : Val) : Option Observation :=
  v.toTerm?.bind (Term.observe (fun _ => none))
noncomputable def selfModel (η : ObservationEnvModel) (v : Val) : ObservationEnvModel :=
  fun | 0 => selfObservation v | i+1 => η i
noncomputable def RefinementPossible (p : Pred) (v : Val) : Prop :=
  p.evalWith (selfModel (fun _ => none) v) ≠ some false

mutual
  /-- 公開の値の項は値の形である。 -/
  theorem PublicTree.toTerm_valueForm : ∀ t : ScopePublic.PublicTree, t.toTerm.ValueForm
    | .text _ | .integer _ | .bytes _ | .none _ => by
      simp [ScopePublic.PublicTree.toTerm, Term.ValueForm, valueFormSlots]
    | .list _ xs => PublicTree.toTermSlots_valueForm xs
    | .some _ x => ⟨PublicTree.toTerm_valueForm x, trivial⟩
    | .con _ xs => PublicTree.toTermSlots_valueForm xs
  theorem PublicTree.toTermSlots_valueForm :
      ∀ xs : List ScopePublic.PublicTree, valueFormSlots (ScopePublic.PublicTree.toTermSlots xs)
    | [] => trivial
    | x :: xs => ⟨PublicTree.toTerm_valueForm x, PublicTree.toTermSlots_valueForm xs⟩
end

/-- 値から作る項は値の形である。 -/
theorem Val.toTerm?_valueForm {v : Val} {t : Term} (h : v.toTerm? = some t) : t.ValueForm := by
  generalize hn : sizeOf v = n
  induction n using Nat.strongRecOn generalizing v t with
  | ind n ih =>
    have slots : ∀ (ys : List Val), (∀ x ∈ ys, sizeOf x < n) → valueFormSlots (Val.toTermSlots ys) := by
      intro ys
      induction ys with
      | nil => intro _; trivial
      | cons x xs ihxs =>
        intro hmem
        simp only [Val.toTermSlots, valueFormSlots]
        refine ⟨?_, ihxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))⟩
        cases hx : x.toTerm? with
        | none => trivial
        | some a => exact ih (sizeOf x) (hmem x List.mem_cons_self) hx rfl
    have mem : ∀ (ys : List Val), sizeOf ys < n → ∀ x ∈ ys, sizeOf x < n := by
      intro ys hys x hx
      have := List.sizeOf_lt_of_mem hx
      omega
    cases v with
    | con c tys args =>
      simp only [Val.toTerm?, Option.some.injEq] at h
      subst h
      exact slots args (mem args (by simp at hn; omega))
    | list elems =>
      simp only [Val.toTerm?, Option.some.injEq] at h
      subst h
      exact slots elems (mem elems (by simp at hn; omega))
    | setV elems =>
      simp only [Val.toTerm?, Option.some.injEq] at h
      subst h
      exact slots elems (mem elems (by simp at hn; omega))
    | mapV ks vs =>
      simp only [Val.toTerm?, Option.some.injEq] at h
      subst h
      exact ⟨slots ks (mem ks (by simp at hn; omega)), slots vs (mem vs (by simp at hn; omega))⟩
    | atError d =>
      simp only [Val.toTerm?, Option.some.injEq] at h
      subst h
      exact ⟨PublicTree.toTerm_valueForm _, trivial⟩
    | const c =>
      cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> trivial
    | _ =>
      simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> trivial

mutual
  theorem dataViewG_publicTree_toTerm : ∀ t : ScopePublic.PublicTree,
      dataViewG ι (fun _ => none) t.toTerm = t.toTerm.observe (fun _ => none)
    | .text s => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .integer n => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .bytes bs => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .list _ xs => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
      exact interpretSlots_eq_observeSlots_of_valueForm _ (PublicTree.toTermSlots_valueForm xs)
    | .none _ => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .some _ x => by
      simp only [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret,
        Term.observe, dataViewSlots, observeSlots]
      show some (Observation.dataValue "Option.Some" [dataViewG ι (fun _ => none) x.toTerm]) =
        some (Observation.dataValue "Option.Some" [x.toTerm.observe (fun _ => none)])
      rw [dataViewG_publicTree_toTerm x]
    | .con c xs => by
      simp only [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret,
        Term.observe]
      rw [dataViewSlots_publicTree xs]
  theorem dataViewSlots_publicTree : ∀ ys : List ScopePublic.PublicTree,
      dataViewSlots ι (fun _ => none) (ScopePublic.PublicTree.toTermSlots ys) =
        observeSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots ys)
    | [] => rfl
    | x :: xs => by
      simp only [ScopePublic.PublicTree.toTermSlots, dataViewSlots, observeSlots]
      show dataViewG ι (fun _ => none) x.toTerm ::
          dataViewSlots ι (fun _ => none) (ScopePublic.PublicTree.toTermSlots xs) =
        x.toTerm.observe (fun _ => none) ::
          observeSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots xs)
      rw [dataViewG_publicTree_toTerm x, dataViewSlots_publicTree xs]
end

theorem dataViewG_toTerm?_eq {v : Val} {t : Term} (h : v.toTerm? = some t) :
    dataViewG ι (fun _ => none) t = t.observe (fun _ => none) := by
  generalize hn : sizeOf v = n
  induction n using Nat.strongRecOn generalizing v t with
  | ind n ih =>
    cases v with
    | var i =>
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | const c =>
      cases c <;> simp only [Val.toTerm?, reduceCtorEq] at h <;> cases Option.some.inj h <;>
        simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | con c tys args =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      have key : ∀ (ys : List Val), (∀ x ∈ ys, sizeOf x < n) →
          dataViewSlots ι (fun _ => none) (ys.map Val.toTerm?) =
            observeSlots (fun _ => none) (ys.map Val.toTerm?) := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons x xs ihxs =>
          intro hmem
          simp only [List.map_cons]
          cases hx : x.toTerm? with
          | none =>
            simp only [dataViewSlots, observeSlots,
              ihxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))]
          | some a =>
            have hlt : sizeOf x < n := hmem x (List.mem_cons_self)
            have hentry := ih (sizeOf x) hlt hx rfl
            simp only [dataViewSlots, observeSlots]
            show dataViewG ι (fun _ => none) a ::
                dataViewSlots ι (fun _ => none) (List.map Val.toTerm? xs) =
              a.observe (fun _ => none) :: observeSlots (fun _ => none) (List.map Val.toTerm? xs)
            rw [hentry, ihxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))]
      have hlt : ∀ x ∈ args, sizeOf x < n := by
        intro x hx
        have hlt := List.sizeOf_lt_of_mem hx
        simp at hlt hn
        omega
      simp only [Val.toTermSlots_eq_map]
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe, key args hlt]
    | list elems =>
      have hvf := Val.toTerm?_valueForm h
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
      rw [Val.toTermSlots_eq_map] at hvf
      exact interpretSlots_eq_observeSlots_of_valueForm _ hvf
    | mapV ks vs =>
      have hvf := Val.toTerm?_valueForm h
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
      rw [Val.toTermSlots_eq_map, Val.toTermSlots_eq_map] at hvf
      have hvf' : valueFormSlots _ ∧ valueFormSlots _ := hvf
      exact ⟨interpretSlots_eq_observeSlots_of_valueForm _ hvf'.1,
        interpretSlots_eq_observeSlots_of_valueForm _ hvf'.2⟩
    | setV elems =>
      have hvf := Val.toTerm?_valueForm h
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
      rw [Val.toTermSlots_eq_map] at hvf
      exact interpretSlots_eq_observeSlots_of_valueForm _ hvf
    | bytesV bs =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | checked t₀ =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | checkedRequest t₀ req =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | checkedAt range snapshot target request =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | atError d =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      have hslot : dataViewSlots ι (fun _ => none) [some d.publicTree.toTerm] =
          observeSlots (fun _ => none) [some d.publicTree.toTerm] := by
        simp only [dataViewSlots, observeSlots]
        show dataViewG ι (fun _ => none) d.publicTree.toTerm :: [] =
          d.publicTree.toTerm.observe (fun _ => none) :: []
        rw [dataViewG_publicTree_toTerm d.publicTree]
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe, hslot]
    | _ => simp [Val.toTerm?] at h

/-- O4: 値の項の深い見方は、実行時の観測に一致する。 -/
theorem dataSeeG_toTerm?_eq {v : Val} {t : Term} (h : v.toTerm? = some t) :
    dataSeeG ι (fun _ => none) t = normalizeData (t.observe (fun _ => none)) := by
  simp only [dataSeeG, dataViewG_toTerm?_eq h]


end Benitoite.Release.Refinement
