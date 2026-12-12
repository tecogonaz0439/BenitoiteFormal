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
  theorem dataViewG_publicTree_toTerm : ∀ t : ScopePublic.PublicTree,
      dataViewG (fun _ => none) t.toTerm = t.toTerm.observe (fun _ => none)
    | .text s => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .integer n => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .bytes bs => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .list _ xs => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .none _ => by
      simp [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret, Term.observe, dataViewSlots, observeSlots]
    | .some _ x => by
      simp only [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret,
        Term.observe, dataViewSlots, observeSlots]
      show some (Observation.dataValue "Option.Some" [dataViewG (fun _ => none) x.toTerm]) =
        some (Observation.dataValue "Option.Some" [x.toTerm.observe (fun _ => none)])
      rw [dataViewG_publicTree_toTerm x]
    | .con c xs => by
      simp only [ScopePublic.PublicTree.toTerm, dataViewG, dataSeeView, Term.interpret,
        Term.observe]
      rw [dataViewSlots_publicTree xs]
  theorem dataViewSlots_publicTree : ∀ ys : List ScopePublic.PublicTree,
      dataViewSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots ys) =
        observeSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots ys)
    | [] => rfl
    | x :: xs => by
      simp only [ScopePublic.PublicTree.toTermSlots, dataViewSlots, observeSlots]
      show dataViewG (fun _ => none) x.toTerm ::
          dataViewSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots xs) =
        x.toTerm.observe (fun _ => none) ::
          observeSlots (fun _ => none) (ScopePublic.PublicTree.toTermSlots xs)
      rw [dataViewG_publicTree_toTerm x, dataViewSlots_publicTree xs]
end

theorem dataViewG_toTerm?_eq {v : Val} {t : Term} (h : v.toTerm? = some t) :
    dataViewG (fun _ => none) t = t.observe (fun _ => none) := by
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
          dataViewSlots (fun _ => none) (ys.map Val.toTerm?) =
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
            show dataViewG (fun _ => none) a ::
                dataViewSlots (fun _ => none) (List.map Val.toTerm? xs) =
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
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | mapV ks vs =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
    | setV elems =>
      simp only [Val.toTerm?, reduceCtorEq] at h
      cases Option.some.inj h
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe]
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
      have hslot : dataViewSlots (fun _ => none) [some d.publicTree.toTerm] =
          observeSlots (fun _ => none) [some d.publicTree.toTerm] := by
        simp only [dataViewSlots, observeSlots]
        show dataViewG (fun _ => none) d.publicTree.toTerm :: [] =
          d.publicTree.toTerm.observe (fun _ => none) :: []
        rw [dataViewG_publicTree_toTerm d.publicTree]
      simp [dataViewG, dataSeeView, Term.interpret, Term.observe, hslot]
    | _ => simp [Val.toTerm?] at h

/-- O4: 値の項の深い見方は、実行時の観測に一致する。 -/
theorem dataSeeG_toTerm?_eq {v : Val} {t : Term} (h : v.toTerm? = some t) :
    dataSeeG (fun _ => none) t = normalizeData (t.observe (fun _ => none)) := by
  simp only [dataSeeG, dataViewG_toTerm?_eq h]


end Benitoite.Release.Refinement
