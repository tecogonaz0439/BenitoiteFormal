import Benitoite.Release.Refinement.CarrierFactsMeaning
import Benitoite.Release.Refinement.MeaningTransport
import Benitoite.Release.Refinement.ValueFacts
import Benitoite.Release.Refinement.DeclaredTransport

/-! # 値の意味: 構成子と欄

構成子の意味、観測の型の sort、欄の位置と項の対応、項から欄の値を読む補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace TypedMeaning

/-- 宣言の欄の意味から構成子の意味を得る。 -/
theorem constructor_meaning {P η c cd ts tys vs}
    (lookup : P.cons c = some cd) (n : ts.length = cd.ntys)
    (wf : ∀ t ∈ cd.args, t.WF 0 cd.ntys 0)
    (fields : ValueMeanings P η (cd.args.map (Ty.subst ts [])) vs) :
    ValueMeaning P η (.data cd.data ts) (.con c tys vs) := by
  refine .mk ?_ (by intro p hp; cases hp) (by intro p hp; cases hp)
  refine .con lookup (by simp [Ty.normTys_eq_map, n]) wf ?_
  have he : Ty.subst (Ty.normTys ts) [] = Ty.subst ts [] := funext (fun a => Ty.subst_norm_images a ts)
  rw [he]; exact fields

private theorem observationType_hasSort (a : Ty) (s : «Sort») :
    a.observationType.HasSort s ↔ a.HasSort s := by
  cases a <;> simp only [Ty.observationType, Ty.HasSort, Ty.sort?]
  case refined a p => exact observationType_hasSort a s

private theorem sourceTypeOfIndex {P Γ Φ} {vs : List Variance} {as bs : List Ty} {i : Nat} {v : Variance} {t : Ty}
    (h : TypeArgsLe P L A Γ Φ vs as bs) (hv : vs[i]? = some v)
    (pos : v.accepts .positive) (ht : bs[i]? = some t) (s : «Sort») (hs : t.HasSort s) :
    ∃ u, as[i]? = some u ∧ u.HasSort s := by
  match h, i, hv, ht with
  | .nil, _, hv, _ => simp at hv
  | .covariant_cons rel _, 0, _, ht =>
    cases Option.some.inj ht
    refine ⟨_, rfl, ?_⟩
    exact Ty.LeQ.hasSort_source rel hs
  | .contravariant_cons _ _, 0, hv, _ =>
    cases Option.some.inj hv
    cases pos
  | .invariant_cons rel _, 0, _, ht =>
    cases Option.some.inj ht
    refine ⟨_, rfl, ?_⟩
    exact (Ty.hasSort_norm _ s).mp (rel.symm ▸ (Ty.hasSort_norm _ s).mpr hs)
  | .covariant_cons _ rest, i + 1, hv, ht | .contravariant_cons _ rest, i + 1, hv, ht
  | .invariant_cons _ rest, i + 1, hv, ht =>
    exact sourceTypeOfIndex rest hv pos ht s hs

private theorem fieldSort_of_args {P Γ Φ} {vs : List Variance} {as bs : List Ty} {k : Nat} {a : Ty} {s : «Sort»}
    (kind : a.HasKind P (List.replicate k .value) .value)
    (occurs : a.VarianceOK P vs .positive)
    (args : TypeArgsLe P [] .empty Γ Φ vs (observationTypes as) (observationTypes bs))
    (hs : (a.subst bs []).HasSort s) : (a.subst as []).HasSort s := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.hasSort_norm] at hs ⊢
  cases a with
  | refined a p =>
    have hit := fieldSort_of_args (a := a) kind.1 occurs args ((Ty.hasSort_norm _ _).mpr hs)
    change (a.rawBind (typeEnvAt 0 as [])).HasSort s
    exact (Ty.hasSort_norm (a.rawBind (typeEnvAt 0 as [])) s).mp hit
  | tapp i ps =>
    have hk := kind.1
    rw [List.getElem?_replicate] at hk
    split at hk <;> cases hk
  | tvar i =>
    obtain ⟨v,hv,hpos⟩ := occurs
    have hb : i < bs.length := by
      have hlen := args.length.2
      simp only [observationTypes_length] at hlen
      simpa only [hlen] using (List.getElem?_eq_some_iff.mp hv).1
    have ha : i < as.length := by
      have hlen := args.length.1
      simp only [observationTypes_length] at hlen
      simpa only [hlen] using (List.getElem?_eq_some_iff.mp hv).1
    simp only [Ty.rawBind, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hb, ha,
      List.getElem?_eq_getElem, Option.getD_some, shiftTypes_zero] at hs ⊢
    have b : (observationTypes bs)[i]? = some bs[i].observationType := by
      simp [observationTypes_eq_map, hb]
    obtain ⟨u,hu,huSort⟩ :=
      sourceTypeOfIndex args hv hpos b s ((observationType_hasSort _ _).mpr hs)
    have hval : u = as[i].observationType := by
      simpa [observationTypes_eq_map, ha] using hu.symm
    exact (observationType_hasSort _ _).mp (hval ▸ huSort)
  | _ =>
    first | exact hs | simp [Ty.rawBind, Ty.HasSort, Ty.sort?] at hs

private theorem self_data_args_gen {P a d bs x}
    (hd : Term.HasData P (Ctx.extend [] a) x d bs) (hx : x = .var 0) :
    ∃ as, a.norm.core = .data d as ∧ DataObservationLe P d as bs := by
  match hd with
  | .value .. | .field .. | .app .. => cases hx
  | .var ht hc =>
    cases hx
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at ht
    cases ht
    obtain ⟨as, hcore, rfl⟩ := (Ty.dataCore_shiftV_iff a 1 0 _ _).mp hc
    refine ⟨as,hcore,?_⟩
    simpa only [DataObservationLe, observationTypes_shiftV] using DataObservationLe.refl P _ as
  | .widen h hrel =>
    obtain ⟨as, hcore, h⟩ := self_data_args_gen h hx
    refine ⟨as, hcore, ?_⟩
    unfold DataObservationLe at h hrel ⊢
    have hl := h.length.1.trans h.length.2.symm
    simp only [observationTypes_length] at hl
    rw [← hl] at hrel
    exact h.trans hrel

private theorem self_data_args {P a d bs}
    (hd : Term.HasData P (Ctx.extend [] a) (.var 0) d bs) :
    ∃ as, a.norm.core = .data d as ∧ DataObservationLe P d as bs :=
  self_data_args_gen hd rfl

private theorem observed_sort_of_value {P B Ψ Q C Φ v a s t}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (hs : a.HasSort s) (ht : v.toTerm? = some t)
    (η : ObservationEnvModel) :
    ∃ o, t.observe η = some o ∧ o.sort = s := by
  obtain ⟨u,hu,_,hshape⟩ := hv.observation hs
  have equ := Option.some.inj (hu.symm.trans ht)
  subst u
  clear hu hv hs
  cases v
  case' const c => cases c
  all_goals
    simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht <;> subst t
  all_goals first
    | (obtain ⟨_,ha,_⟩ := hshape; simp at ha)
    | simpa [Term.Shape, Term.observe, Observation.sort] using hshape.symm

private theorem atError_field_declaration {P B Ψ Q C Γ Φ detail a v}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hval : v = .atError detail) :
    ∃ cd, P.cons "Scope.ScopeError.At" = some cd ∧ cd.ntys = 0 ∧ cd.args = atErrorFields ∧
      P.HasScopePublic := by
  match h with
  | .V_AtError hs =>
    obtain ⟨cd,hc,_,hn,ha⟩ := hs.standard.2.2.1
    exact ⟨cd,hc,hn,ha,hs.standard.2.2.2⟩
  | .V_Sub hv .. | .V_Normal hv | .V_Refine hv .. => exact atError_field_declaration hv hval
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. |
    .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. |
    .V_PathBases .. | .V_ScopePattern .. | .V_Checked .. | .V_CheckedRequest .. |
    .V_CheckedAt .. | .V_List .. | .V_Map .. | .V_Set .. | .V_Dict .. | .V_Raise .. |
    .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. => cases hval

termination_by structural h

theorem self_slot_observed {P B Ψ Q C Φ v a} {r : FieldRef} {slots : List (Option Term)} {t : Term}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (valid : P.VarianceValid)
    (declared : r.Declared P C (Ctx.extend [] a) (.var 0))
    (hvalue : v.toTerm? = some (.dataValue r.constructor slots))
    (hslot : slots[r.position]? = some (some t)) (η : ObservationEnvModel) :
    ∃ o : Observation, t.observe η = some o ∧ o.sort = r.result := by
  obtain ⟨bs, cd, ft, hdata, hc, hname, hn, hf, _, hcSort⟩ := declared
  obtain ⟨as, hcore, hobs⟩ := self_data_args hdata
  have hField := valid.2 r.constructor cd hc |>.2 ft (List.mem_of_getElem? hf)
  have asLength : as.length = cd.ntys := hobs.length.trans hn.symm
  rw [← hname] at hobs hcore
  have hAsSort := fieldSort_of_args hField.2.1 (by simpa only [asLength] using hField.2.2) hobs hcSort
  cases v
  case' const c => cases c
  all_goals simp only [Val.toTerm?, Option.some.injEq, Term.dataValue.injEq, reduceCtorEq] at hvalue
  · rename_i c ts args
    obtain ⟨hcname, rfl⟩ := hvalue
    subst c
    obtain ⟨got, hgot, srcLen, _, _, _, seen, hseen, _, _, hrel⟩ := hv.inv_con rfl
    have hsame := Option.some.inj (hgot.symm.trans hc)
    subst got
    have hseen' := Ty.data.inj (hseen.symm.trans hcore) |>.2
    subst seen
    have hArgSort := fieldSort_of_args hField.2.1 (by simpa only [srcLen] using hField.2.2)
      hrel.observationType hAsSort
    rw [Ty.subst_norm_images] at hArgSort
    obtain ⟨w, hw, htyped⟩ := hv.con_field hc hf
    have hout : w.toTerm? = some t := by
      simpa only [Val.toTermSlots_eq_map, List.getElem?_map, hw, Option.map_some,
        Option.some.injEq] using hslot
    exact observed_sort_of_value htyped hArgSort hout η
  · rename_i detail
    obtain ⟨hcname, rfl⟩ := hvalue
    obtain ⟨got, hgot, _, fields, _⟩ := atError_field_declaration hv rfl
    rw [hcname, hc] at hgot
    cases Option.some.inj hgot
    rw [fields, atErrorFields] at hf
    cases hi : r.position with
    | zero =>
      simp only [hi, List.getElem?_cons_zero, Option.some.injEq] at hf hslot
      subst ft t
      have hsort : r.result = .data := Ty.hasSort_unique hcSort (by simp [atDetailType, Ty.subst, Ty.substAt,
        substTypeAt, Ty.bind, Ty.rawBind, Ty.HasSort, Ty.norm, Ty.sort?])
      rw [hsort]
      cases htree : detail.publicTree <;>
        have hp := Detail.publicTree_typed detail <;> rw [htree] at hp <;> cases hp <;>
        simp [ScopePublic.PublicTree.toTerm, Term.observe, Observation.sort]
    | succ j => simp [hi] at hf
private theorem hasData_field_inv_gen {P Γ r1 t d us x}
    (h : Term.HasData P Γ x d us) (hx : x = .field r1 t) :
    ∃ ts cd a us', Term.HasData P Γ t r1.owner ts ∧ P.cons r1.constructor = some cd ∧
      cd.data = r1.owner ∧ cd.ntys = ts.length ∧ cd.args[r1.position]? = some a ∧
      a.WF 0 cd.ntys 0 ∧ (a.subst ts []).HasSort r1.result ∧
      (a.subst ts []).norm.core = .data d us' ∧ DataObservationLe P d us' us := by
  match h with
  | .var .. | .value .. | .app .. => cases hx
  | .field h1 hc1 hdata hn ha hwf hsort hcore =>
    cases hx
    exact ⟨_, _, _, _, h1, hc1, hdata, hn, ha, hwf, hsort, hcore, DataObservationLe.refl P _ _⟩
  | .widen h hle =>
    obtain ⟨ts, cd, a, us', h1, hc1, hdata, hn, ha, hwf, hsort, hcore, hle'⟩ := hasData_field_inv_gen h hx
    have hlen := hle'.length
    unfold DataObservationLe at hle
    rw [← hlen] at hle
    exact ⟨ts, cd, a, us', h1, hc1, hdata, hn, ha, hwf, hsort, hcore, hle'.trans hle⟩

private theorem hasData_field_inv {P Γ r1 t d us}
    (h : Term.HasData P Γ (.field r1 t) d us) :
    ∃ ts cd a us', Term.HasData P Γ t r1.owner ts ∧ P.cons r1.constructor = some cd ∧
      cd.data = r1.owner ∧ cd.ntys = ts.length ∧ cd.args[r1.position]? = some a ∧
      a.WF 0 cd.ntys 0 ∧ (a.subst ts []).HasSort r1.result ∧
      (a.subst ts []).norm.core = .data d us' ∧ DataObservationLe P d us' us :=
  hasData_field_inv_gen h rfl

/- 値置換の成功と部分観測を同時に移す。 -/
mutual
  theorem bridge_observe (u : Term) (ν : ObservationEnv) (ξ ζ : ObservationEnvModel)
      (h : ∀ i, ∃ s, ν i = some s ∧ s.observe ξ = ζ i) :
      ∃ s, termBind? ν u = some s ∧ s.observe ξ = u.observe ζ := by
    cases u with
    | var i => exact h i
    | listValue xs | setValue xs | dataValue _ xs =>
      exact ⟨_, rfl, by simp [Term.observe, bridge_observe_slots xs ν ξ ζ h]⟩
    | mapValue ks vs =>
      exact ⟨_, rfl, by simp [Term.observe, bridge_observe_slots ks ν ξ ζ h,
        bridge_observe_slots vs ν ξ ζ h]⟩
    | field r t | measure r t | neg t | scale r t =>
      obtain ⟨s, hbind, hobs⟩ := bridge_observe t ν ξ ζ h
      exact ⟨_, rfl, by simp [hbind, Term.observe, hobs]⟩
    | add x y =>
      obtain ⟨sx, hbx, hox⟩ := bridge_observe x ν ξ ζ h
      obtain ⟨sy, hby, hoy⟩ := bridge_observe y ν ξ ζ h
      exact ⟨_, rfl, by simp [hbx, hby, Term.observe, hox, hoy]⟩
    | app symbol sig args =>
      exact ⟨_, rfl, by
        simp only [Term.observe_app]
        cases symbol with
        | builtin b =>
          cases sig with
          | mk arguments result resultData typeArgs =>
            cases result with
            | fixed s =>
              simp [observeApp, bridge_observe_app_args args arguments ν ξ ζ h]
            | tvar i | unobserved => rfl
        | defined name | param index => rfl⟩
    | _ => exact ⟨_, rfl, rfl⟩
  private theorem bridge_observe_app_args (xs : List (Option Term)) (ss : List SortSlot)
      (ν : ObservationEnv) (ξ ζ : ObservationEnvModel)
      (h : ∀ i, ∃ s, ν i = some s ∧ s.observe ξ = ζ i) :
      observeAppArgs ξ ss (bindSlots ν xs) = observeAppArgs ζ ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, observeAppArgs]
        rw [bridge_observe_app_args xs ss.tail ν ξ ζ h]
      | some t =>
        obtain ⟨s, hbind, hobs⟩ := bridge_observe t ν ξ ζ h
        simp only [bindSlots, slotBind, hbind, observeAppArgs]
        rw [hobs, bridge_observe_app_args xs ss.tail ν ξ ζ h]
  private theorem bridge_observe_slots (xs : List (Option Term)) (ν : ObservationEnv) (ξ ζ : ObservationEnvModel)
      (h : ∀ i, ∃ s, ν i = some s ∧ s.observe ξ = ζ i) :
      observeSlots ξ (bindSlots ν xs) = observeSlots ζ xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none => simp [bindSlots, slotBind, observeSlots, bridge_observe_slots xs ν ξ ζ h]
      | some t =>
        obtain ⟨s, hbind, hobs⟩ := bridge_observe t ν ξ ζ h
        simp [bindSlots, slotBind, hbind, observeSlots, hobs, bridge_observe_slots xs ν ξ ζ h]
end

theorem bridge_slots (xs : List (Option Term)) (ν : ObservationEnv) (ξ ζ : ObservationEnvModel)
    (h : ∀ i, ∃ s, ν i = some s ∧ s.observe ξ = ζ i ∧ s.interpret ι ξ = ζ i) :
    observeSlots ξ (bindSlots ν xs) = observeSlots ζ xs :=
  bridge_observe_slots xs ν ξ ζ (fun i => by
    obtain ⟨s, hbind, hobs, _⟩ := h i
    exact ⟨s, hbind, hobs⟩)
/-- 値の項の最上位は field 等の演算を含まない -/
theorem toTerm_interpret {v : Val} {t : Term} (ht : v.toTerm? = some t) (η) : t.interpret ι η = t.observe η :=
  Term.interpret_eq_observe_of_valueForm η (Val.toTerm?_valueForm ht)

theorem openObservation {v : Val} {t : Term} (ht : v.toTerm? = some t)
    (hc : t.Closed) (η : ObservationEnvModel) :
    t.observe η = selfModel η v 0 := by
  rw [Term.observe_closed hc η]
  simp [selfModel, selfObservation, ht]

private theorem observeSlots_lookup_at (η : ObservationEnvModel)
    (xs : List (Option Term)) (i : Nat) :
    (observeSlots η xs)[i]? = xs[i]?.map (fun x => x.bind (Term.observe η)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [observeSlots, ih]

private theorem interpretFieldSlot_get (η : ObservationEnvModel)
    (xs : List (Option Term)) (i : Nat) :
    interpretFieldSlot ι η xs i = xs[i]?.join.map (Term.interpret ι η) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [interpretFieldSlot, ih]

theorem toTerm?_not_field {v : Val} {r : FieldRef} {t : Term}
    (h : v.toTerm? = some (.field r t)) : False := by
  unfold Val.toTerm? at h
  split at h <;> simp at h

theorem toTerm_slot_exists {v : Val} {c : ConName} {xs : List (Option Term)}
    {i : Nat} {a : Term} (ht : v.toTerm? = some (.dataValue c xs))
    (hi : xs[i]? = some (some a)) : ∃ w : Val, w.toTerm? = some a := by
  cases v with
  | con c' tys vs =>
    simp only [Val.toTerm?, Option.some.injEq, Term.dataValue.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [Val.toTermSlots_eq_map, List.getElem?_map] at hi
    obtain ⟨w, _hwpos, hw⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨w, hw⟩
  | atError d =>
    simp only [Val.toTerm?, Option.some.injEq, Term.dataValue.injEq, reduceCtorEq] at ht
    obtain ⟨_hcc, hxs⟩ := ht
    subst hxs
    cases i with
    | zero =>
      simp at hi
      subst hi
      exact ⟨d.publicTree.toVal, ScopePublic.PublicTree.toVal_toTerm d.publicTree⟩
    | succ j => simp at hi
  | const c => cases c <;> simp [Val.toTerm?] at ht
  | _ => simp [Val.toTerm?] at ht

theorem value_observe_some {v : Val} {t : Term} (ht : v.toTerm? = some t)
    (hc : t.Closed) (η : ObservationEnvModel) : ∃ o, t.observe η = some o := by
  cases v with
  | var i =>
    simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht
    subst ht
    simp [Term.Closed, Term.VarsIn, termWF] at hc
  | const c =>
    cases c <;> simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht <;>
      subst ht <;> exact ⟨_, rfl⟩
  | _ =>
    simp only [Val.toTerm?, Option.some.injEq, reduceCtorEq] at ht <;>
      subst ht <;> exact ⟨_, rfl⟩

theorem varsInSlots_slot {P : Nat → Prop} {xs : List (Option Term)} {i : Nat}
    {a : Term} (h : varsInSlots P xs) (hi : xs[i]? = some (some a)) : a.VarsIn P := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => simp at hi
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact h.1
    | succ i =>
      cases x <;> simpa only [List.getElem?_cons_succ] using ih h.2 (by simpa using hi)

theorem declaredSlots_slot {P : Program} {C : TypeCtx} {Γ : Ctx}
    {xs : List (Option Term)} {i : Nat} {a : Term}
    (h : declaredSlots P C Γ xs) (hi : xs[i]? = some (some a)) :
    Term.Declared P C Γ a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => simp at hi
      | some b =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact h.1
    | succ i =>
      cases x <;> simpa only [List.getElem?_cons_succ] using ih h.2 (by simpa using hi)

theorem dataViewG_of_toTerm {v : Val} {t : Term} (ht : v.toTerm? = some t)
    {η : ObservationEnvModel} : dataViewG ι η t = t.observe η := by
  generalize hn : sizeOf t = n
  induction n using Nat.strongRecOn generalizing t v with
  | ind n ih =>
    cases t with
    | field r' t' => exact (toTerm?_not_field ht).elim
    | dataValue c xs =>
      have hdata : ∀ (a : Term), (some a) ∈ xs → dataViewG ι η a = a.observe η := by
        intro a ha
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
        obtain ⟨w, hw⟩ := toTerm_slot_exists ht hi
        exact ih (sizeOf a) (by
          have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
          simp at hlt hn; omega) hw rfl
      clear ht hn
      have hslots : dataViewSlots ι η xs = observeSlots η xs := by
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
              cases hv : dataSeeView ι η [] a with
              | some o =>
                have h1 : a.observe η = some o := by
                  rw [← hhead_data]
                  simp [dataViewG, hv]
                simp [hv, h1]
              | none =>
                have h1 : a.interpret ι η = a.observe η := by
                  rw [← hhead_data]
                  simp [dataViewG, hv]
                simp [hv, h1]
            simp only [dataViewSlots, observeSlots]
            congr 1
            exact ihx (fun a' ha' => hdata a' (List.mem_cons_of_mem _ ha'))
      simp [dataViewG, dataSeeView, Term.observe, hslots]
    | _ =>
      simp [dataViewG, dataSeeView, toTerm_interpret ht η]

end TypedMeaning
end
end Benitoite.Release.Refinement
