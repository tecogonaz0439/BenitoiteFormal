import Benitoite.Release.Refinement.CarrierFactsMeaning
import Benitoite.Release.Refinement.MeaningTransport
import Benitoite.Release.Refinement.ValueFacts
import Benitoite.Release.Refinement.DeclaredTransport

/-! # 閉じた型付けから値の意味（設計書 01-12「Exhaustiveness reading refinements and value meaning」） -/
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
    (h : TypeArgsLe P Γ Φ vs as bs) (hv : vs[i]? = some v)
    (pos : v.accepts .positive) (ht : bs[i]? = some t) (s : «Sort») (hs : t.HasSort s) :
    ∃ u, as[i]? = some u ∧ u.HasSort s := by
  obtain ⟨u,w,hu,hw,rel⟩ := h.get i v hv
  replace hs : w.HasSort s := (Option.some.inj (ht.symm.trans hw)) ▸ hs
  refine ⟨u,hu,?_⟩
  cases v
  · exact Ty.LeQ.hasSort_source rel hs
  · cases pos
  · exact (Ty.hasSort_norm u s).mp (rel.symm ▸ (Ty.hasSort_norm w s).mpr hs)

private theorem fieldSort_of_args {P Γ Φ} {vs : List Variance} {as bs : List Ty} {k : Nat} {a : Ty} {s : «Sort»}
    (kind : a.HasKind P (List.replicate k .value) .value)
    (occurs : a.VarianceOK P vs .positive)
    (args : TypeArgsLe P Γ Φ vs (observationTypes as) (observationTypes bs))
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

private theorem self_slot_observed {P B Ψ Q C Φ v a} {r : FieldRef} {slots : List (Option Term)} {t : Term}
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
    obtain ⟨got, hgot, srcLen, _, _, _, seen, hseen, hrel⟩ := hv.inv_con rfl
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
  private theorem bridge_observe (u : Term) (ν : ObservationEnv) (ξ ζ : ObservationEnvModel)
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

private theorem openObservation {v : Val} {t : Term} (ht : v.toTerm? = some t)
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

private theorem toTerm?_not_field {v : Val} {r : FieldRef} {t : Term}
    (h : v.toTerm? = some (.field r t)) : False := by
  unfold Val.toTerm? at h
  split at h <;> simp at h

private theorem toTerm_slot_exists {v : Val} {c : ConName} {xs : List (Option Term)}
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

private theorem value_observe_some {v : Val} {t : Term} (ht : v.toTerm? = some t)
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

private theorem varsInSlots_slot {P : Nat → Prop} {xs : List (Option Term)} {i : Nat}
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

private theorem declaredSlots_slot {P : Program} {C : TypeCtx} {Γ : Ctx}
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

private theorem dataViewG_of_toTerm {v : Val} {t : Term} (ht : v.toTerm? = some t)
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

private theorem interpretPath_of_toTerm {v : Val} {t : Term} (ht : v.toTerm? = some t)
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

private theorem bindSlots_lookup_at (ν : ObservationEnv) (xs : List (Option Term))
    (i : Nat) :
    (bindSlots ν xs)[i]? = xs[i]?.map (slotBind ν) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases x <;> cases i <;> simp [bindSlots, slotBind, slotBind, ih]


private theorem self_field {P B Ψ Q C Φ v a t η}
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

private def openImage (t : Term) : ObservationEnv
  | 0 => some t
  | i+1 => some (.var i)

private theorem openImage_observes {v : Val} {t : Term} (ht : v.toTerm? = some t)
    (hc : t.Closed) (η : ObservationEnvModel) :
    ∀ i, ∃ u, openImage t i = some u ∧ u.observe η = selfModel η v i := by
  intro i
  cases i with
  | zero => exact ⟨t, rfl, openObservation ht hc η⟩
  | succ i => exact ⟨.var i, rfl, rfl⟩

private theorem openSlot_bind {t u : Term} {v : Val} {η : ObservationEnvModel}
    (ht : v.toTerm? = some t) (hc : t.Closed) :
    termBind? (openImage t) u = some (termBind (openImage t) u) := by
  obtain ⟨x, hx, _⟩ := bridge_observe u (openImage t) η (selfModel η v) (openImage_observes ht hc η)
  simp [termBind, hx]

private theorem interpretPath_eq_of_view_some_none {P C a v t η}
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

mutual
  private theorem bridge_interpretPath {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
      (rs : List FieldRef) (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) :
      interpretPath ι η rs (termBind (openImage t) u) =
        interpretPath ι (selfModel η v) rs u := by
    cases u with
    | var i =>
      cases i with
      | zero =>
        have hbind : termBind (openImage t) (.var 0) = t := by simp [openImage]
        rw [hbind, interpretPath_of_toTerm ht hc η,
          interpretPath_other (by intro r' t' heq; cases heq)
            (by intro c xs heq; cases heq) rs]
        simp [Term.interpret, (toTerm_interpret ht η).trans (openObservation ht hc η)]
      | succ n =>
        have hbind : termBind (openImage t) (.var (n + 1)) = .var n := by
          simp [openImage]
        rw [hbind]
        simp [interpretPath, selfModel]
    | field r u =>
      simp only [termBind_field, interpretPath]
      exact bridge_interpretPath ht hc fields (r :: rs) u hu.1
    | dataValue c xs =>
      cases rs with
      | nil =>
        rw [interpretPath_nil, interpretPath_nil]
        simp only [termBind_dataValue, Term.interpret,
          bridge_interpretSlots ht hc fields xs hu.1]
      | cons r rs' =>
        by_cases hc2 : c = r.constructor
        · subst hc2
          simp only [termBind_dataValue, interpretPath]
          rw [bridge_interpretPathSlot ht hc fields (r :: rs') xs hu.1 r.position]
        · simp [termBind_dataValue, interpretPath, hc2]
    | add a b =>
      have ha2 : (termBind (openImage t) a).interpret ι η =
          a.interpret ι (selfModel η v) := by
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] a hu.1
        rwa [interpretPath_nil, interpretPath_nil] at h2
      have hb2 : (termBind (openImage t) b).interpret ι η =
          b.interpret ι (selfModel η v) := by
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] b hu.2
        rwa [interpretPath_nil, interpretPath_nil] at h2
      simp only [termBind_add, interpretPath, ha2, hb2]
    | neg a =>
      have ha2 : (termBind (openImage t) a).interpret ι η =
          a.interpret ι (selfModel η v) := by
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] a hu
        rwa [interpretPath_nil, interpretPath_nil] at h2
      simp only [termBind_neg, interpretPath, ha2]
    | scale k a =>
      have ha2 : (termBind (openImage t) a).interpret ι η =
          a.interpret ι (selfModel η v) := by
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] a hu
        rwa [interpretPath_nil, interpretPath_nil] at h2
      simp only [termBind_scale, interpretPath, ha2]
    | measure m a =>
      have ha2 : (termBind (openImage t) a).interpret ι η =
          a.interpret ι (selfModel η v) := by
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] a hu
        rwa [interpretPath_nil, interpretPath_nil] at h2
      simp only [termBind_measure, interpretPath, ha2]
    | listValue xs =>
      simp only [termBind_listValue, interpretPath, bridge_interpretSlots ht hc fields xs hu]
    | setValue xs =>
      simp only [termBind_setValue, interpretPath, bridge_interpretSlots ht hc fields xs hu]
    | mapValue ks vs =>
      simp only [termBind_mapValue, interpretPath,
        bridge_interpretSlots ht hc fields ks hu.1,
        bridge_interpretSlots ht hc fields vs hu.2]
    | app g sig xs =>
      simp only [termBind_app, interpretPath, bridge_symArgs ht hc fields sig.arguments xs hu]
    | _ => rfl
  termination_by structural u

  private theorem bridge_symArgs {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
      (ss : List SortSlot) (xs : List (Option Term)) (hxs : declaredSlots P C (Ctx.extend [] a) xs) :
      symArgs ι η ss (bindSlots (openImage t) xs) = symArgs ι (selfModel η v) ss xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, symArgs]
        rw [bridge_symArgs ht hc fields ss.tail xs hxs.2]
      | some u =>
        simp only [bindSlots, slotBind, openSlot_bind (η := η) ht hc, symArgs]
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] u hxs.1
        rw [interpretPath_nil, interpretPath_nil] at h2
        rw [h2, bridge_symArgs ht hc fields ss.tail xs hxs.2]
  termination_by structural xs

  private theorem bridge_interpretSlots {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
      (xs : List (Option Term)) (hxs : declaredSlots P C (Ctx.extend [] a) xs) :
      interpretSlots ι η (bindSlots (openImage t) xs) = interpretSlots ι (selfModel η v) xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        simp only [bindSlots, slotBind, interpretSlots]
        rw [bridge_interpretSlots ht hc fields xs hxs.2]
      | some u =>
        simp only [bindSlots, slotBind, openSlot_bind (η := η) ht hc, interpretSlots]
        have h2 := bridge_interpretPath (ι := ι) ht hc fields [] u hxs.1
        rw [interpretPath_nil, interpretPath_nil] at h2
        rw [h2, bridge_interpretSlots ht hc fields xs hxs.2]
  termination_by structural xs

  private theorem bridge_interpretPathSlot {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
      (rs : List FieldRef) (xs : List (Option Term))
      (hxs : declaredSlots P C (Ctx.extend [] a) xs) (i : Nat) :
      interpretPathSlot ι η rs (bindSlots (openImage t) xs) i =
        interpretPathSlot ι (selfModel η v) rs xs i := by
    cases xs with
    | nil => simp only [bindSlots, interpretPathSlot]
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp only [bindSlots, slotBind, interpretPathSlot]
        | succ i =>
          simpa only [bindSlots, slotBind, interpretPathSlot] using
            bridge_interpretPathSlot ht hc fields rs xs hxs.2 i
      | some u =>
        simp only [bindSlots, slotBind, openSlot_bind (η := η) ht hc]
        cases i with
        | zero =>
          cases rs with
          | nil =>
            simp only [interpretPathSlot]
            have h2 := bridge_interpretPath (ι := ι) ht hc fields [] u hxs.1
            rw [interpretPath_nil, interpretPath_nil] at h2
            exact congrArg some h2
          | cons r rs' =>
            have hplain : (termBind (openImage t) u).interpret ι η =
                u.interpret ι (selfModel η v) := by
              have h2 := bridge_interpretPath (ι := ι) ht hc fields [] u hxs.1
              rwa [interpretPath_nil, interpretPath_nil] at h2
            have hpath : interpretPath ι η rs' (termBind (openImage t) u) =
                interpretPath ι (selfModel η v) rs' u :=
              bridge_interpretPath ht hc fields rs' u hxs.1
            simp only [interpretPathSlot]
            cases ha : (termBind (openImage t) u).interpret ι η with
            | none =>
              have ha2 : u.interpret ι (selfModel η v) = none :=
                hplain.symm.trans ha
              simp [ha, ha2, hpath]
            | some y =>
              have ha2 : u.interpret ι (selfModel η v) = some y :=
                hplain.symm.trans ha
              by_cases hy : y.sort = r.result <;> simp [ha, ha2, hy, hpath]
        | succ i =>
          simpa only [interpretPathSlot] using
            bridge_interpretPathSlot ht hc fields rs xs hxs.2 i
  termination_by structural xs
end

private theorem bridge_interpret_term {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
      (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
    (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) :
    (termBind (openImage t) u).interpret ι η = u.interpret ι (selfModel η v) := by
  have h := bridge_interpretPath (ι := ι) ht hc fields [] u hu
  rwa [interpretPath_nil, interpretPath_nil] at h

private theorem bridge_view_and_dataViewG {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
      (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
    (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) :
    (∀ (rs : List FieldRef) (o : Observation),
      dataSeeView ι (selfModel η v) rs u = some o →
      dataSeeView ι η rs (termBind (openImage t) u) = some o) ∧
    dataViewG ι η (termBind (openImage t) u) = dataViewG ι (selfModel η v) u := by
  generalize hn : sizeOf u = n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    cases u with
    | var i =>
      constructor
      · intro rs o hv_s
        cases rs <;> simp [dataSeeView] at hv_s
      · cases i with
        | zero =>
          have hbind : termBind (openImage t) (.var 0) = t := by
            simp [openImage]
          rw [hbind, dataViewG_of_toTerm ht]
          simp [dataViewG, dataSeeView, Term.interpret, openObservation ht hc η]
        | succ n =>
          have hbind : termBind (openImage t) (.var (n + 1)) = .var n := by
            simp [openImage]
          rw [hbind]
          simp [dataViewG, dataSeeView, Term.interpret, selfModel]
    | field r' u' =>
      have ih' := ih (sizeOf u') (by simp at hn; omega) u' hu.1 rfl
      constructor
      · intro rs o hv_s
        simp only [dataSeeView] at hv_s
        have h2 := ih'.1 (r' :: rs) o hv_s
        simpa [termBind_field, dataSeeView] using h2
      · have hbind : termBind (openImage t) (.field r' u') =
            .field r' (termBind (openImage t) u') := termBind_field _
        rw [hbind]
        cases hv_s : dataSeeView ι (selfModel η v) [r'] u' with
        | some o =>
          have hv_b := ih'.1 [r'] o hv_s
          simp [dataViewG, dataSeeView, hv_b, hv_s]
        | none =>
          cases hv_b : dataSeeView ι η [r'] (termBind (openImage t) u') with
          | some o =>
            have hL := interpretPath_eq_of_view_some_none (ι := ι) ht hc u' hu.1 [r'] o hv_b hv_s
            have hB1 : interpretPath ι η [r'] (termBind (openImage t) u') =
                interpretPath ι (selfModel η v) [r'] u' :=
              bridge_interpretPath ht hc fields [r'] u' hu.1
            simp [dataViewG, dataSeeView, hv_b, hv_s, Term.interpret, hL, ← hB1]
          | none =>
            have hB1 : interpretPath ι η [r'] (termBind (openImage t) u') =
                interpretPath ι (selfModel η v) [r'] u' :=
              bridge_interpretPath ht hc fields [r'] u' hu.1
            simp [dataViewG, dataSeeView, hv_b, hv_s, Term.interpret, hB1]
    | dataValue c xs =>
      have hdata : ∀ (a : Term), (some a) ∈ xs →
          dataViewG ι η (termBind (openImage t) a) = dataViewG ι (selfModel η v) a := by
        intro slotTerm ha
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
        have ha_decl : Term.Declared P C (Ctx.extend [] a) slotTerm :=
          declaredSlots_slot hu.1 hi
        have hlt : sizeOf slotTerm < n := by
          have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
          simp at hlt2 hn
          omega
        exact (ih (sizeOf slotTerm) hlt slotTerm ha_decl rfl).2
      have hslots : dataViewSlots ι η (bindSlots (openImage t) xs) =
          dataViewSlots ι (selfModel η v) xs := by
        clear hn hu
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
          cases x with
          | none =>
            simp only [bindSlots, slotBind, dataViewSlots]
            exact congrArg _ (ihx (fun a ha => hdata a (List.mem_cons_of_mem _ ha)))
          | some a =>
            have ih_a : dataViewG ι η (termBind (openImage t) a) =
                dataViewG ι (selfModel η v) a :=
              hdata a (by simp)
            simp only [bindSlots, slotBind, openSlot_bind (η := η) ht hc, dataViewSlots]
            congr 1
            exact ihx (fun a' ha' => hdata a' (List.mem_cons_of_mem _ ha'))
      constructor
      · intro rs o hv_s
        cases rs with
        | nil =>
          simp only [dataSeeView, termBind_dataValue] at hv_s ⊢
          rw [hslots]
          exact hv_s
        | cons r rs' =>
          obtain ⟨hc2, slotTerm, o', hslot, hviewS, hs, ho'⟩ :=
            dataSeeView_cons_dataValue_some (ι := ι) hv_s
          have ha_decl : Term.Declared P C (Ctx.extend [] a) slotTerm :=
            declaredSlots_slot hu.1 hslot
          have hlt : sizeOf slotTerm < n := by
            have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hslot)
            simp at hlt2 hn
            omega
          have hviewB : dataSeeView ι η rs' (termBind (openImage t) slotTerm) = some o' :=
            (ih (sizeOf slotTerm) hlt slotTerm ha_decl rfl).1 rs' o' hviewS
          have hslotB : (bindSlots (openImage t) xs)[r.position]? =
              some (some (termBind (openImage t) slotTerm)) := by
            rw [bindSlots_lookup_at, hslot]
            simp [slotBind, openSlot_bind (η := η) ht hc]
          simp [dataSeeView, termBind_dataValue, hc2, dataViewSlot_lookup, hslotB,
            hviewB, hs]
          rw [ho']
      · simp [dataViewG, dataSeeView, termBind_dataValue, hslots]
    | _ =>
      have hB1 : (termBind (openImage t) _).interpret ι η =
          Term.interpret ι (selfModel η v) _ :=
        bridge_interpret_term ht hc fields _ hu
      constructor
      · intro rs o hv_s
        cases rs <;> simp [dataSeeView] at hv_s
      · simp only [dataViewG, dataSeeView]
        exact hB1

private theorem bridge_dataSeeG {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
      (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
    (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) :
    dataSeeG ι η (termBind (openImage t) u) = dataSeeG ι (selfModel η v) u := by
  simp [dataSeeG, (bridge_view_and_dataViewG (ι := ι) ht hc fields u hu).2]


private theorem carrier_bridge {v : Val} {t : Term} {p : Pred} {a : Ty} {η : ObservationEnvModel}
    (ht : v.toTerm? = some t) (hc : t.Closed) (hp : p ∈ a.carrierFacts)
    (h : (p.open t).interpret ι η = true) : p.interpret ι (selfModel η v) = true := by
  have hself : t.interpret ι η = (Term.var 0).interpret ι (selfModel η v) :=
    (toTerm_interpret ht η).trans (openObservation ht hc η)
  have hInt : integerAs ι η t = integerAs ι (selfModel η v) (.var 0) := by
    simp only [integerAs_eq_integerD, hself]
  have lower (lo : Int) (hl : ((Pred.le (.integer lo) (.var 0)).open t).interpret ι η = true) :
      (Pred.le (.integer lo) (.var 0)).interpret ι (selfModel η v) = true := by
    change decide (integerAs ι η (.integer lo) ≤ integerAs ι η t) = true at hl
    rw [hInt] at hl
    exact hl
  have upper (hi : Int) (hu : ((Pred.le (.var 0) (.integer hi)).open t).interpret ι η = true) :
      (Pred.le (.var 0) (.integer hi)).interpret ι (selfModel η v) = true := by
    change decide (integerAs ι η t ≤ integerAs ι η (.integer hi)) = true at hu
    rw [hInt] at hu
    exact hu
  unfold Ty.carrierFacts at hp
  split at hp
  all_goals
    simp only [integerBounds, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals
    first
    | obtain rfl | rfl := hp
      · exact lower _ h
      · exact upper _ h
    | subst p
      change (Pred.decimalRepresented t).interpret ι η = true at h
      simpa only [Pred.interpret, Pred.atomValue, observeAs, hself] using h

private theorem typed_bridge_pred {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret ι η = (Term.field r (.var 0)).interpret ι (selfModel η v))
    (p : Pred) (hp : p.Declared P C [] (some a)) :
    (p.open t).interpret ι η = p.interpret ι (selfModel η v) := by
  change (predBind (openImage t) p).interpret ι η = p.interpret ι (selfModel η v)
  have bridge := fun u => bridge_interpret_term ht hc fields u
  induction p with
  | truth | falsity => rfl
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [predBind, Pred.interpret, ihp hp.1, ihq hp.2]
  | not p ih => simp only [predBind, Pred.interpret, ih hp]
  | eq l r | le l r | lt l r | compare _ _ l r =>
    simp only [predBind, Pred.interpret, Pred.atomValue, integerAs, observeAs,
      bridge l hp.1, bridge r hp.2] <;> rfl
  | floatClass _ _ u | decimalRepresented u | charactersIn u _ _ | member _ u _ =>
    simp only [predBind, Pred.interpret, Pred.atomValue, observeAs, bridge u hp]
  | constructorIs u _ =>
    simp only [predBind, Pred.interpret, Pred.atomValue, observeAs, bridge u hp.1]
  | obsEq _ a b =>
    simp only [predBind, Pred.interpret, Pred.atomValue, observeAs,
      bridge_dataSeeG ht hc fields a hp.1, bridge_dataSeeG ht hc fields b hp.2,
      bridge a hp.1, bridge b hp.2]

private theorem refine_bridge {P B Ψ Q C Φ v a t η} {p : Pred}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (valid : P.VarianceValid)
    (declared : p.Declared P C [] (some a))
    (ht : v.toTerm? = some t) (closed : t.Closed)
    (h : (p.open t).interpret ι η = true) : p.interpret ι (selfModel η v) = true := by
  rw [← typed_bridge_pred ht closed (self_field hv valid ht closed) p declared]
  exact h

theorem const_norm (c : Const) : (Const.type c).norm = Const.type c := by cases c <;> rfl
theorem const_meaning (P η) (c : Const) (hc : c.NumericRepresented) : ValueMeaning P η (Const.type c) (.const c) := by
  refine .mk ?_ ?_ ?_
  · rw [const_norm]; cases c <;> exact .const
  · rw [const_norm]; cases c <;> (intro p hp; cases hp)
  · exact hc.carrierFacts η

theorem closed_of_refs {t : Term} (h : t.References []) : t.Closed :=
  Term.varsIn_mono h (fun i hi => by obtain ⟨a,ha,_⟩ := hi; simp at ha)

private theorem snapshotMem_kind {snapshot k r t} (h : SnapshotMem snapshot k r t) : t.kind = k := by
  cases snapshot with
  | none => cases r <;> first | exact h.1 | cases h
  | some σ => exact h.2.1

private theorem checkedWitness_kind {P B Ψ o k r snapshot target req}
    (h : CheckedWitness P B Ψ o k r snapshot target req) : target.kind = k := by
  cases h with
  | plain _ _ ht _ _ => exact ht
  | request _ _ _ _ _ hm => exact snapshotMem_kind hm

/-- 閉じた型付き値の観測から、自己モデルで型域を読む。 -/
theorem carrierFacts_meaning_closed {P B Ψ Q C v a}
    (h : HasTypeVQ P B Ψ Q C [] [] v a) (η : ObservationEnvModel) :
    ∀ p ∈ a.carrierFacts, p.interpret ι (selfModel η v) = true := by
  intro p hp
  obtain ⟨s,hs⟩ := Ty.carrierFacts_hasSort hp
  obtain ⟨t,ht,hr⟩ := h.observation hs
  have he := h.carrierFacts p hp
  simp only [ht, Option.getD_some] at he
  have hw := closed_of_refs hr.references
  exact carrier_bridge ht hw hp (by
    apply he.sound_nil η
    simp [Ctx.facts])

mutual
  theorem typed_meaning_aux {P : Program} {B Ψ Q C Γ Φ v a} (valid : P.VarianceValid)
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a) (hΓ : Γ = []) (hΦ : Φ = []) :
      ValueMeaning P (fun _ => none) a v := by
    match h with
    | .V_Var hg _ => subst hΓ; simp at hg
    | .V_Const hc => exact const_meaning P _ _ hc.represented
    | .V_Lam .. => exact .mk .fn (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_DependentLam .. | .V_Closure .. | .V_Fun .. | .V_Prim .. | .V_Op .. | .V_OpR .. | .V_ExternalRef .. =>
      exact MeaningTransport.dependentFn_meaning
    | .V_ExternalHandle .. => exact .mk .external (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_PathBases .. => exact .mk .pathBases (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_ScopePattern .. => exact .mk .scopePattern (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Checked _ _ hm _ _ =>
      exact .of_scoped .checked ⟨_, selfObservation_checked _, by simp [Observation.sort, hm.1]⟩
    | .V_CheckedRequest _ _ _ _ _ hm _ =>
      exact .of_scoped .checkedRequest ⟨_, selfObservation_checkedRequest _ _, by simp [Observation.sort, hm.1]⟩
    | .V_CheckedAt w _ =>
      exact .of_scoped .checkedAt ⟨_, selfObservation_checkedAt _ _ _ _, by simp [Observation.sort, checkedWitness_kind w]⟩
    | .V_AtError hs =>
      rw [hs.errorType_eq]
      exact .mk (.atError ⟨rfl,hs.standard.2⟩) (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Map .. => exact .mk .map (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Set .. => exact .mk .set (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Dict .. => exact .mk .dict (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Raise .. => exact .mk .fn (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_LocRef .. => exact .mk .reference (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_LocLazy .. => exact .mk .lazy (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Bytes .. => exact .mk .bytes (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Con lookup n _ wf hs _ =>
      exact constructor_meaning lookup n wf (typed_meaning_auxs valid hs hΓ hΦ)
    | .V_Super .. => exact .mk .dict (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_List hs .. =>
      exact .mk (.list (typed_each_norm valid hs hΓ hΦ)) (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Sub hv sub .. =>
      have m := typed_meaning_aux valid hv hΓ hΦ
      subst hΓ hΦ
      exact valueMeaning_sub valid sub (by simp [Ctx.facts]) (by simp) m
    | .V_Normal hv => exact (ValueMeaning.norm_iff _ _ _ _).mpr (typed_meaning_aux valid hv hΓ hΦ)
    | .V_Refine hv _ ht _ _ he _ declared =>
      have m := typed_meaning_aux valid hv hΓ hΦ
      subst hΓ hΦ
      refine ValueMeaning.refined_iff.mpr ⟨m, ?_⟩
      have href := hv.observation_references ht
      exact refine_bridge hv valid declared ht (closed_of_refs href)
        (he.sound_nil _ (by simp [Ctx.facts]))
  theorem typed_meaning_auxs {P : Program} {B Ψ Q C Γ Φ vs as} (valid : P.VarianceValid)
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) (hΓ : Γ = []) (hΦ : Φ = []) :
      ValueMeanings P (fun _ => none) as vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (typed_meaning_aux valid hv hΓ hΦ) (typed_meaning_auxs valid hs hΓ hΦ)
  theorem typed_each_norm {P : Program} {B Ψ Q C Γ Φ vs a} (valid : P.VarianceValid)
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) (hΓ : Γ = []) (hΦ : Φ = []) :
      ValueMeaningEach P (fun _ => none) a.norm vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs =>
      exact .cons ((ValueMeaning.norm_iff _ _ _ _).mpr (typed_meaning_aux valid hv hΓ hΦ))
        (typed_each_norm valid hs hΓ hΦ)
end

end TypedMeaning

theorem typed_value_meaning_closed {P : Program} {B Ψ v a} (valid : P.VarianceValid)
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : ValueMeaning P (fun _ => none) a v :=
  TypedMeaning.typed_meaning_aux valid h rfl rfl

theorem inhabits_of_typed {P : Program} {B Ψ v a} (valid : P.VarianceValid)
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : Inhabits P a.norm v :=
  valueMeaning_inhabits_normal (typed_value_meaning_closed valid h)

theorem inhabits_of_typed_raw {P : Program} {B Ψ v a} (valid : P.VarianceValid)
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : Inhabits P a v :=
  (Inhabits.norm_all_iff _ _).mp (inhabits_of_typed valid h)

end
end Benitoite.Release.Refinement
