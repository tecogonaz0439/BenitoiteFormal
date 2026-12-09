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

private theorem self_data_args {P a d bs}
    (hd : Term.HasData P (Ctx.extend [] a) (.var 0) d bs) :
    ∃ as, a.norm.core = .data d as ∧ DataObservationLe P d as bs := by
  generalize hx : Term.var 0 = x at hd
  induction hd with
  | var ht hc =>
    cases hx
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at ht
    cases ht
    obtain ⟨as, hcore, rfl⟩ := (Ty.dataCore_shiftV_iff a 1 0 _ _).mp hc
    refine ⟨as,hcore,?_⟩
    simpa only [DataObservationLe, observationTypes_shiftV] using DataObservationLe.refl P _ as
  | value | field => cases hx
  | widen _ hrel ih =>
    obtain ⟨as, hcore, h⟩ := ih hx
    refine ⟨as, hcore, ?_⟩
    unfold DataObservationLe at h hrel ⊢
    have hl := h.length.1.trans h.length.2.symm
    simp only [observationTypes_length] at hl
    rw [← hl] at hrel
    exact h.trans hrel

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
    | _ => exact ⟨_, rfl, rfl⟩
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
    (h : ∀ i, ∃ s, ν i = some s ∧ s.observe ξ = ζ i ∧ s.interpret ξ = ζ i) :
    observeSlots ξ (bindSlots ν xs) = observeSlots ζ xs :=
  bridge_observe_slots xs ν ξ ζ (fun i => by
    obtain ⟨s, hbind, hobs, _⟩ := h i
    exact ⟨s, hbind, hobs⟩)
/-- 値の項の最上位は field 等の演算を含まない -/
theorem toTerm_interpret {v : Val} {t : Term} (ht : v.toTerm? = some t) (η) : t.interpret η = t.observe η := by
  unfold Val.toTerm? at ht
  split at ht <;> cases ht <;> rfl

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
    interpretFieldSlot η xs i = xs[i]?.join.map (Term.interpret η) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases x <;> cases i <;> simp [interpretFieldSlot, ih]

private theorem self_field {P B Ψ Q C Φ v a t η}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (valid : P.VarianceValid)
    (ht : v.toTerm? = some t) (hc : t.Closed) (r : FieldRef)
    (hd : r.Declared P C (Ctx.extend [] a) (.var 0)) :
    (Term.field r t).interpret η = (Term.field r (.var 0)).interpret (selfModel η v) := by
  have hmodel := openObservation ht hc η
  have hval := (toTerm_interpret ht η).trans hmodel
  cases t
  case' dataValue c xs =>
    simp only [Term.observe] at hmodel
    simp only [Term.interpret, ← hmodel, interpretFieldSlot_get, observeSlots_lookup_at]
    by_cases he : c = r.constructor
    · cases hi : xs[r.position]? with
      | none => simp [he]
      | some slot =>
        cases slot with
        | none => simp [he]
        | some argument =>
          obtain ⟨o, ho, hsort⟩ := self_slot_observed hv valid hd (he ▸ ht) hi η
          simp [he, ho, hsort, Term.observe_sound ho]
    · simp [he]
  all_goals
    simp only [Term.interpret, ← hval]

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

mutual
  private theorem bridge_interpret_term {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret η = (Term.field r (.var 0)).interpret (selfModel η v))
      (u : Term) (hu : u.Declared P C (Ctx.extend [] a)) :
      (termBind (openImage t) u).interpret η = u.interpret (selfModel η v) := by
    cases u
    case' var i =>
      cases i with
      | zero => exact (toTerm_interpret ht η).trans (openObservation ht hc η)
      | succ n => rfl
    case' listValue xs =>
      simp only [termBind_listValue, Term.interpret, bridge_observe_slots _ _ _ _ (openImage_observes ht hc η)]
    case' setValue xs =>
      simp only [termBind_setValue, Term.interpret, bridge_observe_slots _ _ _ _ (openImage_observes ht hc η)]
    case' dataValue c xs =>
      simp only [termBind_dataValue, Term.interpret, bridge_observe_slots _ _ _ _ (openImage_observes ht hc η)]
    case' mapValue ks vs =>
      simp only [termBind_mapValue, Term.interpret, bridge_observe_slots _ _ _ _ (openImage_observes ht hc η)]
    case' field r u =>
      have ih := bridge_interpret_term ht hc fields u hu.1
      simp only [termBind_field]
      cases u
      case' var i =>
        cases i with
        | zero => exact fields r hu.2
        | succ i => rfl
      case' dataValue c xs =>
        simp only [termBind_dataValue, Term.interpret, bridge_interpret_slots ht hc fields xs hu.1.1]
      all_goals
        simp [Term.interpret] at ih ⊢ <;> rw [ih]
    case' add a b =>
      simp only [termBind_add, Term.interpret, bridge_interpret_term ht hc fields _ hu.1,
        bridge_interpret_term ht hc fields _ hu.2]
    case' neg a =>
      simp only [termBind_neg, Term.interpret, bridge_interpret_term ht hc fields a hu]
    case' scale k a =>
      simp only [termBind_scale, Term.interpret, bridge_interpret_term ht hc fields a hu]
    case' measure m a =>
      simp only [termBind_measure, Term.interpret, bridge_interpret_term ht hc fields a hu]
    all_goals rfl
  termination_by structural u

  private theorem bridge_interpret_slots {P C a v t η}
      (ht : v.toTerm? = some t) (hc : t.Closed)
      (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret η = (Term.field r (.var 0)).interpret (selfModel η v))
      (xs : List (Option Term)) (hxs : declaredSlots P C (Ctx.extend [] a) xs) (i : Nat) :
      interpretFieldSlot η (bindSlots (openImage t) xs) i =
        interpretFieldSlot (selfModel η v) xs i := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => rfl
        | succ i => simpa only [bindSlots, slotBind, interpretFieldSlot] using
            bridge_interpret_slots ht hc fields xs hxs.2 i
      | some u =>
        simp only [bindSlots, slotBind, openSlot_bind (η := η) ht hc]
        cases i with
        | zero =>
          exact congrArg some (bridge_interpret_term ht hc fields u hxs.1)
        | succ i => simpa only [interpretFieldSlot] using
            bridge_interpret_slots ht hc fields xs hxs.2 i
  termination_by structural xs
end

private theorem carrier_bridge {v : Val} {t : Term} {p : Pred} {a : Ty} {η : ObservationEnvModel}
    (ht : v.toTerm? = some t) (hc : t.Closed) (hp : p ∈ a.carrierFacts)
    (h : (p.open t).interpret η = true) : p.interpret (selfModel η v) = true := by
  have hself : t.interpret η = (Term.var 0).interpret (selfModel η v) :=
    (toTerm_interpret ht η).trans (openObservation ht hc η)
  have hInt : integerAs η t = integerAs (selfModel η v) (.var 0) := by
    simp only [integerAs_eq_integerD, hself]
  have lower (lo : Int) (hl : ((Pred.le (.integer lo) (.var 0)).open t).interpret η = true) :
      (Pred.le (.integer lo) (.var 0)).interpret (selfModel η v) = true := by
    change decide (integerAs η (.integer lo) ≤ integerAs η t) = true at hl
    rw [hInt] at hl
    exact hl
  have upper (hi : Int) (hu : ((Pred.le (.var 0) (.integer hi)).open t).interpret η = true) :
      (Pred.le (.var 0) (.integer hi)).interpret (selfModel η v) = true := by
    change decide (integerAs η t ≤ integerAs η (.integer hi)) = true at hu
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
      change (Pred.decimalRepresented t).interpret η = true at h
      simpa only [Pred.interpret, Pred.atomValue, observeAs, hself] using h

private theorem typed_bridge_pred {P C a v t η}
    (ht : v.toTerm? = some t) (hc : t.Closed)
    (fields : ∀ (r : FieldRef), r.Declared P C (Ctx.extend [] a) (.var 0) →
        (Term.field r t).interpret η = (Term.field r (.var 0)).interpret (selfModel η v))
    (p : Pred) (hp : p.Declared P C [] (some a)) :
    (p.open t).interpret η = p.interpret (selfModel η v) := by
  change (predBind (openImage t) p).interpret η = p.interpret (selfModel η v)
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

private theorem refine_bridge {P B Ψ Q C Φ v a t η} {p : Pred}
    (hv : HasTypeVQ P B Ψ Q C [] Φ v a) (valid : P.VarianceValid)
    (declared : p.Declared P C [] (some a))
    (ht : v.toTerm? = some t) (closed : t.Closed)
    (h : (p.open t).interpret η = true) : p.interpret (selfModel η v) = true := by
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

/-- 閉じた型付き値の観測から、自己モデルで型域を読む。 -/
theorem carrierFacts_meaning_closed {P B Ψ Q C v a}
    (h : HasTypeVQ P B Ψ Q C [] [] v a) (η : ObservationEnvModel) :
    ∀ p ∈ a.carrierFacts, p.interpret (selfModel η v) = true := by
  intro p hp
  obtain ⟨s,hs⟩ := Ty.carrierFacts_hasSort hp
  obtain ⟨t,ht,hr⟩ := h.observation hs
  have he := h.carrierFacts p hp
  simp only [ht, Option.getD_some] at he
  have hw := closed_of_refs hr.references
  exact carrier_bridge ht hw hp (by
    apply he.sound η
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
    | .V_Checked .. => exact .of_scoped .checked
    | .V_CheckedRequest .. => exact .of_scoped .checkedRequest
    | .V_CheckedAt .. => exact .of_scoped .checkedAt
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
      exact valueMeaning_sub valid sub (by simp [Ctx.facts]) m
    | .V_Normal hv => exact (ValueMeaning.norm_iff _ _ _ _).mpr (typed_meaning_aux valid hv hΓ hΦ)
    | .V_Refine hv _ ht _ _ he _ declared =>
      have m := typed_meaning_aux valid hv hΓ hΦ
      subst hΓ hΦ
      refine ValueMeaning.refined_iff.mpr ⟨m, ?_⟩
      have href := hv.observation_references ht
      exact refine_bridge hv valid declared ht (closed_of_refs href)
        (he.sound _ (by simp [Ctx.facts]))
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
