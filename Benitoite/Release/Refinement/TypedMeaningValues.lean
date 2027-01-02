import Benitoite.Release.Refinement.TypedMeaningPaths

/-! # 値の意味: 閉じた型付けから値の意味

項の解釈の橋、篩の橋、定数の意味と、閉じた型付けから値の意味と住むことを導く定理を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
namespace TypedMeaning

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
theorem carrierFacts_meaning_closed {P B Ψ Q C v a} (hlogic : P.logic = [])
    (h : HasTypeVQ P B Ψ Q C [] [] v a) (η : ObservationEnvModel) :
    ∀ p ∈ a.carrierFacts, p.interpret ι (selfModel η v) = true := by
  intro p hp
  obtain ⟨s,hs⟩ := Ty.carrierFacts_hasSort hp
  obtain ⟨t,ht,hr⟩ := h.observation hs
  obtain ⟨_, _, he⟩ := h.carrierFacts p hp
  rw [hlogic] at he
  simp only [ht, Option.getD_some] at he
  have hw := closed_of_refs hr.references
  exact carrier_bridge ht hw hp (by
    apply he.sound_nil η
    simp [Ctx.facts])

mutual
  theorem typed_meaning_aux {P : Program} {B Ψ Q C Γ Φ v a} (valid : P.VarianceValid) (hlogic : P.logic = [])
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
      exact constructor_meaning lookup n wf (typed_meaning_auxs valid hlogic hs hΓ hΦ)
    | .V_Super .. => exact .mk .dict (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_List hs .. =>
      exact .mk (.list (typed_each_norm valid hlogic hs hΓ hΦ)) (by intro p hp; cases hp) (by intro p hp; cases hp)
    | .V_Sub hv sub .. =>
      rw [hlogic] at sub
      have m := typed_meaning_aux valid hlogic hv hΓ hΦ
      subst hΓ hΦ
      exact valueMeaning_sub valid sub (by simp [Ctx.facts]) (by simp) m
    | .V_Normal hv => exact (ValueMeaning.norm_iff _ _ _ _).mpr (typed_meaning_aux valid hlogic hv hΓ hΦ)
    | .V_Refine hv _ ht _ _ he _ declared _ _ =>
      rw [hlogic] at he
      have m := typed_meaning_aux valid hlogic hv hΓ hΦ
      subst hΓ hΦ
      refine ValueMeaning.refined_iff.mpr ⟨m, ?_⟩
      have href := hv.observation_references ht
      exact refine_bridge hv valid declared ht (closed_of_refs href)
        (he.sound_nil _ (by simp [Ctx.facts]))
  theorem typed_meaning_auxs {P : Program} {B Ψ Q C Γ Φ vs as} (valid : P.VarianceValid) (hlogic : P.logic = [])
      (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) (hΓ : Γ = []) (hΦ : Φ = []) :
      ValueMeanings P (fun _ => none) as vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (typed_meaning_aux valid hlogic hv hΓ hΦ) (typed_meaning_auxs valid hlogic hs hΓ hΦ)
  theorem typed_each_norm {P : Program} {B Ψ Q C Γ Φ vs a} (valid : P.VarianceValid) (hlogic : P.logic = [])
      (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a) (hΓ : Γ = []) (hΦ : Φ = []) :
      ValueMeaningEach P (fun _ => none) a.norm vs := by
    match h with
    | .nil => exact .nil
    | .cons hv hs =>
      exact .cons ((ValueMeaning.norm_iff _ _ _ _).mpr (typed_meaning_aux valid hlogic hv hΓ hΦ))
        (typed_each_norm valid hlogic hs hΓ hΦ)
end

end TypedMeaning

theorem typed_value_meaning_closed {P : Program} {B Ψ v a} (valid : P.VarianceValid) (hlogic : P.logic = [])
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : ValueMeaning P (fun _ => none) a v :=
  TypedMeaning.typed_meaning_aux valid hlogic h rfl rfl

theorem inhabits_of_typed {P : Program} {B Ψ v a} (valid : P.VarianceValid) (hlogic : P.logic = [])
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : Inhabits P a.norm v :=
  valueMeaning_inhabits_normal (typed_value_meaning_closed valid hlogic h)

theorem inhabits_of_typed_raw {P : Program} {B Ψ v a} (valid : P.VarianceValid) (hlogic : P.logic = [])
    (h : HasTypeVQ P B Ψ Qempty [] [] [] v a) : Inhabits P a v :=
  (Inhabits.norm_all_iff _ _).mp (inhabits_of_typed valid hlogic h)

end
end Benitoite.Release.Refinement
