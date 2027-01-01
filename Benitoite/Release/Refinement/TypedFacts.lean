import Benitoite.Release.Refinement.NumericRepresented
import Benitoite.Release.Refinement.AdmissibleMap
import Benitoite.Release.Refinement.VarianceTransport
import Benitoite.Release.Refinement.ScopePublicValues

/-!
# 型付きの値から得る整数観測と篩の事実

置換の定理を使わずに、元の型付けの導出から事実を取り出す。
-/
namespace Benitoite.Release.Refinement

variable {P : Program}

theorem Ty.LeQ.integerCarrier {Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) :
    a.IntegerCarrier ↔ b.IntegerCarrier := by
  match h with
  | .refl => rfl
  | .convert he =>
    change a.HasSort .integer ↔ b.HasSort .integer
    rw [←Ty.hasSort_norm a, ←Ty.hasSort_norm b, he]
  | .trans h₁ h₂ => exact h₁.integerCarrier.trans h₂.integerCarrier
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ => rfl
  | .forget | .introduce .. => rfl
  | .refine hv .. => exact hv.integerCarrier
  | .dependentFn _ | .scoped _ => rfl
  | .scoped_forget => simp [Ty.IntegerCarrier, Ty.HasSort, Ty.sort?]

theorem HasTypeVsQ.length {P B store Q C Γ Φ vs as}
    (h : HasTypeVsQ P B store Q C Γ Φ vs as) : vs.length = as.length := by
  match h with
  | .nil => rfl
  | .cons _ hs => exact congrArg Nat.succ hs.length

/-- 観測の型が型変数の型より大きい型は、観測の型が等しい。 -/
theorem Ty.LeQ.obs_of_flexible {P Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) (hf : b.ObsFlexible) :
    a.observationType = b.observationType := by
  match h with
  | .refl => rfl
  | .convert he => rw [← Ty.observationType_norm a, he, Ty.observationType_norm]
  | .trans h g =>
    have hg := g.obs_of_flexible hf
    exact (h.obs_of_flexible ((Ty.obsFlexible_iff_of_observationType hg).mpr hf)).trans hg
  | .forget => simp only [Ty.observationType]
  | .introduce .. => simp only [Ty.observationType]
  | .refine (a := a) (b := b) (p := p) (q := q) h .. =>
    have hr (c : Ty) (r : Pred) : (Ty.refined c r).observationType = c.observationType := by
      simp only [Ty.observationType]
    rw [hr, hr]
    exact h.obs_of_flexible ((Ty.obsFlexible_iff_of_observationType (hr b q)).mp hf)
  | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ | .dependentFn _ | .scoped _ | .scoped_forget
  | .data _ => simp [Ty.ObsFlexible, Ty.observationType] at hf

/-- 観測の型が型変数である型の値の観測は、観測の型の等しい変数である。 -/
theorem HasTypeVQ.flexible {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hf : a.ObsFlexible) {t : Term} (ht : v.toTerm? = some t) :
    ∃ x b, t = .var x ∧ Γ[x]? = some (some b) ∧ b.observationType = a.observationType := by
  match h with
  | .V_Var hi _ => cases ht; exact ⟨_, _, rfl, hi, rfl⟩
  | .V_Normal (a := a') hv =>
    have ho := Ty.observationType_norm a'
    obtain ⟨x, b, rfl, hx, hb⟩ := hv.flexible ((Ty.obsFlexible_iff_of_observationType ho).mp hf) ht
    exact ⟨x, b, rfl, hx, hb.trans ho.symm⟩
  | .V_Sub hv hl _ _ _ _ _ _ =>
    have ho := hl.obs_of_flexible hf
    obtain ⟨x, b, rfl, hx, hb⟩ := hv.flexible ((Ty.obsFlexible_iff_of_observationType ho).mpr hf) ht
    exact ⟨x, b, rfl, hx, hb.trans ho⟩
  | .V_Refine (a := a') (p := p) hv .. =>
    have ho : (Ty.refined a' p).observationType = a'.observationType := by simp only [Ty.observationType]
    obtain ⟨x, b, rfl, hx, hb⟩ := hv.flexible ((Ty.obsFlexible_iff_of_observationType ho).mp hf) ht
    exact ⟨x, b, rfl, hx, hb.trans ho.symm⟩
  | .V_Const (c := c) _ => cases c <;> simp [Const.type, Ty.ObsFlexible, Ty.observationType] at hf
  | .V_AtError hs =>
    rw [hs.errorType_eq] at hf
    simp [atErrorType, Ty.ObsFlexible, Ty.observationType] at hf
  | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ | .V_List _ _ _ _ | .V_Con _ _ _ _ _ _
  | .V_Super _ _ _ _ | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ | .V_Bytes _
  | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_ExternalRef _ _ _ _
  | .V_ExternalHandle _ _ _ _ _ _ _ | .V_Map _ _ _ _ _ _ | .V_Set _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _
  | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ | .V_CheckedRequest _ _ _ _ _ _ _
  | .V_CheckedAt _ _ => first | (cases ht; done) | (simp [Ty.ObsFlexible, Ty.observationType] at hf; done)

mutual
  theorem HasTypeVQ.observation_declared {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) {t : Term} (ht : v.toTerm? = some t) :
      Term.Declared P C Γ t := by
    match h with
    | .V_Var hi ho => cases ht; exact ⟨_, hi, ho⟩
    | .V_Const (c := c) _ => cases c <;> cases ht <;> trivial
    | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ => cases ht
    | .V_List hv _ _ _ => cases ht; exact HasTypeEachQ.observation_declared hv
    | .V_Con hc _ _ _ hv _ =>
      cases ht
      exact ⟨HasTypeVsQ.observation_declared hv, _, hc,
        by simpa only [Val.toTermSlots_length, List.length_map] using hv.length⟩
    | .V_Super _ _ _ _ => cases ht
    | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ => cases ht
    | .V_Bytes _ => cases ht; trivial
    | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _ | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => cases ht
    | .V_Map hk hv _ _ _ _ => cases ht; exact ⟨HasTypeEachQ.observation_declared hk, HasTypeEachQ.observation_declared hv⟩
    | .V_Set hv _ _ => cases ht; exact HasTypeEachQ.observation_declared hv
    | .V_PathBases _ | .V_ScopePattern _ _ _ => cases ht
    | .V_Checked _ _ _ _ _ | .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => cases ht; trivial
    | .V_AtError hs => cases ht; exact hs.error_observation_declared
    | .V_Normal hv => exact hv.observation_declared ht
    | .V_Sub hv _ _ _ _ _ _ _ => exact hv.observation_declared ht
    | .V_Refine hv _ _ _ _ _ _ _ _ _ _ => exact hv.observation_declared ht
  theorem HasTypeVsQ.observation_declared {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) : declaredSlots P C Γ (Val.toTermSlots vs) := by
    match h with
    | .nil => trivial
    | .cons hv hs =>
      refine ⟨?_, HasTypeVsQ.observation_declared hs⟩
      cases he : Val.toTerm? _ with
      | none => trivial
      | some t => exact hv.observation_declared he
  theorem HasTypeEachQ.observation_declared {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) :
      declaredSlots P C Γ (Val.toTermSlots vs) := by
    match h with
    | .nil => trivial
    | .cons hv hs =>
      refine ⟨?_, HasTypeEachQ.observation_declared hs⟩
      cases he : Val.toTerm? _ with
      | none => trivial
      | some t => exact hv.observation_declared he
end


mutual
  theorem HasTypeVQ.observation_references {P B store Q C Γ Φ v a}
      (h : HasTypeVQ P B store Q C Γ Φ v a) {t : Term} (ht : v.toTerm? = some t) :
      t.References Γ := by
    match h with
    | .V_Var hg ho => cases ht; exact ⟨_, hg, ho⟩
    | .V_Const (c := c) _ => cases c <;> cases ht <;> trivial
    | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ => cases ht
    | .V_List hv _ _ _ => cases ht; exact HasTypeEachQ.observation_references hv
    | .V_Con _ _ _ _ hv _ => cases ht; exact HasTypeVsQ.observation_references hv
    | .V_Super _ _ _ _ => cases ht
    | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ => cases ht
    | .V_Bytes _ => cases ht; trivial
    | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _ | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => cases ht
    | .V_Map hk hv _ _ _ _ => cases ht; exact ⟨HasTypeEachQ.observation_references hk, HasTypeEachQ.observation_references hv⟩
    | .V_Set hv _ _ => cases ht; exact HasTypeEachQ.observation_references hv
    | .V_PathBases _ | .V_ScopePattern _ _ _ => cases ht
    | .V_Checked _ _ _ _ _ | .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => cases ht; trivial
    | .V_AtError (detail := d) _ => cases ht; exact ⟨d.publicTree.toTerm_varsIn _, trivial⟩
    | .V_Normal hv => exact hv.observation_references ht
    | .V_Sub hv _ _ _ _ _ _ _ => exact hv.observation_references ht
    | .V_Refine hv _ _ _ _ _ _ _ _ _ _ => exact hv.observation_references ht
  theorem HasTypeVsQ.observation_references {P B store Q C Γ Φ vs as}
      (h : HasTypeVsQ P B store Q C Γ Φ vs as) : varsInSlots Γ.Readable (Val.toTermSlots vs) := by
    match h with
    | .nil => trivial
    | .cons hv hs =>
      refine ⟨?_, HasTypeVsQ.observation_references hs⟩
      cases he : Val.toTerm? _ with
      | none => trivial
      | some t => exact hv.observation_references he
  theorem HasTypeEachQ.observation_references {P B store Q C Γ Φ vs a}
      (h : HasTypeEachQ P B store Q C Γ Φ vs a) :
      varsInSlots Γ.Readable (Val.toTermSlots vs) := by
    match h with
    | .nil => trivial
    | .cons hv hs =>
      refine ⟨?_, HasTypeEachQ.observation_references hs⟩
      cases he : Val.toTerm? _ with
      | none => trivial
      | some t => exact hv.observation_references he
end

private theorem const_observation {B c sort} (h : ConstOK B c) (hi : (Const.type c).HasSort sort) :
    ∃ t, (Val.const c).toTerm? = some t ∧ t.HasSort Γ sort := by
  cases c <;> simp_all [Const.type, Ty.HasSort, Ty.sort?, Val.toTerm?,
    Term.HasSort, Term.Shape, Term.References, Term.VarsIn]

theorem HasTypeVQ.observation {P B store Q C Γ Φ v a sort}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hi : a.HasSort sort) :
    ∃ t, v.toTerm? = some t ∧ t.HasSort Γ sort := by
  match h with
  | .V_Var hg ho => exact ⟨_, rfl, ⟨a, hg, ho⟩, a, hg, hi⟩
  | .V_Const hc => exact const_observation hc hi
  | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ => cases hi
  | .V_List hv _ _ _ =>
    have hs : sort = .list := (Option.some.inj hi).symm
    exact ⟨_, rfl, HasTypeEachQ.observation_references hv, hs⟩
  | .V_Con _ _ _ _ hv _ => exact ⟨_, rfl, HasTypeVsQ.observation_references hv, (Option.some.inj hi).symm⟩
  | .V_Super _ _ _ _ => cases hi
  | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ => cases hi
  | .V_Bytes _ => exact ⟨_, rfl, trivial, (Option.some.inj hi).symm⟩
  | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _ | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => cases hi
  | .V_Map hk hv _ _ _ _ => exact ⟨_, rfl, ⟨HasTypeEachQ.observation_references hk, HasTypeEachQ.observation_references hv⟩, (Option.some.inj hi).symm⟩
  | .V_Set hv _ _ => exact ⟨_, rfl, HasTypeEachQ.observation_references hv, (Option.some.inj hi).symm⟩
  | .V_PathBases _ | .V_ScopePattern _ _ _ => cases hi
  | .V_Checked _ _ hm _ _ =>
    exact ⟨_, rfl, trivial, by simpa [Term.Shape, hm.1] using (Option.some.inj hi).symm⟩
  | .V_CheckedRequest _ _ _ _ _ hm _ =>
    exact ⟨_, rfl, trivial, by simpa [Term.Shape, hm.1] using (Option.some.inj hi).symm⟩
  | .V_CheckedAt (target := target) (k := k) (snapshot := snapshot) (range := range) hw _ =>
    have hk : target.kind = k := by
      cases hw with
      | plain _ _ ht _ => exact ht
      | request _ _ _ _ _ hm => cases snapshot <;> cases range <;> simp_all [SnapshotMem, RangeExpr.Mem, Scope.Domain.Range.MemK]
    exact ⟨_, rfl, trivial, by simpa [Term.Shape, hk] using (Option.some.inj hi).symm⟩
  | .V_AtError hs =>
    rw [hs.errorType_eq] at hi
    exact ⟨_, rfl, ⟨(Detail.publicTree _).toTerm_varsIn _, trivial⟩, (Option.some.inj hi).symm⟩
  | .V_Normal hv => exact hv.observation ((Ty.hasSort_norm _ _).mp hi)
  | .V_Sub hv hl _ _ _ _ _ _ => exact hv.observation (hl.hasSort_source hi)
  | .V_Refine hv _ _ _ _ _ _ _ _ _ _ => exact hv.observation hi

/-- 型付きの値の観測は、値の型に合う（data の核のときは与えた `HasData` を用いる）。 -/
theorem HasTypeVQ.slotFits_of {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) {t : Term} (ht : v.toTerm? = some t)
    (hdata : ∀ d us, a.norm.core = .data d us → Term.HasData P Γ t d us) : Term.SlotFits P Γ t a := by
  by_cases hd : ∃ d us, a.norm.core = .data d us
  · obtain ⟨d, us, hd⟩ := hd
    exact .data hd (hdata d us hd)
  · cases hs : a.sort? with
    | some s =>
      have hne : s ≠ .data := by
        rintro rfl
        exact hd (Ty.dataCore_of_hasSort_data hs)
      obtain ⟨t', ht', hsh⟩ := h.observation hs
      rw [ht] at ht'
      cases ht'
      exact .sorted hs hne hsh.2
    | none =>
      by_cases hf : a.ObsFlexible
      · obtain ⟨x, b, rfl, hx, hb⟩ := h.flexible hf ht
        exact .var hx hb
      · exact .rigid hs hf

mutual
  theorem HasTypeVQ.data_observation {P B store Q C Γ Φ v a d ts}
      (h : HasTypeVQ P B store Q C Γ Φ v a) (hd : a.norm.core = .data d ts)
      {t : Term} (ht : v.toTerm? = some t) : Term.HasData P Γ t d ts := by
    match h with
    | .V_Var hi ho => cases ht; exact .var hi hd
    | .V_Const (c := c) _ => cases c <;> cases hd
    | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ | .V_List _ _ _ _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_Con hc hn _ hwf hv _ =>
      simp only [Ty.norm, Ty.core, Ty.data.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      cases ht
      exact .value hc rfl (by simpa only [Ty.normTys_eq_map, List.length_map] using hn.symm)
        (by simpa only [Val.toTermSlots_length, List.length_map] using hv.length)
        (HasTypeVsQ.slotsFit hv rfl (fun a ha => by rw [hn]; exact hwf a ha))
    | .V_Super _ _ _ _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ | .V_Bytes _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_Map _ _ _ _ _ _ | .V_Set _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ |
        .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => first | exact False.elim (Ty.notDataCore_dependentFn hd) | cases hd
    | .V_AtError hs =>
      rw [hs.errorType_eq] at hd
      simp only [atErrorType, Ty.norm, Ty.core, Ty.normTys] at hd
      cases hd
      cases ht
      exact hs.error_data
    | .V_Normal hv => exact hv.data_observation (by simpa only [Ty.norm_idem] using hd) ht
    | .V_Sub hv hl _ _ _ _ _ _ =>
      obtain ⟨us, hu, hs⟩ := hl.dataCore_source hd
      exact .widen (hv.data_observation hu ht) (DataObservationLe.of_args hs)
    | .V_Refine hv _ _ _ _ _ _ _ _ _ _ => exact hv.data_observation (by simpa only [Ty.refined_norm_core] using hd) ht

  /-- 構成子の値の各欄の観測は、宣言の欄の型（型引数を代入したもの）に合う。 -/
  theorem HasTypeVsQ.slotsFit {P B store Q C Γ Φ vs bs}
      (h : HasTypeVsQ P B store Q C Γ Φ vs bs) {ts : List Ty} {as : List Ty}
      (hb : bs = as.map (Ty.subst ts [])) (hw : ∀ a ∈ as, a.WF 0 ts.length 0) :
      Term.SlotsFit P Γ (Ty.normTys ts) (Val.toTermSlots vs) as := by
    match h with
    | .nil =>
      cases as with
      | nil => exact .nil
      | cons _ _ => cases hb
    | .cons (v := v) hx hs =>
      cases as with
      | nil => cases hb
      | cons a as =>
        simp only [List.map_cons, List.cons.injEq] at hb
        have hrest := HasTypeVsQ.slotsFit hs hb.2 (fun a ha => hw a (List.mem_cons_of_mem _ ha))
        cases hv : v.toTerm? with
        | none =>
          simp only [Val.toTermSlots, hv]
          exact .none hrest
        | some t =>
          simp only [Val.toTermSlots, hv]
          refine .some (by simpa only [Ty.normTys_eq_map, List.length_map] using hw a List.mem_cons_self) ?_ hrest
          rw [Ty.subst_norm_images, ← hb.1]
          exact hx.slotFits_of hv (fun d us hd => HasTypeVQ.data_observation hx hd hv)
end

theorem substTyValues_var (a : Ty) : substTyValues Val.var a = a.norm := by
  change (a.rawBind (valEnv Val.var)).norm = a.norm
  have he : valEnv Val.var = renEnv id := rfl
  rw [he,Ty.rawBind_id]

/-- 型付きの値の像は、data の観測・sort の形・型変数の型の変数を保つ。 -/
theorem DataImages.ofTyped {P B Ψ Q C Γ Δ Ξ} (σ : Nat → Val)
    (h : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → Ordinary a →
      HasTypeVQ P B Ψ Q C Δ Ξ (σ i) (substTyValues σ a)) :
    DataImages P Γ Δ (valEnv σ).values := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a d ts hi hd
    have hv := h i a hi (Ty.ordinary_of_dataCore hd)
    have hs := Ty.hasSort_bind (Ty.hasSort_of_dataCore hd) (valEnv σ)
    obtain ⟨t, ht, _⟩ := hv.observation hs
    have hh : (substTyValues σ a).norm.core = .data d (bindDataArgs (valEnv σ).values ts) := by
      simpa only [substTyValues, Ty.bind, valEnv, Ty.rawSubstV_eq_rawBind, Ty.norm_idem] using
        Ty.dataCore_substV hd (valEnv σ).values
    simpa only [termBind_var, valEnv, ht, Option.getD_some] using hv.data_observation hh ht
  · intro i a s hi hs
    obtain ⟨t, ht, hsh⟩ := (h i a hi hs.ordinary).observation (Ty.hasSort_bind hs (valEnv σ))
    exact ⟨t, ht, hsh.2⟩
  · intro i a hi hf t ht
    have ho : (substTyValues σ a).observationType = a.observationType :=
      Ty.observationType_substV (valEnv σ).values a
    obtain ⟨x, b, rfl, hx, hb⟩ :=
      (h i a hi hf.ordinary).flexible ((Ty.obsFlexible_iff_of_observationType ho).mpr hf) ht
    exact ⟨x, b, rfl, hx, hb.trans ho⟩

theorem HasTypeVQ.integer_observation {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hi : a.IntegerCarrier) :
    ∃ t, v.toTerm? = some t ∧ termSorted Γ t := h.observation hi

theorem HasTypeVQ.toTerm_of_integerCarrier {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) (hi : a.IntegerCarrier) :
    ∃ t, v.toTerm? = some t := by
  obtain ⟨t, ht, _⟩ := h.observation hi
  exact ⟨t, ht⟩

@[simp] theorem Pred.open_lift (p : Pred) (t : Term) : p.lift.open t = p := by
  simp only [Pred.open, Pred.lift, predBind_comp]
  exact predBind_id p

theorem Const.NumericRepresented.assume {c : Const} (hc : c.NumericRepresented)
    (Ξ : List Pred) : ∀ p ∈ c.type.assume,
    Entails [] .empty S Ξ (p.openOptional (Val.const c).toTerm?) := by
  intro p hp
  cases c <;> simp only [Const.type, Ty.assume, Ty.carrierFacts, Ty.core,
    Ty.refinementPredicates, List.append_nil, integerBounds, List.mem_cons,
    List.not_mem_nil, or_false] at hp <;> try contradiction
  all_goals first
    | (rcases hp with rfl | rfl
       all_goals
         simp only [Val.toTerm?, Pred.openOptional, predBind, termBind_var,
           termBind_integer, Option.getD_some]
         apply Entails.integer_le
         first | exact hc.1 | exact hc.2 | omega)
    | skip
  case integer n =>
    rcases hp with rfl | rfl
    · exact Entails.integer_le n.property.1
    · exact Entails.integer_le n.property.2
  case byte n =>
    rcases hp with rfl | rfl
    · apply Entails.integer_le
      change (0 : Int) ≤ (n : Int)
      omega
    · apply Entails.integer_le
      change (n : Int) ≤ 255
      change n ≤ 255 at hc
      omega
  case decimal n scale =>
    subst p
    apply Entails.closed
    · trivial
    · exact ⟨by trivial, rfl⟩
    · simp [Pred.evalClosed, Pred.evalWith, Pred.atomReady, Pred.atomValue,
        termReady, Pred.openOptional, Val.toTerm?, predBind, termBind_var,
        observeAs, Term.interpret, Observation.sort, Const.NumericRepresented,
        Pred.WF, Pred.VarsIn, Term.VarsIn, Pred.Sorted, Term.HasSort,
        Term.Shape, Term.References, Term.observe] at hc ⊢
      omega

/-- 型付きの値の項で自己を開く置換は、値の型の表から文脈の表へ sort を保つ。 -/
theorem HasTypeVQ.openSorted {P B store Q C Γ Φ v a} (h : HasTypeVQ P B store Q C Γ Φ v a)
    {ν : ObservationEnv} (h0 : ∀ t, v.toTerm? = some t → ν 0 = some t)
    (hs : ∀ j, ν (j+1) = some (.var j)) :
    ν.SortPreserving (Ctx.sortTable (some a :: Γ)) Γ.sortTable := by
  apply ObservationEnv.SortPreserving.ofCons (σ := a.sortSlot) (S := Γ.sortTable) _ hs
  intro hσ
  obtain ⟨s, hs', he⟩ := Ty.sortSlot_ne_unobserved hσ
  obtain ⟨t, ht, hts⟩ := h.observation hs'
  rw [he]
  exact ⟨t, h0 t ht, Term.Shape.sortsAs hts.2⟩

theorem HasTypeVQ.assume {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) :
    ∀ p ∈ a.assume, Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.open (v.toTerm?.getD (.integer 0))) := by
  match h with
  | .V_Var hg _ =>
    intro p hp
    exact .hyp (List.mem_append_left _ (Ctx.mem_facts.mpr ⟨_, _, p, hg, hp, rfl⟩))
  | .V_Const (c := c) hc =>
    cases c <;> try (simpa only [Val.toTerm?, Pred.openOptional_some, Option.getD_some] using hc.represented.assume (Γ.facts ++ Φ))
    all_goals intro p hp; cases hp
  | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ | .V_List _ _ _ _ => intro p hp; cases hp
  | .V_Con _ _ _ _ _ _ | .V_Super _ _ _ _ | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ | .V_Bytes _ => intro p hp; cases hp
  | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _
  | .V_Map _ _ _ _ _ _ | .V_Set _ _ _
  | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => intro p hp; cases hp
  | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ |
      .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => intro p hp; cases hp
  | .V_AtError hs => rw [hs.errorType_eq]; intro p hp; cases hp
  | .V_Normal hv =>
    simpa only [Ty.assume_norm] using hv.assume
  | .V_Sub hv hl _ _ _ _ _ _ =>
    intro p hp
    apply ((hl.assume_nil p hp).bindS (fun i => match i with
      | 0 => some (v.toTerm?.getD (.integer 0)) | j+1 => some (.var j))
      (hv.openSorted (fun t ht => by simp [ht]) (fun _ => rfl))).cut
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hr with hr | hr
    · exact hv.assume r hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      change Entails [] .empty _ _ (s.lift.open _)
      rw [Pred.open_lift]
      exact .hyp hs
  | .V_Refine hv hsort ht _ _ he hda hdp _ _ _ =>
    intro p hp
    rw [Ty.assume_refined hsort.ordinary] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hv.assume p hp
    · simp only [ht, Option.getD_some]
      apply Entails.conjuncts he.stripScope_nil
      rw [Pred.open, Pred.conjuncts_bind]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem HasTypeVQ.assume_optional {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) :
    ∀ p ∈ a.assume, Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.openOptional v.toTerm?) := by
  match h with
  | .V_Var hg _ =>
    intro p hp
    exact .hyp (List.mem_append_left _ (Ctx.mem_facts.mpr ⟨_, _, p, hg, hp, rfl⟩))
  | .V_Const hc =>
    exact hc.represented.assume _
  | .V_DependentLam .. | .V_Closure .. | .V_Lam _ _ _ _ _ | .V_List _ _ _ _ => intro p hp; cases hp
  | .V_Con _ _ _ _ _ _ | .V_Super _ _ _ _ | .V_Raise .. | .V_LocRef _ _ | .V_LocLazy _ _ | .V_Bytes _ => intro p hp; cases hp
  | .V_Fun _ _ _ _ _ | .V_Prim _ _ _ _ _ | .V_Op _ _ _ _ _ | .V_OpR _ _ _ _ _ | .V_Dict _ _ _ _ _ _ _ _ _
  | .V_Map _ _ _ _ _ _ | .V_Set _ _ _
  | .V_ExternalRef _ _ _ _ | .V_ExternalHandle _ _ _ _ _ _ _ => intro p hp; cases hp
  | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Checked _ _ _ _ _ |
      .V_CheckedRequest _ _ _ _ _ _ _ | .V_CheckedAt _ _ => intro p hp; cases hp
  | .V_AtError hs => rw [hs.errorType_eq]; intro p hp; cases hp
  | .V_Normal hv =>
    simpa only [Ty.assume_norm] using hv.assume_optional
  | .V_Sub hv hl _ _ _ _ _ _ =>
    intro p hp
    apply ((hl.assume_nil p hp).bindS (fun i => match i with
      | 0 => v.toTerm? | j+1 => some (.var j)) (hv.openSorted (fun t ht => ht) (fun _ => rfl))).cut
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hr with hr | hr
    · exact hv.assume_optional r hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      change Entails [] .empty _ _ (s.lift.openOptional _)
      simp only [Pred.openOptional, Pred.lift, predBind_comp] 
      change Entails [] .empty _ _ (predBind (fun i => some (.var i)) s)
      rw [predBind_id]
      exact .hyp hs
  | .V_Refine hv hsort ht _ _ he hda hdp _ _ _ =>
    intro p hp
    rw [Ty.assume_refined hsort.ordinary] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hv.assume_optional p hp
    · simp only [ht, Pred.openOptional_some]
      apply Entails.conjuncts he.stripScope_nil
      rw [Pred.open, Pred.conjuncts_bind]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem HasTypeVQ.carrierFacts {P B store Q C Γ Φ v a}
    (h : HasTypeVQ P B store Q C Γ Φ v a) :
    ∀ p ∈ a.carrierFacts,
      Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (p.open (v.toTerm?.getD (.integer 0))) := by
  intro p hp
  exact h.assume p (Ty.carrierFacts_subset_assume a p hp)

end Benitoite.Release.Refinement
