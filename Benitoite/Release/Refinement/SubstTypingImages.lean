import Benitoite.Release.Refinement.ValueSubstRanges
import Benitoite.Release.Refinement.TypingStore
import Benitoite.Release.Refinement.TypeShiftTyping
import Benitoite.Release.Refinement.TypeShiftSyntax
import Benitoite.Release.Refinement.TypingShift
import Benitoite.Release.Refinement.ValueRenameAlgebra
import Benitoite.Release.Refinement.PatternTransport
import Benitoite.Release.Refinement.CoreScopeDerives

/-! # 値の代入の像の型付け

閉じた型 `ClosedTy`、像の型付け `TypedImages`、代入の条件 `SubstOk` の像・観測・参照・宣言・移送・注釈の補題を置く。
-/

namespace Benitoite.Release.Refinement

def ClosedTy (P : Program) (B : Builtins) (store : StoreTy) (v : Val) (a : Ty) : Prop :=
  ∀ Q C Γ Φ, HasTypeVQ P B store Q C Γ Φ v a

def TypedImages (P : Program) (B : Builtins) (store : StoreTy) (Q : NoFailCtx) (C : TypeCtx)
    (Γ Δ : Ctx) (Ξ : List Pred) (σ : Nat → Val) : Prop :=
  ∀ i a, Γ[i]? = some (some a) → a.Ordinary →
    HasTypeVQ P B store Q C Δ Ξ (σ i) (substTyValues σ a)

theorem SubstOk.images {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ) : TypedImages P B store Q C Γ Δ Ξ σ := by
  intro i a hi ho
  cases h i a hi with
  | ordinary _ hv => exact hv
  | hidden hn _ => exact False.elim (hn ho)
  | contLoc he _ _ _ _ _ => exact False.elim (ho _ _ _ (by rw [he]; rfl))
  | contVar he _ _ => exact False.elim (ho _ _ _ (by rw [he]; rfl))

theorem TypedImages.values {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) :
    Term.ImagesSorted Γ Δ (valEnv σ).values := by
  intro i a sort hi ha
  exact (h i a hi ha.ordinary).observation (Ty.hasSort_bind ha (valEnv σ))

theorem TypedImages.references {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) :
    Term.ImageReferences Γ Δ (valEnv σ).values := by
  intro i a hi ho t ht
  exact (h i a hi ho).observation_references ht

theorem TypedImages.imageWF {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) : Term.ImageWF Γ Δ (valEnv σ).values :=
  fun i a hi ho t ht => Term.references_wf (h.references i a hi ho t ht)

theorem TypedImages.declaration {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) : DeclarationImages P C Γ Δ (valEnv σ).values := by
  constructor
  · intro i a hi ho t ht
    exact (h i a hi ho).observation_declared ht
  · exact DataImages.ofTyped σ h

theorem TypedImages.transport {P B store Q C Γ Δ Ξ σ Φ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    Transport (valEnv σ) Γ Φ Δ Ξ := by
  refine ⟨h.values, h.references, (by intro i; simp [valEnv]), ?_, valEnv_allSigs _ σ⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    have ht := h i a hi (Ty.assume_ordinary hq)
    have he := ht.assume_optional (predBind (upValues (valEnv σ).values) q)
      (Ty.assume_bind a (valEnv σ) (by intro i; simp [valEnv, Ordinary, Ty.core]) q hq)
    change Entails [] .empty _ _ (predBind (valEnv σ).values (q.openOptional (some (.var i))))
    rw [predBind_open_optional]
    exact he
  · exact hf p hp

theorem SubstOk.observations {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ) :
    Term.ImagesSorted Γ Δ (valEnv σ).values := h.images.values

theorem SubstOk.references {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ) :
    Term.ImageReferences Γ Δ (valEnv σ).values := h.images.references

theorem SubstOk.declaration {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ) :
    DeclarationImages P C Γ Δ (valEnv σ).values := h.images.declaration

/-- Γ の事実は型付き像から導き、Φ の像の空の範囲の導出とは別に渡す。 -/
theorem SubstOk.transport {P B store Q C Γ Φ Δ Ξ R σ}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv σ).values p)) :
    Transport (valEnv σ) Γ Φ Δ Ξ := h.images.transport hf

theorem TypedImages.hide {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store)
    (store' : StoreTy) (hpres : store.PreservesNormals store') :
    TypedImages P B store' Q C (hideConts Γ) (hideConts Δ) Ξ σ := by
  intro i a hi ho
  exact (h i a (hideConts_lookup.mp hi).1 ho).hide_context hA hstore store' hpres

theorem TypedImages.params {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) (ps : List Ty) :
    TypedImages P B store Q C (bindParams Γ ps) (bindParams Δ (ps.map (substTyValues σ)))
      (liftMany ps.length Ξ) (upSubst ps.length σ) := by
  intro i a hi ho
  by_cases hil : i < ps.length
  · simp only [upSubst, hil, ↓reduceIte]
    rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi
    simp only [List.getElem?_map] at hi
    cases hu : ps.reverse[i]? with
    | none => simp [hu] at hi
    | some u =>
      simp only [hu, Option.map_some, Option.some.injEq] at hi
      cases hi
      rw [Ty.bind_shiftV_values]
      refine .V_Var ?_ ((Ty.ordinary_shiftV _ _ _).mpr
        ((Ty.ordinary_bind_values _ _).mpr ((Ty.ordinary_shiftV _ _ _).mp ho)))
      rw [bindParams, List.getElem?_append_left (by simpa using hil)]
      simp only [← List.map_reverse, List.getElem?_map, List.length_map, hu, Option.map_some]
  · rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
    simp only [List.getElem?_map, List.length_map, List.length_reverse] at hi
    cases hu : Γ[i-ps.length]? with
    | none => simp [hu] at hi
    | some u => cases u with
      | none => simp [hu] at hi
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hi
        cases hi
        rw [Ty.bind_shiftV_values]
        have ht := (h _ u hu ((Ty.ordinary_shiftV _ _ _).mp ho)).shift_values
          (store' := store) hA hstore (.refl _) (ShiftMap.outer Δ (ps.map (substTyValues σ)))
          (Ξ := liftMany ps.length Ξ) (fun p hp => by
            simp only [List.length_map]
            exact .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)))
        simpa only [List.length_map, shiftIndex_add, upSubst, hil, ↓reduceIte] using ht

theorem predBind_upSubst_shift (p : Pred) (σ : Nat → Val) (k : Nat) :
    predBind (valEnv (upSubst k σ)).values (p.shiftV k 0) =
      (predBind (valEnv σ).values p).shiftV k 0 := by
  rw [valEnv_upSubst]
  simp only [SubstEnv.valuesOnly, Pred.shiftV, predBind_comp]
  congr 1
  funext i
  have hi : ¬ i+k < k := by omega
  simp [shiftIndex, termBind?, map_rename_eq_bind, upTerms, hi]

theorem TypedImages.conditions_params {P B store Q C Γ Δ Ξ σ Φ}
    (_h : TypedImages P B store Q C Γ Δ Ξ σ)
    (hf : ∀ p ∈ Φ, Ctx.Derives P B store Q C Δ Ξ (predBind (valEnv σ).values p)) (ps : List Ty)
    (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) :
    ∀ p ∈ liftMany ps.length Φ,
      Ctx.Derives P B store Q C (bindParams Δ (ps.map (substTyValues σ))) (liftMany ps.length Ξ)
        (predBind (valEnv (upSubst ps.length σ)).values p) := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [predBind_upSubst_shift]
  simpa only [List.length_map] using (hf q hq).under_params hA hstore (ps.map (substTyValues σ))

theorem TypedImages.observation {P B store Q C Γ Δ Ξ σ} {v : Val} {t : Term} {sort : «Sort»}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ht : v.toTerm? = some t)
    (hs : t.HasSort Γ sort) (ρ : Nat → LocalRef) :
    (v.subst σ ρ).toTerm? = some (termBind (valEnv σ).values t) := by
  rw [Val.toTerm_subst_optional, ht, Option.bind_some]
  obtain ⟨u, hu, _⟩ := Term.hasSort_bind hs _ h.values h.references
  simp only [hu, termBind, Option.getD_some]

theorem SubstOk.observation {P B store Q C Γ Φ Δ Ξ R σ v a t sort}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R σ)
    (hv : HasTypeVQ P B store Q C Γ Φ v a) (hi : a.HasSort sort)
    (ht : v.toTerm? = some t) (ρ : Nat → LocalRef) :
    (v.subst σ ρ).toTerm? = some (termBind (valEnv σ).values t) := by
  obtain ⟨u, hu, hs⟩ := hv.observation hi
  cases hu.symm.trans ht
  exact h.images.observation ht hs ρ

theorem Const.type_bind_values (con : Const) (σ : Nat → Val) :
    (Const.type con).bind (valEnv σ) = Const.type con := by
  cases con <;> rfl

@[simp] theorem substEffValues_empty (σ : Nat → Val) : substEffValues σ Eff.empty = Eff.empty := by
  simp only [substEffValues, Eff.bind, valEnv, Eff.empty, Eff.rawBind, instAtoms_nil,
    substAtoms_nil, rowFails, List.length_nil, List.range_zero, List.filter_nil,
    List.flatMap_nil, rawBindTys, List.append_nil, Eff.norm, Ty.normTys, Order.sortUnique]

theorem TypedImages.wf {P B store Q C Γ Δ Ξ σ a}
    (h : TypedImages P B store Q C Γ Δ Ξ σ)
    (hw : Ty.WF 0 C.length Γ.length a) (hs : a.Sorted Γ) :
    (substTyValues σ a).WF 0 C.length Δ.length := by
  simpa only [substTyValues, valEnv_valuesOnly] using
    Ty.wf_bind_values hw hs.references (valEnv σ).values h.imageWF

theorem TypedImages.sorted {P B store Q C Γ Δ Ξ σ a}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hs : Ty.Sorted Γ a) :
    (substTyValues σ a).Sorted Δ := by
  simpa only [substTyValues, valEnv_valuesOnly] using
    Ty.sorted_bind_values hs (valEnv σ).values h.values h.references

theorem TypedImages.annotation {P B store Q C Γ Δ Ξ σ a}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ha : Ty.Annotation P C Γ a) :
    Ty.Annotation P C Δ (substTyValues σ a) :=
  ⟨h.wf ha.wf ha.sorted, h.sorted ha.sorted, ha.declared.bind_values h.declaration⟩

theorem TypedImages.typeAnnotations {P B store Q C Γ Δ Ξ σ ts}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ht : TypeAnnotations P C Γ ts) :
    TypeAnnotations P C Δ (ts.map (substTyValues σ)) := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h.annotation (ht x hx)

theorem TypedImages.rowAnnotations {P B store Q C Γ Δ Ξ σ es}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ht : RowAnnotations P C Γ es) :
    RowAnnotations P C Δ (es.map (substEffValues σ)) := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  simpa only [substTyValues, Ty.bind_fn, List.map_nil, Ty.bind_base, substEffValues] using h.annotation (ht x hx)

theorem TypedImages.telAnnotation {P B store Q C Γ Δ Ξ σ t}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ha : Ty.Annotation P C Γ (.dependentFn t)) :
    Ty.Annotation P C Δ (.dependentFn (Tel.bind (valEnv σ) t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Ty.WF, valEnv_valuesOnly] using
      Tel.wf_bind_values (t := t) ha.wf ha.sorted.references (valEnv σ).values h.imageWF
  · simpa only [Ty.Sorted, valEnv_valuesOnly] using
      Tel.sorted_bind_values (t := t) ha.sorted (valEnv σ).values h.values h.references
  · simpa only [Ty.Declared, valEnv_valuesOnly] using
      Tel.Declared.bind_values (t := t) ha.declared h.declaration

@[simp] theorem substTyValues_norm_source (a : Ty) (ν : Nat → Val) :
    substTyValues ν a.norm = substTyValues ν a := Ty.norm_rawBind _ a

@[simp] theorem substEffValues_norm_source (e : Eff) (ν : Nat → Val) :
    substEffValues ν e.norm = substEffValues ν e := by
  exact Eff.norm_rawBind (valEnv ν) e

@[simp] theorem substTyValues_normal (a : Ty) (ν : Nat → Val) :
    (substTyValues ν a).norm = substTyValues ν a := Ty.norm_idem _

theorem substReturn_norm (R : Option Ty) (σ : Nat → Val) :
    (R.map Ty.norm).map (substTyValues σ) = (R.map (substTyValues σ)).map Ty.norm := by
  cases R <;> simp only [Option.map_none, Option.map_some, substTyValues_norm_source, substTyValues_normal]

theorem substReturn_closed {R : Option Ty} (σ : Nat → Val)
    (hw : ∀ a, R = some a → a.WF 0 0 0) :
    (R.map (substTyValues σ)).map Ty.norm = R.map Ty.norm := by
  cases he : R with
  | none => rfl
  | some a => simp only [Option.map_some, Ty.subst_values_of_wf_zero (hw a he), Ty.norm_idem]

theorem TypedImages.closedDeclared {P B store Q C Γ Δ Ξ σ a}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hc : a.WF 0 0 0)
    (ha : Ty.Declared P C Γ a) : Ty.Declared P C Δ a := by
  have hh := ha.rawSubstV h.declaration
  rwa [Ty.rawSubstV_of_wf_zero hc] at hh

theorem TypedImages.closedAnnotation {P B store Q C Γ Δ Ξ σ a}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hc : a.WF 0 0 0)
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Δ a := by
  refine ⟨hc.weaken (by omega) (by omega), ?_, h.closedDeclared hc ha.declared⟩
  have hh := Ty.sorted_rawSubstV ha.sorted (valEnv σ).values h.values h.references
  rwa [Ty.rawSubstV_of_wf_zero hc] at hh

theorem TypedImages.signature {P B store Q C Γ Δ Ξ σ t ks ts es}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (ht : SignatureInstance P C Γ t ks ts es) :
    SignatureInstance P C Δ t ks (ts.map (substTyValues σ)) (es.map (substEffValues σ)) := by
  refine ⟨ht.source, h.typeAnnotations ht.types, ht.kinds.subst σ, h.rowAnnotations ht.rows, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hk : Ty.HasKind P (TypeCtx.kinds C) (.fn [] [] (.base .unit) f) .value :=
      ⟨by simp [NamesWF], trivial, trivial, ht.rowKinds f hf⟩
    exact (hk.bind_values σ).2.2.2
  · rw [← instantiatedTel_subst_eq ht.source]
    exact h.telAnnotation ht.result
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact substTyValues_rangesScoped σ b (ht.typeRanges b hb)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact substEffValues_rangesScoped σ f (ht.rowRanges f hf)

theorem TypedImages.sat_normal {P B store Q C Γ Δ Ξ σ a p}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B)
    (ha : Ty.Annotation P C Γ a) (hs : B.sat (TypeCtx.constraints C) a.norm p) :
    B.sat (TypeCtx.constraints C) (substTyValues σ a).norm p := by
  have hh := hA.sat_values store Q C Γ Δ Ξ σ a.norm p h ha.norm hs
  simpa only [substTyValues, Ty.bind, Ty.norm_rawBind, Ty.norm_idem] using hh

private theorem TypedImages.admits_normal {P B store Q C Γ Δ Ξ σ b sg ts}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B)
    (hl : B.sig b = some sg) (ha : TypeAnnotations P C Γ ts)
    (hs : sg.admits (TypeCtx.constraints C) (Ty.normTys ts)) : sg.admits (TypeCtx.constraints C) (Ty.normTys (ts.map (substTyValues σ))) := by
  have he : (Ty.normTys ts).map (substTyValues σ) = Ty.normTys (ts.map (substTyValues σ)) := by
    simp only [Ty.normTys_eq_map, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    simp only [substTyValues, Ty.bind, Ty.norm_rawBind, Ty.norm_idem]
  simpa only [he] using hA.admits_values b sg store Q C Γ Δ Ξ σ (Ty.normTys ts) hl h ha.norm hs

theorem TypedImages.admissible {P B store Q C Γ Δ Ξ σ tps ne Qs Qt ts es e}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B)
    (ht : TypeAnnotations P C Γ ts) (he : RowAnnotations P C Γ es)
    (ha : Admissible B C Γ.length tps ne Qs Qt ts es e) :
    Admissible B C Δ.length tps ne Qs Qt (ts.map (substTyValues σ)) (es.map (substEffValues σ)) e := by
  apply ha.map (substTyValues σ) (substEffValues σ)
  · exact ha.types.map _ (fun a hm p hp => h.sat_normal hA (ht a hm) hp)
  · intro a hm; exact ⟨(h.annotation (ht a hm)).wf, (Ty.ordinary_bind_values _ _).mpr (ha.typeScope a hm).2⟩
  · intro e hm; exact ((h.rowAnnotations he) _ (List.mem_map.mpr ⟨e, hm, rfl⟩)).wf.2.2.2.1
  · exact ha.noFailRows.map _ (fun _ hn => hn.subst_values σ) (fun i => by
      simp [substEffValues, Eff.row, Eff.bind, Eff.rawBind, rowFails, valEnv, rawBindTys,
        instAtoms_nil, substAtoms_nil, Eff.norm, Ty.normTys])

theorem TypedImages.primitive {P B store Q C Γ Δ Ξ σ b sg ts es}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B)
    (hb : B.sig b = some sg) (ht : TypeAnnotations P C Γ ts) (he : RowAnnotations P C Γ es)
    (ha : PrimitiveAdmissible C Γ.length sg Q ts es) :
    PrimitiveAdmissible C Δ.length sg Q (ts.map (substTyValues σ)) (es.map (substEffValues σ)) := by
  apply ha.map (substTyValues σ) (substEffValues σ)
  · exact h.admits_normal hA hb ht ha.admits
  · intro a hm; exact ⟨(h.annotation (ht a hm)).wf, (Ty.ordinary_bind_values _ _).mpr (ha.typeScope a hm).2⟩
  · intro e hm; exact ((h.rowAnnotations he) _ (List.mem_map.mpr ⟨e, hm, rfl⟩)).wf.2.2.2.1
  · exact ha.noFailRows.map _ (fun _ hn => hn.subst_values σ) (fun i => by
      simp [substEffValues, Eff.row, Eff.bind, Eff.rawBind, rowFails, valEnv, rawBindTys,
        instAtoms_nil, substAtoms_nil, Eff.norm, Ty.normTys])

@[simp] theorem Val.substList_length (vs : List Val) (ν : Nat → Val) (ρ : Nat → LocalRef) :
    (Val.substList ν vs ρ).length = vs.length := by
  induction vs <;> simp_all [Val.substList]

theorem Eff.bind_singleFail (a : Ty) (ν : Nat → Val) :
    Eff.bind (valEnv ν) (Eff.singleFail a) = Eff.singleFail (a.bind (valEnv ν)) := by
  simp [Eff.bind, Eff.singleFail, Eff.rawBind, rawBindTys, rowFails, valEnv,
    instAtoms_nil, substAtoms_nil, Ty.norm_rawBind, Ty.bind, Ty.norm_idem,
    Eff.norm, Ty.normTys]

theorem substEffValues_singleFail (a : Ty) (ν : Nat → Val) :
    substEffValues ν (Eff.singleFail a)=Eff.singleFail (substTyValues ν a) := Eff.bind_singleFail a ν

theorem TypedImages.methodRows {P B store Q C Γ Δ Ξ σ ms es}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (he : RowAnnotations P C Γ es)
    (ha : MethodRowsAdmissible C Γ.length Q ms es) :
    MethodRowsAdmissible C Δ.length Q ms (es.map (substEffValues σ)) :=
  ha.map _ (fun e hm => ((h.rowAnnotations he) _ (List.mem_map.mpr ⟨e, hm, rfl⟩)).wf.2.2.2.1)
    (ha.2.2.2.2.map _ (fun _ hn => hn.subst_values σ) (fun i => by
      simp [substEffValues, Eff.row, Eff.bind, Eff.rawBind, rowFails, valEnv, rawBindTys,
        instAtoms_nil, substAtoms_nil, Eff.norm, Ty.normTys]))

theorem TypedImages.none {P B store Q C Γ Δ Ξ σ}
    (h : TypedImages P B store Q C Γ Δ Ξ σ) (hA : Builtins.ValueAssumptions P B) (hstore : StoreTy.WF store) :
    TypedImages P B store Q C Γ.extendNone Δ.extendNone (Ξ.map Pred.lift) (upSubst 1 σ) := by
  intro i a hi ho
  cases i with
  | zero => simp [Ctx.extendNone] at hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi
    cases hu : Γ[i]? with
    | none => simp [hu] at hi
    | some u => cases u with
      | none => simp [hu] at hi
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hi
        cases hi
        rw [Ty.bind_shiftV_values]
        have ht := (h i u hu ((Ty.ordinary_shiftV _ _ _).mp ho)).shift_values
          (store' := store) hA hstore (.refl _) (ShiftMap.outerNone Δ) (Ξ := Ξ.map Pred.lift) (fun p hp => by
            change Entails [] .empty _ _ p.lift
            exact .hyp (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
        simpa only [upSubst, Nat.succ_lt_succ_iff, Nat.not_lt_zero, ↓reduceIte,
          Nat.add_one_sub_one, shiftIndex_add] using ht

theorem Eff.subst_values_empty (ν : Nat → Val) : substEffValues ν Eff.empty = Eff.empty := by
  simp [substEffValues, Eff.bind, Eff.rawBind, rowFails, valEnv, rawBindTys,
    Eff.norm, Eff.empty, Ty.normTys, substAtoms_nil, instAtoms_nil]

theorem Eff.subst_values_single (ν : Nat → Val) (l : EffName) :
    substEffValues ν (Eff.single l) = Eff.single l := by
  simp [substEffValues, Eff.bind, Eff.rawBind, rowFails, valEnv, rawBindTys,
    Eff.norm, Eff.single, Ty.normTys, substAtoms_nil, instAtoms_nil]

/-- 値のない位置も一つの番号として残す。 -/
def Ctx.extendOption (Γ : Ctx) : Option Ty → Ctx
  | none => Γ.extendNone
  | some a => Γ.extend a

@[simp] theorem Ctx.extendOption_length (Γ : Ctx) (x : Option Ty) :
    (Γ.extendOption x).length = Γ.length + 1 := by
  cases x <;> simp [Ctx.extendOption, Ctx.extend, Ctx.extendNone]

theorem ShiftMap.outerOption (Γ : Ctx) (x : Option Ty) :
    ShiftMap 1 0 Γ (Γ.extendOption x) := by
  cases x with
  | none => exact .outerNone Γ
  | some a => simpa [Ctx.extendOption, bindParams, Ctx.extend] using ShiftMap.outer Γ [a]

theorem SubstOk.hide {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) {Ψ'}
    (hp : Ψ.PreservesNormals Ψ') (R1 : Option Ty) :
    SubstOk P B Ψ' Q C (hideConts Γ) Φ (hideConts Δ) Ξ R1 ν := by
  intro i a hi
  obtain ⟨hi,ho⟩ := hideConts_lookup.mp hi
  cases h i a hi with
  | ordinary _ hv => exact .ordinary ho (hv.hide_context hA hw Ψ' hp)
  | hidden hn _ => exact False.elim (hn ho)
  | contLoc he _ _ _ _ _ => exact False.elim (ho _ _ _ (by rw [he]; rfl))
  | contVar he _ _ => exact False.elim (ho _ _ _ (by rw [he]; rfl))

/-- 一つ束縛を増やす前後で、古い像の番号と依存する型を同時に移す。 -/
theorem ImageOk.lift {P B Ψ Q C Δ Ξ R0 ν i a}
    (h : ImageOk P B Ψ Q C Δ Ξ R0 ν i a)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) (x : Option Ty) :
    ImageOk P B Ψ Q C (Δ.extendOption x) (Ξ.map Pred.lift)
      (R0.map (Ty.shiftV 1 0)) (upSubst 1 ν) (i+1) (a.shiftV 1 0) := by
  have hn : ¬ i+1 < 1 := by omega
  have he := Ty.bind_shiftV_values a 1 ν
  match h with
  | .ordinary ho hv =>
    refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr ho) ?_
    rw [he]
    have hh := hv.shift_values (store' := Ψ) hA hw (.refl _) (ShiftMap.outerOption Δ x)
      (Ξ := Ξ.map Pred.lift) (fun p hp => .hyp (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
    simpa only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, shiftIndex_add] using hh
  | .hidden hno hnc =>
    exact .hidden (fun hn => hno ((Ty.ordinary_shiftV _ _ _).mp hn))
      (by cases a <;> simp_all [Ty.shiftV])
  | .contLoc (b := b) (t := t) (e := e) (b' := b') (t' := t') (e' := e')
      ha hb hclosed hl hs hr =>
    have hc : (substTyValues ν a).shiftV 1 0 = substTyValues ν a := Ty.shiftV_of_wf_zero hclosed _ _
    have hR : R0.map (Ty.shiftV 1 0) = R0 := by
      cases ho : R0 with
      | none => rfl
      | some r => simp only [Option.map_some]; exact congrArg some (Ty.shiftV_of_wf_zero (hr r ho) _ _)
    rw [hR]
    refine .contLoc (b := b.shiftV 1 0) (t := t.shiftV 1 0) (e := Eff.shiftV 1 0 e) ?_ ?_ ?_ ?_ hs hr
    · simp only [ha, Ty.shiftV]
    · rw [he, hc]; exact hb
    · rw [he, hc]; exact hclosed
    · simp only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, hl, Val.rename]
  | .contVar (b := b) (t := t) (e := e) (j := j) ha hv hl =>
    refine .contVar (j := j+1) (b := b.shiftV 1 0) (t := t.shiftV 1 0) (e := Eff.shiftV 1 0 e) ?_ ?_ ?_
    · simp only [ha, Ty.shiftV]
    · simp only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, hv, Val.rename]
    · obtain ⟨b', t', e', hi, heq⟩ := hl
      refine ⟨b'.shiftV 1 0, t'.shiftV 1 0, Eff.shiftV 1 0 e', ?_, ?_⟩
      · cases x <;> simp [Ctx.extendOption, Ctx.extend, Ctx.extendNone, List.getElem?_map, hi, Ty.shiftV]
      · rw [he]
        exact (Ty.norm_shiftV (.cont b' t' e') 1 0).trans (congrArg (Ty.shiftV 1 0) heq)

theorem SubstOk.extendNone {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) :
    SubstOk P B Ψ Q C Γ.extendNone (Φ.map Pred.lift) Δ.extendNone (Ξ.map Pred.lift)
      (R0.map (Ty.shiftV 1 0)) (upSubst 1 ν) := by
  intro i a hi
  cases i with
  | zero => simp [Ctx.extendNone] at hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
    cases x with
    | none => cases he
    | some b =>
      cases he
      exact (h i b hx).lift hA hw none

theorem SubstOk.wf {P B Ψ Q C Γ Φ Δ Ξ R0 ν a}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hw : a.WF 0 C.length Γ.length)
    (hs : a.Sorted Γ) : (substTyValues ν a).WF 0 C.length Δ.length := by
  exact Ty.wf_bind_values hw hs.references (valEnv ν).values h.images.imageWF

theorem SubstOk.extendNorm {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hstore : Ψ.WF) (x y : Ty)
    (hy : y.norm = substTyValues ν x)
    (hc : ∀ b t e, x = .cont b t e → ∃ b' t' e', y = .cont b' t' e') :
    SubstOk P B Ψ Q C (Γ.extend x) (Φ.map Pred.lift) (Δ.extend y) (Ξ.map Pred.lift)
      (R0.map (Ty.shiftV 1 0)) (upSubst 1 ν) := by
  classical
  intro i a hi
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at hi
    cases hi
    have he := Ty.bind_shiftV_values x 1 ν
    by_cases ho : x.Ordinary
    · have hyo : y.Ordinary := (Ty.ordinary_norm y).mp
        (hy.symm ▸ (Ty.ordinary_bind_values x ν).mpr ho)
      refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr ho) ?_
      rw [he, ←hy]
      have hh : HasTypeVQ P B Ψ Q C (Δ.extend y) (Ξ.map Pred.lift) (.var 0) (y.shiftV 1 0) :=
        .V_Var rfl ((Ty.ordinary_shiftV _ _ _).mpr hyo)
      simpa only [Ty.norm_shiftV, upSubst, show 0 < 1 from by omega, if_true] using hh.V_Normal
    · by_cases hn : ∀ b t e, x ≠ .cont b t e
      · exact .hidden (fun h => ho ((Ty.ordinary_shiftV _ _ _).mp h))
          (by cases x <;> simp_all [Ty.shiftV])
      · have hex : ∃ b t e, x = .cont b t e := by
          apply Classical.byContradiction
          intro hh
          exact hn (fun b t e hx => hh ⟨b,t,e,hx⟩)
        obtain ⟨b,t,e,hx⟩ := hex
        obtain ⟨b',t',e',hyc⟩ := hc b t e hx
        refine .contVar (j := 0) (b := b.shiftV 1 0) (t := t.shiftV 1 0)
          (e := Eff.shiftV 1 0 e) (by rw [hx]; rfl) rfl ?_
        refine ⟨b'.shiftV 1 0, t'.shiftV 1 0, Eff.shiftV 1 0 e', ?_, ?_⟩
        · simp only [Ctx.extend, List.getElem?_cons_zero, hyc, Ty.shiftV]
        · rw [he]
          exact (Ty.norm_shiftV (.cont b' t' e') 1 0).trans
            (congrArg (Ty.shiftV 1 0) (by simpa only [hyc] using hy))
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at hi
    obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hi
    cases v with
    | none => cases he
    | some b => cases he; exact (h i b hv).lift hA hstore (some y)

theorem SubstOk.upValue {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hstore : Ψ.WF) (x : Ty) :
    SubstOk P B Ψ Q C (Γ.extend x) (Φ.map Pred.lift)
      (Δ.extend (substTyValues ν x)) (Ξ.map Pred.lift)
      (R0.map (Ty.shiftV 1 0)) (upSubst 1 ν) :=
  h.extendNorm hA hstore x _ (substTyValues_normal _ _) (by
    intro b t e he; subst x
    exact ⟨substTyValues ν b, substTyValues ν t, substEffValues ν e, rfl⟩)

theorem SubstOk.up {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hstore : Ψ.WF)
    (_hf : ∀ p ∈ Φ, Ctx.Derives P B Ψ Q C Δ Ξ (predBind (valEnv ν).values p))
    (x : Ty) (_hw : x.WF 0 C.length Γ.length) (_hs : x.Sorted Γ) :
    SubstOk P B Ψ Q C (Γ.extend x) (Φ.map Pred.lift)
      (Δ.extend (substTyValues ν x)) (Ξ.map Pred.lift)
      (R0.map (Ty.shiftV 1 0)) (upSubst 1 ν) := h.upValue hA hstore x

end Benitoite.Release.Refinement
