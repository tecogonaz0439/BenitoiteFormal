import Benitoite.Release.Refinement.ContextNormEqBase
import Benitoite.Release.Refinement.TypingStore
import Benitoite.Release.Refinement.TypeShiftTyping
import Benitoite.Release.Refinement.PatternTransport

/-! # 正規化した束縛型の文脈の対応

通常値でない位置の型と継続の構造の対応 `ContImages` と、文脈の対応 `ContextMap` の補題を置く。
-/

namespace Benitoite.Release.Refinement.ContextNormTransport
noncomputable section

/-- 通常値でない位置の型と継続の構造の対応。 -/
def ContImages (_P : Program) (_C : TypeCtx) (Γ Δ : Ctx) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → ¬a.Ordinary →
    ∃ a', Δ[i]? = some (some a') ∧ a'.norm = a.norm ∧
      (a' = a ∨ ∃ b t e, a' = .cont b t e ∧ a.norm = a)

private theorem ContImages.params {P C Γ Δ} (h : ContImages P C Γ Δ) (ps : List Ty) :
    ContImages P C (bindParams Γ ps) (bindParams Δ ps) := by
  intro i a hi ho
  by_cases hil : i < ps.length
  · exact ⟨a, by rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi ⊢; exact hi,
      rfl, Or.inl rfl⟩
  · rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi ⊢
    simp only [List.length_map, List.length_reverse, List.getElem?_map] at hi
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hi
    cases u with
    | none => cases he
    | some b =>
      cases he
      obtain ⟨b',hb,hn,hann⟩ := h _ _ hu (fun hh => ho ((Ty.ordinary_shiftV _ _ _).mpr hh))
      refine ⟨b'.shiftV ps.length 0, by simp only [List.length_map, List.length_reverse, List.getElem?_map, hb, Option.map_some], ?_, ?_⟩
      · simpa only [Ty.norm_shiftV] using congrArg (Ty.shiftV ps.length 0) hn
      · rcases hann with he | ha
        · exact Or.inl (congrArg (Ty.shiftV ps.length 0) he)
        · obtain ⟨b,t,e,he,ha⟩ := ha
          exact Or.inr ⟨b.shiftV ps.length 0,t.shiftV ps.length 0,Eff.shiftV ps.length 0 e,
            by rw [he]; rfl,by simpa only [Ty.norm_shiftV] using congrArg (Ty.shiftV ps.length 0) ha⟩

private theorem ContImages.none {P C Γ Δ} (h : ContImages P C Γ Δ) :
    ContImages P C Γ.extendNone Δ.extendNone := by
  intro i a hi ho
  cases i with
  | zero => simp [Ctx.extendNone] at hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi ⊢
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hi
    cases u with
    | none => cases he
    | some b =>
      cases he
      obtain ⟨b',hb,hn,hann⟩ := h _ _ hu (fun hh => ho ((Ty.ordinary_shiftV _ _ _).mpr hh))
      refine ⟨b'.shiftV 1 0, by simp only [hb, Option.map_some], ?_, ?_⟩
      · simpa only [Ty.norm_shiftV] using congrArg (Ty.shiftV 1 0) hn
      · rcases hann with he | ha
        · exact Or.inl (congrArg (Ty.shiftV 1 0) he)
        · obtain ⟨b,t,e,he,ha⟩ := ha
          exact Or.inr ⟨b.shiftV 1 0,t.shiftV 1 0,Eff.shiftV 1 0 e,
            by rw [he]; rfl,by simpa only [Ty.norm_shiftV] using congrArg (Ty.shiftV 1 0) ha⟩

/-- 文脈の長さ・継続位置・通常変数の型付けの対応。 -/
structure ContextMap (P : Program) (B : Builtins) (store : StoreTy) (Q : NoFailCtx)
    (C : TypeCtx) (Γ Δ : Ctx) (Ξ : List Pred) : Prop where
  length : Δ.length = Γ.length
  continuations : ContImages P C Γ Δ
  lookup : ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.Ordinary →
    HasTypeVQ P B store Q C Δ Ξ (.var i) a

theorem ContextMap.add_conditions {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (added : List Pred)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) :
    ContextMap P B store Q C Γ Δ (added ++ Ξ) :=
  ⟨h.length,h.continuations,fun i a hi ho => (h.lookup i a hi ho).weaken_conditions hA hw
    (by intro p hp; exact .hyp (List.mem_append_right _ (List.mem_append_right _ hp)))⟩

theorem ContextMap.termImages {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) :
    Term.ImagesSorted Γ Δ (fun i => some (.var i)) := by
  intro i a sort hi ha
  obtain ⟨t, ht, hs⟩ := (h.lookup i a hi ha.ordinary).observation ha
  cases ht
  exact ⟨.var i, rfl, hs⟩

theorem ContextMap.references {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) :
    Term.ImageReferences Γ Δ (fun i => some (.var i)) := by
  intro i a hi ho t ht
  cases ht
  exact (h.lookup i a hi ho).observation_references rfl

theorem ContextMap.declaration {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) : DeclarationImages P C Γ Δ (fun i => some (.var i)) := by
  constructor
  · intro i a hi ho t ht
    cases ht
    exact (h.lookup i a hi ho).observation_declared rfl
  · exact DataImages.ofTyped Val.var (fun i a hi ho => by
      rw [substTyValues_var]; exact .V_Normal (h.lookup i a hi ho))

private theorem ContextMap.facts {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) {p} (hp : p ∈ Γ.facts) :
    Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p := by
  obtain ⟨i,a,q,hi,hq,rfl⟩ := Ctx.mem_facts.mp hp
  exact (h.lookup i a hi (Ty.assume_ordinary hq)).assume q hq

theorem ContextMap.transport {P B store Q C Γ Δ Ξ Φ}
    (h : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) :
    Transport (SubstEnv.valuesOnly (fun i => some (.var i))) Γ Φ Δ Ξ := by
  constructor
  · exact h.termImages
  · exact h.references
  · intro i; simp [SubstEnv.valuesOnly]
  · intro p hp
    simp only [SubstEnv.valuesOnly, predBind_id]
    rcases List.mem_append.mp hp with hp | hp
    · exact h.facts hp
    · exact hf p hp
  · exact ObservationEnv.AllSigs.renaming _ _root_.id

theorem ContextMap.sorted {P B store Q C Γ Δ Ξ a}
    (h : ContextMap P B store Q C Γ Δ Ξ) (ha : Ty.Sorted Γ a) : a.Sorted Δ := by
  have hs := Ty.sorted_rawSubstV ha (fun i => some (.var i)) h.termImages h.references
  rw [Ty.rawSubstV_eq_rawBind] at hs
  change Ty.Sorted Δ (renameTy id a) at hs
  rwa [renameTy_id] at hs

theorem ContextMap.hide {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) :
    ContextMap P B (hideBuilders store) Q C (hideConts Γ) (hideConts Δ) Ξ := by
  constructor
  · simpa only [hideConts, List.length_map] using h.length
  · intro i a hi ho
    exact False.elim (ho (hideConts_lookup.mp hi).2)
  · intro i a hi ho
    exact (h.lookup i a (hideConts_lookup.mp hi).1 ho).hide_context hA hstore (hideBuilders store) (StoreTy.preserves_hide _)

theorem ContextMap.hideConts {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hw : store.WF) :
    ContextMap P B store Q C (hideConts Γ) (hideConts Δ) Ξ := by
  constructor
  · simpa only [Refinement.hideConts,List.length_map] using h.length
  · intro i a hi ho
    exact False.elim (ho (hideConts_lookup.mp hi).2)
  · intro i a hi ho
    exact (h.lookup i a (hideConts_lookup.mp hi).1 ho).hide_context hA hw store (.refl _)

theorem ContextMap.params {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) (ps : List Ty) :
    ContextMap P B store Q C (bindParams Γ ps) (bindParams Δ ps) (liftMany ps.length Ξ) := by
  constructor
  · simp only [bindParams, List.length_append, List.length_map, List.length_reverse, h.length]
  · exact h.continuations.params ps
  · intro i a hi ho
    by_cases hil : i < ps.length
    · apply HasTypeVQ.V_Var _ ho
      rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi ⊢
      exact hi
    · rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
      simp only [List.length_map, List.length_reverse, List.getElem?_map] at hi
      cases hu : Γ[i-ps.length]? with
      | none => simp [hu] at hi
      | some u => cases u with
        | none => simp [hu] at hi
        | some u =>
          simp only [hu, Option.map_some, Option.some.injEq] at hi
          cases hi
          have ht := (h.lookup _ u hu ((Ty.ordinary_shiftV _ _ _).mp ho)).shift_values
            (store' := store) hA hstore (.refl _) (ShiftMap.outer Δ ps) (Ξ := liftMany ps.length Ξ)
            (fun p hp => .hyp (List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)))
          simpa only [Val.rename, shiftIndex_add, Nat.sub_add_cancel (Nat.le_of_not_gt hil)] using ht

theorem ContextMap.none {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hstore : store.WF) :
    ContextMap P B store Q C Γ.extendNone Δ.extendNone (Ξ.map Pred.lift) := by
  constructor
  · simp only [Ctx.extendNone, List.length_cons, List.length_map, h.length]
  · exact h.continuations.none
  · intro i a hi ho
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
          have ht := (h.lookup i u hu ((Ty.ordinary_shiftV _ _ _).mp ho)).shift_values
            (store' := store) hA hstore (.refl _) (ShiftMap.outerNone Δ) (Ξ := Ξ.map Pred.lift) (fun p hp => by
              change Entails [] .empty _ _ p.lift
              exact .hyp (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
          simpa only [Val.rename, shiftIndex_add] using ht

theorem ContextMap.conditions_params {P B store Q C Γ Δ Ξ Φ}
    (_h : ContextMap P B store Q C Γ Δ Ξ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) p) (ps : List Ty) :
    ∀ p ∈ liftMany ps.length Φ, Entails [] .empty (bindParams Δ ps).sortTable ((bindParams Δ ps).facts ++ liftMany ps.length Ξ) p := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hf q hq).under_params ps

theorem ContextMap.annotation {P B store Q C Γ Δ Ξ a}
    (h : ContextMap P B store Q C Γ Δ Ξ) (ha : Ty.Annotation P C Γ a) :
    Ty.Annotation P C Δ a :=
  ⟨by simpa only [h.length] using ha.wf, h.sorted ha.sorted, ha.declared.context h.declaration⟩

theorem ContextMap.resume {P B store Q C Γ Δ Ξ i b t e R v L}
    (hm : ContextMap P B store Q C Γ Δ Ξ) (hi : Γ[i]? = some (some (.cont b t e)))
    (hv : HasTypeVQ P B store Q C Δ Ξ v b) (hd : Ty.Declared P C Δ t) :
    HasTypeCQ P B store Q C Δ Ξ R (.resume (.var i) v) t e L := by
  obtain ⟨a',hi',hn,ha⟩ := hm.continuations _ _ hi (by simp [Ty.Ordinary, Ty.core])
  rcases ha with he | ⟨b',t',e',he,ha⟩
  · rw [he] at hi'; exact .C_Resume hi' hv hd
  · rw [he] at hi' hn
    obtain ⟨hb,ht,heff⟩ := Ty.cont.inj hn
    have hv' : HasTypeVQ P B store Q C Δ Ξ v b'.norm := hb.symm ▸ hv.V_Normal
    have hd' : Ty.Declared P C Δ t'.norm := ht.symm ▸ hd.norm
    have hh := HasTypeCQ.C_ResumeNorm (Δ := L) (R := R) hi' hv' hd'
    rw [ht,heff] at hh
    obtain ⟨_, htN, heN⟩ := Ty.cont.inj ha
    simpa only [htN, heN] using hh

theorem ContextMap.resumeNorm {P B store Q C Γ Δ Ξ i b t e R v L}
    (hm : ContextMap P B store Q C Γ Δ Ξ) (hi : Γ[i]? = some (some (.cont b t e)))
    (hv : HasTypeVQ P B store Q C Δ Ξ v b.norm) (hd : Ty.Declared P C Δ t.norm) :
    HasTypeCQ P B store Q C Δ Ξ R (.resume (.var i) v) t.norm (Eff.norm e) L := by
  obtain ⟨a',hi',hn,ha⟩ := hm.continuations _ _ hi (by simp [Ty.Ordinary, Ty.core])
  rcases ha with he | ⟨b',t',e',he,ha⟩
  · rw [he] at hi'; exact .C_ResumeNorm hi' hv hd
  · rw [he] at hi' hn
    obtain ⟨hb,ht,heff⟩ := Ty.cont.inj hn
    have hh := HasTypeCQ.C_ResumeNorm (Δ := L) (R := R) hi' (hb.symm ▸ hv) (ht.symm ▸ hd)
    simpa only [ht,heff] using hh

theorem ContextMap.signature {P B store Q C Γ Δ Ξ t ks ts es}
    (h : ContextMap P B store Q C Γ Δ Ξ) (ht : SignatureInstance P C Γ t ks ts es) :
    SignatureInstance P C Δ t ks ts es :=
  ⟨ht.source, fun a ha => h.annotation (ht.types a ha), ht.kinds,
    fun e he => h.annotation (ht.rows e he), ht.rowKinds, h.annotation ht.result,
    ht.typeRanges, ht.rowRanges⟩

private theorem ContextMap.shiftE {P B store Q C Γ Δ Ξ store'}
    (h : ContextMap P B store Q C Γ Δ Ξ) (extra : TypeCtx) :
    ContextMap P B store' Q (extra++C) (Γ.shiftE extra.length) (Δ.shiftE extra.length) Ξ := by
  constructor
  · simpa only [Ctx.shiftE,Ctx.shiftEAt,List.length_map] using h.length
  · intro i a hi ho
    simp only [Ctx.shiftE,Ctx.shiftEAt,List.getElem?_map] at hi ⊢
    cases hg : Γ[i]? with
    | none => simp [hg] at hi
    | some u => cases u with
      | none => simp [hg] at hi
      | some b =>
        simp only [hg,Option.map_some,Option.some.injEq] at hi
        cases hi
        obtain ⟨b',hb,he,ha⟩ := h.continuations i b hg (fun hb => ho ((Ty.ordinary_shiftTypes _ _ _).mpr hb))
        refine ⟨shiftTypes extra.length 0 b', by simp only [hb, Option.map_some], ?_, ?_⟩
        · simpa only [Ty.norm_shiftTypes] using congrArg (shiftTypes extra.length 0) he
        · rcases ha with he | ha
          · exact Or.inl (congrArg (shiftTypes extra.length 0) he)
          · obtain ⟨bin,bout,e,he,ha⟩ := ha
            exact Or.inr ⟨shiftTypes extra.length 0 bin,shiftTypes extra.length 0 bout,shiftRowsTypes extra.length 0 e,
              by rw [he]; rfl,by simpa only [Ty.norm_shiftTypes] using congrArg (shiftTypes extra.length 0) ha⟩
  · intro i a hi ho
    simp only [Ctx.shiftE,Ctx.shiftEAt,List.getElem?_map] at hi
    cases hg : Γ[i]? with
    | none => simp [hg] at hi
    | some u => cases u with
      | none => simp [hg] at hi
      | some b =>
        simp only [hg,Option.map_some,Option.some.injEq] at hi
        cases hi
        exact (h.lookup i b hg ((Ty.ordinary_shiftTypes _ _ _).mp ho)).shift_types_var
          (by simp [Nat.add_comm]) (TypeCtxMap.shiftEAt Δ extra.length 0)
          (by simpa only [List.nil_append, List.length_nil] using TypeParamRenaming.insert [] extra C)

private theorem ContextMap.many {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (ps : List Ty) :
    ContextMap P B store Q C (Γ.extendMany ps) (Δ.extendMany ps) (liftMany ps.length Ξ) := by
  induction ps generalizing Γ Δ Ξ with
  | nil => exact h
  | cons a as ih =>
    have hh := ih (by simpa only [bindParams_single,liftMany_one,List.length_cons,List.length_nil,Nat.zero_add] using h.params hA hw [a])
    simpa only [Ctx.extendMany,List.length_cons,←liftMany_one,liftMany_add,Nat.add_comm 1] using hh

private theorem ContextMap.conditions_many {P B store Q C Γ Δ Ξ Φ}
    (h : ContextMap P B store Q C Γ Δ Ξ)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) (ps : List Ty) :
    ∀ p∈liftMany ps.length Φ,Entails [] .empty (Δ.extendMany ps).sortTable ((Δ.extendMany ps).facts++liftMany ps.length Ξ) p := by
  induction ps generalizing Γ Δ Φ Ξ with
  | nil => exact hf
  | cons a as ih =>
    have hm : ContextMap P B store Q C (Γ.extend a) (Δ.extend a) (Ξ.map Pred.lift) := by
      simpa only [bindParams_single,liftMany_one,List.length_cons,List.length_nil,Nat.zero_add] using h.params hA hw [a]
    have hf1 : ∀ p∈Φ.map Pred.lift,Entails [] .empty (Δ.extend a).sortTable ((Δ.extend a).facts++Ξ.map Pred.lift) p := by
      simpa only [bindParams_single,liftMany_one,List.length_cons,List.length_nil,Nat.zero_add] using h.conditions_params hf [a]
    have hh := ih hm hf1
    simpa only [Ctx.extendMany,List.length_cons,←liftMany_one,liftMany_add,Nat.add_comm 1] using hh

theorem ContextMap.clause {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (sg : OpSig) (t : Ty) (e : Eff) :
    ContextMap P B (hideBuilders store) Q (sg.tparams++C) (sg.context Γ t e) (sg.context Δ t e)
      (liftMany (sg.params.length+1) Ξ) := by
  have hm := (h.shiftE (store' := hideBuilders store) sg.tparams).many hA hw.hide sg.params
  have hh := hm.params hA hw.hide [sg.continuation t e]
  simpa only [OpSig.context,bindParams_single,List.length_cons,List.length_nil,Nat.zero_add,
    ←liftMany_one,liftMany_add] using hh

theorem ContextMap.conditions_clause {P B store Q C Γ Δ Ξ Φ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hw : store.WF)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) (sg : OpSig) (t : Ty) (e : Eff) :
    ∀ p∈liftMany (sg.params.length+1) Φ,Entails [] .empty (sg.context Δ t e).sortTable ((sg.context Δ t e).facts++liftMany (sg.params.length+1) Ξ) p := by
  have hm := h.shiftE (store' := hideBuilders store) sg.tparams
  have hf0 : ∀ p∈Φ,Entails [] .empty (Δ.shiftE sg.tparams.length).sortTable ((Δ.shiftE sg.tparams.length).facts++Ξ) p :=
    fun p hp => (TypeCtxMap.shiftEAt Δ sg.tparams.length 0).entails (hf p hp)
  have hf1 := hm.conditions_many hA hw.hide hf0 sg.params
  have hm1 := hm.many hA hw.hide sg.params
  have hh := hm1.conditions_params hf1 [sg.continuation t e]
  simpa only [OpSig.context,bindParams_single,List.length_cons,List.length_nil,Nat.zero_add,
    ←liftMany_one,liftMany_add] using hh

theorem ContextMap.underFailure {P B store Q C Γ Δ Ξ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (hA : Builtins.ValueAssumptions P B) (hw : store.WF) (E : Ty) :
    ContextMap P B (hideBuilders store) Q (TypeCtx.valueParam::C) (failureContext Γ E) (failureContext Δ E) (liftMany 2 Ξ) := by
  have hm := (h.shiftE (store' := hideBuilders store) [TypeCtx.valueParam]).params hA hw.hide [shiftTypes 1 0 E]
  have hh := (hm.none hA hw.hide)
  simpa only [failureContext,bindParams_single,List.length_cons,List.length_nil,Nat.zero_add,liftMany_one,
    List.singleton_append,show liftMany 2 Ξ=(Ξ.map Pred.lift).map Pred.lift from rfl] using hh

theorem ContextMap.conditions_failure {P B store Q C Γ Δ Ξ Φ}
    (h : ContextMap P B store Q C Γ Δ Ξ) (_hA : Builtins.ValueAssumptions P B) (_hw : store.WF)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) p) (E : Ty) :
    ∀ p∈liftMany 2 Φ,Entails [] .empty (failureContext Δ E).sortTable ((failureContext Δ E).facts++liftMany 2 Ξ) p := by
  have hm := h.shiftE (store' := hideBuilders store) [TypeCtx.valueParam]
  have hf0 : ∀ p∈Φ,Entails [] .empty (Δ.shiftE 1).sortTable ((Δ.shiftE 1).facts++Ξ) p :=
    fun p hp => (TypeCtxMap.shiftEAt Δ 1 0).entails (hf p hp)
  have hh := hm.conditions_params hf0 [shiftTypes 1 0 E]
  simp only [bindParams_single,liftMany_one,List.length_cons,List.length_nil,Nat.zero_add] at hh
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (hh q hq).under_none

end
end Benitoite.Release.Refinement.ContextNormTransport
