import Benitoite.Release.Refinement.RangeCommuteBase
import Benitoite.Release.Refinement.HandlerAlgebra
import Benitoite.Release.Refinement.PatternSemantics
import Benitoite.Release.Refinement.ConstraintAssumptions
import Benitoite.Release.Refinement.LocalTransport
import Benitoite.Release.Refinement.MethodArguments
import Benitoite.Release.Refinement.RangeScopeAlgebra

/-! # 値の番号のずらしの対応

値の変数の番号をずらす対応 `ShiftMap` と、その下で文脈・事実・注釈・署名・条件を移す補題を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}

theorem Ty.IntegerCarrier.ordinary {a : Ty} (h : a.IntegerCarrier) : a.Ordinary := Ty.HasSort.ordinary h

theorem Ty.NotContCore.ordinary {a : Ty} (h : a.NotContCore) : a.Ordinary := by
  cases a <;> simp_all [Ty.Ordinary, Ty.NotContCore, Ty.core]

theorem Ty.notContCore_of_wf_ordinary {nr nt nv a} (hw : Ty.WF nr nt nv a)
    (ho : a.Ordinary) : a.NotContCore := by
  cases a <;> simp_all [Ty.Ordinary, Ty.NotContCore, Ty.core]

/-- 使える変数だけを移し、None と捕捉時に隠す継続は要求しない。 -/
structure ShiftMap (k c : Nat) (Γ Δ : Ctx) : Prop where
  length : Δ.length = Γ.length+k
  lookup : ∀ i a, Γ[i]? = some (some a) → a.Ordinary →
    Δ[shiftIndex k c i]? = some (some (a.shiftV k c))

theorem ShiftMap.declarationRenaming {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    DeclarationRenaming Γ Δ (shiftIndex k c) := by
  constructor
  intro i a hi ho
  simpa only [renameTy_shiftIndex] using h.lookup i a hi ho

theorem ShiftMap.declared {P C k c Γ Δ a} (h : ShiftMap k c Γ Δ) (ha : Ty.Declared P C Γ a) :
    Ty.Declared P C Δ (a.shiftV k c) := by
  have hh := ha.rawSubstV h.declarationRenaming.images
  simpa only [Ty.rawSubstV_eq_rawBind, renEnv_values, renameTy, renEnv, ← renameTy_shiftIndex] using hh

theorem ShiftMap.predDeclared {P C k c Γ Δ a p} (h : ShiftMap k c Γ Δ)
    (hp : Pred.Declared P C Γ (some a) p) : Pred.Declared P C Δ (some (a.shiftV k c)) (p.shiftV k (c+1)) := by
  have hh := hp.bind h.declarationRenaming.images
  simpa only [Ty.rawSubstV_eq_rawBind, renEnv_values, Option.map_some, renameTy, renEnv,
    ← renameTy_shiftIndex, Pred.shiftV, ← upValues_shiftIndex] using hh

theorem ShiftMap.values {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    Term.ImagesSorted Γ Δ (renEnv (shiftIndex k c)).values := by
  intro i a sort hi ha
  have hg := h.lookup i a hi ha.ordinary
  have hs := (Ty.hasSort_shiftV a k c sort).mpr ha
  exact ⟨.var (shiftIndex k c i), rfl, ⟨a.shiftV k c, hg, hs.ordinary⟩,
    a.shiftV k c, hg, hs⟩

theorem ShiftMap.references {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    Term.ImageReferences Γ Δ (renEnv (shiftIndex k c)).values := by
  intro i a hi ho t ht
  cases ht
  exact ⟨a.shiftV k c, h.lookup i a hi ho, (Ty.ordinary_shiftV _ _ _).mpr ho⟩

theorem ShiftMap.facts {k c Γ Δ} (h : ShiftMap k c Γ Δ) {p} (hp : p ∈ Γ.facts) :
    p.shiftV k c ∈ Δ.facts := by
  obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
  refine Ctx.mem_facts.mpr ⟨shiftIndex k c i, a.shiftV k c, q.shiftV k (c+1),
    h.lookup i a hi (Ty.assume_ordinary hq), ?_, ?_⟩
  · rw [Ty.assume_shiftV]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · simp only [Pred.shiftV, ← upValues_shiftIndex, predBind_open_renaming, termBind?, termBind, Option.getD_some]

theorem ShiftMap.transport {k c Γ Δ Φ Ξ} (h : ShiftMap k c Γ Δ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) :
    Transport (renEnv (shiftIndex k c)) Γ Φ Δ Ξ := by
  refine ⟨h.values, h.references, (by intro i; simp [renEnv]), ?_, ObservationEnv.AllSigs.renaming _ _⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact .hyp (List.mem_append_left _ (h.facts hp))
  · exact hf p hp

theorem hideConts_lookup {Γ : Ctx} {i : Nat} {a : Ty} : (hideConts Γ)[i]? = some (some a) ↔
    Γ[i]? = some (some a) ∧ a.Ordinary := by
  simp only [hideConts, List.getElem?_map]
  cases hi : Γ[i]? with
  | none => simp
  | some x => cases x with
    | none => simp
    | some t =>
      cases hc : t.core <;> simp [hc, Ty.Ordinary, Ordinary] <;> rintro rfl <;> simp [hc]

theorem ShiftMap.hide {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    ShiftMap k c (hideConts Γ) (hideConts Δ) := by
  constructor
  · simpa only [hideConts, List.length_map] using h.length
  · intro i a hi ha
    exact hideConts_lookup.mpr ⟨h.lookup i a (hideConts_lookup.mp hi).1 ha,
      (Ty.ordinary_shiftV _ _ _).mpr ha⟩

theorem ShiftMap.underParams {k c Γ Δ} (h : ShiftMap k c Γ Δ) (ps : List Ty) :
    ShiftMap k (c+ps.length) (bindParams Γ ps) (bindParams Δ (ps.map (Ty.shiftV k c))) := by
  constructor
  · simp only [bindParams, List.length_append, List.length_map, List.length_reverse, h.length]
    omega
  · intro i a hi ha
    by_cases hil : i < ps.length
    · have hie : shiftIndex k (c+ps.length) i = i := by simp [shiftIndex, show i<c+ps.length by omega]
      rw [hie]
      rw [bindParams, List.getElem?_append_left (by simpa using hil)]
      simp only [← List.map_reverse, List.getElem?_map, List.length_map]
      rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi
      simp only [List.getElem?_map] at hi
      cases hu : ps.reverse[i]? with
      | none => simp [hu] at hi
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hi
        cases hi
        simp only [Option.map_some, Ty.shiftV_comm]
    · have hij : ps.length ≤ shiftIndex k (c+ps.length) i := by unfold shiftIndex; split <;> omega
      have hie : shiftIndex k (c+ps.length) i - ps.length = shiftIndex k c (i-ps.length) := by
        unfold shiftIndex; split <;> split <;> omega
      rw [bindParams, List.getElem?_append_right (by simpa using hij)]
      simp only [List.length_map, List.length_reverse, List.getElem?_map, hie]
      rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
      simp only [List.length_map, List.length_reverse, List.getElem?_map] at hi
      cases hu : Γ[i-ps.length]? with
      | none => simp [hu] at hi
      | some u => cases u with
        | none => simp [hu] at hi
        | some u =>
          simp only [hu, Option.map_some, Option.some.injEq] at hi
          cases hi
          rw [h.lookup _ u hu ((Ty.ordinary_shiftV _ _ _).mp ha)]
          simp only [Option.map_some, Ty.shiftV_comm]

theorem ShiftMap.underNone {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    ShiftMap k (c+1) Γ.extendNone Δ.extendNone := by
  refine ⟨by simp [Ctx.extendNone, h.length]; omega, ?_⟩
  intro i a hi ho
  cases i with
  | zero => simp [Ctx.extendNone] at hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hi
    cases u with
    | none => cases he
    | some b =>
      cases he
      have hh := h.lookup i b hu ((Ty.ordinary_shiftV _ _ _).mp ho)
      have hs : shiftIndex k (c+1) (i+1) = shiftIndex k c i+1 := by unfold shiftIndex; split <;> split <;> omega
      simp only [Ctx.extendNone, hs, List.getElem?_cons_succ, List.getElem?_map, hh,
        Option.map_some, Ty.shiftV_comm]

theorem ShiftMap.outer (Γ : Ctx) (ps : List Ty) : ShiftMap ps.length 0 Γ (bindParams Γ ps) := by
  constructor
  · simp only [bindParams, List.length_append, List.length_map, List.length_reverse]; omega
  · intro i a hi ha
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte, bindParams]
    rw [List.getElem?_append_right (by simp only [List.length_map, List.length_reverse]; omega)]
    simp only [List.length_map, List.length_reverse, Nat.add_sub_cancel_right, List.getElem?_map,
      hi, Option.map_some]

theorem ShiftMap.outerNone (Γ : Ctx) : ShiftMap 1 0 Γ Γ.extendNone := by
  constructor
  · simp [Ctx.extendNone]
  · intro i a hi ho
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte, Ctx.extendNone,
      List.getElem?_cons_succ, List.getElem?_map, hi, Option.map_some]

theorem Entails.under_none {Γ : Ctx} {Φ p} (h : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails [] .empty Γ.extendNone.sortTable (Γ.extendNone.facts ++ Φ.map Pred.lift) p.lift := by
  rw [Ctx.sortTable_extendNone]
  apply (h.liftS _).weaken
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (Ctx.mem_facts_extendNone.mpr ⟨r,hr,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem liftMany_eq (n : Nat) (Φ : List Pred) :
    liftMany n Φ = Φ.map (Pred.shiftV n 0) := by
  induction n with
  | zero =>
    change Φ = Φ.map (Pred.shiftV 0 0)
    have he : Pred.shiftV 0 0 = id := by
      funext p
      change predBind (fun i => some (.var (shiftIndex 0 0 i))) p = p
      have hi : (fun i => some (Term.var (shiftIndex 0 0 i))) = (fun i => some (.var i)) := by
        funext i; simp [shiftIndex]
      rw [hi]; exact predBind_id p
    rw [he, List.map_id]
  | succ n ih =>
    change (liftMany n Φ).map Pred.lift = _
    rw [ih, List.map_map]
    congr 1

    funext p
    simp only [Function.comp_apply, Pred.lift, Pred.shiftV, predBind_comp]
    congr 1

@[simp] theorem liftMany_one (Φ : List Pred) : liftMany 1 Φ = Φ.map Pred.lift := rfl

theorem liftMany_shiftV (n k c : Nat) (Φ : List Pred) :
    (liftMany n Φ).map (Pred.shiftV k (c+n)) = liftMany n (Φ.map (Pred.shiftV k c)) := by
  simp only [liftMany_eq, List.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply, Pred.shiftV, predBind_comp]
  congr 1
  funext i
  simp only [Option.bind_some, termBind?, shiftIndex, Nat.not_lt_zero, ↓reduceIte]
  by_cases hi : i<c <;> simp [hi, show (i+n<c+n) ↔ i<c by omega]
  all_goals omega

theorem Entails.under_params {Γ Φ p} (h : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) p) (ps : List Ty) :
    Entails [] .empty (bindParams Γ ps).sortTable ((bindParams Γ ps).facts ++ liftMany ps.length Φ) (p.shiftV ps.length 0) := by
  apply (h.bindS (fun i => some (.var (shiftIndex ps.length 0 i)))
    (ShiftMap.outer Γ ps).values.sortPreserving).weaken
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ ((ShiftMap.outer Γ ps).facts hr)
  · exact List.mem_append_right _ (by rw [liftMany_eq]; exact List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem ShiftMap.conditions_params {k c Γ Δ Φ Ξ} (_h : ShiftMap k c Γ Δ)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (p.shiftV k c)) (ps : List Ty) :
    ∀ p ∈ liftMany ps.length Φ,
      Entails [] .empty (bindParams Δ (ps.map (Ty.shiftV k c))).sortTable ((bindParams Δ (ps.map (Ty.shiftV k c))).facts ++ liftMany ps.length Ξ)
        (p.shiftV k (c+ps.length)) := by
  intro p hp
  rw [liftMany_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have he := (hf q hq).under_params (ps.map (Ty.shiftV k c))
  simp only [List.length_map] at he
  have eqp : (q.shiftV ps.length 0).shiftV k (c+ps.length) =
      (q.shiftV k c).shiftV ps.length 0 := by
    have := congrArg (fun xs => xs.head?) (liftMany_shiftV ps.length k c [q])
    simpa only [liftMany_eq, List.map_cons, List.map_nil, List.head?_cons, Option.some.injEq] using this
  rw [eqp]
  exact he

theorem Ctx.mem_facts_hide {Γ : Ctx} {p : Pred} : p ∈ (hideConts Γ).facts ↔ p ∈ Γ.facts := by
  constructor
  · intro hp
    obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    exact Ctx.mem_facts.mpr ⟨i, a, q, (hideConts_lookup.mp hi).1, hq, rfl⟩
  · intro hp
    obtain ⟨i, a, q, hi, hq, rfl⟩ := Ctx.mem_facts.mp hp
    exact Ctx.mem_facts.mpr ⟨i, a, q, hideConts_lookup.mpr ⟨hi, Ty.assume_ordinary hq⟩, hq, rfl⟩

theorem Entails.hideConts {Γ Φ p} (h : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) p) :
    Entails [] .empty (hideConts Γ).sortTable ((hideConts Γ).facts ++ Φ) p := by
  apply (h.refine (Ctx.sortTable_refines fun i a s hi hs =>
    ⟨a, hideConts_lookup.mpr ⟨hi, hs.ordinary⟩, hs⟩)).weaken
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (Ctx.mem_facts_hide.mpr hq)
  · exact List.mem_append_right _ hq

theorem Transport.entails {θ Γ Φ Δ Ξ p} (ht : Transport θ Γ Φ Δ Ξ)
    (h : Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) p) : Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind θ.values p) := by
  apply (h.bindS θ.values ht.values.sortPreserving).cut
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact ht.facts r hr

theorem ShiftMap.sorted {k c Γ Δ a} (h : ShiftMap k c Γ Δ) (ha : Ty.Sorted Γ a) :
    (a.shiftV k c).Sorted Δ := by
  rw [Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV]
  exact Ty.sorted_rawSubstV ha _ h.values h.references

theorem ShiftMap.wf {k c Γ Δ nr nt a} (h : ShiftMap k c Γ Δ) (ha : Ty.WF nr nt Γ.length a) :
    (a.shiftV k c).WF nr nt Δ.length := by
  rw [h.length]
  exact Ty.wf_shiftV ha k c

theorem Ty.shiftV_of_wf_zero {nr nt a} (h : Ty.WF nr nt 0 a) (k c : Nat) : a.shiftV k c = a := by
  rw [Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV]
  exact Ty.rawSubstV_of_wf_zero h _

theorem ShiftMap.annotation {P C k c Γ Δ a} (h : ShiftMap k c Γ Δ)
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Δ (a.shiftV k c) :=
  ⟨h.wf ha.wf, h.sorted ha.sorted, h.declared ha.declared⟩

@[simp] theorem Val.renameList_length (vs : List Val) (ξ : Nat → Nat) :
    (Val.renameList ξ vs).length = vs.length := by
  induction vs <;> simp_all [Val.renameList]

theorem Eff.shiftV_singleFail (a : Ty) (k c : Nat) :
    Eff.shiftV k c (Eff.singleFail a) = Eff.singleFail (a.shiftV k c) := by
  simp only [Eff.singleFail, Eff.shiftV, shiftVTys, Ty.norm_shiftV]

theorem shiftIndex_strict (k c : Nat) : ∀ i j, i < j → shiftIndex k c i < shiftIndex k c j := by
  intro i j h; unfold shiftIndex; split <;> split <;> omega

theorem ShiftMap.typeAnnotations {P C k c Γ Δ ts} (h : ShiftMap k c Γ Δ)
    (ht : TypeAnnotations P C Γ ts) : TypeAnnotations P C Δ (ts.map (Ty.shiftV k c)) := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h.annotation (ht x hx)

theorem ShiftMap.rowAnnotations {P C k c Γ Δ es} (h : ShiftMap k c Γ Δ)
    (ht : RowAnnotations P C Γ es) : RowAnnotations P C Δ (es.map (Eff.shiftV k c)) := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h.annotation (ht x hx)

theorem ShiftMap.signature {P C k c Γ Δ t ks ts es} (h : ShiftMap k c Γ Δ)
    (ht : SignatureInstance P C Γ t ks ts es) :
    SignatureInstance P C Δ t ks (ts.map (Ty.shiftV k c)) (es.map (Eff.shiftV k c)) := by
  refine ⟨ht.source, h.typeAnnotations ht.types, ht.kinds.shift k c, h.rowAnnotations ht.rows, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (kindsEff_shiftV_iff f k c).mpr (ht.rowKinds f hf)
  · have hh := h.annotation ht.result
    simpa only [Ty.shiftV, instantiatedTel_shift_eq ht.source] using hh
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (Ty.shiftV_rangesScoped_iff 0 b k c).mpr (ht.typeRanges b hb)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (Eff.shiftV_rangesScoped_iff 0 f k c).mpr (ht.rowRanges f hf)

theorem Builtins.ValueAssumptions.sat_shiftV_norm {P B C Γ Δ a p k c}
    (hA : Builtins.ValueAssumptions P B) (ha : Ty.Annotation P C Γ a)
    (hb : Ty.Annotation P C Δ (a.shiftV k c)) (hs : B.sat (TypeCtx.constraints C) a.norm p) :
    B.sat (TypeCtx.constraints C) (a.shiftV k c).norm p := by
  have hh := hA.sat_rename C Γ Δ a.norm p (shiftIndex k c) (shiftIndex_strict k c) ha.norm
    (by simpa only [renameTy_shiftIndex, ← Ty.norm_shiftV] using hb.norm) hs
  simpa only [renameTy_shiftIndex, ← Ty.norm_shiftV] using hh

theorem Builtins.ValueAssumptions.admits_shiftV_norm {P B C Γ Δ b sg ts k c}
    (hA : Builtins.ValueAssumptions P B) (hl : B.sig b = some sg)
    (ha : TypeAnnotations P C Γ ts) (hb : TypeAnnotations P C Δ (ts.map (Ty.shiftV k c)))
    (hs : sg.admits (TypeCtx.constraints C) (Ty.normTys ts)) : sg.admits (TypeCtx.constraints C) (Ty.normTys (ts.map (Ty.shiftV k c))) := by
  have he : (Ty.normTys ts).map (renameTy (shiftIndex k c)) = Ty.normTys (ts.map (Ty.shiftV k c)) := by
    simp only [renameTy_shiftIndex, Ty.normTys_eq_map, List.map_map, Function.comp_def, Ty.norm_shiftV]
  simpa only [he] using hA.admits_rename b sg C Γ Δ (Ty.normTys ts) (shiftIndex k c) hl
    (shiftIndex_strict k c) ha.norm (by simpa only [he] using hb.norm) hs

theorem ShiftMap.admissible {P B C k c Γ Δ tps ne Qs Qt ts es e}
    (h : ShiftMap k c Γ Δ) (hA : Builtins.ValueAssumptions P B)
    (ht : TypeAnnotations P C Γ ts) (he : RowAnnotations P C Γ es)
    (ha : Admissible B C Γ.length tps ne Qs Qt ts es e) :
    Admissible B C Δ.length tps ne Qs Qt (ts.map (Ty.shiftV k c)) (es.map (Eff.shiftV k c)) e := by
  apply ha.map (Ty.shiftV k c) (Eff.shiftV k c)
  · apply ha.types.map
    intro a ha p hp
    exact hA.sat_shiftV_norm (ht a ha) (h.annotation (ht a ha)) hp
  · intro a hm; exact ⟨h.wf (ht a hm).wf, (Ty.ordinary_shiftV _ _ _).mpr (ha.typeScope a hm).2⟩
  · intro e he'; exact (h.annotation (he e he')).wf.2.2.2.1
  · exact ha.noFailRows.map _ (fun _ hn => hn.shift_values k c) (fun _ => rfl)

theorem ShiftMap.primitive {P B C k c Γ Δ b sg Q ts es}
    (h : ShiftMap k c Γ Δ) (hA : Builtins.ValueAssumptions P B) (hb : B.sig b = some sg)
    (ht : TypeAnnotations P C Γ ts) (he : RowAnnotations P C Γ es)
    (ha : PrimitiveAdmissible C Γ.length sg Q ts es) :
    PrimitiveAdmissible C Δ.length sg Q (ts.map (Ty.shiftV k c)) (es.map (Eff.shiftV k c)) := by
  apply ha.map (Ty.shiftV k c) (Eff.shiftV k c)
  · exact hA.admits_shiftV_norm hb ht (h.typeAnnotations ht) ha.admits
  · intro a hm; exact ⟨h.wf (ht a hm).wf, (Ty.ordinary_shiftV _ _ _).mpr (ha.typeScope a hm).2⟩
  · intro e hm; exact (h.annotation (he e hm)).wf.2.2.2.1
  · exact ha.noFailRows.map _ (fun _ hn => hn.shift_values k c) (fun _ => rfl)

theorem ShiftMap.methodRows {P C k c Γ Δ Q ms es} (h : ShiftMap k c Γ Δ)
    (he : RowAnnotations P C Γ es) (ha : MethodRowsAdmissible C Γ.length Q ms es) :
    MethodRowsAdmissible C Δ.length Q ms (es.map (Eff.shiftV k c)) :=
  ha.map _ (fun e hm => (h.annotation (he e hm)).wf.2.2.2.1)
    (ha.2.2.2.2.map _ (fun _ hn => hn.shift_values k c) (fun _ => rfl))

theorem retained_shiftIndex_zero : shiftIndex 0 0 = id := by
  funext i; simp [shiftIndex]
theorem retained_shift_zero (a : Ty) : a.shiftV 0 0 = a := by
  rw [Ty.shiftV_eq_renameTy, retained_shiftIndex_zero, renameTy_id]
theorem retained_shift_empty : ShiftMap 0 0 [] [] :=
  ⟨rfl, by intro i a hi; simp at hi⟩

theorem Eff.shiftV_single (l : EffName) (k c : Nat) :
    Eff.shiftV k c (Eff.single l) = Eff.single l := rfl

/-- 計算の移動では、resumeが読む継続の位置も保存する。 -/
structure FullShiftMap (k c : Nat) (Γ Δ : Ctx) : Prop where
  length : Δ.length = Γ.length+k
  lookup : ∀ i a, Γ[i]? = some (some a) → Δ[shiftIndex k c i]? = some (some (a.shiftV k c))

theorem FullShiftMap.values {k c Γ Δ} (h : FullShiftMap k c Γ Δ) : ShiftMap k c Γ Δ :=
  ⟨h.length, fun i a hi _ => h.lookup i a hi⟩

theorem ShiftMap.hideFull {k c Γ Δ} (h : ShiftMap k c Γ Δ) :
    FullShiftMap k c (hideConts Γ) (hideConts Δ) :=
  ⟨h.hide.length, fun i a hi => h.hide.lookup i a hi (hideConts_lookup.mp hi).2⟩

theorem FullShiftMap.underParams {k c Γ Δ} (h : FullShiftMap k c Γ Δ) (ps : List Ty) :
    FullShiftMap k (c+ps.length) (bindParams Γ ps) (bindParams Δ (ps.map (Ty.shiftV k c))) := by
  constructor
  · simp only [bindParams, List.length_append, List.length_map, List.length_reverse, h.length]
    omega
  · intro i a hi
    by_cases hil : i < ps.length
    · have hie : shiftIndex k (c+ps.length) i = i := by simp [shiftIndex, show i<c+ps.length by omega]
      rw [hie]
      rw [bindParams, List.getElem?_append_left (by simpa using hil)]
      simp only [← List.map_reverse, List.getElem?_map, List.length_map]
      rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi
      simp only [List.getElem?_map] at hi
      cases hu : ps.reverse[i]? with
      | none => simp [hu] at hi
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hi
        cases hi
        simp only [Option.map_some, Ty.shiftV_comm]
    · have hij : ps.length ≤ shiftIndex k (c+ps.length) i := by unfold shiftIndex; split <;> omega
      have hie : shiftIndex k (c+ps.length) i - ps.length = shiftIndex k c (i-ps.length) := by
        unfold shiftIndex; split <;> split <;> omega
      rw [bindParams, List.getElem?_append_right (by simpa using hij)]
      simp only [List.length_map, List.length_reverse, List.getElem?_map, hie]
      rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
      simp only [List.length_map, List.length_reverse, List.getElem?_map] at hi
      cases hu : Γ[i-ps.length]? with
      | none => simp [hu] at hi
      | some u => cases u with
        | none => simp [hu] at hi
        | some u =>
          simp only [hu, Option.map_some, Option.some.injEq] at hi
          cases hi
          rw [h.lookup _ u hu]
          simp only [Option.map_some, Ty.shiftV_comm]

theorem FullShiftMap.underNone {k c Γ Δ} (h : FullShiftMap k c Γ Δ) :
    FullShiftMap k (c+1) Γ.extendNone Δ.extendNone := by
  refine ⟨by simp [Ctx.extendNone, h.length]; omega, ?_⟩
  intro i a hi
  cases i with
  | zero => simp [Ctx.extendNone] at hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hi
    cases u with
    | none => cases he
    | some b =>
      cases he
      have hh := h.lookup i b hu
      have hs : shiftIndex k (c+1) (i+1) = shiftIndex k c i+1 := by unfold shiftIndex; split <;> split <;> omega
      simp only [Ctx.extendNone, hs, List.getElem?_cons_succ, List.getElem?_map, hh,
        Option.map_some, Ty.shiftV_comm]

theorem FullShiftMap.outer (Γ : Ctx) (ps : List Ty) : FullShiftMap ps.length 0 Γ (bindParams Γ ps) := by
  constructor
  · simp only [bindParams, List.length_append, List.length_map, List.length_reverse]; omega
  · intro i a hi
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte, bindParams]
    rw [List.getElem?_append_right (by simp only [List.length_map, List.length_reverse]; omega)]
    simp only [List.length_map, List.length_reverse, Nat.add_sub_cancel_right, List.getElem?_map,
      hi, Option.map_some]

theorem FullShiftMap.outerNone (Γ : Ctx) : FullShiftMap 1 0 Γ Γ.extendNone := by
  constructor
  · simp [Ctx.extendNone]
  · intro i a hi
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte, Ctx.extendNone,
      List.getElem?_cons_succ, List.getElem?_map, hi, Option.map_some]

theorem FullShiftMap.hide {k c Γ Δ} (h : FullShiftMap k c Γ Δ) :
    FullShiftMap k c (hideConts Γ) (hideConts Δ) := h.values.hideFull

theorem Eff.shiftV_of_wf_zero {nr nt e} (h : Eff.WF nr nt 0 e) (k c : Nat) :
    Eff.shiftV k c e = e := by
  rw [Eff.shiftV_eq_renameEff, renameEff_eq_rawSubstV, Eff.rawSubstV_of_wf_zero h]

theorem liftMany_add (m n : Nat) (Φ : List Pred) :
    liftMany n (liftMany m Φ) = liftMany (m+n) Φ := by
  simp only [liftMany_eq, List.map_map, Function.comp_def, Pred.shiftV_add]

@[simp] theorem bindParams_single (Γ : Ctx) (a : Ty) : bindParams Γ [a]=Γ.extend a := rfl

theorem FullShiftMap.underMany {k c Γ Δ} (h : FullShiftMap k c Γ Δ) (ps : List Ty) :
    FullShiftMap k (c+ps.length) (Γ.extendMany ps) (Δ.extendMany (binderRenames k c ps)) := by
  induction ps generalizing Γ Δ c with
  | nil => simpa only [Ctx.extendMany,binderRenames,List.length_nil,Nat.add_zero] using h
  | cons a as ih =>
    have hh := ih (by simpa only [bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add] using h.underParams [a])
    simpa only [Ctx.extendMany,binderRenames,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hh

theorem FullShiftMap.shiftEAt {k c Γ Δ} (h : FullShiftMap k c Γ Δ) (n d : Nat) :
    FullShiftMap k c (Γ.shiftEAt n d) (Δ.shiftEAt n d) := by
  constructor
  · simpa only [Ctx.shiftEAt,List.length_map] using h.length
  · intro i a hi
    simp only [Ctx.shiftEAt,List.getElem?_map] at hi ⊢
    cases hg : Γ[i]? with
    | none => simp [hg] at hi
    | some u => cases u with
      | none => simp [hg] at hi
      | some b =>
        simp only [hg,Option.map_some,Option.some.injEq] at hi
        cases hi
        rw [h.lookup _ _ hg]
        simp only [Option.map_some,shiftTypes_shiftV]

theorem FullShiftMap.conditions_many {k c Γ Δ Φ Ξ} (h : FullShiftMap k c Γ Δ)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)) (ps : List Ty) :
    ∀ p∈liftMany ps.length Φ,
      Entails [] .empty (Δ.extendMany (binderRenames k c ps)).sortTable ((Δ.extendMany (binderRenames k c ps)).facts++liftMany ps.length Ξ) (p.shiftV k (c+ps.length)) := by
  induction ps generalizing Γ Δ c Φ Ξ with
  | nil =>
    change ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)
    exact hf
  | cons a as ih =>
    have hm : FullShiftMap k (c+1) (Γ.extend a) (Δ.extend (a.shiftV k c)) := by
      simpa only [bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add] using h.underParams [a]
    have hf1 : ∀ p∈Φ.map Pred.lift,Entails [] .empty (Δ.extend (a.shiftV k c)).sortTable ((Δ.extend (a.shiftV k c)).facts++Ξ.map Pred.lift) (p.shiftV k (c+1)) := by
      simpa only [bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add,liftMany_one] using h.values.conditions_params hf [a]
    have hh := ih hm hf1
    simpa only [Ctx.extendMany,binderRenames,List.length_cons,←liftMany_one,liftMany_add,Nat.add_assoc,Nat.add_comm 1] using hh

theorem OpSig.continuation_shift_values {sg : OpSig} (hw : sg.WF) (t : Ty) (e : Eff) (k c : Nat) :
    (sg.continuation t e).shiftV k (c+sg.params.length)=sg.continuation (t.shiftV k c) (e.shiftV k c) := by
  simp only [OpSig.continuation,Ty.shiftV,Ty.shiftV_fixed_before hw.2 k (c+sg.params.length) (by omega),
    Ty.shiftV_comm,Eff.shiftV_comm,←shiftTypes_shiftV,←shiftRowsTypes_shiftV]

theorem FullShiftMap.clause {k c Γ Δ} (h : FullShiftMap k c Γ Δ) (sg : OpSig) (hw : sg.WF) (t : Ty) (e : Eff) :
    FullShiftMap k (c+(sg.params.length+1)) (sg.context Γ t e)
      (sg.context Δ (t.shiftV k c) (e.shiftV k c)) := by
  have hh := (h.shiftEAt sg.tparams.length 0).underMany sg.params
  have hps : binderRenames k c sg.params=sg.params := by simpa using binderRenames_fixed hw.1 k c
  rw [hps] at hh
  have hx := hh.underParams [sg.continuation t e]
  simpa only [OpSig.context,Ctx.shiftE,bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    Nat.zero_add,Nat.add_assoc,OpSig.continuation_shift_values hw] using hx

theorem FullShiftMap.conditions_clause {k c Γ Δ Φ Ξ} (h : FullShiftMap k c Γ Δ)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)) (sg : OpSig) (hw : sg.WF) (t : Ty) (e : Eff) :
    ∀ p∈liftMany (sg.params.length+1) Φ,
      Entails [] .empty (sg.context Δ (t.shiftV k c) (e.shiftV k c)).sortTable ((sg.context Δ (t.shiftV k c) (e.shiftV k c)).facts++liftMany (sg.params.length+1) Ξ)
        (p.shiftV k (c+(sg.params.length+1))) := by
  have hm0 := h.shiftEAt sg.tparams.length 0
  have hf0 : ∀ p∈Φ,Entails [] .empty (Δ.shiftE sg.tparams.length).sortTable ((Δ.shiftE sg.tparams.length).facts++Ξ) (p.shiftV k c) :=
    fun p hp => (TypeCtxMap.shiftEAt Δ sg.tparams.length 0).entails (hf p hp)
  have hm1 := hm0.underMany sg.params
  have hf1 := hm0.conditions_many hf0 sg.params
  have hps : binderRenames k c sg.params=sg.params := by simpa using binderRenames_fixed hw.1 k c
  rw [hps] at hm1 hf1
  have hh := hm1.values.conditions_params hf1 [sg.continuation t e]
  simpa only [OpSig.context,Ctx.shiftE,bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    Nat.zero_add,←liftMany_one,liftMany_add,Nat.add_assoc,OpSig.continuation_shift_values hw] using hh

theorem FullShiftMap.failure {k c Γ Δ} (h : FullShiftMap k c Γ Δ) (E : Ty) :
    FullShiftMap k (c+2) (failureContext Γ E) (failureContext Δ (E.shiftV k c)) := by
  have hh := (h.shiftEAt 1 0).underParams [shiftTypes 1 0 E]
  have hx := hh.underNone
  simpa only [failureContext,Ctx.shiftE,bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    Nat.zero_add,←shiftTypes_shiftV,Nat.add_assoc] using hx

theorem FullShiftMap.conditions_failure {k c Γ Δ Φ Ξ} (h : FullShiftMap k c Γ Δ)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (p.shiftV k c)) (E : Ty) :
    ∀ p∈liftMany 2 Φ,Entails [] .empty (failureContext Δ (E.shiftV k c)).sortTable ((failureContext Δ (E.shiftV k c)).facts++liftMany 2 Ξ) (p.shiftV k (c+2)) := by
  have hm0 := h.shiftEAt 1 0
  have hf0 : ∀ p∈Φ,Entails [] .empty (Δ.shiftE 1).sortTable ((Δ.shiftE 1).facts++Ξ) (p.shiftV k c) :=
    fun p hp => (TypeCtxMap.shiftEAt Δ 1 0).entails (hf p hp)
  have hf1 := hm0.values.conditions_params hf0 [shiftTypes 1 0 E]
  simp only [bindParams_single,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add,liftMany_one,←shiftTypes_shiftV] at hf1
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simpa only [failureContext,Ctx.shiftE,Pred.shiftV_lift,Nat.add_assoc,show liftMany 2 Ξ=(Ξ.map Pred.lift).map Pred.lift from rfl] using (hf1 q hq).under_none

theorem shiftIndex_zero (c : Nat) : shiftIndex 0 c = id := by
  funext i; simp [shiftIndex]

theorem shiftIndex_add (k : Nat) : shiftIndex k 0 = (fun i => i+k) := by
  funext i; simp [shiftIndex]

theorem Ty.shiftV_zero (a : Ty) (c : Nat) : a.shiftV 0 c = a := by
  rw [Ty.shiftV_eq_renameTy, shiftIndex_zero, renameTy_id]

theorem Eff.shiftV_zero (e : Eff) (c : Nat) : Eff.shiftV 0 c e = e := by
  rw [Eff.shiftV_eq_renameEff, shiftIndex_zero, renameEff_id]

theorem Pred.shiftV_zero (p : Pred) (c : Nat) : p.shiftV 0 c = p := by
  simp only [Pred.shiftV, shiftIndex_zero]
  exact predBind_id p

theorem Tel.shiftV_zero (t : Tel) (c : Nat) : Tel.shiftV 0 c t = t := by
  rw [Tel.shiftV_eq_rawBind, shiftIndex_zero]
  exact Tel.rawBind_id t

@[simp] theorem fieldFacts_shiftV {n obs alts links k c}
    (valid : LinksValid alts n links) :
    (fieldFacts n obs links).map (Pred.shiftV k (c+n)) =
      fieldFacts n (obs.map (termBind (fun i => some (.var (shiftIndex k c i))))) links := by
  have he : Pred.shiftV k (c+n) = predBind (fun i => some (.var (upRen n (shiftIndex k c) i))) := by
    funext p
    simp only [Pred.shiftV,upRen_shiftIndex,shiftIndex]
  rw [he]
  exact fieldFacts_rename valid (shiftIndex k c)

end Benitoite.Release.Refinement
