import Benitoite.Release.Refinement.SubstTypingImages

/-! # 値の代入の条件の持ち上げ

代入の条件を引数・格納・節・多相・固定の引数・ハンドラの節と条件へ持ち上げる補題を置く。
-/

namespace Benitoite.Release.Refinement

theorem SubstOk.upN {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hstore : Ψ.WF)
    (hf : ∀ p ∈ Φ, Entails [] .empty Δ.sortTable (Δ.facts ++ Ξ) (predBind (valEnv ν).values p))
    (ps : List Ty) (hw : BinderTypes.WF C.length Γ ps) (hs : BinderTypes.Sorted Γ ps) :
    SubstOk P B Ψ Q C (Γ.extendMany ps) (liftMany ps.length Φ)
      (Δ.extendMany (binderImages ν ps)) (liftMany ps.length Ξ)
      (R0.map (Ty.shiftV ps.length 0)) (upSubst ps.length ν) := by
  induction ps generalizing Γ Δ Φ Ξ R0 ν with
  | nil =>
    have he : R0.map (Ty.shiftV 0 0) = R0 := by
      cases R0 <;> simp [Ty.shiftV_zero]
    change SubstOk P B Ψ Q C Γ Φ Δ Ξ (R0.map (Ty.shiftV 0 0)) (upSubst 0 ν)
    rw [he, upSubst_zero]
    exact h
  | cons a as ih =>
    have hf1 : ∀ p ∈ Φ.map Pred.lift,
        Entails [] .empty (Δ.extend (substTyValues ν a)).sortTable ((Δ.extend (substTyValues ν a)).facts ++ Ξ.map Pred.lift)
          (predBind (valEnv (upSubst 1 ν)).values p) := by
      intro p hp
      simpa only [valEnv_upSubst_one, ← substTyValues_eq_bind] using
        ((h.transport hf).up a).facts p (List.mem_append_right _ hp)
    have hh := ih (h.up hA hstore hf a hw.1 hs.1) hf1 hw.2 hs.2
    rw [show Φ.map Pred.lift = liftMany 1 Φ from rfl,
      show Ξ.map Pred.lift = liftMany 1 Ξ from rfl] at hh
    simpa only [Ctx.extendMany, binderImages, List.length_cons, liftMany_add,
      upSubst_add, Option.map_map, Function.comp_def, Ty.shiftV_add, Nat.add_comm 1] using hh

theorem SubstOk.upNValue {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.ValueAssumptions P B)
    (hstore : Ψ.WF) (ps : List Ty) :
    SubstOk P B Ψ Q C (Γ.extendMany ps) (liftMany ps.length Φ)
      (Δ.extendMany (binderImages ν ps)) (liftMany ps.length Ξ)
      (R0.map (Ty.shiftV ps.length 0)) (upSubst ps.length ν) := by
  induction ps generalizing Γ Δ Φ Ξ R0 ν with
  | nil =>
    have he : R0.map (Ty.shiftV 0 0)=R0 := by cases R0 <;> simp [Ty.shiftV_zero]
    change SubstOk P B Ψ Q C Γ Φ Δ Ξ (R0.map (Ty.shiftV 0 0)) (upSubst 0 ν)
    rw [he,upSubst_zero]; exact h
  | cons a as ih =>
    have hh := ih (h.upValue hA hstore a)
    rw [show Φ.map Pred.lift=liftMany 1 Φ from rfl,show Ξ.map Pred.lift=liftMany 1 Ξ from rfl] at hh
    simpa only [Ctx.extendMany,binderImages,List.length_cons,liftMany_add,upSubst_add,
      Option.map_map,Function.comp_def,Ty.shiftV_add,Nat.add_comm 1] using hh

theorem SubstOk.store {P B Ψ Ψ' Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.ValueAssumptions P B)
    (hw : Ψ.WF) (hp : Ψ.PreservesNormals Ψ') : SubstOk P B Ψ' Q C Γ Φ Δ Ξ R0 ν := by
  intro i a hi
  match h i a hi with
  | .ordinary ho hv =>
    refine .ordinary ho ?_
    have hm : ShiftMap 0 0 Δ Δ := ⟨by omega,fun i a hi _ => by simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using hi⟩
    have hh := hv.shift_values hA hw hp hm (Ξ := Ξ)
      (fun p hp => by rw [Pred.shiftV_zero]; exact .hyp (List.mem_append_right _ hp))
    simpa only [shiftIndex_zero,Val.rename_identity,Ty.shiftV_zero] using hh
  | .hidden hn hc => exact .hidden hn hc
  | .contLoc he ht hw hv hl hr => exact .contLoc he ht hw hv (hp _ _ hl trivial) hr
  | .contVar he hv hi => exact .contVar he hv hi

theorem Transport.many_values {Γ Φ Δ Ξ ν} (h : Transport (valEnv ν) Γ Φ Δ Ξ) (ps : List Ty) :
    Transport (valEnv (upSubst ps.length ν)) (Γ.extendMany ps) (liftMany ps.length Φ)
      (Δ.extendMany (binderImages ν ps)) (liftMany ps.length Ξ) := by
  induction ps generalizing Γ Φ Δ Ξ ν with
  | nil => simpa only [List.length_nil,Ctx.extendMany,binderImages,upSubst_zero,liftMany_eq,show Pred.shiftV 0 0=_root_.id from funext (fun (p : Pred) => p.shiftV_zero 0),List.map_id] using h
  | cons a as ih =>
    have hu : Transport (valEnv (upSubst 1 ν)) (Γ.extend a) (Φ.map Pred.lift)
        (Δ.extend (substTyValues ν a)) (Ξ.map Pred.lift) := by
      simpa only [valEnv_upSubst_one,substTyValues] using h.up a
    have hh := ih hu
    simpa only [Ctx.extendMany,binderImages,List.length_cons,←liftMany_one,liftMany_add,upSubst_add,Nat.add_comm 1] using hh

theorem TypedImages.hide_substOk {P B Ψ Q C Γ Δ Ξ ν Φ}
    (h : TypedImages P B Ψ Q C Γ Δ Ξ ν) (hA : Builtins.ValueAssumptions P B)
    (hw : Ψ.WF) (Ψ' : StoreTy) (hp : Ψ.PreservesNormals Ψ') (R0 : Option Ty) :
    SubstOk P B Ψ' Q C (hideConts Γ) Φ (hideConts Δ) Ξ R0 ν := by
  intro i a hi
  have ho := (hideConts_lookup.mp hi).2
  exact .ordinary ho ((h.hide hA hw Ψ' hp) i a hi ho)

theorem ImageOk.liftParams {P B Ψ Q C Δ Ξ R0 ν i a}
    (h : ImageOk P B Ψ Q C Δ Ξ R0 ν i a)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) (ps : List Ty) :
    ImageOk P B Ψ Q C (bindParams Δ ps) (liftMany ps.length Ξ)
      (R0.map (Ty.shiftV ps.length 0)) (upSubst ps.length ν) (i+ps.length) (a.shiftV ps.length 0) := by
  have hn : ¬ i+ps.length < ps.length := by omega
  have he := Ty.bind_shiftV_values a ps.length ν
  match h with
  | .ordinary ho hv =>
    refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr ho) ?_
    rw [he]
    have hh := hv.shift_values (store' := Ψ) hA hw (.refl _) (ShiftMap.outer Δ ps)
      (Ξ := liftMany ps.length Ξ) (fun p hp => .hyp (List.mem_append_right _ (by
        rw [liftMany_eq]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)))
    simpa only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, shiftIndex_add] using hh
  | .hidden hno hnc =>
    exact .hidden (fun hn => hno ((Ty.ordinary_shiftV _ _ _).mp hn))
      (by cases a <;> simp_all [Ty.shiftV])
  | .contLoc (b := b) (t := t) (e := e) (b' := b') (t' := t') (e' := e') ha hb hc hv hl hr =>
    have hec : (substTyValues ν a).shiftV ps.length 0 = substTyValues ν a := Ty.shiftV_of_wf_zero hc _ _
    have hR : R0.map (Ty.shiftV ps.length 0) = R0 := by
      cases ho : R0 with
      | none => rfl
      | some r => simp only [Option.map_some]; exact congrArg some (Ty.shiftV_of_wf_zero (hr r ho) _ _)
    rw [hR]
    refine .contLoc (b := b.shiftV ps.length 0) (t := t.shiftV ps.length 0) (e := Eff.shiftV ps.length 0 e)
      (by simp only [ha, Ty.shiftV]) ?_ ?_ ?_ hl hr
    · rw [he, hec]; exact hb
    · rw [he, hec]; exact hc
    · simp only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, hv, Val.rename]
  | .contVar (b := b) (t := t) (e := e) (j := j) ha hv hl =>
    refine .contVar (j := j+ps.length) (b := b.shiftV ps.length 0) (t := t.shiftV ps.length 0)
      (e := Eff.shiftV ps.length 0 e) (by simp only [ha, Ty.shiftV]) ?_ ?_
    · simp only [upSubst, hn, ↓reduceIte, Nat.add_sub_cancel, hv, Val.rename]
    · obtain ⟨b', t', e', hi, heq⟩ := hl
      refine ⟨b'.shiftV ps.length 0, t'.shiftV ps.length 0, Eff.shiftV ps.length 0 e', ?_, ?_⟩
      · rw [bindParams, List.getElem?_append_right (by simp only [List.length_map, List.length_reverse]; omega)]
        simp only [List.length_map, List.length_reverse, Nat.add_sub_cancel_right,
          List.getElem?_map, hi, Option.map_some, Ty.shiftV]
      · rw [he]
        exact (Ty.norm_shiftV (.cont b' t' e') ps.length 0).trans (congrArg (Ty.shiftV ps.length 0) heq)

theorem SubstOk.params {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) (ps : List Ty) :
    SubstOk P B Ψ Q C (bindParams Γ ps) (liftMany ps.length Φ)
      (bindParams Δ (ps.map (substTyValues ν))) (liftMany ps.length Ξ)
      (R0.map (Ty.shiftV ps.length 0)) (upSubst ps.length ν) := by
  intro i a hi
  by_cases ho : a.Ordinary
  · exact .ordinary ho (h.images.params hA hw ps i a hi ho)
  · by_cases hil : i < ps.length
    · rw [bindParams, List.getElem?_append_left (by simpa using hil)] at hi
      simp only [List.getElem?_map] at hi
      cases hu : ps.reverse[i]? with
      | none => simp [hu] at hi
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hi
        cases hi
        cases u <;> simp only [Ty.shiftV, Ty.Ordinary, Ordinary, Ty.core] at ho
        all_goals try (solve | apply False.elim; apply ho; intros; simp)
        case refined a p =>
          exact .hidden ho (by intros; simp [Ty.shiftV])
        case cont b t e =>
          refine .contVar (j := i) rfl (by simp [upSubst, hil]) ?_
          rw [Ty.bind_shiftV_values]
          rw [bindParams, List.getElem?_append_left (by simpa using hil)]
          refine ⟨(substTyValues ν b).shiftV ps.length 0, (substTyValues ν t).shiftV ps.length 0,
            Eff.shiftV ps.length 0 (substEffValues ν e), ?_, ?_⟩
          · simp only [← List.map_reverse, List.getElem?_map, List.length_map, hu, Option.map_some,
              substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.shiftV, substEffValues, Eff.bind]
          · exact (Ty.norm_shiftV (substTyValues ν (.cont b t e)) ps.length 0).trans
              (congrArg (Ty.shiftV ps.length 0) (substTyValues_normal _ _))
    · rw [bindParams, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hil)] at hi
      simp only [List.length_map, List.length_reverse, List.getElem?_map] at hi
      cases hu : Γ[i-ps.length]? with
      | none => simp [hu] at hi
      | some u => cases u with
        | none => simp [hu] at hi
        | some u =>
          simp only [hu, Option.map_some, Option.some.injEq] at hi
          cases hi
          have hh := (h (i-ps.length) u hu).liftParams hA hw (ps.map (substTyValues ν))
          simpa only [List.length_map, Nat.sub_add_cancel (Nat.le_of_not_gt hil)] using hh

theorem ImageOk.shiftEAt {P B Ψ Q C Δ Ξ R0 ν i a C' k c}
    (h : ImageOk P B Ψ Q C Δ Ξ R0 ν i a) (hA : Builtins.TypeAssumptions P B)
    (hstore : Ψ.WF) (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length=C.length+k) :
    ImageOk P B Ψ Q C' (Δ.shiftEAt k c) Ξ (R0.map (shiftTypes k c))
      (fun i => (ν i).shiftEAt k c) i (shiftTypes k c a) := by
  match h with
  | .ordinary ho hv =>
    refine .ordinary ((Ty.ordinary_shiftTypes _ _ _).mpr ho) ?_
    rw [substTyValues_shiftEAt]
    exact hv.shift_types hA hstore hC hn (TypeCtxMap.shiftEAt Δ k c)
  | .hidden hno hnc =>
    exact .hidden (fun hn => hno ((Ty.ordinary_shiftTypes _ _ _).mp hn))
      (by cases a <;> simp_all [shiftTypes])
  | .contLoc (b' := b') (t' := t') (e' := e') (l := l) he ht hw hv hl hr =>
    have hc := Ty.shiftTypes_of_wf_zero hw k c
    have hR : R0.map (shiftTypes k c)=R0 := by
      cases he : R0 with
      | none => rfl
      | some r => exact congrArg some (Ty.shiftTypes_of_wf_zero (hr r he) k c)
    subst he
    refine .contLoc (b' := b') (t' := t') (e' := e') (l := l) rfl ?_ ?_ ?_ ?_ ?_
    · rw [substTyValues_shiftEAt,hc]; exact ht
    · rw [substTyValues_shiftEAt,hc]; exact hw
    · simp only [hv,Val.shiftEAt]
    · simpa only [hR] using hl
    · simpa only [hR] using hr
  | .contVar (j := j) he hv hi =>
    subst he
    refine .contVar (j := j) rfl (by simp only [hv,Val.shiftEAt]) ?_
    obtain ⟨b', t', e', hi, heq⟩ := hi
    refine ⟨shiftTypes k c b', shiftTypes k c t', shiftRowsTypes k c e', ?_, ?_⟩
    · exact (TypeCtxMap.shiftEAt Δ k c).lookup _ _ hi
    · rw [substTyValues_shiftEAt]
      exact (Ty.norm_shiftTypes (.cont b' t' e') k c).trans (congrArg (shiftTypes k c) heq)

theorem SubstOk.shiftEAt {P B Ψ Q C Γ Φ Δ Ξ R0 ν C' k c}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.TypeAssumptions P B)
    (hstore : Ψ.WF) (hC : TypeParamRenaming C C' (shiftIndex k c)) (hn : C'.length=C.length+k) :
    SubstOk P B Ψ Q C' (Γ.shiftEAt k c) Φ (Δ.shiftEAt k c) Ξ (R0.map (shiftTypes k c))
      (fun i => (ν i).shiftEAt k c) := by
  intro i a hi
  simp only [Ctx.shiftEAt,List.getElem?_map] at hi
  cases hg : Γ[i]? with
  | none => simp [hg] at hi
  | some u => cases u with
    | none => simp [hg] at hi
    | some b =>
      simp only [hg,Option.map_some,Option.some.injEq] at hi
      cases hi
      exact (h _ _ hg).shiftEAt hA hstore hC hn

theorem SubstOk.shiftE {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.TypeAssumptions P B)
    (hstore : Ψ.WF) (_hΓ : Ctx.WF 0 C.length Γ) (_hΔ : Ctx.WF 0 C.length Δ) (extra : TypeCtx) :
    SubstOk P B Ψ Q (extra++C) (Γ.shiftE extra.length) Φ (Δ.shiftE extra.length) Ξ
      (R0.map (shiftTypes extra.length 0)) (fun i => (ν i).shiftE extra.length) := by
  apply h.shiftEAt hA hstore
  · simpa only [List.nil_append,List.length_nil] using TypeParamRenaming.insert [] extra C
  · simp [Nat.add_comm]

theorem SubstOk.clause {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.ValueAssumptions P B) (hstore : Ψ.WF)
    (hf : ∀ p∈Φ, Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (predBind (valEnv ν).values p))
    (ps : List Ty) (hw : BinderTypes.WF C.length Γ ps) (hs : BinderTypes.Sorted Γ ps)
    (cont : Option Ty)
    (_hk : ∀ a, cont=some a → a.WF 0 C.length (Γ.length+ps.length) ∧ a.Sorted (Γ.extendMany ps)) :
    SubstOk P B Ψ Q C ((Γ.extendMany ps).extendOption cont) (liftMany (ps.length+1) Φ)
      ((Δ.extendMany (binderImages ν ps)).extendOption (cont.map (substTyValues (upSubst ps.length ν))))
      (liftMany (ps.length+1) Ξ) (R0.map (Ty.shiftV (ps.length+1) 0)) (upSubst (ps.length+1) ν) := by
  have hh := h.upN hA hstore hf ps hw hs
  cases cont with
  | none =>
    have hx := hh.extendNone hA hstore
    simpa only [Ctx.extendOption,Option.map_none,←liftMany_one,liftMany_add,upSubst_add,Option.map_map,Function.comp_def,
      Ty.shiftV_add,Nat.add_comm 1] using hx
  | some a =>
    have hx := hh.upValue hA hstore a
    simpa only [Ctx.extendOption,Option.map_some,←liftMany_one,liftMany_add,upSubst_add,Option.map_map,Function.comp_def,
      Ty.shiftV_add,Nat.add_comm 1] using hx

theorem SubstOk.clauseValue {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF)
    (ps : List Ty) (cont : Option Ty) :
    SubstOk P B Ψ Q C ((Γ.extendMany ps).extendOption cont) (liftMany (ps.length+1) Φ)
      ((Δ.extendMany (binderImages ν ps)).extendOption (cont.map (substTyValues (upSubst ps.length ν))))
      (liftMany (ps.length+1) Ξ) (R0.map (Ty.shiftV (ps.length+1) 0)) (upSubst (ps.length+1) ν) := by
  have hh := h.upNValue hA hw ps
  cases cont with
  | none =>
    have hx := hh.extendNone hA hw
    simpa only [Ctx.extendOption,Option.map_none,←liftMany_one,liftMany_add,upSubst_add,Option.map_map,Function.comp_def,
      Ty.shiftV_add,Nat.add_comm 1] using hx
  | some a =>
    have hx := hh.upValue hA hw a
    simpa only [Ctx.extendOption,Option.map_some,←liftMany_one,liftMany_add,upSubst_add,Option.map_map,Function.comp_def,
      Ty.shiftV_add,Nat.add_comm 1] using hx

theorem Transport.clause_values {Γ Φ Δ Ξ ν} (h : Transport (valEnv ν) Γ Φ Δ Ξ)
    (ps : List Ty) (cont : Option Ty) :
    Transport (valEnv (upSubst (ps.length+1) ν)) ((Γ.extendMany ps).extendOption cont)
      (liftMany (ps.length+1) Φ)
      ((Δ.extendMany (binderImages ν ps)).extendOption (cont.map (substTyValues (upSubst ps.length ν))))
      (liftMany (ps.length+1) Ξ) := by
  have hh := h.many_values ps
  cases cont with
  | none =>
    have hx := hh.extendNone
    simpa only [Ctx.extendOption,Option.map_none,←liftMany_one,liftMany_add,upSubst_add,
      ←valEnv_upSubst_one,Nat.add_comm 1] using hx
  | some a =>
    have hx := hh.up a
    simpa only [Ctx.extendOption,Option.map_some,←liftMany_one,liftMany_add,upSubst_add,
      ←valEnv_upSubst_one,substTyValues,Nat.add_comm 1] using hx

theorem SubstOk.poly {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (extra : TypeCtx) :
    SubstOk P B (hideBuilders Ψ) Q (extra++C) (Γ.shiftE extra.length) Φ
      (Δ.shiftE extra.length) Ξ (R0.map (shiftTypes extra.length 0))
      (fun i => (ν i).shiftEAt extra.length 0) := by
  have hh := h.store hA.toValueAssumptions hw (StoreTy.preserves_hide _)
  apply hh.shiftEAt hA.toTypeAssumptions hw.hide
  · simpa only [List.nil_append,List.length_nil] using TypeParamRenaming.insert [] extra C
  · simp [Nat.add_comm]

theorem shifted_values_facts {Δ : Ctx} {Ξ Φ : List Pred} {ν : Nat → Val} (k : Nat)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (predBind (valEnv ν).values p)) :
    ∀ p∈Φ,Entails [] .empty (Δ.shiftE k).sortTable ((Δ.shiftE k).facts++Ξ)
      (predBind (valEnv (fun i => (ν i).shiftEAt k 0)).values p) := by
  intro p hp
  have hh := (TypeCtxMap.shiftEAt Δ k 0).entails (hf p hp)
  simpa only [Ctx.shiftE, valEnv,Val.toTerm_shiftEAt] using hh

private theorem SubstOk.fixedParameters {P B Ψ Q C Γ Φ Δ Ξ R0 ν nt n ps}
    (hw : BinderTypes.LocalWF nt n ps)
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 (upSubst n ν))
    (hA : Builtins.ValueAssumptions P B) (hs : Ψ.WF) :
    SubstOk P B Ψ Q C (Γ.extendMany ps) (liftMany ps.length Φ)
      (Δ.extendMany ps) (liftMany ps.length Ξ) (R0.map (Ty.shiftV ps.length 0))
      (upSubst ps.length (upSubst n ν)) := by
  induction ps generalizing Γ Δ Φ Ξ R0 n with
  | nil => simpa only [Ctx.extendMany, List.length_nil, liftMany_eq, List.map_id, show Pred.shiftV 0 0 = _root_.id from funext (fun p : Pred => p.shiftV_zero 0), upSubst_zero, Ty.shiftV_zero, Option.map_id, id_eq, show Ty.shiftV 0 0 = id from funext (fun a => a.shiftV_zero 0)] using h
  | cons x xs ih =>
    have hx := h.extendNorm hA hs x x (Ty.subst_up_fixed hw.1 ν).symm
      (by intro b t e he; exact ⟨b,t,e,he⟩)
    have he : upSubst 1 (upSubst n ν) = upSubst (n+1) ν := by rw [upSubst_add]
    rw [he] at hx
    have hh := ih hw.2 hx
    simpa only [Ctx.extendMany, List.length_cons, ←liftMany_one, liftMany_add,
      upSubst_add, Option.map_map, Function.comp_def, Ty.shiftV_add, Nat.add_assoc, Nat.add_comm 1] using hh

private theorem Transport.up_norm {θ Γ Φ Δ Ξ} (h : Transport θ Γ Φ Δ Ξ)
    (x y : Ty) (hy : y.norm = x.bind θ) :
    Transport θ.up (Γ.extend x) (Φ.map Pred.lift) (Δ.extend y) (Ξ.map Pred.lift) := by
  apply h.extend x y
  · intro sort hs
    apply (Ty.hasSort_norm _ _).mp
    rw [hy]; exact Ty.hasSort_bind hs θ
  · intro ho
    apply (Ty.ordinary_norm _).mp
    rw [hy]; exact Ty.ordinary_bind ho θ h.typeImages
  · intro p hp
    have hh := Ty.assume_bind x θ h.typeImages p hp
    rwa [←hy, Ty.assume_norm] at hh

private theorem Transport.fixedParameters {Γ Φ Δ Ξ ν nt n ps}
    (hw : BinderTypes.LocalWF nt n ps)
    (h : Transport (valEnv (upSubst n ν)) Γ Φ Δ Ξ) :
    Transport (valEnv (upSubst ps.length (upSubst n ν)))
      (Γ.extendMany ps) (liftMany ps.length Φ) (Δ.extendMany ps) (liftMany ps.length Ξ) := by
  induction ps generalizing Γ Δ Φ Ξ n with
  | nil => simpa only [Ctx.extendMany, List.length_nil, liftMany_eq, List.map_id, show Pred.shiftV 0 0 = _root_.id from funext (fun p : Pred => p.shiftV_zero 0), upSubst_zero, id_eq, show (fun p => Pred.shiftV 0 0 p) = _root_.id from funext (fun p : Pred => p.shiftV_zero 0)] using h
  | cons x xs ih =>
    have hx := h.up_norm x x (Ty.subst_up_fixed hw.1 ν).symm
    rw [←valEnv_upSubst_one, upSubst_add] at hx
    have hh := ih hw.2 hx
    simpa only [Ctx.extendMany, List.length_cons, ←liftMany_one, liftMany_add, upSubst_add,
      Nat.add_assoc, Nat.add_comm 1] using hh

theorem SubstOk.handler_clause {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (sg : OpSig) (hs : sg.WF) (t : Ty) (e : Eff) :
    SubstOk P B (hideBuilders Ψ) Q (sg.tparams++C) (sg.context Γ t e)
      (liftMany (sg.params.length+1) Φ) (sg.context Δ (substTyValues ν t) (substEffValues ν e))
      (liftMany (sg.params.length+1) Ξ)
      (R0.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length+1) 0))
      (upSubst (sg.params.length+1) (fun i => (ν i).shiftEAt sg.tparams.length 0)) := by
  let μ := fun i => (ν i).shiftEAt sg.tparams.length 0
  have hp := SubstOk.fixedParameters (ν := μ) hs.1 (by
    simpa only [upSubst_zero] using h.poly hA hw sg.tparams) hA.toValueAssumptions hw.hide
  simp only [upSubst_zero] at hp
  have hh := hp.extendNorm hA.toValueAssumptions hw.hide (sg.continuation t e)
    (sg.continuation (substTyValues ν t) (substEffValues ν e))
    (OpSig.continuation_subst_values hs t e ν).symm
    (by intro b u f he; exact ⟨sg.ret,_,_,rfl⟩)
  simpa only [OpSig.context, ←liftMany_one, liftMany_add, upSubst_add,
    Option.map_map, Function.comp_def, Ty.shiftV_add, Nat.add_comm 1] using hh

theorem SubstOk.handler_conditions {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (sg : OpSig) (hs : sg.WF) (t : Ty) (e : Eff)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (predBind (valEnv ν).values p)) :
    ∀ p∈liftMany (sg.params.length+1) Φ,
      Entails [] .empty (sg.context Δ (substTyValues ν t) (substEffValues ν e)).sortTable ((sg.context Δ (substTyValues ν t) (substEffValues ν e)).facts++liftMany (sg.params.length+1) Ξ)
        (predBind (valEnv (upSubst (sg.params.length+1) (fun i => (ν i).shiftEAt sg.tparams.length 0))).values p) := by
  let μ := fun i => (ν i).shiftEAt sg.tparams.length 0
  have hp := Transport.fixedParameters (ν := μ) hs.1 (by
    simpa only [upSubst_zero] using
      (h.poly hA hw sg.tparams).transport (shifted_values_facts sg.tparams.length hf))
  simp only [upSubst_zero] at hp
  have hh := hp.up_norm (sg.continuation t e)
    (sg.continuation (substTyValues ν t) (substEffValues ν e))
    (OpSig.continuation_subst_values hs t e ν).symm
  intro p hm
  have hx := hh.facts p (List.mem_append_right _ hm)
  simpa only [OpSig.context, ←liftMany_one, liftMany_add, ←valEnv_upSubst_one, upSubst_add,
    Nat.add_comm 1] using hx

theorem SubstOk.handler_failure {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (E : Ty) :
    SubstOk P B (hideBuilders Ψ) Q (TypeCtx.valueParam::C) (failureContext Γ E) (liftMany 2 Φ)
      (failureContext Δ (substTyValues ν E)) (liftMany 2 Ξ)
      (R0.map (fun r => (shiftTypes 1 0 r).shiftV 2 0))
      (upSubst 2 (fun i => (ν i).shiftEAt 1 0)) := by
  have hh := (h.poly hA hw [TypeCtx.valueParam]).clauseValue hA.toValueAssumptions hw.hide [shiftTypes 1 0 E] none
  simpa only [failureContext,Ctx.extendOption,binderImages,Ctx.extendMany,List.singleton_append,Nat.reduceAdd,List.length_cons,List.length_nil,
    Nat.zero_add,Option.map_none,Option.map_map,Function.comp_def,substTyValues_shiftEAt] using hh

theorem SubstOk.failure_conditions {P B Ψ Q C Γ Φ Δ Ξ R0 ν}
    (h : SubstOk P B Ψ Q C Γ Φ Δ Ξ R0 ν) (hA : Builtins.SubstitutionAssumptions P B)
    (hw : Ψ.WF) (E : Ty)
    (hf : ∀ p∈Φ,Entails [] .empty Δ.sortTable (Δ.facts++Ξ) (predBind (valEnv ν).values p)) :
    ∀ p∈liftMany 2 Φ,Entails [] .empty (failureContext Δ (substTyValues ν E)).sortTable ((failureContext Δ (substTyValues ν E)).facts++liftMany 2 Ξ)
      (predBind (valEnv (upSubst 2 (fun i => (ν i).shiftEAt 1 0))).values p) := by
  have hh := ((h.poly hA hw [TypeCtx.valueParam]).transport (shifted_values_facts 1 hf)).clause_values [shiftTypes 1 0 E] none
  intro p hp
  have hx := hh.facts p (List.mem_append_right _ hp)
  simpa only [failureContext,Ctx.extendOption,binderImages,Ctx.extendMany,List.singleton_append,Nat.reduceAdd,List.length_cons,List.length_nil,
    Nat.zero_add,Option.map_none,substTyValues_shiftEAt] using hx

theorem LocalSubstOk.localExtend {Ψ L L' ν ρ} (h : LocalSubstOk Ψ L ν ρ L')
    (hw : Ψ.WF) (n : Nat) :
    LocalSubstOk Ψ (localExtend n L) (upSubst n ν) (upLocalSubst n ρ) (localExtend n L') := by
  induction n with
  | zero =>
    simpa only [Refinement.localExtend, upSubst_zero, upLocalSubst_zero] using h
  | succ n ih =>
    simpa only [Refinement.localExtend, Option.map_none, upSubst_add, upLocalSubst_add] using ih.extend hw none

/-- 同じ像が二つの異なるreturn契約で型付けば、継続場所の枝は使われていない。 -/
private theorem ImageOk.changeReturn {P B Ψ Q C Δ Ξ ν i a}
    (h : ImageOk P B Ψ Q C Δ Ξ none ν i a)
    (h1 : ImageOk P B Ψ Q C Δ Ξ (some (.base .unit)) ν i a) (R : Option Ty) :
    ImageOk P B Ψ Q C Δ Ξ R ν i a := by
  cases h with
  | ordinary ho hv => exact .ordinary ho hv
  | hidden hn hc => exact .hidden hn hc
  | contVar ha hv ht => exact .contVar ha hv ht
  | contLoc ha hb hc hl hs hr =>
    cases h1 with
    | ordinary ho hv => subst a; exact False.elim (ho _ _ _ rfl)
    | hidden hn hc => exact False.elim (hc _ _ _ ha)
    | contVar ha1 hv1 ht1 => rw [hl] at hv1; cases hv1
    | contLoc ha1 hb1 hc1 hl1 hs1 hr1 =>
      rw [hl] at hl1
      cases hl1
      rw [hs] at hs1
      cases hs1

def ReturnFreeImages (P : Program) (B : Builtins) (Ψ : StoreTy) (Q : NoFailCtx)
    (C : TypeCtx) (Γ Δ : Ctx) (Ξ : List Pred) (ν : Nat → Val) : Prop :=
  ∀ R, SubstOk P B Ψ Q C Γ [] Δ Ξ R ν

theorem ReturnFreeImages.up {P B Ψ Q C Γ Δ Ξ ν}
    (h : ReturnFreeImages P B Ψ Q C Γ Δ Ξ ν) (hA : Builtins.ValueAssumptions P B)
    (hw : Ψ.WF) (a : Ty) :
    ReturnFreeImages P B Ψ Q C (Γ.extend a) (Δ.extend (substTyValues ν a))
      (Ξ.map Pred.lift) (upSubst 1 ν) := by
  intro R i b hi
  have h0 := (h none).upValue hA hw a i b hi
  have h1 := (h (some (.base .unit))).upValue hA hw a i b hi
  exact ImageOk.changeReturn h0 (by simpa only [Option.map_some, Ty.shiftV] using h1) R

theorem SubstOk.add_conditions {P B store Q C Γ Φ Δ Ξ R ν} (added : List Pred)
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R ν)
    (hA : Builtins.ValueAssumptions P B) (hw : store.WF) :
    SubstOk P B store Q C Γ Φ Δ (added ++ Ξ) R ν := by
  intro i a hi
  exact (h i a hi).weaken_conditions hA hw
    (by intro p hp; exact .hyp (List.mem_append_right _ (List.mem_append_right _ hp)))

theorem TypedImages.raw_bool_annotation {P B store Q C Γ Δ Ξ ν p}
    (h : TypedImages P B store Q C Γ Δ Ξ ν)
    (ha : Ty.Annotation P C Γ (.refined (.base .boolean) p)) :
    Ty.Annotation P C Δ (.refined (.base .boolean) (predBind (upValues (valEnv ν).values) p)) := by
  have hs := Pred.sorted_bind ha.sorted.2 (valEnv ν).values (fun _ h => h) (fun h => h) h.values h.references
  exact ⟨⟨trivial,Pred.wf_of_sorted hs,by simp [Ty.NotContCore,Ty.core]⟩,⟨trivial,hs⟩,
    ⟨trivial,ha.declared.2.bind_values h.declaration⟩⟩

theorem SubstOk.raw_bool_annotation {P B store Q C Γ Φ Δ Ξ R ν p}
    (h : SubstOk P B store Q C Γ Φ Δ Ξ R ν)
    (ha : Ty.Annotation P C Γ (.refined (.base .boolean) p)) :
    Ty.Annotation P C Δ (.refined (.base .boolean) (predBind (upValues (valEnv ν).values) p)) :=
  h.images.raw_bool_annotation ha

end Benitoite.Release.Refinement
