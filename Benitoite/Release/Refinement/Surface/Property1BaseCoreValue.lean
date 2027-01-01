import Benitoite.Release.Refinement.Surface.Property1BaseBind

/-! # 性質1の共通の補題: 値の脱糖の相互の塊

脱糖した式が値になるときの型保存 `HasTypeQ.coreValue`・`HasTypesQ.coreValues` の相互の塊と、列と注釈の補題を置く。
-/

namespace Benitoite.Release.Refinement.Surface
variable {P : Refinement.Program} {B : Builtins} {Q : NoFailCtx} {C : TypeCtx}

set_option maxHeartbeats 1600000 in
mutual
  /-- 欄の位置の値の式は、核でその値の型を持つ。 -/
  theorem HasTypeQ.coreValue {D B op Q Δ C Γ Φ R p e a ε}
      (h : HasTypeQ D B op Q Δ C Γ Φ R p e a ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {v : Val} (hv : e.fieldValueOf? = some v) :
      HasTypeVQ P B StoreTy.empty Q C Γ Φ v a := by
    match h with
    | .E_Local hi ho =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Var hi ho
    | .E_Literal hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInt =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NegFloat =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NegDecimal hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger8 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger16 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegInteger32 hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const hc
    | .E_NegFloat32 =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_Unit =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      exact .V_Const trivial
    | .E_NullCon hc hn he hk ha =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      refine .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) (by simp [he]) ?_
        (ha.sameTypes hR.types)
      simpa only [he, List.map_nil] using
        (HasTypeVsQ.nil : HasTypeVsQ P B StoreTy.empty Q C Γ Φ [] [])
    | .E_Paren he =>
      exact HasTypeQ.coreValue he hR hA (by simpa only [Expr.fieldValueOf?] using hv)
    | .E_Refine (a := a) (p := p) (v := v0) he hvE ht hs hp hw hent ha hpd =>
      have hveq : v = v0 := Option.some.inj (hv.symm.trans (Expr.fieldValueOf_of_valueOf hvE))
      subst hveq
      exact .V_Refine₀ (HasTypeQ.coreValue he hR hA hv) hs ht hp hw hent
        ((ha.sameTypes hR.types).declared) (hpd.sameTypes hR.types)
    | .E_Sub he hle _ hb =>
      exact .V_Sub₀ (HasTypeQ.coreValue he hR hA hv) (hle.sameTypes hR.types)
        (hb.sameTypes hR.types).wf (hb.sameTypes hR.types).sorted
        (hb.sameTypes hR.types).declared
    | .E_ConCall (cd := cd) (ts := ts) (as := as) (args := args) hc hn hk hw ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      exact .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' (ha.sameTypes hR.types)
    | .E_Record (cd := cd) (ts := ts) (as := as) (args := args) (positions := positions) hc hn hk hw ha hargs hvals _ =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hmapR : (recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
          recordFields positions.length positions vs (.const .unit) := by
        rw [recordFields_map_subst, hmap]
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          rcases mem_recordFields hw with hw | rfl
          · obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
            exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr ⟨.unit, rfl⟩) hmapR
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      exact .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' (ha.sameTypes hR.types)
    | .E_RecordRefined (c := c) (cd := cd) (rd := rd) (ts := ts) (as := as) (args := args)
        (positions := positions) _ hc hn hk hw ha hargs hvals hent _ =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA hvs
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hmapR : (recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map (fun w => w.subst σ LocalRef.bound) =
          recordFields positions.length positions vs (.const .unit) := by
        rw [recordFields_map_subst, hmap]
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          rcases mem_recordFields hw with hw | rfl
          · obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
            exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr ⟨.unit, rfl⟩) hmapR
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => f.bind (valEnv σ)) = cd.args.map (Ty.subst ts []) := by
        simp only [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        exact substTyValues_fieldType (hw a ha) ts hσge
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have hcon : HasTypeVQ P B StoreTy.empty Q C Γ Φ
          (.con c ts (recordFields positions.length positions vs (.const .unit)))
          (.data cd.data ts) :=
        .V_Con (hR.cons ▸ hc) hn (hk.sameTypes hR.types) hw hvs' ⟨ha'.wf.1, ha'.sorted.1, ha'.declared.1⟩
      have ha'' := (FullShiftMap.outer Γ as).values.annotation ha'
      rw [shiftV_refined] at ha''
      have hcon' : HasTypeVQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
          (.con c (shiftTs as.length ts)
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))
          (Ty.data cd.data (shiftTs as.length ts)) :=
        .V_Con (hR.cons ▸ hc) (by simp [shiftTs, hn]) (hk.sameTypes hR.types |>.shift _ _) hw
          (hvals.core hR hA (ShiftMap.outer Γ as))
          ⟨by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.wf.1,
            by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.sorted.1,
            by simpa [Ty.shiftV, shiftVTys_eq_map, shiftTs] using ha''.declared.1⟩
      have hcon'v := hcon'.observation (a := Ty.data cd.data (shiftTs as.length ts)) (sort := .data)
        (by simp [Ty.HasSort, Ty.sort?])
      obtain ⟨u, hu, hus⟩ := hcon'v
      have hboundTerm : u = .dataValue c (Val.toTermSlots
          (recordFields positions.length positions (boundVars as.length) (.const .unit))) := by
        have h1 : (Val.con c (shiftTs as.length ts)
            (recordFields positions.length positions (boundVars as.length)
              (.const .unit))).toTerm? = some u := hu
        simpa [Val.toTerm?] using h1.symm
      subst hboundTerm
      have hsucc : termBind? (valEnv σ).values
          (.dataValue c (Val.toTermSlots
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          some (termBind (valEnv σ).values
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions (boundVars as.length) (.const .unit))))) := by
        obtain ⟨u2, hu2, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
        simp only [hu2, termBind, Option.getD_some]
      have hterm : termBind (valEnv σ).values
          (.dataValue c (Val.toTermSlots
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          .dataValue c (Val.toTermSlots
            (recordFields positions.length positions vs (.const .unit))) := by
        rw [termBind_dataValue, ← Val.toTermSlots_subst, substList_eq_map, hmapR]
      have hent' := ht.entails (store := StoreTy.empty) (Q := Q) hent
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open (predBind (upValues (valEnv σ).values)
            (liftRef as.length (rd.refinement c)))
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions vs (.const .unit)))) =
          Pred.open (rd.refinement c)
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions vs (.const .unit)))) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          simp [hσge, Val.toTerm?, termBind?, upValues, termBind, valEnv]
      rw [hpred] at hent'
      exact .V_RefineD (sort := .data) hcon (by simp [Ty.HasSort, Ty.sort?]) (by simp [Val.toTerm?])
        ha'.sorted.2 ha'.wf.2.1 hent' ha'.declared.1 ha'.declared.2
    | .E_List (a := aelem) (as := as) ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA (Exprs.fieldValues_of_elementValues hvs)
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => f.bind (valEnv σ)) = List.replicate as.length aelem.norm := by
        simp only [List.map_replicate]
        exact congrArg (List.replicate _) (substTyValues_shiftV_of_ge hσge)
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have heach : HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs aelem :=
        HasTypeVsQ.each_of_replicate_norm hvs' ha'.wf ha'.sorted ha'.declared
      exact .V_List heach ha'.wf ha'.sorted ha'.declared
    | .E_ListRefined (a := aelem) (as := as) (q := q) ha hargs hvals hent =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues hargs hR hA (Exprs.fieldValues_of_elementValues hvs)
      have hklen : vs.length = as.length := hcore.length
      let σ : Nat → Val := fun i => vs.reverse[i]?.getD (.var (i - as.length))
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v → σ i = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen]
          exact hv'
        show vs.reverse[i]?.getD (.var (i - as.length)) = v
        simp [h1]
      have hσge : ∀ i, σ (i + as.length) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen]; omega)
        show vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length)) = .var i
        simp [h1]
      have ht := transport_bindValues hcore hklen hσbound hσge
      have hti := typedImages_bindValues hcore hklen hσbound hσge
      have hmap : (boundVars as.length).map (fun w => w.subst σ LocalRef.bound) = vs :=
        boundVars_map_subst hklen hσbound
      have hvs' := valsTys_core_of_bind hR hA ht hti hσbound hσge hklen hcore hvals
        (fun w hw => by
          obtain ⟨i, hi, rfl⟩ := mem_boundVars hw
          exact Or.inl ⟨i, hi, rfl⟩) hmap
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => f.bind (valEnv σ)) = List.replicate as.length aelem.norm := by
        simp only [List.map_replicate]
        exact congrArg (List.replicate _) (substTyValues_shiftV_of_ge hσge)
      rw [hfields] at hvs'
      have ha' := ha.sameTypes hR.types
      have heach : HasTypeEachQ P B StoreTy.empty Q C Γ Φ vs aelem :=
        HasTypeVsQ.each_of_replicate_norm hvs' ha'.wf.1 ha'.sorted.1 ha'.declared.1
      have hlist : HasTypeVQ P B StoreTy.empty Q C Γ Φ (.list vs) (.list aelem) :=
        .V_List heach ha'.wf.1 ha'.sorted.1 ha'.declared.1
      have hlist' : HasTypeVQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
          (.list (boundVars as.length)) ((Ty.list aelem).shiftV as.length 0) := by
        have heach' : HasTypeEachQ P B StoreTy.empty Q C (bindParams Γ as) (liftMany as.length Φ)
            (boundVars as.length) (aelem.shiftV as.length 0) :=
          (hvals.each hR hA (ShiftMap.outer Γ as))
        have ha'' := (FullShiftMap.outer Γ as).values.annotation ha'
        rw [shiftV_refined] at ha''
        exact .V_List heach' ha''.wf.1 ha''.sorted.1 ha''.declared.1
      have hsucc : termBind? (valEnv σ).values
          (.listValue (Val.toTermSlots (boundVars as.length))) =
          some (termBind (valEnv σ).values (.listValue (Val.toTermSlots (boundVars as.length)))) := by
        obtain ⟨u2, hu2, hus2⟩ := hlist'.observation (sort := .list) (a := (Ty.list aelem).shiftV as.length 0)
          (by simp [Ty.HasSort, Ty.sort?, Ty.shiftV])
        have hboundTerm : u2 = .listValue (Val.toTermSlots (boundVars as.length)) := by
          simpa [Val.toTerm?] using hu2.symm
        subst hboundTerm
        obtain ⟨u3, hu3, _⟩ := Term.hasSort_bind hus2 _ ht.values ht.references
        simp only [hu3, termBind, Option.getD_some]
      have hterm : termBind (valEnv σ).values
          (.listValue (Val.toTermSlots (boundVars as.length))) =
          .listValue (Val.toTermSlots vs) := by
        rw [termBind_listValue, ← Val.toTermSlots_subst, substList_eq_map, hmap]
      have hent' := ht.entails (store := StoreTy.empty) (Q := Q) hent
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open (predBind (upValues (valEnv σ).values) (liftRef as.length q))
            (.listValue (Val.toTermSlots vs)) =
          Pred.open q (.listValue (Val.toTermSlots vs)) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          simp [hσge, Val.toTerm?, termBind?, upValues, termBind, valEnv]
      rw [hpred] at hent'
      exact .V_RefineD (sort := .list) hlist (by simp [Ty.HasSort, Ty.sort?]) (by simp [Val.toTerm?])
        ha'.sorted.2 ha'.wf.2.1 hent' ha'.declared.1 ha'.declared.2
    | .E_BuilderOp .. => cases hv
    | .E_Const .. => cases hv
    | .E_Fun .. => cases hv
    | .E_FunDicts .. => cases hv
    | .E_MethName .. => cases hv
    | .E_Prim .. => cases hv
    | .E_Raise .. => cases hv
    | .E_HandleFail .. => cases hv
    | .E_Op .. => cases hv
    | .E_OpDicts .. => cases hv
    | .E_DictValueDep (e := e0) hsig .. =>
      cases e0 <;> simp [dictValueSig, Expr.fieldValueOf?] at hsig hv
    | .E_ExternalName .. => exact absurd hv (by simp [Expr.fieldValueOf?])
    | .E_ConValue .. => cases hv
    | .E_Block .. => cases hv
    | .E_RecordUpdate .. => cases hv
    | .E_RecordUpdateRefined .. => cases hv
    | .E_CallDirect .. => cases hv
    | .E_CallDirectValues .. => cases hv
    | .E_PredicateCall .. => cases hv
    | .E_PredicateProject .. => cases hv
    | .E_CallExternal .. => cases hv
    | .E_CallExternalValues .. => cases hv
    | .E_Call .. => cases hv
    | .E_PipeConCall .. => cases hv
    | .E_PipeConValue .. => cases hv
    | .E_PipeCallDirect .. => cases hv
    | .E_PipeCall .. => cases hv
    | .E_PipeApplyDirect .. => cases hv
    | .E_PipeApply .. => cases hv
    | .E_PartialCallDirect .. => cases hv
    | .E_PartialCall .. => cases hv
    | .E_PartialCallDirectDep .. => cases hv
    | .E_PartialCallDep .. => cases hv
    | .E_PartialCon .. => cases hv
    | .E_Binary .. => cases hv
    | .E_Neg .. => cases hv
    | .E_Not .. => cases hv
    | .E_And .. => cases hv
    | .E_Or .. => cases hv
    | .E_ListSpread .. => cases hv
    | .E_Interpolation .. => cases hv
    | .E_Lam .. => cases hv
    | .E_If .. => cases hv
    | .E_ElseIf .. => cases hv
    | .E_IfOnly .. => cases hv
    | .E_IfOnlyFacts .. => cases hv
    | .E_Match .. => cases hv
    | .E_ReturnTail .. => cases hv
    | .E_ReturnOther .. => cases hv
    | .E_TryResult .. => cases hv
    | .E_TryOption .. => cases hv
    | .E_TryResultDie .. => cases hv
    | .E_TryResultDieMessage .. => cases hv
    | .E_TryOptionDie .. => cases hv
    | .E_TryOptionDieMessage .. => cases hv
    | .E_With .. => cases hv
    | .E_Lazy .. => cases hv
    | .E_Handle .. => cases hv
    | .E_Resume .. => cases hv
  termination_by structural h

  theorem HasTypesQ.coreValues {D B op Q Δ C Γ Φ R es as ε}
      (h : HasTypesQ D B op Q Δ C Γ Φ R es as ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {vs : List Val} (hv : es.fieldValues? = some vs) :
      HasTypeVsQ P B StoreTy.empty Q C Γ Φ vs as := by
    match h, hv with
    | .nil, hv =>
      simp only [Exprs.fieldValues?, Option.some.injEq] at hv
      subst hv
      exact .nil
    | .cons (e := e) (es := es) he hes, hv =>
      cases hev : e.fieldValueOf? with
      | none => simp [Exprs.fieldValues?, hev] at hv
      | some v =>
        cases hr : es.fieldValues? with
        | none => simp [Exprs.fieldValues?, hev, hr] at hv
        | some rest =>
          simp only [Exprs.fieldValues?, hev, hr, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at hv
          subst hv
          exact .cons (HasTypeQ.coreValue he hR hA hev) (HasTypesQ.coreValues hes hR hA hr)
  termination_by structural h
end

/-- 計算の列を全て束縛し、束縛した変数の文脈で本体を型付ける。 -/
theorem sequence_typed {Ψ Γ Φ R L ms as body b ε} (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF)
    (h : CompsTy P B Ψ Q C Γ Φ R L ms as ε)
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ as) (liftMany as.length Φ) (R.map (Ty.shiftV as.length 0)) body
      (b.shiftV as.length 0) (Eff.shiftV as.length 0 ε) (localExtend as.length L))
    (hd : Ty.Declared P C Γ b) :
    HasTypeCQ P B Ψ Q C Γ Φ R (letChain 0 ms body) b ε L := by
  have hh := letChain_typed hA hw ms [] as body b ε h (by simpa only [List.nil_append, List.length_nil,
    Nat.zero_add] using hb) hd
  have hR : R.map (Ty.shiftV 0 0) = R := by cases R <;> simp [Ty.shiftV_zero]
  have hl : liftMany 0 Φ = Φ := rfl
  simpa only [bindParams_nil, List.length_nil, hl, Ty.shiftV_zero, Eff.shiftV_zero, hR,
    Refinement.localExtend] using hh

theorem _root_.Benitoite.Release.Refinement.Ty.Annotation.fn_result {Γ ns ps r e}
    (h : Ty.Annotation P C Γ (.fn ns ps r e)) : Ty.Annotation P C Γ r :=
  ⟨h.wf.2.2.1, h.sorted.2.1, h.declared.2.1⟩

theorem ShiftMap.self (Γ : Ctx) : ShiftMap 0 0 Γ Γ :=
  ⟨by simp, fun i a hi _ => by simpa [shiftIndex, Ty.shiftV_zero] using hi⟩

/-- 束縛した変数の文脈で外側の文脈の型の注釈を読む。 -/
theorem _root_.Benitoite.Release.Refinement.Ty.Annotation.under {Γ a} (h : Ty.Annotation P C Γ a) (as : List Ty) :
    Ty.Annotation P C (bindParams Γ as) (a.shiftV as.length 0) :=
  (FullShiftMap.outer Γ as).values.annotation h

end Benitoite.Release.Refinement.Surface
