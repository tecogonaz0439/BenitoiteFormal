import Benitoite.Release.Refinement.Surface.OpenSurfaceConstructorBind

/-! # 開いた構成子の脱糖の型保存: 値の相互の塊

脱糖した式が値になるときの型保存 `HasTypeQ.coreValue_core`・`HasTypesQ.coreValues_core` の相互の塊を置く。
-/

namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

set_option maxHeartbeats 1600000 in
mutual
  theorem HasTypeQ.coreValue_core {D B ks op Q Δ C Γ Φ R p e a ε}
      (h : HasTypeQ D B ks op Q Δ C Γ Φ R p e a ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {v : Val} (hv : e.fieldValueOf? = some v)
      (σr : Instance ks) :
      HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ (v.instR σr.val)
        (rangeTy σr.val a) := by
    match h with
    | .E_Local (i := i) (a := a) hi ho =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.var i).instR σr.val) = .var i := by
        cases σr.val <;> rfl
      rw [hL]
      exact .V_Var (rangeCtx_lookup hi σr.val) (rangeTy_ordinary ho σr.val)
    | .E_Literal (l := l) hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const l.toConst).instR σr.val) = .const l.toConst := by
        cases σr.val <;> rfl
      rw [hL, rangeTy_const]
      exact .V_Const hc
    | .E_NegInt (n := n) =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.integer n.negValue)).instR σr.val) =
          .const (Const.integer n.negValue) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.integer n.negValue)).instR σr.val)
        (rangeTy σr.val (Const.integer n.negValue).type)
      rw [hL, rangeTy_const]
      exact .V_Const trivial
    | .E_NegFloat (x := x) =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.float64 (-x).toBits)).instR σr.val) =
          .const (Const.float64 (-x).toBits) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.float64 (-x).toBits)).instR σr.val)
        (rangeTy σr.val (Const.float64 (-x).toBits).type)
      rw [hL, rangeTy_const]
      exact .V_Const trivial
    | .E_NegDecimal (n := n) (scale := scale) hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.decimal (-n) scale)).instR σr.val) =
          .const (Const.decimal (-n) scale) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.decimal (-n) scale)).instR σr.val)
        (rangeTy σr.val (Const.decimal (-n) scale).type)
      rw [hL, rangeTy_const]
      exact .V_Const hc
    | .E_NegInteger8 (n := n) hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.integer8 (-Int.ofNat n))).instR σr.val) =
          .const (Const.integer8 (-Int.ofNat n)) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.integer8 (-Int.ofNat n))).instR σr.val)
        (rangeTy σr.val (Const.integer8 (-Int.ofNat n)).type)
      rw [hL, rangeTy_const]
      exact .V_Const hc
    | .E_NegInteger16 (n := n) hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.integer16 (-Int.ofNat n))).instR σr.val) =
          .const (Const.integer16 (-Int.ofNat n)) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.integer16 (-Int.ofNat n))).instR σr.val)
        (rangeTy σr.val (Const.integer16 (-Int.ofNat n)).type)
      rw [hL, rangeTy_const]
      exact .V_Const hc
    | .E_NegInteger32 (n := n) hc =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.integer32 (-Int.ofNat n))).instR σr.val) =
          .const (Const.integer32 (-Int.ofNat n)) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.integer32 (-Int.ofNat n))).instR σr.val)
        (rangeTy σr.val (Const.integer32 (-Int.ofNat n)).type)
      rw [hL, rangeTy_const]
      exact .V_Const hc
    | .E_NegFloat32 (bits := bits) =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const (Const.float32 (bits ^^^ 0x80000000))).instR σr.val) =
          .const (Const.float32 (bits ^^^ 0x80000000)) := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const (Const.float32 (bits ^^^ 0x80000000))).instR σr.val)
        (rangeTy σr.val (Const.float32 (bits ^^^ 0x80000000)).type)
      rw [hL, rangeTy_const]
      exact .V_Const trivial
    | .E_Unit =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have hL : ((Val.const Const.unit).instR σr.val) = .const Const.unit := by
        cases σr.val <;> rfl
      show HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
        ((Val.const Const.unit).instR σr.val)
        (rangeTy σr.val Const.unit.type)
      rw [hL, rangeTy_const]
      exact .V_Const trivial
    | .E_NullCon (c := c) (cd := cd) (ts := ts) hc hn he hk ha =>
      simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
      subst hv
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      rw [rangeTy_data] at ha'
      rw [constructor_instR, List.map_nil, rangeTy_data]
      refine .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
        (range_types_kinded (hk.sameTypes hR.types) σr.val) (by simp [he]) ?_ ha'
      simpa only [he, List.map_nil] using (HasTypeVsQ.nil (P := P) (B := B)
        (Ψ := StoreTy.empty) (Q := Q) (C := C) (Γ := rangeCtx σr.val Γ) (Φ := Φ))
    | .E_Paren he =>
      exact HasTypeQ.coreValue_core he hR hA (by simpa only [Expr.fieldValueOf?] using hv) σr
    | .E_Refine (a := a) (q := q) (t := t) (s := s) he hvE htterm hs hp hw hent ha hpd =>
      have hveq : v = _ := Option.some.inj (hv.symm.trans (Expr.fieldValueOf_of_valueOf hvE))
      subst hveq
      have hih := HasTypeQ.coreValue_core he hR hA hv σr
      have hra : Ty.AnnotationR D.core ks C Γ (.refined a q) :=
        ⟨⟨ha.wf, hw, Ty.notContCore_of_wf_ordinary ha.wf hs.ordinary⟩,
          ⟨ha.sorted, hp⟩, ⟨ha.declared, hpd⟩⟩
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      have hra' := annotation (B := B) (annotation_sameTypes hra hR.types) σr
      exact .V_Sub₀ (.V_Refine₀ hih (rangeTy_hasSort hs σr.val)
        ((toTerm_instR _ σr.val).trans htterm) (rangeCtx_pred_sorted hp σr.val)
        (by simpa only [rangeCtx_length] using hw)
        (by simpa only [rangeCtx_facts, Ctx.sortTable_rangeCtx] using hent)
        ha'.declared (rangeCtx_pred_declared (B := B) (hpd.sameTypes hR.types) σr.val))
        (.convert (rangeTy_refined σr.val a q)) hra'.wf hra'.sorted hra'.declared
    | .E_Sub he hle _ hb =>
      have hb' := annotation (B := B) (annotation_sameTypes hb hR.types) σr
      exact .V_Sub₀ (HasTypeQ.coreValue_core he hR hA hv σr)
        ((OpenBody.Le.source (ks := ks) (hle.sameTypes hR.types)).at σr)
        hb'.wf hb'.sorted hb'.declared
    | .E_ConCall (c := c) (cd := cd) (ts := ts) (as := as) (args := args)
        hc hn hk hw hclosed ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues_core hargs hR hA hvs σr
      have hklen : (vs.map (Val.instR σr.val)).length = (as.map (rangeTy σr.val)).length :=
        hcore.length
      have hklen' : vs.length = as.length := by
        simpa only [List.length_map] using hklen
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
          (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
          (vs.map (Val.instR σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some v →
          ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val) = v := by
        intro i a v hi ha hv'
        rw [List.length_map] at hi ha hv'
        rw [List.getElem?_map] at ha hv'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv'
        have h1 : vs.reverse[i]? = some v0 := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv0
        simp [h1]
      have hσge : ∀ i, ((vs.reverse[i + (as.map (rangeTy σr.val)).length]?.getD
          (.var (i + (as.map (rangeTy σr.val)).length - as.length))).instR σr.val) = .var i := by
        intro i
        rw [List.length_map]
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσge2 : ∀ i, ((vs.reverse[i + as.length]?.getD
          (.var (i + as.length - as.length))).instR σr.val) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσbound_pre : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v →
          (vs.reverse[i]?.getD (.var (i - as.length))) = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv'
        simp [h1]
      have hvs' := valsTys_bind_core_instR hR hA hcore hklen hσbound hσge (fun i => rfl) hvals
        (fun w hw => Or.inl (mem_boundVars hw))
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => substTyValues
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              (rangeTy σr.val f)) =
          cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) []) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        rw [Function.comp_apply, rangeTy_subst_closed σr.val a (hclosed a ha), shiftTs_rangeTy]
        exact substTyValues_fieldType (hw a ha) (ts.map (rangeTy σr.val)) hσge2
      have hmap : ((boundVars as.length).map
            (fun w => w.subst (fun i => vs.reverse[i]?.getD (.var (i - as.length))) LocalRef.bound)).map
            (Val.instR σr.val) =
          vs.map (Val.instR σr.val) := by
        rw [boundVars_map_subst hklen' hσbound_pre]
      have hvs'' : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (vs.map (Val.instR σr.val)) (cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) [])) :=
        hfields ▸ hmap ▸ hvs'
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      rw [rangeTy_data] at ha'
      rw [constructor_instR, rangeTy_data]
      exact .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
        (range_types_kinded (hk.sameTypes hR.types) σr.val) hw hvs'' ha'
    | .E_Record (c := c) (cd := cd) (ts := ts) (as := as) (args := args) (positions := positions)
        hc hn hk hw hclosed ha hargs hvals _ =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues_core hargs hR hA hvs σr
      have hklen : (vs.map (Val.instR σr.val)).length = (as.map (rangeTy σr.val)).length :=
        hcore.length
      have hklen' : vs.length = as.length := by
        simpa only [List.length_map] using hklen
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
          (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
          (vs.map (Val.instR σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some v →
          ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val) = v := by
        intro i a v hi ha hv'
        rw [List.length_map] at hi ha hv'
        rw [List.getElem?_map] at ha hv'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv'
        have h1 : vs.reverse[i]? = some v0 := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv0
        simp [h1]
      have hσge : ∀ i, ((vs.reverse[i + (as.map (rangeTy σr.val)).length]?.getD
          (.var (i + (as.map (rangeTy σr.val)).length - as.length))).instR σr.val) = .var i := by
        intro i
        rw [List.length_map]
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσge2 : ∀ i, ((vs.reverse[i + as.length]?.getD
          (.var (i + as.length - as.length))).instR σr.val) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσbound_pre : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v →
          (vs.reverse[i]?.getD (.var (i - as.length))) = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv'
        simp [h1]
      have hvs' := valsTys_bind_core_instR hR hA hcore hklen hσbound hσge (fun i => rfl) hvals
        (fun w hw => (mem_recordFields hw).elim
          (fun hw' => Or.inl (mem_boundVars hw')) (fun hw' => Or.inr ⟨.unit, hw'⟩))
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => substTyValues
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              (rangeTy σr.val f)) =
          cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) []) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        rw [Function.comp_apply, rangeTy_subst_closed σr.val a (hclosed a ha), shiftTs_rangeTy]
        exact substTyValues_fieldType (hw a ha) (ts.map (rangeTy σr.val)) hσge2
      have hmapR : ((recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map
            (fun w => w.subst (fun i => vs.reverse[i]?.getD (.var (i - as.length))) LocalRef.bound)).map
            (Val.instR σr.val) =
          (recordFields positions.length positions vs (.const .unit)).map (Val.instR σr.val) := by
        rw [recordFields_map_subst, boundVars_map_subst hklen' hσbound_pre]
      have hvs'' : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          ((recordFields positions.length positions vs (.const .unit)).map (Val.instR σr.val))
          (cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) [])) :=
        hfields ▸ hmapR ▸ hvs'
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      rw [rangeTy_data] at ha'
      rw [constructor_instR, rangeTy_data]
      exact .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
        (range_types_kinded (hk.sameTypes hR.types) σr.val) hw hvs'' ha'
    | .E_RecordRefined (c := c) (cd := cd) (rd := rd) (ts := ts) (as := as) (args := args)
        (positions := positions) hrec hc hn hk hw hclosed ha hargs hvals hent _ =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues_core hargs hR hA hvs σr
      have hklen : (vs.map (Val.instR σr.val)).length = (as.map (rangeTy σr.val)).length :=
        hcore.length
      have hklen' : vs.length = as.length := by
        simpa only [List.length_map] using hklen
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
          (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
          (vs.map (Val.instR σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some v →
          ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val) = v := by
        intro i a v hi ha hv'
        rw [List.length_map] at hi ha hv'
        rw [List.getElem?_map] at ha hv'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv'
        have h1 : vs.reverse[i]? = some v0 := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv0
        simp [h1]
      have hσge : ∀ i, ((vs.reverse[i + (as.map (rangeTy σr.val)).length]?.getD
          (.var (i + (as.map (rangeTy σr.val)).length - as.length))).instR σr.val) = .var i := by
        intro i
        rw [List.length_map]
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσge2 : ∀ i, ((vs.reverse[i + as.length]?.getD
          (.var (i + as.length - as.length))).instR σr.val) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσbound_pre : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v →
          (vs.reverse[i]?.getD (.var (i - as.length))) = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv'
        simp [h1]
      have hvs' := valsTys_bind_core_instR hR hA hcore hklen hσbound hσge (fun i => rfl) hvals
        (fun w hw => (mem_recordFields hw).elim
          (fun hw' => Or.inl (mem_boundVars hw')) (fun hw' => Or.inr ⟨.unit, hw'⟩))
      have hfields : (cd.args.map (Ty.subst (shiftTs as.length ts) [])).map
            (fun f => substTyValues
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              (rangeTy σr.val f)) =
          cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) []) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        rw [Function.comp_apply, rangeTy_subst_closed σr.val a (hclosed a ha), shiftTs_rangeTy]
        exact substTyValues_fieldType (hw a ha) (ts.map (rangeTy σr.val)) hσge2
      have hmapR : ((recordFields positions.length positions (boundVars as.length)
            (.const .unit)).map
            (fun w => w.subst (fun i => vs.reverse[i]?.getD (.var (i - as.length))) LocalRef.bound)).map
            (Val.instR σr.val) =
          (recordFields positions.length positions vs (.const .unit)).map (Val.instR σr.val) := by
        rw [recordFields_map_subst, boundVars_map_subst hklen' hσbound_pre]
      have hvs'' : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          ((recordFields positions.length positions vs (.const .unit)).map (Val.instR σr.val))
          (cd.args.map (Ty.subst (ts.map (rangeTy σr.val)) [])) :=
        hfields ▸ hmapR ▸ hvs'
      have hdata : Ty.AnnotationR D.core ks C Γ (.data cd.data ts) :=
        ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
      have hdi := annotation (B := B) (annotation_sameTypes hdata hR.types) σr
      have hraw : Ty.Annotation P C (rangeCtx σr.val Γ)
          (.refined (rangeTy σr.val (.data cd.data ts)) (rd.refinement c)) := by
        refine ⟨⟨hdi.wf, ?_, ?_⟩, ⟨hdi.sorted, ?_⟩, ⟨hdi.declared, ?_⟩⟩
        · simpa only [rangeCtx_length] using ha.wf.2.1
        · rw [rangeTy_data]; intro b t e h; cases h
        · exact rangeCtx_pred_sorted ha.sorted.2 σr.val
        · exact rangeCtx_pred_declared (B := B) (ha.declared.2.sameTypes hR.types) σr.val
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      rw [rangeTy_data] at hdi
      have hcon : HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          ((Val.con c ts (recordFields positions.length positions vs (.const .unit))).instR σr.val)
          (rangeTy σr.val (.data cd.data ts)) := by
        rw [constructor_instR, rangeTy_data]
        exact .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
          (range_types_kinded (hk.sameTypes hR.types) σr.val) hw hvs'' hdi
      have ht := transport_bindValues hcore hklen hσbound hσge
      rw [List.length_map] at ht
      have hcon' := constructor_value_core (Q := Q) hc hn hk hw hclosed hdata hvals hR hA σr
      obtain ⟨u, hu, hus⟩ := hcon'.observation
        (a := rangeTy σr.val ((Ty.data cd.data ts).shiftV as.length 0)) (sort := .data)
        (by simp [Ty.HasSort, Ty.sort?, rangeTy_shiftV, rangeTy_data, Ty.shiftV])
      have hboundTerm : u = .dataValue c (Val.toTermSlots
          (recordFields positions.length positions (boundVars as.length) (.const .unit))) := by
        have h1 : (Val.con c (shiftTs as.length ts)
            (recordFields positions.length positions (boundVars as.length)
              (.const .unit))).toTerm? = some u := by
          rwa [toTerm_instR] at hu
        simpa [Val.toTerm?] using h1.symm
      subst hboundTerm
      rw [rangeCtx_bindParams] at hus
      have hsucc : termBind?
          (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
          (.dataValue c (Val.toTermSlots
            (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          some (termBind
            (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions (boundVars as.length) (.const .unit))))) := by
        obtain ⟨u2, hu2, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
        simp only [hu2, termBind, Option.getD_some]
      have hbm : (boundVars as.length).map
            (fun w => w.subst
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              LocalRef.bound) =
          vs.map (Val.instR σr.val) := by
        have h := boundVars_map_subst hklen hσbound
        rwa [List.length_map] at h
      have hterm : termBind
            (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            (.dataValue c (Val.toTermSlots
              (recordFields positions.length positions (boundVars as.length) (.const .unit)))) =
          .dataValue c (Val.toTermSlots
            ((recordFields positions.length positions vs (.const .unit)).map
              (Val.instR σr.val))) := by
        have hmapInstR : (recordFields positions.length positions vs (.const .unit)).map
              (Val.instR σr.val) =
            recordFields positions.length positions (vs.map (Val.instR σr.val)) (.const .unit) := by
          simp only [recordFields, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          cases hfa : fieldAt i positions vs with
          | none =>
            simp only [Function.comp_apply, hfa, ← fieldAt_map, Option.map_none, Option.getD_none]
            cases σr.val <;> rfl
          | some v =>
            simp only [Function.comp_apply, hfa, ← fieldAt_map, Option.map_some, Option.getD_some]
        rw [termBind_dataValue, ← Val.toTermSlots_subst, substList_eq_map,
          recordFields_map_subst, hbm, hmapInstR]
      have hent' : Entails [] .empty (rangeCtx σr.val Γ).sortTable ((rangeCtx σr.val Γ).facts ++ Φ)
          (predBind (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            ((liftRef as.length (rd.refinement c)).open
              (.dataValue c (Val.toTermSlots
                (recordFields positions.length positions (boundVars as.length) (.const .unit)))))) := by
        have hr : Entails [] .empty (bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).sortTable ((bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).facts ++
            liftMany as.length Φ)
            ((liftRef as.length (rd.refinement c)).open
              (.dataValue c (Val.toTermSlots
                (recordFields positions.length positions (boundVars as.length) (.const .unit))))) := by
          rwa [← rangeCtx_bindParams, rangeCtx_facts, Ctx.sortTable_rangeCtx]
        exact ht.entails hr
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open
            (predBind (upValues
              (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values)
              (liftRef as.length (rd.refinement c)))
            (.dataValue c (Val.toTermSlots
              ((recordFields positions.length positions vs (.const .unit)).map
                (Val.instR σr.val)))) =
          Pred.open (rd.refinement c)
            (.dataValue c (Val.toTermSlots
              ((recordFields positions.length positions vs (.const .unit)).map
                (Val.instR σr.val)))) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          have h1 : (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
              (i + as.length) = some (.var i) := by
            show ((vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length))).instR
              σr.val).toTerm? = some (.var i)
            rw [hσge2 i]
            rfl
          simp [h1, upValues, termBind, termBind?]
      rw [hpred] at hent'
      have hto : ((Val.con c ts
            (recordFields positions.length positions vs (.const .unit))).instR σr.val).toTerm? =
          some (.dataValue c (Val.toTermSlots
            ((recordFields positions.length positions vs (.const .unit)).map
              (Val.instR σr.val)))) := by
        rw [toTerm_instR]
        simp [Val.toTerm?, Val.toTermSlots, toTerm_instR]
      exact .V_Sub₀ (.V_Refine₀ (sort := .data) hcon (by rw [rangeTy_data]; rfl) hto
        hraw.sorted.2 hraw.wf.2.1 hent' hraw.declared.1 hraw.declared.2)
        (.convert (rangeTy_refined σr.val (.data cd.data ts) (rd.refinement c)))
        ha'.wf ha'.sorted ha'.declared
    | .E_List (a := aelem) (as := as) ha hargs hvals =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues_core hargs hR hA
        (Exprs.fieldValues_of_elementValues hvs) σr
      have hklen : (vs.map (Val.instR σr.val)).length = (as.map (rangeTy σr.val)).length :=
        hcore.length
      have hklen' : vs.length = as.length := by
        simpa only [List.length_map] using hklen
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
          (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
          (vs.map (Val.instR σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some v →
          ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val) = v := by
        intro i a v hi ha hv'
        rw [List.length_map] at hi ha hv'
        rw [List.getElem?_map] at ha hv'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv'
        have h1 : vs.reverse[i]? = some v0 := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv0
        simp [h1]
      have hσge : ∀ i, ((vs.reverse[i + (as.map (rangeTy σr.val)).length]?.getD
          (.var (i + (as.map (rangeTy σr.val)).length - as.length))).instR σr.val) = .var i := by
        intro i
        rw [List.length_map]
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσge2 : ∀ i, ((vs.reverse[i + as.length]?.getD
          (.var (i + as.length - as.length))).instR σr.val) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσbound_pre : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v →
          (vs.reverse[i]?.getD (.var (i - as.length))) = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv'
        simp [h1]
      have hvs' := valsTys_bind_core_instR hR hA hcore hklen hσbound hσge (fun i => rfl) hvals
        (fun w hw => Or.inl (mem_boundVars hw))
      have hmap : ((boundVars as.length).map
            (fun w => w.subst (fun i => vs.reverse[i]?.getD (.var (i - as.length))) LocalRef.bound)).map
            (Val.instR σr.val) =
          vs.map (Val.instR σr.val) := by
        rw [boundVars_map_subst hklen' hσbound_pre]
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => substTyValues
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              (rangeTy σr.val f)) =
          List.replicate as.length (rangeTy σr.val aelem).norm := by
        simp only [List.map_replicate]
        congr 1
        rw [rangeTy_shiftV]
        exact substTyValues_shiftV_of_ge hσge2
      have hvs'' : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (vs.map (Val.instR σr.val)) (List.replicate as.length (rangeTy σr.val aelem).norm) :=
        hfields ▸ hmap ▸ hvs'
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      have heach : HasTypeEachQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (vs.map (Val.instR σr.val)) (rangeTy σr.val aelem) :=
        HasTypeVsQ.each_of_replicate_norm hvs'' ha'.wf ha'.sorted ha'.declared
      have hlistTy : rangeTy σr.val (.list aelem) = .list (rangeTy σr.val aelem) := by
        cases hσr : σr.val <;> simp [hσr, rangeTy, Ty.instR, Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges, Ty.norm]
      rw [collection_list_instR, hlistTy]
      exact .V_List heach ha'.wf ha'.sorted ha'.declared
    | .E_ListRefined (a := aelem) (as := as) (q := q) ha hargs hvals hent =>
      simp only [Expr.fieldValueOf?, Option.map_eq_some_iff] at hv
      obtain ⟨vs, hvs, rfl⟩ := hv
      have hcore := HasTypesQ.coreValues_core hargs hR hA
        (Exprs.fieldValues_of_elementValues hvs) σr
      have hklen : (vs.map (Val.instR σr.val)).length = (as.map (rangeTy σr.val)).length :=
        hcore.length
      have hklen' : vs.length = as.length := by
        simpa only [List.length_map] using hklen
      have hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
          (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
          (vs.map (Val.instR σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some v →
          ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val) = v := by
        intro i a v hi ha hv'
        rw [List.length_map] at hi ha hv'
        rw [List.getElem?_map] at ha hv'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv'
        have h1 : vs.reverse[i]? = some v0 := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv0
        simp [h1]
      have hσge : ∀ i, ((vs.reverse[i + (as.map (rangeTy σr.val)).length]?.getD
          (.var (i + (as.map (rangeTy σr.val)).length - as.length))).instR σr.val) = .var i := by
        intro i
        rw [List.length_map]
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσge2 : ∀ i, ((vs.reverse[i + as.length]?.getD
          (.var (i + as.length - as.length))).instR σr.val) = .var i := by
        intro i
        have h1 : vs.reverse[i + as.length]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp only [List.length_reverse, hklen']; omega)
        simp only [h1, Option.getD_none, Nat.add_sub_cancel]
        cases hσr : σr.val <;> rfl
      have hσbound_pre : ∀ (i : Nat) (a : Ty) (v : Val), i < as.length →
          as[as.length - 1 - i]? = some a → vs[as.length - 1 - i]? = some v →
          (vs.reverse[i]?.getD (.var (i - as.length))) = v := by
        intro i a v hi ha hv'
        have h1 : vs.reverse[i]? = some v := by
          rw [List.getElem?_reverse (by omega : i < vs.length), hklen']
          exact hv'
        simp [h1]
      have hvs' := valsTys_bind_core_instR hR hA hcore hklen hσbound hσge (fun i => rfl) hvals
        (fun w hw => Or.inl (mem_boundVars hw))
      have hmap : ((boundVars as.length).map
            (fun w => w.subst (fun i => vs.reverse[i]?.getD (.var (i - as.length))) LocalRef.bound)).map
            (Val.instR σr.val) =
          vs.map (Val.instR σr.val) := by
        rw [boundVars_map_subst hklen' hσbound_pre]
      have hfields : (List.replicate as.length (aelem.shiftV as.length 0)).map
            (fun f => substTyValues
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              (rangeTy σr.val f)) =
          List.replicate as.length (rangeTy σr.val aelem).norm := by
        simp only [List.map_replicate]
        congr 1
        rw [rangeTy_shiftV]
        exact substTyValues_shiftV_of_ge hσge2
      have hvs'' : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (vs.map (Val.instR σr.val)) (List.replicate as.length (rangeTy σr.val aelem).norm) :=
        hfields ▸ hmap ▸ hvs'
      have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σr
      have hdata : Ty.AnnotationR D.core ks C Γ (.list aelem) :=
        ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
      have hd := annotation (B := B) (annotation_sameTypes hdata hR.types) σr
      have helem : Ty.AnnotationR D.core ks C Γ aelem :=
        ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
      have helem' := annotation (B := B) (annotation_sameTypes helem hR.types) σr
      have heach : HasTypeEachQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (vs.map (Val.instR σr.val)) (rangeTy σr.val aelem) :=
        HasTypeVsQ.each_of_replicate_norm hvs'' helem'.wf helem'.sorted helem'.declared
      have hlist : HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
          (.list (vs.map (Val.instR σr.val))) (rangeTy σr.val (.list aelem)) := by
        have hlistTy : rangeTy σr.val (.list aelem) = .list (rangeTy σr.val aelem) := by
          cases hσr : σr.val <;> simp [hσr, rangeTy, Ty.instR, Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges, Ty.norm]
        rw [hlistTy]
        exact .V_List heach helem'.wf helem'.sorted helem'.declared
      have ht := transport_bindValues hcore hklen hσbound hσge
      rw [List.length_map] at ht
      have heach'' := hvals.each (Q := Q) hR hA (FullShiftMap.outer Γ as).values σr
      rw [rangeCtx_bindParams] at heach''
      have hbm : (boundVars as.length).map (Val.instR σr.val) = boundVars as.length := by
        cases hσr : σr.val <;> simp [hσr, boundVars, Val.instR, Val.substR, Val.mapRangesN]
      rw [hbm, rangeTy_shiftV] at heach''
      have hae := helem'.under (as.map (rangeTy σr.val))
      rw [List.length_map] at hae
      have hlistTy : rangeTy σr.val (.list aelem) = .list (rangeTy σr.val aelem) := by
        cases hσr : σr.val <;> simp [hσr, rangeTy, Ty.instR, Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges, Ty.norm]
      have hlist' : HasTypeVQ P B StoreTy.empty Q C
          (bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))) (liftMany as.length Φ)
          (.list (boundVars as.length)) (rangeTy σr.val ((Ty.list aelem).shiftV as.length 0)) := by
        rw [rangeTy_shiftV, hlistTy]
        simp only [Ty.shiftV]
        exact .V_List heach'' hae.wf hae.sorted hae.declared
      have hlistTy : rangeTy σr.val (.list aelem) = .list (rangeTy σr.val aelem) := by
        cases hσr : σr.val <;> simp [hσr, rangeTy, Ty.instR, Ty.substRAt, Ty.mapRanges, Ty.rawMapRanges, Ty.norm]
      have hsort : (rangeTy σr.val ((Ty.list aelem).shiftV as.length 0)).HasSort .list := by
        show (rangeTy σr.val ((Ty.list aelem).shiftV as.length 0)).sort? = some .list
        rw [rangeTy_shiftV, hlistTy]
        simp [Ty.sort?, Ty.shiftV]
      obtain ⟨u, hu, hus⟩ := hlist'.observation
        (a := rangeTy σr.val ((Ty.list aelem).shiftV as.length 0)) (sort := .list) hsort
      have hboundTerm : u = .listValue (Val.toTermSlots (boundVars as.length)) := by
        simpa [Val.toTerm?] using hu.symm
      subst hboundTerm
      have hsucc : termBind?
          (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
          (.listValue (Val.toTermSlots (boundVars as.length))) =
          some (termBind
            (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            (.listValue (Val.toTermSlots (boundVars as.length)))) := by
        obtain ⟨u2, hu2, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
        simp only [hu2, termBind, Option.getD_some]
      have hbm2 : (boundVars as.length).map
            (fun w => w.subst
              (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))
              LocalRef.bound) =
          vs.map (Val.instR σr.val) := by
        have h := boundVars_map_subst hklen hσbound
        rwa [List.length_map] at h
      have hterm : termBind
            (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            (.listValue (Val.toTermSlots (boundVars as.length))) =
          .listValue (Val.toTermSlots (vs.map (Val.instR σr.val))) := by
        rw [termBind_listValue, ← Val.toTermSlots_subst, substList_eq_map, hbm2]
      have hent' : Entails [] .empty (rangeCtx σr.val Γ).sortTable ((rangeCtx σr.val Γ).facts ++ Φ)
          (predBind (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
            ((liftRef as.length q).open (.listValue (Val.toTermSlots (boundVars as.length))))) := by
        have hr : Entails [] .empty (bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).sortTable ((bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).facts ++
            liftMany as.length Φ)
            ((liftRef as.length q).open (.listValue (Val.toTermSlots (boundVars as.length)))) := by
          rwa [← rangeCtx_bindParams, rangeCtx_facts, Ctx.sortTable_rangeCtx]
        exact ht.entails hr
      rw [predBind_open_of_some _ _ _ _ hsucc, hterm] at hent'
      have hpred : Pred.open
            (predBind (upValues
              (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values)
              (liftRef as.length q))
            (.listValue (Val.toTermSlots (vs.map (Val.instR σr.val)))) =
          Pred.open q (.listValue (Val.toTermSlots (vs.map (Val.instR σr.val)))) := by
        simp only [Pred.open, liftRef, predBind_comp]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i =>
          rw [show i + 1 + as.length = (i + as.length) + 1 by omega]
          have h1 : (valEnv (fun i => ((vs.reverse[i]?.getD (.var (i - as.length))).instR σr.val))).values
              (i + as.length) = some (.var i) := by
            show ((vs.reverse[i + as.length]?.getD (.var (i + as.length - as.length))).instR
              σr.val).toTerm? = some (.var i)
            rw [hσge2 i]
            rfl
          simp [h1, upValues, termBind, termBind?]
      rw [hpred] at hent'
      have hto : ((Val.list (vs.map (Val.instR σr.val))).toTerm? =
          some (.listValue (Val.toTermSlots (vs.map (Val.instR σr.val))))) := by
        simp [Val.toTerm?, Val.toTermSlots]
      have hsortList : (rangeTy σr.val (.list aelem)).HasSort .list := by
        show (rangeTy σr.val (.list aelem)).sort? = some .list
        rw [hlistTy]
        simp [Ty.sort?]
      rw [collection_list_instR]
      exact .V_Sub₀ (.V_Refine₀ (sort := .list) hlist hsortList
        hto (rangeCtx_pred_sorted ha.sorted.2 σr.val)
        (by simpa only [rangeCtx_length] using ha.wf.2.1)
        hent' hd.declared
        (rangeCtx_pred_declared (B := B) (ha.declared.2.sameTypes hR.types) σr.val))
        (.convert (rangeTy_refined σr.val (.list aelem) q)) ha'.wf ha'.sorted ha'.declared
    | .E_DictValueDep (e := e0) hsig .. =>
      cases e0 <;> simp [dictValueSig, Expr.fieldValueOf?] at hsig hv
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
    | .E_ExternalName .. => cases hv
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

  theorem HasTypesQ.coreValues_core {D B ks op Q Δ C Γ Φ R es as ε}
      (h : HasTypesQ D B ks op Q Δ C Γ Φ R es as ε) (hR : D.Realizes P)
      (hA : Builtins.ValueAssumptions P B) {vs : List Val} (hv : es.fieldValues? = some vs)
      (σr : Instance ks) :
      HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ (vs.map (Val.instR σr.val))
        (as.map (rangeTy σr.val)) := by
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
          exact .cons (HasTypeQ.coreValue_core he hR hA hev σr)
            (HasTypesQ.coreValues_core hes hR hA hr σr)
  termination_by structural h
end

end
end Benitoite.Release.Refinement.Surface.OpenSurface
