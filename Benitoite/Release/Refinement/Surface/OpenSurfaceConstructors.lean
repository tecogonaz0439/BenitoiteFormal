import Benitoite.Release.Refinement.Surface.OpenSurfaceCollections
import Benitoite.Release.Refinement.Surface.OpenSurfaceBasicExpr

/-! # 開いた構成子とレコードの脱糖の型保存 -/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

theorem nullCon_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys) (he : cd.args = [])
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hR : D.Realizes P) (σ : Instance ks) :
    ExprCore P B op Q Δ C Γ Φ R p (.nullCon c ts) (.data cd.data ts) Eff.empty σ.val := by
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  rw [rangeTy_data] at ha'
  simp only [ExprCore, desugarExpr, comp_ret_instR, constructor_instR,
    rangeTy_data, List.map_nil, rangeEff_empty]
  refine .C_Return (.V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
    (range_types_kinded (hk.sameTypes hR.types) σ.val) (by simp [he]) ?_ ha')
  simpa only [he, List.map_nil] using (HasTypeVsQ.nil (P := P) (B := B)
    (Ψ := StoreTy.empty) (Q := Q) (C := C) (Γ := rangeCtx σ.val Γ) (Φ := Φ))

theorem shiftTs_rangeTy (rs : List RangeExpr) (n : Nat) (ts : List Ty) :
    (shiftTs n ts).map (rangeTy rs) = shiftTs n (ts.map (rangeTy rs)) := by
  simp only [shiftTs, List.map_map, Function.comp_def, rangeTy_shiftV]

theorem constructor_subst_ranges (rs : List RangeExpr) (ts args : List Ty) (n : Nat)
    (hc : ∀ a ∈ args, a.RangesScoped 0) :
    (args.map (Ty.subst (shiftTs n ts) [])).map (rangeTy rs) =
      args.map (Ty.subst (shiftTs n (ts.map (rangeTy rs))) []) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  rw [Function.comp_apply, rangeTy_subst_closed rs a (hc a ha), shiftTs_rangeTy]

theorem constructor_value_core {D : Declarations} {P B ks Q C Γ Φ c cd ts as vs}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) vs
      (cd.args.map (Ty.subst (shiftTs as.length ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks) :
    HasTypeVQ P B StoreTy.empty Q C (rangeCtx σ.val (bindParams Γ as)) (liftMany as.length Φ)
      ((Val.con c (shiftTs as.length ts) vs).instR σ.val)
      (rangeTy σ.val ((Ty.data cd.data ts).shiftV as.length 0)) := by
  have ha' := (annotation (B := B) (annotation_sameTypes ha hR.types) σ).under
    (as.map (rangeTy σ.val))
  rw [rangeTy_data] at ha'
  simp only [Ty.shiftV, shiftVTys_eq_map, List.length_map, List.map_map, Function.comp_def] at ha'
  have hvs := hvals.core (Q := Q) hR hA (FullShiftMap.outer Γ as).values σ
  rw [constructor_subst_ranges σ.val ts cd.args as.length hclosed] at hvs
  simp only [shiftTs, List.map_map, Function.comp_def] at hvs
  rw [constructor_instR, shiftTs_rangeTy]
  simp only [rangeTy_data, Ty.shiftV, shiftVTys_eq_map, shiftTs,
    List.map_map, Function.comp_def, rangeTy_shiftV]
  refine .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
    (by simpa only [List.map_map, Function.comp_def] using
      (range_types_kinded (hk.sameTypes hR.types) σ.val).shift as.length 0) hw hvs ?_
  simpa only [rangeCtx_bindParams] using ha'

theorem constructor_sequence_core {D : Declarations} {P B ks Q Δ C Γ Φ c cd ts ms as vs ε}
    {R : Option Ty}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) vs
      (cd.args.map (Ty.subst (shiftTs as.length ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) (ms.map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    HasTypeCQ P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      ((letChain 0 ms (.ret (.con c (shiftTs as.length ts) vs))).instR σ.val)
      (rangeTy σ.val (.data cd.data ts)) (rangeEff σ.val ε) (rangeLocal σ.val Δ) := by
  apply sequence_instR hA hms
  · rw [comp_ret_instR]
    exact .C_Eff (.C_Return (constructor_value_core hc hn hk hw hclosed ha hvals hR hA σ))
      (Eff.covers_empty _ _ _)
  · exact ha.declared.sameTypes hR.types

theorem argVal_bind_core_instR {D B ks C Γ Φ as vs} {σv σv' : Nat → Val} {σr : Instance ks} {W av}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ vs (as.map (rangeTy σr.val)))
    (hk : vs.length = (as.map (rangeTy σr.val)).length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
      (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
      vs[(as.map (rangeTy σr.val)).length - 1 - i]? = some v → σv' i = v)
    (hσge : ∀ i, σv' (i + (as.map (rangeTy σr.val)).length) = .var i)
    (hσv : ∀ i, σv' i = (σv i).instR σr.val)
    (hW : (∃ i, i < as.length ∧ W = .var i) ∨ (∃ c, W = .const c))
    (harg : ArgVal D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W av) :
    HasTypeVQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
      ((W.subst σv LocalRef.bound).instR σr.val) (substTyValues σv' (rangeTy σr.val av)) := by
  have ht := transport_bindValues hvs hk hσbound hσge
  rw [List.length_map] at ht
  have hti := typedImages_bindValues hvs hk hσbound hσge
  match harg with
  | .var (j := j) (a := a) hi ho =>
    have hlookup := rangeCtx_lookup hi σr.val
    rw [rangeCtx_bindParams] at hlookup
    have hvj : ((Val.var j).subst σv LocalRef.bound).instR σr.val = σv' j := by
      simp [Val.subst, hσv j]
    rw [hvj]
    exact hti j (rangeTy σr.val a) hlookup (rangeTy_ordinary ho σr.val)
  | .const (c := c) hc =>
    have hL : ((Val.const c).subst σv LocalRef.bound).instR σr.val = .const c := by
      cases σr.val <;> rfl
    rw [hL, substTyValues, rangeTy_const, Const.type_bind_values]
    exact .V_Const hc
  | .dict _ =>
    rename_i a0 d
    cases d <;> simp_all [DictEv.toVal, Val.rename] <;> omega
  | .con _ _ _ _ _ _ _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .list _ _ =>
    rcases hW with ⟨i, _, h⟩ | ⟨c, h⟩ <;> simp at h
  | .refine (v := W) (a := a) (q := q) (t := t) (s := s) hv htterm hs hp hw hent hd hpd =>
    have ih := argVal_bind_core_instR hR hA hvs hk hσbound hσge hσv hW hv
    have hdecl := declarationImages_of_typedImages hti
    obtain ⟨u, hu, hus⟩ := (hv.core (Q := Q) hR hA (FullShiftMap.outer Γ as).values σr).observation
      (rangeTy_hasSort hs σr.val)
    rw [toTerm_instR] at hu
    have hut : u = t := Option.some.inj (hu.symm.trans htterm)
    rw [hut, rangeCtx_bindParams] at hus
    have htout := typedImages_observation hti htterm hus LocalRef.bound
    have hto : ((W.subst σv LocalRef.bound).instR σr.val).toTerm? =
        some (termBind (valEnv σv').values t) := by
      rw [toTerm_instR, Val.toTerm_subst_optional, htterm, Option.bind_some]
      rw [Val.toTerm_subst_optional, htterm, Option.bind_some] at htout
      rw [← htout]
      congr 1
      funext i
      simp only [valEnv]
      rw [hσv i, toTerm_instR]
    have hsorted : Pred.Sorted (rangeCtx σr.val Γ) (some (substTyValues σv' (rangeTy σr.val a)))
        (predBind (upValues (valEnv σv').values) q) := by
      have hp' := rangeCtx_pred_sorted hp σr.val
      rw [rangeCtx_bindParams] at hp'
      exact Pred.sorted_bind hp' (valEnv σv').values
        (fun _ h => Ty.hasSort_bind h (valEnv σv'))
        (fun h => Ty.ordinary_bind h (valEnv σv') ht.typeImages) ht.values ht.references
    have hd' := rangeCtx_declared (B := B) (hd.sameTypes hR.types) σr.val
    rw [rangeCtx_bindParams] at hd'
    have hpd' := rangeCtx_pred_declared (B := B) (hpd.sameTypes hR.types) σr.val
    rw [rangeCtx_bindParams] at hpd'
    have htype : substTyValues σv' (rangeTy σr.val (.refined a q)) =
        (Ty.refined (substTyValues σv' (rangeTy σr.val a))
          (predBind (upValues (valEnv σv').values) q)).norm := by
      calc substTyValues σv' (rangeTy σr.val (.refined a q))
          = Ty.bind (valEnv σv') (rangeTy σr.val (.refined a q)) := rfl
        _ = Ty.bind (valEnv σv') ((rangeTy σr.val (.refined a q)).norm) := (Ty.bind_norm _ _).symm
        _ = Ty.bind (valEnv σv') ((Ty.refined (rangeTy σr.val a) q).norm) := by
            rw [rangeTy_refined]
        _ = Ty.bind (valEnv σv') (Ty.refined (rangeTy σr.val a) q) := Ty.bind_norm _ _
        _ = (Ty.refined (substTyValues σv' (rangeTy σr.val a))
            (predBind (upValues (valEnv σv').values) q)).norm := by
            simp [substTyValues, Ty.bind, Ty.rawBind, Ty.norm, Ty.norm_idem, Ty.refineNorm]
    rw [htype]
    apply HasTypeVQ.V_Normal
    refine .V_Refine ih (Ty.hasSort_bind (rangeTy_hasSort hs σr.val) (valEnv σv')) hto
      hsorted (Pred.wf_of_sorted hsorted) ?_ (hd'.bind_values hdecl) (hpd'.bind_values hdecl)
    have hent' : Entails [] .empty (bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).sortTable ((bindParams (rangeCtx σr.val Γ) (as.map (rangeTy σr.val))).facts ++
        liftMany as.length Φ) (q.open t) := by
      rwa [← rangeCtx_bindParams, rangeCtx_facts, Ctx.sortTable_rangeCtx]
    have hsucc : termBind? (valEnv σv').values t = some (termBind (valEnv σv').values t) := by
      obtain ⟨u2, hu2, _⟩ := Term.hasSort_bind hus _ ht.values ht.references
      simp only [hu2, termBind, Option.getD_some]
    rw [← predBind_open_of_some _ q t _ hsucc]
    exact ht.entails hent'
termination_by structural harg

theorem valsTys_bind_core_instR {D B ks C Γ Φ as vs fields W} {σv σv' : Nat → Val} {σr : Instance ks}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B)
    (hvs : HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ vs (as.map (rangeTy σr.val)))
    (hk : vs.length = (as.map (rangeTy σr.val)).length)
    (hσbound : ∀ (i : Nat) (a : Ty) (v : Val), i < (as.map (rangeTy σr.val)).length →
      (as.map (rangeTy σr.val))[(as.map (rangeTy σr.val)).length - 1 - i]? = some a →
      vs[(as.map (rangeTy σr.val)).length - 1 - i]? = some v → σv' i = v)
    (hσge : ∀ i, σv' (i + (as.map (rangeTy σr.val)).length) = .var i)
    (hσv : ∀ i, σv' i = (σv i).instR σr.val)
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) W fields)
    (hW : ∀ w ∈ W, (∃ i, i < as.length ∧ w = .var i) ∨ (∃ c, w = .const c)) :
    HasTypeVsQ P B StoreTy.empty Q C (rangeCtx σr.val Γ) Φ
      ((W.map (fun w => w.subst σv LocalRef.bound)).map (Val.instR σr.val))
      (fields.map (fun f => substTyValues σv' (rangeTy σr.val f))) := by
  have ht := transport_bindValues hvs hk hσbound hσge
  rw [List.length_map] at ht
  have hti := typedImages_bindValues hvs hk hσbound hσge
  have hdecl := declarationImages_of_typedImages hti
  revert hW
  induction hvals with
  | nil =>
    intro _
    exact .nil
  | cons ha hv hle hvs' ih =>
    rename_i w av f W' fields'
    intro hW
    have hhead := argVal_bind_core_instR hR hA hvs hk hσbound hσge hσv
      (hW w (by simp)) hv
    have hann := annotation (B := B) (annotation_sameTypes ha hR.types) σr
    rw [rangeCtx_bindParams] at hann
    have hle' := (OpenBody.Le.source (ks := ks) (hle.sameTypes hR.types)).at σr
    rw [rangeCtx_bindParams] at hle'
    have hle'' := Ty.LeQ.bind hle' (valEnv σv') ht
    have hwf : (substTyValues σv' (rangeTy σr.val f)).WF 0 C.length (rangeCtx σr.val Γ).length :=
      Ty.wf_bind_values hann.wf hann.sorted.references (valEnv σv').values ht.imageWF
    have hsorted : (substTyValues σv' (rangeTy σr.val f)).Sorted (rangeCtx σr.val Γ) :=
      Ty.sorted_bind_values hann.sorted (valEnv σv').values ht.values ht.references
    refine .cons (.V_Sub hhead hle'' hwf hsorted (hann.declared.bind_values hdecl)) ?_
    exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw))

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
      exact .V_Sub (.V_Refine hih (rangeTy_hasSort hs σr.val)
        ((toTerm_instR _ σr.val).trans htterm) (rangeCtx_pred_sorted hp σr.val)
        (by simpa only [rangeCtx_length] using hw)
        (by simpa only [rangeCtx_facts, Ctx.sortTable_rangeCtx] using hent)
        ha'.declared (rangeCtx_pred_declared (B := B) (hpd.sameTypes hR.types) σr.val))
        (.convert (rangeTy_refined σr.val a q)) hra'.wf hra'.sorted hra'.declared
    | .E_Sub he hle _ hb =>
      have hb' := annotation (B := B) (annotation_sameTypes hb hR.types) σr
      exact .V_Sub (HasTypeQ.coreValue_core he hR hA hv σr)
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
      exact .V_Sub (.V_Refine (sort := .data) hcon (by rw [rangeTy_data]; rfl) hto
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
      exact .V_Sub (.V_Refine (sort := .list) hlist hsortList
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

theorem conCall_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts args as ε}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hargs : HasTypesQ D B ks op Q Δ C Γ Φ R args as ε)
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
      (boundVars as.length) (cd.args.map (Ty.subst (shiftTs as.length ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.conCall c ts args) (.data cd.data ts) ε σ.val := by
  cases hfv : args.fieldValues? with
  | some vs =>
    have hvv : (Expr.conCall c ts args).valueOf? = some (.con c ts vs) := by
      simp [Expr.valueOf?, hfv]
    have hv := HasTypeQ.coreValue_core (p := p)
      (.E_ConCall hc hn hk hw hclosed ha hargs hvals) hR hA
      (Expr.fieldValueOf_of_valueOf hvv) σ
    simp only [ExprCore, desugar_valueOf hvv, comp_ret_instR]
    exact .C_Eff (.C_Return hv) (Eff.covers_empty _ _ _)
  | none =>
    have hl : (desugarExprs op args).length = as.length := by
      simpa only [List.length_map] using hms.length
    have hal : args.length = as.length := (desugarExprs_length op args).symm.trans hl
    simp only [ExprCore, desugarExpr, hfv, sequence, hl, hal]
    exact constructor_sequence_core hc hn hk hw hclosed ha hvals hR hA σ hms

theorem record_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts positions args as ε}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hargs : HasTypesQ D B ks op Q Δ C Γ Φ R args as ε)
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
      (recordFields positions.length positions (boundVars as.length) (.const .unit))
      (cd.args.map (Ty.subst (shiftTs as.length ts) [])))
    (hpos : RecordBuildPositionsOk cd.args.length positions as.length)
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.record c ts positions args) (.data cd.data ts) ε σ.val := by
  cases hfv : args.fieldValues? with
  | some vs =>
    have hvv : (Expr.record c ts positions args).valueOf? =
        some (.con c ts (recordFields positions.length positions vs (.const .unit))) := by
      simp [Expr.valueOf?, hfv]
    have hv := HasTypeQ.coreValue_core (p := p)
      (.E_Record hc hn hk hw hclosed ha hargs hvals hpos) hR hA
      (Expr.fieldValueOf_of_valueOf hvv) σ
    simp only [ExprCore, desugar_valueOf hvv, comp_ret_instR]
    exact .C_Eff (.C_Return hv) (Eff.covers_empty _ _ _)
  | none =>
    have hl : (desugarExprs op args).length = as.length := by
      simpa only [List.length_map] using hms.length
    have hal : args.length = as.length := (desugarExprs_length op args).symm.trans hl
    simp only [ExprCore, desugarExpr, hfv, sequence, hl, hal]
    exact constructor_sequence_core hc hn hk hw hclosed ha hvals hR hA σ hms

theorem conValue_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts names ps}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys) (hnm : NamesWF names ps)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.fn names ps (.data cd.data ts) Eff.empty))
    (hvals : ValsTys D B ks C Γ ps.length (bindParams (hideConts Γ) ps)
      (liftMany ps.length Φ) (boundVars ps.length) (cd.args.map (Ty.subst (shiftTs ps.length ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks) :
    ExprCore P B op Q Δ C Γ Φ R p (.conValue c ts names ps)
      (.fn names ps (.data cd.data ts) Eff.empty) Eff.empty σ.val := by
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  rw [rangeTy_fn, rangeTy_data, rangeEff_empty] at ha'
  have hd := (ShiftMap.hideOuter (rangeCtx σ.val Γ) (ps.map (rangeTy σ.val))).annotation ha'.fn_result
  simp only [List.length_map, Ty.shiftV, shiftVTys_eq_map, List.map_map, Function.comp_def] at hd
  have hvs := hvals.core (Q := Q) hR hA (ShiftMap.hideOuter Γ ps) σ
  rw [constructor_subst_ranges σ.val ts cd.args ps.length hclosed] at hvs
  simp only [rangeCtx_bindParams, rangeCtx_hideConts, shiftTs, List.map_map, Function.comp_def] at hvs
  have hm : (desugarExpr op p (.conValue c ts names ps)).instR σ.val =
      .ret (.lam names (ps.map (rangeTy σ.val))
        ((Comp.ret (.con c (shiftTs ps.length ts) (boundVars ps.length))).instR σ.val)) := by
    cases σ.val with
    | nil =>
      have hr : rangeTy [] = id := rfl
      simp only [desugarExpr, Comp.instR_nil, hr, List.map_id]
    | cons r rs => rfl
  simp only [ExprCore, hm, rangeTy_fn, rangeTy_data, rangeEff_empty]
  refine .C_Return (.V_Lam ⟨by simpa only [List.length_map] using hnm.1, hnm.2⟩
    ha'.wf ha'.sorted ?_ ha'.declared)
  rw [hideBuilders_empty, comp_ret_instR, constructor_instR, shiftTs_rangeTy]
  simp only [List.length_map, Ty.shiftV, shiftVTys_eq_map, shiftTs, List.map_map,
    Function.comp_def]
  exact .C_Return (.V_Con (hR.cons ▸ hc) (by simpa [List.length_map] using hn)
    (by simpa only [List.map_map, Function.comp_def] using
      (range_types_kinded (hk.sameTypes hR.types) σ.val).shift ps.length 0)
    hw hvs hd)

theorem recordRefined_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd rd ts positions args as ε}
    (hrec : D.records c = some rd)
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.refined (.data cd.data ts) (rd.refinement c)))
    (hargs : HasTypesQ D B ks op Q Δ C Γ Φ R args as ε)
    (hvals : ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
      (recordFields positions.length positions (boundVars as.length) (.const .unit))
      (cd.args.map (Ty.subst (shiftTs as.length ts) [])))
    (hent : Entails [] .empty (bindParams Γ as).sortTable ((bindParams Γ as).facts ++ liftMany as.length Φ)
      ((liftRef as.length (rd.refinement c)).open (.dataValue c
        (Val.toTermSlots (recordFields positions.length positions (boundVars as.length) (.const .unit))))))
    (hpos : RecordBuildPositionsOk cd.args.length positions as.length)
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.record c ts positions args)
      (.refined (.data cd.data ts) (rd.refinement c)) ε σ.val := by
  cases hfv : args.fieldValues? with
  | some vs =>
    have hvv : (Expr.record c ts positions args).valueOf? =
        some (.con c ts (recordFields positions.length positions vs (.const .unit))) := by
      simp [Expr.valueOf?, hfv]
    have hv := HasTypeQ.coreValue_core (p := p)
      (.E_RecordRefined hrec hc hn hk hw hclosed ha hargs hvals hent hpos) hR hA
      (Expr.fieldValueOf_of_valueOf hvv) σ
    simp only [ExprCore, desugar_valueOf hvv, comp_ret_instR]
    exact .C_Eff (.C_Return hv) (Eff.covers_empty _ _ _)
  | none =>
    have hl : (desugarExprs op args).length = as.length := by
      simpa only [List.length_map] using hms.length
    have hal : args.length = as.length := (desugarExprs_length op args).symm.trans hl
    have hdata : Ty.AnnotationR D.core ks C Γ (.data cd.data ts) :=
      ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
    have hdi := annotation (B := B) (annotation_sameTypes hdata hR.types) σ
    have hraw : Ty.Annotation P C (rangeCtx σ.val Γ)
        (.refined (rangeTy σ.val (.data cd.data ts)) (rd.refinement c)) := by
      refine ⟨⟨hdi.wf, ?_, ?_⟩, ⟨hdi.sorted, ?_⟩, ⟨hdi.declared, ?_⟩⟩
      · simpa only [rangeCtx_length] using ha.wf.2.1
      · rw [rangeTy_data]; intro b t e h; cases h
      · exact rangeCtx_pred_sorted ha.sorted.2 σ.val
      · exact rangeCtx_pred_declared (B := B) (ha.declared.2.sameTypes hR.types) σ.val
    have hraw' := hraw.under (as.map (rangeTy σ.val))
    have hout := (annotation (B := B) (annotation_sameTypes ha hR.types) σ).under
      (as.map (rangeTy σ.val))
    rw [List.length_map, shiftV_refined] at hraw'
    have heq := rangeCtx_bindParams σ.val Γ as
    rw [← heq] at hraw' hout
    simp only [List.length_map] at hout
    have hcon := constructor_value_core (Q := Q) hc hn hk hw hclosed hdata hvals hR hA σ
    rw [rangeTy_shiftV] at hcon
    have hproof : Entails [] .empty (rangeCtx σ.val (bindParams Γ as)).sortTable ((rangeCtx σ.val (bindParams Γ as)).facts ++ liftMany as.length Φ)
        ((liftRef as.length (rd.refinement c)).open (.dataValue c
          (Val.toTermSlots (recordFields positions.length positions (boundVars as.length) (.const .unit))))) := by
      simpa only [rangeCtx_facts, Ctx.sortTable_rangeCtx] using hent
    have hto := toTerm_instR
      (.con c (shiftTs as.length ts)
        (recordFields positions.length positions (boundVars as.length) (.const .unit))) σ.val
    have href := HasTypeVQ.V_Refine (sort := .data) hcon
      (by rw [rangeTy_data]; rfl) hto hraw'.sorted.2 hraw'.wf.2.1 hproof
      hraw'.declared.1 hraw'.declared.2
    simp only [ExprCore, desugarExpr, hfv, sequence, hl, hal]
    apply sequence_instR hA hms
    · rw [comp_ret_instR, rangeTy_shiftV]
      apply HasTypeCQ.C_Eff (ε := Eff.empty)
      · apply HasTypeCQ.C_Return
        apply HasTypeVQ.V_Sub href (.convert ?_) hout.wf hout.sorted hout.declared
        simpa only [← Ty.norm_shiftV, shiftV_refined] using
          congrArg (Ty.shiftV as.length 0) (rangeTy_refined σ.val (.data cd.data ts) (rd.refinement c))
      · exact Eff.covers_empty _ _ _
    · exact ha.declared.sameTypes hR.types

theorem constructor_at_core {D : Declarations} {P B ks Q C Γ0 k Γ Φ c cd ts vs}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (hvals : ValsTys D B ks C Γ0 k Γ Φ vs (cd.args.map (Ty.subst ts [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (hm : ShiftMap k 0 Γ0 Γ)
    (σ : Instance ks) (ha : Ty.Annotation P C (rangeCtx σ.val Γ) (rangeTy σ.val (.data cd.data ts))) :
    HasTypeVQ P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ
      ((Val.con c ts vs).instR σ.val) (rangeTy σ.val (.data cd.data ts)) := by
  have hvs := hvals.core (Q := Q) hR hA hm σ
  have hargs : (cd.args.map (Ty.subst ts [])).map (rangeTy σ.val) =
      cd.args.map (Ty.subst (ts.map (rangeTy σ.val)) []) := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => rangeTy_subst_closed σ.val a (hclosed a ha) ts)
  rw [hargs] at hvs
  rw [rangeTy_data] at ha
  rw [constructor_instR, rangeTy_data]
  exact .V_Con (hR.cons ▸ hc) (by simpa only [List.length_map] using hn)
    (range_types_kinded (hk.sameTypes hR.types) σ.val) hw hvs ha

private theorem constructor_alts_core {D : Declarations} {P alts a δ}
    (hR : D.Realizes P) (hp : PatternRangesClosed D.core) (h : AltsTy D.core alts a δ)
    (rs : List RangeExpr) : AltsTy P alts (rangeTy rs a) (δ.map (rangeTy rs)) := by
  cases rs with
  | nil =>
    change AltsTy P alts a (δ.map id)
    rw [List.map_id]
    exact h.sameTypes hR.types
  | cons r rs => exact (h.instR hp (r :: rs)).sameTypes hR.types

private theorem constructor_exhaustive_core {D : Declarations} {P a ps}
    (hR : D.Realizes P) (hp : PatternRangesClosed D.core) (h : Exhaustive D.core a ps)
    (rs : List RangeExpr) : Exhaustive P (rangeTy rs a) ps := by
  cases rs with
  | nil => exact h.sameTypes hR.types
  | cons r rs => exact (h.instR hp (r :: rs)).sameTypes hR.types

theorem recordUpdate_shape_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c ts n positions base args as δ b ε}
    {cd : ConDecl}
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hp : PatternRangesClosed D.core)
    (ha : Ty.AnnotationR D.core ks C Γ b)
    (hd : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hal : AltsTy D.core [⟨recordUpdatePattern c n positions,
      List.range (recordUpdatePattern c n positions).binders⟩]
      ((Ty.data cd.data ts).shiftV (as.length + 1) 0) δ)
    (hex : Exhaustive D.core (.data cd.data ts) [recordUpdatePattern c n positions])
    (he : ExprCore P B op Q Δ C Γ Φ R .other base (.data cd.data ts) ε σ.val)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε))
    (hbuild : HasTypeVQ P B StoreTy.empty Q C
      (rangeCtx σ.val (bindParams (bindParams Γ (.data cd.data ts :: as)) δ))
      (liftMany δ.length (liftMany (as.length + 1) Φ))
      ((Val.con c (shiftTs (as.length + 1 + δ.length) ts)
        (recordUpdateValues c n positions (boundVars as.length))).instR σ.val)
      (rangeTy σ.val (b.shiftV (as.length + 1 + δ.length) 0))) :
    ExprCore P B op Q Δ C Γ Φ R p (.recordUpdate c ts n positions base args) b ε σ.val := by
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  have hd' := annotation (B := B) (annotation_sameTypes hd hR.types) σ
  have hl : (desugarExprs op args).length = as.length := by
    simpa only [List.length_map] using hms.length
  have hlen : args.length = as.length := (desugarExprs_length op args).symm.trans hl
  have hbn : (recordUpdatePattern c n positions).binders = δ.length := hal.2.1.symm
  have hal' := constructor_alts_core hR hp hal σ.val
  rw [rangeTy_shiftV] at hal'
  have hx := (constructor_exhaustive_core hR hp hex σ.val).shiftV (as.length + 1) 0
  have hshape : (Comp.match (.var as.length)
      [mkArm (recordUpdatePattern c n positions)
        (.ret (.con c (shiftTs (as.length + 1 + δ.length) ts)
          (recordUpdateValues c n positions (boundVars as.length))))]).instR σ.val =
      .match (.var as.length) [mkArm (recordUpdatePattern c n positions)
        (.ret ((Val.con c (shiftTs (as.length + 1 + δ.length) ts)
          (recordUpdateValues c n positions (boundVars as.length))).instR σ.val))] := by
    cases σ.val <;> rfl
  simp only [ExprCore, desugarExpr, hlen, hbn, comp_let_instR, letChain_instR, hshape]
  refine .C_Let he ?_ ha'.declared
  have hchain := letChain_typed hA storeEmpty_wf _ [rangeTy σ.val (.data cd.data ts)]
    (as.map (rangeTy σ.val))
    (.match (.var as.length) [mkArm (recordUpdatePattern c n positions)
      (.ret ((Val.con c (shiftTs (as.length + 1 + δ.length) ts)
        (recordUpdateValues c n positions (boundVars as.length))).instR σ.val))])
    (rangeTy σ.val b) (rangeEff σ.val ε) hms ?_ ha'.declared
  · simpa only [List.length_cons, List.length_nil, Nat.zero_add, bindParams_single,
      liftMany_one] using hchain
  simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_comm 1, List.length_map]
  have hX := ha'.under (rangeTy σ.val (.data cd.data ts) :: as.map (rangeTy σ.val))
  have hX0 := hd'.under (rangeTy σ.val (.data cd.data ts) :: as.map (rangeTy σ.val))
  simp only [List.length_cons, List.length_map] at hX hX0
  refine .C_Match (obs := none) (.V_Var (by
    simpa only [List.length_map] using
      (bindParams_lookup_head (rangeCtx σ.val Γ) (rangeTy σ.val (.data cd.data ts)) (as.map (rangeTy σ.val))))
    (by rw [rangeTy_data]; intro b t e; simp [Ty.core, Ty.shiftV]))
    (fun _ h => by cases h) ?_ hX0.declared hx
  refine HasTypeArmsQ.plainEmpty hal' (by intro q hq; cases hq) ?_ (.nil hX)
  simp only [pathFacts, List.nil_append]
  refine .C_Eff (.C_Return ?_) (Eff.covers_empty _ _ _)
  simpa only [rangeCtx_bindParams, List.map_cons, List.length_map, rangeTy_shiftV,
    Ty.shiftV_add, Nat.add_assoc] using hbuild

theorem recordUpdate_annotation {D : Declarations} {P ks C Γ a b as δ} {B : Builtins}
    (ha : Ty.AnnotationR D.core ks C Γ a) (hR : D.Realizes P) (σ : Instance ks) :
    Ty.Annotation P C (rangeCtx σ.val (bindParams (bindParams Γ (b :: as)) δ))
      (rangeTy σ.val (a.shiftV (as.length + 1 + δ.length) 0)) := by
  have hy := ((annotation (B := B) (annotation_sameTypes ha hR.types) σ).under
    ((b :: as).map (rangeTy σ.val))).under (δ.map (rangeTy σ.val))
  simpa only [rangeCtx_bindParams, List.map_cons, List.length_map, List.length_cons,
    rangeTy_shiftV, Ty.shiftV_add] using hy

theorem recordUpdate_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts n positions base args as δ ε}
    (hp : PatternRangesClosed D.core) (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hal : AltsTy D.core [⟨recordUpdatePattern c n positions,
      List.range (recordUpdatePattern c n positions).binders⟩]
      ((Ty.data cd.data ts).shiftV (as.length + 1) 0) δ)
    (hvals : ValsTys D B ks C (bindParams (bindParams Γ (.data cd.data ts :: as)) δ) 0
      (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)
      (liftMany δ.length (liftMany (as.length + 1) Φ))
      (recordUpdateValues c n positions (boundVars as.length))
      (cd.args.map (Ty.subst (shiftTs (as.length + 1 + δ.length) ts) [])))
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0)
    (hex : Exhaustive D.core (.data cd.data ts) [recordUpdatePattern c n positions])
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (he : ExprCore P B op Q Δ C Γ Φ R .other base (.data cd.data ts) ε σ.val)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.recordUpdate c ts n positions base args)
      (.data cd.data ts) ε σ.val := by
  apply recordUpdate_shape_core hR hA σ hp ha ha hal hex he hms
  have han := recordUpdate_annotation (b := .data cd.data ts) (as := as) (δ := δ) (B := B) ha hR σ
  have hdat : (Ty.data cd.data ts).shiftV (as.length + 1 + δ.length) 0 =
      .data cd.data (shiftTs (as.length + 1 + δ.length) ts) := by
    simp only [Ty.shiftV, shiftVTys_eq_map, shiftTs]
  rw [hdat] at han ⊢
  exact constructor_at_core hc (by simpa only [shiftTs, List.length_map] using hn)
    (hk.shift (as.length + 1 + δ.length) 0) hw (hp c cd hc) hvals hR hA
    (ShiftMap.self _) σ han

theorem recordUpdateRefined_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p c cd ts n positions base args as δ q ε}
    (hp : PatternRangesClosed D.core) (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (ha : Ty.AnnotationR D.core ks C Γ (.refined (.data cd.data ts) q))
    (hal : AltsTy D.core [⟨recordUpdatePattern c n positions,
      List.range (recordUpdatePattern c n positions).binders⟩]
      ((Ty.data cd.data ts).shiftV (as.length + 1) 0) δ)
    (hvals : ValsTys D B ks C (bindParams (bindParams Γ (.data cd.data ts :: as)) δ) 0
      (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)
      (liftMany δ.length (liftMany (as.length + 1) Φ))
      (recordUpdateValues c n positions (boundVars as.length))
      (cd.args.map (Ty.subst (shiftTs (as.length + 1 + δ.length) ts) [])))
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0)
    (hex : Exhaustive D.core (.data cd.data ts) [recordUpdatePattern c n positions])
    (hent : Entails [] .empty (bindParams (bindParams Γ (.data cd.data ts :: as)) δ).sortTable ((bindParams (bindParams Γ (.data cd.data ts :: as)) δ).facts ++
      liftMany δ.length (liftMany (as.length + 1) Φ))
      ((liftRef (as.length + 1 + δ.length) q).open
        (.dataValue c (Val.toTermSlots (recordUpdateValues c n positions (boundVars as.length))))))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (he : ExprCore P B op Q Δ C Γ Φ R .other base (.data cd.data ts) ε σ.val)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.recordUpdate c ts n positions base args)
      (.refined (.data cd.data ts) q) ε σ.val := by
  have hdata : Ty.AnnotationR D.core ks C Γ (.data cd.data ts) :=
    ⟨ha.wf.1, ha.sorted.1, ha.declared.1⟩
  apply recordUpdate_shape_core hR hA σ hp ha hdata hal hex he hms
  have han := recordUpdate_annotation (b := .data cd.data ts) (as := as) (δ := δ) (B := B) hdata hR σ
  have hout := recordUpdate_annotation (b := .data cd.data ts) (as := as) (δ := δ) (B := B) ha hR σ
  have hdat : (Ty.data cd.data ts).shiftV (as.length + 1 + δ.length) 0 =
      .data cd.data (shiftTs (as.length + 1 + δ.length) ts) := by
    simp only [Ty.shiftV, shiftVTys_eq_map, shiftTs]
  rw [hdat] at han
  have hcon0 := constructor_at_core (Q := Q) hc
    (by simpa only [shiftTs, List.length_map] using hn)
    (hk.shift (as.length + 1 + δ.length) 0) hw (hp c cd hc) hvals hR hA (ShiftMap.self _) σ han
  have hcon : HasTypeVQ P B StoreTy.empty Q C
    (rangeCtx σ.val (bindParams (bindParams Γ (.data cd.data ts :: as)) δ))
    (liftMany δ.length (liftMany (as.length + 1) Φ))
    ((Val.con c (shiftTs (as.length + 1 + δ.length) ts)
      (recordUpdateValues c n positions (boundVars as.length))).instR σ.val)
    (rangeTy σ.val ((Ty.data cd.data ts).shiftV (as.length + 1 + δ.length) 0)) := by
    simpa only [Ty.shiftV, shiftVTys_eq_map, shiftTs] using hcon0
  rw [rangeTy_shiftV] at hcon
  have hdi := annotation (B := B) (annotation_sameTypes hdata hR.types) σ
  have hraw : Ty.Annotation P C (rangeCtx σ.val Γ)
      (.refined (rangeTy σ.val (.data cd.data ts)) q) := by
    refine ⟨⟨hdi.wf, ?_, ?_⟩, ⟨hdi.sorted, ?_⟩, ⟨hdi.declared, ?_⟩⟩
    · simpa only [rangeCtx_length] using ha.wf.2.1
    · rw [rangeTy_data]; intro b t e h; cases h
    · exact rangeCtx_pred_sorted ha.sorted.2 σ.val
    · exact rangeCtx_pred_declared (B := B) (ha.declared.2.sameTypes hR.types) σ.val
  have hrawY : Ty.Annotation P C
      (rangeCtx σ.val (bindParams (bindParams Γ (.data cd.data ts :: as)) δ))
      ((Ty.refined (rangeTy σ.val (.data cd.data ts)) q).shiftV (as.length + 1 + δ.length) 0) := by
    simpa only [rangeCtx_bindParams, List.map_cons, List.length_map, List.length_cons,
      Ty.shiftV_add] using
      ((hraw.under ((Ty.data cd.data ts :: as).map (rangeTy σ.val))).under (δ.map (rangeTy σ.val)))
  rw [shiftV_refined] at hrawY
  have hproof : Entails [] .empty (rangeCtx σ.val (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)).sortTable
      ((rangeCtx σ.val (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)).facts ++
        liftMany δ.length (liftMany (as.length + 1) Φ))
      ((liftRef (as.length + 1 + δ.length) q).open
        (.dataValue c (Val.toTermSlots (recordUpdateValues c n positions (boundVars as.length))))) := by
    simpa only [rangeCtx_facts, Ctx.sortTable_rangeCtx] using hent
  have hto := toTerm_instR
    (.con c (shiftTs (as.length + 1 + δ.length) ts)
      (recordUpdateValues c n positions (boundVars as.length))) σ.val
  have href := HasTypeVQ.V_Refine (sort := .data) hcon
    (by rw [rangeTy_data]; rfl) hto hrawY.sorted.2 hrawY.wf.2.1 hproof
    hrawY.declared.1 hrawY.declared.2
  rw [rangeTy_shiftV] at hout ⊢
  apply HasTypeVQ.V_Sub href (.convert ?_) hout.wf hout.sorted hout.declared
  simpa only [← Ty.norm_shiftV, shiftV_refined] using congrArg
    (Ty.shiftV (as.length + 1 + δ.length) 0) (rangeTy_refined σ.val (.data cd.data ts) q)

theorem pipeConCall_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p lhs c cd ts args tl as ε}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hvals : ValsTys D B ks C Γ (as.length + 1) (bindParams Γ (tl :: as))
      (liftMany (as.length + 1) Φ) (.var as.length :: boundVars as.length)
      (cd.args.map (Ty.subst (shiftTs (as.length + 1) ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (he : ExprCore P B op Q Δ C Γ Φ R .other lhs tl ε σ.val)
    (hms : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx σ.val Γ) Φ (R.map (rangeTy σ.val))
      (rangeLocal σ.val Δ) ((desugarExprs op args).map (Comp.instR σ.val))
      (as.map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    ExprCore P B op Q Δ C Γ Φ R p (.pipe lhs (.conCall c ts args)) (.data cd.data ts) ε σ.val := by
  have hl : (desugarExprs op args).length = as.length := by
    simpa only [List.length_map] using hms.length
  have hh := constructor_sequence_core (as := tl :: as)
    (ms := desugarExpr op .other lhs :: desugarExprs op args)
    hc hn hk hw hclosed ha hvals hR hA σ (.cons he hms)
  simp only [letChain] at hh
  rw [show (fun x : Nat => x + 0) = id from rfl, Comp.rename_identity] at hh
  simpa only [ExprCore, desugarExpr, hl, List.length_cons, Nat.zero_add] using hh

theorem pipeConValue_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p lhs c cd ts names ps tl ε}
    (hc : D.cons c = some cd) (hn : ts.length = cd.ntys)
    (hk : TypeArgsKinded D.core C ts (List.replicate cd.ntys .value))
    (hw : ∀ a ∈ cd.args, a.WF 0 cd.ntys 0) (hclosed : ∀ a ∈ cd.args, a.RangesScoped 0)
    (ha : Ty.AnnotationR D.core ks C Γ (.data cd.data ts))
    (hvals : ValsTys D B ks C Γ 1 (bindParams Γ [tl]) (liftMany 1 Φ) [.var 0]
      (cd.args.map (Ty.subst (shiftTs 1 ts) [])))
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (he : ExprCore P B op Q Δ C Γ Φ R .other lhs tl ε σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p (.pipe lhs (.conValue c ts names ps))
      (.data cd.data ts) ε σ.val := by
  have hh := constructor_sequence_core (as := [tl]) (ms := [desugarExpr op .other lhs])
    hc hn hk hw hclosed ha hvals hR hA σ (.cons he .nil)
  simp only [letChain] at hh
  rw [show (fun x : Nat => x + 0) = id from rfl, Comp.rename_identity] at hh
  simpa only [ExprCore, desugarExpr, List.length_cons, List.length_nil, Nat.zero_add] using hh

end
end Benitoite.Release.Refinement.Surface.OpenSurface
