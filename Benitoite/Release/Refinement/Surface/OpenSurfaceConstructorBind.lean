import Benitoite.Release.Refinement.Surface.OpenSurfaceCollections
import Benitoite.Release.Refinement.Surface.OpenSurfaceBasicExpr

/-! # 開いた構成子の脱糖の型保存: 構成子の補題と実引数の束縛

構成子の値と列の補題、範囲の具体化を通す実引数の値の束縛（`argVal_bind_core_instR`・`valsTys_bind_core_instR`）を置く。
-/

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
    refine .V_Refine₀ ih (Ty.hasSort_bind (rangeTy_hasSort hs σr.val) (valEnv σv')) hto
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
    have hle'' := Ty.LeQ.bind hle' (valEnv σv') ht (B := .empty) (ScopeLe.empty _)
    have hwf : (substTyValues σv' (rangeTy σr.val f)).WF 0 C.length (rangeCtx σr.val Γ).length :=
      Ty.wf_bind_values hann.wf hann.sorted.references (valEnv σv').values ht.imageWF
    have hsorted : (substTyValues σv' (rangeTy σr.val f)).Sorted (rangeCtx σr.val Γ) :=
      Ty.sorted_bind_values hann.sorted (valEnv σv').values ht.values ht.references
    refine .cons (.V_Sub₀ hhead hle'' hwf hsorted (hann.declared.bind_values hdecl)) ?_
    exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw))

end
end Benitoite.Release.Refinement.Surface.OpenSurface
