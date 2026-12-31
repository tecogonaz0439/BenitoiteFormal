import Benitoite.Release.Refinement.Surface.OpenSurfaceNamedValues
import Benitoite.Release.Refinement.Surface.OpenSurfaceConstructors
import Benitoite.Release.Refinement.Surface.Property1Partial

/-! # 開いた部分適用の脱糖の型保存 -/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

abbrev FixedCore (P : Refinement.Program) (B : Builtins) (op : OpPrim) (Q : NoFailCtx)
    (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (args : HoleArgs)
    (as : List Ty) (ε : Eff) (rs : List RangeExpr) : Prop :=
  Surface.CompsTy P B StoreTy.empty Q C (rangeCtx rs Γ) Φ (R.map (rangeTy rs)) []
    ((fixedComps op args).map (Comp.instR rs)) (as.map (rangeTy rs)) (rangeEff rs ε)

theorem partial_fixed_length {P B op Q C Γ Φ R args as ε rs}
    (h : FixedCore P B op Q C Γ Φ R args as ε rs) : (fixedComps op args).length = as.length := by
  simpa only [List.length_map] using h.length

theorem partial_fixed_shift {P B Q C Γ Φ ε rs} {R : Option Ty} {ms : List Comp} {as ps : List Ty}
    (hA : Builtins.ValueAssumptions P B)
    (h : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx rs Γ) Φ (R.map (rangeTy rs)) []
      (ms.map (Comp.instR rs)) (as.map (rangeTy rs)) (rangeEff rs ε)) :
    Surface.CompsTy P B StoreTy.empty Q C (rangeCtx rs (bindParams Γ ps)) (liftMany ps.length Φ)
      ((R.map (Ty.shiftV ps.length 0)).map (rangeTy rs)) []
      ((ms.map (Comp.rename (· + ps.length))).map (Comp.instR rs))
      ((as.map (Ty.shiftV ps.length 0)).map (rangeTy rs)) (rangeEff rs (Eff.shiftV ps.length 0 ε)) := by
  have hh := h.shiftParams hA (ps.map (rangeTy rs))
  simpa only [rangeCtx_bindParams, List.length_map, rangeTy_shiftV, rangeEff_shiftV,
    List.map_map, Function.comp_def, Option.map_map, ← shiftIndex_add,
    OpenRangeRename.comp_instR_shift] using hh

theorem partial_fixed_shift_dependent {P B Q C Γ Φ ε rs} {R : Option Ty} {ms : List Comp} {as ps : List Ty}
    (hA : Builtins.ValueAssumptions P B)
    (h : Surface.CompsTy P B StoreTy.empty Q C (rangeCtx rs Γ) Φ (R.map (rangeTy rs)) []
      (ms.map (Comp.instR rs)) (as.map (rangeTy rs)) (rangeEff rs ε)) :
    Surface.CompsTy P B StoreTy.empty Q C (rangeCtx rs (Γ.extendMany ps)) (liftMany ps.length Φ)
      ((R.map (Ty.shiftV ps.length 0)).map (rangeTy rs)) []
      ((ms.map (Comp.rename (· + ps.length))).map (Comp.instR rs))
      ((as.map (Ty.shiftV ps.length 0)).map (rangeTy rs)) (rangeEff rs (Eff.shiftV ps.length 0 ε)) := by
  have hh := h.shiftDependentParams hA (ps.map (rangeTy rs))
  simpa only [rangeCtx_extendMany, List.length_map, rangeTy_shiftV, rangeEff_shiftV,
    List.map_map, Function.comp_def, Option.map_map, ← shiftIndex_add,
    OpenRangeRename.comp_instR_shift] using hh

theorem partialCallDirect_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p f names args r ε t ds as r' e'}
    (hholes : args.holeTypes ≠ [])
    (hh : CallHeadTy D B ks Q C Γ f t ds)
    (hn : NamesWF (args.holeNames names) args.holeTypes)
    (hp : paramsIndependent args.holeTypes 0 = true)
    (ha : Ty.AnnotationR D.core ks C Γ (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε))
    (hv : ValsTel D B ks C Γ (args.holeTypes.length + as.length)
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ))
      (ds.map (fun d => d.toVal.rename (· + (args.holeTypes.length + as.length))) ++
        recordFields args.positions.length args.positions (args.argVals as.length) (.const .unit))
      (Tel.shiftV (args.holeTypes.length + as.length) 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ)) r' (r.shiftV (args.holeTypes.length + as.length) 0))
    (hc : Eff.Covers
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ))
      (Eff.shiftV (args.holeTypes.length + as.length) 0 ε) e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hfx : FixedCore P B op Q C (hideConts Γ) Φ (some r) args as ε σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p
      (.partialCall f names args (r.shiftV args.holeTypes.length 0) (Eff.shiftV args.holeTypes.length 0 ε))
      (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) Eff.empty σ.val := by
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  rw [rangeTy_fn] at ha'
  obtain ⟨h, hd⟩ : ∃ h, directCallee f = some h := by cases hh <;> exact ⟨_, rfl⟩
  have hcs := partial_fixed_shift (ps := outerParams args.holeTypes 0) hA hfx
  simp only [outerParams_length] at hcs
  have hl := partial_fixed_length hfx
  have hm := ShiftMap.comp (ShiftMap.hideOuter Γ (outerParams args.holeTypes 0))
    (ShiftMap.outer (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
  simp only [List.length_map, outerParams_length] at hm
  have hrA := annotation_shift (annotation_fn_result ha) hm
  have hg := hh.glue_core
    (R := some ((r.shiftV args.holeTypes.length 0).shiftV as.length 0))
    (L := localExtend as.length []) hd hR hA hm hm hv hle hc hrA σ
  have hnil : rangeLocal σ.val [] = [] := by cases σ.val <;> rfl
  rw [rangeLocal_extend, hnil] at hg
  have hr0 := annotation_shift (annotation_fn_result ha) (ShiftMap.hideOuter Γ (outerParams args.holeTypes 0))
  simp only [outerParams_length] at hr0
  have hbody : HasTypeCQ P B StoreTy.empty Q C
      (rangeCtx σ.val (bindParams (hideConts Γ) (outerParams args.holeTypes 0)))
      (liftMany args.holeTypes.length Φ) (some (rangeTy σ.val (r.shiftV args.holeTypes.length 0)))
      ((callArgs args.holeTypes.length f (desugarExpr op .other f) args.positions
        (desugarHoleArgs op args.holeTypes.length args)).instR σ.val)
      (rangeTy σ.val (r.shiftV args.holeTypes.length 0))
      (rangeEff σ.val (Eff.shiftV args.holeTypes.length 0 ε)) [] := by
    simp only [callArgs, hd, sequenceArgs, argEvals_desugarHoleArgs,
      argValues_desugarHoleArgs, List.length_map, hl, Nat.zero_add]
    rw [← hnil] at hcs ⊢
    apply sequence_instR hA hcs
    · simpa only [List.length_map, Ty.shiftV_add, Eff.shiftV_add, Option.map_some, hnil] using hg
    · exact hr0.declared.sameTypes hR.types
  simp only [rangeCtx_bindParams, rangeCtx_hideConts, rangeTy_shiftV, rangeEff_shiftV] at hbody
  simp only [ExprCore, desugarExpr, hholes, ite_false, holeLam_shift _ _ _ _ _ hp, comp_ret_instR, lam_instR,
    rangeTy_fn, rangeEff_empty]
  refine .C_Return (.V_Lam ⟨by simpa only [List.length_map, outerParams_length] using hn.1, hn.2⟩
    ha'.wf ha'.sorted ?_ ha'.declared)
  rw [hideBuilders_empty]
  simpa only [List.length_map, outerParams_length] using hbody

theorem dependent_annotation {P ks C Γ t} {B : Builtins}
    (h : Ty.AnnotationR P ks C Γ (.dependentFn t)) (σ : Instance ks) :
    Ty.Annotation P C (rangeCtx σ.val Γ) (.dependentFn (rangeTel σ.val t)) := by
  cases t with
  | done r e =>
    have hh : Ty.AnnotationR P ks C Γ (.fn [] [] r e) :=
      ⟨⟨⟨rfl, by simp⟩, trivial, h.wf⟩, ⟨trivial, h.sorted⟩, ⟨trivial, h.declared⟩⟩
    have hx := annotation (B := B) hh σ
    rw [rangeTy_fn] at hx
    rw [rangeTel_done]
    exact ⟨hx.wf.2.2, hx.sorted.2, hx.declared.2⟩
  | param n a t =>
    have ha : Ty.AnnotationR P ks C Γ a := ⟨h.wf.1, h.sorted.1, h.declared.1⟩
    have ht : Ty.AnnotationR P ks C (Γ.extend a) (.dependentFn t) :=
      ⟨by simpa only [Ty.WF, Ctx.extend, List.length_cons, List.length_map] using h.wf.2, h.sorted.2, h.declared.2⟩
    have ha' := annotation (B := B) ha σ
    have ht' := dependent_annotation (B := B) ht σ
    rw [rangeCtx_extend] at ht'
    rw [rangeTel_param]
    exact ⟨⟨ha'.wf, by simpa only [Ty.WF, rangeCtx_length, Ctx.extend, List.length_cons, List.length_map] using ht'.wf⟩,
      ⟨ha'.sorted, ht'.sorted⟩, ⟨ha'.declared, ht'.declared⟩⟩

termination_by t

theorem rangeTel_signatureTel (rs : List RangeExpr) (ns : List String) (ps : List Ty)
    (r : Ty) (e : Eff) :
    rangeTel rs (signatureTel ns ps r e) = signatureTel ns (ps.map (rangeTy rs)) (rangeTy rs r) (rangeEff rs e) := by
  induction ns generalizing ps with
  | nil => simp only [signatureTel, rangeTel_done]
  | cons n ns ih =>
    cases ps with
    | nil => simp only [signatureTel, List.map_nil, rangeTel_done]
    | cons a ps => simp only [signatureTel, List.map_cons, rangeTel_param, ih]

theorem dependentLam_instR (rs : List RangeExpr) (t : Tel) (body : Comp) :
    (Val.dependentLam t body).instR rs = .dependentLam (rangeTel rs t) (body.instR rs) := by
  cases rs <;> rfl

theorem partialCallDirectDep_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p f names args ret eff εf t ds as r' e'}
    (hholes : args.holeTypes ≠ [])
    (hh : CallHeadTy D B ks Q C Γ f t ds)
    (hn : NamesWF (args.holeNames names) args.holeTypes)
    (hdep : lambdaIndependent args.holeTypes ret eff = false)
    (ha : Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)))
    (hret : Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany args.holeTypes) ret)
    (hcov : Eff.Covers ((hideConts Γ).extendMany args.holeTypes) (liftMany args.holeTypes.length Φ)
      eff (Eff.shiftV args.holeTypes.length 0 εf))
    (hv : ValsTel D B ks C Γ (args.holeTypes.length + as.length)
      (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ))
      (ds.map (fun d => d.toVal.rename (· + (args.holeTypes.length + as.length))) ++
        recordFields args.positions.length args.positions (args.argVals as.length) (.const .unit))
      (Tel.shiftV (args.holeTypes.length + as.length) 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty
      (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ)) r' (ret.shiftV as.length 0))
    (hc : Eff.Covers
      (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany as.length (liftMany args.holeTypes.length Φ))
      (Eff.shiftV as.length 0 eff) e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hfx : FixedCore P B op Q C (hideConts Γ) Φ none args as εf σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p
      (.partialCall f names args ret eff)
      (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) Eff.empty σ.val := by
  have ha' := dependent_annotation (B := B) (annotation_sameTypes ha hR.types) σ
  have hret' := annotation (B := B) (annotation_sameTypes hret hR.types) σ
  obtain ⟨h, hd⟩ : ∃ h, directCallee f = some h := by cases hh <;> exact ⟨_, rfl⟩
  have hcs := (partial_fixed_shift_dependent (ps := args.holeTypes) hA hfx).retarget
    ((OpenBody.Covers.source hcov).at σ) (some (rangeTy σ.val ret))
  have hl := partial_fixed_length hfx
  have hm := ShiftMap.comp (shiftMap_hideExtendMany Γ args.holeTypes)
    (ShiftMap.outer ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
  rw [List.length_map] at hm
  have hrA := annotation_under hret (as.map (Ty.shiftV args.holeTypes.length 0))
  rw [List.length_map] at hrA
  have hg := hh.glue_core (R := some (ret.shiftV as.length 0))
    (L := localExtend as.length []) hd hR hA hm hm hv hle hc hrA σ
  rw [rangeLocal_extend, rangeLocal_nil] at hg
  have hbody : HasTypeCQ P B StoreTy.empty Q C
      (rangeCtx σ.val ((hideConts Γ).extendMany args.holeTypes))
      (liftMany args.holeTypes.length Φ) (some (rangeTy σ.val ret))
      ((callArgs args.holeTypes.length f (desugarExpr op .other f) args.positions
        (desugarHoleArgs op args.holeTypes.length args)).instR σ.val)
      (rangeTy σ.val ret) (rangeEff σ.val eff) [] := by
    simp only [callArgs, hd, sequenceArgs, argEvals_desugarHoleArgs,
      argValues_desugarHoleArgs, List.length_map, hl, Nat.zero_add]
    rw [← rangeLocal_nil σ.val] at hcs ⊢
    apply sequence_instR (R := some ret) hA hcs
    · simpa only [List.length_map, Option.map_some, rangeLocal_nil] using hg
    · exact hret.declared.sameTypes hR.types
  simp only [ExprCore, desugarExpr, hholes, ite_false, holeLam_dependent hdep, comp_ret_instR, rangeEff_empty]
  apply HasTypeCQ.C_Return
  rw [dependentLam_instR]
  apply dependentFn_range_type
  refine .V_DependentLam ha' ?_
  rw [hideBuilders_empty, rangeTel_signatureTel]
  apply signatureTel_body
  · simpa only [List.length_map] using hn.1
  · simpa only [rangeCtx_extendMany, rangeCtx_hideConts, List.length_map] using hbody

/-- 先行する仮引数を参照する列の辞書付きの名前の値化（E_DictValueDep）。仮引数を依存列のまま束縛した文脈で、
直接の頭を辞書と束縛した仮引数へ適用する本体を、依存するラムダで包む。 -/
theorem dictValueDep_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p e names ps ret eff t ds r' e'}
    (hs : dictValueSig e = some (names, ps, ret, eff)) (hh : CallHeadTy D B ks Q C Γ e t ds)
    (hn : NamesWF names ps) (hdep : paramsIndependent ps 0 = false)
    (ha : Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel names ps ret eff)))
    (hret : Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany ps) ret)
    (hv : ValsTel D B ks C Γ ps.length ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
      (ds.map (fun d => d.toVal.rename (· + ps.length)) ++ boundVars ps.length) (Tel.shiftV ps.length 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty ((hideConts Γ).extendMany ps) (liftMany ps.length Φ) r' ret)
    (hc : Eff.Covers ((hideConts Γ).extendMany ps) (liftMany ps.length Φ) eff e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks) :
    ExprCore P B op Q Δ C Γ Φ R p e (.dependentFn (signatureTel names ps ret eff)) Eff.empty σ.val := by
  have ha' := dependent_annotation (B := B) (annotation_sameTypes ha hR.types) σ
  obtain ⟨h, hd⟩ : ∃ h, directCallee e = some h := by cases hh <;> exact ⟨_, rfl⟩
  have hm := shiftMap_hideExtendMany Γ ps
  have hg := hh.glue_core (R := some ret) (L := []) hd hR hA hm hm hv hle hc hret σ
  simp only [ExprCore, desugarExpr_dictValue hs hd, dictLam, hdep, Bool.false_eq_true, ite_false, comp_ret_instR,
    rangeEff_empty]
  apply HasTypeCQ.C_Return
  rw [dependentLam_instR]
  apply dependentFn_range_type
  refine .V_DependentLam ha' ?_
  rw [hideBuilders_empty, rangeTel_signatureTel]
  apply signatureTel_body
  · simpa only [List.length_map] using hn.1
  · simpa only [rangeCtx_extendMany, rangeCtx_hideConts, List.length_map, Option.map_some, rangeLocal_nil] using hg

theorem partial_indirect_body_core {D : Declarations} {P B ks op Q C Γ Φ f args b ε t as r' e'}
    (hnd : directCallee f = none)
    {Γhole : Ctx} (hmHole : ShiftMap args.holeTypes.length 0 Γ Γhole)
    (ha : Ty.AnnotationR D.core ks C (Γhole) b)
    (hv : ValsTel D B ks C Γ (args.holeTypes.length + (as.length + 1))
      (bindParams (Γhole)
        ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
      (recordFields args.positions.length args.positions (args.argVals (as.length + 1)) (.const .unit))
      (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty
      (bindParams (Γhole)
        ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) r' (b.shiftV (as.length + 1) 0))
    (hc : Eff.Covers
      (bindParams (Γhole)
        ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) (Eff.shiftV (as.length + 1) 0 ε) e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hff : HasTypeCQ P B StoreTy.empty Q C
      (rangeCtx σ.val (Γhole)) (liftMany args.holeTypes.length Φ)
      (some (rangeTy σ.val b))
      (((desugarExpr op .other f).rename (· + args.holeTypes.length)).instR σ.val)
      (rangeTy σ.val ((Ty.dependentFn t).shiftV args.holeTypes.length 0)) (rangeEff σ.val ε) [])
    (hcs : Surface.CompsTy P B StoreTy.empty Q C
      (rangeCtx σ.val (Γhole)) (liftMany args.holeTypes.length Φ)
      (some (rangeTy σ.val b)) []
      (((fixedComps op args).map (Comp.rename (· + args.holeTypes.length))).map (Comp.instR σ.val))
      ((as.map (Ty.shiftV args.holeTypes.length 0)).map (rangeTy σ.val)) (rangeEff σ.val ε)) :
    HasTypeCQ P B StoreTy.empty Q C
      (rangeCtx σ.val (Γhole)) (liftMany args.holeTypes.length Φ)
      (some (rangeTy σ.val b))
      ((callArgs args.holeTypes.length f (desugarExpr op .other f) args.positions
        (desugarHoleArgs op args.holeTypes.length args)).instR σ.val)
      (rangeTy σ.val b) (rangeEff σ.val ε) [] := by
  have hl : (fixedComps op args).length = as.length := by
    simpa only [List.length_map] using hcs.length
  have hm := ShiftMap.comp hmHole
    (ShiftMap.outer (Γhole)
      ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
  simp only [List.length_map, List.length_cons] at hm
  have hr := annotation (B := B) (annotation_sameTypes
    (annotation_under ha ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0))) hR.types) σ
  simp only [List.length_map, List.length_cons] at hr
  have hk := bindParams_lookup_head (Γhole)
    ((Ty.dependentFn t).shiftV args.holeTypes.length 0) (as.map (Ty.shiftV args.holeTypes.length 0))
  rw [Ty.shiftV_add, List.length_map] at hk
  have hj : (bindParams (Γhole)
      ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))[as.length]? =
      some (some (.dependentFn (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t))) := by
    simpa only [List.map_cons, Ty.shiftV] using hk
  have hvar : HasTypeVQ P B StoreTy.empty Q C
      (rangeCtx σ.val (bindParams (Γhole)
        ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0))))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) (.var as.length)
      (rangeTy σ.val (.dependentFn (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t))) :=
    .V_Var (rangeCtx_lookup hj σ.val) (rangeTy_ordinary (by intro x y z; simp [Ty.core]) σ.val)
  have hvn := hvar.V_Normal
  rw [dependentFn_range_norm] at hvn
  have hargs := hv.core (Q := Q) hR hA hm σ
  have hrapp := HasTypeCQ.C_Sub₀
    (HasTypeCQ.dependentApp_normalized (R := some (rangeTy σ.val (b.shiftV (as.length + 1) 0)))
      (Δ := localExtend (as.length + 1) []) hvn hargs)
    (le_core hR hle σ.val) ((OpenBody.Covers.source hc).at σ) hr.wf hr.sorted hr.declared
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  simp only [callArgs, hnd, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
    List.length_map, hl, comp_let_instR, letChain_instR]
  refine .C_Let hff ?_ ha'.declared
  have hch := letChain_typed hA storeEmpty_wf
    _ [rangeTy σ.val ((Ty.dependentFn t).shiftV args.holeTypes.length 0)]
    ((as.map (Ty.shiftV args.holeTypes.length 0)).map (rangeTy σ.val))
    ((Comp.app (.var as.length) (recordFields args.positions.length args.positions
      (args.argVals (1 + as.length)) (.const .unit))).instR σ.val)
    (rangeTy σ.val b) (rangeEff σ.val ε) hcs ?_ ha'.declared
  · simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, bindParams_single,
      Option.map_some, (show liftMany 1 (liftMany args.holeTypes.length Φ) = (liftMany args.holeTypes.length Φ).map Pred.lift from rfl)] using hch
  · simpa only [rangeCtx_bindParams, List.map_cons, List.length_map, List.length_cons, List.length_nil,
      List.singleton_append, Nat.add_comm 1, comp_app_instR, val_var_instR,
      rangeTy_shiftV, rangeEff_shiftV, Option.map_some] using hrapp

theorem partial_callee_shift {P B op Q C Γ Φ f t ε rs} {R : Option Ty} {ps : List Ty}
    (hA : Builtins.ValueAssumptions P B)
    (hf : ExprCore P B op Q [] C Γ Φ R .other f (.dependentFn t) ε rs) :
    HasTypeCQ P B StoreTy.empty Q C (rangeCtx rs (bindParams Γ ps)) (liftMany ps.length Φ)
      ((R.map (Ty.shiftV ps.length 0)).map (rangeTy rs))
      (((desugarExpr op .other f).rename (· + ps.length)).instR rs)
      (rangeTy rs ((Ty.dependentFn t).shiftV ps.length 0)) (rangeEff rs (Eff.shiftV ps.length 0 ε)) [] := by
  have hh := hf.under_params hA storeEmpty_wf (ps.map (rangeTy rs))
  simp only [rangeLocal_nil] at hh
  have hh' := HasTypeCQ.local_zero hh (localExtend_nil_shift _)
  simpa only [rangeCtx_bindParams, List.length_map, rangeTy_shiftV, rangeEff_shiftV,
    Option.map_map, Function.comp_def, rangeLocal_nil, ← shiftIndex_add,
    OpenRangeRename.comp_instR_shift] using hh'

theorem partial_callee_shift_dependent {P B op Q C Γ Φ f t ε rs} {R : Option Ty} {ps : List Ty}
    (hA : Builtins.ValueAssumptions P B)
    (hf : ExprCore P B op Q [] C Γ Φ R .other f (.dependentFn t) ε rs) :
    HasTypeCQ P B StoreTy.empty Q C (rangeCtx rs (Γ.extendMany ps)) (liftMany ps.length Φ)
      ((R.map (Ty.shiftV ps.length 0)).map (rangeTy rs))
      (((desugarExpr op .other f).rename (· + ps.length)).instR rs)
      (rangeTy rs ((Ty.dependentFn t).shiftV ps.length 0)) (rangeEff rs (Eff.shiftV ps.length 0 ε)) [] := by
  have hc : HasTypeCQ P B StoreTy.empty Q C (rangeCtx rs Γ) Φ (R.map (rangeTy rs))
      ((desugarExpr op .other f).instR rs) (rangeTy rs (.dependentFn t)) (rangeEff rs ε) [] := by
    simpa only [ExprCore, rangeLocal_nil] using hf
  have hh := hc.shift_values hA storeEmpty_wf (StoreTy.Extends.refl _)
    (fullShiftMap_extendMany _ (ps.map (rangeTy rs)))
    (LocalCtx.Shift.outer (ps.map (rangeTy rs)).length [])
    (facts_extendMany _ _ (ps.map (rangeTy rs)))
  have hh' := HasTypeCQ.local_zero hh (localExtend_nil_shift _)
  simpa only [rangeCtx_extendMany, List.length_map, rangeTy_shiftV, rangeEff_shiftV,
    Option.map_map, Function.comp_def, rangeLocal_nil, ← shiftIndex_add,
    OpenRangeRename.comp_instR_shift] using hh'

theorem partialCall_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p f names args r ε t as r' e'}
    (hholes : args.holeTypes ≠ [])
    (hnd : directCallee f = none)
    (hn : NamesWF (args.holeNames names) args.holeTypes)
    (hp : paramsIndependent args.holeTypes 0 = true)
    (ha : Ty.AnnotationR D.core ks C Γ (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε))
    (hv : ValsTel D B ks C Γ (args.holeTypes.length + (as.length + 1))
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
      (recordFields args.positions.length args.positions (args.argVals (as.length + 1)) (.const .unit))
      (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) r' (r.shiftV (args.holeTypes.length + (as.length + 1)) 0))
    (hc : Eff.Covers
      (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
      (Eff.shiftV (args.holeTypes.length + (as.length + 1)) 0 ε) e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hfx : FixedCore P B op Q C (hideConts Γ) Φ (some r) args as ε σ.val)
    (hf : ExprCore P B op Q [] C (hideConts Γ) Φ (some r) .other f (.dependentFn t) ε σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p
      (.partialCall f names args (r.shiftV args.holeTypes.length 0) (Eff.shiftV args.holeTypes.length 0 ε))
      (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) Eff.empty σ.val := by
  have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
  rw [rangeTy_fn] at ha'
  have hcs := partial_fixed_shift (ps := outerParams args.holeTypes 0) hA hfx
  simp only [outerParams_length] at hcs
  have hff := partial_callee_shift (ps := outerParams args.holeTypes 0) hA hf
  simp only [outerParams_length] at hff
  have hr0 := annotation_shift (annotation_fn_result ha) (ShiftMap.hideOuter Γ (outerParams args.holeTypes 0))
  simp only [outerParams_length] at hr0
  have hm := ShiftMap.hideOuter Γ (outerParams args.holeTypes 0)
  simp only [outerParams_length] at hm
  have hbody := partial_indirect_body_core (ε := Eff.shiftV args.holeTypes.length 0 ε) hnd hm hr0
    (by simpa only [Ty.shiftV_add] using hv) (by simpa only [Ty.shiftV_add] using hle)
    (by simpa only [Eff.shiftV_add] using hc) hR hA σ
    (by simpa only [Option.map_some] using hff) (by simpa only [Option.map_some] using hcs)
  simp only [rangeCtx_bindParams, rangeCtx_hideConts, rangeTy_shiftV, rangeEff_shiftV] at hbody
  simp only [ExprCore, desugarExpr, hholes, ite_false, holeLam_shift _ _ _ _ _ hp, comp_ret_instR, lam_instR,
    rangeTy_fn, rangeEff_empty]
  refine .C_Return (.V_Lam ⟨by simpa only [List.length_map, outerParams_length] using hn.1, hn.2⟩
    ha'.wf ha'.sorted ?_ ha'.declared)
  rw [hideBuilders_empty]
  simpa only [List.length_map, outerParams_length] using hbody

theorem partialCallDep_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p f names args ret eff εf t as r' e'}
    (hholes : args.holeTypes ≠ [])
    (hnd : directCallee f = none)
    (hn : NamesWF (args.holeNames names) args.holeTypes)
    (hdep : lambdaIndependent args.holeTypes ret eff = false)
    (ha : Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)))
    (hret : Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany args.holeTypes) ret)
    (hcov : Eff.Covers ((hideConts Γ).extendMany args.holeTypes) (liftMany args.holeTypes.length Φ)
      eff (Eff.shiftV args.holeTypes.length 0 εf))
    (hv : ValsTel D B ks C Γ (args.holeTypes.length + (as.length + 1))
      (bindParams ((hideConts Γ).extendMany args.holeTypes) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
      (recordFields args.positions.length args.positions (args.argVals (as.length + 1)) (.const .unit))
      (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t) r' e')
    (hle : Ty.LeQ D.core [] .empty
      (bindParams ((hideConts Γ).extendMany args.holeTypes) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) r' (ret.shiftV (as.length + 1) 0))
    (hc : Eff.Covers
      (bindParams ((hideConts Γ).extendMany args.holeTypes) ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
      (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
      (Eff.shiftV (as.length + 1) 0 eff) e')
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) (σ : Instance ks)
    (hfx : FixedCore P B op Q C (hideConts Γ) Φ none args as εf σ.val)
    (hf : ExprCore P B op Q [] C (hideConts Γ) Φ none .other f (.dependentFn t) εf σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p
      (.partialCall f names args ret eff)
      (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) Eff.empty σ.val := by
  have ha' := dependent_annotation (B := B) (annotation_sameTypes ha hR.types) σ
  have hcs := (partial_fixed_shift_dependent (ps := args.holeTypes) hA hfx).retarget
    ((OpenBody.Covers.source hcov).at σ) (some (rangeTy σ.val ret))
  have hff := partial_callee_shift_dependent (ps := args.holeTypes) hA hf
  have hff' := HasTypeCQ.C_Eff (HasTypeCQ.withReturn hff rfl rfl (some (rangeTy σ.val ret)))
    ((OpenBody.Covers.source hcov).at σ)
  have hbody := partial_indirect_body_core hnd (shiftMap_hideExtendMany Γ args.holeTypes) hret hv hle hc hR hA σ hff' hcs
  simp only [ExprCore, desugarExpr, hholes, ite_false, holeLam_dependent hdep, comp_ret_instR, rangeEff_empty]
  apply HasTypeCQ.C_Return
  rw [dependentLam_instR]
  apply dependentFn_range_type
  refine .V_DependentLam ha' ?_
  rw [hideBuilders_empty, rangeTel_signatureTel]
  apply signatureTel_body
  · simpa only [List.length_map] using hn.1
  · simpa only [rangeCtx_extendMany, rangeCtx_hideConts, List.length_map] using hbody


theorem lam_core {D : Declarations} {P B ks op Q Δ C Γ Φ R p names ps r ε body}
    (hR : D.Realizes P) (σ : Instance ks) (hn : NamesWF names ps)
    (ha : Ty.AnnotationR D.core ks C Γ (lambdaTy names ps r ε))
    (hb : BlockCore P B op Q [] C ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
      (some r) .tail body r ε σ.val) :
    ExprCore P B op Q Δ C Γ Φ R p (.lam names ps r ε body) (lambdaTy names ps r ε) Eff.empty σ.val := by
  unfold ExprCore
  rw [desugarExpr, comp_ret_instR, rangeEff_empty]
  cases h : lambdaIndependent ps r ε with
  | false =>
    simp only [lambdaTy, h, Bool.false_eq_true, if_false] at ha ⊢
    rw [holeLam_dependent h, dependentLam_instR]
    apply HasTypeCQ.C_Return
    apply dependentFn_range_type
    refine .V_DependentLam (dependent_annotation (B := B) (annotation_sameTypes ha hR.types) σ) ?_
    rw [hideBuilders_empty, rangeTel_signatureTel]
    apply signatureTel_body
    · simpa only [List.length_map] using hn.1
    · simpa only [BlockCore, rangeCtx_extendMany, rangeCtx_hideConts, List.length_map,
        Option.map_some, rangeLocal_nil] using hb
  | true =>
    have ⟨hp, hr, he⟩ := (show paramsIndependent ps 0 = true ∧
        r.renameFixed (shiftImage ps.length) = true ∧ Eff.renameFixed (shiftImage ps.length) ε = true by
      simpa only [lambdaIndependent, Bool.and_eq_true] using h)
    simp only [lambdaTy, h, if_true] at ha ⊢
    have ha' := annotation (B := B) (annotation_sameTypes ha hR.types) σ
    rw [rangeTy_fn] at ha' ⊢
    simp only [holeLam, h, if_true, lam_instR]
    refine .C_Return (.V_Lam ⟨by simpa using hn.1, hn.2⟩ ha'.wf ha'.sorted ?_ ha'.declared)
    rw [hideBuilders_empty]
    rw [extendMany_outerParams _ hp, ← shift_outerType hr, ← shift_outerEffect he] at hb
    simpa only [BlockCore, rangeCtx_bindParams, rangeCtx_hideConts, rangeTy_shiftV, rangeEff_shiftV,
      Option.map_some, List.length_map, outerParams_length, rangeLocal_nil] using hb

end
end Benitoite.Release.Refinement.Surface.OpenSurface
