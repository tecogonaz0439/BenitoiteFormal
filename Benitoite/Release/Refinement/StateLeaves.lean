import Benitoite.Release.Refinement.ClosedRename

/-! # 捕捉された任意の値からストアと実行の葉への接続 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem ground_list {vs : List Val} (h : ∀ v∈vs,v.Ground) : Val.ClosedList 0 0 vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v List.mem_cons_self,ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
private theorem empty_sub (e : Eff) : Eff.Sub Eff.empty e :=
  ⟨(by intro x hx; cases hx),(by intro a ha; obtain ⟨b,hb,_⟩ := ha; cases hb)⟩

/-- 行先の型付けを受けず、元の導出と捕捉から実際の app の型付けを作る。 -/
theorem StateTyR.app_view_pure {P B σ Eb A q f ws k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app f ws) :
    StateTyR P B σ Eb A (.run (Closure.pure (.app f ws)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hclosed,hkc,hμ,hranges⟩ := h
  have hb := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hr := hk.return_annotation rfl
  have hq' := ClosureTy.pure hb hq.annotation
    (fun r hh => ⟨(hr r hh).wf,(hr r hh).declared⟩) hq.result_normal hq.return_normal
  have hfg : f.Ground := hq.view_read_ground hclosed (by rw [hv]; exact List.mem_cons_self)
  have hwg : ∀ w∈ws,w.Ground := fun w hw => hq.view_read_ground hclosed
    (by rw [hv]; exact List.mem_cons_of_mem _ hw)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hview : (Comp.app f ws).RangesScoped 0 := by
    rw [← hv]
    exact hranges.1.view
  exact ⟨Ψ,R,a,b,e,e1,hs,hq',he,hk,⟨trivial,hva⟩,⟨trivial,hfg,ground_list hwg⟩,hkc,hμ,
    ⟨Closure.pure_rangesClosed hview,hranges.2.1,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.app_view_pure` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.app_view_pure {P B σ Eb q f ws k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app f ws) :
    StateTyE P B σ Eb (.run (Closure.pure (.app f ws)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.app_view_pure hP hPB hB h hv)

theorem StateTyR.reference_new_all {P B σ Eb A q b ts es rs v k μ s l}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [v])
    (hs : B.sig b = some s) (hk : s.kind = .refNew) (hl : μ l = none) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret (.loc l))) k (μ.set l (.val v))) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret (.loc l))) k (μ.set l (.val v))) :=
  ⟨.E_RefNew hv hs hk hl,(h.app_view_pure hP hPB hB hv).reference_new hB hs hk hl⟩

/-- 結果型を固定した `StateTyR.reference_new_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.reference_new_all {P B σ Eb q b ts es rs v k μ s l}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [v])
    (hs : B.sig b = some s) (hk : s.kind = .refNew) (hl : μ l = none) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret (.loc l))) k (μ.set l (.val v))) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret (.loc l))) k (μ.set l (.val v))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.reference_new_all hP hPB hB h hv hs hk hl)

theorem StateTyR.reference_get_all {P B σ Eb A q b ts es rs l k μ s v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .refGet) (hl : μ l = some (.val v)) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) :=
  ⟨.E_RefGet hv hs hk hl,(h.app_view_pure hP hPB hB hv).reference_get hB hs hk hl⟩

/-- 結果型を固定した `StateTyR.reference_get_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.reference_get_all {P B σ Eb q b ts es rs l k μ s v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .refGet) (hl : μ l = some (.val v)) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.reference_get_all hP hPB hB h hv hs hk hl)

theorem StateTyR.reference_set_all {P B σ Eb A q b ts es rs l v k μ s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l,v])
    (hs : B.sig b = some s) (hk : s.kind = .refSet) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret (.const .unit))) k (μ.set l (.val v))) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret (.const .unit))) k (μ.set l (.val v))) :=
  ⟨.E_RefSet hv hs hk,(h.app_view_pure hP hPB hB hv).reference_set hB hs hk⟩

/-- 結果型を固定した `StateTyR.reference_set_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.reference_set_all {P B σ Eb q b ts es rs l v k μ s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l,v])
    (hs : B.sig b = some s) (hk : s.kind = .refSet) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret (.const .unit))) k (μ.set l (.val v))) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret (.const .unit))) k (μ.set l (.val v))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.reference_set_all hP hPB hB h hv hs hk)

private theorem primitive_raw {P B Ψ Q C Γ Φ v b s ts T}
    (h : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .prim b (Ty.normTys ts) [] [])
    (hs : B.sig b = some s) (ha : TypeAnnotations P C Γ ts)
    (hk : TypeArgsKinded P C ts (s.tparams.map TParamDecl.kind))
    (hscope : ∀ a∈ts,a.WF 0 C.length Γ.length ∧ a.Ordinary)
    (hranges : ∀ a∈ts,a.RangesScoped 0) :
    HasTypeVQ P B Ψ Q C Γ Φ (.prim b ts [] []) T := by
  match h with
  | .V_Prim (rs := rs) hs' hr hn had hi =>
    have hnil : rs = [] := by
      simpa only [List.map_eq_nil_iff] using (Val.prim.inj hv).2.2.2
    subst rs
    cases hv
    cases Option.some.inj (hs'.symm.trans hs)
    have had' : PrimitiveAdmissible C Γ.length s Q ts [] :=
      { had with typeCount := by simpa only [Ty.normTys_eq_map,List.length_map] using had.typeCount
                 admits := by simpa only [Ty.normTys_eq_map,List.map_map,Function.comp_def,Ty.norm_idem] using had.admits
                 typeScope := hscope }
    have hi' : SignatureInstance P C Γ (Tel.instR [] s.tel) (s.tparams.map TParamDecl.kind) ts [] :=
      ⟨hi.source,ha,hk,hi.rows,hi.rowKinds,by
        rw [←instantiatedTel_norm_images (Tel.instR [] s.tel) ts []]
        exact hi.result, hranges, hi.rowRanges⟩
    have hh := HasTypeVQ.V_Prim (P := P) (B := B) (Ψ := Ψ) (Q := Q) (C := C) (Γ := Γ) (Φ := Φ) hs hr hn had' hi'
    have heq := instantiatedTel_norm_images (Tel.instR [] s.tel) ts ([] : List Eff)
    simp only [List.map_nil] at heq
    rw [heq]
    exact hh
  | .V_Normal hh => exact (primitive_raw hh hv hs ha hk hscope hranges).V_Normal
  | .V_Sub hh hl hw hsort hd hvs hsub =>
    exact .V_Sub (primitive_raw hh hv hs ha hk hscope hranges) hl hw hsort hd hvs hsub
  | .V_Refine hh hi ht hsort hw he hd hp _ _ => cases hv; cases ht
  | .V_Var .. | .V_Const .. | .V_Lam .. | .V_DependentLam .. | .V_Closure .. | .V_Fun .. |
    .V_Op .. | .V_OpR .. | .V_ExternalRef .. | .V_ExternalHandle .. | .V_PathBases .. | .V_ScopePattern .. |
    .V_Checked .. | .V_CheckedRequest .. | .V_CheckedAt .. | .V_AtError .. | .V_Map .. | .V_Set .. |
    .V_Dict .. | .V_Raise .. | .V_LocRef .. | .V_LocLazy .. | .V_Bytes .. | .V_Con .. | .V_Super .. |
    .V_List .. => cases hv
termination_by structural h

/-- 元の生の型引数を、get/set の型付きの組み込み値に戻す。 -/
private theorem raw_reference_heads {P B Ψ b s ts es rs T}
    (hB : B.CoreAssumptions P) (hv : HasTypeV P B Ψ [] [] [] (.prim b ts es (List.map RangeIx.fixed rs)) T)
    (hs : B.sig b = some s) (hkind : s.kind = .refUpdate) {a : Ty}
    (hts : Ty.normTys ts = [a]) (ha : Ty.Annotation P [] [] a) (hn : a.Normal)
    (ho : a.Ordinary) (hk : a.HasKind P [] .value) :
    HasTypeV P B Ψ [] [] [] (.prim B.refGet ts [] [])
      (.fn ["reference"] [.reference a] a (Eff.single stateEff)) ∧
    HasTypeV P B Ψ [] [] [] (.prim B.refSet ts [] [])
      (.fn ["reference","value"] [.reference a,a] (.base .unit) (Eff.single stateEff)) := by
  obtain ⟨hr,had,hi⟩ := hv.primitive_inputs hs
  have sh := hB.store_shape b s hs (by rw [hkind]; decide)
  simp only [PrimSig.StoreShape,hkind] at sh
  have hks := sh.2.2.2.2.2.2.2
  have haranges : a.RangesScoped 0 :=
    hi.norm_images.typeRanges a (by rw [hts]; exact List.mem_cons_self)
  obtain ⟨_,hts',hg,hset⟩ := hB.reference_primitives hts ha hn ho hk haranges
  cases (List.cons.inj (hts'.symm.trans hts)).1
  obtain ⟨sg,hsg,hkg⟩ := hB.ref_get
  obtain ⟨ss,hss,hks'⟩ := hB.ref_set
  have hgks := hB.store_shape B.refGet sg hsg (by rw [hkg]; decide)
  have hsks := hB.store_shape B.refSet ss hss (by rw [hks']; decide)
  simp only [PrimSig.StoreShape,hkg] at hgks
  simp only [PrimSig.StoreShape,hks'] at hsks
  have gk : TypeArgsKinded P [] ts (sg.tparams.map TParamDecl.kind) := by
    rw [hgks.2.2.2.2.2.2.2,←hks]; exact hi.kinds
  have sk : TypeArgsKinded P [] ts (ss.tparams.map TParamDecl.kind) := by
    rw [hsks.2.2.2.2.2.2.2,←hks]; exact hi.kinds
  exact ⟨primitive_raw (hg.weaken_empty (store := Ψ) hB.values) rfl hsg hi.types gk had.typeScope hi.typeRanges,
    primitive_raw (hset.weaken_empty (store := Ψ) hB.values) rfl hss hi.types sk had.typeScope hi.typeRanges⟩

theorem StateTyR.reference_update_all {P B σ Eb A q b ts es rs l f k μ s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l,f])
    (hsig : B.sig b = some s) (hkind : s.kind = .refUpdate) :
    Step P B σ (.run q k μ) none
      (.run (Closure.pure (.letIn (.app (.prim B.refGet ts [] []) [.loc l])
        (.letIn (.app (f.rename (·+1)) [.var 0]) (.app (.prim B.refSet ts [] []) [.loc l,.var 0])))) k μ) ∧
    StateTyR P B σ Eb A
      (.run (Closure.pure (.letIn (.app (.prim B.refGet ts [] []) [.loc l])
        (.letIn (.app (f.rename (·+1)) [.var 0]) (.app (.prim B.refSet ts [] []) [.loc l,.var 0])))) k μ) := by
  have hstateRanges := h.rangesClosed
  refine ⟨.E_RefUpdate hv hsig hkind,?_⟩
  obtain ⟨Ψ,R,a,c,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  have hcall := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hg : ∀ w∈[Val.loc l,f],w.Ground := fun w hw => hq.view_read_ground hcl
    (by rw [hv]; exact List.mem_cons_of_mem _ hw)
  obtain ⟨r,ef,hargs,hle,hcov⟩ := hcall.primitive_call hg rfl hsig
  have hshape := hB.store_shape b s hsig (by rw [hkind]; decide)
  obtain ⟨x,hts,hx,hn,ho,hl,hf,hr,hef⟩ := hargs.reference_update hshape hkind
  subst r ef
  have hshape' := hshape
  simp only [PrimSig.StoreShape,hkind] at hshape'
  have hxkind := (hargs.signature.kinds.2 0 x .value (by rw [hts]; rfl)
    (by rw [hshape'.2.2.2.2.2.2.2]; rfl)).1
  obtain ⟨T,hprim⟩ := hcall.read_values _ List.mem_cons_self
  obtain ⟨hget,hset⟩ := raw_reference_heads hB hprim hsig hkind hts hx hn ho hxkind
  obtain ⟨_,_,rawsig⟩ := hprim.primitive_inputs hsig
  have htsw : ∀ t∈ts,t.WF 0 0 0 := fun t ht => (rawsig.types t ht).wf
  have hunit : Ty.Annotation P [] [] (.base .unit) := ⟨trivial,trivial,trivial⟩
  obtain ⟨R',hRn,hk'⟩ := hk.normal_return_tail rfl (.base .unit) hunit rfl hle
  have hret := hk'.return_annotation rfl
  have hann := hq.annotation
  have hbody := HasTypeCQ.C_Eff (reference_update_body (R := R') hB.values hs.wf hx ho hl hf hget hset htsw) hcov
  have hq' := ClosureTy.pure hbody
    (Ty.Annotation.mk ⟨trivial,hann.wf.2⟩ ⟨trivial,hann.sorted.2⟩ ⟨trivial,hann.declared.2⟩)
    (fun r hr => ⟨(hret r hr).wf,(hret r hr).declared⟩) rfl hRn
  have hfg := hg f (by simp)
  have hrename : f.rename (·+1) = f := (hfg.rename_closed_scope (nv' := 0) (Nat.le_refl 0) (by intro i hi; omega)).1
  have hfAt (n : Nat) : f.ClosedAt 0 n := (hfg.rename_closed_scope (ξ := id) (Nat.zero_le n) (by intro i hi; omega)).2
  have htsAt (n : Nat) : ∀ t∈ts,t.WF 0 0 n := fun t ht => (htsw t ht).weaken (Nat.le_refl 0) (Nat.zero_le n)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  refine ⟨Ψ,R',.base .unit,c,e,e1,hs,hq',he,hk',?_,?_,hkc,hμ,?_⟩
  · simpa [Closure.pure,Closure.Adequate,Comp.Adequate,Val.Adequate,adequateVals,hrename] using (show Capture.empty.Adequate σ ∧ f.Adequate σ from ⟨trivial,hva.2.2.1⟩)
  · change Capture.empty.Closed ∧ _
    constructor
    · trivial
    · simpa [Comp.ClosedAt,Val.ClosedAt,Val.ClosedList,hrename,Capture.empty,Capture.values,
        List.length_nil,Nat.zero_add,List.not_mem_nil,forall_const,not_false_eq_true,and_true,true_and] using
        (show (∀ t∈ts,t.WF 0 0 0) ∧ f.ClosedAt 0 1 ∧ (∀ t∈ts,t.WF 0 0 2) from ⟨htsw,hfAt 1,htsAt 2⟩)
  · have hview := hranges.1.view
    rw [hv] at hview
    have hp (b : PrimName) : (Val.prim b ts [] []).RangesScoped 0 :=
      ⟨hview.1.1,by simp,by simp⟩
    have hf := (Val.rename_rangesScoped_iff 0 f (· + 1)).mpr hview.2.2.1
    exact ⟨Closure.pure_rangesClosed
      ⟨⟨hp _,trivial,trivial⟩,⟨⟨hf,trivial,trivial⟩,⟨hp _,trivial,trivial,trivial⟩⟩⟩,
      hranges.2.1,hranges.2.2⟩

/-- 結果型を固定した `StateTyR.reference_update_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.reference_update_all {P B σ Eb q b ts es rs l f k μ s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l,f])
    (hsig : B.sig b = some s) (hkind : s.kind = .refUpdate) :
    Step P B σ (.run q k μ) none
      (.run (Closure.pure (.letIn (.app (.prim B.refGet ts [] []) [.loc l])
        (.letIn (.app (f.rename (·+1)) [.var 0]) (.app (.prim B.refSet ts [] []) [.loc l,.var 0])))) k μ) ∧
    StateTyE P B σ Eb
      (.run (Closure.pure (.letIn (.app (.prim B.refGet ts [] []) [.loc l])
        (.letIn (.app (f.rename (·+1)) [.var 0]) (.app (.prim B.refSet ts [] []) [.loc l,.var 0])))) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.reference_update_all hP hPB hB h hv hsig hkind)

theorem StateTyR.force_done_all {P B σ Eb A q b ts es rs l k μ s v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .force) (hl : μ l = some (.done v)) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) :=
  ⟨.E_ForceDone hv hs hk hl,((h.app_view_pure hP hPB hB hv).force_done_transition hB hs hk hl).2⟩

/-- 結果型を固定した `StateTyR.force_done_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.force_done_all {P B σ Eb q b ts es rs l k μ s v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .force) (hl : μ l = some (.done v)) :
    Step P B σ (.run q k μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.force_done_all hP hPB hB h hv hs hk hl)

theorem StateTyR.force_thunk_all {P B σ Eb A q b ts es rs l k μ s m}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .force) (hl : μ l = some (.thunk m)) :
    Step P B σ (.run q k μ) none (.run m (.update l::k) μ) ∧
    StateTyR P B σ Eb A (.run m (.update l::k) μ) :=
  ⟨.E_Force hv hs hk hl,((h.app_view_pure hP hPB hB hv).force_thunk_transition hB hs hk hl).2⟩

/-- 結果型を固定した `StateTyR.force_thunk_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.force_thunk_all {P B σ Eb q b ts es rs l k μ s m}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) [.loc l])
    (hs : B.sig b = some s) (hk : s.kind = .force) (hl : μ l = some (.thunk m)) :
    Step P B σ (.run q k μ) none (.run m (.update l::k) μ) ∧
    StateTyE P B σ Eb (.run m (.update l::k) μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.force_thunk_all hP hPB hB h hv hs hk hl)

theorem StateTyR.lazy_update_all {P B σ Eb A q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.update l::k) μ)) (hv : q.view = .ret v) :
    Step P B σ (.run q (.update l::k) μ) none (.run (Closure.pure (.ret v)) k (μ.set l (.done v))) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k (μ.set l (.done v))) := by
  have hstateRanges := h.rangesClosed
  refine ⟨.E_Update hv,?_⟩
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨rfl,x,R0,hl,hle,hx,hk'⟩ := hk.update_inv
  have hval := hq.ret_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have ha : Ty.Annotation P [] [] a := ⟨hq.annotation.wf.1,hq.annotation.sorted.1,hq.annotation.declared.1⟩
  have hg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have htyped : HasTypeV P B Ψ [] [] [] v x := .V_SubS hval hle hx.wf hx.sorted hx.declared
  have hs' := hs.write_done hl htyped hva
  obtain ⟨R',hRn,hk''⟩ := hk'.normal_return_tail rfl a ha hq.result_normal hle
  have hret := hk''.return_annotation rfl
  have hq' := ClosureTy.pure (.C_Return (R := R') hval) ha.done_empty
    (fun r hr => ⟨(hret r hr).wf,(hret r hr).declared⟩) hq.result_normal hRn
  have hvscope : v.RangesScoped 0 := by
    have hh := hranges.1.view
    rw [hv] at hh
    exact hh
  exact ⟨Ψ,R',a,b,e,Eff.empty,hs',hq',empty_sub e,hk'',⟨trivial,hva⟩,⟨trivial,hg⟩,
    (fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ.set_cell hg,
    ⟨Closure.pure_rangesClosed hvscope,hranges.2.1.tail,hranges.2.2.set l hvscope⟩⟩

/-- 結果型を固定した `StateTyR.lazy_update_all` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.lazy_update_all {P B σ Eb q v l k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.update l::k) μ)) (hv : q.view = .ret v) :
    Step P B σ (.run q (.update l::k) μ) none (.run (Closure.pure (.ret v)) k (μ.set l (.done v))) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k (μ.set l (.done v))) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.lazy_update_all hP hPB hB h hv)
private theorem let_result_annotation {P B Ψ x c n} {R : Option Ty} {e : Eff}
    (h : ClosureTy P B Ψ [x] (R.map (Ty.shiftV 1 0)) n (c.shiftV 1 0) (e.shiftV 1 0))
    (hx : Ty.Annotation P [] [] x) : Ty.Annotation P [] [] c := by
  have ha := h.annotation
  have hc : Ty.Annotation P [] (Ctx.extend [] x) (c.shiftV 1 0) :=
    ⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩
  exact ⟨Ty.wf_shiftV_rev (by omega) hc.wf,Ty.sorted_shiftV_rev hc.sorted,
    hc.declared.shiftV_rev hx.declared⟩

/-- let を飛ばす場合は、保存した後続の結果注釈を元の枠から取り出す。 -/
theorem StateTyR.escape_let {P B σ Eb A q v n k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.letF n :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.escape v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨x,c,ec,hn,_,hx,_,_,ht⟩ := hk.let_inv n k rfl
  obtain ⟨r,hr,hvty⟩ := hq.escape_view_value (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hc := (let_result_annotation hn hx).norm
  have hRn := hq.return_normal
  have hret := hk.return_annotation rfl
  subst R
  have hq' := ClosureTy.pure (.C_Escape (ε := Eff.empty) hvty hc) hc.done_empty
    (fun t hh => ⟨(hret t hh).wf,(hret t hh).declared⟩) (Ty.norm_idem _) hRn
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨.E_EscLet hv,Ψ,some r,c.norm,b,e,Eff.empty,hs,hq',empty_sub e,
    .K_Sub₀ ht (.convert (Ty.norm_idem _)),⟨trivial,hva⟩,⟨trivial,hg⟩,
    (fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by
        have hh := hranges.1.view
        rw [hv] at hh
        exact hh),hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.escape_let` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_let {P B σ Eb q v n k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.letF n :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.letF n :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.escape v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_let hP hPB hB h hv)

/-- handler を飛ばしても捕捉と戻り先の型を保つ。 -/
theorem StateTyR.escape_handler {P B σ Eb A q v cap cs k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.handleF cap cs :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.handleF cap cs :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.escape v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨t,et,hle,ha,ht⟩ := hk.handler_tail_annotated
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  -- escape は任意の結果型を取るので、元の handler の結果へ型付け直す。
  obtain ⟨r,hr,hvty⟩ := hq.escape_view_value (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have hRn := hq.return_normal
  have hret := hk.return_annotation rfl
  subst R
  have hq'' := ClosureTy.pure (.C_Escape (ε := Eff.empty) hvty ha.norm) ha.norm.done_empty
    (fun t hh => ⟨(hret t hh).wf,(hret t hh).declared⟩) (Ty.norm_idem _) hRn
  exact ⟨.E_EscHandle hv,Ψ,some r,t.norm,b,et,Eff.empty,hs,hq'',empty_sub et,
    .K_Sub₀ ht (.convert (Ty.norm_idem _)),⟨trivial,hva⟩,⟨trivial,hg⟩,
    (fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by
        have hh := hranges.1.view
        rw [hv] at hh
        exact hh),hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.escape_handler` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_handler {P B σ Eb q v cap cs k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.handleF cap cs :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.handleF cap cs :: k) μ) none (.run (Closure.pure (.escape v)) k μ) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.escape v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_handler hP hPB hB h hv)

theorem StateTyR.escape_mark {P B σ Eb A q v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyR P B σ Eb A (.run q (.mark :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyR P B σ Eb A (.run (Closure.pure (.ret v)) k μ) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμ,hranges⟩ := h
  obtain ⟨r,R',hr,_,ht⟩ := hk.mark_inv k rfl
  obtain ⟨r0,hr0,hvty⟩ := hq.escape_view_value (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  cases Option.some.inj (hr0.symm.trans hr)
  have ha := hk.return_annotation rfl r hr
  have hn := hq.return_normal r hr
  obtain ⟨R'',hRn,ht⟩ := ht.normal_return_tail rfl r ha hn (.ofLe .refl)
  have hret := ht.return_annotation rfl
  have hq' := ClosureTy.pure (.C_Return hvty) ha.done_empty
    (fun t hh => ⟨(hret t hh).wf,(hret t hh).declared⟩) hn hRn
  have hva := Closure.view_adequate had
  rw [hv] at hva
  have hg := hq.view_read_ground hcl (by rw [hv]; exact List.mem_cons_self)
  exact ⟨.E_EscMark hv,Ψ,R'',r,b,e,Eff.empty,hs,hq',empty_sub e,ht,
    ⟨trivial,hva⟩,⟨trivial,hg⟩,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨Closure.pure_rangesClosed (by
        have hh := hranges.1.view
        rw [hv] at hh
        exact hh),hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.escape_mark` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.escape_mark {P B σ Eb q v k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q (.mark :: k) μ)) (hv : q.view = .escape v) :
    Step P B σ (.run q (.mark :: k) μ) none (.run (Closure.pure (.ret v)) k μ) ∧
    StateTyE P B σ Eb (.run (Closure.pure (.ret v)) k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.escape_mark hP hPB hB h hv)

theorem StateTyR.error_let {P B σ Eb A rs n k μ}
    (h : StateTyR P B σ Eb A (.error rs (.letF n :: k) μ)) :
    Step P B σ (.error rs (.letF n :: k) μ) none (.error rs k μ) ∧
    StateTyR P B σ Eb A (.error rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨x,c,ec,_,_,_,_,_,ht⟩ := hk.let_inv n k rfl
  exact ⟨.E_ErrPopLet,Ψ,R,c,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.error_let` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_let {P B σ Eb rs n k μ}
    (h : StateTyE P B σ Eb (.error rs (.letF n :: k) μ)) :
    Step P B σ (.error rs (.letF n :: k) μ) none (.error rs k μ) ∧
    StateTyE P B σ Eb (.error rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_let h)

theorem StateTyR.exit_let {P B σ Eb A rs n k μ code}
    (h : StateTyR P B σ Eb A (.exit code rs (.letF n :: k) μ)) :
    Step P B σ (.exit code rs (.letF n :: k) μ) none (.exit code rs k μ) ∧
    StateTyR P B σ Eb A (.exit code rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨x,c,ec,_,_,_,_,_,ht⟩ := hk.let_inv n k rfl
  exact ⟨.E_ExitPopLet,Ψ,R,c,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.exit_let` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.exit_let {P B σ Eb rs n k μ code}
    (h : StateTyE P B σ Eb (.exit code rs (.letF n :: k) μ)) :
    Step P B σ (.exit code rs (.letF n :: k) μ) none (.exit code rs k μ) ∧
    StateTyE P B σ Eb (.exit code rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.exit_let h)

theorem StateTyR.error_mark {P B σ Eb A rs k μ}
    (h : StateTyR P B σ Eb A (.error rs (.mark :: k) μ)) :
    Step P B σ (.error rs (.mark :: k) μ) none (.error rs k μ) ∧
    StateTyR P B σ Eb A (.error rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨r,R',_,_,ht⟩ := hk.mark_inv k rfl
  exact ⟨.E_ErrPopMark,Ψ,R',r,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.error_mark` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.error_mark {P B σ Eb rs k μ}
    (h : StateTyE P B σ Eb (.error rs (.mark :: k) μ)) :
    Step P B σ (.error rs (.mark :: k) μ) none (.error rs k μ) ∧
    StateTyE P B σ Eb (.error rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.error_mark h)

theorem StateTyR.exit_mark {P B σ Eb A rs k μ code}
    (h : StateTyR P B σ Eb A (.exit code rs (.mark :: k) μ)) :
    Step P B σ (.exit code rs (.mark :: k) μ) none (.exit code rs k μ) ∧
    StateTyR P B σ Eb A (.exit code rs k μ) := by
  obtain ⟨Ψ,R,a,b,e,hs,hk,hkc,hμ,hranges⟩ := h
  obtain ⟨r,R',_,_,ht⟩ := hk.mark_inv k rfl
  exact ⟨.E_ExitPopMark,Ψ,R',r,b,e,hs,ht,(fun f hf => hkc f (List.mem_cons_of_mem _ hf)),hμ,
    ⟨hranges.1.tail,hranges.2⟩⟩

/-- 結果型を固定した `StateTyR.exit_mark` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.exit_mark {P B σ Eb rs k μ code}
    (h : StateTyE P B σ Eb (.exit code rs (.mark :: k) μ)) :
    Step P B σ (.exit code rs (.mark :: k) μ) none (.exit code rs k μ) ∧
    StateTyE P B σ Eb (.exit code rs k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact And.imp (fun x => x) StateTyR.toE (StateTyR.exit_mark h)

end
end Benitoite.Release.Refinement
