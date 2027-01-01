import Benitoite.Release.Refinement.MainProgressControl

/-! # 進行: 組み込みの操作と利用者の操作

組み込みの操作の進行と、利用者の操作と失敗の進行を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-- 旧の組込み適用の進行。署名が従前の区分を持つ表で使う。 -/
theorem StateTyE.primitive_progress {P B σ Eb q k μ b ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P) (legacy : B.LegacyKinds)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  apply h.primitive_progress_with hP hPB hB hv (fun _ _ step => ⟨_, _, step⟩)
  intro Ψ sg r ef hs hsig hargs external
  have handled : (sg.kind = .io ∨ sg.kind = .exit) →
      ¬ NoHandler k (.prim b) → ∃ l s', Step P B σ (.run q k μ) l s' := by
    intro kind hno
    obtain ⟨k1,cap,cs,k2,hsplit⟩ := SplitAt.of_not_noHandler hno
    obtain ⟨c',hc⟩ := findClause_of_handles hsplit.2.1
    obtain ⟨κ,hκ,_⟩ := hs.fresh
    exact ⟨_,_,.E_OpPrim hv hsig kind hsplit hc hκ⟩
  cases hkind : sg.kind with
  | pure =>
    obtain ⟨_,_,_,step⟩ := step_pure_selected (σ := σ) (oracle := B.selectOracle)
      (externalOracle := B.selectExternal) (rel := B.selectRelease) (fresh := Store.selectFresh)
      (k := k) (μ := μ) hB hv hsig hkind hargs
    exact ⟨_,_,step⟩
  | io | exit =>
    have kind : sg.kind = .io ∨ sg.kind = .exit := by simp [hkind]
    by_cases hno : NoHandler k (.prim b)
    · obtain ⟨_,_,_,step⟩ := h.selected_primitive_step (externalOracle := B.selectExternal)
        (rel := B.selectRelease) (fresh := Store.selectFresh) hP hPB hB hv hsig (.inr kind) hno
      exact ⟨_,_,step⟩
    · exact handled kind hno
  | resourceClose => exact ((legacy b sg hsig).1 hkind).elim
  | resourceRequest => exact ((legacy b sg hsig).2 hkind).elim
  | refNew | refGet | refSet | refUpdate | force | pathBases =>
    exact (external (by rw [hkind]; trivial)).elim

/-- 構成での組込み適用。応答の存在と、選んだ応答が持つ区分・終点を同じ条件から得る。 -/
theorem ConfigTyE.primitive_progress {P B σ Eb reply q k μ R b ts es rs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb (.run q k μ, R)) (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws) :
    ∃ l c', ConfigStep P B σ reply (.run q k μ, R) l c' := by
  apply h.1.primitive_progress_with hP hPB hB.toCoreAssumptions hv
    (fun sig kind step => ⟨_, _, .E_InternalPrim hv sig kind step⟩)
  intro Ψ sg a e hs sig args external
  have dispatch := hB.resource_kind b sg sig
  have contract := hB.statefulResponses
  cases kind : sg.kind with
  | pure =>
    have key : ResourceOperation.lookup b = none := by
      cases key : ResourceOperation.lookup b with
      | none => rfl
      | some op =>
        rw [key] at dispatch
        cases op with
        | call fn => cases fn <;> simp [ResourceFunction.kind, kind] at dispatch
        | io op => simp [kind] at dispatch
    obtain ⟨out, response, noExit, _⟩ := hB.delta_typed Ψ b sg _ _ rs ws a e sig kind args
    cases out with
    | val v => exact ⟨_, _, .E_Prim hv sig kind key response⟩
    | err r => exact ⟨_, _, .E_Err hv sig kind key response⟩
    | exit n => exact (noExit n rfl).elim
  | io | exit =>
    have ioKind : sg.kind = .io ∨ sg.kind = .exit := by simp [kind]
    by_cases noHandler : NoHandler k (.prim b)
    · obtain ⟨out, obs, R', response⟩ := contract.io_exists Ψ b sg _ _ rs ws a e R
        trivial sig ioKind args h.2
      obtain ⟨classified, _⟩ := contract.io_valid Ψ b sg _ _ rs ws a e R out obs R'
        trivial sig args h.2 response
      cases out with
      | val v =>
        rcases classified with ⟨io, _⟩ | ⟨_, noValue⟩
        · exact ⟨_, _, .E_IO hv sig io noHandler response⟩
        · exact (noValue v rfl).elim
      | err r => exact ⟨_, _, .E_IOErr hv sig ioKind noHandler response⟩
      | exit n =>
        rcases classified with ⟨_, noExit⟩ | ⟨exit, _⟩
        · exact (noExit n rfl).elim
        · exact ⟨_, _, .E_Exit hv sig exit noHandler response⟩
    · obtain ⟨k1, cap, cs, k2, split⟩ := SplitAt.of_not_noHandler noHandler
      obtain ⟨c, clause⟩ := findClause_of_handles split.2.1
      obtain ⟨κ, fresh, _⟩ := hs.fresh
      exact ⟨_, _, .E_OpPrim hv sig ioKind split clause fresh⟩
  | resourceClose =>
    have key : ∃ resource, ResourceOperation.lookup b = some (.call (.close resource)) := by
      cases key : ResourceOperation.lookup b with
      | none => rw [key] at dispatch; exact (dispatch.1 kind).elim
      | some op =>
        rw [key] at dispatch
        cases op with
        | io op => simp [kind] at dispatch
        | call fn =>
          cases fn with
          | close resource => exact ⟨resource, rfl⟩
          | request => simp [ResourceFunction.kind, kind] at dispatch
    obtain ⟨resource, key⟩ := key
    obtain ⟨out, err, R', response⟩ := contract.resource_exists Ψ b sg _ _ rs ws a e R
      (.close resource) trivial sig key args h.2
    obtain ⟨⟨fn, found, valid⟩, _⟩ := contract.resource_valid Ψ b sg _ _ rs ws a e R out err R'
      trivial sig args h.2 response
    rw [key] at found
    have same := ResourceOperation.call.inj (Option.some.inj found)
    subst fn
    obtain ⟨arg, rfl, noExit⟩ := valid.close_args
    cases out with
    | val v => exact ⟨_, _, .E_ResourceClose hv sig kind key response⟩
    | err r => exact ⟨_, _, .E_ResourceCloseErr hv sig kind key response⟩
    | exit n => exact (noExit n rfl).elim
  | resourceRequest =>
    have key : ResourceOperation.lookup b = some (.call .request) := by
      cases key : ResourceOperation.lookup b with
      | none => rw [key] at dispatch; exact (dispatch.2 kind).elim
      | some op =>
        rw [key] at dispatch
        cases op with
        | io op => simp [kind] at dispatch
        | call fn =>
          cases fn with
          | close resource => simp [ResourceFunction.kind, kind] at dispatch
          | request => rfl
    obtain ⟨out, err, R', response⟩ := contract.resource_exists Ψ b sg _ _ rs ws a e R
      .request trivial sig key args h.2
    obtain ⟨⟨fn, found, valid⟩, _⟩ := contract.resource_valid Ψ b sg _ _ rs ws a e R out err R'
      trivial sig args h.2 response
    rw [key] at found
    have same := ResourceOperation.call.inj (Option.some.inj found)
    subst fn
    obtain ⟨rfl, rfl, noExit⟩ := valid.request_result
    cases out with
    | val v => exact ⟨_, _, .E_ResourceRequest hv sig kind key response⟩
    | err r => exact ⟨_, _, .E_ResourceRequestErr hv sig kind key response⟩
    | exit n => exact (noExit n rfl).elim
  | refNew | refGet | refSet | refUpdate | force | pathBases =>
    exact (external (by rw [kind]; trivial)).elim

/-! ## 利用者の操作と失敗 -/

private inductive EffectAtom (l : EffName) (ix : RangeIx) : Tel → Prop where
  | done {e : Eff} : e.mem (.name l ix) → EffectAtom l ix (.done a e)
  | param : EffectAtom l ix t → EffectAtom l ix (.param n a t)
private theorem EffectAtom.norm {l ix t} (h : EffectAtom l ix t) : EffectAtom l ix t.norm := by
  induction h with
  | done hm => exact .done (by simpa using hm)
  | param h ih => exact .param ih
private theorem EffectAtom.bind {l ix t} (h : EffectAtom l ix t) (θ : SubstEnv) :
    EffectAtom l (ix.inst θ.ranges) (Tel.bind θ t) := by
  unfold Tel.bind
  apply EffectAtom.norm
  induction h generalizing θ with
  | done hm => exact .done ((Eff.mem_rawBind θ _ _).mpr (.inl ⟨_,hm,rfl,trivial⟩))
  | param h ih => exact .param (ih θ.up)
private theorem EffectAtom.signature {ns ps a l ix} {e : Eff} (h : e.mem (.name l ix)) :
    EffectAtom l ix (signatureTel ns ps a e) := by
  induction ns generalizing ps with
  | nil => exact .done h
  | cons n ns ih => cases ps with
    | nil => exact .done h
    | cons p ps => exact .param ih
private theorem EffectAtom.arguments {P B Ψ Q C Γ Φ ws t a e l r}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ ws t a e)
    (hm : EffectAtom l (.fixed r) t) : e.mem (.name l (.fixed r)) := by
  induction ws generalizing t with
  | nil => cases h; cases hm with | done hm => exact hm
  | cons v vs ih => cases h with
    | param ha hv hs => cases hm with
      | param hm => exact ih hs (hm.bind (Tel.argumentsEnv v))
/-- 利用者の操作の呼出しの効果は、操作の効果名の原子を継続の効果に含む。 -/
private theorem operation_effect {P B σ Eb q k μ o ts ixs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app (.op o ts ixs) ws) :
    ∃ Ψ R a b e od jx, ContTy P B σ Ψ R e k a b Eb none ∧ P.ops o = some od ∧
      e.mem (.name od.eff jx) := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,hsub,hk,_⟩ := h
  have closed := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  obtain ⟨caller,hcall⟩ := closed.read_values (.op o ts ixs) List.mem_cons_self
  obtain ⟨od,rs,hd,hix,hfit,inst⟩ := hcall.op_signature_ranges
  have hv' : q.view = .app (.op o ts (List.map RangeIx.fixed rs)) ws := by rw [←hix]; exact hv
  have closed' := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv'
  obtain ⟨result,effects,original,hle,cov⟩ := closed'.operation_call_all_ranges hd
  have hatom : EffectAtom od.eff (.fixed .top) (od.instTel rs) := by
    rw [od.sigR_instTel_top rs]
    exact EffectAtom.signature (by simp [Eff.mem,Eff.test,Eff.atoms])
  have hm := EffectAtom.arguments original (hatom.bind (typeEnvAt 0 ts []))
  obtain ⟨x,hx,hcx⟩ := cov.1 _ hm
  obtain ⟨jx,rfl⟩ := hcx.name_right
  exact ⟨Ψ,R,a,b,e,od,jx,hk,hd,hsub.1 _ hx⟩

/-- 継続の末尾の効果が組み込みの効果だけなら、利用者の操作には処理する枠があり、その節へ移る。 -/
theorem StateTyE.operation_progress_ranges {P B σ Eb q k μ o ts ixs ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.op o ts ixs) ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  by_cases hno : NoHandler k (.user o)
  · exfalso
    obtain ⟨Ψ,R,a,b,e,od,jx,hk,hd,hm⟩ := operation_effect hP hPB hB h hv
    obtain ⟨os,hos,hmem⟩ := hdecl.2.1 o od hd
    have hn : ∀ cap cs ix, Frame.handleF cap cs ∈ k → ¬ (handled P B cs).mem (.name od.eff ix) := by
      intro cap cs ix hf hh
      have hc := hno cap cs hf
      have hall : (os.map OpRef.user).all (handles cs) = false := by
        rw [Bool.eq_false_iff]; intro hall
        have := List.all_eq_true.mp hall (.user o) (List.mem_map.mpr ⟨o,hmem,rfl⟩)
        rw [hc] at this; cases this
      simp only [handled,effOps,hos,issuesSelected,Eff.mem,Eff.test,Eff.atoms] at hh
      revert hall hh
      cases os.map OpRef.user <;> simp
    obtain ⟨kx,hk',_⟩ := hk.name_end_ix hm hn
    obtain ⟨l,r,he,hnone,_⟩ := hEb.2 _ hk'
    cases he
    rw [hos] at hnone; cases hnone
  · obtain ⟨k1,cap,cs,k2,hsplit⟩ := SplitAt.of_not_noHandler hno
    obtain ⟨c,hc⟩ := findClause_of_handles hsplit.2.1
    have hrange := h.rangesClosed
    obtain ⟨Ψ,R,a,b,e,e1,hs,hq,_⟩ := h
    have hcode := hq.app_view_typed (hranges := hrange.1) hP hPB hB hs.wf hs.sorted hs.declared hv
    obtain ⟨caller,hcall⟩ := hcode.read_values (.op o ts ixs) List.mem_cons_self
    obtain ⟨od,rs,hd,hix,hfit,hi⟩ := hcall.op_signature_ranges
    obtain ⟨κ,hκ,_⟩ := hs.fresh
    exact ⟨_,_,.E_Op (rs := rs) (by rw [←hix]; exact hv) hsplit hc hκ⟩

/-- 空の範囲列の進行は一般の進行の系である。 -/
theorem StateTyE.operation_progress {P B σ Eb q k μ o ts ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.op o ts) ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' :=
  h.operation_progress_ranges hP hPB hdecl hB hEb hv

private theorem clauses_no_fail {P B Ψ Q C Γ Φ R eb cs t ec L}
    (h : HasTypeClausesQ P B Ψ Q C Γ Φ R eb cs t ec L) : handles cs .fail = false := by
  match h with
  | .nil => rfl
  | .cons hsig _ _ _ _ _ hcs =>
    have hn := hsig.ne_fail
    have ih := clauses_no_fail hcs
    simp only [handles,List.any_cons,Clause.op,Bool.or_eq_false_iff] at ih ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hn (beq_iff_eq.mp hb)),ih⟩
  | .consRanges _ _ _ _ _ _ _ hcs =>
    simpa [handles,Clause.op] using clauses_no_fail hcs
termination_by structural h

/-- どの枠も Fail を処理しない継続では、継続の効果の Fail は末尾の効果に残る。 -/
theorem ContTy.fail_end {P B σ Ψ R ε k a b Eb Re t}
    (h : ContTy P B σ Ψ R ε k a b Eb Re) (hf : ε.memFail t) (hn : NoHandler k .fail) :
    ∃ t', Eb.memFail t' := by
  induction h generalizing t with
  | K_Empty he _ => exact ⟨t,he.2 t hf⟩
  | K_Let _ _ _ _ _ ih | K_Mark _ _ ih | K_Update _ _ _ ih | K_Release _ _ _ _ _ ih | K_Drop _ _ _ ih =>
    exact ih hf (fun cap cs hm => hn cap cs (List.mem_cons_of_mem _ hm))
  | K_Sub _ _ _ _ ih => exact ih hf hn
  | K_Handle _ hc hb _ _ _ _ _ _ _ _ _ _ ih =>
    rcases (Eff.memFail_union_iff _ _ _).mp (hb.2 t hf) with hm | hm
    · exact ih (hc.2 t hm) (fun cap cs hm => hn cap cs (List.mem_cons_of_mem _ hm))
    · obtain ⟨x,hx,_⟩ := hm
      simp [handled,Eff.fails] at hx
  | K_Handle_Fail _ _ _ _ hcs _ _ _ _ _ _ _ _ _ =>
    exfalso
    have hh := hn _ _ List.mem_cons_self
    cases hcs
    simp [handles,Clause.op] at hh
  | K_Guard =>
    obtain ⟨x,hx,_⟩ := hf
    simp [Eff.empty,Eff.fails] at hx

/-- Fail を処理する枠は、Fail の一節だけを持つ。 -/
theorem ContTy.fail_clauses {P B σ Ψ R ε k a b Eb Re cap cs k1 k2}
    (h : ContTy P B σ Ψ R ε k a b Eb Re) (he : k = k1 ++ .handleF cap cs :: k2)
    (hh : handles cs .fail = true) : ∃ E body, cs = [.fail E body] := by
  induction h generalizing k1 with
  | K_Empty _ _ => cases k1 <;> simp at he
  | K_Sub _ _ _ _ ih => exact ih he
  | K_Handle _ _ _ _ hcs _ _ _ _ _ _ _ _ ih =>
    cases k1 with
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Frame.handleF.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
      rw [clauses_no_fail hcs] at hh; cases hh
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Handle_Fail _ _ _ _ hcs _ _ _ _ _ _ _ _ ih =>
    cases k1 with
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Frame.handleF.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
      cases hcs
      exact ⟨_,_,rfl⟩
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Let _ _ _ _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Mark _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Update _ _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Release _ _ _ _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Drop _ _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2
  | K_Guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    cases k1 with
    | nil => simp at he
    | cons f k1 =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih he.2

/-- 継続の末尾の効果が Fail を持たないので、raise には Fail を処理する枠があり、その節へ移る。 -/
theorem StateTyE.raise_progress {P B σ Eb q k μ t e0 ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.raise t e0) ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,hsub,hk,_⟩ := h
  have closed := hq.app_view_typed (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  have reg : CaptureContextRegular P [] [] := by
    constructor <;> (intro i a hi; cases hi)
  obtain ⟨t',r,ef,hf,args,_,_⟩ := closed.app_tel rfl hs.wf hs.sorted hs.declared reg
  obtain ⟨u,h0,_,_,_,core,relation⟩ := hf.inv_raise rfl
  cases Option.some.inj core
  obtain ⟨result,effects,original,_,_⟩ := relation.apply (by intro i a hi; cases hi) h0.toTel args
  have hlen := original.length
  rw [Tel.arity_toTel ⟨rfl,by simp⟩] at hlen
  obtain ⟨w,rfl⟩ : ∃ w, ws = [w] := List.length_eq_one_iff.mp hlen
  obtain ⟨_,_,hcov⟩ := closed.failure_call
  have hfail : e.memFail e0 := hsub.2 _ (hcov.2 _ ⟨e0.norm,by simp [Eff.singleFail,Eff.fails],Ty.norm_idem e0⟩)
  by_cases hno : NoHandler k .fail
  · obtain ⟨_,x,hx,_⟩ := hk.fail_end hfail hno
    rw [hEb.1] at hx; cases hx
  · obtain ⟨k1,cap,cs,k2,hsplit⟩ := SplitAt.of_not_noHandler hno
    obtain ⟨E,body,rfl⟩ := hk.fail_clauses hsplit.1 hsplit.2.1
    obtain ⟨κ,hκ,_⟩ := hs.fresh
    exact ⟨_,_,.E_OpFail hv hsplit hκ⟩

end
end Benitoite.Release.Refinement
