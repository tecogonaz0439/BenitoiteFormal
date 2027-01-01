import Benitoite.Release.Refinement.PathConditions
import Benitoite.Release.Refinement.ClosedCapture

/-! # guard の経路条件

腕の条件を弱める補題、旧規則の腕と照合、guard の真と偽の継続と状態の補題を置く。
-/

namespace Benitoite.Release.Refinement
variable {P : Program}
noncomputable section

abbrev BooleanTy : Ty := .base .boolean

theorem HasTypeArmsQ.weaken_conditions {P B Ψ Q C Γ Φ R obs arms a b e L Ξ}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF)
    (hf : ∀ p ∈ Φ, Entails [] .empty Γ.sortTable (Γ.facts ++ Ξ) p) :
    HasTypeArmsQ P B Ψ Q C Γ Ξ R obs arms a b e L := by
  have hh := h.shift_values (k := 0) (c := 0) hA hw (StoreTy.Extends.refl _)
    ⟨rfl,by intro i a hi; simpa only [shiftIndex_zero,id_eq,Ty.shiftV_zero] using hi⟩
    (LocalCtx.Shift.refl _) (Ξ := Ξ) (fun p hp => by rw [Pred.shiftV_zero]; exact hf p hp)
  simpa only [shiftIndex_zero,Arm.renameList_identity,Ty.shiftV_zero,Eff.shiftV_zero,
    id_eq,termBind_identity,Option.map_id,
    show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0)] using hh

theorem HasTypeArmsQ.plain_legacy {P B Ψ Q C Γ Φ R alts body arms a b e δ L}
    (hp : AltsTy P alts a δ)
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ δ) (liftMany δ.length Φ)
      (R.map (Ty.shiftV δ.length 0)) body (b.shiftV δ.length 0) (e.shiftV δ.length 0)
      (localExtend δ.length L))
    (hs : HasTypeArmsQ P B Ψ Q C Γ Φ R none arms a b e L) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R none (.mk alts none body :: arms) a b e L :=
  .plainEmpty hp (by intro p hp; cases hp) hb hs

theorem HasTypeArmsQ.guarded_legacy {P B Ψ Q C Γ Φ R alts guard body arms a b e δ L}
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF)
    (hp : AltsTy P alts a δ)
    (hg : HasTypeCQ P B Ψ Q C (hideConts (bindParams Γ δ)) (liftMany δ.length Φ)
      none guard BooleanTy Eff.empty (localExtend δ.length L))
    (hb : HasTypeCQ P B Ψ Q C (bindParams Γ δ) (liftMany δ.length Φ)
      (R.map (Ty.shiftV δ.length 0)) body (b.shiftV δ.length 0) (e.shiftV δ.length 0)
      (localExtend δ.length L))
    (hs : HasTypeArmsQ P B Ψ Q C Γ Φ R none arms a b e L) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R none (.mk alts (some guard) body :: arms) a b e L := by
  have ha : Ty.Annotation P C (hideConts (bindParams Γ δ)) (.refined BooleanTy .truth) := by
    refine ⟨⟨trivial,trivial,?_⟩,⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
    simp [BooleanTy,Ty.NotContCore,Ty.core]
  refine .guardedEmpty (p := .truth) hp (by intro p hp; cases hp) ha ?_ ?_ hs
  · exact .C_Sub₀ hg (.introduce₀ trivial .truth) (Eff.Covers.refl _ _ _)
      ha.wf ha.sorted ha.declared
  · exact hb.weaken_conditions hA hw
      (by intro p hp; exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))

theorem HasTypeCQ.match_legacy {P B Ψ Q C Γ Φ R v arms a b e L}
    (hv : HasTypeVQ P B Ψ Q C Γ Φ v a)
    (ha : HasTypeArmsQ P B Ψ Q C Γ Φ R none arms a b e L)
    (hd : Ty.Declared P C Γ a)
    (hx : Exhaustive P a (unguardedPats arms)) :
    HasTypeCQ P B Ψ Q C Γ Φ R (.match v arms) b e L :=
  .C_Match hv (by intro t ht; cases ht) ha hd hx

/-- Boolean の self を実際の結果で開く。整形式は値の真偽に依存しない。 -/
theorem Ty.Annotation.open_boolean {P C Γ p} (b : Bool)
    (ha : Ty.Annotation P C Γ (.refined BooleanTy p)) :
    Pred.WellFormed P C Γ (p.open (.boolean b)) := by
  let ν : ObservationEnv := openingEnv (some (.boolean b))
  have hs : Term.ImagesSorted (some BooleanTy :: Γ) Γ ν := by
    intro i a sort hi ht
    cases i with
    | zero =>
      cases Option.some.inj hi
      have he : sort = .boolean := (Option.some.inj ht).symm
      subst sort
      exact ⟨.boolean b,rfl,trivial,rfl⟩
    | succ i =>
      exact ⟨.var i,rfl,⟨a,hi,ht.ordinary⟩,a,hi,ht⟩
  have hr : Term.ImageReferences (some BooleanTy :: Γ) Γ ν := by
    intro i a hi ho t ht
    cases i with
    | zero => cases ht; trivial
    | succ i => cases ht; exact ⟨a,hi,ho⟩
  have hp : (p.open (.boolean b)).Sorted Γ none :=
    ha.sorted.2.map (Δ := Γ) (other := none) hs hr
  have hd := DeclarationImages.drop (P := P) (C := C) (Γ := Γ) (a := BooleanTy)
    (t := .boolean b) (by trivial) (by intro d ts h; cases h)
    (fun s hs => (Option.some.inj hs).symm)
    (fun h => absurd h (by simp [Ty.ObsFlexible, BooleanTy, Ty.observationType]))
  exact ⟨hp.wf_none,hp,ha.declared.2.map (other := none) hd⟩

/-- 閉じた契約が既にある入口。ソースの行の Annotation を追加で要求しない。 -/
theorem ClosureTy.capture_resolved_closed {P B Ψ R Rs Γ Φ cap body a e L ρ}
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (hb : HasTypeCQ P B Ψ Qempty [] Γ Φ Rs body a e L)
    (hl : CaptureLocals Ψ cap.env L ρ)
    (ht : Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy a) (cap.closeEff e))))
    (hR : cap.closeR Rs = R) (hr : ∀ r, Rs = some r → r.Declared P [] Γ) :
    ClosureTy P B Ψ [] R (.mk cap (body.resolveLocals ρ)) (cap.closeTy a) (cap.closeEff e) := by
  have hr' : ∀ r, R = some r → r.Declared P [] [] := by
    intro r hh
    cases hs : Rs with
    | none => simp [Capture.closeR,hs] at hR; rw [←hR] at hh; cases hh
    | some rs =>
      have he : cap.closeTy rs = r := by simpa [Capture.closeR,hs,hh] using hR
      rw [←he]; exact (hr rs hs).bind_values hc.substOk.declaration
  have hb' : HasTypeCQ P B Ψ Qempty [] (bindParams Γ []) (liftMany 0 Φ) Rs body a e L := by
    simpa only [bindParams,List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,liftMany_eq,
      show Pred.shiftV 0 0 = id from funext (fun p => p.shiftV_zero 0),
      show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),Option.map_id,List.map_id] using hb
  have hh := ClosureTy.mk (ss := []) (Rs := Rs) (a := a) (e := e) hc hb'
    (by simpa only [List.length_nil,upSubst_zero] using hl) rfl
    (by simp [TypeAnnotations]) (by simp [TypeAnnotations])
    (by simpa [Capture.closeRAt,Capture.closeR,Capture.closeTyAt,Capture.closeTy,upSubst_zero] using hR)
    (by simpa only [List.map_nil,List.length_nil,bindParams,List.reverse_nil,List.nil_append,Capture.closeTyAt,Capture.closeTy,upSubst_zero]
        using (show Ty.Annotation P [] [] (cap.closeTy a) from ⟨ht.wf.1,ht.sorted.1,ht.declared.1⟩))
    (by simpa only [List.map_nil,List.length_nil,bindParams,List.reverse_nil,List.nil_append,Capture.closeTyAt,Capture.closeEffAt,Capture.closeTy,Capture.closeEff,upSubst_zero] using ht)
    (by simpa only [bindParams,List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,
      show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),Option.map_id,List.map_id] using hr) hr'
  simpa only [List.map_nil,List.length_nil,Capture.closeTyAt,Capture.closeEffAt,Capture.closeTy,Capture.closeEff,upSubst_zero] using hh

theorem GuardBodyTy.input_annotation {P B Ψ R body input a e}
    (h : GuardBodyTy P B Ψ R body input a e) : Ty.Annotation P [] [] input := by
  cases h with
  | mk hc hg hb hl he ha hR hr => exact hc.substOk.annotation hg

theorem GuardBodyTy.result_annotation {P B Ψ R body input a e}
    (h : GuardBodyTy P B Ψ R body input a e) :
    Ty.Annotation P [] [] (.dependentFn (.done a e)) := by
  cases h with
  | mk hc hg hb hl he ha hR hr => exact ha

/-- 値の結果型から guard の真の条件を導き、本体の捕捉へ足す。 -/
theorem GuardBodyTy.of_true {P B Ψ R body input a e}
    (h : GuardBodyTy P B Ψ R body input a e)
    (hv : HasTypeV P B Ψ [] [] [] (.const (.boolean true)) input) :
    ClosureTy P B Ψ [] R body a e := by
  match h with
  | .mk (p := p) (cap := cap) hc hg hb hl hcode ha hR hr =>
    let q := predBind (upValues (valEnv cap.env).values) p
    have hg' := hc.substOk.raw_bool_annotation hg
    have he : cap.closeTy (.refined BooleanTy p) = (Ty.refined BooleanTy q).norm := by
      simp only [Capture.closeTy,substTyValues,Ty.bind,Ty.rawBind,Ty.norm]
      rfl
    rw [he] at hv
    have hv' := HasTypeVQ.V_Sub₀ hv (.convert (Ty.norm_idem _)) hg'.wf hg'.sorted hg'.declared
    have hfact : Ctx.Derives P B Ψ Qempty [] [] [] (q.open (.boolean true)) := by
      obtain ⟨ws, hws, hall⟩ := Ctx.Derives.collect (f := fun r => r)
        (ps := (q.open (.boolean true)).conjuncts) (fun r hr => by
          rw [Pred.open,Pred.conjuncts_bind] at hr
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
          exact hv'.facts rfl s (by
            rw [Ty.assume_refined (by simp [BooleanTy,Ty.Ordinary,Ordinary,Ty.core])]
            exact List.mem_append_right _ hs))
      exact ⟨ws, hws, Entails.of_conjuncts hall⟩
    have hp : Ctx.Derives P B Ψ Qempty [] [] [] (predBind (valEnv cap.env).values (p.open (.boolean true))) := by
      rw [predBind_open_of_some _ p (.boolean true) (.boolean true) rfl]
      exact hfact
    have hcap := hc.addDerived (hg.open_boolean true) hp
    have hh := ClosureTy.capture_resolved_closed hcap hb hl ha hR hr
    rwa [←hcode] at hh

private theorem ContTy.guard_true_inv {P B σ Ψ R ε ks input b Eb Re a}
    (h : ContTy P B σ Ψ R ε ks input b Eb Re) {v cap arms next body k}
    (hframes : ks = .guardF v cap arms next body :: k)
    (hv : HasTypeV P B Ψ [] [] [] (.const (.boolean true)) a)
    (hle : Ty.ScopedLe P B [] [] [] a input) :
    ∃ R' ε' t e, ClosureTy P B Ψ [] R' body t e ∧ Eff.Sub e ε' ∧
      ContTy P B σ Ψ R' ε' k t b Eb Re := by
  match h with
  | .K_Guard hc hv' ho har hl hea hr hx hev hR hat het hb he hp hk had =>
    cases hframes
    have hi := hb.input_annotation
    exact ⟨_,_,_,_,hb.of_true (.V_SubS hv hle hi.wf hi.sorted hi.declared),he,hk⟩
  | .K_Sub hk hsub hvs hs => exact hk.guard_true_inv hframes hv (hle.trans (.intro hsub hvs hs))
  | .K_Empty .. | .K_Let .. | .K_Mark .. | .K_Update .. | .K_Release .. |
    .K_Handle .. | .K_Handle_Fail .. | .K_Drop .. => cases hframes
termination_by structural h

theorem ContTy.guard_true {P B σ Ψ R ε v cap arms next body k input b Eb Re a}
    (h : ContTy P B σ Ψ R ε (.guardF v cap arms next body :: k) input b Eb Re)
    (hv : HasTypeV P B Ψ [] [] [] (.const (.boolean true)) a)
    (hle : Ty.ScopedLe P B [] [] [] a input) :
    ∃ R' ε' t e, ClosureTy P B Ψ [] R' body t e ∧ Eff.Sub e ε' ∧
      ContTy P B σ Ψ R' ε' k t b Eb Re := h.guard_true_inv rfl hv hle

private theorem ContTy.guard_false_inv {P B σ Ψ R ε ks input b Eb Re}
    (h : ContTy P B σ Ψ R ε ks input b Eb Re) {v cap arms next body k}
    (hframes : ks = .guardF v cap arms next body :: k) :
    ∃ R' ε' t e,
      (∃ vs, v = closeVal cap vs ∧ ClosureTy P B Ψ [] R' (.mk cap (.match vs arms)) t e) ∧
      Eff.Sub e ε' ∧ ContTy P B σ Ψ R' ε' k t b Eb Re ∧ MatchPrefix v arms next := by
  match h with
  | .K_Guard hc hv ho har hl hea hr hx hev hR hat het hb he hp hk had =>
    cases hframes
    have ha := hb.result_annotation
    rw [←hat,←het] at ha
    have hh := ClosureTy.capture_resolved_closed hc (.C_Match hv ho har (hv.declared_capture hc.declared) hx) hl ha hR hr
    simp only [Comp.resolveLocals,HasTypeVQ.resolve_id hv,←hea] at hh
    rw [hat,het] at hh
    exact ⟨_,_,_,_,⟨_,hev,hh⟩,he,hk,hp⟩
  | .K_Sub hk .. => exact hk.guard_false_inv hframes
  | .K_Empty .. | .K_Let .. | .K_Mark .. | .K_Update .. | .K_Release .. |
    .K_Handle .. | .K_Handle_Fail .. | .K_Drop .. => cases hframes
termination_by structural h

theorem ContTy.guard_false {P B σ Ψ R ε v cap arms next body k input b Eb Re}
    (h : ContTy P B σ Ψ R ε (.guardF v cap arms next body :: k) input b Eb Re) :
    ∃ R' ε' t e,
      (∃ vs, v = closeVal cap vs ∧ ClosureTy P B Ψ [] R' (.mk cap (.match vs arms)) t e) ∧
      Eff.Sub e ε' ∧ ContTy P B σ Ψ R' ε' k t b Eb Re ∧ MatchPrefix v arms next :=
  h.guard_false_inv rfl

private def Comp.isRet : Comp → Bool
  | .ret _ => true
  | _ => false

private theorem Closure.isRet_view (q : Closure) : q.view.isRet = q.code.isRet := by
  cases q with
  | mk cap code => cases code <;> rfl

private theorem Comp.isRet_resolve (m : Comp) (ρ : Nat → LocalRef) :
    (m.resolveLocals ρ).isRet = m.isRet := by
  cases m <;> rfl

private theorem closeVal_const_subst {cap : Capture} {v : Val} {c : Const}
    (h : closeVal cap v = .const c) : v.subst cap.env = .const c := by
  cases v <;> simp only [closeVal,Val.subst] at h ⊢ <;> first | exact h | cases h

/-- return の実際の定数を、開始の閉包の最終の結果型で型付ける。 -/
theorem ClosureTy.ret_const {P B Ψ R q a e c}
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hq : ClosureTy P B Ψ [] R q a e) (hranges : q.RangesClosed) (hv : q.view = .ret (.const c)) :
    HasTypeV P B Ψ [] [] [] (.const c) a := by
  generalize hps : ([] : List Ty) = ps at hq
  cases hq with
  | mk hc hb hl hcode hss hcs hR ha hae hrs hrd =>
    rename_i ss cap code0 code Γ Φ Rs as es L ρ
    have hs : ss = [] := List.map_eq_nil_iff.mp hps.symm
    subst ss
    simp only [List.length_nil,bindParams,List.reverse_nil,List.map_nil,List.nil_append,
      liftMany_eq,Ty.shiftV_zero,Capture.closeTyAt,Capture.closeEffAt,Capture.closeRAt,upSubst_zero,
      show Ty.shiftV 0 0 = id from funext (fun t => t.shiftV_zero 0),
      show Pred.shiftV 0 0 = id from funext (fun p => p.shiftV_zero 0),
      Option.map_id,List.map_id] at hb ⊢
    subst code
    have htag : code0.isRet = true := by
      have hh := congrArg Comp.isRet hv
      rw [Closure.isRet_view,Closure.code,Comp.isRet_resolve] at hh
      exact hh
    cases code0 <;> try cases htag
    rename_i v
    have ht := hb.ret_value rfl
    simp only [Comp.resolveLocals,Closure.view,Closure.code,Closure.capture,HasTypeVQ.resolve_id ht] at hv
    have hv' := Comp.ret.inj hv
    have hh := ht.subst hA hw hranges.1.env_scope hc.substOk
      (fun p hp => hc.conditions p (List.mem_append_right _ hp))
    rw [closeVal_const_subst hv'] at hh
    exact hh

theorem StateTyR.guard_true {P B σ Eb A q v cap arms next body k μ}
    (hA : Builtins.SubstitutionAssumptions P B)
    (h : StateTyR P B σ Eb A (.run q (.guardF v cap arms next body :: k) μ))
    (hv : q.view = .ret (.const (.boolean true))) :
    StateTyR P B σ Eb A (.run body k μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμc,hranges⟩ := h
  have ht := hq.ret_const hA hs.wf hranges.1 hv
  obtain ⟨R',ε',t,e',hb,hsub,hk'⟩ := hk.guard_true ht .refl
  have hf := hk.adequate _ List.mem_cons_self
  have hc := hkc _ List.mem_cons_self
  exact ⟨Ψ,R',t,b,ε',e',hs,hb,hsub,hk',hf.2.2.2,hc.2.2.2,
    (fun f hh => hkc f (List.mem_cons_of_mem _ hh)),hμc,
    ⟨hranges.2.1.head.2.2.2,hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.guard_true` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.guard_true {P B σ Eb q v cap arms next body k μ}
    (hA : Builtins.SubstitutionAssumptions P B)
    (h : StateTyE P B σ Eb (.run q (.guardF v cap arms next body :: k) μ))
    (hv : q.view = .ret (.const (.boolean true))) :
    StateTyE P B σ Eb (.run body k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.guard_true hA h hv)

theorem StateTyR.guard_false {P B σ Eb A q v cap arms next body k μ}
    (h : StateTyR P B σ Eb A (.run q (.guardF v cap arms next body :: k) μ))
    (_hv : q.view = .ret (.const (.boolean false))) :
    StateTyR P B σ Eb A (.matchRun v cap arms next k μ) := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,he,hk,had,hcl,hkc,hμc,hranges⟩ := h
  obtain ⟨R',ε',t,e',hb,hsub,hk',hp⟩ := hk.guard_false
  have hf := hk.adequate _ List.mem_cons_self
  have hc := hkc _ List.mem_cons_self
  exact ⟨Ψ,R',t,b,ε',e',hs,hb,hsub,hk',hf.1,hf.2.1,hp,hc.1,hf.2.2.1,
    ⟨hc.2.1,hc.2.2.1⟩,(fun f hh => hkc f (List.mem_cons_of_mem _ hh)),hμc,
    ⟨hranges.2.1.head.1,hranges.2.1.head.2.1,hranges.2.1.head.2.2.1,
      hranges.2.1.tail,hranges.2.2⟩⟩

/-- 結果型を固定した `StateTyR.guard_false` から、結果型を存在量化した形を得る。 -/
theorem StateTyE.guard_false {P B σ Eb q v cap arms next body k μ}
    (h : StateTyE P B σ Eb (.run q (.guardF v cap arms next body :: k) μ))
    (_hv : q.view = .ret (.const (.boolean false))) :
    StateTyE P B σ Eb (.matchRun v cap arms next k μ) := by
  obtain ⟨A, h⟩ := h.exists_result
  exact StateTyR.toE (StateTyR.guard_false h _hv)

theorem Ty.LeQ.under_params {Γ Φ a b} (h : Ty.LeQ P L A Γ Φ a b) (ps : List Ty) :
    Ty.LeQ P L (A.shiftV ps.length 0) (bindParams Γ ps) (liftMany ps.length Φ) (a.shiftV ps.length 0)
      (b.shiftV ps.length 0) := by
  have hm := ShiftMap.outer Γ ps
  have hh := h.rawBind (renEnv (shiftIndex ps.length 0))
    (hm.transport (fun p hp => (Entails.hyp (List.mem_append_right _ hp)).under_params ps))
    (B := A.shiftV ps.length 0) (by rw [ResultScope.rawBind_renEnv_shiftIndex]; exact ScopeLe.refl _)
  change Ty.LeQ P L (A.shiftV ps.length 0) (bindParams Γ ps) (liftMany ps.length Φ)
    (renameTy (shiftIndex ps.length 0) a) (renameTy (shiftIndex ps.length 0) b) at hh
  rwa [renameTy_shiftIndex] at hh

/-- 全腕の期待型と効果を拡大する。追加した経路条件も同じ導出で読む。範囲の主張の列は腕の束縛の下へずらす。 -/
theorem HasTypeArmsQ.sub_result {P B Ψ Q C Γ Φ R obs arms a b e L b' e'}
    (hA : Builtins.ValueAssumptions P B) (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L)
    (hle : Ty.ScopedLe P B C Γ Φ b b') (he : Eff.Covers Γ Φ e' e) (ha : Ty.Annotation P C Γ b') :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b' e' L := by
  match h with
  | .nil _ => exact .nil ha
  | .plain (δ := δ) (alts := alts) (links := links) hp hvf hfw hw hb hs =>
    have hlem := hle.weaken_mem (Ξ := pathFacts obs (matchedTests alts) ++ Φ)
      (fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_right _ h))
    have hlee := hle.weaken_mem (Ξ := pathFacts obs (excludedTests alts) ++ Φ)
      (fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_right _ h))
    have ha' := (ShiftMap.outer Γ δ).annotation ha
    have hbody := (hlem.under_params hA δ).weaken_mem
      (Ξ := fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ))
      (fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_right _ h))
    exact .plain hp hvf hfw hw (.C_SubS hb hbody (he.shiftV _ _)
      ha'.wf ha'.sorted ha'.declared) (hs.sub_result hA hlee he ha)
  | .guarded (δ := δ) (alts := alts) (p := p) (links := links) hp hvf hfw hw hgp hg hb hs =>
    have hlem := hle.weaken_mem (Ξ := pathFacts obs (matchedTests alts) ++ Φ)
      (fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_right _ h))
    have hbody := (hlem.under_params hA δ).weaken_mem
      (Ξ := p.open (.boolean true) :: (fieldFacts δ.length obs links ++ liftMany δ.length (pathFacts obs (matchedTests alts) ++ Φ)))
      (fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) fun h =>
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    have ha' := (ShiftMap.outer Γ δ).annotation ha
    exact .guarded hp hvf hfw hw hgp hg (.C_SubS hb hbody (he.shiftV _ _) ha'.wf ha'.sorted ha'.declared)
      (hs.sub_result hA hle he ha)
termination_by structural h

theorem HasTypeArmsQ.normal_result {P B Ψ Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) :
    HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b.norm e L := by
  match h with
  | .nil ha => exact .nil ha.norm
  | .plain hp hvf hfw hw hb hs =>
    exact .plain hp hvf hfw hw (by simpa only [Ty.norm_shiftV] using hb.C_Normal) hs.normal_result
  | .guarded hp hvf hfw hw hgp hg hb hs =>
    exact .guarded hp hvf hfw hw hgp hg (by simpa only [Ty.norm_shiftV] using hb.C_Normal) hs.normal_result
termination_by structural h

end
end Benitoite.Release.Refinement
