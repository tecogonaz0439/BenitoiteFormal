import Benitoite.Release.Refinement.CaptureRegularityAnnotations

/-! # 捕捉の効果の注釈

束縛・依存列・関数の結果・失敗の節の効果の注釈と、ハンドラと束縛の不変条件の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-- let の前半と、後半を保持する一束縛の閉包に、元の全体効果を供給する。 -/
theorem capture_let_effect_annotations {P B Ψ R Rs Γ Φ cap m a b e L}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hm : HasTypeCQ P B Ψ Qempty [] Γ Φ Rs m a e L)
    (ha : Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy b) (cap.closeEff e)))) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy a) (cap.closeEff e))) ∧
    Ty.Annotation P [] (bindParams [] [cap.closeTy a])
      (.dependentFn (.done (cap.closeTyAt 1 (b.shiftV 1 0)) (cap.closeEffAt 1 (e.shiftV 1 0)))) := by
  have hm := capture_comp_annotation hw hs hd hc hm
  constructor
  · exact ⟨⟨hm.wf, ha.wf.2⟩, ⟨hm.sorted, ha.sorted.2⟩, ⟨hm.declared, ha.declared.2⟩⟩
  · have hh := (ShiftMap.outerValue [] (some ((cap.closeTy a).shiftV 1 0))).annotation ha
    simpa only [Capture.closeTyAt, Capture.closeEffAt, Capture.closeTy, Capture.closeEff,
      Ty.bind_shiftV_values, Eff.bind_shiftV_values, Ty.shiftV, Tel.shiftV,
      bindParams, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, List.append_nil, List.length_cons, List.length_nil] using hh

theorem capture_tel_annotation {P B Ψ R Γ Φ cap t}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (ha : Ty.Annotation P [] Γ (.dependentFn t)) :
    Ty.Annotation P [] [] (.dependentFn (cap.closeTel t)) :=
  hc.substOk.telAnnotation ha

theorem capture_function_result_effect {P B Ψ R Γ Φ cap ns ps r e}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (ha : Ty.Annotation P [] Γ (.fn ns ps r e)) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy r) (cap.closeEff e))) := by
  have hh := hc.substOk.annotation ha
  exact ⟨⟨hh.wf.2.2.1, hh.wf.2.2.2⟩, hh.sorted.2, hh.declared.2⟩

/-- 保存する継続の潜在効果は、失敗節の既存の行注釈から供給する。 -/
theorem HasFailureClause.capture_result_effect {P B Ψ cap Γ Φ R Rs E t ec h L}
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (hf : HasFailureClause P B Ψ Qempty [] Γ Φ E Rs h t ec L) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff ec))) := by
  cases hf with
  | one _ ht he _ =>
    have hrow := he ec List.mem_cons_self
    exact hc.substOk.telAnnotation (t := .done _ _)
      ⟨⟨ht.wf, hrow.wf.2.2.2⟩, ⟨ht.sorted, hrow.sorted.2.2⟩,
        ⟨ht.declared, hrow.declared.2.2⟩⟩

private theorem cover_close {Γ Φ outer inner} (cap : Capture) (h : Eff.Covers Γ Φ outer inner) :
    Eff.Covers [] [] (cap.closeEff outer) (cap.closeEff inner) := h.bind (valEnv cap.env)

/-- 外側の注釈・被覆・内側の結果の注釈から、内側の閉じた done の注釈を得る。 -/
theorem done_inner {P cap Γ Φ a b outer inner}
    (ha : Ty.Annotation P [] [] (.dependentFn (.done a (Capture.closeEff cap outer))))
    (hb : Ty.Annotation P [] [] b) (hc : Eff.Covers Γ Φ outer inner) :
    Ty.Annotation P [] [] (.dependentFn (.done b (Capture.closeEff cap inner))) := by
  have h1 : Ty.Annotation P [] [] (.dependentFn (.done b (Capture.closeEff cap outer))) :=
    ⟨⟨hb.wf, ha.wf.2⟩, ⟨hb.sorted, ha.sorted.2⟩, ⟨hb.declared, ha.declared.2⟩⟩
  exact done_annotation_of_covers h1 (cover_close cap hc) (Eff.norm_idem _)

/-- C_Sub/C_Eff/C_Normal を通す .handle の逆転。 -/
theorem handle_inv {P B Ψ Q C Γ Φ Rs code m h a e L}
    (hm : HasTypeCQ P B Ψ Q C Γ Φ Rs code a e L) (hcode : code = .handle m h) :
    (∃ t εm ε, HasTypeCQ P B Ψ Q C Γ Φ Rs m t εm L ∧
      Eff.Sub εm (Eff.union ε (handled P B h)) ∧
      HasTypeClausesQ P B Ψ Q C Γ Φ Rs εm h t ε L ∧
      Eff.Covers Γ Φ e ε ∧ Ty.ScopedLe P B C Γ Φ t a) ∨
    (∃ t E eb rest ec, HasTypeCQ P B Ψ Q C Γ Φ Rs m t eb L ∧
      Eff.Sub eb (Eff.union (Eff.singleFail E) rest) ∧ NoFail Q rest ∧
      HasFailureClause P B Ψ Q C Γ Φ E Rs h t ec L ∧
      Eff.Covers Γ Φ e (Eff.union rest ec) ∧ Ty.ScopedLe P B C Γ Φ t a) := by
  match hm with
  | .C_Handle hb hsub hcl =>
    cases hcode
    exact .inl ⟨_, _, _, hb, hsub, hcl, Eff.Covers.refl _ _ _, .ofLe .refl⟩
  | .C_Handle_Fail hb hsub hn hf =>
    cases hcode
    exact .inr ⟨_, _, _, _, _, hb, hsub, hn, hf, Eff.Covers.refl _ _ _, .ofLe .refl⟩
  | .C_Normal hh =>
    rcases handle_inv hh hcode with ⟨t, εm, ε, h1, h2, h3, h4, h5⟩ | ⟨t, E, eb, rest, ec, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨t, εm, ε, h1, h2, h3, h4, h5.trans_le (.convert (Ty.norm_idem _).symm)⟩
    · exact .inr ⟨t, E, eb, rest, ec, h1, h2, h3, h4, h5, h6.trans_le (.convert (Ty.norm_idem _).symm)⟩
  | .C_Sub hh hle hcov _ _ _ hvs hsub =>
    rcases handle_inv hh hcode with ⟨t, εm, ε, h1, h2, h3, h4, h5⟩ | ⟨t, E, eb, rest, ec, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨t, εm, ε, h1, h2, h3, hcov.trans h4, h5.trans (.intro hle hvs hsub)⟩
    · exact .inr ⟨t, E, eb, rest, ec, h1, h2, h3, h4, hcov.trans h5, h6.trans (.intro hle hvs hsub)⟩
  | .C_Eff hh hcov =>
    rcases handle_inv hh hcode with ⟨t, εm, ε, h1, h2, h3, h4, h5⟩ | ⟨t, E, eb, rest, ec, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨t, εm, ε, h1, h2, h3, hcov.trans h4, h5⟩
    · exact .inr ⟨t, E, eb, rest, ec, h1, h2, h3, h4, hcov.trans h5, h6⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_Let .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. |
    .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hcode
termination_by structural hm

/-- 実際の E_Handle の前の状態: run q k μ を型付けし q.view = .handle のとき、
ClosureTy の全体効果の注釈だけから、本体の結果と行の閉じた注釈と節の行の注釈を得る。 -/
theorem e_handle_supply {P B Ψ R q m h a e1}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hq : ClosureTy P B Ψ [] R q a e1) (hv : q.view = .handle m h) :
    ∃ cap Γ Φ Rs m0 h0 L ρ, q = .mk cap (Comp.handle m0 h0 |>.resolveLocals ρ) ∧
      CaptureOk P B Ψ R Γ Φ cap ∧ CaptureLocals Ψ cap.env L ρ ∧
      ((∃ t εm ε, HasTypeCQ P B Ψ Benitoite.Release.Qempty [] Γ Φ Rs m0 t εm L ∧
          Eff.Sub εm (Eff.union ε (handled P B h0)) ∧
          HasTypeClausesQ P B Ψ Benitoite.Release.Qempty [] Γ Φ Rs εm h0 t ε L ∧
          Eff.Covers [] [] e1 (cap.closeEff ε) ∧
          Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff ε))) ∧
          Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff εm)))) ∨
       (∃ t E eb rest ec, HasTypeCQ P B Ψ Benitoite.Release.Qempty [] Γ Φ Rs m0 t eb L ∧
          Eff.Sub eb (Eff.union (Eff.singleFail E) rest) ∧ NoFail Benitoite.Release.Qempty rest ∧
          HasFailureClause P B Ψ Benitoite.Release.Qempty [] Γ Φ E Rs h0 t ec L ∧
          Eff.Covers [] [] e1 (cap.closeEff (Eff.union rest ec)) ∧
          Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff ec))) ∧
          Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff eb))))) := by
  have hann := hq.annotation
  simp only [bindParams, List.reverse_nil, List.map_nil, List.nil_append] at hann
  obtain ⟨cap, Γ, Φ, Rs, code0, as, es, L, ρ, rfl, hc, hb, hL, hR, rfl, rfl, hrs⟩ := hq.open_zero
  have hform : ∃ m0 h0, code0 = .handle m0 h0 := by
    cases code0
    case handle => exact ⟨_, _, rfl⟩
    case checkAt _ _ _ bs _ _ _ =>
      exfalso; cases bs <;> (simp only [Comp.resolveLocals] at hv; injection hv)
    all_goals (exfalso; simp only [Comp.resolveLocals] at hv; injection hv)
  obtain ⟨m0, h0, rfl⟩ := hform
  refine ⟨cap, Γ, Φ, Rs, m0, h0, L, ρ, rfl, hc, hL, ?_⟩
  rcases handle_inv hb rfl with ⟨t, εm, ε, h1, h2, h3, h4, _⟩ | ⟨t, E, eb, rest, ec, h1, h2, h3, h4, h5, _⟩
  · have ha := capture_comp_annotation hw hs hd hc h1
    have hε := done_inner hann ha h4
    exact .inl ⟨t, εm, ε, h1, h2, h3, cover_close cap h4, hε, capture_handle_body_annotation hε h2⟩
  · have hec := h4.capture_result_effect hc
    exact .inr ⟨t, E, eb, rest, ec, h1, h2, h3, h4, cover_close cap h5, hec,
      capture_failure_body_annotation hc h4 h3 h2⟩

private theorem let_inv {P B Ψ Q C Γ Φ Rs code m n a e L}
    (hm : HasTypeCQ P B Ψ Q C Γ Φ Rs code a e L) (hcode : code = .letIn m n) :
    ∃ a0 b ε, HasTypeCQ P B Ψ Q C Γ Φ Rs m a0 ε L ∧
      HasTypeCQ P B Ψ Q C (Γ.extend a0) (Φ.map Pred.lift) (Rs.map (Ty.shiftV 1 0))
        n (b.shiftV 1 0) (Eff.shiftV 1 0 ε) (localExtend 1 L) ∧
      Ty.Declared P C Γ b ∧ HasTypeCQ P B Ψ Q C Γ Φ Rs (.letIn m n) b ε L ∧
      Eff.Covers Γ Φ e ε ∧ Ty.ScopedLe P B C Γ Φ b a := by
  match hm with
  | hh@(.C_Let h1 h2 h3) =>
    cases hcode
    exact ⟨_, _, _, h1, h2, h3, hh, Eff.Covers.refl _ _ _, .ofLe .refl⟩
  | .C_Normal hh =>
    obtain ⟨a0, b, ε, h1, h2, h3, h4, h5, h6⟩ := let_inv hh hcode
    exact ⟨a0, b, ε, h1, h2, h3, h4, h5, h6.trans_le (.convert (Ty.norm_idem _).symm)⟩
  | .C_Sub hh hle hcov _ _ _ hvs hsub =>
    obtain ⟨a0, b, ε, h1, h2, h3, h4, h5, h6⟩ := let_inv hh hcode
    exact ⟨a0, b, ε, h1, h2, h3, h4, hcov.trans h5, h6.trans (.intro hle hvs hsub)⟩
  | .C_Eff hh hcov =>
    obtain ⟨a0, b, ε, h1, h2, h3, h4, h5, h6⟩ := let_inv hh hcode
    exact ⟨a0, b, ε, h1, h2, h3, h4, hcov.trans h5, h6⟩
  | .C_BuilderLet .. | .C_BuilderOp .. | .C_Return .. | .C_App .. |
    .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. | .C_Use .. |
    .C_Handle .. | .C_Handle_Fail .. |
    .C_Resume .. | .C_ResumeL .. | .C_ResumeNorm .. | .C_ResumeLNorm .. | .C_Meth .. | .C_MethR .. |
    .C_External .. | .C_IssuePathBases .. | .C_CheckAt .. => cases hcode
termination_by structural hm

theorem ContTy.return_wf {P B σ Ψ R ε k a b Eb Re} (h : ContTy P B σ Ψ R ε k a b Eb Re)
    (hRe : Re = none) : ∀ r, R = some r → r.WF 0 0 0 := by
  induction h with
  | K_Empty => subst hRe; intro r hr; cases hr
  | K_Mark _ ha _ => intro r hr; cases hr; exact ha.wf
  | K_Update | K_Guard => intro r hr; cases hr
  | K_Let _ _ _ _ _ ih | K_Release _ _ _ _ _ ih | K_Drop _ _ _ ih | K_Sub _ _ _ _ ih => exact ih hRe
  | K_Handle _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hRe
  | K_Handle_Fail _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hRe

/-- 実際の E_Let の一歩。前半は広げた全体効果で、後半は一束縛の閉包で型付ける。 -/
theorem e_let_post {P B σ Ψ R q m n a e1 e k b Eb}
    (hA : Builtins.ValueAssumptions P B) (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hq : ClosureTy P B Ψ [] R q a e1) (hsub : Eff.Sub e1 e)
    (hk : ContTy P B σ Ψ R e k a b Eb none)
    (hv : q.view = .letIn m n) (had : (Closure.mk q.capture n).Adequate σ) :
    ∃ a' e1', ClosureTy P B Ψ [] R (.mk q.capture m) a' e1' ∧ Eff.Sub e1' e ∧
      ContTy P B σ Ψ R e (.letF (.mk q.capture n) :: k) a' b Eb none := by
  have hann := hq.annotation
  simp only [bindParams, List.reverse_nil, List.map_nil, List.nil_append] at hann
  obtain ⟨cap, Γ, Φ, Rs, code0, as, es, L, ρ, rfl, hc, hb, hL, hR, rfl, rfl, hrs⟩ := hq.open_zero
  have hform : ∃ m0 n0, code0 = .letIn m0 n0 := by
    cases code0
    case letIn => exact ⟨_, _, rfl⟩
    case checkAt _ _ _ bs _ _ _ =>
      exfalso; cases bs <;> (simp only [Comp.resolveLocals] at hv; injection hv)
    all_goals (exfalso; simp only [Comp.resolveLocals] at hv; injection hv)
  obtain ⟨m0, n0, rfl⟩ := hform
  simp only [Comp.resolveLocals] at hv
  injection hv with hv1 hv2
  subst hv1; subst hv2
  obtain ⟨a0, c, ε, h1, h2, hdc, hlet, hcov, hle⟩ := let_inv hb rfl
  have hle' : Ty.ScopedLe P B [] [] [] (cap.closeTy c) (cap.closeTy as) := hc.closeLe hA hle
  have hcc := capture_comp_annotation hw hs hd hc hlet
  have hup : Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy c) (cap.closeEff es))) :=
    ⟨⟨hcc.wf, hann.wf.2⟩, ⟨hcc.sorted, hann.sorted.2⟩, ⟨hcc.declared, hann.declared.2⟩⟩
  -- 前半を全体効果へ広げる
  have h1' : HasTypeCQ P B Ψ Benitoite.Release.Qempty [] Γ Φ Rs m0 a0 es L := .C_Eff h1 hcov
  have h2' := HasTypeCQ.C_Eff h2 (hcov.shiftV 1 0 (Δ := Γ.extend a0) (Ψ := Φ.map Pred.lift))
  obtain ⟨hfront, hback⟩ := capture_let_effect_annotations hw hs hd hc h1' hup
  have hq1 := ClosureTy.capture_resolved_closed hc h1' hL hfront hR hrs
  have hopen := open_comp_annotation hw hs hd hc.contextRegular h1
  have hclosea := capture_comp_annotation hw hs hd hc h1
  have hRw := hk.return_wf rfl
  have hRid : R.map (Ty.shiftV 1 0) = R := by
    cases R with
    | none => rfl
    | some r => simp only [Option.map_some]; rw [Ty.shiftV_of_wf_zero (hRw r rfl)]
  have hrc : cap.closeRAt 1 (Rs.map (Ty.shiftV 1 0)) = R := by
    rw [←hRid]
    subst hR
    cases Rs with
    | none => rfl
    | some r0 =>
      simp only [Capture.closeRAt, Capture.closeR, Option.map_some, Capture.closeTyAt, Capture.closeTy]
      congr 1
      exact Ty.bind_shiftV_values r0 1 cap.env
  have hbody := ClosureTy.mk (ss := [a0]) (Rs := Rs.map (Ty.shiftV 1 0)) (a := c.shiftV 1 0)
    (e := Eff.shiftV 1 0 es) (L := localExtend 1 L) hc
    (by simpa only [bindParams_single, List.length_cons, List.length_nil, Nat.zero_add, liftMany_one] using h2')
    (by simpa only [List.length_cons, List.length_nil, Nat.zero_add] using hL.localExtend hw) rfl
    (by intro t ht; cases List.mem_singleton.mp ht; exact hopen)
    (by intro t ht; cases List.mem_singleton.mp (by simpa using ht); exact hclosea)
    hrc
    (by simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add] using
      (show Ty.Annotation P [] (bindParams [] [cap.closeTy a0]) (cap.closeTyAt 1 (c.shiftV 1 0)) from
        ⟨hback.wf.1, hback.sorted.1, hback.declared.1⟩))
    (by simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add] using hback)
    (by
      intro r hr
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact (ShiftMap.outerValue Γ (some (a0.shiftV 1 0))).declared (hrs r0 h0))
    (by
      intro r hr
      have hd0 : r.Declared P [] [] := by
        cases hx : Rs with
        | none => simp [Capture.closeR, hx] at hR; rw [←hR] at hr; cases hr
        | some rs =>
          have he : cap.closeTy rs = r := by simpa [Capture.closeR, hx, hr] using hR
          rw [←he]; exact (hrs rs hx).bind_values hc.substOk.declaration
      have := (ShiftMap.outerValue [] (some ((cap.closeTy a0).shiftV 1 0))).declared hd0
      rw [Ty.shiftV_of_wf_zero (hRw r hr)] at this
      simpa [Ctx.extend, bindParams] using this)
  have h3 := Ty.bind_shiftV_values c 1 cap.env
  have h4 := Eff.bind_shiftV_values es 1 cap.env
  have hbody' := hbody
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add,
    Capture.closeTyAt, Capture.closeEffAt, h3, h4] at hbody'
  conv at hbody' => arg 5; rw [←hRid]
  exact ⟨_, _, hq1, hsub, ContTy.K_Let hbody' had ⟨hclosea.wf, hclosea.sorted, hclosea.declared⟩ hsub (.K_SubS hk hle')⟩
theorem split_fail_annotated {P B σ Ψ R ε k a b Eb Re cap E0 body k1 k2}
    (h : ContTy P B σ Ψ R ε k a b Eb Re)
    (he : k = k1 ++ .handleF cap [.fail E0 body] :: k2) :
    ∃ t ec et Rh, ContTy P B σ Ψ R ε (k1 ++ [.handleF cap [.fail E0 body]]) a t (.mk et.atoms ec.fails) Rh ∧
      ContTy P B σ Ψ Rh et k2 t b Eb Re ∧ Eff.Covers [] [] et ec ∧ Eff.Sub (.mk et.atoms ec.fails) et ∧
        Ty.Annotation P [] [] (.dependentFn (.done t ec)) ∧
        ∃ Γ Φ Rs Es ts ecs,
          CaptureOk P B (hideBuilders Ψ) Rh Γ Φ cap ∧
          HasFailureClause P B (hideBuilders Ψ) Qempty [] Γ Φ Es Rs [.fail E0 body] ts ecs [] ∧
          cap.closeR Rs = Rh ∧ cap.closeTy ts = t ∧ cap.closeEff ecs = ec ∧
          (∀ r, Rs = some r → r.Declared P [] Γ) := by
  induction h generalizing k1 with
  | K_Empty _ _ => cases k1 <;> simp at he
  | K_Sub _ hl hvs hsub ih =>
    obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
    exact ⟨t,ec,et,Rh,.K_Sub h1 hl hvs hsub,h2,h3,h4,h5,h6⟩
  | K_Let hq had ha hs _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Let hq had ha hs h1,h2,h3,h4,h5,h6⟩
  | K_Mark _ ha ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Mark h1 ha,h2,h3,h4,h5,h6⟩
  | K_Update hl ha _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Update hl ha h1,h2,h3,h4,h5,h6⟩
  | K_Release hv had hr hs _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Release hv had hr hs h1,h2,h3,h4,h5,h6⟩
  | K_Drop hl hs _ ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Drop hl hs h1,h2,h3,h4,h5,h6⟩
  | K_Guard hc hv ho hs hL har hr hx heq hR ht hef hb hsub hp _ had ih =>
    cases k1 with
    | nil => cases he
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Guard hc hv ho hs hL har hr hx heq hR ht hef hb hsub hp h1 had,h2,h3,h4,h5,h6⟩
  | K_Handle ht hc hb hcap hcs hR hty hec heb ha has hr had ih =>
    cases k1 with
    | nil => cases he; cases hcs
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Handle h1 hc hb hcap hcs hR hty hec heb ha has hr had,h2,h3,h4,h5,h6⟩
  | @K_Handle_Fail R0 ε0 ec0 rest E cap0 cs0 tail t0 b0 E0' Re0 Γ Φ Rs ts ecs Es
      ht hc hnf hcap hcs hR hty hec hE hr hcov ha had ih =>
    cases k1 with
    | nil =>
      cases he
      have hsub : Eff.Sub (.mk ε0.atoms ec0.fails) (.mk ε0.atoms ec0.fails) := ⟨fun _ h => h,fun _ h => h⟩
      have hcsa := hcs
      refine ⟨_,ec0,ε0,_,?_,ht,hcov,hcov.widen_atoms.2,?_,Γ,Φ,Rs,Es,ts,ecs,hcap,hcs,hR,hty,hec,hr⟩
      refine .K_Handle_Fail (ε := .mk ε0.atoms ec0.fails) (rest := rest) (ec := ec0) (.K_Empty hsub ha) ?_ hnf hcap hcs hR hty hec hE hr ?_ ha had
      · exact ⟨fun a ha => hc.1 a ha,fun t ht => by obtain ⟨_,hx,_⟩ := ht; rw [hnf.1] at hx; cases hx⟩
      · exact ⟨fun a ha => hcov.1 a ha,fun _ h => h⟩
      · rw [←hty,←hec]; exact hcsa.capture_result_effect hcap
    | cons f k1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ec,et,Rh,h1,h2,h3,h4,h5,h6⟩ := ih he
      exact ⟨t,ec,et,Rh,.K_Handle_Fail h1 hc hnf hcap hcs hR hty hec hE hr hcov ha had,h2,h3,h4,h5,h6⟩

end
end Benitoite.Release.Refinement
