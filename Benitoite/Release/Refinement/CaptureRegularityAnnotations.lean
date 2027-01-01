import Benitoite.Release.Refinement.Context.Capture
import Benitoite.Release.Refinement.StateTyping
import Benitoite.Release.Refinement.TypingDeclared
import Benitoite.Release.Refinement.MatchPaths
import Benitoite.Release.Refinement.HandlerFailure

/-! # 捕捉の文脈の正則性と注釈

捕捉の文脈の正則性 `CaptureContextRegular` と、値・計算・腕・依存列の引数の注釈の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-- 結果形成の帰納で使う、捕捉元の三条件。 -/
def CaptureContextRegular (P : Program) (C : TypeCtx) (Γ : Ctx) : Prop :=
  Ctx.CaptureWF 0 C.length Γ ∧
  ∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) →
    a.CaptureSorted Γ ∧ a.CaptureDeclared P C Γ

theorem CaptureContextRegular.extend {P C Γ a}
    (h : CaptureContextRegular P C Γ) (ha : Ty.Annotation P C Γ a) :
    CaptureContextRegular P C (Γ.extend a) := by
  have hm := ShiftMap.outerValue Γ (some (a.shiftV 1 0))
  constructor
  · intro i b hi
    cases i with
    | zero =>
      cases Option.some.inj hi
      simpa [Ctx.extend] using ha.wf.capture.shift 1 0
    | succ i =>
      rw [Ctx.lookup_extend] at hi
      obtain ⟨x, hx, hb⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hb
      | some x => cases hb; simpa [Ctx.extend] using (h.1 i x hx).shift 1 0
  · intro i b hi
    cases i with
    | zero =>
      cases Option.some.inj hi
      exact ⟨(hm.annotation ha).sorted.capture, (hm.annotation ha).declared.capture⟩
    | succ i =>
      rw [Ctx.lookup_extend] at hi
      obtain ⟨x, hx, hb⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hb
      | some x =>
        cases hb
        exact ⟨hm.captureSorted (h.2 i x hx).1, hm.captureDeclared (h.2 i x hx).2⟩

theorem CaptureContextRegular.extendNone {P C Γ} (h : CaptureContextRegular P C Γ) :
    CaptureContextRegular P C Γ.extendNone := by
  have hm := ShiftMap.outerValue Γ none
  constructor
  · intro i b hi
    cases i with
    | zero => cases hi
    | succ i =>
      rw [Ctx.lookup_extendNone] at hi
      obtain ⟨x, hx, hb⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hb
      | some x => cases hb; simpa [Ctx.extendNone] using (h.1 i x hx).shift 1 0
  · intro i b hi
    cases i with
    | zero => cases hi
    | succ i =>
      rw [Ctx.lookup_extendNone] at hi
      obtain ⟨x, hx, hb⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hb
      | some x =>
        cases hb
        exact ⟨hm.captureSorted (h.2 i x hx).1, hm.captureDeclared (h.2 i x hx).2⟩

theorem CaptureContextRegular.variable {P C Γ a} {i : Nat}
    (h : CaptureContextRegular P C Γ) (hi : Γ[i]? = some (some a)) (ho : Ordinary a) :
    Ty.Annotation P C Γ a := by
  refine ⟨(h.1 i a hi).ordinary ho, ?_, ?_⟩
  · have hs := (h.2 i a hi).1
    cases a <;> first | exact hs | exact False.elim (ho _ _ _ rfl)
  · have hd := (h.2 i a hi).2
    cases a <;> first | exact hd | exact False.elim (ho _ _ _ rfl)

theorem CaptureOk.contextRegular {P B Ψ R Γ Φ cap} (h : CaptureOk P B Ψ R Γ Φ cap) :
    CaptureContextRegular P [] Γ := by
  cases h with | mk hw _ _ hs _ _ _ _ => exact ⟨hw, hs⟩

/-- let の後半の結果を、束縛の外の型へ戻す。 -/
theorem let_annotation {P C Γ a b} (hn : Ty.Annotation P C (Γ.extend a) (b.shiftV 1 0))
    (ha : Ty.Annotation P C Γ a) : Ty.Annotation P C Γ b :=
  ⟨Ty.wf_shiftV_rev (nv := Γ.length) (k := 1) (c := 0) (Nat.zero_le _)
      (by simpa [Ctx.extend] using hn.wf),
    Ty.sorted_shiftV_rev hn.sorted, hn.declared.shiftV_rev ha.declared⟩

private theorem none_typeMap (Γ : Ctx) :
    Ctx.TypeMap Γ.extendNone (Γ.extend (.base .unit)) := by
  constructor
  intro i b hi
  cases i with
  | zero => cases hi
  | succ i =>
    simp only [Ctx.extendNone, List.getElem?_cons_succ, List.getElem?_map] at hi
    exact ⟨b, by simpa only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] using hi,
      fun _ h => h, fun h => h, fun _ h => h⟩

/-- None の束縛の下から WF を戻す。 -/
theorem Ty.wf_shiftV_rev_extendNone {a : Ty} {nr nt : Nat} {Γ : Ctx}
    (h : (a.shiftV 1 0).WF nr nt Γ.extendNone.length) : a.WF nr nt Γ.length :=
  Ty.wf_shiftV_rev (Nat.zero_le _) (by simpa [Ctx.extendNone] using h)

/-- None の束縛の下から Sorted を戻す。 -/
theorem Ty.sorted_shiftV_rev_extendNone {a : Ty} {Γ : Ctx}
    (h : (a.shiftV 1 0).Sorted Γ.extendNone) : a.Sorted Γ :=
  Ty.sorted_shiftV_rev (h.context (none_typeMap Γ))

/-- None の束縛は宣言参照を追加せず、逆 shift ができる。 -/
theorem Ty.Declared.shiftV_rev_extendNone {P C Γ} {a : Ty}
    (h : (a.shiftV 1 0).Declared P C Γ.extendNone) : a.Declared P C Γ :=
by
  have hr : DeclarationRenaming Γ.extendNone (Γ.extend (.base .unit)) id := by
    constructor
    intro i b hi _
    cases i with
    | zero => cases hi
    | succ i =>
      simpa only [id_eq, renameTy_id, Ctx.extend, Ctx.extendNone,
        List.getElem?_cons_succ, List.getElem?_map] using hi
  exact (h.context hr.images).shiftV_rev (by trivial)

theorem builder_annotation {P C Γ a} (hn : Ty.Annotation P C Γ.extendNone (a.shiftV 1 0))
    (hd : a.Declared P C Γ) : Ty.Annotation P C Γ a :=
  ⟨Ty.wf_shiftV_rev_extendNone hn.wf, Ty.sorted_shiftV_rev_extendNone hn.sorted, hd⟩

theorem used_annotation {P Ψ l b t e R C Γ}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hl : Ψ l = some (.cont b t e R)) : Ty.Annotation P C Γ t :=
  StoreTy.cont_result_annotation hw hs hd hl

theorem locref_annotation {P Ψ l a C Γ}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hl : Ψ l = some (.ref a)) : Ty.Annotation P C Γ (.reference a) := by
  have ha := StoreTy.reference_annotation (C := C) (Γ := Γ) hw hs hd hl
  exact ⟨ha.wf, ha.sorted, ha.declared⟩

theorem checked_annotation (P : Program) (C : TypeCtx) (Γ : Ctx)
    (o : OpaqueName) (k : Scope.Domain.Kind) (r : Scope.Domain.Range) (hr : r.WF ∧ r.Canonical) :
    Ty.Annotation P C Γ (.scoped o k (.fixed (.absolute r))) :=
  ⟨hr, by trivial, by trivial⟩

private theorem arms_annotation {P B Ψ Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) : Ty.Annotation P C Γ b := by
  match h with
  | .nil ha => exact ha
  | .plain _ _ _ _ _ hs | .guarded _ _ _ _ _ _ _ hs => exact arms_annotation hs

mutual
  private theorem value_annotation {P B Ψ Q C Γ Φ v a}
      (h : HasTypeVQ P B Ψ Q C Γ Φ v a)
      (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
      (hΓ : CaptureContextRegular P C Γ) : Ty.Annotation P C Γ a := by
    match h with
    | .V_Var hi ho => exact hΓ.variable hi ho
    | .V_Const (c := c) _ => cases c <;> exact ⟨by trivial, by trivial, by trivial⟩
    | .V_Lam _ hw hs _ hd => exact ⟨hw, hs, hd⟩
    | .V_DependentLam ha _ | .V_Closure ha _ _ => exact ha
    | .V_Fun _ _ _ _ hi | .V_Prim _ _ _ _ hi | .V_Op _ _ _ hi _ | .V_OpR _ _ _ _ hi |
        .V_ExternalRef _ _ _ hi => exact hi.result
    | .V_ExternalHandle _ _ _ _ _ _ ha | .V_Dict _ _ _ _ _ _ _ ha _ |
        .V_Con _ _ _ _ _ ha | .V_Raise ha _ _ _ => exact ha
    | .V_PathBases _ | .V_ScopePattern _ _ _ | .V_Bytes _ =>
      exact ⟨by trivial, by trivial, by trivial⟩
    | .V_CheckedRequest _ _ _ _ _ _ hr => exact ⟨hr, by trivial, by trivial⟩
    | .V_CheckedAt _ hr => exact ⟨hr, by trivial, by trivial⟩
    | .V_Checked (o := o) (k := k) (range := r) _ _ _ hr _ => exact checked_annotation P C Γ o k r hr
    | .V_AtError he =>
      rw [he.errorType_eq]
      exact ⟨by trivial, by trivial, by simpa only [he.errorType_eq] using he.errorType_declared (C := C) (Γ := Γ)⟩
    | .V_Map _ _ _ _ ha hb => exact ⟨⟨ha.wf, hb.wf⟩, ⟨ha.sorted, hb.sorted⟩, ⟨ha.declared, hb.declared⟩⟩
    | .V_Set _ _ ha => exact ⟨ha.wf, ha.sorted, ha.declared⟩
    | .V_List _ hwa hsa hda => exact ⟨hwa, hsa, hda⟩
    | .V_LocRef hl _ => exact locref_annotation hw hs hd hl
    | .V_LocLazy hl _ =>
      have ha := StoreTy.lazy_annotation (C := C) (Γ := Γ) hw hs hd hl
      exact ⟨ha.wf, ha.sorted, ha.declared⟩
    | .V_Super hv _ _ hda =>
      have ha := value_annotation hv hw hs hd hΓ
      exact ⟨ha.wf, ha.sorted, hda⟩
    | .V_Sub _ _ hwb hsb hdb _ _ _ => exact ⟨hwb, hsb, hdb⟩
    | .V_Normal hv => exact (value_annotation hv hw hs hd hΓ).norm
    | .V_Refine hv hsort _ hsp hwp _ hda hdp _ _ _ =>
      have ha := value_annotation hv hw hs hd hΓ
      exact ⟨⟨ha.wf, hwp, hsort.ordinary⟩, ⟨ha.sorted, hsp⟩, ⟨hda, hdp⟩⟩

  private theorem comp_annotation {P B Ψ Q C Γ Φ R m a e L}
      (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L)
      (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
      (hΓ : CaptureContextRegular P C Γ) : Ty.Annotation P C Γ a := by
    match h with
    | .C_BuilderLet _ _ hb hda =>
      exact builder_annotation (comp_annotation hb hw hs hd hΓ.extendNone) hda
    | .C_BuilderOp (kind := kind) (op := op) ha _ _ _ =>
      cases op <;> cases kind <;> first | exact ha | exact ⟨by trivial, by trivial, by trivial⟩
    | .C_Return hv => exact value_annotation hv hw hs hd hΓ
    | .C_Let hm hn _ =>
      have ha := comp_annotation hm hw hs hd hΓ
      exact let_annotation (comp_annotation hn hw hs hd (hΓ.extend ha)) ha
    | .C_App hv _ =>
      have ha := value_annotation hv hw hs hd hΓ
      exact ⟨ha.wf.2.2.1, ha.sorted.2.1, ha.declared.2.1⟩
    | .C_DependentApp _ ht | .C_External _ _ _ ht => exact ht.result_annotation
    | .C_If _ _ hm _ | .C_Use _ _ hm _ | .C_Handle hm _ _ |
        .C_Handle_Fail hm _ _ _ | .C_Eff hm _ => exact comp_annotation hm hw hs hd hΓ
    | .C_Match _ _ ha hdecl _ => exact arms_annotation ha
    | .C_Lazy _ ha => exact ⟨ha.wf, ha.sorted, ha.declared⟩
    | .C_Escape _ ha | .C_Meth _ _ _ _ _ _ _ _ _ ha _ | .C_MethR _ _ _ _ _ _ _ _ _ ha _ => exact ha
    | .C_Resume hi _ hdt =>
      exact ⟨(hΓ.1 _ _ hi).2, (hΓ.2 _ _ hi).1.2, hdt⟩
    | .C_ResumeL hl _ _ => exact used_annotation hw hs hd hl
    | .C_ResumeNorm hi _ hdt =>
      exact ⟨Ty.wf_norm (hΓ.1 _ _ hi).2, Ty.sorted_norm (hΓ.2 _ _ hi).1.2, hdt⟩
    | .C_ResumeLNorm hl _ _ _ => exact (used_annotation hw hs hd hl).norm
    | .C_Normal hm => exact (comp_annotation hm hw hs hd hΓ).norm
    | .C_IssuePathBases _ _ _ _ _ _ _ _ => exact ⟨by trivial, by trivial, by trivial⟩
    | .C_CheckAt ha =>
      cases ha with
      | mk hshape _ _ _ _ _ hindex _ =>
        refine ⟨?_, ?_, ⟨⟨2, hshape.arity, rfl⟩, trivial, hshape.errorType_declared, trivial⟩⟩
        · rw [hshape.errorType_eq]; exact ⟨hindex, trivial, trivial⟩
        · rw [hshape.errorType_eq]; trivial
      | text hshape _ _ _ _ _ hindex _ =>
        refine ⟨?_, ?_, ⟨⟨2, hshape.arity, rfl⟩, trivial, hshape.errorType_declared, trivial⟩⟩
        · rw [hshape.errorType_eq]; exact ⟨hindex, trivial, trivial⟩
        · rw [hshape.errorType_eq]; trivial
    | .C_Sub _ _ _ hwb hsb hdb _ _ _ => exact ⟨hwb, hsb, hdb⟩
end

/-- Φ を任意に保った、値の結果形成。 -/
theorem open_value_annotation {P : Program} {B : Builtins} {Ψ : StoreTy}
    {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {v : Val} {a : Ty}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hΓ : CaptureContextRegular P C Γ) (h : HasTypeVQ P B Ψ Q C Γ Φ v a) :
    Ty.Annotation P C Γ a := value_annotation h hw hs hd hΓ

/-- let・builder・分岐の子でも、実際の捕捉を要求しない。 -/
theorem open_comp_annotation {P : Program} {B : Builtins} {Ψ : StoreTy}
    {Q : NoFailCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {m : Comp} {a : Ty} {e : Eff} {L : LocalCtx}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hΓ : CaptureContextRegular P C Γ) (h : HasTypeCQ P B Ψ Q C Γ Φ R m a e L) :
    Ty.Annotation P C Γ a := comp_annotation h hw hs hd hΓ

theorem open_values_annotation {P B Ψ Q C Γ Φ vs as}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hΓ : CaptureContextRegular P C Γ) (h : HasTypeVsQ P B Ψ Q C Γ Φ vs as) :
    TypeAnnotations P C Γ as := by
  match h with
  | .nil => intro a ha; cases ha
  | .cons hv hvs =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact open_value_annotation hw hs hd hΓ hv
    · exact open_values_annotation hw hs hd hΓ hvs _ ha

theorem open_each_annotation {P B Ψ Q C Γ Φ vs a}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hΓ : CaptureContextRegular P C Γ) (h : HasTypeEachQ P B Ψ Q C Γ Φ vs a)
    (hne : vs ≠ []) : Ty.Annotation P C Γ a := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons hv _ => exact open_value_annotation hw hs hd hΓ hv

theorem open_arms_annotation {P B Ψ Q C Γ Φ R obs arms a b e L}
    (h : HasTypeArmsQ P B Ψ Q C Γ Φ R obs arms a b e L) : Ty.Annotation P C Γ b :=
  arms_annotation h

theorem open_telArgs_annotation {P B Ψ Q C Γ Φ vs t a e}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e) :
    Ty.Annotation P C Γ (.dependentFn (.done a e)) := by
  match h with
  | .done ha => exact ha
  | .param _ _ hs => exact open_telArgs_annotation hs

theorem capture_value_annotation {P B Ψ R Γ Φ cap v a}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hv : HasTypeVQ P B Ψ Qempty [] Γ Φ v a) :
    Ty.Annotation P [] [] (cap.closeTy a) :=
  hc.substOk.annotation (open_value_annotation hw hs hd hc.contextRegular hv)

theorem capture_comp_annotation {P B Ψ R Γ Φ cap Rs m a e L}
    (hw : Ψ.WF) (hs : Ψ.Sorted) (hd : StoreTy.Declared P Ψ)
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hm : HasTypeCQ P B Ψ Qempty [] Γ Φ Rs m a e L) :
    Ty.Annotation P [] [] (cap.closeTy a) :=
  hc.substOk.annotation (open_comp_annotation hw hs hd hc.contextRegular hm)

private theorem done_union_annotation {P C Γ a} {e f : Eff}
    (he : Ty.Annotation P C Γ (.dependentFn (.done a e)))
    (hf : Ty.Annotation P C Γ (.dependentFn (.done a f))) :
    Ty.Annotation P C Γ (.dependentFn (.done a (Eff.union e f))) := by
  cases e with
  | mk ep es => cases f with
    | mk fp fs =>
      have hw : Eff.WF 0 C.length Γ.length (.mk (fun x => ep x || fp x) (es ++ fs)) := by
        apply wfList_mem.mpr
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact wfList_mem.mp he.wf.2.1 x hx
        · exact wfList_mem.mp hf.wf.2.1 x hx
      have hs : sortedEff Γ (.mk (fun x => ep x || fp x) (es ++ fs)) := by
        apply sortedTys_mem.mpr
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact sortedTys_mem.mp he.sorted.2 x hx
        · exact sortedTys_mem.mp hf.sorted.2 x hx
      have hd : declaredEff P C Γ (.mk (fun x => ep x || fp x) (es ++ fs)) := by
        apply declaredTys_mem.mpr
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact declaredTys_mem.mp he.declared.2 x hx
        · exact declaredTys_mem.mp hf.declared.2 x hx
      exact ⟨⟨he.wf.1, Eff.wf_norm hw, Eff.norm_idem _⟩,
        ⟨he.sorted.1, sortedEff_norm hs⟩, ⟨he.declared.1, declaredEff_norm hd⟩⟩

private theorem noFail_done_annotation {P C Γ Q a e}
    (ha : Ty.Annotation P C Γ a) (hn : NoFail Q e) :
    Ty.Annotation P C Γ (.dependentFn (.done a e)) := by
  cases e with
  | mk ats fs =>
    have hf : fs = [] := hn.1
    subst fs
    exact ⟨⟨ha.wf, trivial, rfl⟩, ⟨ha.sorted, trivial⟩, ⟨ha.declared, trivial⟩⟩

private theorem fail_done_annotation {P C Γ a E}
    (ha : Ty.Annotation P C Γ a) (hE : Ty.Annotation P C Γ E) :
    Ty.Annotation P C Γ (.dependentFn (.done a (Eff.singleFail E))) := by
  have hE := hE.norm
  refine ⟨⟨ha.wf, ⟨hE.wf, trivial⟩, ?_⟩,
    ⟨ha.sorted, hE.sorted, trivial⟩, ⟨ha.declared, hE.declared, trivial⟩⟩
  simp [Eff.Canonical, Eff.singleFail, Eff.norm, Ty.normTys, Ty.norm_idem]

/-- 原子の差は形成を妨げない。閉じた正規行の Fail は形成済み上限から取る。 -/
private theorem done_annotation_of_fail_sub {P a} {outer inner : Eff}
    (ha : Ty.Annotation P [] [] (.dependentFn (.done a outer)))
    (hsub : ∀ x, inner.memFail x → outer.memFail x) (hn : inner.Canonical) :
    Ty.Annotation P [] [] (.dependentFn (.done a inner)) := by
  have hu := done_annotation_with_atoms ha inner.atoms
  exact done_annotation_of_covers hu ⟨fun x hx => ⟨x, hx, Atom.Covers.refl x⟩, hsub⟩ hn

/-- handler の生の行が不適格でも、捕捉で閉じた正規行には上限の形成が移る。 -/
theorem capture_handle_body_annotation {P B t eb ec h} {cap : Capture}
    (ha : Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff ec))))
    (hb : Eff.Sub eb (Eff.union ec (handled P B h))) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff eb))) := by
  have hb' : Eff.Sub (cap.closeEff eb) (Eff.union (cap.closeEff ec) (handled P B h)) := by
    simpa only [Capture.closeEff, ← substEffValues_eq_bind, substEffValues_union, handled_subst_values]
      using hb.bind (valEnv cap.env)
  apply done_annotation_of_fail_sub ha (fun x hx => ?_)
    (Eff.norm_idem _)
  have hh := (Eff.norm_memFail _ _).mp (hb'.2 x hx)
  obtain ⟨y, hy, he⟩ := hh
  rcases List.mem_append.mp hy with hy | hy
  · exact ⟨y, hy, he⟩
  · cases hy

/-- NoFail の rest は Fail の型を持たない。E と結果の注釈だけで上限を形成できる。 -/
theorem failure_effect_upper_annotation {P C Γ Q t E rest}
    (ha : Ty.Annotation P C Γ t) (hE : Ty.Annotation P C Γ E) (hn : NoFail Q rest) :
    Ty.Annotation P C Γ (.dependentFn (.done t (Eff.union (Eff.singleFail E) rest))) :=
  done_union_annotation (fail_done_annotation ha hE) (noFail_done_annotation ha hn)

/-- Fail の本体の形成は、failure.one の既存注釈と NoFail から得る。 -/
theorem capture_failure_body_annotation {P B Ψ cap Γ Φ R Rs t E eb rest ec h L}
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (hf : HasFailureClause P B Ψ Qempty [] Γ Φ E Rs h t ec L)
    (hn : NoFail Qempty rest) (hb : Eff.Sub eb (Eff.union (Eff.singleFail E) rest)) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff eb))) := by
  cases hf with
  | one hE ht _ _ =>
    have hu := hc.substOk.telAnnotation (failure_effect_upper_annotation ht hE hn)
    have hs := hb.bind (valEnv cap.env)
    exact done_annotation_of_covers hu hs.covers (Eff.norm_idem _)

/-- 捕捉先が空のため contVar はなく、contLoc の実際の場所が三条件を供給する。 -/
theorem CaptureOk.continuation_annotation {P B Ψ R Γ Φ cap} {i : Nat} {b t e}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hw : Ψ.WF) (hs : Ψ.Sorted)
    (hd : StoreTy.Declared P Ψ) (hi : Γ[i]? = some (some (.cont b t e))) :
    Ty.Annotation P [] [] (cap.closeTy (.cont b t e)) := by
  have himg := hc.substOk i _ hi
  cases himg with
  | ordinary ho _ => exact False.elim (ho b t e rfl)
  | hidden _ hn => exact False.elim (hn b t e rfl)
  | contVar _ _ hj => obtain ⟨_, _, _, hj, _⟩ := hj; cases hj
  | contLoc _ he _ _ hl _ =>
    change Ty.Annotation P [] [] (substTyValues cap.env (.cont b t e))
    rw [he]
    exact StoreTy.cont_type_annotation hw hs hd hl

theorem CaptureOk.continuation_result_effect {P B Ψ R Γ Φ cap} {i : Nat} {b t e}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hw : Ψ.WF) (hs : Ψ.Sorted)
    (hd : StoreTy.Declared P Ψ) (hi : Γ[i]? = some (some (.cont b t e))) :
    Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy t) (cap.closeEff e))) := by
  have ha := hc.continuation_annotation hw hs hd hi
  change Ty.Annotation P [] [] (.cont (cap.closeTy b) (cap.closeTy t) (cap.closeEff e)) at ha
  exact ⟨⟨ha.wf.2.1, ha.wf.2.2⟩, ha.sorted.2, ha.declared.2⟩

end
end Benitoite.Release.Refinement
