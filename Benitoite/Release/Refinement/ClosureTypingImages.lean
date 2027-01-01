import Benitoite.Release.Refinement.ClosureTypingCapture

/-! # 閉包の型の像

閉包の型の捕捉、依存列を開く補題、組み立ての本体の像と効果の網羅の補題を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

theorem ClosureTy.pure {P B Ψ R body a e}
    (hb : HasTypeC P B Ψ [] [] [] R body a e)
    (ha : Ty.Annotation P [] [] (.dependentFn (.done a e)))
    (hr : ∀ r, R = some r → r.WF 0 0 0 ∧ r.Declared P [] [])
    (hn : a.Normal) (hRn : ∀ r, R = some r → r.Normal) :
    ClosureTy P B Ψ [] R (Closure.pure body) a e := by
  have hca : Capture.empty.closeTyAt 0 a = a := (Ty.subst_values_of_wf_zero ha.wf.1 _).trans hn
  have hce : Capture.empty.closeEffAt 0 e = e := Eff.subst_values_of_wf_zero ha.wf.2.1 ha.wf.2.2 _
  have hR : Capture.empty.closeRAt 0 R = R := by
    cases h : R with
    | none => rfl
    | some r => exact congrArg some ((Ty.subst_values_of_wf_zero (hr r h).1 _).trans (hRn r h))
  have hh := ClosureTy.mk (ss := []) (Rs := R) (a := a) (e := e) (CaptureOk.empty P B Ψ R) hb
    (CaptureLocals.empty _ _ _) (Comp.resolveLocals_id body).symm
    (by simp [TypeAnnotations]) (by simp [TypeAnnotations]) hR
    (by simpa only [List.length_nil,bindParams,List.reverse_nil,List.map_nil,List.nil_append,hca] using (show Ty.Annotation P [] [] a from ⟨ha.wf.1,ha.sorted.1,ha.declared.1⟩))
    (by simpa only [List.length_nil,bindParams,List.reverse_nil,List.map_nil,List.nil_append,hca,hce] using ha)
    (fun r h => (hr r h).2) (fun r h => (hr r h).2)
  simpa only [Closure.pure,List.map_nil,List.length_nil,hca,hce] using hh

theorem ClosureTy.capture_resolved {P B Ψ R Rs Γ Φ cap body a e L ρ}
    (hc : CaptureOk P B Ψ R Γ Φ cap)
    (hb : HasTypeCQ P B Ψ Qempty [] Γ Φ Rs body a e L)
    (hl : CaptureLocals Ψ cap.env L ρ)
    (ha : Ty.Annotation P [] Γ (.dependentFn (.done a e)))
    (hR : cap.closeR Rs = R) (hr : ∀ r, Rs = some r → r.Declared P [] Γ) :
    ClosureTy P B Ψ [] R (.mk cap (body.resolveLocals ρ)) (cap.closeTy a) (cap.closeEff e) := by
  have ht := hc.substOk.telAnnotation ha
  change Ty.Annotation P [] [] (.dependentFn (.done (cap.closeTy a) (cap.closeEff e))) at ht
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

theorem ClosureTy.capture {P B Ψ R Rs Γ Φ cap body a e}
    (hc : CaptureOk P B Ψ R Γ Φ cap) (hb : HasTypeC P B Ψ [] Γ Φ Rs body a e)
    (ha : Ty.Annotation P [] Γ (.dependentFn (.done a e)))
    (hR : cap.closeR Rs = R) (hr : ∀ r, Rs = some r → r.Declared P [] Γ) :
    ClosureTy P B Ψ [] R (.mk cap body) (cap.closeTy a) (cap.closeEff e) := by
  simpa only [Comp.resolveLocals_id] using
    ClosureTy.capture_resolved hc hb (CaptureLocals.empty _ _ LocalRef.bound) ha hR hr

/-- Telの終端にある、全入力を束縛した位置の結果と効果。 -/
def Tel.result : Tel → Ty
  | .done a _ => a
  | .param _ _ t => t.result

def Tel.effect : Tel → Eff
  | .done _ e => e
  | .param _ _ t => t.effect

theorem Capture.openTel (cap : Capture) (v : Val) (t : Tel) :
    Tel.bind (Tel.argumentsEnv v) (Tel.bind (valEnv cap.env).up t) = (cap.extend v).closeTel t := by
  have hup : (valEnv cap.env).up = SubstEnv.valuesOnly (upValues (valEnv cap.env).values) := rfl
  rw [hup,argumentsEnv_eq,Tel.bind_values_comp]
  have he : (fun i => (upValues (valEnv cap.env).values i).bind (termBind? (openingEnv v.toTerm?))) =
      (valEnv (cap.extend v).env).values := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [upValues]
      cases h : (valEnv cap.env).values i with
      | none => exact h.symm
      | some t =>
        simp only [Option.map_some,Option.bind_some,termBind_shift_open]
        exact h.symm
  rw [he]
  rfl

/-- 依存βの逐次具体化と、実行が行う捕捉環境の延長は同じ契約を返す。 -/
theorem Ty.open_up (cap : Capture) (v : Val) (a : Ty) :
    Ty.bind (Tel.argumentsEnv v) (a.bind (valEnv cap.env).up) = (cap.extend v).closeTy a := by
  have h := Capture.openTel cap v (.done a Eff.empty)
  simp only [Capture.closeTel,Tel.bind_done] at h
  exact (Tel.done.inj h).1

/-- 閉じた像なら、未束縛の位置に実際の値を入れても像は変わらない。 -/
theorem substKind_apply (cap : Capture) (v : Val) (k : BuilderKind)
    (hw : LocTy.WF (.builder (substKind (upSubst 1 cap.env) k))) :
    substKind (cap.extend v).env k = substKind (upSubst 1 cap.env) k := by
  cases k with
  | string | bytes => rfl
  | list a =>
    have ha : (substTyValues (upSubst 1 cap.env) a).WF 0 0 0 := hw
    have he : substTyValues (upSubst 1 cap.env) a = a.bind (valEnv cap.env).up := by
      rw [substTyValues,valEnv_upSubst_one]
    have h := Ty.open_up cap v a
    rw [←he] at h
    have hs : Ty.bind (Tel.argumentsEnv v) (substTyValues (upSubst 1 cap.env) a) =
        substTyValues (upSubst 1 cap.env) a := by
      rw [←valEnv_openValue]; exact (Ty.subst_values_of_wf_zero ha _).trans (substTyValues_normal _ _)
    rw [hs] at h
    exact congrArg BuilderKind.list h.symm

/-- E_Return: 入力1個の閉包に実際の値を渡す。L は同じまま。 -/
theorem CaptureLocals.apply_one {Ψ : StoreTy} {cap : Capture} {L ρ} (h : CaptureLocals Ψ (upSubst 1 cap.env) L ρ)
    (hw : Ψ.WF) (v : Val) : CaptureLocals Ψ (cap.extend v).env L ρ := by
  intro i k hi
  obtain ⟨l,hr,ht⟩ := h i k hi
  exact ⟨l,hr,by rw [substKind_apply cap v k (hw l _ ht)]; exact ht⟩

/-- E_MatchBody 等: 腕の束縛の下へ入る。 -/
theorem CaptureLocals.extendMany {Ψ : StoreTy} (hw : Ψ.WF) (ws : List Val) :
    ∀ {cap : Capture} {L : LocalCtx} {ρ}, CaptureLocals Ψ cap.env L ρ →
    CaptureLocals Ψ (cap.extendMany ws).env (Refinement.localExtend ws.length L) (upLocalSubst ws.length ρ) := by
  induction ws with
  | nil =>
    intro cap L ρ h
    simpa only [Capture.extendMany,List.foldl_nil,List.length_nil,Refinement.localExtend,upLocalSubst_zero] using h
  | cons w ws ih =>
    intro cap L ρ h
    have h1 : CaptureLocals Ψ (cap.extend w).env (Refinement.localExtend 1 L) (upLocalSubst 1 ρ) :=
      (h.localExtend hw).apply_one hw w
    have h2 := ih h1
    have hL : ∀ n, Refinement.localExtend n (Refinement.localExtend 1 L) = Refinement.localExtend (n+1) L := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [Refinement.localExtend] at ih ⊢; rw [ih]
    simpa only [Capture.extendMany,List.foldl_cons,List.length_cons,hL,upLocalSubst_add,Nat.add_comm] using h2

theorem Capture.instantiate (cap : Capture) (t : Tel) (vs : List Val) (hn : vs.length = t.arity) :
    Tel.instantiate (cap.closeTel t) vs =
      some ((cap.extendMany vs).closeTy t.result,(cap.extendMany vs).closeEff t.effect) := by
  induction vs generalizing cap t with
  | nil =>
    cases t with
    | done a e =>
      simp only [Capture.closeTel,Tel.bind_done,Tel.instantiate,Capture.extendMany,List.foldl_nil,
        Tel.result,Tel.effect,Capture.closeTy,Capture.closeEff,substTyValues,substEffValues,
        Ty.bind,Eff.bind,Ty.norm_idem,Eff.norm_idem]
    | param n a t => simp [Tel.arity,Tel.names] at hn
  | cons v vs ih =>
    cases t with
    | done a e => simp [Tel.arity,Tel.names] at hn
    | param n a t =>
      have hl : vs.length = t.arity := Nat.succ.inj hn
      simp only [Capture.closeTel,Tel.bind_param,Tel.instantiate]
      rw [Capture.openTel]
      exact ih (cap.extend v) t hl

def imageKind (b : BuilderKind) : BuilderKind := substKind builderValueSubst (renameKind (shiftIndex 1 0) b)
def imageLocal (L : LocalCtx) : LocalCtx := L.map (Option.map imageKind)

theorem builderValueSubst_eq : openValue (.const .unit) = builderValueSubst := by funext j; cases j <;> rfl

/-- 前提 hR・ha・he・hk・hL を外し、結論を像で述べた形。 -/
theorem HasTypeCQ.builderBody_image {P B Ψ Q C Γ Φ} {R : Option Ty} {body : Comp} {a : Ty} {e : Eff} {L k}
    (hA : Builtins.SubstitutionAssumptions P B) (hw : Ψ.WF)
    (hb : HasTypeCQ P B Ψ Q C Γ.extendNone (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) body
      (a.shiftV 1 0) (e.shiftV 1 0) (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L)) :
    HasTypeCQ P B Ψ Q C Γ Φ ((R.map (Ty.shiftV 1 0)).map (substTyValues builderValueSubst))
      (body.subst builderValueSubst LocalRef.bound)
      (substTyValues builderValueSubst (a.shiftV 1 0)) (substEffValues builderValueSubst (e.shiftV 1 0))
      (some (substKind builderValueSubst (renameKind (shiftIndex 1 0) k)) :: imageLocal L) := by
  have hs : SubstOk P B Ψ Q C Γ.extendNone (Φ.map Pred.lift) Γ Φ
      ((R.map (Ty.shiftV 1 0)).map (substTyValues builderValueSubst)) builderValueSubst := by
    intro i b hi
    cases i with
    | zero => simp [Ctx.extendNone] at hi
    | succ i =>
      simp only [Ctx.extendNone,List.getElem?_cons_succ,List.getElem?_map] at hi
      obtain ⟨x,hx,hh⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hh
      | some t =>
        cases hh
        have hn : substTyValues builderValueSubst (t.shiftV 1 0) = t.norm := by
          simpa only [builderValueSubst_eq] using Ty.openValue_shift t (.const .unit)
        by_cases ho : t.Ordinary
        · refine .ordinary ((Ty.ordinary_shiftV _ _ _).mpr ho) ?_
          rw [hn]; exact (HasTypeVQ.V_Var (P := P) (B := B) (Ψ := Ψ) (Q := Q) (C := C) (Φ := Φ) hx ho).V_Normal
        · by_cases ht : ∃ b r e, t = .cont b r e
          · obtain ⟨b,r,e,rfl⟩ := ht
            exact .contVar rfl rfl ⟨b,r,e,hx,hn.symm⟩
          · exact .hidden (fun hh => ho ((Ty.ordinary_shiftV t 1 0).mp hh))
              (by intro b r e hh; cases t <;> simp_all [Ty.shiftV])
  have hf : ∀ p ∈ Φ.map Pred.lift, Entails [] .empty Γ.sortTable (Γ.facts ++ Φ)
      (predBind (valEnv builderValueSubst).values p) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [←builderValueSubst_eq, Pred.openValue_lift]
    exact .hyp (List.mem_append_right _ hq)
  have hl : LocalSubstOk Ψ (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) L)
      builderValueSubst LocalRef.bound
      (some (substKind builderValueSubst (renameKind (shiftIndex 1 0) k)) :: imageLocal L) := by
    intro i b hi
    cases i with
    | zero =>
      simp only [LocalCtx.extend,List.getElem?_cons_zero,Option.some.injEq] at hi
      cases hi; exact .bound rfl
    | succ i =>
      simp only [LocalCtx.extend,List.getElem?_cons_succ,List.getElem?_map] at hi
      obtain ⟨x,hx,hh⟩ := Option.map_eq_some_iff.mp hi
      cases x with
      | none => cases hh
      | some c =>
        cases hh
        exact .bound (by simp [imageLocal,hx,imageKind])
  exact hb.subst hA hw (by intro i; cases i <;> trivial) hs (fun p hp => Ctx.Derives.of_entails (hf p hp)) LocalRef.bound hl

/-- 閉じる像は正規化を区別しない: 像の L で CaptureLocals を作り直せる。 -/
theorem substKind_image (ν : Nat → Val) (b : BuilderKind) : substKind ν (imageKind b) = substKind ν b := by
  cases b with
  | string | bytes => rfl
  | list a =>
    have h := Ty.openValue_shift a (.const .unit)
    rw [builderValueSubst_eq] at h
    simp only [imageKind,substKind,renameKind_shift,h]
    exact congrArg BuilderKind.list (Ty.rawBind_norm_congr _ (Ty.norm_idem a))

theorem CaptureLocals.imageLocal {Ψ ν L ρ} (h : CaptureLocals Ψ ν L ρ) :
    CaptureLocals Ψ ν (imageLocal L) ρ := by
  intro i b hi
  simp only [Refinement.imageLocal,List.getElem?_map] at hi
  obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hi
  cases x with
  | none => cases he
  | some k =>
    cases he
    obtain ⟨l,hr,ht⟩ := h i k hx
    exact ⟨l,hr,by rw [substKind_image]; exact ht⟩

theorem Capture.closeTy_builder_image (cap : Capture) (a : Ty) :
    cap.closeTy (substTyValues builderValueSubst (a.shiftV 1 0)) = cap.closeTy a := by
  have h := Ty.openValue_shift a (.const .unit)
  rw [builderValueSubst_eq] at h
  rw [h]
  exact Ty.rawBind_norm_congr _ (Ty.norm_idem a)

theorem Eff.openValue_shift (e : Eff) (v : Val) :
    substEffValues (openValue v) (e.shiftV 1 0) = e.norm := by
  have h := Ty.openValue_shift (.fn [] [] (.base .unit) e) v
  change Ty.fn [] [] (.base .unit) (substEffValues (openValue v) (e.shiftV 1 0)) =
    Ty.fn [] [] (.base .unit) e.norm at h
  exact (Ty.fn.inj h).2.2.2

theorem Capture.closeEff_builder_image (cap : Capture) (e : Eff) :
    cap.closeEff (substEffValues builderValueSubst (e.shiftV 1 0)) = cap.closeEff e := by
  have h := Eff.openValue_shift e (.const .unit)
  rw [builderValueSubst_eq] at h
  rw [h]
  exact Eff.norm_rawBind _ _

theorem wfList_mem {nr nt nv} : ∀ {as : List Ty}, Ty.WFList nr nt nv as ↔ ∀ a ∈ as, a.WF nr nt nv
  | [] => by simp [Ty.WFList]
  | a :: as => by simp [Ty.WFList,wfList_mem (as := as)]

theorem sortedTys_mem {Γ} : ∀ {as : List Ty}, sortedTys Γ as ↔ ∀ a ∈ as, a.Sorted Γ
  | [] => by simp [sortedTys]
  | a :: as => by simp [sortedTys,sortedTys_mem (as := as)]

theorem declaredTys_mem {P C Γ} : ∀ {as : List Ty}, declaredTys P C Γ as ↔ ∀ a ∈ as, a.Declared P C Γ
  | [] => by simp [declaredTys]
  | a :: as => by simp [declaredTys,declaredTys_mem (as := as)]

theorem Eff.canonical_mem {e : Eff} (hc : e.Canonical) {x : Ty} (hx : x ∈ e.fails) : x.norm = x := by
  cases e with
  | mk p fs =>
    have hf := congrArg Eff.fails hc
    simp only [Eff.norm,Ty.normTys_eq_map] at hf
    change Order.sortUnique tyCompare (fs.map Ty.norm) = fs at hf
    change x ∈ fs at hx
    rw [←hf] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (Order.mem_sortUnique.mp hx)
    exact Ty.norm_idem y

/-- 外側の閉じた Annotation と被覆から、内側の閉じた行の Annotation が得られる。Fail だけを読むので原子は要らない。 -/
theorem done_annotation_of_covers {P : Program} {a : Ty} {e1 ec : Eff}
    (ha : Ty.Annotation P [] [] (.dependentFn (.done a e1)))
    (hc : Eff.Covers [] [] e1 ec) (hn : ec.Canonical) :
    Ty.Annotation P [] [] (.dependentFn (.done a ec)) := by
  have hsub : ∀ x ∈ ec.fails, x ∈ e1.fails := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hc.2 x ⟨x,hx,rfl⟩
    have hyw : y.WF 0 0 0 := by
      cases e1 with
      | mk p fs => exact wfList_mem.mp ha.wf.2.1 y hy
    have : y = x := by
      rw [←Eff.canonical_mem ha.wf.2.2 hy,he,Eff.canonical_mem hn hx]
    exact this ▸ hy
  obtain ⟨hw,hs,hd⟩ := ha
  obtain ⟨hw1,hw2,_⟩ := hw
  obtain ⟨hs1,hs2⟩ := hs
  obtain ⟨hd1,hd2⟩ := hd
  cases e1 with
  | mk p fs =>
    cases ec with
    | mk q gs =>
      refine ⟨⟨hw1,wfList_mem.mpr fun x hx => wfList_mem.mp hw2 x (hsub x hx),hn⟩,
        ⟨hs1,sortedTys_mem.mpr fun x hx => sortedTys_mem.mp hs2 x (hsub x hx)⟩,
        ⟨hd1,declaredTys_mem.mpr fun x hx => declaredTys_mem.mp hd2 x (hsub x hx)⟩⟩

/-- 節の原子を枠の下の原子へ広げ、Failは節のまま保つ。 -/
theorem Eff.Covers.widen_atoms {Γ Φ outer inner} (h : Eff.Covers Γ Φ outer inner) :
    Eff.Covers Γ Φ (.mk outer.atoms inner.fails) inner ∧
    Eff.Sub (.mk outer.atoms inner.fails) outer := by
  cases outer; cases inner
  exact ⟨⟨h.1,fun _ hx => hx⟩,⟨fun _ hx => hx,h.2⟩⟩

theorem done_annotation_with_atoms {P : Program} {a : Ty} {e : Eff}
    (h : Ty.Annotation P [] [] (.dependentFn (.done a e))) (atoms : Atom → Bool) :
    Ty.Annotation P [] [] (.dependentFn (.done a (.mk atoms e.fails))) := by
  cases e with
  | mk p fs =>
    obtain ⟨⟨hw,hf,hc⟩,hs,hd⟩ := h
    have hc' := congrArg Eff.fails hc
    exact ⟨⟨hw,hf,congrArg (fun fs => (EffR.mk atoms fs : Eff)) hc'⟩,hs,hd⟩

end
end Benitoite.Release.Refinement
