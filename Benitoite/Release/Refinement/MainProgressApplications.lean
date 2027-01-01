import Benitoite.Release.Refinement.MainProgressOperations

/-! # 進行: 関数の適用と全体

関数の適用・メソッド・再開、builder の操作、run の状態の進行と、全体の進行を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 関数の適用・メソッド・再開 -/

private theorem StateTyE.app_progress_with {P B σ Eb q k μ f ws} {Next : Prop}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app f ws)
    (ordinary : (State.run q k μ).ResourceIndependent →
      (∃ l s', Step P B σ (.run q k μ) l s') → Next)
    (primitive : ∀ b ts es rs, q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws → Next) :
    Next := by
  obtain ⟨Ψ,R,a,e,t,r,ef,_,_,hf,_,_,_,_⟩ := h.app_inputs hP hPB hB hv
  rcases hf.canonical_function (t := t) rfl with
    ⟨g,ts,es,rs,rfl⟩ | ⟨b,ts,es,rs,rfl⟩ | ⟨o,ts,ors,rfl⟩ | ⟨ns,ps,body,rfl⟩ | ⟨t',body,rfl⟩ |
      ⟨rt,body,rfl⟩ | ⟨t',e',rfl⟩ | ⟨g,ts,rfl⟩
  · obtain ⟨_,_,_,_,d,_,_,_,_,hd,hnames,had,_,hargs,_,_⟩ := h.fnRef_contract_inputs_ranges hP hPB hB hv
    have hws : ws.length = d.params.length := by
      rw [hargs.length]
      simp only [Tel.arity,instantiatedTel,Tel.names_bind,Def.instTel_names,Def.tel]
      rw [signatureTel_names _ _ _ _ hnames.1]
      exact hnames.1
    have hts : ts.length = d.ntys := by
      simpa [TypeCtx.constraints,Def.ntys] using had.types.1
    exact ordinary (by simp [State.ResourceIndependent, hv]) (⟨_,_,(h.fun_step_ranges hP hPB hB hv hd hws hts had.rowCount).1⟩)
  · exact primitive b ts es rs hv
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (h.operation_progress_ranges hP hPB hdecl hB hEb hv)
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (⟨_,_,(h.lambda_inputs hP hPB hB hv rfl).1⟩)
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (⟨_,_,(h.lambda_inputs hP hPB hB hv rfl).1⟩)
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (⟨_,_,(h.lambda_inputs hP hPB hB hv rfl).1⟩)
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (h.raise_progress hP hPB hB hEb hv)
  · exact ordinary (by simp [State.ResourceIndependent, hv]) (⟨_,_,.E_ExternalApply hv⟩)

/-- 旧の関数適用の進行。 -/
theorem StateTyE.app_progress {P B σ Eb q k μ f ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (legacy : B.LegacyKinds) (hEb : BuiltinOnly P B Eb)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .app f ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' :=
  h.app_progress_with hP hPB hdecl hB hEb hv (fun _ step => step)
    (fun _ _ _ _ view => h.primitive_progress hP hPB hB legacy view)

private theorem lift_ordinary {P B σ reply s R} (shape : s.ResourceIndependent)
    (next : ∃ l s', Step P B σ s l s') :
    ∃ l c', ConfigStep P B σ reply (s, R) l c' := by
  obtain ⟨l, s', step⟩ := next
  exact ⟨l, (s', R), .E_Ordinary shape step⟩

/-- 構成の関数適用の進行。 -/
theorem ConfigTyE.app_progress {P B σ Eb reply q k μ R f ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hEb : BuiltinOnly P B Eb)
    (h : ConfigTyE P B σ Eb (.run q k μ, R)) (hv : q.view = .app f ws) :
    ∃ l c', ConfigStep P B σ reply (.run q k μ, R) l c' :=
  h.1.app_progress_with hP hPB hdecl hB.toCoreAssumptions hEb hv lift_ordinary
    (fun _ _ _ _ view => ConfigTyE.primitive_progress hP hPB hB h view)

/-- 型が付いた上位の辞書の取り出しは、実装の上位の辞書を一段取り出す。 -/
private theorem super_step_exists {P B Ψ Q C Φ} (hPB : P.WellTyped B) :
    ∀ (w : Val) (s : ClassName) {T}, HasTypeVQ P B Ψ Q C [] Φ (.super w s) T →
      ∃ w', (Val.super w s).superStep P = some w'
  | w, s, T, h => by
    obtain ⟨cl,a,cd,hw,hcl,hs,_,_⟩ := h.inv_super rfl
    rcases hw.canonical_dict (cl := cl) (a := a.norm) (by simp [Ty.norm,Ty.core]) with ⟨i,us,vs,xs,rfl⟩ | ⟨w',s',rfl⟩
    · obtain ⟨id,rsI,hi,_,_,_,_,_,_,_,⟨hx,hfit⟩,hcore⟩ := hw.inv_dict rfl
      subst hx
      simp only [Ty.norm,Ty.core,Ty.dict.injEq] at hcore
      obtain ⟨cd',hcd',_,_,_,_,_,hsupers⟩ := hPB.impls i id hi
      rw [←hcore.1,hcl] at hcd'
      cases hcd'
      obtain ⟨u,hu,_⟩ := hsupers s hs
      exact ⟨((u.instR rsI).substTy us []).instantiate vs,by
        simp [Val.superStep,hi,hu,hfit.1]⟩
    · obtain ⟨w'',hw''⟩ := super_step_exists hPB w' s' hw
      exact ⟨_,by
        change ((Val.super w' s').superStep P).map (fun v' => Val.super v' s) = _
        rw [hw'']; rfl⟩

/-- メソッドの呼出しは、実装の辞書なら本体へ、上位の辞書なら一段の取り出しへ遷移する。 -/
theorem StateTyE.method_progress_ranges {P B σ Eb q k μ v m ss es ws ixs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .meth v m ss es ws ixs) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  have hstateRanges := h.rangesClosed
  have hparts := h
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,_⟩ := hparts
  have hm := hq.method_view_typed_ranges (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hv
  obtain ⟨rs,cl,τ,cd,ms,as,a',ε,hix,hvd,hcl,hms,hnames,hsat,_,hrows,harg,hws,_,hfit,_,_⟩ := hm.inv_meth_ranges rfl
  subst ixs
  rcases hvd.canonical_dict (cl := cl) (a := τ.norm) (by simp [Ty.norm,Ty.core]) with ⟨i,us,vs,xs,rfl⟩ | ⟨w,s,rfl⟩
  · obtain ⟨id,rsI,hi,husat,_,_,_,_,hvs,_,⟨hx,_⟩,hcore⟩ := hvd.inv_dict rfl
    subst hx
    simp only [Ty.norm,Ty.core,Ty.dict.injEq] at hcore
    obtain ⟨cd',hcd',_,_,_,_,hmeths,_⟩ := hPB.impls i id hi
    rw [←hcore.1,hcl] at hcd'
    cases hcd'
    obtain ⟨body,hbody,_⟩ := hmeths m ms hms
    have hwl : ws.length = ms.params.length := by
      rw [arguments_length harg]
      simp only [Tel.arity,instantiatedTel,Tel.names_bind,MethSig.instTel_names,MethSig.tel]
      rw [signatureTel_names _ _ _ _ hnames.1]
      exact hnames.1
    have hvl : vs.length = id.dictTys.length := by simpa using hvs.length
    have hss : ss.length = ms.tparams.length := by simpa [TypeCtx.constraints] using hsat.1
    exact ⟨_,_,(h.method_step_ranges hP hPB hB hv hi hbody (hcore.1 ▸ hcl) hms hwl hvl husat.1 hss
      hrows.1).1⟩
  · obtain ⟨w',hw'⟩ := super_step_exists hPB w s hvd
    exact ⟨_,_,(h.super_step_ranges hP hPB hB hv hw').1⟩

theorem StateTyE.method_progress {P B σ Eb q k μ v m ss es ws}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .meth v m ss es ws) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  exact h.method_progress_ranges hP hPB hB hv

private theorem resume_form {P B Ψ Q C Γ Φ R code T E L f v}
    (h : HasTypeCQ P B Ψ Q C Γ Φ R code T E L) (hc : code = .resume f v) :
    (∃ i, f = .var i) ∨ (∃ l, f = .loc l) := by
  match h with
  | .C_Resume .. | .C_ResumeNorm .. => cases hc; exact Or.inl ⟨_,rfl⟩
  | .C_ResumeL .. | .C_ResumeLNorm .. => cases hc; exact Or.inr ⟨_,rfl⟩
  | .C_Sub h .. | .C_Eff h .. | .C_Normal h => exact resume_form h hc
  | .C_Return .. | .C_BuilderLet .. | .C_BuilderOp .. | .C_Let .. | .C_App .. |
      .C_DependentApp .. | .C_If .. | .C_Match .. | .C_Lazy .. | .C_Escape .. |
      .C_Use .. | .C_Handle .. | .C_Handle_Fail .. | .C_Meth .. | .C_MethR .. | .C_External .. |
      .C_IssuePathBases .. | .C_CheckAt .. => cases hc
termination_by structural h

private def Comp.isResume : Comp → Bool
  | .resume .. => true
  | _ => false

/-- 再開の第一の値は継続の場所であり、保存した継続か使用済みの印に応じて遷移する。 -/
theorem StateTyE.resume_progress {P B σ Eb q k μ w v}
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .resume w v) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,hrest⟩ := h
  have hloc : ∃ l x t' e' r', w = .loc l ∧ Ψ l = some (.cont x t' e' r') := by
    obtain ⟨cap,Γ,Φ,Rs,code0,as,es,L,ρ,hqe,hcap,hbody,hL,hR,ha,he,hd⟩ := hq.open_zero
    subst hqe
    have htag : code0.isResume = true := by
      have hh := congrArg Comp.isResume hv
      cases code0 <;> first | exact hh | (cases hh) | skip
    cases code0 <;> try cases htag
    case resume kv v0 =>
    change Comp.resume (closeVal cap (kv.resolveLocals ρ)) (closeVal cap (v0.resolveLocals ρ)) = _ at hv
    obtain ⟨hkv,_⟩ := Comp.resume.inj hv
    rcases resume_form hbody rfl with ⟨i,rfl⟩ | ⟨l,rfl⟩
    · rcases hbody.inv_resumeVar rfl with ⟨_,_,_,hi,_⟩ | ⟨_,_,_,hi,_⟩
      all_goals
        have hh := hcap.substOk _ _ hi
        cases hh with
        | ordinary ho _ => exact False.elim (ho _ _ _ rfl)
        | hidden _ hn => exact False.elim (hn _ _ _ rfl)
        | contVar _ _ hx => obtain ⟨_,_,_,hx,_⟩ := hx; cases hx
        | contLoc _ _ _ he hl _ =>
          refine ⟨_,_,_,_,_,?_,hl⟩
          rw [←hkv]
          exact he
    · rcases hbody.inv_resumeL rfl with ⟨_,_,_,hl,_⟩ | ⟨_,_,_,_,hl,_⟩
      · exact ⟨l,_,_,_,_,hkv.symm,hl⟩
      · exact ⟨l,_,_,_,_,hkv.symm,hl⟩
  obtain ⟨l,x,t',e',r',rfl,hΨ⟩ := hloc
  rcases hs.cont_cell hΨ with ⟨k',hc,_⟩ | hc
  · exact ⟨_,_,.E_Resume hv hc⟩
  · exact ⟨_,_,.E_ResumeErr hv hc⟩

/-! ## builder の操作 -/

private theorem join_total : ∀ {vs : List Val}, (∀ v ∈ vs, ∃ t, v = .const (.string t)) →
    ∃ t, builderJoin vs = some t
  | [], _ => ⟨"",rfl⟩
  | v :: vs, h => by
    obtain ⟨t,rfl⟩ := h v List.mem_cons_self
    obtain ⟨u,hu⟩ := join_total (fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact ⟨t ++ u,by simp [builderJoin,hu]⟩

private theorem string_value {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .base .string) : ∃ t, v = .const (.string t) := by
  obtain ⟨c,rfl,_,hc⟩ := h.canonical_scalar ht
  cases c <;> simp [Const.type,Ty.norm,Ty.core] at hc
  exact ⟨_,rfl⟩

private theorem byte_value {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .base .byte) : ∃ b, v = .const (.byte b) := by
  obtain ⟨c,rfl,_,hc⟩ := h.canonical_scalar ht
  cases c <;> simp [Const.type,Ty.norm,Ty.core] at hc
  exact ⟨_,rfl⟩

/-- 型付きの実引数と内容からは、builder の操作の応答が必ず一つ得られる。上限を超える場合は誤りの応答である。 -/
private theorem builder_apply_total {P B Ψ kind c op args}
    (hok : BuilderCellOk P B Ψ kind c)
    (hargs : HasTypeVsQ P B Ψ Qempty [] [] [] args (op.parameters kind)) :
    ∃ reply, builderApply op c args = some reply := by
  obtain ⟨hsize,hpay⟩ := hok
  have hlim : c.size ≤ c.limit := by
    cases kind <;> cases c <;> first | exact hsize | exact (hpay : False).elim
  cases op with
  | copy => cases hargs; exact ⟨_,rfl⟩
  | length => cases hargs; exact ⟨_,dite_eq_left hlim⟩
  | append =>
    cases kind <;> cases c <;> try exact (hpay : False).elim
    all_goals
      obtain _ | ⟨hv,rest⟩ := hargs
      cases rest
    · obtain ⟨t,rfl⟩ := string_value hv (by simp [BuilderKind.item,Ty.norm,Ty.core])
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨t,rfl⟩ := byte_value hv (by simp [BuilderKind.item,Ty.norm,Ty.core])
      exact ⟨_,rfl⟩
  | appendAll =>
    cases kind <;> cases c <;> try exact (hpay : False).elim
    all_goals
      obtain _ | ⟨hv,rest⟩ := hargs
      cases rest
    · obtain ⟨vs,b',rfl,heach,hle⟩ := hv.canonical_list (a := .base .string) rfl
      have hann : Ty.Annotation P [] [] (.base .string) := ⟨trivial,trivial,trivial⟩
      obtain ⟨t,ht⟩ := join_total (vs := vs) (fun w hw =>
        string_value (.V_SubS (heach.member hw) hle hann.wf hann.sorted hann.declared)
          (by simp [Ty.norm,Ty.core]))
      exact ⟨_,by simp only [builderApply,ht,Option.map_some]; exact rfl⟩
    · obtain ⟨ws,b',rfl,_,_⟩ := hv.canonical_list rfl
      exact ⟨_,rfl⟩
    · obtain ⟨bs,rfl⟩ := hv.canonical_bytes (by simp [BuilderKind.contents,Ty.norm,Ty.core])
      exact ⟨_,rfl⟩

/-- builder の操作は、生きている builder のセルへの操作の応答で遷移する。 -/
theorem StateTyE.builder_progress {P B σ Eb q k μ kind op r args}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ)) (hv : q.view = .builderOp kind op r args) :
    ∃ l s', Step P B σ (.run q k μ) l s' := by
  have hstateRanges := h.rangesClosed
  have hparts := h
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,hrest⟩ := hparts
  obtain ⟨hkind,hlocal,hargs,_⟩ := builder_operation_inputs
    (builder_view_operation (hranges := hstateRanges.1) hP hPB hB hs.wf hs.sorted hs.declared hq hv) rfl
  cases r with
  | bound i =>
    exfalso
    have : ∀ {ref b}, LocalRef.HasKind Ψ [] ref b → ∀ j, ref ≠ .bound j := by
      intro ref b hk
      induction hk with
      | bound hi => intro j _; simp at hi
      | loc _ => intro j hj; cases hj
      | normal _ ih => exact ih
    exact this hlocal i rfl
  | loc l =>
    obtain ⟨source,hsource,hkn⟩ := builder_local_inv hlocal rfl
    obtain ⟨c,hc,hok,_⟩ := hs.builder_cell hsource
    obtain ⟨reply,hr⟩ := builder_apply_total (builder_cell_convert hok hkind hkn) hargs
    cases reply with
    | value c' v => exact ⟨_,_,.E_BuilderOp hv hc hr⟩
    | error r => exact ⟨_,_,.E_BuilderErr hv hc hr⟩

/-! ## run の状態と全体 -/

private theorem resolve_issue {ρ : Nat → LocalRef} {m : Comp} {b : PrimName}
    (h : Comp.resolveLocals ρ m = .issuePathBases b) : m = .issuePathBases b := by
  cases m with
  | issuePathBases b0 => simpa [Comp.resolveLocals] using h
  | checkAt k o sh bs p v ix => cases bs <;> simp [Comp.resolveLocals] at h
  | _ => simp [Comp.resolveLocals] at h

private theorem StateTyE.run_progress_with {P B σ Eb q k μ} {Next : Prop}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.CoreAssumptions P)
    (hσ : σ.Valid) (h : StateTyE P B σ Eb (.run q k μ))
    (ordinary : (State.run q k μ).ResourceIndependent →
      (∃ l s', Step P B σ (.run q k μ) l s') → Next)
    (ret : ∀ v, q.view = .ret v → (State.run q k μ).Final ∨ Next)
    (app : ∀ f ws, q.view = .app f ws → Next)
    (escape : ∀ v, q.view = .escape v → Next) :
    (State.run q k μ).Final ∨ Next := by
  have hparts := h
  obtain ⟨Ψ,R,a,b,e,e1,hs,hq,hrest⟩ := hparts
  obtain ⟨cap,code⟩ := q
  cases code with
  | builderLet kind body =>
    obtain ⟨l,hl,_⟩ := hs.fresh
    exact .inr (ordinary trivial ⟨_,_,.E_BuilderNew rfl hl⟩)
  | builderOp kind op r args => exact .inr (ordinary trivial (h.builder_progress hP hPB hB rfl))
  | ret v => exact ret _ rfl
  | letIn m n => exact .inr (ordinary trivial ⟨_,_,.E_Let rfl⟩)
  | app f ws => exact .inr (app _ _ rfl)
  | ite v m n =>
    obtain ⟨c,hc,_⟩ := h.if_inputs hP hPB hB rfl
    have hv : (Closure.mk cap (.ite v m n)).view = .ite (.const (.boolean c)) m n := by
      change Comp.ite (closeVal cap v) m n = _
      simp only [Closure.capture] at hc
      rw [hc]
    cases c
    · exact .inr (ordinary trivial ⟨_,_,.E_IfF hv⟩)
    · exact .inr (ordinary trivial ⟨_,_,.E_IfT hv⟩)
  | «match» v arms => exact .inr (ordinary trivial ⟨_,_,.E_Match rfl⟩)
  | lazyC m =>
    obtain ⟨l,hl,_⟩ := hs.fresh
    exact .inr (ordinary trivial ⟨_,_,.E_Lazy rfl hl⟩)
  | escape v => exact .inr (escape _ rfl)
  | use v m => exact .inr (ordinary trivial ⟨_,_,.E_Use rfl⟩)
  | handle m cs => exact .inr (ordinary trivial ⟨_,_,.E_Handle rfl⟩)
  | resume w v => exact .inr (ordinary trivial (h.resume_progress rfl))
  | externalCall f ts vs =>
    obtain ⟨_,_,_,_,_,hst,_⟩ := StateTyE.external_response_step hP hPB hB h rfl
    exact .inr (ordinary trivial ⟨_,_,hst⟩)
  | issuePathBases b =>
    obtain ⟨cap',Γ,Φ,Rs,code0,as,es,L,ρ,hqe,hcap,hbody,hL,hR,ha,he,hd⟩ := hq.open_zero
    obtain ⟨_,hcode⟩ := Closure.mk.inj hqe
    obtain ⟨sg,hsig,hk,hop,_⟩ := hbody.inv_issuePathBases (resolve_issue hcode.symm)
    exact .inr (ordinary trivial ⟨_,_,.E_IssuePathBases rfl hsig hk hop hσ⟩)
  | checkAt kind name shape bases pattern input index =>
    obtain ⟨next,hst,_⟩ := StateTyE.at_step hP hPB hB hσ h rfl
    exact .inr (ordinary trivial ⟨_,_,hst⟩)
  | meth v m ss es ws rs =>
    exact .inr (ordinary trivial (h.method_progress_ranges hP hPB hB rfl))

/-- 旧の run の状態の進行。 -/
theorem StateTyE.run_progress {P B σ Eb q k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (legacy : B.LegacyKinds) (hσ : σ.Valid) (hEb : BuiltinOnly P B Eb)
    (h : StateTyE P B σ Eb (.run q k μ)) :
    (State.run q k μ).Final ∨ ∃ l s', Step P B σ (.run q k μ) l s' :=
  h.run_progress_with hP hPB hB hσ (fun _ step => step)
    (fun _ => h.return_progress hP hPB hB)
    (fun _ _ => h.app_progress hP hPB hdecl hB legacy hEb)
    (fun _ => h.escape_progress hP hPB hB)

/-- 進行。型が付いた状態は終端であるか、遷移を持つ。 -/
theorem StateTyE.progress {P B σ Eb s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (legacy : B.LegacyKinds) (hσ : σ.Valid) (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb s) :
    s.Final ∨ ∃ l s', Step P B σ s l s' := by
  cases s with
  | run q k μ => exact h.run_progress hP hPB hdecl hB legacy hσ hEb
  | matchRun v cap arms next k μ => exact .inr (h.match_progress hP hPB hB)
  | error rs k μ => exact h.error_progress hB
  | exit n rs k μ => exact h.exit_progress hB

private theorem releaseHead_of_not {k : Cont} (h : ¬ k.NoReleaseHead) :
    ∃ v tail, k = .release v :: tail := by
  cases k with
  | nil => exact (h trivial).elim
  | cons f k =>
    cases f with
    | release v => exact ⟨v, k, rfl⟩
    | _ => exact (h trivial).elim

private theorem ConfigTyE.return_progress {P B σ Eb reply q k μ R v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb (.run q k μ, R)) (view : q.view = .ret v) :
    (State.run q k μ).Final ∨ ∃ l c', ConfigStep P B σ reply (.run q k μ, R) l c' := by
  by_cases ordinary : k.NoReleaseHead
  · exact (h.1.return_progress hP hPB hB.toCoreAssumptions view).imp id
      (lift_ordinary (by simpa [State.ResourceIndependent, view] using ordinary))
  · obtain ⟨resource, tail, rfl⟩ := releaseHead_of_not ordinary
    obtain ⟨_, _, _, _, _, _, _, _, _, cont, _⟩ := h.1
    obtain ⟨out, R', response⟩ := cont.stateful_release_response_exists hB h.2
    exact .inr ⟨_, _, .E_Release view response⟩

private theorem ConfigTyE.escape_progress {P B σ Eb reply q k μ R v}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb (.run q k μ, R)) (view : q.view = .escape v) :
    ∃ l c', ConfigStep P B σ reply (.run q k μ, R) l c' := by
  by_cases ordinary : k.NoReleaseHead
  · exact lift_ordinary (by simpa [State.ResourceIndependent, view] using ordinary)
      (h.1.escape_progress hP hPB hB.toCoreAssumptions view)
  · obtain ⟨resource, tail, rfl⟩ := releaseHead_of_not ordinary
    obtain ⟨_, _, _, _, _, _, _, _, _, cont, _⟩ := h.1
    obtain ⟨out, R', response⟩ := cont.stateful_release_response_exists hB h.2
    exact ⟨_, _, .E_EscRel view response⟩

private theorem ConfigTyE.error_progress {P B σ Eb reply rs k μ R}
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb (.error rs k μ, R)) :
    (State.error rs k μ).Final ∨ ∃ l c', ConfigStep P B σ reply (.error rs k μ, R) l c' := by
  by_cases ordinary : k.NoReleaseHead
  · exact (h.1.error_progress hB.toCoreAssumptions).imp id (lift_ordinary ordinary)
  · obtain ⟨resource, tail, rfl⟩ := releaseHead_of_not ordinary
    obtain ⟨_, _, _, _, _, _, cont, _⟩ := h.1
    obtain ⟨out, R', response⟩ := cont.stateful_release_response_exists hB h.2
    exact .inr ⟨_, _, .E_ErrRel response⟩

private theorem ConfigTyE.exit_progress {P B σ Eb reply n rs k μ R}
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb (.exit n rs k μ, R)) :
    (State.exit n rs k μ).Final ∨ ∃ l c', ConfigStep P B σ reply (.exit n rs k μ, R) l c' := by
  by_cases ordinary : k.NoReleaseHead
  · exact (h.1.exit_progress hB.toCoreAssumptions).imp id (lift_ordinary ordinary)
  · obtain ⟨resource, tail, rfl⟩ := releaseHead_of_not ordinary
    obtain ⟨_, _, _, _, _, _, cont, _⟩ := h.1
    obtain ⟨out, R', response⟩ := cont.stateful_release_response_exists hB h.2
    exact .inr ⟨_, _, .E_ExitRel response⟩

/-- 末尾効果を固定した構成の進行。 -/
theorem ConfigTyE.progress {P B σ Eb reply c}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid) (hEb : BuiltinOnly P B Eb)
    (h : ConfigTyE P B σ Eb c) :
    c.state.Final ∨ ∃ l c', ConfigStep P B σ reply c l c' := by
  obtain ⟨s, R⟩ := c
  change s.Final ∨ ∃ l c', ConfigStep P B σ reply (s, R) l c'
  cases s with
  | run q k μ =>
    exact h.1.run_progress_with hP hPB hB.toCoreAssumptions hσ lift_ordinary
      (fun _ => h.return_progress hP hPB hB)
      (fun _ _ => h.app_progress hP hPB hdecl hB hEb)
      (fun _ => h.escape_progress hP hPB hB)
  | matchRun v cap arms next k μ =>
    exact .inr (lift_ordinary trivial (h.1.match_progress hP hPB hB.toCoreAssumptions))
  | error rs k μ => exact h.error_progress hB
  | exit n rs k μ => exact h.exit_progress hB

/-- 構成が型付きなら、終端であるか同じ状態付き応答表の下で一段進める。 -/
theorem config_progress (P : Program) (B : Builtins) (σ : PathEnv) (reply : Builtins.StatefulResponses) :
    ConfigProgressStatement P B σ reply := by
  intro hP hPB hdecl hB c hc
  obtain ⟨⟨hσ, Eb, he, typed⟩, wf⟩ := hc
  exact ConfigTyE.progress hP hPB hdecl hB hσ he ⟨typed, wf⟩

end
end Benitoite.Release.Refinement
