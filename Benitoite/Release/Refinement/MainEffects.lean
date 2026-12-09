import Benitoite.Release.Refinement.MainTheorems

/-! # 空のエフェクトの状態の事象の排除

空の末尾効果を持つ状態について、IO・解放・起点発行の事象と未処理の操作を排除する補題を置く。資源表を含む構成の
エフェクトの健全性（`MainConfigEffects` の `config_effect_soundness`）が、構成の状態の成分にこれらを適用する。
`legacy_effect_soundness` は資源表を持たない旧の関係についての補題であり、公開の主定理ではない。 -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 専用の発行の view を持つ閉包の効果は、発行の効果を覆う。 -/
theorem ClosureTy.issue_path_bases_effect {P B Ψ R q a e b}
    (hq : ClosureTy P B Ψ [] R q a e) (hv : q.view = .issuePathBases b) :
    Eff.Covers [] [] e (Eff.single processEnvironmentEff) := by
  obtain ⟨cap,Γ,Φ,Rs,m,as,es,L,ρ,rfl,hc,hbody,hl,hr,rfl,rfl,hrs⟩ := hq.open_zero
  have hm : m = .issuePathBases b := by
    cases m
    case issuePathBases b0 => cases hv; rfl
    case checkAt k o sh bs p v ix =>
      cases bs <;> (simp only [Comp.resolveLocals,Closure.view] at hv; injection hv)
    all_goals (simp only [Comp.resolveLocals,Closure.view] at hv; injection hv)
  obtain ⟨_,_,_,_,_,_,_,_,hcov⟩ := hbody.inv_issuePathBases hm
  have hh := hcov.bind (Δ := []) (Ψ := []) (valEnv cap.env)
  change Eff.Covers [] [] (cap.closeEff es) (cap.closeEff (Eff.single processEnvironmentEff)) at hh
  simpa only [Capture.closeEff,Eff.subst_values_single] using hh

private theorem empty_no_name {l ix} (h : Eff.empty.mem (.name l ix)) : False := by
  cases h

private theorem release_no_empty {P B σ Ψ R e k a b Re v}
    (hN : NoStateHandled P B) (hk : ContTy P B σ Ψ R e k a b Eff.empty Re)
    (hf : Frame.release v ∈ k) : False :=
  empty_no_name (hk.framesOk hN _ hf).2

private theorem primitive_no_empty {P B σ q b s ts es rs ws k μ}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eff.empty (.run q k μ))
    (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hsig : B.sig b = some s) (hkind : s.kind = .io ∨ s.kind = .exit) (hn : NoHandler k (.prim b)) : False := by
  obtain ⟨Ψ,R,a,z,e,l,bs,ix,hcont,he,hb,hm⟩ := h.primitive_effect_input hP hPB hB hv hsig hkind
  obtain ⟨ix2,hm2,_⟩ := hcont.name_end_ix hm
    (fun cap cs jx hf => hdecl.operation_not_handled he hb (hn cap cs hf))
  exact empty_no_name hm2

/-- 空の末尾効果を持つ状態には、IO・解放・起点発行の事象を出す遷移がない。 -/
theorem StateTyE.no_event {P B σ s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eff.empty s) : ∀ ev s', ¬ Step P B σ s (some ev) s' := by
  intro ev s' hst
  have hN := hdecl.noStateHandled hB
  cases hst with
  | E_IO hv hs hk hn _ =>
    exact primitive_no_empty hP hPB hdecl hB h hv hs (Or.inl hk) hn
  | E_IOErr hv hs hk hn _ =>
    exact primitive_no_empty hP hPB hdecl hB h hv hs hk hn
  | E_Exit hv hs hk hn _ =>
    exact primitive_no_empty hP hPB hdecl hB h hv hs (Or.inr hk) hn
  | E_IssuePathBases hv hs hk _ _ =>
    obtain ⟨Ψ,R,a,b,e,e1,_,hq,hsub,hcont,_⟩ := h
    have hm : (Eff.single processEnvironmentEff).mem (.name processEnvironmentEff (.fixed .top)) := by
      simp [Eff.single,Eff.mem,Eff.test,Eff.atoms]
    obtain ⟨atom,ha,hcover⟩ := (hq.issue_path_bases_effect hv).1 _ hm
    obtain ⟨ix,rfl⟩ := hcover.name_right
    obtain ⟨jx,hj,_⟩ := hcont.name_end_ix (hsub.1 _ ha)
      (fun _ _ _ _ => hB.pathBases_never_handled hdecl hs hk)
    exact empty_no_name hj
  | E_Release | E_RelErr | E_EscRel | E_EscRelErr =>
    obtain ⟨_,_,_,_,_,_,_,_,_,hk,_⟩ := h
    exact release_no_empty hN hk List.mem_cons_self
  | E_ErrRel | E_ErrRelErr | E_ExitRel | E_ExitRelErr =>
    obtain ⟨_,_,_,_,_,_,hk,_⟩ := h
    exact release_no_empty hN hk List.mem_cons_self

/-- 処理する枠のない操作の呼出しは、終端ではない。 -/
theorem UnhandledOp.not_final {s} (h : UnhandledOp s) : ¬ s.Final := by
  cases s with
  | run q k μ =>
    intro hf
    cases k with
    | cons f k => cases hf
    | nil =>
      obtain ⟨v,hv⟩ := hf
      simp [UnhandledOp,hv] at h
  | _ => cases h

/-- 処理する枠のない操作の呼出しには、一段の規則がない。 -/
theorem UnhandledOp.not_step {P B σ s} (h : UnhandledOp s) :
    ∀ label dest, ¬ Step P B σ s label dest := by
  intro label dest hst
  cases hst <;> simp_all [UnhandledOp]
  case E_Lam q f signature body ws k μ hv hc ha =>
    cases f <;> simp_all [closeVal]
  case E_AtOk => simp_all [Closure.view]
  case E_AtError => simp_all [Closure.view]
  case E_AtPrepareError => simp_all [Closure.view]
  case E_Op o ts ws k μ k1 cs k2 c κ q cap hv hs hc hf =>
    have hh := h cap cs (by rw [hs.1]; simp)
    rw [hs.2.1] at hh
    cases hh
  case E_OpFail T E' v k μ k1 E body k2 κ q cap hv hs hf =>
    have hh := h cap [.fail E body] (by rw [hs.1]; simp)
    rw [hs.2.1] at hh
    cases hh

/-- 進行の条件を満たす型付きの状態は、処理されない操作の呼出しではない。 -/
theorem StateTyE.no_unhandledOp {P B σ Eb s}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (_hσ : σ.Valid) (hEb : BuiltinOnly P B Eb) (h : StateTyE P B σ Eb s) : ¬ UnhandledOp s := by
  intro hu
  cases s with
  | run q k μ =>
    cases hv : q.view with
    | app f ws =>
      cases f with
      | raise t e =>
        obtain ⟨label, dest, step⟩ := h.raise_progress hP hPB hB hEb hv
        exact hu.not_step label dest step
      | op o ts rs =>
        obtain ⟨label, dest, step⟩ := h.operation_progress_ranges hP hPB hdecl hB hEb hv
        exact hu.not_step label dest step
      | _ => simp [UnhandledOp, hv] at hu
    | _ => simp [UnhandledOp, hv] at hu
  | _ => cases hu

/-- 旧の関係のエフェクトの健全性。空の効果で型付けした閉包から旧の関係で到達する全状態について、事象と未処理の
操作を排除する。資源表を含む構成の言明は `MainConfigEffects` の `config_effect_soundness` である。 -/
theorem legacy_effect_soundness (P : Program) (B : Builtins) (σ : PathEnv) :
    P.WellFormed → P.WellTyped B → P.EffectsOk B → B.CoreAssumptions P →
      ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
        ∀ evs s, Steps P B σ (.run q [] Store.empty) evs s →
          (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s := by
  intro hP hPB hdecl hB q a hq hstart evs s hsteps
  have hσ := hstart.prepared.ready.1
  have h0 := state_initial_typing P B σ hP hPB hB q a Eff.empty hq hstart
  have h := h0.steps_preserved hP hPB hdecl hB hσ hsteps
  exact ⟨h.no_event hP hPB hdecl hB,
    h.no_unhandledOp hP hPB hdecl hB hσ ⟨rfl,fun _ hm => by cases hm⟩⟩

/-- ラムダ名を条件に含めない閉じ方から、旧の関係の同じ到達状態の二条件を得る。名前の整形式は型付けから供給し、
範囲閉性は別に要求する。 -/
theorem legacy_effect_soundness_noLamNames (P : Program) (B : Builtins) (σ : PathEnv)
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (q : Closure) (a : Ty) (hq : ClosureTy P B StoreTy.empty [] none q a Eff.empty)
    (had : q.Adequate σ) (hc : q.ClosedNoLamNames 0)
    (hp : InitialPrepared P B σ (.run q [] Store.empty)) (hranges : q.RangesClosed) :
    ∀ evs s, Steps P B σ (.run q [] Store.empty) evs s →
      (∀ ev s', ¬ Step P B σ s (some ev) s') ∧ ¬ UnhandledOp s :=
  legacy_effect_soundness P B σ hP hPB hdecl hB q a hq
    (StartCondition.of_typed_noLamNames hq had hc hp hranges)

end
end Benitoite.Release.Refinement
