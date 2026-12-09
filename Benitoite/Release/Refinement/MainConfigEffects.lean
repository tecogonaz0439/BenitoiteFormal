import Benitoite.Release.Refinement.MainEffects

/-! # 資源表を含む構成のエフェクトの健全性と公開の観測

設計書 01-12「Properties to verify」の性質 3（エフェクトの健全性）を、資源表を含む構成の遷移 `ConfigStep` の上で述べる。

- 一段の事象は、継続の末尾の効果が被覆する（`ConfigTyE.event_covered`）。IO の事象はその操作の名前、解放の事象は
  `State`、起点の発行は `Process.Environment` を要求する（`Event.Covered`）。明示 close の事象は、署名の潜在効果
  `State` から被覆を得る。
- 空の効果はどの事象も被覆しない。したがって空の効果で型付けした開始の閉包から到達した構成は、事象を伴う遷移を
  持たず、処理されない操作を呼ばない（`config_effect_soundness`）。資源表も開始時の空の表のままである。
- 公開の観測の列に加える解放の事象は、明示 close の呼出しの一件と、自動解放で実際に解放を始めた応答の一件だけである
  （`ConfigStep.release_event_source`）。明示 close の呼出しは、解放済みの資源に対しても一件を出す
  （`ConfigStep.close_call_event`）。解放済みの資源の自動解放は事象を出さず、資源表を変えない
  （`Builtins.AutomaticRelease.of_closed`）。

`config_effect_soundness` は公開の主定理である。`MainEffects` の `legacy_effect_soundness` は資源表を持たない旧の関係
についての補題であり、構成の言明に置き換えた旧の公開言明の内容を、資源を扱わない旧の模型の埋込み（`MainConfigTheorems`）
のために残す。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 効果の被覆の補助 -/

private theorem covers_point {E : Eff} {a b : Atom} (hb : E.mem b) (hc : b.Covers a) :
    E.Covers [] [] (.mk (fun x => decide (x = a)) []) := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · have hx' : x = a := by simpa [Eff.mem, Eff.test, Eff.atoms] using hx
    subst hx'
    exact ⟨b, hb, hc⟩
  · obtain ⟨y, hy, _⟩ := ht
    simp [Eff.fails] at hy

private theorem covers_single {E : Eff} {l : EffName} {b : Atom}
    (hb : E.mem b) (hc : b.Covers (.name l (.fixed .top))) : E.Covers [] [] (Eff.single l) :=
  covers_point hb hc

private theorem release_covered {B : Builtins} {E : Eff} {v : Val} {e : Option ErrKind}
    (hm : E.mem (.name stateEff (.fixed .top))) : (Event.release v e).Covered B [] [] E :=
  covers_single hm (Atom.Covers.refl _)

private theorem state_covered {outer inner : Eff} (h : Eff.Covers [] [] outer inner)
    (hm : inner.mem (.name stateEff (.fixed .top))) : outer.mem (.name stateEff (.fixed .top)) := by
  obtain ⟨a, ha, hcov⟩ := h.1 _ hm
  obtain ⟨ix, rfl⟩ := hcov.name_right
  cases ix with
  | rvar i => cases hcov
  | fixed r =>
    have hr : r = .top := (RangeExpr.covers_top_iff _).mp hcov.2
    rwa [hr] at ha

/-- 空の効果は、どの事象も被覆しない。 -/
theorem Event.not_covered_empty {B : Builtins} (ev : Event) : ¬ ev.Covered B [] [] Eff.empty := by
  cases ev with
  | io b ws o obs =>
    rintro ⟨s, l, r, _, _, hc⟩
    obtain ⟨x, hx, _⟩ := hc.1 (.name l r) (by simp [Eff.mem, Eff.test, Eff.atoms])
    cases hx
  | release v e =>
    intro hc
    have hc' : Eff.Covers [] [] Eff.empty (Eff.single stateEff) := hc
    obtain ⟨x, hx, _⟩ := hc'.1 (.name stateEff (.fixed .top))
      (by simp [Eff.single, Eff.mem, Eff.test, Eff.atoms])
    cases hx
  | pathBases b ρ =>
    intro hc
    have hc' := Event.covered_pathBases.mp hc
    obtain ⟨x, hx, _⟩ := hc'.1 (.name processEnvironmentEff (.fixed .top))
      (by simp [Eff.single, Eff.mem, Eff.test, Eff.atoms])
    cases hx

/-! ## 署名の効果から呼出しの効果へ -/

private theorem signature_effect (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    (signatureTel ns ps r e).effect = e := by
  induction ns generalizing ps with
  | nil => rfl
  | cons n ns ih => cases ps <;> simp only [signatureTel, Tel.effect, ih]

/-- 束縛は、範囲を固定した名前の原子を消さない。 -/
private theorem tel_bind_fixed {l : EffName} {r : RangeExpr} :
    ∀ (t : Tel) (θ : SubstEnv), t.effect.mem (.name l (.fixed r)) →
      (Tel.bind θ t).effect.mem (.name l (.fixed r))
  | .done a e, θ, h => by
    rw [Tel.bind_done]
    change (Eff.bind θ e).mem _
    rw [Eff.bind, Eff.mem_norm]
    exact (Eff.mem_rawBind θ e _).mpr (Or.inl ⟨.name l (.fixed r), h, rfl, trivial⟩)
  | .param n a t, θ, h => by
    rw [Tel.bind_param]
    exact tel_bind_fixed t θ.up h

private theorem tel_param_bind_fixed {l : EffName} {r : RangeExpr} {n : String} {a : Ty} {t : Tel}
    {θ : SubstEnv} (h : (Tel.param n a t).effect.mem (.name l (.fixed r))) :
    (Tel.bind θ t).effect.mem (.name l (.fixed r)) :=
  tel_bind_fixed t θ h

/-- 実引数の型付けが返す効果は、望遠鏡の末尾の効果の、範囲を固定した名前の原子を含む。 -/
private theorem arguments_fixed {P B Ψ Q C Γ Φ vs t a e} {l : EffName} {r : RangeExpr}
    (h : HasTypeTelArgsQ P B Ψ Q C Γ Φ vs t a e) (hm : t.effect.mem (.name l (.fixed r))) :
    e.mem (.name l (.fixed r)) := by
  match h, hm with
  | .done _, hm => exact hm
  | .param _ _ ht, hm => exact arguments_fixed ht (tel_param_bind_fixed hm)
termination_by structural vs

/-- 型付きの明示 close の呼出しは、継続の末尾に `State` を要求する。署名の潜在効果が `State` であることを
状態付きの信頼条件（`resource_shape`）から得て、実引数の効果と継続の末尾へ移す。 -/
private theorem close_state_end {P B σ Eb reply q k μ b ts es ws sg kind} {rs : List RangeExpr}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) ws)
    (hsig : B.sig b = some sg) (hkey : ResourceOperation.lookup b = some (.call (.close kind))) :
    Eb.mem (.name stateEff (.fixed .top)) := by
  have hN := hdecl.noStateHandled hB.toCoreAssumptions
  obtain ⟨Ψ, R, a, z, e, e1, hs, hq, he, hk, _, hcl, _, _, hranges⟩ := h
  obtain ⟨r, ef, args, _, hcov⟩ := hq.primitive_view_inputs hP hPB hB.toCoreAssumptions
    hs.wf hs.sorted hs.declared hranges.1 hcl hv hsig
  have heff : sg.eff = Eff.single stateEff := (hB.resource_shape b sg _ hsig hkey).2
  have h0 : sg.tel.effect.mem (.name stateEff (.fixed .top)) := by
    show (signatureTel sg.names sg.params sg.ret sg.eff).effect.mem _
    rw [signature_effect, heff]
    simp [Eff.single, Eff.mem, Eff.test, Eff.atoms]
  have h1 : (Tel.instR rs sg.tel).effect.mem (.name stateEff (.fixed .top)) := by
    rw [Tel.instR_eq_bind]
    exact tel_bind_fixed _ _ h0
  have h2 : (instantiatedTel (Tel.instR rs sg.tel) (Ty.normTys ts) (es.map Eff.norm)).effect.mem
      (.name stateEff (.fixed .top)) :=
    tel_bind_fixed _ _ h1
  have h3 := arguments_fixed args.arguments h2
  exact hk.state_end hN (he.1 _ (state_covered hcov h3))

/-- 処理する枠のない IO・終了の呼出しの事象は、操作の名前の原子で継続の末尾が被覆する。 -/
private theorem io_covered {P B σ Eb q b s ts es rs ws k μ o obs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb (.run q k μ))
    (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws)
    (hsig : B.sig b = some s) (hkind : s.kind = .io ∨ s.kind = .exit) (hn : NoHandler k (.prim b)) :
    (Event.io b ws o obs).Covered B [] [] Eb := by
  obtain ⟨Ψ, R, a, z, e, l, bs, ix, hcont, he, hb, hm⟩ := h.primitive_effect_input hP hPB hB hv hsig hkind
  obtain ⟨jx, hj, _⟩ := hcont.name_end_ix hm
    (fun cap cs jx hf => hdecl.operation_not_handled he hb (hn cap cs hf))
  obtain ⟨s', hs', _, hop⟩ := hB.effect_ops l bs b he hb
  rw [hsig] at hs'
  cases hs'
  exact ⟨s, l, jx, hsig, hop, covers_point hj (Atom.Covers.refl _)⟩

/-! ## 一段の事象の被覆 -/

/-- 状態の遷移の事象は、継続の末尾の効果が被覆する。 -/
theorem StateTyE.event_covered {P B σ Eb s ev s'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B) (hB : B.CoreAssumptions P)
    (h : StateTyE P B σ Eb s) (hst : Step P B σ s (some ev) s') : ev.Covered B [] [] Eb := by
  have hN := hdecl.noStateHandled hB
  cases hst with
  | E_IO hv hs hk hn _ => exact io_covered hP hPB hdecl hB h hv hs (Or.inl hk) hn
  | E_IOErr hv hs hk hn _ => exact io_covered hP hPB hdecl hB h hv hs hk hn
  | E_Exit hv hs hk hn _ => exact io_covered hP hPB hdecl hB h hv hs (Or.inr hk) hn
  | E_IssuePathBases hv hs hk _ _ =>
    obtain ⟨Ψ, R, a, z, e, e1, _, hq, hsub, hcont, _⟩ := h
    have hm : (Eff.single processEnvironmentEff).mem (.name processEnvironmentEff (.fixed .top)) := by
      simp [Eff.single, Eff.mem, Eff.test, Eff.atoms]
    obtain ⟨atom, ha, hcover⟩ := (hq.issue_path_bases_effect hv).1 _ hm
    obtain ⟨ix, rfl⟩ := hcover.name_right
    obtain ⟨jx, hj, hcov⟩ := hcont.name_end_ix (hsub.1 _ ha)
      (fun _ _ _ _ => hB.pathBases_never_handled hdecl hs hk)
    exact Event.covered_pathBases.mpr (covers_single hj (hcov.trans hcover))
  | E_Release | E_RelErr | E_EscRel | E_EscRelErr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hk, _⟩ := h
    exact release_covered (hk.framesOk hN _ List.mem_cons_self).2
  | E_ErrRel | E_ErrRelErr | E_ExitRel | E_ExitRelErr =>
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := h
    exact release_covered (hk.framesOk hN _ List.mem_cons_self).2

/-- 自動解放の事象は、解放を始めた応答のときだけ一件であり、その成否を持つ。 -/
theorem ReleaseOutcome.event_eq_some {v : Val} {out : ReleaseOutcome} {ev : Event}
    (h : out.event v = some ev) : ∃ err, out = .released err ∧ ev = .release v err := by
  cases out with
  | released err => exact ⟨err, rfl, (Option.some.inj h).symm⟩
  | alreadyClosed => simp [ReleaseOutcome.event] at h
  | invalid _ => simp [ReleaseOutcome.event] at h

/-- 自動解放の事象がないのは、解放を始めなかった応答（解放済み・不適合）に限る。 -/
theorem ReleaseOutcome.event_eq_none {v : Val} {out : ReleaseOutcome} :
    out.event v = none ↔ ∀ err, out ≠ .released err := by
  constructor
  · intro h err hout
    subst hout
    simp [ReleaseOutcome.event] at h
  · intro h
    cases out with
    | released err => exact (h err rfl).elim
    | alreadyClosed => rfl
    | invalid _ => rfl

/-- 構成の遷移の事象は、継続の末尾の効果が被覆する。 -/
theorem ConfigTyE.event_covered {P B σ Eb reply c label c'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb c) (step : ConfigStep P B σ reply c label c') :
    ∀ ev, label = some ev → ev.Covered B [] [] Eb := by
  have hN := hdecl.noStateHandled hB.toCoreAssumptions
  intro ev hl
  obtain ⟨hs, _⟩ := h
  cases step with
  | E_Ordinary _ hst =>
    subst hl
    exact hs.event_covered hP hPB hdecl hB.toCoreAssumptions hst
  | E_InternalPrim _ _ _ hst =>
    subst hl
    exact hs.event_covered hP hPB hdecl hB.toCoreAssumptions hst
  | E_ResourceClose hv hsig _ hkey _ =>
    obtain rfl := (Option.some.inj hl).symm
    exact release_covered (close_state_end hP hPB hdecl hB hs hv hsig hkey)
  | E_ResourceCloseErr hv hsig _ hkey _ =>
    obtain rfl := (Option.some.inj hl).symm
    exact release_covered (close_state_end hP hPB hdecl hB hs hv hsig hkey)
  | E_IO hv hsig hk hn _ =>
    obtain rfl := (Option.some.inj hl).symm
    exact io_covered hP hPB hdecl hB.toCoreAssumptions hs hv hsig (Or.inl hk) hn
  | E_IOErr hv hsig hk hn _ =>
    obtain rfl := (Option.some.inj hl).symm
    exact io_covered hP hPB hdecl hB.toCoreAssumptions hs hv hsig hk hn
  | E_Exit hv hsig hk hn _ =>
    obtain rfl := (Option.some.inj hl).symm
    exact io_covered hP hPB hdecl hB.toCoreAssumptions hs hv hsig (Or.inr hk) hn
  | E_Release _ _ | E_EscRel _ _ =>
    obtain ⟨_, rfl, rfl⟩ := ReleaseOutcome.event_eq_some hl
    obtain ⟨_, _, _, _, _, _, _, _, _, hk, _⟩ := hs
    exact release_covered (hk.framesOk hN _ List.mem_cons_self).2
  | E_ErrRel _ | E_ExitRel _ =>
    obtain ⟨_, rfl, rfl⟩ := ReleaseOutcome.event_eq_some hl
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := hs
    exact release_covered (hk.framesOk hN _ List.mem_cons_self).2
  | E_Prim | E_Err | E_ResourceRequest | E_ResourceRequestErr | E_OpPrim | E_Use | E_Resume
  | E_ResumeErr | E_Drop | E_DropRel | E_EscDrop | E_EscDropRel | E_ErrDrop | E_ErrDropRel
  | E_ExitDrop | E_ExitDropRel => cases hl

/-! ## 空の効果の実行 -/

/-- 空の末尾効果を持つ構成には、事象を伴う遷移がない。 -/
theorem ConfigTyE.no_event {P B σ reply c}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eff.empty c) : ∀ ev c', ¬ ConfigStep P B σ reply c (some ev) c' :=
  fun ev _ step => Event.not_covered_empty ev (h.event_covered hP hPB hdecl hB step ev rfl)

/-- 空の末尾効果を持つ構成の一段は、事象を出さず、資源表を変えない。解放の枠は `State` を要求するため現れず、
明示 close と IO は事象を出すため現れない。 -/
theorem ConfigTyE.empty_step_silent {P B σ reply c label c'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eff.empty c) (step : ConfigStep P B σ reply c label c') :
    label = none ∧ c'.resources = c.resources := by
  have hnone : label = none := by
    cases hlabel : label with
    | none => rfl
    | some ev =>
      exact (Event.not_covered_empty ev (h.event_covered hP hPB hdecl hB step ev hlabel)).elim
  refine ⟨hnone, ?_⟩
  have hN := hdecl.noStateHandled hB.toCoreAssumptions
  obtain ⟨hs, _⟩ := h
  cases step with
  | E_ResourceClose | E_ResourceCloseErr => simp [ResourceFunction.event] at hnone
  | E_IO | E_IOErr | E_Exit => cases hnone
  | E_Release | E_EscRel =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hk, _⟩ := hs
    have hm := (hk.framesOk hN _ List.mem_cons_self).2
    cases hm
  | E_ErrRel | E_ExitRel =>
    obtain ⟨_, _, _, _, _, _, hk, _⟩ := hs
    have hm := (hk.framesOk hN _ List.mem_cons_self).2
    cases hm
  | E_Ordinary | E_InternalPrim | E_Prim | E_Err | E_ResourceRequest | E_ResourceRequestErr
  | E_OpPrim | E_Use | E_Resume | E_ResumeErr | E_Drop | E_DropRel | E_EscDrop | E_EscDropRel
  | E_ErrDrop | E_ErrDropRel | E_ExitDrop | E_ExitDropRel => rfl

/-- 空の末尾効果の構成から始めた有限列は、事象を一件も出さず、資源表を変えない。 -/
theorem ConfigTyE.empty_steps_silent {P B σ reply source events dest}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (hσ : σ.Valid)
    (h : ConfigTyE P B σ Eff.empty source) (trace : ConfigSteps P B σ reply source events dest) :
    events = [] ∧ dest.resources = source.resources := by
  revert h
  induction trace with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons step _ ih =>
    intro h
    obtain ⟨hl, hr⟩ := h.empty_step_silent hP hPB hdecl hB step
    obtain ⟨he, hr'⟩ := ih (h.step_preserved hP hPB hdecl hB hσ step)
    subst hl
    exact ⟨by simp [he], hr'.trans hr⟩

/-- 資源表を含む構成のエフェクトの健全性。空の効果で型が付いた閉包を空の資源表から始めた実行が到達した構成は、
事象を伴う遷移をせず、どの `handle` の枠も処理しない操作を呼ばない。 -/
def ConfigEffectSoundnessStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ q a, ClosureTy P B StoreTy.empty [] none q a Eff.empty → StartCondition P B σ q →
      ∀ evs c, ConfigSteps P B σ reply (Config.initial q) evs c →
        (∀ ev c', ¬ ConfigStep P B σ reply c (some ev) c') ∧ ¬ UnhandledOp c.state

/-- 資源表を含む構成のエフェクトの健全性の証明。 -/
theorem config_effect_soundness (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigEffectSoundnessStatement P B σ reply := by
  intro hP hPB hdecl hB q a hq hstart evs c hsteps
  have hσ := hstart.prepared.ready.1
  have h0 := config_initial_typing hP hPB hB.toCoreAssumptions hq hstart
  have h := h0.steps_preserved hP hPB hdecl hB hσ hsteps
  exact ⟨h.no_event hP hPB hdecl hB,
    h.1.no_unhandledOp hP hPB hdecl hB.toCoreAssumptions hσ ⟨rfl, fun _ hm => by cases hm⟩⟩

/-- 同じ前提の実行は、事象の列が空で、到達した構成の資源表は開始時の空の表である。 -/
theorem config_effect_soundness_resources {P B σ reply q a}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (hq : ClosureTy P B StoreTy.empty [] none q a Eff.empty) (hstart : StartCondition P B σ q) :
    ∀ evs c, ConfigSteps P B σ reply (Config.initial q) evs c →
      evs = [] ∧ c.resources = ResourceState.empty := by
  intro evs c hsteps
  have hσ := hstart.prepared.ready.1
  have h0 := config_initial_typing hP hPB hB.toCoreAssumptions hq hstart
  exact h0.empty_steps_silent hP hPB hdecl hB hσ hsteps

/-! ## 公開の観測の列に加える解放の事象 -/

/-- 明示 close の呼出しの一段は、値を返す場合も実行時エラーで止まる場合も、解放済みの資源に対する呼出しでも、
その引数についての解放の事象を一件出す。 -/
theorem ConfigStep.close_call_event {P B σ reply c label c' q k μ b ts es arg sg} {rs : List RangeExpr}
    (step : ConfigStep P B σ reply c label c') (hc : c.state = .run q k μ)
    (hv : q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) [arg])
    (hsig : B.sig b = some sg) (hkind : sg.kind = .resourceClose) :
    ∃ err, label = some (.release arg err) := by
  have same : ∀ {b' ts' es' rs' ws' sg'}, q.view = .app (.prim b' ts' es' rs') ws' →
      B.sig b' = some sg' → sg'.kind = .resourceClose ∧ ws' = [arg] := by
    intro b' ts' es' rs' ws' sg' hv' hs'
    rw [hv] at hv'
    injection hv' with hf hw
    injection hf with hb
    subst hb
    rw [hsig] at hs'
    cases hs'
    exact ⟨hkind, hw.symm⟩
  cases step with
  | E_Ordinary hind _ =>
    simp only [Config.state] at hc
    subst hc
    simp [State.ResourceIndependent, hv] at hind
  | E_InternalPrim hv' hs' hk' _ =>
    simp only [Config.state, State.run.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [(same hv' hs').1] at hk'
    exact hk'.elim
  | E_Prim hv' hs' hk' _ _ | E_Err hv' hs' hk' _ _ | E_ResourceRequest hv' hs' hk' _ _
  | E_ResourceRequestErr hv' hs' hk' _ _ | E_IO hv' hs' hk' _ _ | E_Exit hv' hs' hk' _ _ =>
    simp only [Config.state, State.run.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [(same hv' hs').1] at hk'
    cases hk'
  | E_IOErr hv' hs' hk' _ _ | E_OpPrim hv' hs' hk' _ _ _ =>
    simp only [Config.state, State.run.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [(same hv' hs').1] at hk'
    rcases hk' with h | h <;> cases h
  | E_ResourceClose hv' hs' _ _ _ | E_ResourceCloseErr hv' hs' _ _ _ =>
    simp only [Config.state, State.run.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have hw := (same hv' hs').2
    injection hw with ha
    subst ha
    exact ⟨_, rfl⟩
  | E_Use hv' | E_Resume hv' _ | E_ResumeErr hv' _ | E_Release hv' _ | E_EscRel hv' _
  | E_Drop hv' _ | E_DropRel hv' _ | E_EscDrop hv' _ | E_EscDropRel hv' _ =>
    simp only [Config.state, State.run.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [hv] at hv'
    cases hv'
  | E_ErrRel _ | E_ExitRel _ | E_ErrDrop _ | E_ErrDropRel _ | E_ExitDrop _ | E_ExitDropRel _ =>
    simp [Config.state] at hc

/-- 公開の観測の列の解放の事象は、明示 close の呼出しの一件か、自動解放で実際に解放を始めた応答の一件である。
解放済み・不適合の資源の自動解放は事象を出さない（`ReleaseOutcome.event_eq_some`）。 -/
theorem ConfigStep.release_event_source {P B σ reply c label c' v err}
    (step : ConfigStep P B σ reply c label c') (hl : label = some (.release v err)) :
    (∃ q k μ b ts es, ∃ rs : List RangeExpr, ∃ sg kind, c.state = .run q k μ ∧
        q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) [v] ∧ B.sig b = some sg ∧
        sg.kind = .resourceClose ∧ ResourceOperation.lookup b = some (.call (.close kind))) ∨
      reply.releaseResponse v c.resources (.released err) c'.resources := by
  cases step with
  | E_Ordinary hind hst =>
    subst hl
    cases hst with
    | E_Release hv _ | E_RelErr hv _ | E_EscRel hv _ | E_EscRelErr hv _ =>
      simp [State.ResourceIndependent, hv, Cont.NoReleaseHead] at hind
    | E_ErrRel _ | E_ErrRelErr _ | E_ExitRel _ | E_ExitRelErr _ =>
      simp [State.ResourceIndependent, Cont.NoReleaseHead] at hind
  | E_InternalPrim hv _ _ hst =>
    subst hl
    cases hst with
    | E_Release hv' _ | E_RelErr hv' _ | E_EscRel hv' _ | E_EscRelErr hv' _ =>
      rw [hv] at hv'
      cases hv'
  | E_ResourceClose hv hsig hk hkey _ | E_ResourceCloseErr hv hsig hk hkey _ =>
    obtain ⟨rfl, rfl⟩ := Event.release.inj (Option.some.inj hl)
    exact Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl, hv, hsig, hk, hkey⟩
  | E_Release _ hr | E_EscRel _ hr | E_ErrRel hr | E_ExitRel hr =>
    obtain ⟨err', rfl, he⟩ := ReleaseOutcome.event_eq_some hl
    obtain ⟨rfl, rfl⟩ := Event.release.inj he
    exact Or.inr hr
  | E_IO | E_IOErr | E_Exit => simp at hl
  | E_Prim | E_Err | E_ResourceRequest | E_ResourceRequestErr | E_OpPrim | E_Use | E_Resume
  | E_ResumeErr | E_Drop | E_DropRel | E_EscDrop | E_EscDropRel | E_ErrDrop | E_ErrDropRel
  | E_ExitDrop | E_ExitDropRel => cases hl

/-- 開閉の関係は、解放済みの行に対しては解放を始めず、資源表を保つ。 -/
theorem ResourceState.Close.of_closed {R : ResourceState} {kind : ResourceKind} {v : Val}
    {out : ReleaseOutcome} {R' : ResourceState} {id : Nat} {entry : ResourceEntry}
    (h : R.Close kind v out R') (found : R.EntryFor kind v id entry) (closed : entry.status = .closed) :
    out = .alreadyClosed ∧ R' = R := by
  cases h with
  | opened other isOpen _ =>
    obtain ⟨hv, he, _⟩ := other
    obtain ⟨hv', he', _⟩ := found
    rw [hv] at hv'
    have hid := (Const.opaque.inj (Val.const.inj hv')).2
    subst hid
    rw [he] at he'
    cases he'
    rw [closed] at isOpen
    cases isOpen
  | closed _ _ => exact ⟨rfl, rfl⟩
  | invalid missing => exact (missing _ _ found).elim

/-- 解放済みの資源に対する明示 close の応答は、解放の失敗を持たず、資源表を保つ。事象は
`ConfigStep.close_call_event` のとおり一件である。 -/
theorem ResourceFunction.Response.close_of_closed {kind : ResourceKind} {arg : Val} {R : ResourceState}
    {out : Outcome} {err : Option ErrKind} {R' : ResourceState} {id : Nat} {entry : ResourceEntry}
    (h : (ResourceFunction.close kind).Response [arg] R out err R')
    (found : R.EntryFor kind arg id entry) (closed : entry.status = .closed) :
    err = none ∧ R' = R := by
  obtain ⟨v, result, same, close, outcome⟩ := h
  obtain rfl : arg = v := List.cons.inj same |>.1
  obtain ⟨rfl, rfl⟩ := close.of_closed found closed
  exact ⟨outcome.1, rfl⟩

/-- 四資源の自動解放の応答は、解放済みの資源に対しては解放済みを返し、資源表を保つ。その段は事象を出さない。 -/
theorem Builtins.AutomaticRelease.of_closed {B : Builtins} {kind : ResourceKind} {v : Val}
    {R : ResourceState} {out : ReleaseOutcome} {R' : ResourceState} {id : Nat} {entry : ResourceEntry}
    (h : B.AutomaticRelease kind.opaqueName v R out R')
    (found : R.EntryFor kind v id entry) (closed : entry.status = .closed) :
    out = .alreadyClosed ∧ R' = R ∧ out.event v = none := by
  rcases h with ⟨kind', result, hname, close, hout⟩ | ⟨other, _, _⟩
  · have hk : kind = kind' := by
      cases kind <;> cases kind' <;>
        first | rfl | exact absurd hname (by decide) | simp [ResourceKind.opaqueName] at hname
    subst hk
    obtain ⟨rfl, rfl⟩ := close.of_closed found closed
    subst hout
    cases kind <;> exact ⟨rfl, rfl, rfl⟩
  · exact (other kind rfl).elim

end
end Benitoite.Release.Refinement
