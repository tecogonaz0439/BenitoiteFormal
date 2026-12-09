import Benitoite.Release.Refinement.MainConfigEffects
import Benitoite.Release.Refinement.SafeCheckConfig

/-! # 資源表を含む構成の対象健全性

設計書 01-12「Properties to verify」の性質 3 のうち対象健全性を、資源表を含む構成の遷移 `ConfigStep` の上で述べる。

- 構成の遷移の IO の事象は、状態付きの IO の応答（`E_IO`・`E_IOErr`・`E_Exit`）だけから生じる。資源に依らない
  状態の旧規則の段と、ストア・起点を扱う組込みの段は IO の事象を出さない（`Step.ordinary_of_independent`・
  `Step.ordinary_of_internal`）。
- IO の事象の観測の対象は、状態付きの信頼条件の応答の契約（`StatefulResponseContract.io_valid`）が与える観測の形と、
  閉じた view の型付き実引数から、継続の末尾の効果の操作の名前の原子が許す（`ConfigTyE.io_target_sound`）。
  観測の形を状態付きの応答から得るので、状態を持たない応答についての対象の条件 `TargetAgreement` を前提に置かない。
- 型が付いた閉包を空の資源表から始めた実行が到達した構成の IO の事象の観測の対象も、開始の効果が許す
  （`config_reachable_target_sound`）。
- 解放の事象は、明示 close の呼出しのものも自動解放のものも、対象を観測しない（`ConfigStep.release_targets_nil`）。
  対象を持つ事象は IO の事象だけである（`config_reachable_target_sound_event`）。

ここの三つの言明は公開の主定理である。`MainTheorems` の `legacy_step_target_sound`・`legacy_reachable_target_sound`・
`legacy_reachable_target_sound_event` は資源表を持たない旧の関係についての補題であり、公開の主定理ではない。
-/
namespace Benitoite.Release.Refinement
noncomputable section

/-! ## 観測の形から対象の許可へ -/

/-- IO の関係を、署名の観測の形に合う観測だけを許す関係に置き換えた表。型付けと効果の欄は元の表と同じである。
観測の形から対象の許可を導く既存の `Builtins.TargetAgreement.obs_allowed` を、状態付きの応答の観測に適用するために
使う。 -/
private def shapeTable (B : Builtins) : Builtins :=
  { B with ioResponse := fun b _ _ ws _ obs =>
      ∀ sg, B.sig b = some sg → Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs }

private theorem shapeTable_fields (B : Builtins) : Builtins.TypingFieldsEq B (shapeTable B) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem shapeTable_target (P : Program) (B : Builtins) : (shapeTable B).TargetAgreement P :=
  ⟨fun _ _ sg _ _ _ _ _ _ _ _ hs _ _ hr => hr sg hs⟩

/-- IO の項目の形と、実引数と観測が署名の観測の形に合うことから、観測の対象は呼出しの効果の操作の名前の原子が
許す。観測の形をどの応答から得たかによらない。 -/
theorem Builtins.ShapeOk.obs_allowed {P B Ψ b sg ts es rs ws a e obs σ}
    (hsh : B.ShapeOk b sg) (hs : B.sig b = some sg) (hkind : sg.kind = .io ∨ sg.kind = .exit)
    (names : NamesWF sg.names sg.params) (ha : BuiltinArgs P B Ψ b sg ts es rs ws a e)
    (had : ∀ w ∈ ws, w.Adequate σ)
    (agree : Scope.Signature.ShapeTargets Val.target? (sg.shapeAt ws) ws obs) :
    ∃ l, sg.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind e l t := by
  have hr : (shapeTable B).ioResponse b ts es ws (.exit 0) obs := by
    intro sg' hs'
    rw [hs] at hs'
    cases hs'
    exact agree
  exact Builtins.TargetAgreement.obs_allowed (B := shapeTable B) hsh (shapeTable_target P B) hs hkind names
    (ha.of_fields (shapeTable_fields B)) had hr

/-! ## 一段の対象健全性 -/

private theorem adequate_member {σ vs} (h : adequateVals σ vs) : ∀ v ∈ vs, v.Adequate σ := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons w ws ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv

/-- 処理する枠のない IO・終了の呼出しの状態付きの応答の観測の対象は、継続の末尾の効果が許す。観測の形は、始点の
資源表の整形式の下で、状態付きの応答の契約から得る。 -/
private theorem stateful_io_target {P B σ Eb reply q k μ b ts es rs ws sg R out obs R'}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply) (h : StateTyE P B σ Eb (.run q k μ))
    (hwf : ResourceWF P B R)
    (hv : q.view = .app (.prim b ts es (List.map RangeIx.fixed rs)) ws) (hsig : B.sig b = some sg)
    (hk : sg.kind = .io ∨ sg.kind = .exit) (hn : NoHandler k (.prim b))
    (hr : reply.ioResponse b (Ty.normTys ts) (es.map Eff.norm) ws R out obs R') :
    ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t := by
  have hstateRanges := h.rangesClosed
  obtain ⟨Ψ, R0, a, c, e, e1, hs, hq, hsub, hcont, had, hcl, _⟩ := h
  obtain ⟨r, ef, hargs, _, hcov⟩ := hq.primitive_view_inputs (hranges := hstateRanges.1) hP hPB
    hB.toCoreAssumptions hs.wf hs.sorted hs.declared hcl hv hsig
  have hsh := hB.io_op b sg hsig hk
  have hadq : ∀ w ∈ ws, w.Adequate σ := by
    have hva := Closure.view_adequate had
    rw [hv] at hva
    exact adequate_member hva.2
  have agree := (hB.statefulResponses.io_valid Ψ b sg _ _ _ ws r ef R out obs R' trivial hsig hargs hwf
    hr).2.2.2.2.1
  obtain ⟨l, hop, hallow⟩ := hsh.obs_allowed hsig hk (hB.sig_scoped b sg hsig).names hargs hadq agree
  obtain ⟨l', bs, hop', _, he, hb, _⟩ := hsh
  rw [hop] at hop'
  cases Option.some.inj hop'
  exact ⟨sg, l, hsig, hop, fun t hmem =>
    hcont.allows_end hdecl he hb hn ((hcov.allows (hallow t hmem)).mono hsub)⟩

private theorem io_target_of_label {P B σ Eb reply c label c' b ws o obs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb c) (step : ConfigStep P B σ reply c label c')
    (hl : label = some (.io b ws o obs)) :
    ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t := by
  obtain ⟨hs, hwf⟩ := h
  cases step with
  | E_Ordinary hind hst =>
    subst hl
    have ord := hst.ordinary_of_independent hind
    simp [Event.Ordinary] at ord
  | E_InternalPrim hv hsig hint hst =>
    subst hl
    have ord := hst.ordinary_of_internal hv hsig hint
    simp [Event.Ordinary] at ord
  | E_IO hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact stateful_io_target hP hPB hdecl hB hs hwf hv hsig (.inl hk) hn hr
  | E_IOErr hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact stateful_io_target hP hPB hdecl hB hs hwf hv hsig hk hn hr
  | E_Exit hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact stateful_io_target hP hPB hdecl hB hs hwf hv hsig (.inr hk) hn hr
  | E_ResourceClose | E_ResourceCloseErr => simp [ResourceFunction.event] at hl
  | E_Release _ _ | E_EscRel _ _ | E_ErrRel _ | E_ExitRel _ =>
    obtain ⟨_, _, he⟩ := ReleaseOutcome.event_eq_some hl
    cases he
  | E_Prim | E_Err | E_ResourceRequest | E_ResourceRequestErr | E_OpPrim | E_Use | E_Resume
  | E_ResumeErr | E_Drop | E_DropRel | E_EscDrop | E_EscDropRel | E_ErrDrop | E_ErrDropRel
  | E_ExitDrop | E_ExitDropRel => cases hl

/-- 一段の対象健全性。継続の末尾に効果 Eb を固定した構成の IO の事象の観測の対象は、その操作の名前の Eb の原子が
σ の下で許す。 -/
theorem ConfigTyE.io_target_sound {P B σ Eb reply c c' b ws o obs}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb c) (step : ConfigStep P B σ reply c (some (.io b ws o obs)) c') :
    ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t :=
  io_target_of_label hP hPB hdecl hB h step rfl

/-- 一段の対象健全性の、事象の種類によらない形。対象を持つ事象は IO の事象であり、その対象を Eb が許す。 -/
theorem ConfigTyE.event_target_sound {P B σ Eb reply c c' ev}
    (hP : P.WellFormed) (hPB : P.WellTyped B) (hdecl : P.EffectsOk B)
    (hB : B.StatefulCoreAssumptions P reply)
    (h : ConfigTyE P B σ Eb c) (step : ConfigStep P B σ reply c (some ev) c') :
    ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
      Eff.Allows σ B.effKind Eb l t := by
  intro t htm
  cases ev with
  | io b ws o obs =>
    obtain ⟨e, l, hsig, hop, hall⟩ := h.io_target_sound hP hPB hdecl hB step
    exact ⟨b, ws, o, obs, e, l, rfl, hsig, hop, hall t htm⟩
  | release v r => simp [Event.targets] at htm
  | pathBases b ρ => simp [Event.targets] at htm

/-! ## 解放の事象の対象 -/

/-- 解放の事象は対象を観測しない。その事象は、明示 close の呼出しの一件か、自動解放で実際に解放を始めた応答の一件
である（`ConfigStep.release_event_source`）。 -/
theorem ConfigStep.release_targets_nil {P B σ reply c c' v err}
    (step : ConfigStep P B σ reply c (some (.release v err)) c') :
    (Event.release v err).targets = [] ∧
      ((∃ q k μ b ts es, ∃ rs : List RangeExpr, ∃ sg kind, c.state = .run q k μ ∧
          q.view = .app (.prim b ts es (rs.map RangeIx.fixed)) [v] ∧ B.sig b = some sg ∧
          sg.kind = .resourceClose ∧ ResourceOperation.lookup b = some (.call (.close kind))) ∨
        reply.releaseResponse v c.resources (.released err) c'.resources) :=
  ⟨rfl, step.release_event_source rfl⟩

/-! ## 言明 -/

/-- 資源表を含む構成の一段の対象健全性。継続の末尾に効果 Eb を固定した構成の IO の事象の観測の対象は、その操作の
名前の Eb の原子が σ の下で許す。観測の形は状態付きの応答の契約から得る。 -/
def ConfigStepTargetStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ Eb c c' b ws o obs, ConfigTyE P B σ Eb c → ConfigStep P B σ reply c (some (.io b ws o obs)) c' →
      ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind Eb l t

/-- 資源表を含む構成の到達先の対象健全性。型が付いた閉包を空の資源表から始めた実行が到達した構成の IO の事象の
観測の対象は、初期の効果 ε の操作の名前の原子が σ の下で許す。 -/
def ConfigReachableTargetStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs c c' b ws o obs, ConfigSteps P B σ reply (Config.initial q) evs c →
        ConfigStep P B σ reply c (some (.io b ws o obs)) c' →
        ∃ e l, B.sig b = some e ∧ e.opEff = some l ∧ ∀ t ∈ obs, Eff.Allows σ B.effKind ε l t

/-- 到達先の対象健全性の、事象の種類によらない形。解放（明示 close・自動解放）と起点の発行の事象は対象を持たない。 -/
def ConfigReachableTargetEventStatement (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : Prop :=
  P.WellFormed → P.WellTyped B → P.EffectsOk B → B.StatefulCoreAssumptions P reply →
    ∀ q a ε, ClosureTy P B StoreTy.empty [] none q a ε → StartCondition P B σ q →
      ∀ evs c c' ev, ConfigSteps P B σ reply (Config.initial q) evs c → ConfigStep P B σ reply c (some ev) c' →
        ∀ t ∈ ev.targets, ∃ b ws o obs e l, ev = .io b ws o obs ∧ B.sig b = some e ∧ e.opEff = some l ∧
          Eff.Allows σ B.effKind ε l t

/-- 一段の対象健全性の証明。 -/
theorem config_step_target_sound (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigStepTargetStatement P B σ reply := by
  intro hP hPB hdecl hB _ c c' b ws o obs h step
  exact h.io_target_sound hP hPB hdecl hB step

/-- 到達先の対象健全性の証明。開始の構成の型付け（空の資源表を含む）を、構成の有限列の保存で到達先へ移す。 -/
theorem config_reachable_target_sound (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigReachableTargetStatement P B σ reply := by
  intro hP hPB hdecl hB q a ε hq hstart evs c c' b ws o obs hsteps step
  have hσ := hstart.prepared.ready.1
  have h0 := config_initial_typing hP hPB hB.toCoreAssumptions hq hstart
  exact (h0.steps_preserved hP hPB hdecl hB hσ hsteps).io_target_sound hP hPB hdecl hB step

/-- 事象の種類によらない到達先の対象健全性の証明。 -/
theorem config_reachable_target_sound_event (P : Program) (B : Builtins) (σ : PathEnv)
    (reply : Builtins.StatefulResponses) : ConfigReachableTargetEventStatement P B σ reply := by
  intro hP hPB hdecl hB q a ε hq hstart evs c c' ev hsteps step
  have hσ := hstart.prepared.ready.1
  have h0 := config_initial_typing hP hPB hB.toCoreAssumptions hq hstart
  exact (h0.steps_preserved hP hPB hdecl hB hσ hsteps).event_target_sound hP hPB hdecl hB step

/-! ## 旧規則の IO の段の持ち上げ -/

/-- 旧規則の IO の一段は、同じ応答を資源表を保つ状態付きの応答として読む応答の表の下で、同じ事象と同じ資源表の
構成の一段になる。資源に分類されない名前の IO を従来の表から持ち上げる応答（`withNonResourceIO`）が、この条件を
満たす。 -/
theorem ConfigStep.of_io_step {P B σ reply s s' b ws o obs R}
    (lift : ∀ ts es, B.ioResponse b ts es ws o obs → reply.ioResponse b ts es ws R o obs R)
    (step : Step P B σ s (some (.io b ws o obs)) s') :
    ConfigStep P B σ reply (s, R) (some (.io b ws o obs)) (s', R) := by
  generalize hl : some (Event.io b ws o obs) = label at step
  cases step with
  | E_IO hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact .E_IO hv hsig hk hn (lift _ _ hr)
  | E_IOErr hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact .E_IOErr hv hsig hk hn (lift _ _ hr)
  | E_Exit hv hsig hk hn hr =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.io.inj (Option.some.inj hl)
    exact .E_Exit hv hsig hk hn (lift _ _ hr)
  | _ => first | cases hl | simp at hl

end
end Benitoite.Release.Refinement
