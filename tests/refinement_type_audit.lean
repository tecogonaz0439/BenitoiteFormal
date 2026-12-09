import Benitoite
import Lean

/-! # 定理の型と主な言明の監査用の書き出し

`Benitoite` をビルドしてから、ロック付きの `lake env lean -M 12288` で実行する。
出力先は `BENITOITE_TYPE_AUDIT_OUTPUT` で指定する。共有する型の部分を繰り返し展開せず、
一宣言ごとの DAG を JSON Lines で保存する。メタデータは除き、核が読む型・束縛・項を保存する。
主な言明の本体と、信頼条件の構成子の型も含む。ハッシュだけを型の保存の代わりにしない。
`BENITOITE_TYPE_AUDIT_AXIOMS_ONLY=1` のときは公理だけを調べる。
-/
open Lean Elab Command
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

structure TypeDag where
  seen : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

partial def typeDag (e : Expr) : StateM TypeDag Nat := do
  if let some n := (← get).seen[e]? then return n
  if let .mdata _ b := e then return ← typeDag b
  let node : Json ← match e with
    | .bvar i => pure (toJson ("bvar", i))
    | .fvar i => pure (toJson ("fvar", i.name.toString))
    | .mvar i => pure (toJson ("mvar", i.name.toString))
    | .sort l => pure (toJson ("sort", reprStr l))
    | .const n us => pure (toJson ("const", n.toString, us.map reprStr))
    | .app f a => do pure (toJson ("app", ← typeDag f, ← typeDag a))
    | .lam n t b bi => do pure (toJson ("lam", n.toString, ← typeDag t, ← typeDag b, reprStr bi))
    | .forallE n t b bi => do pure (toJson ("forall", n.toString, ← typeDag t, ← typeDag b, reprStr bi))
    | .letE n t v b nd => do pure (toJson ("let", n.toString, ← typeDag t, ← typeDag v, ← typeDag b, nd))
    | .lit (.natVal n) => pure (toJson ("nat", n))
    | .lit (.strVal s) => pure (toJson ("string", s))
    | .proj n i b => do pure (toJson ("proj", n.toString, i, ← typeDag b))
    | .mdata _ _ => unreachable!
  let i := (← get).nodes.size
  modify fun s => { seen := s.seen.insert e i, nodes := s.nodes.push node }
  return i

def dumpTypeDag (e : Expr) : Json :=
  let (root, dag) := (typeDag e).run {}
  toJson (root, dag.nodes)

run_cmd do
  if (← liftIO (IO.getEnv "BENITOITE_TYPE_AUDIT_AXIOMS_ONLY")) == some "1" then return
  let env ← getEnv
  let path := (← liftIO (IO.getEnv "BENITOITE_TYPE_AUDIT_OUTPUT")).getD "/tmp/D1-types.jsonl"
  let handle ← liftIO (IO.FS.Handle.mk path .write)
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "Benitoite." || name.toString.startsWith "_private.Benitoite." then
      let mut fields : List (String × Json) := [("name",toJson name.toString)]
      match info with
      | .thmInfo _ => fields := fields ++ [("type",dumpTypeDag info.type)]
      | .defnInfo v =>
        if name.toString.endsWith "Statement" || name.toString.endsWith "TargetAgreement" then
          fields := fields ++ [("type",dumpTypeDag v.type),("value",dumpTypeDag v.value)]
      | .ctorInfo v =>
        if name.toString.contains "Assumptions" || name.toString.contains "TargetAgreement" then
          fields := fields ++ [("type",dumpTypeDag v.type)]
      | _ => pure ()
      if fields.length > 1 then
        liftIO (handle.putStrLn (Json.mkObj fields).compress)
        count := count + 1
        if count % 1000 == 0 then liftIO (IO.println s!"saved: {count}")
  logInfo m!"saved theorem types and statement bodies: {count}"

-- 公理だけの実行でも、名指しの一覧とは別に全定数を起点にする。
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let roots := env.constants.toList.foldl (init := #[]) fun names (name, _) =>
    if name.toString.startsWith "Benitoite." || name.toString.startsWith "_private.Benitoite." then
      names.push name
    else names
  if roots.isEmpty then throwError "no Benitoite constants to audit"
  let mut pending := roots
  let mut visited : NameHashSet := {}
  let mut axioms := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name
      | throwError "missing constant {name} in Benitoite axiom scan"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unexpected axiom {name} in Benitoite axiom scan"
      axioms := axioms.push name
    pending := pending ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    if let .inductInfo value := info then
      pending := pending ++ value.ctors.toArray
  let names := ", ".intercalate ((axioms.qsort Name.lt).toList.map Name.toString)
  liftIO (IO.println s!"Benitoite axiom scan: {roots.size} constants; axioms: [{names}]")

#print axioms Benitoite.Release.Refinement.config_progress
#print axioms Benitoite.Release.Refinement.config_preservation
#print axioms Benitoite.Release.Refinement.config_steps_preservation
#print axioms Benitoite.Release.Refinement.config_step_sound
#print axioms Benitoite.Release.Refinement.config_initial_typing
#print axioms Benitoite.Release.Refinement.config_effect_soundness
#print axioms Benitoite.Release.Refinement.config_effect_soundness_resources
#print axioms Benitoite.Release.Refinement.config_effect_soundness_noLamNames
#print axioms Benitoite.Release.Refinement.config_step_target_sound
#print axioms Benitoite.Release.Refinement.config_reachable_target_sound
#print axioms Benitoite.Release.Refinement.config_reachable_target_sound_event
#print axioms Benitoite.Release.Refinement.config_return_meaning
#print axioms Benitoite.Release.Refinement.config_return_refinement
#print axioms Benitoite.Release.Refinement.Surface.desugar_typed
#print axioms Benitoite.Release.Refinement.Surface.surface_config_effect_soundness
#print axioms Benitoite.Release.Refinement.Surface.surface_config_target_sound
#print axioms Benitoite.Release.Refinement.Surface.surface_config_target_sound_event
#print axioms Benitoite.Release.Refinement.program_guarantees
#print axioms Benitoite.Release.Refinement.nonresource_guarantees

#print axioms Benitoite.Exchange.CheckInput.checkCanonical_linked_transfer
#print axioms Benitoite.Exchange.CheckInput.checkCanonical_complete_sound
#print axioms Benitoite.Exchange.CheckInput.checkCanonical_resource_sound
#print axioms Benitoite.Exchange.CheckInput.checkCanonical_simulation
#print axioms Benitoite.Exchange.CheckInput.checkCanonical_response_exists
#print axioms Benitoite.Exchange.CheckInput.proofRecheck_response_exists

-- corpus の読取りと本体別の上限の形成（設計書 07-04「Exchange format versions」）。
#print axioms Benitoite.Exchange.SurfaceDef.effectiveProofSteps
#print axioms Benitoite.Exchange.Refined.corpusVersion
#print axioms Benitoite.Exchange.V19.corpusVersion
#print axioms Benitoite.Exchange.V19.readHeader
#print axioms Benitoite.Exchange.V19.readCorpus
#print axioms Benitoite.Exchange.validateSyntaxFields
#print axioms Benitoite.Exchange.readCorpusMaterial
#print axioms Benitoite.Exchange.V19.StandardDocument.readInputs
#print axioms Benitoite.Exchange.V19.StandardDocument.materialize
#print axioms Benitoite.Exchange.SurfaceDef.toSurface
#print axioms Benitoite.Exchange.Input.validateMethodRanges
#print axioms Benitoite.Exchange.CheckInput.normalizeV19
#print axioms Benitoite.Exchange.CheckInput.defaultProofSteps
#print axioms Benitoite.Exchange.StandardProofs.limit
#print axioms Benitoite.Exchange.CheckInput.prepareCanonical
#print axioms Benitoite.Exchange.CheckInput.prepareWithProofSteps
#print axioms Benitoite.Exchange.CheckInput.prepare_sound
#print axioms Benitoite.Release.Refinement.Surface.Check.Input.selectedProofFunctions
#print axioms Benitoite.Release.Refinement.Surface.Check.Input.selectedProofMethods

-- 継承・比較の予算と実入口の健全性（設計書 07-04「Properties proved」「Assumptions of the formalization」）。
#print axioms Benitoite.Release.Refinement.Surface.CertificateScan.withInheritedLimit
#print axioms Benitoite.Release.Refinement.Surface.CertificateScan.comparisonInput
#print axioms Benitoite.Release.Refinement.Surface.CertificateScan.collectWith
#print axioms Benitoite.Release.Refinement.Surface.CheckDeclarations.methodInput_sound
#print axioms Benitoite.Release.Refinement.Surface.CheckTables.checkProgram_sound
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.checkProgramAccepted_sound
#print axioms Benitoite.Exchange.ProofRecheck.checkTable
#print axioms Benitoite.Exchange.CheckInput.observe_fst_eq_checkTable_nil
#print axioms Benitoite.Exchange.CheckInput.proofRecheck_sound
#print axioms Benitoite.Release.Refinement.Surface.Check.Input.forConstant_sound
#print axioms Benitoite.Exchange.CheckInput.proofRecheck_completed_sound
#print axioms Benitoite.Exchange.CheckInput.inheritedPreparation
#print axioms Benitoite.Exchange.CheckInput.inheritedRecheck
#print axioms Benitoite.Exchange.CheckInput.inheritedStrict

-- At の成功値の局所解析の規則（設計書 01-12「Local analysis and acceptance of At success values」）と、事実・値・被覆・核の接続を公理まで監査する。
#print axioms Benitoite.Release.Refinement.Surface.OpenScopeAccept.covers_close
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.close_eq
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.okPayload_eq
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.covers_close
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.ok_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.checked_wrong_id
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.widen_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.checked_current
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.project_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeState.widen_run_models
#print axioms Benitoite.Release.Refinement.Surface.ScopeState.AtScopeRule.production_sound
#print axioms Benitoite.Release.Refinement.Surface.ScopeState.AtScopeRule.core_agrees
#print axioms Benitoite.Release.Refinement.Surface.ScopeState.Rules.lookupAt_sound
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.productionRules_sound

-- At の転送・全記録・予算・番号と範囲束縛の監査。
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.State.checked_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.transfer_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.Run.step_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.Run.stopped_no_revive
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.Run.step_scope
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.legacy_preserved
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.eval_models
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.reach_sound
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyzeBody_sound
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyzeBody_checked
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyze_clean
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyzeBody_budget_forget
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.whole_enter_stopped
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.close_outer_shift
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.close_clause_local
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.close_checkRangeShift
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.lowerExpr_numbered
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.lowerBlock_numbered
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyze_trace
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.analyzeBody_occurrences
#print axioms Benitoite.Release.Refinement.Surface.AtScopeLower.reach_occurrences

-- At の受理・振り分け・実入口と到達の所属の監査。
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.dispatched_sources
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.source_local
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.acceptIndex_sound
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.acceptCall_sound
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.acceptCall_widen
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.legacy_rule
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.at_dispatch_total
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.dispatch_cases
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.no_at_legacy
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.record_ranges
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.record_target
#print axioms Benitoite.Release.Refinement.Surface.AtScopeAccept.acceptBody_target
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.acceptFn_legacy
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.Accepted.at_body
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.Accepted.at_method
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.Accepted.at_dispatch
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.Accepted.at_ranges
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.Accepted.at_method_ranges

-- 具体例の評価に使う同値も、証明の公理まで確認する。
run_cmd do
  let env ← getEnv
  for (name,info) in env.constants.toList do
    if name.toString.contains "AtScopeEntryExamples" && info.isTheorem &&
        (["at_lookup","value_lookup","widen_lookup","expressionCovers_spec",
          "expressionCovers_decide","indexCovers_eval"].any (fun suffix : String => name.toString.endsWith suffix)) then
      let used ← Lean.collectAxioms name
      logInfo m!"'{name}' depends on axioms: {used.toList}"

run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (name,info) =>
    if name.toString.startsWith "Benitoite." || name.toString.startsWith "_private.Benitoite." then
      match info with | .axiomInfo _ => some name | _ => none
    else none
  logInfo m!"project axioms: {names}"
  unless names.isEmpty do
    throwError "unexpected project axioms"
