import Benitoite.Exchange.CheckInput
import Benitoite.Release.Refinement.Surface.PredicateSimulationResourceCalls
import Benitoite.Release.Refinement.Surface.PredicateSimulationProgram
import Benitoite.Release.Refinement.Surface.PredicateSimulationProgramAvoid

/-! # 実入口の受理から篩の模倣の前提を供給する

実入口 `checkCanonical` が受理した入力について、篩の模倣の構成版（`CoreSetting.config_related_observations` など）が
要求する前提を、受理と同じ完成表の応答契約から供給する（設計書 07-04「Correspondence with 01-12」）。

* 明示 close と要求取得の応答の対応（`checkCanonical_resource_calls`）。資源関数の署名の形は、仮定側の行の検査
  （`CompletionAgreement.AssumedRowShape` の欄 `resourceSignature`）から得る。合成側と内部行には資源関数の行がない。 -/
namespace Benitoite.Exchange.CheckInput
noncomputable section
open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface
open Benitoite.Release.Refinement.Surface.PredicateSimulation

/-- 実入口の完成表の資源関数の行は、仮定側のカタログの行であり、検査した署名の形を持つ。 -/
theorem checkCanonical_resource_shapes {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    ∀ name sg, B.sig name = some sg → (sg.kind = .resourceClose ∨ sg.kind = .resourceRequest) →
      ResourceFunctionShape sg := by
  intro basis L A B name sg found kind
  by_cases composed : name ∈ L.composed
  · obtain ⟨row, rfl, rfl⟩ :=
      StandardModel.composed_lookup basis.data (StandardModel.complete_agree L basis.data A) composed found
    rw [StandardModel.Primitive.signatureWith_eq] at kind
    exact (kind.elim row.legacyKind.1 row.legacyKind.2).elim
  · have assumed := (StandardModel.complete_sig_cover L basis.data A found).resolve_left composed
    have inputSig : entry.val.input.B.sig name = some sg := by
      rw [basis.fields.sig]
      exact found
    have asig : A.sig name = some sg := by
      change (if name ∈ L.composed then basis.data.base.sig name
        else if name ∈ L.assumed then A.sig name else none) = some sg at found
      rw [if_neg composed, if_pos assumed] at found
      exact found
    change (match PredicateProjection.Table.lookup basis.rows name with
      | some r => some r.signature | none => basis.assumed.sig name) = some sg at asig
    cases key : PredicateProjection.Table.lookup basis.rows name with
    | some row =>
      rw [key] at asig
      cases Option.some.inj asig
      have pure : row.signature.kind = .pure := by cases row <;> rfl
      rw [pure] at kind
      rcases kind with kind | kind <;> cases kind
    | none =>
      rw [key] at asig
      have staticSig : basis.assumed.sig name = some sg := asig
      have member := basis.catalog.domain name (by rw [staticSig]; rfl)
      obtain ⟨shape, _⟩ := basis.assumedRows name member sg inputSig
      obtain ⟨argument, closeResult⟩ := shape.resourceSignature kind
      exact ⟨argument, fun close => by
        obtain ⟨e, ix, ret, _⟩ := closeResult close
        exact ⟨e, ix, ret⟩⟩

/-- 実入口の受理と同じ完成表の応答契約から、明示 close と要求取得の応答の対応を得る。 -/
theorem checkCanonical_resource_calls {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    CompletedSimulationResponseContract P B reply →
      ∀ (source : Benitoite.Release.Refinement.Surface.Program) (rows : PredicateProjection.Table.Rows),
        ResourceCallsAgree source rows P B (StandardModel.completeResponses L basis.data A reply) := by
  intro p basis L P A B contract source rows
  obtain ⟨stateful, _, _⟩ := checkCanonical_io_responses accepted delta reply contract
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  exact ResourceCallsAgree.of_shapes stateful includes (checkCanonical_resource_shapes accepted delta reply)

/-! ## 元の表と内部行を重ねた表 -/

/-- 内部行のない完成表。 -/
abbrev rowlessTable {p : Prepared} (basis : CanonicalBasis p)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) : Builtins :=
  StandardModel.complete (CompletionAgreement.completeStatic basis.assumed []).1 basis.data
    (CompletionAgreement.assumeFromCatalog basis.assumed [] delta reply)

/-- 篩の模倣の元の表。完成表 `B` の署名と純粋な応答だけを、内部行のない完成表 `B₀` のものにする。外部応答は
`B` のものを保つ（`StandardModel.complete` の外部応答は、その表の署名で値を型付ける）。 -/
def originalTable (B B₀ : Builtins) : Builtins := { B with sig := B₀.sig, delta := B₀.delta }

private theorem row_assumed {rows : PredicateProjection.Table.Rows} {name : Benitoite.Release.PrimName}
    {row : PredicateProjection.Row} (member : (name, row) ∈ rows) :
    name ∈ (PredicateProjection.Table.names rows).assumed := by
  simp only [PredicateProjection.Table.names, StandardModel.NameLists.assumed, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨(name, row), member, rfl⟩))

/-- 元の表に内部行を重ねた表は、完成表に等しい。 -/
theorem checkCanonical_overlay {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    Benitoite.Release.Refinement.Surface.Check.predicateOverlay (originalTable B (rowlessTable basis delta reply))
      basis.rows = B := by
  intro basis L A B
  let O := originalTable B (rowlessTable basis delta reply)
  have sig : ∀ name, (Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows).sig name =
      B.sig name := by
    intro name
    change (match PredicateProjection.Table.lookup basis.rows name with
      | some row => some row.signature | none => (rowlessTable basis delta reply).sig name) = B.sig name
    cases key : PredicateProjection.Table.lookup basis.rows name with
    | none => exact (CompletionAgreement.catalog_without_row basis.assumed basis.rows basis.data delta reply key).1
    | some row =>
      have member : (name, row) ∈ basis.rows := ScopeSignatures.lookup_mem key
      have composed : name ∉ L.composed := (basis.valid.2 name row member).1
      change some row.signature = (if name ∈ L.composed then basis.data.base.sig name
        else if name ∈ L.assumed then (match PredicateProjection.Table.lookup basis.rows name with
          | some row => some row.signature | none => basis.assumed.sig name) else none)
      rw [if_neg composed, if_pos (show name ∈ L.assumed from row_assumed member), key]
  have delta' : ∀ name, (Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows).delta name =
      B.delta name := by
    intro name
    funext ts es rs vs
    change (match PredicateProjection.Table.lookup basis.rows name with
      | some row => row.delta ts es rs vs | none => (rowlessTable basis delta reply).delta name ts es rs vs) =
      B.delta name ts es rs vs
    cases key : PredicateProjection.Table.lookup basis.rows name with
    | none =>
      rw [(CompletionAgreement.catalog_without_row basis.assumed basis.rows basis.data delta reply key).2]
    | some row =>
      have member : (name, row) ∈ basis.rows := ScopeSignatures.lookup_mem key
      have composed : name ∉ L.composed := (basis.valid.2 name row member).1
      change row.delta ts es rs vs = (if name ∈ L.composed then basis.data.base.delta name else A.delta name) ts es rs vs
      rw [if_neg composed]
      change row.delta ts es rs vs = (match PredicateProjection.Table.lookup basis.rows name with
        | some row => row.delta ts es rs vs | none => delta name ts es rs vs)
      rw [key]
  calc Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows
      = { B with sig := (Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows).sig, delta := (Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows).delta } := rfl
    _ = { B with sig := B.sig, delta := B.delta } := by rw [funext sig, funext delta']
    _ = B := rfl

/-- 元の表の署名は、完成表の署名の制限である。内部行の名前には署名がない。 -/
theorem checkCanonical_original_sig {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    ∀ {name sg}, (originalTable B (rowlessTable basis delta reply)).sig name = some sg → B.sig name = some sg := by
  intro basis L A B name sg found
  change (rowlessTable basis delta reply).sig name = some sg at found
  cases key : PredicateProjection.Table.lookup basis.rows name with
  | none =>
    rw [(CompletionAgreement.catalog_without_row basis.assumed basis.rows basis.data delta reply key).1] at found
    exact found
  | some row =>
    have member : (name, row) ∈ basis.rows := ScopeSignatures.lookup_mem key
    have fresh := basis.valid.2 name row member
    let L₀ := (CompletionAgreement.completeStatic basis.assumed []).1
    have composed : name ∉ L₀.composed := fresh.1
    have assumed : name ∉ L₀.assumed := by
      simp only [L₀, CompletionAgreement.completeStatic, PredicateProjection.Table.names,
        StandardModel.NameLists.assumed, List.map_nil, List.append_nil, List.mem_append, not_or]
      exact ⟨⟨fresh.2.2.2.2, fresh.2.1⟩, fresh.2.2.1⟩
    change (if name ∈ L₀.composed then basis.data.base.sig name
      else if name ∈ L₀.assumed then _ else none) = some sg at found
    rw [if_neg composed, if_neg assumed] at found
    cases found

/-! ## 実入口からの篩の模倣の設定 -/

/-- 収集表が元の名前に加えて別の名前（検査器の表の名前など）も避けるとき、結合した元の本体は生成名を含まない
（`collected_linked_avoid` の避ける名前の一覧を広げた形）。 -/
theorem collected_linked_avoid_extra (q : Benitoite.Release.Refinement.Surface.Check.Input)
    (p : Benitoite.Release.Refinement.Surface.Program) (extra : List Benitoite.Release.PrimName)
    (externals : List (ExternalKey × ExternalDecl))
    (definitions : ∀ name definition, p.defs name = some definition → name ∈ q.defs)
    (implementations : ∀ name implementation, p.impls name = some implementation → name ∈ q.impls)
    (methods : ∀ name implementation, p.impls name = some implementation →
      ∀ method body, implementation.methods method = some body → method ∈ q.methods) :
    ProgramAvoid ((PredicateRowCollection.collectAvoid p (CheckPreparation.sources q p)
      (PredicateGeneratedNames.forbidden q p ++ extra)).map Prod.fst)
      (linkProgram (StandardModel.program externals) q.opPrim p) := by
  apply ProgramAvoid.link
  · apply source_program_avoid (definitions := definitions) (implementations := implementations) (methods := methods)
    intro key member keyMember
    obtain ⟨⟨name, row⟩, rowMember, same⟩ := List.mem_map.mp keyMember
    cases same
    exact PredicateRowCollection.collectAvoid_fresh rowMember
      (List.mem_append_left _ (List.mem_append_left _ member))
  · apply (standard_program_avoid (keys := _) externals ?_).1
    intro key keyMember
    obtain ⟨⟨name, row⟩, rowMember, same⟩ := List.mem_map.mp keyMember
    cases same
    exact PredicateRowCollection.collectAvoid_prefix rowMember

/-- 実入口が受理した本体は、受理した入力の下で型付けられ、整形式である。 -/
theorem checkCanonical_checkedUnder {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    CheckTables.CheckedUnder entry.val.materials.program entry.val.input ∧ entry.val.materials.program.WellFormed := by
  obtain ⟨extension, _, _⟩ := checkCanonical_realizes accepted
  obtain ⟨names, acceptNames, defs, impls⟩ := checkCanonical_support accepted
  have wellFormed : entry.val.materials.program.WellFormed := by
    unfold checkCanonical at accepted
    split at accepted
    · contradiction
    · rename_i prepared preparedEq
      split at accepted
      · contradiction
      · cases accepted
        exact prepareCanonical_wellFormed preparedEq
  have same : CheckPreparation.prepare entry.val.input entry.val.materials.program =
      ⟨entry.val.input, entry.val.materials.program⟩ := entry.property.2.1
  have sound := entry.property.2.2
  have checked := CheckAccept.checkProgramAccepted_sound
    (q := entry.val.input) (p := entry.val.materials.program)
    (by simpa only [same] using sound) (by simpa only [same] using names)
    (by simpa only [same] using defs)
    (by simpa only [same] using fun i d hd => (impls i d hd).1)
    (by simpa only [same] using fun i d hd => (impls i d hd).2)
    (by simpa only [same] using extension) acceptNames entry.property.1
  rw [same] at checked
  exact ⟨checked.1, wellFormed⟩

/-- 実入口の受理と同じ完成表の応答契約から、篩の模倣の設定 `CoreSetting` を得る。元の表は `originalTable` であり、
元の本体は、受理した本体を内部行で解決する前の本体である。 -/
theorem checkCanonical_coreSetting {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) {σ : PathEnv} (pathValid : σ.Valid) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let base := StandardModel.program p.materials.program.externals
    let P := linkProgram base p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    CompletedSimulationResponseContract P B reply →
    ∃ source : Benitoite.Release.Refinement.Surface.Program,
      p.materials.program = CheckPreparation.resolveProgram basis.rows source ∧
      CoreSetting source basis.rows (.custom (originalTable B (rowlessTable basis delta reply)))
        (linkProgram base p.input.opPrim source) P σ := by
  intro p basis L base P A B contract
  obtain ⟨source, q, extra, inputEq, programEq, rowsEq⟩ := checkCanonical_source accepted
  have table : responseTable (.custom (originalTable B (rowlessTable basis delta reply))) basis.rows = B :=
    checkCanonical_overlay accepted delta reply
  have parent := contract.toNamedCompletedResponseContract.toCompletedResponseContract
  obtain ⟨formed, typed, effects, core, _, _⟩ := checkCanonical_complete_sound accepted delta reply parent
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  obtain ⟨checked, _⟩ := checkCanonical_checkedUnder accepted
  obtain ⟨names, _, _, impls⟩ := checkCanonical_support accepted
  have namesWF := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  haveI env : StandardModel.RowEnv P B :=
    StandardModel.RowEnv.ofAgree namesWF basis.data includes formed.logic (StandardModel.complete_agree L basis.data A)
  have checkedSource : CheckTables.CheckedUnder (CheckPreparation.resolveProgram basis.rows source) entry.val.input :=
    programEq ▸ checked
  have rel := resolved_program_rel entry.val.input.opPrim basis.rows source base (ResolvedSafe.of_checked checkedSource)
  have linked : linkProgram base entry.val.input.opPrim entry.val.materials.program =
      linkProgram base entry.val.input.opPrim (CheckPreparation.resolveProgram basis.rows source) :=
    congrArg (linkProgram base entry.val.input.opPrim) programEq
  have inputDefs : entry.val.input.defs = q.defs := by rw [inputEq]; rfl
  have inputImpls : entry.val.input.impls = q.impls := by rw [inputEq]; rfl
  have inputMethods : entry.val.input.methods = q.methods := by rw [inputEq]; rfl
  have inputOp : entry.val.input.opPrim = q.opPrim := by rw [inputEq]; rfl
  have definitions : ∀ name definition, source.defs name = some definition → name ∈ q.defs := by
    intro name definition found
    have resolved : entry.val.materials.program.defs name =
        some { definition with
          body := PredicateProjectionCalls.resolveBlock basis.rows source definition.body } := by
      rw [programEq]
      simp only [CheckPreparation.resolveProgram, found, Option.map_some]
      rfl
    exact inputDefs ▸ names.defs name _ resolved
  have resolvedImpl : ∀ name implementation, source.impls name = some implementation →
      entry.val.materials.program.impls name =
        some { implementation with
          methods := fun method => (implementation.methods method).map
            (PredicateProjectionCalls.resolveBlock basis.rows source) } := by
    intro name implementation found
    rw [programEq]
    simp only [CheckPreparation.resolveProgram, found, Option.map_some]
    rfl
  have implementations : ∀ name implementation, source.impls name = some implementation → name ∈ q.impls := by
    intro name implementation found
    exact inputImpls ▸ names.impls name _ (resolvedImpl name implementation found)
  have methods : ∀ name implementation, source.impls name = some implementation →
      ∀ method body, implementation.methods method = some body → method ∈ q.methods := by
    intro name implementation found method body selected
    have present := resolvedImpl name implementation found
    obtain ⟨classDeclaration, declared, _⟩ := checked.impls name _ present
    have listed := (impls name _ present).2
    exact inputMethods ▸ listed.methods classDeclaration declared method (Or.inl (by simp [selected]))
  have avoid := collected_linked_avoid_extra q source extra entry.val.materials.program.externals
    definitions implementations methods
  rw [← rowsEq] at avoid
  have prefixed : ∀ key ∈ basis.rows.map Prod.fst, key.startsWith "%Predicate." = true := by
    rw [rowsEq]
    intro key member
    obtain ⟨⟨name, row⟩, rowMember, rfl⟩ := List.mem_map.mp member
    exact PredicateRowCollection.collectAvoid_prefix rowMember
  refine ⟨source, programEq, ?_⟩
  exact
    { program := by
        show ProgramRel source basis.rows (linkProgram base entry.val.input.opPrim source)
          (linkProgram base entry.val.input.opPrim entry.val.materials.program)
        rw [linked]
        exact rel
      programAvoid := by
        show ProgramAvoid _ (linkProgram base entry.val.input.opPrim source)
        rw [inputOp]
        exact avoid
      wellFormed := formed
      wellTyped := by rw [table]; exact typed
      effects := by rw [table]; exact effects
      core := by rw [table]; exact core
      pathEnvironment := pathValid
      variance := basis.data.valid
      valid := fun key projection lookup => basis.valid.1 key (.projected projection) (ScopeSignatures.lookup_mem lookup)
      included := ⟨_, includes⟩
      pure := by
        rw [table]
        intro Ψ keys name sg ts es rs xs ys a e absent found kind args related argsAvoid
        have same := CompletionAgreement.catalog_without_row basis.assumed basis.rows basis.data delta reply absent
        have response := checkCanonical_pure_response accepted delta reply contract absent (same.1.trans found) kind
          args related argsAvoid
        rw [same.2] at response
        exact response
      references := by
        have getName : (originalTable B (rowlessTable basis delta reply)).refGet = "Reference.get" := rfl
        have setName : (originalTable B (rowlessTable basis delta reply)).refSet = "Reference.set" := rfl
        change (originalTable B (rowlessTable basis delta reply)).refGet ∉ basis.rows.map Prod.fst ∧
          (originalTable B (rowlessTable basis delta reply)).refSet ∉ basis.rows.map Prod.fst
        rw [getName, setName]
        constructor
        · intro member
          have impossible := prefixed "Reference.get" member
          have absent : "Reference.get".startsWith "%Predicate." = false := by cbv
          rw [absent] at impossible
          cases impossible
        · intro member
          have impossible := prefixed "Reference.set" member
          have absent : "Reference.set".startsWith "%Predicate." = false := by cbv
          rw [absent] at impossible
          cases impossible }

/-! ## 実入口の定理 -/

/-- 実入口の受理と同じ完成表の応答契約から、篩の解決の前後の二つの実行の対応を得る。解決前の本体は
`originalTable B B₀`、解決後の本体は完成表 `B` で実行する。どちらも同じ状態付きの応答を使い、空の資源表から
main の実行を始める。`originalTable B B₀` と `B₀` での実行の同値は未証明である。

* 有限の観測。一方の有限実行は、対応する事象の列を持つ他方の有限実行に移り、終端の観測と終端の資源表が等しい。
* 停止と非停止。非停止の選択が一致し、対応する有限の事象列の後の非停止の選択も両方向に移る。

事象の対応 `EventsRel` は、IO の引数と結果を値の対応で比べる。この定理の結論に事象の効果の被覆の同値は
含まれない（設計書 07-04「Scope of the formalization with refinements」）。 -/
theorem checkCanonical_simulation {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry)
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) {σ : PathEnv} {ε : Benitoite.Release.Refinement.Eff} :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let base := StandardModel.program p.materials.program.externals
    let P := linkProgram base p.input.opPrim p.materials.program
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    let O := originalTable B (rowlessTable basis delta reply)
    let responses := StandardModel.completeResponses L basis.data A reply
    let start : Config := (.run mainClosure [] Store.empty, ResourceState.empty)
    CompletedSimulationResponseContract P B reply → p.materials.program.HasMain ε →
    σ.Ready P B (.run mainClosure [] Store.empty) →
    ∃ source : Benitoite.Release.Refinement.Surface.Program,
      p.materials.program = CheckPreparation.resolveProgram basis.rows source ∧
      Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows = B ∧
      (∀ observation final,
        (∀ events, (∃ last, ConfigSteps (linkProgram base p.input.opPrim source) O σ responses start events last ∧
            terminal source basis.rows last.state = some observation ∧ last.resources = final) →
          ∃ events' last, EventsRel source basis.rows events events' ∧
            ConfigSteps P B σ responses start events' last ∧
            terminal source basis.rows last.state = some observation ∧ last.resources = final) ∧
        (∀ events, (∃ last, ConfigSteps P B σ responses start events last ∧
            terminal source basis.rows last.state = some observation ∧ last.resources = final) →
          ∃ events' last, EventsRel source basis.rows events' events ∧
            ConfigSteps (linkProgram base p.input.opPrim source) O σ responses start events' last ∧
            terminal source basis.rows last.state = some observation ∧ last.resources = final)) ∧
      (ConfigDiverges (linkProgram base p.input.opPrim source) O σ responses start ↔
          ConfigDiverges P B σ responses start) ∧
      (∀ events, (∃ z, ConfigSteps (linkProgram base p.input.opPrim source) O σ responses start events z ∧
          ConfigDiverges (linkProgram base p.input.opPrim source) O σ responses z) →
        ∃ events' z, EventsRel source basis.rows events events' ∧
          ConfigSteps P B σ responses start events' z ∧ ConfigDiverges P B σ responses z) ∧
      (∀ events, (∃ z, ConfigSteps P B σ responses start events z ∧ ConfigDiverges P B σ responses z) →
        ∃ events' z, EventsRel source basis.rows events' events ∧
          ConfigSteps (linkProgram base p.input.opPrim source) O σ responses start events' z ∧
          ConfigDiverges (linkProgram base p.input.opPrim source) O σ responses z) := by
  intro p basis L base P A B O responses start contract main ready
  obtain ⟨source, programEq, setting⟩ := checkCanonical_coreSetting accepted delta reply ready.1 contract
  have overlay : Benitoite.Release.Refinement.Surface.Check.predicateOverlay O basis.rows = B :=
    checkCanonical_overlay accepted delta reply
  have table : responseTable (.custom O) basis.rows = B := overlay
  have parent := contract.toNamedCompletedResponseContract.toCompletedResponseContract
  obtain ⟨stateful, names, resolution⟩ := checkCanonical_io_responses accepted delta reply contract
  have resources : ResourceCallsAgree source basis.rows P B responses :=
    checkCanonical_resource_calls accepted delta reply contract source basis.rows
  obtain ⟨formed, _, _, _⟩ := checkCanonical_static_sound accepted A rfl
  obtain ⟨_, includes, _, _⟩ := checkCanonical_additions accepted A rfl
  have namesWF := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  haveI env : StandardModel.RowEnv P B :=
    StandardModel.RowEnv.ofAgree namesWF basis.data includes formed.logic (StandardModel.complete_agree L basis.data A)
  haveI responseEnv : StandardModel.RowEnv P (responseTable (.custom O) basis.rows) := table ▸ env
  have agree : Builtins.ComposedAgree L basis.data.base O :=
    { StandardModel.complete_agree L basis.data A with
      sig := (StandardModel.complete_agree (CompletionAgreement.completeStatic basis.assumed []).1 basis.data
        (CompletionAgreement.assumeFromCatalog basis.assumed [] delta reply)).sig
      delta := (StandardModel.complete_agree (CompletionAgreement.completeStatic basis.assumed []).1 basis.data
        (CompletionAgreement.assumeFromCatalog basis.assumed [] delta reply)).delta }
  haveI sourceLookup : StandardModel.RowLookup (Benitoite.Release.Refinement.Surface.Check.BuiltinSource.custom O).builtins :=
    (StandardModel.RowEnv.ofAgree namesWF basis.data includes formed.logic agree).toRowLookup
  have sourcePure : (Benitoite.Release.Refinement.Surface.Check.BuiltinSource.custom O).builtins.PureResourceFree := by
    intro name sg found kind
    exact stateful.pureResourceFree name sg (checkCanonical_original_sig accepted delta reply found) kind
  obtain ⟨_, wellFormed⟩ := checkCanonical_checkedUnder accepted
  have guarantees := linked_main (checkCanonical_resource_sound accepted delta reply σ parent) wellFormed main ready
  have startTyped : StateTyE P (responseTable (.custom O) basis.rows) σ ε (.run mainClosure [] Store.empty) := by
    rw [table]; exact guarantees.initial.1
  have related : InvariantRel source basis.rows P (responseTable (.custom O) basis.rows) σ ε
      (.run mainClosure [] Store.empty) (.run mainClosure [] Store.empty) :=
    ⟨.run (.mk (.mk .nil) (Code.refl _)) .nil (StoreRel.empty _ _), main_start_avoid basis.rows, startTyped⟩
  have stateful' : (responseTable (.custom O) basis.rows).StatefulCoreAssumptions P responses := by
    rw [table]; exact stateful
  have resolution' : ReplyRespectsResolution (IOName (responseTable (.custom O) basis.rows)) responses := by
    rw [table]; exact resolution
  have resources' : ResourceCallsAgree source basis.rows P (responseTable (.custom O) basis.rows) responses := by
    rw [table]; exact resources
  have wf : ResourceWF P (responseTable (.custom O) basis.rows) ResourceState.empty := ResourceWF.empty _ _
  have observations := fun observation final =>
    setting.config_related_observations stateful' names resolution' resources' sourcePure related
      ResourceState.empty wf observation final
  have divergence := setting.config_related_divergence stateful' names resolution' resources' sourcePure related
    ResourceState.empty wf
  rw [table] at observations divergence
  exact ⟨source, programEq, overlay, observations, divergence⟩

end
end Benitoite.Exchange.CheckInput
