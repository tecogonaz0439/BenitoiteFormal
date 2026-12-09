import Benitoite.Exchange.ProofRecheckSound

namespace Benitoite.Release.Refinement.CompletedResponseExamples

open Surface.PredicateSimulation

example (w : Witness) : CompletedResponseContract (StandardModel.program []) w.B w.respond :=
  w.total.toNamedCompletedResponseContract.toCompletedResponseContract

example (w : Witness) : NamedCompletedResponseContract (StandardModel.program []) w.B w.respond :=
  w.total.toNamedCompletedResponseContract

example (w : Witness) : CompletedSimulationResponseContract (StandardModel.program []) w.B w.respond :=
  w.total

end Benitoite.Release.Refinement.CompletedResponseExamples

namespace Benitoite.Exchange.CompletedResponseExamples

open Lean CheckInput Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface
open Benitoite.Release.Refinement.Surface.PredicateSimulation (CompletedSimulationResponseContract)

private def accessorInput : Input :=
  let header : Header := {
    tparams := [], neffs := 0, effParams := [], names := ["value"],
    params := [.data "Point" []], ret := .base "Integer", eff := [] }
  let body : CoreDef := {
    header, body := .matchC (.var 0) [.mk [⟨.con "Point" [.var], [0]⟩] none (.ret (.var 0))],
    lambdaEffects := [], supers := [] }
  let decl : RecordConDecl := { data := "Point", ntys := 0, fields := ["x"], args := [.base "Integer"] }
  { group := "completed-response", name := "accessor", excluded := [],
    dataTypes := [⟨.ordinary, "root", "Point", "Point", true, false, [("Point", "Point")]⟩],
    definitions := [{ name := "Point.x (fn:0)", scope := .accessor "fn:0" "Point" 0 decl body }],
    records := [⟨"Point", "Point", 0, [("x", .base "Integer")]⟩],
    constants := [], ops := [], effects := [], primOps := [], classes := [], impls := [],
    scopeAcceptance := .null, issuerEffects := [], handlerObservations := [] }

private def accessorBuiltins : BuiltinInput :=
  let ctor : DataCtorEntry :=
    { name := "Point", constructorName := some "Point", fields := some ["x"], args := [.base "Integer"] }
  let point : DataEntry := {
    package := "root", name := "Point", typeName := "Point", ntys := 0,
    isRecord := true, extensible := false, builtin := .ordinary, ctors := [ctor] }
  { group := accessorInput.group, name := accessorInput.name, prims := [], effects := [],
    resources := [], summaries := [], statePure := [], supplementalData := [], supplementalPrims := [],
    effKinds := [], valKinds := [], admitsR := [], valContents := [], dataDecls := [point] }

private def AcceptedCompletion {input b s operators entry}
    (canonical : checkCanonical input b s operators = .ok entry) : Prop :=
    let p := entry.val
    let basis := checkCanonical_basis canonical
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    ∃ δ reply,
      let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ reply
      let B := StandardModel.complete L basis.data A
      CompletedSimulationResponseContract P B reply ∧
        P.WellTyped B ∧ B.CoreAssumptions P ∧ B.TargetAgreement P ∧
        ∀ σ, ProgramGuarantees P B σ (StandardModel.completeResponses L basis.data A reply)

private theorem acceptedAccessorCompletion {input b s operators entry}
    (canonical : checkCanonical input b s operators = .ok entry)
    (checked : CheckTables.CheckedUnder entry.val.materials.program entry.val.input)
    (formed : entry.val.materials.program.WellFormed) :
    AcceptedCompletion canonical := by
  unfold AcceptedCompletion
  intro p basis P L
  have values := checkCanonical_values canonical P
  obtain ⟨δ, reply, contract, _⟩ := checkCanonical_response_exists canonical
  let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ reply
  have fields :=
    CompletionAgreement.complete_fields_of_static basis.assumed basis.rows basis.data (A := A) rfl basis.fields
  obtain ⟨_, realizes, includes⟩ := checkCanonical_realizes canonical
  have wf := CompletionAgreement.completeStatic_wf basis.assumed basis.valid.2
  obtain ⟨_, typed, _⟩ :=
    CompletionAgreement.linked_of_fields wf basis.data A fields formed checked realizes includes values
  let parent := contract.toNamedCompletedResponseContract.toCompletedResponseContract
  obtain ⟨_, _, _, core, targets, _⟩ := checkCanonical_complete_sound canonical δ reply parent
  exact ⟨δ, reply, contract, typed, core, targets, fun σ => checkCanonical_resource_sound canonical δ reply σ parent⟩

private def AccessorConnection : Prop :=
    ∃ entry,
    ∃ canonical : checkCanonical accessorInput accessorBuiltins
      { group := accessorInput.group, name := accessorInput.name, functions := [], impls := [] } [] = .ok entry,
    let p := entry.val
    CheckTables.CheckedUnder p.materials.program p.input ∧
    CheckAccept.Accepted p.accept p.input p.materials.program ∧
    (∃ cd, p.materials.program.accessors "fn:0" = some ("Point", 0) ∧
      p.materials.program.cons "Point" = some cd ∧ AccessorOk p.materials.program.declarations "Point" cd 0) ∧
    AcceptedCompletion canonical

/-- 再検査の受理と同じ材料の取得関数に対して、整形式の欄から `AccessorOk` を供給する。 -/
private def accessorWitness : Except String (PLift AccessorConnection) :=
  let sidecar : StdlibInput :=
    { group := accessorInput.group, name := accessorInput.name, functions := [], impls := [] }
  match canonical : checkCanonical accessorInput accessorBuiltins sidecar [] with
  | .error err => .error err
  | .ok entry =>
    let p := entry.val
    have prepared : prepareCanonical accessorInput accessorBuiltins sidecar [] = .ok p := by
      unfold checkCanonical at canonical
      split at canonical
      · cases canonical
      · rename_i candidate hp
        split at canonical
        · cases canonical
        · cases canonical; exact hp
    let program := p.materials.program
    match accepted : ProofRecheck.checkTable p.input p.accept program 2 [] with
    | .error err => .error (reprStr err)
    | .ok () =>
      if key : program.accessors "fn:0" = some ("Point", 0) then
        match ordinary : program.defs "fn:0", declared : program.cons "Point" with
        | none, some cd =>
          let checked := proofRecheck_sound prepared none accepted
          let formed := prepareCanonical_wellFormed prepared
          let witness := acceptedAccessorCompletion canonical checked.1 formed
          .ok ⟨⟨entry, canonical, checked.1, checked.2,
            ⟨cd, key, declared, formed.accessors _ _ _ key ordinary cd declared⟩, witness⟩⟩
        | _, _ => .error "expected a generated accessor and its constructor"
      else .error "missing accessor Point.x"

#eval show IO Unit from do
  let _ ← IO.ofExcept accessorWitness
  IO.println "accepted accessor: Point.x"

end Benitoite.Exchange.CompletedResponseExamples
