import Benitoite.Release.Refinement.Surface.CertificateDraftInfer
import Benitoite.Release.Refinement.Surface.CheckAccept

namespace Benitoite.Release.Refinement.Surface.CertificateScan
open CheckDeclarations CheckAdmissible CheckValueBinding CheckTables
noncomputable section

structure Candidate where
  bindingMode : BindingMode
  closeValues : Bool
  operatorRelations : Bool
  deriving BEq

def candidates : List Candidate :=
  [⟨.related, true, true⟩, ⟨.related, false, true⟩, ⟨.ordinary, true, true⟩,
   ⟨.related, true, false⟩, ⟨.related, false, false⟩, ⟨.ordinary, true, false⟩]

structure BodyOutcome where
  path : List Nat
  candidate : Candidate
  priority : Nat
  productionLimit : Nat
  comparisonMultiplier : Nat
  outcome : CheckInfer.Result Draft

structure ScanResult where
  formationErrors : List Check.Error
  bodies : List BodyOutcome

def comparisonLimit (n multiplier : Nat) : Nat :=
  Check.scaleProofSteps n multiplier

/-- 上限を選択済みの本体と固定標準本体は保ち、独立材料の未指定分にだけ指定を適用する
（設計書 07-04「Exchange format versions」）。 -/
def withInheritedLimit (q : Check.Input) (limit : Nat) : Check.Input :=
  { q with
    proofSteps := limit
    constantStepDefault := limit
    functionSteps := fun n =>
      if q.fixedProofFunctions.contains n || q.selectedProofFunctions.contains n then q.functionSteps n else limit
    methodSteps := fun i m =>
      if q.fixedProofImplementations.contains i || q.selectedProofMethods.contains (i, m) then q.methodSteps i m
      else limit }

def functionMultiplier (q : Check.Input) (name : FunName) (multiplier : Nat) : Nat :=
  if q.fixedProofFunctions.contains name then 1 else multiplier

private def methodMultiplier (q : Check.Input) (owner : ImplName) (multiplier : Nat) : Nat :=
  if q.fixedProofImplementations.contains owner then 1 else multiplier

def comparisonDefinition (q : Check.Input) (multiplier : Nat) (n : FunName) (d : Def) : Def :=
  {d with proofSteps := d.proofSteps.map (fun limit => comparisonLimit limit (functionMultiplier q n multiplier))}

private def fixedBody (q : Check.Input) : List Nat → Bool
  | 0 :: i :: _ => q.defs[i]?.any q.fixedProofFunctions.contains
  | 1 :: i :: _ => q.impls[i]?.any q.fixedProofImplementations.contains
  | _ => false

/-- 元の入力の上限を比較用に一度だけ換算する。関数に明示属性がある場合は本体の検査が換算後の属性を
優先し、メソッドの検査は実装名とメソッド名で引いた値だけを読む（設計書 07-04「Properties proved」）。 -/
def comparisonInput (q : Check.Input) (p : Program) (multiplier : Nat) : Check.Input × Program :=
  let input := {q with
    proofSteps := comparisonLimit q.proofSteps multiplier
    constantStepMultiplier := fun path => if fixedBody q path then 1 else multiplier
    functionSteps := fun n => comparisonLimit (q.functionSteps n) (functionMultiplier q n multiplier)
    methodSteps := fun i m => comparisonLimit (q.methodSteps i m) (methodMultiplier q i multiplier)}
  let program := {p with defs := fun n => (p.defs n).map (comparisonDefinition q multiplier n)}
  (input, program)

private def sameQuestion (query : Query) (premises : List Pred) (goal : Pred) : Bool :=
  predEq query.goal goal && List.isEqv query.premises premises predEq

/-- 固定表を生成した候補で再検査した照会を、同じ鍵の別候補と照合する。
元の照会が未検証または一意でない鍵では、別候補でも固定表を検査する。 -/
private def fixedSource (q : Check.Input) (reference : List Observation) (source : Source) : Source :=
  let verified := fun key =>
    match reference.filter (fun row => row.query.key == key) with
    | [{query, evidence := .supplied, ..}] => some query
    | _ => none
  {source with
    logic := fun path index =>
      match q.logicCertificates path index with
      | none => source.logic path index
      | some proof => if (verified ⟨path, index⟩).isSome then none else some proof
    answer := fun key premises goal =>
      match q.logicCertificates key.path key.index with
      | none => source.answer key premises goal
      | some proof =>
        match verified key with
        | none => (none, false)
        | some query =>
          if sameQuestion query premises goal then (some proof, false)
          -- 問いが元と異なると固定表を当てない。内部の証明が成立しなければ未証明（declined）とする。
          else (none, true)}

/-- 標準本体は固定表で検査する。枝の追加事実だけが保留された場合は、その事実を仮定せずに
本体を再検査する。検査済みの本体が得られ、供給済みの証明書の照会がすべて残る場合にだけ
再検査の結果を使う。元の走査の証明書の拒否、打ち切り、照会の不整合は保持する。 -/
private def inspectFixedBody (inspect : Source → BodyOutcome) (source : Source) : BodyOutcome := Id.run do
  let scanned := inspect source
  let .ok draft := scanned.outcome | return scanned
  unless source.speculate && draft.progress == .pending && !draft.hasQueryFailure &&
      draft.pendingKeys.all (fun key =>
        draft.obligations.filter (fun (known, _) => known == key) == [(key, .branchFact)]) do
    return scanned
  let replay := inspect {source with speculate := false}
  let .ok checked := replay.outcome | return scanned
  unless checked.progress == .checked && !checked.hasQueryFailure do return scanned
  let retained := draft.observations.all fun before =>
    match before.evidence with
    | .supplied => checked.observations.any fun after =>
      match after.evidence with
      | .supplied => before.query.key == after.query.key && before.query.sorts == after.query.sorts &&
        before.query.readable == after.query.readable &&
        before.query.limit == after.query.limit && before.query.productionLimit == after.query.productionLimit &&
        sameQuestion before.query after.query.premises after.query.goal
      | _ => false
    | .internal | .pending => true
    | .unusedBranchFact | .declined | .rejected | .stopped _ => false
  unless retained do return scanned
  let unused := draft.observations.foldr (fun row rest =>
    match row.evidence with
    | .pending => {row with evidence := .unusedBranchFact} :: rest
    | _ => rest) []
  return {replay with outcome := .ok {checked with observations := checked.observations ++ unused}}

private def body (source : Candidate → Source) (q : Check.Input) (multiplier : Nat) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (opened : Bool) (term : Block) (a : Ty)
    (e : Eff) : List BodyOutcome :=
  let enabled := { q with
    proofSteps := comparisonLimit q.proofSteps multiplier
    constantStepMultiplier := fun _ => multiplier }
  let infer := if opened then OpenedInfer.draftWith else ClosedInfer.draftWith
  let inspect := fun c priority (certs : Source) =>
    let certs := {certs with
      bindingMode := c.bindingMode
      closeValues := c.closeValues
      operatorRelations := c.operatorRelations
      formation := some (enabled.formation, enabled.D.core)}
    BodyOutcome.mk path c priority q.proofSteps multiplier (infer enabled certs rows C Γ Φ path term a e)
  if fixedBody q path then
    match candidates.zipIdx with
    | [] => []
    | (first, priority) :: rest =>
      let initial := inspectFixedBody (inspect first priority) (fixedSource q [] (source first))
      let reference := match initial.outcome with
        | .ok draft =>
          if draft.progress == .checked && draft.inconsistentQueries.isEmpty then draft.observations else []
        | .error _ => []
      initial :: rest.map fun (c, priority) =>
        inspectFixedBody (inspect c priority) (fixedSource q reference (source c))
  else candidates.zipIdx.map fun (c, priority) => inspect c priority (source c)

private def inTel (policy : Candidate → Source) (q : Check.Input) (mult : Nat) (rows : List Bool) (C : TypeCtx) (path : List Nat)
    (opened : Bool) (term : Block) (Γ : Ctx) (Φ : List Pred) : Tel → List BodyOutcome
  | .done a e =>
    let source := fun candidate => { policy candidate with searchLimit := comparisonLimit q.proofSteps mult }
    body source q mult rows C Γ Φ path opened term a e
  | .param _ a rest => inTel policy q mult rows C path opened term (Γ.extend a) (Φ.map Pred.lift) rest

private def collectDefinition (policy : Candidate → Source) (q : Check.Input) (mult : Nat) (path : List Nat) (d : Def) :
    Check.Result (List BodyOutcome) := do
  let q := CheckOpenDeclarations.definitionInput q d
  let opened := !d.rangeParams.isEmpty || RangeClauseSource.block d.body
  let t := d.toFunDecl.tel
  Check.require path "proof step limit must be positive" (d.proofSteps != some 0)
  let wellFormed :=
    decide (NamesWF d.coreNames d.coreParams) &&
      rowsTelCheck q.formation.atoms d.neffs t &&
      CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds d.tparams) (.dependentFn t) .value
  let annotation := if opened then CheckOpen.constructorsClosed q &&
      CheckOpen.annotation q d.tparams [] (path ++ [0]) (.dependentFn t)
    else Check.annotation q d.tparams [] (path ++ [0]) (.dependentFn t)
  Check.require path "function declaration is invalid" (wellFormed && annotation)
  return inTel policy q mult (telQ d.neffs t) d.tparams (path ++ [1]) opened d.body [] [] t

private def append (acc : ScanResult) : Check.Result (List BodyOutcome) → ScanResult
  | .ok bodies => {acc with bodies := acc.bodies ++ bodies}
  | .error e => {acc with formationErrors := acc.formationErrors ++ [e]}

private def collectMethod (policy : Candidate → Source) (q : Check.Input) (mult : Nat) (i : ImplName) (m : MethName)
    (location : List Nat) (id : ImplDecl) (cd : ClassDecl) (view : CoverageView) :
    Check.Result (List BodyOutcome) := do
  match cd.methods m, id.methods m with
  | none, none => return []
  | some ms, some term =>
    Check.require location "implementation method signature is invalid"
      (decide (q.methodParamNames i m = ms.names ∧ NamesWF ms.names ms.params) &&
        rowsTelCheck q.formation.atoms ms.neffs ms.tel)
    let source := methodInput q i m ms view id.rparams
    let opened := !source.formation.rangeKinds.isEmpty || RangeClauseSource.block term
    if opened then
      Check.require location "constructor annotations contain free ranges" (CheckOpen.constructorsClosed source)
    return inTel policy source mult (telQ ms.neffs ms.tel)
      (ms.tparams ++ TypeCtx.values id.tparams) location opened term
      (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) [] (methodTel q id ms)
  | _, _ => throw ⟨location, "implementation method does not agree with class", .rejected⟩

private def collectImplementation (policy : Candidate → Source) (q : Check.Input) (mult : Nat) (i : ImplName)
    (path : List Nat) (id : ImplDecl) (views : MethName → CoverageView)
    (result : ScanResult) : Check.Result ScanResult := do
  let some cd := q.D.classes id.cls | throw ⟨path, "implementation class is missing", .rejected⟩
  Check.require path "implementation declaration is invalid"
    (CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds (TypeCtx.values id.tparams)) id.target cd.argumentKind &&
      CheckFormation.annotations q.formation q.D.core (TypeCtx.values id.tparams) [] (path ++ [0]) id.dictTys &&
      checkSupers q (path ++ [2]) id cd)
  let mut result := result
  for (m, n) in q.methods.zipIdx do
    result := append result (collectMethod policy q mult i m (path ++ [1, n]) id cd (views m))
  return result

def collectWith (q : Check.Input) (p : Program) (multiplier : Nat)
    (policy : Candidate → Source) : Check.Result ScanResult := do
  let ready := CheckPreparation.prepare q p
  let q := ready.input
  let p := ready.program
  Check.require [] (CheckVariance.failureReason q.D.core q.ctorNames)
    (CheckVariance.check q.formation q.D.core q.dataNames q.ctorNames)
  Check.require [] "invalid effect declarations" (effectsCheck q)
  let mut result : ScanResult := ⟨[], []⟩
  for (name, i) in q.defs.zipIdx do
    if let some d := p.defs name then
      let source := {q with D := q.D.withView (p.functionViews name), proofSteps := q.functionSteps name}
      result := append result (collectDefinition policy source (functionMultiplier q name multiplier) [0, i] d)
    else
      result := append result (.error ⟨[0, i], s!"missing definition in prepared program: {name}", .rejected⟩)
  for (name, i) in q.impls.zipIdx do
    if let some impl := p.impls name then
      match collectImplementation policy q (methodMultiplier q name multiplier) name [1, i] impl (p.methodViews name) result with
      | .ok observed => result := observed
      | .error err => result := append result (.error err)
    else
      result := append result (.error ⟨[1, i], s!"missing implementation in prepared program: {name}", .rejected⟩)
  return result

def collect (q : Check.Input) (p : Program) (multiplier : Nat) : Check.Result ScanResult :=
  collectWith q p multiplier (fun _ => {logic := q.logicCertificates})

def observe (q : Check.Input) (A : CheckAccept.AcceptInput) (p : Program) (multiplier : Nat) :
    Except CheckAccept.EntryError Unit × Check.Result ScanResult :=
  let (input, program) := comparisonInput q p multiplier
  (CheckAccept.checkProgramAccepted input A program, collect q p multiplier)

theorem observe_result (q : Check.Input) (A : CheckAccept.AcceptInput) (p : Program) (multiplier : Nat) :
    (observe q A p multiplier).1 =
      CheckAccept.checkProgramAccepted (comparisonInput q p multiplier).1 A (comparisonInput q p multiplier).2 :=
  rfl

end
end Benitoite.Release.Refinement.Surface.CertificateScan
