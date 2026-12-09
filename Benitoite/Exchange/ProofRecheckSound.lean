import Benitoite.Exchange.CompletedResponse
import Benitoite.Exchange.ProofRecheck

/-! # 証明書再検査の健全性と完成表の応答契約 -/

namespace Benitoite.Exchange.CheckInput

open Benitoite.Release.Refinement.Surface

/-- 回 0 の判定は、外部の応答を加えずに固定の証明書を保つ再検査に等しい。 -/
theorem observe_fst_eq_checkTable_nil (q : Check.Input) (A : CheckAccept.AcceptInput)
    (p : Program) (multiplier : Nat) :
    (CertificateScan.observe q A p multiplier).1 = ProofRecheck.checkTable q A p multiplier [] := by
  have same : ProofRecheck.withCertificates q [] = q.logicCertificates := by
    funext path index
    unfold ProofRecheck.withCertificates certificateTable
    cases q.logicCertificates path index <;> rfl
  rw [CertificateScan.observe_result]
  simp [ProofRecheck.checkTable, CertificateScan.comparisonInput, same]

private theorem bindUnit_ok {E : Type} {x y : Except E Unit}
    (h : (x >>= fun _ => y) = .ok ()) : x = .ok () ∧ y = .ok () := by
  cases x with
  | error _ => cases h
  | ok value => cases value; exact ⟨rfl, h⟩

private theorem require_ok {path reason condition}
    (h : Check.require path reason condition = .ok ()) : condition = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

set_option maxHeartbeats 600000 in
/-- 証明書表の再検査を通った本体は、正規名で準備した同じ宣言と組込みの下で型付けられ、必須の判定を満たす。
比較用の予算は検査時にだけ使う。 -/
theorem proofRecheck_sound {input b s operators p}
    (prepared : prepareCanonical input b s operators = .ok p)
    (limit : Option Nat) {multiplier entries}
    (accepted : ProofRecheck.checkTable
      (match limit with
        | none => p.input
        | some n => CertificateScan.withInheritedLimit p.input n)
      p.accept p.materials.program multiplier entries = .ok ()) :
    CheckTables.CheckedUnder p.materials.program p.input ∧
      CheckAccept.Accepted p.accept p.input p.materials.program := by
  let source := p.materials.program
  let withLimit := match limit with
    | none => p.input
    | some n => CertificateScan.withInheritedLimit p.input n
  let updated (name : String) := CertificateScan.comparisonDefinition withLimit multiplier name
  let program := { source with defs := fun name => (source.defs name).map (updated name) }
  let budget := (CertificateScan.comparisonInput withLimit source multiplier).1
  let q := { p.input with
    proofSteps := budget.proofSteps
    functionSteps := budget.functionSteps
    methodSteps := budget.methodSteps
    constantStepDefault := budget.constantStepDefault
    constantStepMultiplier := budget.constantStepMultiplier
    logicCertificates := ProofRecheck.withCertificates withLimit entries }
  have qEq : q = { budget with logicCertificates := ProofRecheck.withCertificates withLimit entries } := by
    cases limit <;> rfl
  have h : CheckAccept.checkProgramAccepted q p.accept program = .ok () := by
    rw [qEq]
    exact accepted
  have inactive : CheckPreparation.enabled p.input.builtinSource = false := by
    have readyParts : ∃ part : Parts, p = part.prepared := by
      unfold prepareCanonical at prepared
      simp only [Functor.map, Except.map] at prepared
      split at prepared
      · cases prepared
      · cases prepared
        exact ⟨_, rfl⟩
    obtain ⟨part, rfl⟩ := readyParts
    simp [Parts.prepared, CheckPreparation.input, CheckTables.Materials.input, part.custom, CheckPreparation.enabled]
  have same : CheckPreparation.prepare q program = ⟨q, program⟩ := by
    simp only [CheckPreparation.prepare, show q.builtinSource = p.input.builtinSource from rfl,
      inactive, Bool.false_eq_true, ite_false]
  obtain ⟨names, acceptNames, defs, impls⟩ := prepareCanonical_support prepared
  obtain ⟨extension, _, _⟩ := prepareCanonical_realizes prepared
  have sound := (prepareCanonical_entry prepared).2
  have selected {name d} (found : program.defs name = some d) :
      ∃ original, source.defs name = some original ∧ updated name original = d :=
    Option.map_eq_some_iff.mp found
  have mapped {name d} (found : source.defs name = some d) :
      program.defs name = some (updated name d) := by simp only [program, found, Option.map_some]
  have qSound : q.Sound :=
    ⟨sound.formation, sound.tables, sound.sat, sound.admits, sound.ranges, sound.operators⟩
  have qAcceptNames : CheckAccept.NamesComplete q program := by
    refine ⟨?_, acceptNames.2⟩
    intro name d found
    obtain ⟨original, found, _⟩ := selected found
    exact acceptNames.1 name original found
  obtain ⟨checks, cover⟩ := CheckAccept.checkProgramAccepted_ok h
  have checked : CheckTables.checkPreparedProgram q program = .ok () := by
    simpa only [CheckTables.checkProgram, same] using checks
  unfold CheckTables.checkPreparedProgram at checked
  obtain ⟨variance, rest⟩ := bindUnit_ok checked
  obtain ⟨effects, rest⟩ := bindUnit_ok rest
  obtain ⟨definitions, implementations⟩ := bindUnit_ok rest
  have covered := CheckAccept.acceptProgram_sound qAcceptNames cover
  refine ⟨⟨CheckVariance.check_sound sound.formation names.dataNames names.ctorNames (require_ok variance),
    ?_, extension, ?_, ?_⟩, ?_, covered.2⟩
  · intro name d found
    obtain ⟨path, step⟩ := CheckTables.checkNamed_sound definitions name (names.defs name d found)
      (updated name d) (mapped found)
    have supported := defs name d found
    have typed := CheckDeclarations.checkDef_sound (d := updated name d)
      ((qSound.withView (source.functionViews name)).withProofSteps (q.functionSteps name))
      ⟨supported.signature, supported.body⟩ names.ctorNames step
    exact typed
  · apply CheckTables.effectsCheck_sound (ho := names.operations) (h := require_ok effects)
    intro label ops found
    have field : p.input.D.effects = source.effects :=
      congrArg Benitoite.Release.Refinement.Program.effects extension.2.2.1
    exact names.effects label ops (field ▸ found)
  · intro name id found
    obtain ⟨path, step⟩ := CheckTables.checkNamed_sound implementations name (names.impls name id found) id found
    obtain ⟨supported, complete⟩ := impls name id found
    have typed := CheckDeclarations.checkImpl_sound (q := q) (id := id) qSound
      { target := supported.target, methods := supported.methods, supers := supported.supers }
      ⟨complete.methods, complete.supers⟩ names.ctorNames step
    exact typed
  · intro name d found
    exact covered.1 name (updated name d) (mapped found)

open Benitoite.Release.Refinement in
/-- 比較用の上限で受理された本体を、同じ準備の宣言列と全件表で結合する。資源付きの保証には
完成表の応答契約を使う。 -/
theorem proofRecheck_completed_sound {input b s operators p}
    (prepared : prepareCanonical input b s operators = .ok p)
    (limit : Option Nat) {multiplier entries}
    (accepted : ProofRecheck.checkTable
      (match limit with
        | none => p.input
        | some n => CertificateScan.withInheritedLimit p.input n)
      p.accept p.materials.program multiplier entries = .ok ())
    (delta : Benitoite.Release.PrimName → List Benitoite.Release.Refinement.Ty →
      List Benitoite.Release.Refinement.Eff → List RangeExpr → List Benitoite.Release.Refinement.Val → Option Outcome)
    (reply : Builtins.StatefulResponses) :
    let basis := Classical.choice (prepareCanonical_basis_exists prepared)
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows delta reply
    let B := StandardModel.complete L basis.data A
    CheckAccept.Accepted p.accept p.input p.materials.program ∧
      P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧
        (CompletedResponseContract P B reply →
          B.CoreAssumptions P ∧ B.TargetAgreement P ∧
            ∀ σ, ProgramGuarantees P B σ (StandardModel.completeResponses L basis.data A reply)) := by
  obtain ⟨checked, covered⟩ := proofRecheck_sound prepared limit accepted
  exact ⟨covered, prepareCanonical_completed_sound prepared checked delta reply⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface.PredicateSimulation in
/-- 証明書を適用した実入口の受理から、同じ完成表の応答の存在、型付けと資源付きの保証を得る。 -/
theorem proofRecheck_response_exists {input b s operators p}
    (prepared : prepareCanonical input b s operators = .ok p)
    (limit : Option Nat) {multiplier entries}
    (accepted : ProofRecheck.checkTable
      (match limit with
        | none => p.input
        | some n => CertificateScan.withInheritedLimit p.input n)
      p.accept p.materials.program multiplier entries = .ok ()) :
    let basis := Classical.choice (prepareCanonical_basis_exists prepared)
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    ∃ δ reply,
      let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ reply
      let B := StandardModel.complete L basis.data A
      CompletedSimulationResponseContract P B reply ∧
        CheckAccept.Accepted p.accept p.input p.materials.program ∧
        P.WellFormed ∧ P.WellTyped B ∧ P.EffectsOk B ∧ B.CoreAssumptions P ∧ B.TargetAgreement P ∧
        ∀ σ, ProgramGuarantees P B σ (StandardModel.completeResponses L basis.data A reply) := by
  intro basis P L
  obtain ⟨δ, reply, contract⟩ := Benitoite.Release.Refinement.CompletedResponseExamples.response_exists prepared
  obtain ⟨covered, formed, typed, effects, guarantees⟩ :=
    proofRecheck_completed_sound prepared limit accepted δ reply
  have parent := contract.toNamedCompletedResponseContract.toCompletedResponseContract
  exact ⟨δ, reply, contract, covered, formed, typed, effects, guarantees parent⟩

open Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface.PredicateSimulation in
/-- 従来の実入口の成功から、その四定理が使う同じ核と完成表に対して、応答契約と完成の証拠を得る。 -/
theorem checkCanonical_response_exists {input b s operators entry}
    (accepted : checkCanonical input b s operators = .ok entry) :
    let p := entry.val
    let basis := checkCanonical_basis accepted
    let P := linkProgram (StandardModel.program p.materials.program.externals) p.input.opPrim p.materials.program
    let L := (CompletionAgreement.completeStatic basis.assumed basis.rows).1
    ∃ δ reply,
      let A := CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ reply
      CompletedSimulationResponseContract P (StandardModel.complete L basis.data A) reply ∧
        StandardModel.Completion L basis.data A := by
  intro p basis P L
  obtain ⟨δ, reply, contract⟩ :=
    Benitoite.Release.Refinement.CompletedResponseExamples.response_exists (checkCanonical_prepared accepted)
  have same : CompletedSimulationResponseContract P
      (StandardModel.complete L basis.data (CompletionAgreement.assumeFromCatalog basis.assumed basis.rows δ reply))
      reply := contract
  exact ⟨δ, reply, same, checkCanonical_completion accepted δ reply
    same.toNamedCompletedResponseContract.toCompletedResponseContract⟩

/-- `--proof-steps` を指定した準備の成功から、正規名の準備の成功と継承上限の適用後の入力を得る。 -/
theorem inheritedPreparation {input builtins stdlib operators limit ready}
    (h : prepareWithProofSteps input builtins stdlib operators limit = .ok ready) :
    ∃ original, prepareCanonical input builtins stdlib operators = .ok original ∧
      ready = {original with input := CertificateScan.withInheritedLimit original.input limit} := by
  unfold prepareWithProofSteps at h
  split at h
  · cases prepared : prepareCanonical input builtins stdlib operators with
    | error error => simp [prepared, Functor.map, Except.map] at h
    | ok original =>
      simp [prepared, Functor.map, Except.map] at h
      exact ⟨original, rfl, h.symm⟩
  · change (Except.error "inherited proof step limit must be in 1..u64::MAX" : Except String Prepared) =
      .ok ready at h
    cases h

/-- `--proof-steps` と証明書表を使う全プログラムの再検査が受理すれば、正規名の準備で得た材料の型付けと必須判定の受理が成り立つ。 -/
theorem inheritedRecheck {input builtins stdlib operators limit ready multiplier entries}
    (prepared : prepareWithProofSteps input builtins stdlib operators limit = .ok ready)
    (accepted : ProofRecheck.checkTable ready.input ready.accept ready.materials.program multiplier entries = .ok ()) :
    ∃ original, prepareCanonical input builtins stdlib operators = .ok original ∧
      CheckTables.CheckedUnder original.materials.program original.input ∧
      CheckAccept.Accepted original.accept original.input original.materials.program := by
  obtain ⟨original, h, rfl⟩ := inheritedPreparation prepared
  exact ⟨original, h, proofRecheck_sound h (some limit) accepted⟩

/-- `--proof-steps` を指定した通常の全プログラム検査が受理すれば、正規名の準備で得た材料の型付けと必須判定の受理が成り立つ。 -/
theorem inheritedStrict {input builtins stdlib operators limit ready}
    (prepared : prepareWithProofSteps input builtins stdlib operators limit = .ok ready)
    (accepted : CheckAccept.checkProgramAccepted ready.input ready.accept ready.materials.program = .ok ()) :
    ∃ original, prepareCanonical input builtins stdlib operators = .ok original ∧
      CheckTables.CheckedUnder original.materials.program original.input ∧
      CheckAccept.Accepted original.accept original.input original.materials.program := by
  obtain ⟨original, h, rfl⟩ := inheritedPreparation prepared
  let q := CertificateScan.withInheritedLimit original.input limit
  let program := original.materials.program
  have inactive : CheckPreparation.enabled original.input.builtinSource = false := by
    obtain ⟨part, rfl⟩ : ∃ part : Parts, original = part.prepared := by
      unfold prepareCanonical at h
      simp only [Functor.map, Except.map] at h
      split at h
      · cases h
      · cases h
        exact ⟨_, rfl⟩
    simp [Parts.prepared, CheckPreparation.input, CheckTables.Materials.input, part.custom, CheckPreparation.enabled]
  have stable : CheckPreparation.prepare q program = ⟨q, program⟩ := by
    simp only [CheckPreparation.prepare, show q.builtinSource = original.input.builtinSource from rfl,
      inactive, Bool.false_eq_true, ite_false]
  obtain ⟨names, acceptNames, defs, impls⟩ := prepareCanonical_support h
  obtain ⟨extension, _, _⟩ := prepareCanonical_realizes h
  have sound := (prepareCanonical_entry h).2
  have boundedSound : q.Sound :=
    ⟨sound.formation, sound.tables, sound.sat, sound.admits, sound.ranges, sound.operators⟩
  have boundedNames : CheckTables.NamesComplete q program :=
    ⟨names.defs, names.impls, names.effects, names.operations, names.dataNames, names.ctorNames⟩
  have boundedDefs n d (found : program.defs n = some d) : CheckDeclarations.DefSupport q d :=
    ⟨(defs n d found).signature, (defs n d found).body⟩
  have supported i id (found : program.impls i = some id) : CheckDeclarations.ImplSupport q id := by
    have support := (impls i id found).1
    exact ⟨support.target, support.methods, support.supers⟩
  have complete i id (found : program.impls i = some id) : CheckDeclarations.ImplNamesComplete q id := by
    have listed := (impls i id found).2
    exact ⟨listed.methods, listed.supers⟩
  have check := @CheckAccept.checkProgramAccepted_sound q original.accept program
  rw [stable] at check
  obtain ⟨typed, covered⟩ :=
    check boundedSound boundedNames boundedDefs supported complete extension acceptNames accepted
  exact ⟨original, h, ⟨typed.variance, typed.defs, typed.extension, typed.effects, typed.impls⟩, covered⟩

end Benitoite.Exchange.CheckInput
