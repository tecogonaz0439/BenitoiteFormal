import SurfaceCheck.Main
import SurfaceCheck.Batch
import Benitoite.Release.Refinement.TypedMeaning

open Lean hiding Term
open Lean.Elab.Command
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface
open CertificateScan Benitoite.Exchange.ProofQueries

#print axioms CertificateScan.Closed.checkBlockAt
#print axioms CertificateScan.Opened.checkBlockAt
#print axioms CertificateScan.ClosedInfer.draft
#print axioms CertificateScan.OpenedInfer.draft
#print axioms CertificateScan.taggedProof
#print axioms CertificateScan.taggedProofWithAt
#print axioms CertificateScan.proofDraft
#print axioms CertificateScan.Draft.and
#print axioms CertificateScan.Draft.after
#print axioms CertificateScan.Draft.afterJoins
#print axioms CertificateScan.Draft.hasQueryFailure
#print axioms CertificateScan.joins
#print axioms CertificateScan.collect
#print axioms CertificateScan.observe
#print axioms CertificateScan.observe_result
#print axioms Benitoite.Exchange.ProofQueries.insert
#print axioms Benitoite.Exchange.ProofQueries.report
#print axioms Benitoite.Exchange.ProofQueries.encodedQuery_sound
#print axioms Benitoite.Exchange.ProofQueries.document
#print axioms Benitoite.Exchange.ProofQueries.write
#print axioms Benitoite.Exchange.ProofAnswerData.replay
#print axioms Benitoite.Exchange.ProofAnswerData.decode
#print axioms Benitoite.Exchange.ProofAnswerData.read
#print axioms Benitoite.Exchange.ProofRecheck.checkTable
#print axioms Benitoite.Exchange.ProofRecheck.run
#print axioms Benitoite.Exchange.ProofRecheck.writeTable
#print axioms run
#print axioms main

run_cmd do
  let env ← getEnv
  let soundness := [``Term.interpret_constructed_field, ``Term.observe_sound,
    ``Term.interpret_rename_model, ``IntegerProjection.predicate_sound,
    ``CheckFormation.projectionCheck_sound, ``Certificate.sound_at, ``Certificate.sound,
    ``CertificateKernel.implication_sound_at, ``Entails.sound, ``checkAccounted_proved,
    ``ProofContract.Accepted.sound, ``CheckSubtyping.LogicCertificate.soundAt,
    ``TypedMeaning.bridge_slots, ``TypedMeaning.carrierFacts_meaning_closed,
    ``typed_value_meaning_closed]
  let mut count : Nat := 0
  let mut measured := false
  for (name, _) in env.constants.toList do
    let text := name.toString
    let measureLemma := text.endsWith ".IntegerProjection.integerAs_constructed_measure_at"
    if measureLemma then measured := true
    if measureLemma || soundness.contains name || text.contains "CertificateScan" || text.contains "CertificateDraft" ||
        text.contains "Benitoite.Exchange.ProofQueries" ||
        text.contains "Benitoite.Exchange.ProofAnswerData" ||
        text.contains "Benitoite.Exchange.ProofRecheck" || text.startsWith "_private.SurfaceCheck.Main" then
      count := count + 1
      for dependency in ← Lean.collectAxioms name do
        unless ["propext", "Quot.sound", "Classical.choice"].contains dependency.toString do
          throwError "unexpected axiom {dependency} in {name}"
  unless count > 0 do throwError "no new declarations audited"
  unless measured do throwError "the constructed-field measure lemma was not audited"
  logInfo m!"{count} declarations audited, no unexpected axioms or sorryAx"

private def body (candidate : Candidate) (observations : List CertificateScan.Observation) :
    BodyOutcome :=
  ⟨[0,0,1], candidate, 0, 10, 10, .ok {formed := true, observations}⟩

private def row (bound : Int) (evidence : Evidence := .pending) : CertificateScan.Observation :=
  ⟨⟨⟨[0,0,1,0,0], 0⟩, [], .le (.integer bound) (.var 0), [some .integer], 100, fun _ => false, none, [true]⟩,
    evidence, []⟩

#eval show IO Unit from do
  let a : Candidate := ⟨.related, true, true⟩
  let b : Candidate := ⟨.ordinary, true, true⟩
  let repeated ← IO.ofExcept <| report ⟨[], [body a [row 0, row 0]]⟩ 10
  unless repeated.rows.size == 1 do throw <| IO.userError "repeated query was not deduplicated"
  let distinct ← IO.ofExcept <| report ⟨[], [body a [row 0], body b [row 1]]⟩ 10
  unless distinct.rows.size == 2 do throw <| IO.userError "different candidates lost queries"
  for observations in [[row 0, row 1], [row 0 .internal, row 1]] do
    let .error reason := report ⟨[], [body a observations]⟩ 10
      | throw <| IO.userError "collision not rejected"
    unless reason.startsWith "certificate query collision at" do throw <| IO.userError reason
    IO.println reason
  IO.println "query collection: duplicate=1, distinct candidates=2, same-candidate collisions rejected=2"
  let present := row 0
  let missing := {present with query := {present.query with sorts := [none]}}
  let unsupported ← IO.ofExcept <| report ⟨[], [body a [missing]]⟩ 10
  unless unsupported.incomplete && unsupported.rows.isEmpty && unsupported.observations.size == 1 do
    throw <| IO.userError "missing sort was not reported"
  let #[message] := unsupported.observations | throw (IO.userError "expected one unsupported observation")
  let observation ← IO.ofExcept (message.getObjValAs? String "missing")
  unless observation == "sorts" do throw <| IO.userError "wrong missing field"
  let reason ← IO.ofExcept (message.getObjValAs? String "reason")
  unless reason == "missing sort for value slot 0" do throw <| IO.userError "wrong missing slot"
  let sparse := {present with query := {
    present.query with
    premises := [.lt (.var 1) (.var 3)]
    goal := .le (.integer 0) (.var 3)
    sorts := [none, some .integer, none, some .integer]}}
  let compact ← IO.ofExcept <| report ⟨[], [body a [sparse]]⟩ 10
  let #[entry] := compact.rows | throw (IO.userError "expected one query after sort compaction")
  let #[details] := compact.observations | throw (IO.userError "expected one compacted observation")
  let removed ← IO.ofExcept (details.getObjVal? "omittedSortSlots")
  let premises ← IO.ofExcept (entry.query.getObjVal? "premises")
  let goal ← IO.ofExcept (entry.query.getObjVal? "goal")
  let sorts ← IO.ofExcept (entry.query.getObjVal? "sorts")
  unless !compact.incomplete && removed == Json.mkObj [("count", toJson (2 : Nat)),
      ("indices", toJson ([0, 2] : List Nat))] &&
      premises == toJson ([.lt (.var 0) (.var 1)] : List Pred) &&
      goal == toJson (Pred.le (.integer 0) (.var 1)) &&
      sorts == toJson ([.integer, .integer] : List «Sort») do
    throw (IO.userError "omitted slots or predicate renaming did not match the original slot order")
  let stopped ← IO.ofExcept <| report ⟨[], [body a [row 0 (.stopped (some .stepsExhausted))]]⟩ 10
  unless stopped.incomplete && stopped.rows.isEmpty && stopped.observations.size == 1 do
    throw <| IO.userError "stopped proof was not reported"
  let supplied ← IO.ofExcept <| report ⟨[], [body a [row 0 .supplied]]⟩ 10
  let #[suppliedObservation] := supplied.observations
    | throw (IO.userError "expected one supplied observation")
  let status ← IO.ofExcept (suppliedObservation.getObjValAs? String "status")
  unless status == "undetermined" && !supplied.incomplete && supplied.rows.isEmpty do
    throw (IO.userError "successful comparison must leave certificate use undetermined")
  let tagged := taggedProof {logic := fun _ _ => none} [] [0, 1] 0 .truth
  let inconsistent := proofDraft [] tagged 100 [] .falsity
  let good := body b [present]
  let bad := {body a [] with outcome := .ok inconsistent}
  let mismatch ← IO.ofExcept <| report ⟨[], [bad, good]⟩ 10
  let #[error] := mismatch.errors | throw (IO.userError "expected one query mismatch")
  let stage ← IO.ofExcept (error.getObjValAs? String "stage")
  unless mismatch.incomplete && mismatch.rows.size == 1 && stage == "query" do
    throw <| IO.userError "a different candidate hid the query inconsistency"
  IO.println "query collection: sort compaction [0, 2], referenced sort, stopped proof, and query mismatch verified"

#eval show IO Unit from do
  let template := row 0
  let field : Term := .field ⟨"R", "R", 0, .integer⟩ (.dataValue "R" [some (.var 0)])
  let program : Benitoite.Release.Refinement.Program :=
    { defs := fun _ => none
      cons := fun c => if c == "R" then some ⟨"R", 0, [.base .integer]⟩ else none
      ops := fun _ => none
      effects := fun _ => none
      classes := fun _ => none
      impls := fun _ => none }
  let formation : CheckFormation.Input := ⟨[], fun d => if d == "R" then ["R"] else [], [], .runtime⟩
  let approve := CheckFormation.certificateProjectionCheck formation program [some (.base .integer)]
  unless approve field do throw (IO.userError "the integer field must be approved")
  let raw := {template.query with goal := .lt (.integer 0) field, projection := approve}
  let candidate : Candidate := ⟨.related, true, true⟩
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := raw}]]⟩ 10
  let #[entry] := output.rows | throw (IO.userError "the integer-only query was not collected")
  unless !output.incomplete && entry.omitted.isEmpty do
    throw (IO.userError "the integer-only query must not need sort compaction")
  let goal ← IO.ofExcept (entry.query.getObjVal? "goal")
  unless goal == toJson raw.goal do
    throw (IO.userError "an integer field alone changed the encoded goal")

#eval show IO Unit from do
  let candidate : Candidate := ⟨.related, true, true⟩
  let template := row 0
  let list : Term := .var 0
  let length := fun t : Term => Pred.lt (.integer 0) (.measure .listLength t)
  let projection : Term :=
    .field ⟨"Record", "Record.mk", 0, .list⟩ (.dataValue "Record.mk" [some list, some (.var 1)])
  let raw := {template.query with
    premises := [length list]
    goal := length projection
    sorts := [some .list, none]
    readable := [true, true]
    projection := termEq projection}
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := raw}]]⟩ 10
  let #[entry] := output.rows | throw (IO.userError "record length query was not collected")
  let goal ← IO.ofExcept (entry.query.getObjVal? "goal")
  unless !output.incomplete && entry.omitted == [1] && goal == toJson (length list) do
    throw (IO.userError "record length did not preserve the selected field")
  let _ ← IO.ofExcept (Benitoite.Exchange.ProofAnswerData.replay entry [] (.use 0))
  let rejected := {raw with projection := fun _ => false}
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := rejected}]]⟩ 10
  let #[observation] := output.observations | throw (IO.userError "expected one rejected projection")
  let reason ← IO.ofExcept (observation.getObjValAs? String "reason")
  unless output.incomplete && output.rows.isEmpty && reason == "missing sort for value slot 1" do
    throw (IO.userError "record length used an unapproved field projection")
  IO.println "query collection: record length rechecked; the unapproved projection remained unsupported"

#eval show IO Unit from do
  -- 型パラメータの型の値のように sort の無い参照できる値は、列の値のスロットの中だけで参照するなら
  -- `null` の sort で送り、参照しないスロットは従来どおり省く。参照できない位置（継続や
  -- `Ctx.extendNone` で空けた位置）は、同じ述語でも送らない。
  let candidate : Candidate := ⟨.related, true, true⟩
  let template := row 0
  let length := fun t : Term => Pred.eq (.measure .listLength t) (.integer 1)
  let listed : Term := .listValue [some (.var 1)]
  let raw := {template.query with
    premises := [length listed]
    goal := length listed
    sorts := [none, none]
    readable := [false, true]}
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := raw}]]⟩ 10
  let #[entry] := output.rows | throw (IO.userError "the readable slot query was not collected")
  let sorts ← IO.ofExcept (entry.query.getObjVal? "sorts")
  let goal ← IO.ofExcept (entry.query.getObjVal? "goal")
  unless !output.incomplete && entry.omitted == [0] && sorts == toJson ([none] : List (Option «Sort»)) &&
      goal == toJson (length (.listValue [some (.var 0)])) do
    throw (IO.userError "the readable slot was not sent with a null sort")
  let _ ← IO.ofExcept (Benitoite.Exchange.ProofAnswerData.replay entry [] (.use 0))
  -- sort を求める位置（整数の比較）からの参照は従来どおり断る。
  let sorted := {raw with goal := .le (.integer 0) (.measure .listLength (.var 1))}
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := sorted}]]⟩ 10
  let #[observation] := output.observations | throw (IO.userError "expected one rejected sorted reference")
  let reason ← IO.ofExcept (observation.getObjValAs? String "reason")
  unless output.incomplete && output.rows.isEmpty && reason == "missing sort for value slot 1" do
    throw (IO.userError "a sorted reference to a slot without a sort was sent")
  -- 参照できない位置は、列の値のスロットの中だけで参照しても送らず、再検査も断る。
  let unreadable := {raw with readable := [false, false]}
  let output ← IO.ofExcept <| report ⟨[], [body candidate [{template with query := unreadable}]]⟩ 10
  let #[observation] := output.observations | throw (IO.userError "expected one rejected unreadable slot")
  let reason ← IO.ofExcept (observation.getObjValAs? String "reason")
  unless output.incomplete && output.rows.isEmpty && reason == "unreadable value slot 1" do
    throw (IO.userError "a reference to an unreadable slot was sent")
  let forged := {entry with original := some unreadable}
  let .error problem := Benitoite.Exchange.ProofAnswerData.replay forged [] (.use 0)
    | throw (IO.userError "replay accepted a reference to an unreadable slot")
  unless problem == "unreadable value slot 1" do throw (IO.userError problem)
  IO.println "query collection: a readable slot inside a list value was sent with a null sort and rechecked; an unreadable one was rejected"

#eval show IO Unit from do
  let candidate : Candidate := ⟨.related, true, true⟩
  let template := row 0
  let value : Term := .var 0
  let bound := fun m t => Pred.lt (.integer 0) (.measure m t)
  let measures : List Measure :=
    [.stringCharacters, .stringBytes, .bytesLength, .mapSize, .setSize, .characterCode, .listLength]
  let rows := measures.zipIdx.map fun (m, index) =>
    let field : Term := .field ⟨"R", "R", 0, m.input⟩ (.dataValue "R" [some value])
    {template with query := {template.query with
      key := {template.query.key with index}
      premises := [bound m value]
      goal := bound m field
      sorts := [some m.input]
      limit := 10000
      projection := termEq field}}
  let outcome := {body candidate rows with productionLimit := 1000}
  let output ← IO.ofExcept <| report ⟨[], [outcome]⟩ 10
  unless !output.incomplete && output.rows.size == measures.length do
    throw (IO.userError "measured query rows were not collected")
  for (m, entry) in measures.zip output.rows.toList do
    let goal ← IO.ofExcept (entry.query.getObjVal? "goal")
    unless entry.omitted.isEmpty && goal == toJson (bound m value) do
      throw (IO.userError "a field measure remained in the encoded goal")
    let _ ← IO.ofExcept (Benitoite.Exchange.ProofAnswerData.replay entry [] (.use 0))
  IO.println "query collection: seven field measures encoded and rechecked without missing sorts"

  -- 既存の応答器が別に作った操作列と証明書を、照会の指紋から元の目標まで照合する。
  let directory ← IO.getEnv "BENITOITE_MEASURE_FIXTURE"
  if let some directory := directory then
    let root : System.FilePath := directory
    let hash := fun (file : String) => do digest (← IO.FS.readFile (root / file))
    let basis : Basis := {
      key := Json.mkObj [("group", toJson "certificate-scan"), ("input", toJson "record"),
        ("kind", toJson "program"), ("name", Json.null)]
      entry := Json.mkObj [("mode", toJson "program"), ("target", Json.null),
        ("variant", toJson "original")]
      corpusSha256 := ← hash "corpus.json"
      builtinsSha256 := ← hash "builtins.json"
      stdlibSha256 := ← hash "stdlib.json"
      proofSteps := ⟨1000, "--proof-steps"⟩
      proofMultiplier := 10 }
    let query ← IO.FS.readFile (root / "queries.json")
    unless (← IO.ofExcept (Json.parse query)) == document basis output do
      throw (IO.userError "the fixed query document differs from the encoded field measures")
    let responses ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "responses.json")))
    let answers ← IO.ofExcept (Benitoite.Exchange.ProofAnswerData.decode basis 1 (← digest query)
      output responses)
    for answer in answers do
      match ← IO.ofExcept answer.certified with
      | some _ => pure ()
      | none => throw (IO.userError "the Rust responder did not certify a field measure")
    IO.println "query collection: seven Rust certificates rechecked against the original field measures"

private def joinProgram (opened : Bool) : Surface.Program :=
  let integer : Ty := .base .integer
  let positive := Ty.refined integer (.lt (.integer 0) (.var 0))
  let probe : Surface.Def :=
    { tparams := [], neffs := 0, names := ["b", "x", "y"], params := [.base .boolean, integer, positive]
      ret := .base .unit, eff := .empty, rangeParams := if opened then [.host] else []
      body := .lastDiscard (.ite (.local 2) (.last (.local 1)) (.last (.local 0))) }
  { defs := fun name => if name == "probe" then some probe else none
    cons := fun _ => none }

private def joinInput (program : Surface.Program) : Check.Input :=
  { D := program.declarations
    builtinSource := .custom {
      sig := fun _ => none, delta := fun _ _ _ _ _ => none
      ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False
      isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False
      refGet := "get", refSet := "set" }
    opPrim := fun _ _ => none
    formation := { atoms := [], ctors := fun _ => [] }
    defs := ["probe"]
    proofSteps := 1000 }

private def probeAccept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none, limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩
    methodKey := fun i m => i ++ "." ++ m }

#eval show IO Unit from do
  -- Integer から正数への証明書は拒否され、逆向きの包含は内部で成立する。
  let key := [0, 0, 1, 0, 3]
  let invalid : CheckSubtyping.ExchangeCertificate := ⟨.leaf ⟨.truth, .closed, [], []⟩, []⟩
  for opened in [false, true] do
    let program := joinProgram opened
    let q := joinInput program
    let verify := fun (sent : Bool) => do
      let certificates (path : List Nat) (index : Nat) :=
        if sent && (path == key) && (index == 0) then some invalid else none
      let input := {q with logicCertificates := certificates}
      let (strict, scan) := observe input probeAccept program 10
      unless strict.isOk do throw (IO.userError s!"reverse join rejected by strict entry, opened={opened}")
      let observed ← IO.ofExcept <| scan.mapError (·.reason)
      let output ← IO.ofExcept <| report observed 10
      unless output.rows.isEmpty && output.incomplete == sent do
        throw (IO.userError s!"wrong collecting result, opened={opened}, certificate={sent}")
      let rejected ← output.observations.filterM fun row => do
        let status ← IO.ofExcept (row.getObjValAs? String "status")
        pure (status == "rejectedCertificate")
      unless rejected.size == (if sent then 6 else 0) do
        throw (IO.userError s!"wrong number of rejected join certificates, opened={opened}")
      for row in rejected do
        let query ← IO.ofExcept (row.getObjVal? "query")
        let position ← IO.ofExcept (query.getObjValAs? (List Nat) "path")
        let index ← IO.ofExcept (query.getObjValAs? Nat "index")
        unless position == key && index == 0 do throw (IO.userError "wrong rejected join key")
    verify false
    verify true
  IO.println "closed and open reverse joins accepted; rejected forward certificates preserved (6 each)"

private def replayProgramWith (guard : Ty) (arm : Block) : Surface.Program :=
  let integer : Ty := .base .integer
  let boolean : Ty := .base .boolean
  let probe : Surface.Def :=
    { tparams := [], neffs := 0, names := ["positive", "negative", "flag", "guard"]
      params := [.refined integer (.lt (.integer 0) (.var 0)),
        .refined integer (.lt (.var 0) (.integer 0)), boolean, guard]
      ret := .base .unit, eff := .empty, body := .last (.ifOnly (.local 0) arm) }
  { defs := fun name => if name == "probe" then some probe else none
    cons := fun _ => none }

/-- 篩 `flag = v` の条件。枝の事実 `flag = true` は構造的な証明書で示す。 -/
private def replayGuard : Ty := .refined (.base .boolean) (.compare .boolean .eq (.var 1) (.var 0))

/-- 篩 `listLength([v]) = positive` の条件。枝の事実 `listLength([true]) = positive` は `v` を値に替える
合同を要し、構造的な証明書を組めないので、照会に戻る。 -/
private def fallbackGuard : Ty :=
  .refined (.base .boolean) (.eq (.measure .listLength (.listValue [some (.var 0)])) (.var 3))

private def replayProgram (arm : Block) : Surface.Program := replayProgramWith replayGuard arm

#eval show IO Unit from do
  let positive : Ty := .refined (.base .integer) (.lt (.integer 0) (.var 0))
  let trueFlag : Ty := .refined (.base .boolean) (boolCond (.var 0) true)
  let one : Surface.Expr := .literal (.integer ⟨1, by decide⟩)
  let proof : CheckSubtyping.ExchangeCertificate :=
    ⟨.leaf ⟨.lt (.integer 0) (.integer 1), .closed, [], []⟩, []⟩
  -- 枝の事実（`guard` の篩を真で開いた `flag = true`）は、推論が構造的な証明書で示すので、
  -- 使う・使わないにかかわらず観測にも照会にもならない。構造的な証明書を組めない条件
  -- （`fallbackGuard`）の枝の事実は照会に戻り、使わなければ `unused`、使えば `required` と観測する。
  let lengthTrue : Ty :=
    .refined (.list (.base .boolean)) (.eq (.measure .listLength (.var 0)) (.var 4))
  let listTrue : Surface.Expr := .list (.base .boolean) (.cons (.literal (.boolean true)) .nil)
  let cases : List (String × Ty × Block × Option CheckSubtyping.ExchangeCertificate × List (String × String)) := [
    ("branch fact proved structurally", replayGuard, .last .unit, none, []),
    ("replay requires the fact", replayGuard, .lastBind .bind trueFlag (.local 1), none, []),
    ("supplied proof changes premises", replayGuard, .lastBind .bind positive one, some proof,
      [("undetermined", "required")]),
    ("join is also pending", replayGuard,
      .lastDiscard (.ite (.local 1) (.last (.local 3)) (.last (.local 2))),
      none, [("required", "join"), ("required", "required")]),
    ("unused fallback branch fact", fallbackGuard, .last .unit, none, [("unused", "branchFact")]),
    ("replay requires the fallback fact", fallbackGuard, .lastBind .bind lengthTrue listTrue, none,
      [("required", "branchFact"), ("required", "required")])]
  for (label, guard, arm, fixed, expected) in cases do
    let program := replayProgramWith guard arm
    let q := {joinInput program with
      fixedProofFunctions := ["probe"]
      functionSteps := fun _ => 1000
      logicCertificates := fun path index => if path == [0,0,1,0,1,0] && index == 0 then fixed else none }
    let scan ← IO.ofExcept ((collect q program 10).mapError (·.reason))
    let output ← IO.ofExcept (report scan 10)
    unless !output.incomplete && !output.integrityError && output.errors.isEmpty do
      throw (IO.userError s!"standard replay {label}: incomplete or inconsistent collection")
    let mut actual := []
    for observation in output.observations do
      let query ← IO.ofExcept (observation.getObjVal? "query")
      let priority ← IO.ofExcept (query.getObjValAs? Nat "priority")
      let status ← IO.ofExcept (observation.getObjValAs? String "status")
      if priority == 0 && status != "internal" then
        let role ← IO.ofExcept (observation.getObjValAs? String "obligation")
        actual := actual ++ [(status, role)]
        if status == "unused" then
          let reason ← IO.ofExcept (observation.getObjValAs? String "reason")
          unless reason == "branch fact not assumed in checked replay" &&
              !output.rows.any (·.query == query) && !output.seen.any (·.query == query) do
            throw (IO.userError "unused branch fact entered the proof exchange")
    unless actual == expected do
      throw (IO.userError s!"standard replay {label}: expected {repr expected}, got {repr actual}")
    IO.println s!"standard replay {label}: {repr actual}"

#eval show IO Unit from do
  let integer : Ty := .base .integer
  let positive : Ty := .refined integer (.lt (.integer 0) (.var 0))
  let xIsFive := Pred.eq (.var 1) (.integer 5)
  let guard := Ty.refined (.refined (.base .boolean) xIsFive) (boolCond (.var 0) true)
  let probe : Surface.Def :=
    { tparams := [], neffs := 0, names := ["x", "guard"], params := [integer, guard]
      ret := .base .unit, eff := .empty
      body := .last (.ifOnly (.local 0) (.lastBind .bind positive (.local 1))) }
  let program : Surface.Program :=
    { defs := fun name => if name == "probe" then some probe else none
      cons := fun _ => none }
  let path := [0, 0, 1, 0, 1, 0]
  -- 関係付きの候補は、引数の型から得た四つの前提の後ろに、枝の事実 x = 5 を置く。
  let valid : Certificate := .substitute (.lt (.integer 0) (.var 0)) (.integer 5) (.var 1)
    (.symm (.hyp 4)) (.leaf ⟨.lt (.integer 0) (.integer 5), .closed, [], []⟩) .integer
  let cases : List (String × Certificate × Bool × List (Nat × String)) := [
    ("corrupted fixed certificate", .use 99, false,
      [(0, "rejectedCertificate"), (1, "rejectedCertificate"), (2, "rejectedCertificate"),
       (3, "rejectedCertificate"), (4, "rejectedCertificate"), (5, "rejectedCertificate")]),
    ("fixed certificate in another context", valid, true,
      [(0, "undetermined"), (1, "undetermined"), (2, "required"),
       (3, "undetermined"), (4, "undetermined"), (5, "required")])]
  for (label, certificate, accepted, expected) in cases do
    let q := {joinInput program with
      fixedProofFunctions := ["probe"]
      functionSteps := fun _ => 1000
      logicCertificates := fun p i => if p == path && i == 0 then some ⟨certificate, []⟩ else none }
    let (strict, scan) := observe q probeAccept program 10
    let scan ← IO.ofExcept (scan.mapError (·.reason))
    let output ← IO.ofExcept (report scan 10)
    unless strict.isOk == accepted && output.incomplete == !accepted &&
        output.integrityError == !accepted && output.rows.isEmpty && output.errors.isEmpty do
      throw (IO.userError s!"{label}: strict={strict.isOk}, incomplete={output.incomplete}, integrityError={output.integrityError}, queries={output.rows.size}, errors={output.errors.size}")
    let mut actual := []
    for row in output.observations do
      let query ← IO.ofExcept (row.getObjVal? "query")
      let p ← IO.ofExcept (query.getObjValAs? (List Nat) "path")
      let i ← IO.ofExcept (query.getObjValAs? Nat "index")
      if p == path && i == 0 then
        let priority ← IO.ofExcept (query.getObjValAs? Nat "priority")
        let status ← IO.ofExcept (row.getObjValAs? String "status")
        let reason ← IO.ofExcept (row.getObjVal? "reason")
        let role ← IO.ofExcept (row.getObjValAs? String "obligation")
        let goal ← IO.ofExcept (query.getObjVal? "goal")
        unless role == "required" && goal == toJson (Pred.lt (.integer 0) (.var 1)) &&
            (status != "required" || reason == toJson "required query was not proved") do
          throw (IO.userError s!"{label}: wrong goal, obligation, or reason at priority {priority}")
        actual := (priority, status) :: actual
    unless actual.mergeSort (fun left right => left.1 ≤ right.1) == expected do
      throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual.reverse}")
    IO.println s!"{label}: {repr expected}, strict={strict.isOk}, incomplete={output.incomplete}"

#eval show IO Unit from do
  let goal := Pred.compare .boolean .eq (.var 0) (.boolean true)
  let premises := [Pred.or goal goal]
  let path := [0, 1, 1, 0]
  let ctx : Ctx := [some (.base .boolean)]
  -- 連言と選言に各 1 訪問、左右それぞれに原子 2 と閉鎖 1 の計 8 訪問を要する。
  let result := Ty.refined (.base .integer) (goal.shiftV 1 0)
  let term := Block.last (.literal (.integer ⟨1, by decide⟩))
  let input := joinInput (joinProgram false)
  let strict (limit : Nat) :=
    CheckDeclarations.bodyResult {input with proofSteps := limit} [] [] ctx premises path term result .empty
  let .error err := strict 7 | throw (IO.userError "propositional search ignored the shared step limit")
  unless err.kind == .unknown && err.reason == "proof accounting stopped" && (strict 8).isOk do
    throw (IO.userError "strict entry did not distinguish exhaustion at 7 steps from success at 8")
  let source : Source := {searchLimit := 7}
  let proof := taggedProofWithAt source ctx premises path 0 goal
  let draft := proofDraft ctx proof 7 premises goal
  let candidate : Candidate := ⟨.related, true, true⟩
  let output ← IO.ofExcept <| report ⟨[], [{body candidate [] with
    productionLimit := 7, comparisonMultiplier := 1, outcome := .ok draft}]⟩ 1
  let #[entry] := output.rows | throw (IO.userError "search exhaustion did not emit one query")
  unless !output.incomplete && entry.key == ⟨path, 0⟩ do
    throw (IO.userError "a failed or displaced propositional query was emitted")
  IO.println "propositional search: 7 stops and emits the query, 8 proves both branches"

-- 明示 return に必要な線形証明書を使い、同じ位置で上限だけが違う場合を比べる。
private def limitProbe : Surface.Def :=
  let positive := Ty.refined (.base .integer) (.lt (.integer 0) (.var 0))
  let nonnegative := Ty.refined (.base .integer) (.le (.integer 0) (.var 0))
  { tparams := [], neffs := 0, names := ["x"], params := [positive]
    ret := nonnegative, eff := .empty, body := .last (.returnE nonnegative (.local 0)) }

macro "batchPrivate%" ident:ident : term => do
  let ns := Name.num `_private.SurfaceCheck.Batch 0 ++ `SurfaceCheck.Batch
  return Lean.mkIdent (ns ++ ident.getId)

open Benitoite.Exchange Benitoite.Exchange.CheckInput in
private def probePrepared (limit : Nat) : Prepared :=
  let materials : CheckTables.Materials := {defs := [("probe", limitProbe)]}
  { materials, input := withInheritedLimit (joinInput materials.program) limit
    constructors := true, records := true, implNames := true, outside := [], atoms := []
    atoms_eq := rfl, accept := probeAccept, builtinNames := [], canonicalNames := []
    canonicalSig := fun _ => none, canonicalRawSig := fun _ => none, canonicalCons := []
    canonicalAtoms := [], closure := ⟨[], []⟩, standardData := [], unknownBuiltins := [] }

open Benitoite.Exchange Benitoite.Exchange.ProofAnswerData in
#eval IO.FS.withTempDir fun dir => do
  let original := probePrepared 73
  let target := (batchPrivate% Target.definition) "probe"
  let originalReport ← IO.ofExcept <| (batchPrivate% scanAnswers)
    original.input original.materials 1 (some target) #[]
  unless originalReport.rows.size == 6 do
    throw (IO.userError s!"expected 6 original queries, found {originalReport.rows.size}")
  let proof : Certificate := .refute <| (List.replicate 7 ()).foldl
    (fun next _ => .consume next) (.derive (.combine [(2, 1), (3, 1)] ⟨[0, 0, 0, 0], -2⟩)
      (.closeLinear 4))
  let answers ← originalReport.rows.mapM fun entry => do
    let verified ← IO.ofExcept (ProofAnswerData.replay entry [] proof)
    return (⟨entry, "proved", none, some 0, .ok (some verified)⟩ : Answer)
  let check (label : String) (multiplier : Nat) := do
    let io ← (batchPrivate% newExchangeIO)
      ((batchPrivate% QueryOptions.mk) (dir / label) multiplier none) (some 73) "" "" ""
    (batchPrivate% checkExchange) io original (SurfaceCheck.Batch.normalize original).1
      "fixture" "limits" target answers
  let same ← check "same" 1
  let sameReport := (batchPrivate% ExchangeResult.exchange) same
  let sameResponses ← IO.ofExcept (sameReport.getObjValAs? (Array Json) "responses")
  unless ((batchPrivate% ExchangeResult.verdict) same).isOk &&
      !((batchPrivate% ExchangeResult.failed) same) && ((batchPrivate% ExchangeResult.next) same).isNone &&
      sameResponses.size == 6 && sameResponses.all (fun r => r.getObjValAs? Nat "round" matches .ok 0) &&
      sameResponses.toList.countP (fun (r : Json) => r.getObjValAs? String "status" matches .ok "used") == 1 do
    throw (IO.userError "same limits did not reuse the six answers at round 0")
  let different ← check "different" 2
  let exchange := (batchPrivate% ExchangeResult.exchange) different
  let responses ← IO.ofExcept (exchange.getObjValAs? (Array Json) "responses")
  let some requested := (batchPrivate% ExchangeResult.next) different
    | throw (IO.userError "different limits did not request another query")
  unless !((batchPrivate% ExchangeResult.failed) different) && responses.isEmpty &&
      requested.rows.size == 6 && (exchange.getObjValAs? Nat "nextRound" matches .ok 1) do
    throw (IO.userError "different limits did not issue six new queries without reusing answers")
  for entry in requested.rows do
    let some old := originalReport.rows.find? entry.sameKey
      | throw (IO.userError s!"new query changed its key: {repr entry.key}")
    let before := old.query
    unless (before.getObjValAs? Nat "productionLimit" matches .ok 73) &&
        (before.getObjValAs? Nat "comparisonLimit" matches .ok 73) &&
        before.setObjVal! "comparisonLimit" (toJson (146 : Nat)) == entry.query do
      throw (IO.userError s!"query changed outside its limits: {repr entry.key}")
  IO.println "batch query reuse: same limits reused six answers; changed limits issued six new queries"

#print axioms limitProbe
#print axioms probePrepared

/-- 期待の型の無い `if b then x else y`（`x` は正、`y` は非負）。合流の照会（義務 `join`）と、合流した型への
枝の照会（義務 `required`）を作り、どちらを示さなくても受理する。 -/
private def optionalJoinProgram : Surface.Program :=
  let integer : Ty := .base .integer
  let positive := Ty.refined integer (.lt (.integer 0) (.var 0))
  let nonneg := Ty.refined integer (.le (.integer 0) (.var 0))
  let probe : Surface.Def :=
    { tparams := [], neffs := 0, names := ["b", "x", "y"], params := [.base .boolean, positive, nonneg]
      ret := .base .unit, eff := .empty
      body := .lastDiscard (.ite (.local 2) (.last (.local 1)) (.last (.local 0))) }
  { defs := fun name => if name == "probe" then some probe else none
    cons := fun _ => none }

-- 必須でない照会の打ち切りの扱いを、合流の照会で確かめる。合流の照会だけを打ち切り、枝の照会は示さない答えにする。
-- 枝の照会（必須の義務）も打ち切ると、比較の打ち切りとして失敗する。
open Benitoite.Exchange in
#eval show IO Unit from do
  let joinKey := [0, 0, 1, 0, 3]
  let program := optionalJoinProgram
  let q := withInheritedLimit (joinInput program) 3
  let scanned ← IO.ofExcept ((collect q program 1).mapError (·.reason))
  let report ← IO.ofExcept (report scanned 1)
  unless report.rows.size == 12 && report.rows.all (fun entry =>
      entry.query.getObjValAs? Nat "comparisonLimit" matches .ok 3) &&
      (report.rows.filter (·.key.path == joinKey)).size == 6 do
    throw (IO.userError "expected six join and six branch queries with a three-step comparison limit")
  let basis : Basis := ⟨.null, .null, "", "", "", ⟨3, "--proof-steps"⟩, 1⟩
  let queries := roundDocument basis 1 report
  let digest ← digest (queries.pretty ++ "\n")
  for (used, onlyJoin, complete) in
      [(3, true, true), (2, true, true), (1, true, false), (0, true, false), (4, true, false), (3, false, false)] do
    let rows := report.rows.map fun entry =>
      let stop := !onlyJoin || entry.key.path == joinKey
      Json.mkObj [
        ("path", toJson entry.key.path), ("index", toJson entry.key.index),
        ("candidate", candidateJson entry.candidate),
        ("status", toJson (if stop then "stopped" else "unproved")),
        ("reason", toJson (if stop then "comparisonStepsExhausted" else "handwritten unproved")),
        ("usedOperations", toJson (if stop then used else 0)),
        ("certificate", .null), ("actions", .arr #[])]
    let responses := Json.mkObj [("version", toJson (5 : Nat)), ("basis", toJson basis),
      ("round", toJson (1 : Nat)), ("queriesSha256", toJson digest), ("responses", .arr rows)]
    let result ← IO.ofExcept (ProofRecheck.run q probeAccept program basis [⟨queries, digest, responses⟩])
    let reason ← IO.ofExcept (result.exchange.getObjVal? "reason")
    unless result.verdict.isOk && result.complete == complete &&
        reason == (if complete then .null else toJson "comparisonStepsExhausted") do
      throw (IO.userError s!"unexpected optional stop disposition with {used} operations, join only {onlyJoin}")
  IO.println "optional join stop at limit 3: use 3 and 2 completed; use 1, 0 and 4 failed; stopped required queries failed"
