import Benitoite.Exchange.ProofAnswerData
import Benitoite.Exchange.CheckInput

/-! 問い合わせへの応答を再生し、表を未変更の型検査・受理の入口に渡す。 -/
namespace Benitoite.Exchange.ProofRecheck
open Lean Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface
open CertificateScan ProofQueries ProofAnswerData

abbrev Verdict := Except CheckAccept.EntryError Unit

/-- 標準本体の固定の証明書を保ち、比較の応答の証明書を加える。 -/
def withCertificates (q : Check.Input) (entries : List LogicCertificateEntry) :
    List Nat → Nat → Option CheckSubtyping.ExchangeCertificate :=
  fun path index =>
    (q.logicCertificates path index).orElse (fun _ => CheckInput.certificateTable entries path index)

def checkTable (q : Check.Input) (accept : CheckAccept.AcceptInput)
    (p : Benitoite.Release.Refinement.Surface.Program) (multiplier : Nat) (entries : List LogicCertificateEntry) : Verdict :=
  let (input, program) := comparisonInput q p multiplier
  CheckAccept.checkProgramAccepted
    {input with logicCertificates := withCertificates q entries} accept program

private def scan (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (mult : Nat) (policy : Candidate → Source) :
    Except String (ScanResult × Report) := do
  let bodies ← (collectWith q p mult policy).mapError fun e => s!"{e.path}: {e.reason}"
  return (bodies, ← report bodies mult)

private def lookup (answers : Array Answer) (candidate : Candidate)
    (key : Key) (premises : List Pred) (goal : Pred) :
    Option CheckSubtyping.ExchangeCertificate × Bool :=
  match answers.find? (fun a => a.entry.candidate == candidate && a.entry.key == key &&
      a.entry.original.any (fun x => x.premises == premises && x.goal == goal)) with
  | none => (none, false)
  | some a =>
    match a.certified with
    | .ok (some entry) => (some ⟨entry.certificate, entry.actions⟩, false)
    | .ok none | .error _ => (none, true)

private def withAnswers (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (mult : Nat) (answers : Array Answer) :
    Except String Report :=
  Prod.snd <$> scan q p mult (fun c => {logic := q.logicCertificates, answer := lookup answers c})

private def sameOccurrence (l r : Entry) : Bool := l.sameKey r && l.sameContext r

private def occurrence (e : Entry) : List (String × Json) :=
  [("path", toJson e.key.path), ("index", toJson e.key.index), ("candidate", candidateJson e.candidate)]

private def responseJson (round : Nat) (a : Answer) (status : String) (reason : Option String) : Json :=
  Json.mkObj (occurrence a.entry ++ [("query", a.entry.query), ("round", toJson round),
    ("status", toJson status), ("reason", toJson reason), ("usedOperations", toJson a.used)])

private def productionExceeded (a : Answer) : Except String Bool := do
  let budget ← a.entry.query.getObjValAs? Nat "productionLimit"
  return a.used.any (· > budget)

private structure RoundState where
  report : Report
  active : Array Answer := #[]
  history : Array (Nat × Answer) := #[]
  changes : Array Json := #[]
  issued : List (Array Entry)
  /-- 比較用の上限による打ち切りのうち、任意の義務に当たらないもの。失敗に数えるかは採った候補で決める。 -/
  blockingStops : Array Answer := #[]

private def predecessorChanged (old : Entry) (resolved : Array Answer) (changes : List (Entry × Entry)) :
    Bool :=
  old.dependencies.any fun k =>
    resolved.any (fun a => a.entry.candidate == old.candidate && a.entry.key == k) ||
    changes.any (fun (e, _) => e.candidate == old.candidate && e.key == k)

private def changedQueries (old new : Array Entry) (resolved : Array Answer) :
    Except String (List Entry × Array Json) := do
  let mut differences := []
  for before in old do
    if let some after := new.find? before.sameKey then
      if !before.sameContext after then
        differences := differences ++ [(before, after)]
  let mut explained := []
  let mut pending := differences
  for _ in differences do
    let (next, rest) := pending.partition fun (entry, _) => predecessorChanged entry resolved explained
    explained := explained ++ next
    pending := rest
  if let (entry, _) :: _ := pending then
    throw s!"certificate query changed without a resolved predecessor at {repr entry.key}"
  let events := explained.toArray.map fun (before, after) => Json.mkObj (occurrence before ++ [
    ("before", before.query), ("after", after.query),
    ("dependsOn", toJson (before.dependencies.map fun k =>
      Json.mkObj [("path", toJson k.path), ("index", toJson k.index)]))])
  return (explained.map Prod.fst, events)

/-- 各走査で失効する答えを除去する。残る答えが減る場合にだけ走査を繰り返す。 -/
private def refresh (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (mult : Nat) (old : Report)
    (resolved : Array Answer) (fuel : Nat) (active : Array Answer) :
    Except String (Report × Array Answer × Array Json) := do
  match fuel with
  | 0 => throw "certificate query recalculation did not stabilize"
  | fuel + 1 =>
    let observed ← withAnswers q p mult active
    let (changed, events) ← changedQueries old.seen observed.seen resolved
    let remaining := active.filter (fun a => !changed.any (sameOccurrence a.entry))
    if remaining.size == active.size then
      let rows := observed.rows.filter (fun e => !remaining.any (fun a => sameOccurrence e a.entry))
      return ({observed with rows}, remaining, events)
    let (report, answers, later) ← refresh q p mult old resolved fuel remaining
    return (report, answers, (events ++ later).toList.eraseDups.toArray)

private def advance (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (basis : Basis)
    (state : RoundState) (n : Nat) (round : AnswerRound) :
    Except String (RoundState × Option String) := do
  unless round.queries == roundDocument basis n state.report do
    throw s!"round {n}: recorded queries differ from the recalculated query document"
  let verified ← decode basis n round.queryDigest state.report round.responses
  let combined := (state.active.filter fun a => !verified.any (fun b => sameOccurrence a.entry b.entry)) ++ verified
  let history := state.history ++ verified.map (n, ·)
  let blockingStops := state.blockingStops ++
    verified.filter (fun a => comparisonExceeded a && !optionalComparisonStop state.report a)
  match refresh q p basis.proofMultiplier state.report verified (combined.size + 1) combined with
  | .error reason => return ({state with history, blockingStops}, some reason)
  | .ok (report, active, changes) =>
    let next : RoundState := {
      report := report
      active := active
      history := history
      blockingStops := blockingStops
      changes := state.changes ++ changes
      issued := state.issued ++ [report.rows]}
    return (next, none)

private structure Trial where
  candidate : Candidate
  table : List LogicCertificateEntry
  answers : List Answer
  verdict : Verdict

private structure TableAnswer where
  answer : Answer
  certificate : LogicCertificateEntry

private structure TableChoices where
  shared : List TableAnswer := []
  variants : List TableAnswer := []

/-- 同鍵の全観測で文脈が一致する場合だけ、候補間で同じ答えを使う。 -/
private def tableChoices (state : RoundState) : TableChoices := Id.run do
  let mut shared := []
  let mut variants := []
  for a in state.active do
    if state.report.seen.any (sameOccurrence a.entry) then
      if let .ok (some certificate) := a.certified then
        let choice : TableAnswer := ⟨a, certificate⟩
        let conflicts := state.report.seen.any fun seen =>
          seen.key == a.entry.key && !seen.sameContext a.entry
        if conflicts then
          variants := choice :: variants
        else if !(shared.any fun prior => prior.answer.entry.key == a.entry.key) then
          shared := choice :: shared
  return ⟨shared.reverse, variants.reverse⟩

/-- 検査しなかった候補。報告に候補と表の件数だけを残す。 -/
private structure Untried where
  candidate : Candidate
  certificates : Nat

/-- 候補を優先度の順に検査し、最初に受理した候補で止める。採る候補は全件を検査した場合と同じである
（受理した最初の候補を採り、受理がなければ全件を検査する）。表の形の検査は全候補で行う。 -/
private def tables (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (accept : CheckAccept.AcceptInput)
    (mult : Nat) (state : RoundState) : Except String (List Trial × List Untried) := do
  let choices := tableChoices state
  let mut tried : List Trial := []
  let mut untried : List Untried := []
  let mut accepted := false
  for candidate in candidates do
    let matched := choices.shared ++ choices.variants.filter (·.answer.entry.candidate == candidate)
    let table := matched.map (·.certificate)
    LogicCertificateEntry.validate table
    if accepted then
      untried := untried ++ [⟨candidate, table.length⟩]
    else
      let verdict := checkTable q accept p mult table
      accepted := verdict.isOk
      tried := tried ++ [⟨candidate, table, matched.map (·.answer), verdict⟩]
  return (tried, untried)

private def selectedBodies (result : ScanResult) : Except String (List (BodyOutcome × Draft)) := do
  unless result.formationErrors.isEmpty do throw "strict entry accepted but replay walk reported formation errors"
  (result.bodies.map (·.path)).eraseDups.mapM fun path => do
    for body in result.bodies do
      if body.path == path then
        if let .ok draft := body.outcome then
          if draft.progress == .checked && draft.inconsistentQueries.isEmpty then return (body, draft)
    throw s!"strict entry accepted but replay walk found no checked candidate at {path}"

/-- 採った候補の表で走査し直し、検査が読んだ供給の証明書を集める。証明書を外した再検査は行わない。 -/
private def validateSelection (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program)
    (mult : Nat) (trial : Trial) :
    Except String (List (Candidate × Key) × Array Json) := do
  let (result, collected) ← scan q p mult (fun _ =>
    {logic := withCertificates q trial.table, speculate := false})
  let selected ← selectedBodies result
  let mut used := []
  let mut choices := #[]
  for (body, draft) in selected do
    choices := choices.push <| Json.mkObj [("path", toJson body.path),
      ("candidate", candidateJson body.candidate), ("priority", toJson body.priority)]
    for row in draft.observations do
      let key := row.query.key
      let some actual := collected.seen.find? (fun e => e.key == key && e.candidate == body.candidate)
        | throw s!"selected query has no recalculated context at {repr key}"
      if let .supplied := row.evidence then
        if (q.logicCertificates key.path key.index).isNone then
          let some answer := trial.answers.find? (fun a => a.entry.key == key)
            | throw s!"used certificate has no answer at {repr key}"
          unless answer.entry.sameContext actual do
            throw s!"used certificate context differs at {repr key}"
          used := (answer.entry.candidate, key) :: used
  return (used.eraseDups, choices)

private def sameRows (l r : Array Entry) : Bool :=
  l.size == r.size && l.all (fun a => r.any (sameOccurrence a))

structure Outcome where
  verdict : Verdict
  exchange : Json
  complete : Bool
  next : Option (Nat × Report)
  table : List LogicCertificateEntry
  round : Nat

private def answerObservation (trial : Trial) (selected : List (Candidate × Key))
    (accepted : Bool) (round : Nat) (a : Answer) : Json :=
  match a.certified with
  | .error reason => responseJson round a "rejectedCertificate" (some reason)
  | .ok none => responseJson round a a.status a.reason
  | .ok (some _) =>
    let supplied := trial.answers.any (fun b => sameOccurrence a.entry b.entry)
    if supplied && selected.contains (a.entry.candidate, a.entry.key) then
      responseJson round a "used" none
    else if accepted && !supplied then
      responseJson round a "unused" (some "answer did not enter the selected certificate table")
    else responseJson round a "undetermined" (some "use could not be attributed to this answer")

private def trialJson (trial : Trial) : Json :=
  Json.mkObj [("candidate", candidateJson trial.candidate), ("certificates", toJson trial.table.length),
    ("accepted", toJson trial.verdict.isOk), ("tried", toJson true)]

private def untriedJson (u : Untried) : Json :=
  Json.mkObj [("candidate", candidateJson u.candidate), ("certificates", toJson u.certificates),
    ("accepted", Json.null), ("tried", toJson false)]

/-- 別候補の正規の打ち切りは採った表の判定を変えない（設計書 07-04「Properties proved」）。 -/
private def blocking (trial : Trial) (a : Answer) : Bool :=
  !(trial.verdict.isOk && a.entry.candidate != trial.candidate && validComparisonStop a)

private def markAdoption (rows : Array Json) (observation : Json) : Json :=
  match observation.getObjValAs? String "status", observation.getObjVal? "query" with
  | .ok "undetermined", .ok query =>
    let fields := ["path", "index", "candidate", "premises", "goal", "sorts",
      "productionLimit", "comparisonLimit"]
    let matching := rows.find? fun row =>
      match row.getObjVal? "query" with
      | .ok saved => fields.all fun name =>
        match saved.getObjVal? name, query.getObjVal? name with
        | .ok a, .ok b => a == b
        | _, _ => false
      | .error _ => false
    match matching, observation.getObj? with
    | some row, .ok object =>
      match row.getObjVal? "status", row.getObjVal? "reason" with
      | .ok status, .ok reason => .obj ((object.insert "status" status).insert "reason" reason)
      | _, _ => observation
    | _, _ => observation
  | _, _ => observation

private def summarize (q : Check.Input) (p : Benitoite.Release.Refinement.Surface.Program) (accept : CheckAccept.AcceptInput)
    (basis : Basis) (n : Nat) (state : RoundState) (priorFailure : Option String) :
    Except String Outcome := do
  let (trials, untried) ← tables q p accept basis.proofMultiplier state
  let first :: _ := trials | throw "no certificate table candidates"
  let trial := match trials.find? (·.verdict.isOk) with
    | some chosen => chosen
    | none => match trials.find? (fun t => t.verdict matches .error (.cover _ _)) with
      | some covered => covered
      | none => first
  let selection := if trial.verdict.isOk then validateSelection q p basis.proofMultiplier trial
    else .ok ([], #[])
  let used := match selection with | .ok (used, _) => used | .error _ => []
  let paths := match selection with | .ok (_, paths) => paths | .error _ => #[]
  let responseRows := state.history.map fun (round, a) =>
    answerObservation trial used (trial.verdict.isOk && selection.isOk) round a
  let rejected := responseRows.filter (fun row => (row.getObjValAs? String "status").toOption == some "rejectedCertificate")
  let above ← state.history.filterM fun (_, a) => productionExceeded a
  let over := state.history.filter fun (_, a) => comparisonExceeded a
  let aboveRows := above.map fun (round, a) =>
    responseJson round a a.status (some (a.reason.getD "used operations exceed the production limit"))
  let overRows := over.map fun (round, a) =>
    let reason := match a.certified with | .error why => some why | .ok _ => a.reason
    responseJson round a a.status reason
  let observations := state.report.observations.map (markAdoption responseRows)
  let failure := priorFailure.orElse fun _ =>
    if state.blockingStops.any (blocking trial) then some "comparisonStepsExhausted"
    else if !rejected.isEmpty then some "rejectedCertificates"
    else if state.report.integrityError then some "incomplete certificate query recalculation"
    else match selection with
      | .error err => some err
      | .ok _ => match trial.verdict with
        | .ok () => none
        | .error (.cover key reason) => some s!"required check failed at {repr key}: {repr reason}"
        | .error (.typing _) =>
          if state.report.rows.isEmpty then some "no progress: no new or changed pending query"
          else if state.issued.dropLast.any (sameRows state.report.rows) then some "repeated certificate query state"
          else if n ≥ maxRounds then some "proof response round limit exceeded"
          else none
  let complete := failure.isNone && trial.verdict.isOk
  let next := if failure.isNone && !complete then some (n+1, state.report) else none
  let stage := if complete then "rechecked" else if next.isSome then "collected" else "failed"
  return ⟨trial.verdict, Json.mkObj [
    ("basis", toJson basis), ("round", toJson n),
    ("observations", Json.arr (observations ++ state.report.errors)),
    ("stage", toJson stage), ("reason", toJson failure),
    ("responses", Json.arr responseRows), ("rejectedCertificates", Json.arr rejected),
    ("aboveProductionLimit", Json.arr aboveRows), ("comparisonLimitExceeded", Json.arr overRows),
    ("changes", Json.arr state.changes), ("tableTrials", toJson (trials.map trialJson ++ untried.map untriedJson)),
    ("selectedBodies", Json.arr paths),
    ("nextRound", toJson (next.map Prod.fst))], complete, next, trial.table, n⟩

def run (q : Check.Input) (accept : CheckAccept.AcceptInput) (p : Benitoite.Release.Refinement.Surface.Program)
    (basis : Basis) (rounds : List AnswerRound) : Except String Outcome := do
  let initial ← withAnswers q p basis.proofMultiplier #[]
  let mut state : RoundState := {report := initial, issued := [initial.rows]}
  if initial.integrityError then
    return ← summarize q p accept basis 0 state (some "incomplete initial certificate query collection")
  let mut count := 0
  for round in rounds do
    if count > 0 then
      let result ← summarize q p accept basis count state none
      unless result.next.isSome do
        return ← summarize q p accept basis count state (some "response supplied after the exchange ended")
    match advance q p basis state (count+1) round with
    | .ok (next, failure) =>
      count := count + 1
      state := next
      if failure.isSome then return ← summarize q p accept basis count state failure
    | .error reason => return ← summarize q p accept basis count state (some reason)
  summarize q p accept basis count state none

def writeTable (directory : System.FilePath) (basis : Basis) (result : Outcome) : IO Unit := do
  let ref ← writeArtifact directory "certificates.json" <| Json.mkObj
    [("logicCertificates", toJson result.table)]
  let round := Json.mkObj [("round", toJson result.round), ("certificates", ref)]
  writeIndex directory basis [round]

end Benitoite.Exchange.ProofRecheck
