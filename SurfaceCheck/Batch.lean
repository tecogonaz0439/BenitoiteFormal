import SurfaceCheck.Walk
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.ProofRecheck

/-! 全入力の宣言を一度準備し、定義と実装ごとの検査結果を保持する。
検査は全プログラムの入口と同じ本体の位置・view・証明の上限で行う（設計書 07-04「Tools and locations」）。 -/
namespace SurfaceCheck.Batch
open Lean Benitoite.Release.Refinement Benitoite.Release.Refinement.Surface
open Benitoite.Exchange.CheckInput Benitoite.Release.Refinement.Surface.CheckTables
open Benitoite.Exchange hiding Ty Eff

structure Counts where
  matched : Nat := 0
  tailMatchNormalized : Nat := 0
  outOfScope : Nat := 0
  lazyRestriction : Nat := 0
  mismatched : Nat := 0
  preparationFailure : Nat := 0
  deriving ToJson

structure StandardBodyCounts where
  checked : Nat := 0
  tailNotCompared : Nat := 0
  deriving ToJson

structure Report where
  counts : Counts := {}
  standardBodies : StandardBodyCounts := {}
  inputs : Nat := 0
  excluded : Nat := 0
  fullyCheckedInputs : Nat := 0
  definitions : Nat := 0
  implementations : Nat := 0
  replacements : Nat := 0
  nonUnitReplacements : Nat := 0
  tailMatches : Nat := 0
  outcomes : Array Json := #[]
  inputOutcomes : Array Json := #[]
  preparationErrors : Array Json := #[]
  /-- 準備を通った入力ごとの、標準表にも名前の写しにもない組込みの名前（`Prepared.unknownBuiltins`）。 -/
  unknownBuiltins : Array (String × List String) := #[]
  proofFailed : Bool := false

def bump (c : Counts) (category : String) : Counts :=
  match category with
  | "matched" => { c with matched := c.matched + 1 }
  | "tailMatchNormalized" => { c with tailMatchNormalized := c.tailMatchNormalized + 1 }
  | "outOfScope" => { c with outOfScope := c.outOfScope + 1 }
  | "lazyRestriction" => { c with lazyRestriction := c.lazyRestriction + 1 }
  | _ => { c with mismatched := c.mismatched + 1 }

def tag : Benitoite.Release.Refinement.Surface.Expr → String
  | .builderOp _ _ _ _ => "builderOp"
  | .lazyE _ => "lazyE"
  | .returnE _ _ => "returnE"
  | .resume _ _ => "resume"
  | .constE _ _ => "constE"
  | .lam _ _ _ _ _ => "lam"
  | .methName _ _ _ _ _ _ _ _ _ _ => "methName"
  | .funDicts _ _ _ _ _ _ _ _ _ => "funDicts"
  | .opDicts _ _ _ _ _ _ _ _ => "opDicts"
  | .partialCall _ _ _ _ _ => "partialCall"
  | .matchE _ _ _ => "matchE"
  | .call _ _ _ _ => "call"
  | _ => "other"

def ancestors (w : WalkState) (path : List Nat) : Array Node :=
  w.nodes.filter fun n => n.path.isPrefixOf path

/-- 有限の原子の一覧で正規化した効果の一致。 -/
def effEq (q : Check.Input) (e f : Eff) : Bool :=
  CheckCompare.rawEffEq q.formation.atoms (e.normWith q.formation.atoms) (f.normWith q.formation.atoms)

/-- 有限の原子の一覧で正規化した型の列の一致。 -/
def tysEq (q : Check.Input) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => tyEq q a b && tysEq q as bs
  | _, _ => false

/-- Lazy の内部の関数だけが異なる場合に限る。診断用の再検査が失敗したら除外しない。 -/
def lazyDifference (q : Check.Input) (w : WalkState) (e : Check.Error) : Bool := Id.run do
  if e.reason != "type is not included in the expected type" then return false
  let some n := (ancestors w e.path).back? | return false
  if n.path != e.path then return false
  let .lazyE body := n.expr | return false
  let some (.lazy (.fn names ps r eff)) := n.expected | return false
  let .ok (.fn names' ps' r' eff', _) := Check.checkBlock q [] [] [] none .other [] body
    | return false
  return names == names' && tysEq q ps ps' && tyEq q r r' && !effEq q eff eff'

def category (q : Check.Input) (w : WalkState) (badPrims : List String)
    (result : Check.Result Unit) : String :=
  if w.prims.any badPrims.contains then "outOfScope" else
  match result with
  | .ok _ => if w.changes.isEmpty then "matched" else "tailMatchNormalized"
  | .error e =>
    if lazyDifference q w e then "lazyRestriction" else "mismatched"

private def outcomeJson (group input name kind cat : String) (w : WalkState)
    (result : Check.Result Unit) (check : Json) (badPrims : List String)
    (originalError proof : Option Json) : Json :=
  let error := match result with
    | .ok _ => Json.null
    | .error e => Json.mkObj ([("path",toJson e.path),("reason",toJson e.reason),
        ("ancestors",toJson ((ancestors w e.path).map fun n =>
          Json.mkObj [("path",toJson n.path),("tag",toJson (tag n.expr))]))] ++
        -- 会計の打ち切り（unknown）は拒否と分けて記録し、成功に数えない。
        (if e.kind == .unknown then [("kind",toJson "unknown")] else []))
  Json.mkObj ([("group",toJson group),("input",toJson input),("definition",toJson name),
    ("kind",toJson kind),("category",toJson cat),("error",error),("check",check),
    ("tailMatchPaths",toJson w.changes),("nonUnitReplacements",toJson w.nonUnit),
    ("unconvertiblePrims",toJson (w.prims.filter badPrims.contains).eraseDups),
    ("diagnosis",toJson (if cat != "mismatched" then "classified" else
      "requiresReview"))] ++
    originalError.toList.map ("tailMatchOriginalError", ·) ++ proof.toList.map ("proofExchange", ·))

private def record (q : Check.Input) (r : Report) (group input name kind : String) (w : WalkState)
    (badPrims : List String) (result : Check.Result Unit) (check : Json)
    (originalError proof : Option Json) : Report :=
  let cat := category q w badPrims result
  { r with
    tailMatches := r.tailMatches + w.tailMatches, counts := bump r.counts cat,
    replacements := r.replacements + w.changes.size, nonUnitReplacements := r.nonUnitReplacements + w.nonUnit,
    outcomes := r.outcomes.push (outcomeJson group input name kind cat w result check badPrims originalError proof) }

/-- 標準本体も全件検査し、失敗は利用者の本体と同じ不一致に加える。標準の成功と末尾の照合の対象外件数を別に数える。 -/
private def recordStandard (r : Report) (group input name kind : String) (result : Check.Result Unit)
    (check : Json) : Report :=
  let (cat, counts) := match result with
    | .ok () => ("matched", r.counts)
    | .error _ => ("mismatched", bump r.counts "mismatched")
  { r with
    counts
    standardBodies := ⟨r.standardBodies.checked + 1, r.standardBodies.tailNotCompared + 1⟩
    outcomes := r.outcomes.push ((outcomeJson group input name kind cat {} result check [] none none).setObjVal!
      "standardBody" (toJson true)) }

private structure UserBodies where
  definitions : List String
  implementations : List String

/-- 追加の標準宣言が入る前の入力から、Rust の注釈に対応する定義と実装の鍵を得る。 -/
private def userBodies (input : Benitoite.Exchange.Input) : Except String UserBodies := do
  let mut definitions := []
  for d in input.definitions do
    if let .inScope s _ := d.scope then
      if s.implementation.isNone then
        definitions := (← Benitoite.Exchange.functionKey d.name) :: definitions
  return ⟨definitions.reverse, input.impls.map (·.name)⟩

/-- 型クラスの宣言の型を、実装の対象の型で具体化する。 -/
def substTyAt (q : Check.Input) (depth : Nat) (ts : List Ty) (t : Ty) : Ty :=
  (t.rawBind (typeEnvAt depth ts [])).normWith q.formation.atoms

private structure Normalized where
  materials : Materials
  definitions : List (String × WalkState)
  implementations : List (String × WalkState)

/-- 全プログラムの入口と同じ本体の位置（関数は `[0, i, 1]`、メソッドは `[1, i, 1, j]`）で末尾の照合を補正する。 -/
private def normalizeBodies (p : Prepared) (own : UserBodies) : Normalized := Id.run do
  let q := p.input
  let defs := p.materials.defs.map fun (n,d) =>
    if own.definitions.contains n then
      let (body,w) := (walkBlock q (some d.ret) .tail [0, q.defs.idxOf n, 1] (some d.ret) d.body).run {}
      ((n,{ d with body }), (n,w))
    else ((n,d), (n,{}))
  let impls := p.materials.impls.map fun (n,i) => Id.run do
    if !own.implementations.contains n then return ((n,i), (n,({} : WalkState)))
    let (methods,w) := (i.methods.mapM fun (method,(mi : MethodMaterial)) => do
      let ms : Option MethSig := (q.D.classes i.signature.cls).bind (fun c => c.methods method)
      let result := ms.map fun (m : MethSig) => substTyAt q m.tparams.length [i.signature.target] m.ret
      let body' ← walkBlock q result .tail [1, q.impls.idxOf n, 1, q.methods.idxOf method] result mi.body
      pure (method,{ mi with body := body' })).run {}
    return ((n,{ i with methods }), (n,w))
  return ⟨{ p.materials with defs := defs.map Prod.fst, impls := impls.map Prod.fst },
    defs.map Prod.snd, impls.map Prod.snd⟩

/-- ひとまとまりの材料の全行に、同じ末尾の補正を施す。 -/
def normalize (p : Prepared) : Materials × List (String × WalkState) :=
  let bodies := normalizeBodies p ⟨p.materials.defs.map Prod.fst, p.materials.impls.map Prod.fst⟩
  (bodies.materials, bodies.definitions ++ bodies.implementations)

/-- 必須の判定の拒否を、出現の鍵と理由を持つ型付けの形の誤りとして記録する。 -/
private def coverError (k : Benitoite.Interval.OperationKey) (f : ScopeAccept.CoverFailure) : Check.Error :=
  ⟨[], s!"required check is not covered: {k.surfacePreorder} {(Benitoite.Exchange.encodeCoverFailure f).compress}", .rejected⟩

private inductive Target where
  | definition (name : String)
  | implementation (name : String)

private def Target.name : Target → String
  | .definition n | .implementation n => n

private def Target.kind : Target → String
  | .definition _ => "definition"
  | .implementation _ => "implementation"

private def Target.path (q : Check.Input) : Target → List Nat
  | .definition n => [0, q.defs.idxOf n]
  | .implementation n => [1, q.impls.idxOf n]

private def Target.entry (t : Target) : Json :=
  Json.mkObj [("mode", toJson t.kind), ("target", toJson t.name), ("variant", toJson "normalized")]

private def Target.check (t : Target) (p : Prepared) (m : Materials) (multiplier : Nat)
    (certificates : List LogicCertificateEntry) : Except String ProofRecheck.Verdict := do
  let production := { p.input with D := m.declarations }
  let (q, program) := CertificateScan.comparisonInput production m.program multiplier
  let q := { q with logicCertificates := ProofRecheck.withCertificates production certificates }
  let path := t.path q
  match t with
  | .definition n =>
    let some d := program.defs n | throw s!"missing definition body: {n}"
    let bodyQ := { q with D := q.D.withView (m.functionViews n), proofSteps := q.functionSteps n }
    return do
      (CheckDeclarations.checkDef bodyQ path d).mapError .typing
      (CheckAccept.acceptDef p.accept n d).mapError (fun (key, reason) => .cover key reason)
  | .implementation n =>
    let some i := lookup m.impls n | throw s!"missing implementation body: {n}"
    return do
      (CheckDeclarations.checkImpl q n path i.decl (m.methodViews n)).mapError .typing
      (ScopeAccept.allOk i.methods fun (mn, mi) =>
        CheckAccept.acceptMethod p.accept q n mn i.decl mi.body).mapError (fun (key, reason) => .cover key reason)

private def legacyResult : ProofRecheck.Verdict → Check.Result Unit
  | .ok () => .ok ()
  | .error (.typing e) => .error e
  | .error (.cover k f) => .error (coverError k f)

private def checkJson (t : Target) (p : Prepared) (m : Materials)
    (result : ProofRecheck.Verdict) : Except String Json := do
  let location := fun (path : List Nat) (index : Option Nat) => Json.mkObj [
    ("source", Json.null), ("start", Json.null), ("end", Json.null),
    ("path", toJson path), ("index", toJson index)]
  let fields := fun (status phase : String) (code where_ reason : Json) => Json.mkObj [
    ("status", toJson status), ("phase", toJson phase), ("code", code),
    ("location", where_), ("reason", reason)]
  match result with
  | .ok () => return fields "accepted" "requiredCheck" Json.null Json.null Json.null
  | .error (.typing e) =>
    return fields (if e.kind == .unknown then "unknown" else "rejected") "typing"
      Json.null (location e.path none) (toJson e.reason)
  | .error (.cover key failure) =>
    let path ← match t with
      | .definition _ => pure (t.path p.input ++ [1])
      | .implementation n => do
        let some i := lookup m.impls n | throw s!"missing implementation body: {n}"
        let [(method, _)] := i.methods.filter (fun (method, _) => p.accept.methodKey n method == key.definition)
          | throw s!"required check key does not identify one method: {n}/{key.definition}"
        pure (t.path p.input ++ [1, p.input.methods.idxOf method])
    return fields "rejected" "requiredCheck" (toJson "E0519")
      (location path (some key.surfacePreorder)) (encodeCoverFailure failure)

private def recordBody (r : Report) (input : Benitoite.Exchange.Input) (p : Prepared)
    (bodies : Normalized) (bad : List String) (own : UserBodies) (target : Target)
    (result : ProofRecheck.Verdict) (proof : Option Json) : Except String Report := do
  let n := target.name
  let kind := target.kind
  let check ← checkJson target p bodies.materials result
  let legacy := legacyResult result
  let (user, walks) := match target with
    | .definition _ => (own.definitions.contains n, bodies.definitions)
    | .implementation _ => (own.implementations.contains n, bodies.implementations)
  unless user do
    return recordStandard r input.group input.name n kind legacy check
  let some w := lookup walks n | throw s!"missing normalization walk for {kind}: {n}"
  let originalError ← match target with
    | .definition n =>
      if w.changes.isEmpty then pure none else do
        let some d := lookup p.materials.defs n | throw s!"missing original definition body: {n}"
        let q := {p.input with
          D := p.input.D.withView (bodies.materials.functionViews n),
          proofSteps := p.input.functionSteps n}
        pure (some (match CheckDeclarations.checkDef q (target.path p.input) d with
          | .error e => Json.mkObj [("path",toJson e.path),("reason",toJson e.reason)]
          | .ok () => Json.null))
    | .implementation _ => pure none
  let q := match target with
    | .definition _ => { p.input with D := bodies.materials.declarations.withView (bodies.materials.functionViews n) }
    | .implementation _ => { p.input with D := bodies.materials.declarations }
  return record q r input.group input.name n kind w bad legacy check originalError proof

private def recordOutside (r : Report) (input : Benitoite.Exchange.Input) (p : Prepared) : Report := Id.run do
  let mut r := r
  for (n,reasons) in p.outside do
    r := { r with counts := bump r.counts "outOfScope", outcomes := r.outcomes.push (Json.mkObj [("group",toJson input.group),("input",toJson input.name),("definition",toJson n),
        ("kind",toJson "unconverted"),("category",toJson "unconverted"),("check",Json.null),
        ("unconvertiblePrims",toJson ([] : List String)),("reasons",toJson reasons)]) }
  return r

open ProofQueries ProofAnswerData CertificateScan in
private structure ExchangeState where
  report : ProofQueries.Report
  active : Array Answer := #[]
  responses : Array (Nat × Answer) := #[]
  changes : Array Json := #[]
  issued : List (Array Entry) := []
  round : Nat := 0
  /-- 比較用の上限による打ち切りのうち、任意の義務に当たらないもの。失敗に数えるかは採った候補で決める。 -/
  blockingStops : Array (Nat × Answer) := #[]

open ProofQueries ProofAnswerData CertificateScan in
private def sameOccurrence (a b : Entry) : Bool := a.sameKey b && a.sameContext b

open ProofQueries ProofAnswerData CertificateScan in
private def replaySource (q : Check.Input) (answers : Array Answer) (candidate : Candidate) : Source :=
  { logic := q.logicCertificates, answer := fun key premises goal =>
    match answers.find? (fun a => a.entry.candidate == candidate && a.entry.key == key &&
        a.entry.original.any (fun x => x.premises == premises && x.goal == goal)) with
    | none => (none, false)
    | some a => match a.certified with
      | .ok (some entry) => (some ⟨entry.certificate, entry.actions⟩, false)
      | .ok none | .error _ => (none, true) }

open ProofQueries ProofAnswerData CertificateScan in
private def scan (q : Check.Input) (m : Materials) (mult : Nat) (target : Option Target)
    (source : Candidate → Source) : Except String (ScanResult × ProofQueries.Report) := do
  -- 名前表と位置は全体のまま保つ。選択外の本体は走査せず、その lookup の報告だけを取り除く。
  let full := m.program
  let (program, selected) := match target with
    | none => (full, (fun (_ : List Nat) => true))
    | some t =>
      let program := match t with
        | .definition n => {full with
            defs := fun name => if n == name then full.defs name else none,
            impls := fun _ => none}
        | .implementation n => {full with
            defs := fun _ => none,
            impls := fun name => if n == name then full.impls name else none}
      (program, (t.path q).isPrefixOf)
  let found ← (collectWith q program mult source).mapError fun e => s!"{e.path}: {e.reason}"
  let mut formationErrors := []
  for error in found.formationErrors do
    if selected error.path then
      formationErrors := error :: formationErrors
    else
      let omitted ← match error.path with
        | [0, i] => do
          let some name := q.defs[i]? | throw s!"invalid omitted definition position: {i}"
          pure s!"missing definition in prepared program: {name}"
        | [1, i] => do
          let some name := q.impls[i]? | throw s!"invalid omitted implementation position: {i}"
          pure s!"missing implementation in prepared program: {name}"
        | _ => throw s!"unexpected error outside the selected target at {error.path}: {error.reason}"
      unless error.kind == .rejected && error.reason == omitted do
        throw s!"unexpected error outside the selected target at {error.path}: {error.reason}"
  let found := {found with formationErrors := formationErrors.reverse}
  return (found, ← ProofQueries.report found mult)

open ProofQueries ProofAnswerData CertificateScan in
private def scanAnswers (q : Check.Input) (m : Materials) (mult : Nat) (target : Option Target)
    (answers : Array Answer) : Except String ProofQueries.Report :=
  Prod.snd <$> scan q m mult target (replaySource q answers)

open ProofQueries ProofAnswerData CertificateScan in
private def occurrenceFields (entry : Entry) : List (String × Json) :=
  [("path", toJson entry.key.path), ("index", toJson entry.key.index),
    ("candidate", candidateJson entry.candidate)]

open ProofQueries ProofAnswerData CertificateScan in
private def removeResolved (report : ProofQueries.Report) (answers : Array Answer) : ProofQueries.Report :=
  {report with rows := report.rows.filter fun row => !answers.any (fun a => sameOccurrence row a.entry)}

open ProofQueries ProofAnswerData CertificateScan in
private def changedContexts (before after : ProofQueries.Report) (resolved : Array Answer) :
    Except String (Array Entry × Array Json) := do
  let mut pending := #[]
  for old in before.seen do
    if let some new := after.seen.find? old.sameKey then
      if !old.sameContext new then pending := pending.push (old, new)
  let mut explained : Array Entry := #[]
  let mut events := #[]
  for _ in pending do
    let mut rest := #[]
    for (old, new) in pending do
      let earlier := fun (entry : Entry) =>
        entry.candidate == old.candidate && old.dependencies.contains entry.key
      if resolved.any (fun a => earlier a.entry) || explained.any earlier then
        explained := explained.push old
        events := events.push (Json.mkObj (occurrenceFields old ++ [
          ("before", old.query), ("after", new.query), ("dependsOn", toJson (old.dependencies.map fun k =>
            Json.mkObj [("path", toJson k.path), ("index", toJson k.index)]))]))
      else rest := rest.push (old, new)
    pending := rest
  if let some (old, _) := pending[0]? then
    throw s!"certificate query changed without a resolved predecessor at {repr old.key}"
  return (explained, events)

open ProofQueries ProofAnswerData CertificateScan in
private def refresh (observe : Array Answer → Except String ProofQueries.Report)
    (before : ProofQueries.Report) (resolved : Array Answer) (fuel : Nat) (active : Array Answer) :
    Except String (ProofQueries.Report × Array Answer × Array Json) := do
  match fuel with
  | 0 => throw "certificate query recalculation did not stabilize"
  | fuel + 1 =>
    let after ← observe active
    let (changed, events) ← changedContexts before after resolved
    let remaining := active.filter (fun a => !changed.any (sameOccurrence a.entry))
    if remaining.size == active.size then return (removeResolved after remaining, remaining, events)
    let (report, valid, later) ← refresh observe before resolved fuel remaining
    return (report, valid, (events ++ later).toList.eraseDups.toArray)

open ProofQueries ProofAnswerData CertificateScan in
private def responseRow (round : Nat) (answer : Answer) (status : String) (reason : Option String) : Json :=
  Json.mkObj (occurrenceFields answer.entry ++ [
    ("query",answer.entry.query), ("round",toJson round), ("status",toJson status),
    ("reason",toJson reason), ("usedOperations",toJson answer.used)])

open ProofQueries ProofAnswerData CertificateScan in
private def rejectReason (answer : Answer) : Option String :=
  match answer.certified with
  | .error why => some why
  | .ok _ => none

open ProofQueries ProofAnswerData CertificateScan in
private def advance (basis : Basis) (observe : Array Answer → Except String ProofQueries.Report)
    (state : ExchangeState) (round : AnswerRound) : Except String ExchangeState := do
  let n := state.round + 1
  unless round.queries == roundDocument basis n state.report do
    throw s!"round {n}: recorded queries differ from the recalculated query document"
  let verified ← ProofAnswerData.decode basis n round.queryDigest state.report round.responses
  let active := state.active.filter (fun crossed => !verified.any (fun a => sameOccurrence a.entry crossed.entry))
    ++ verified
  let blockingStops := state.blockingStops ++
    (verified.filter fun a => comparisonExceeded a && !optionalComparisonStop state.report a).map (n, ·)
  let (report, active, events) ← refresh observe state.report verified (active.size + 1) active
  return {
    report, active, responses := state.responses ++ verified.map (n, ·), blockingStops,
    changes := state.changes ++ events, issued := state.issued ++ [state.report.rows], round := n }

private def adoptObservation (answers : Array Json) (observation : Json) : Json :=
  match observation.getObjValAs? String "status", observation.getObjVal? "query" with
  | .ok "undetermined", .ok query =>
    let fields := ["path", "index", "candidate", "premises", "goal", "sorts", "productionLimit", "comparisonLimit"]
    let same := fun other => fields.all fun name =>
      match query.getObjVal? name, other.getObjVal? name with
      | .ok a, .ok b => a == b
      | _, _ => false
    match answers.find? (fun row => match row.getObjVal? "query" with
        | .ok other => same other
        | .error _ => false) with
    | none => observation
    | some found =>
      match found.getObjVal? "status", found.getObjVal? "reason" with
      | .ok status, .ok reason => (observation.setObjVal! "status" status).setObjVal! "reason" reason
      | _, _ => observation
  | _, _ => observation

open ProofQueries ProofAnswerData CertificateScan in
private structure TableTrial where
  candidate : Candidate
  rows : List (Answer × LogicCertificateEntry)
  verdict : ProofRecheck.Verdict
  seen : Array Entry

open ProofQueries ProofAnswerData CertificateScan in
/-- 固定の証明書を保ち、応答の証明書は照会を確認できた候補だけに渡す。同鍵に異なる文脈があれば応答先を共有しない。 -/
private def trialSource (q : Check.Input) (trial : TableTrial) (candidate : Candidate) : Source :=
  { logic := q.logicCertificates, speculate := false, answer := fun key premises goal =>
    if (q.logicCertificates key.path key.index).isSome then (none, false)
    else match trial.rows.find? (fun (answer, _) => answer.entry.key == key) with
    | none => (none, false)
    | some (answer, entry) =>
      if (candidate == answer.entry.candidate ||
          !trial.seen.any (fun e => e.key == key && !e.sameContext answer.entry)) &&
          trial.seen.any (fun e => e.candidate == candidate && e.key == key &&
            e.sameContext answer.entry &&
            e.original.any (fun query => query.premises == premises && query.goal == goal)) then
        (some ⟨entry.certificate, entry.actions⟩, false)
      else (none, false) }

open ProofQueries ProofAnswerData CertificateScan in
/-- 候補を優先度の順に検査し、最初に受理した候補で止める。検査しなかった候補は候補と表の件数を返す。
採る候補は全件を検査した場合と同じであり、表の形の検査は全候補で行う。 -/
private def tables (check : List LogicCertificateEntry → Except String ProofRecheck.Verdict)
    (state : ExchangeState) : Except String (List TableTrial × List (Candidate × Nat)) := do
  let mut common : List (Answer × LogicCertificateEntry) := []
  let mut variants := []
  for answer in state.active do
    if state.report.seen.any (sameOccurrence answer.entry) then
      if let .ok (some cert) := answer.certified then
        if state.report.seen.any (fun entry => entry.key == answer.entry.key && !entry.sameContext answer.entry) then
          variants := (answer, cert) :: variants
        else if !common.any (fun (a, _) => a.entry.key == answer.entry.key) then
          common := (answer, cert) :: common
  let ordered := common.reverse
  let shared := ordered.map Prod.snd
  LogicCertificateEntry.validate shared
  let mut sharedVerdict : Option ProofRecheck.Verdict := none
  let mut tried : List TableTrial := []
  let mut untried : List (Candidate × Nat) := []
  let mut accepted := false
  for candidate in CertificateScan.candidates do
    let selected := variants.filter (fun (a, _) => a.entry.candidate == candidate)
    let rows := if selected.isEmpty then ordered else ordered ++ selected.reverse
    let certs := rows.map Prod.snd
    unless selected.isEmpty do LogicCertificateEntry.validate certs
    if accepted then
      untried := untried ++ [(candidate, rows.length)]
    else
      let verdict ← match selected.isEmpty, sharedVerdict with
        | true, some verdict => pure verdict
        | true, none => check shared
        | false, _ => check certs
      if selected.isEmpty then sharedVerdict := some verdict
      accepted := verdict.isOk
      tried := tried ++ [⟨candidate, rows, verdict, state.report.seen⟩]
  return (tried, untried)

open ProofQueries ProofAnswerData CertificateScan in
/-- 採った候補の表で走査し直し、検査が読んだ供給の証明書を集める。証明書を外した再検査は行わない。 -/
private def selectUses (q : Check.Input) (m : Materials) (t : Target) (mult : Nat)
    (trial : TableTrial) : Except String (List Entry × Array Json) := do
  let (observed, report) ← scan q m mult (some t) (trialSource q trial)
  unless !report.integrityError && observed.formationErrors.isEmpty do
    throw s!"accepted batch target has incomplete replay at {t.path q}"
  let mut used := []
  let mut bodies := #[]
  for path in (observed.bodies.map (·.path)).eraseDups do
    let some body := observed.bodies.find? (fun body => body.path == path &&
        match body.outcome with
        | .ok draft => draft.progress == .checked && draft.inconsistentQueries.isEmpty
        | .error _ => false)
      | throw s!"no checked candidate for accepted batch target at {path}"
    let .ok draft := body.outcome | throw s!"missing checked draft at {path}"
    bodies := bodies.push (Json.mkObj [("path", toJson path),
      ("candidate", candidateJson body.candidate), ("priority", toJson body.priority)])
    for obs in draft.observations do
      let key := obs.query.key
      if let .supplied := obs.evidence then
        if (q.logicCertificates key.path key.index).isNone then
          let some actual := report.seen.find? (fun e => e.key == key && e.candidate == body.candidate)
            | throw s!"selected query has no recalculated context at {repr key}"
          let some (answer, _) := trial.rows.find? (fun (a, _) => a.entry.key == key)
            | throw s!"used certificate has no verified response at {repr key}"
          unless actual.sameContext answer.entry do
            throw s!"used certificate context differs at {repr key}"
          used := answer.entry :: used
  return (used, bodies)

open ProofQueries ProofAnswerData CertificateScan in
private structure ExchangeResult where
  verdict : ProofRecheck.Verdict
  exchange : Json
  table : List LogicCertificateEntry
  next : Option ProofQueries.Report
  round : Nat
  failed : Bool

open ProofQueries ProofAnswerData CertificateScan in
private def finishExchange (q : Check.Input) (m : Materials) (t : Target) (basis : Basis)
    (check : List LogicCertificateEntry → Except String ProofRecheck.Verdict)
    (state : ExchangeState) (borrowed : Array Answer) : Except String ExchangeResult := do
  let (trials, untried) ← tables check state
  let first :: _ := trials | throw "no certificate table candidates"
  let trial := match trials.find? (·.verdict.isOk) with
    | some trial => trial
    | none => match trials.find? (·.verdict matches .error (.cover _ _)) with
      | some trial => trial
      | none => first
  let selection := if trial.verdict.isOk then selectUses q m t basis.proofMultiplier trial
    else .ok ([], #[])
  let (used, selected) := match selection with
    | .ok value => value
    | .error _ => ([], #[])
  let accepted := trial.verdict.isOk && selection.isOk
  let respond := fun (round : Nat) (a : Answer) (reused : Bool) =>
    match a.certified with
    | .error reason => responseRow round a "rejectedCertificate" (some reason)
    | .ok none => responseRow round a a.status a.reason
    | .ok (some _) =>
      if used.any (sameOccurrence a.entry) then
        responseRow round a "used" (if reused then some "reused original certificate" else none)
      else if accepted && !trial.rows.any (fun (answer, _) => sameOccurrence a.entry answer.entry) then
        responseRow round a "unused" (some "answer did not enter the selected certificate table")
      else responseRow round a "undetermined" (some "use could not be attributed to this answer")
  -- 回 0 はバッチで応答する前に、未変換の応答から検証して再利用した行である。
  let responses := borrowed.map (fun a => respond 0 a true) ++
    state.responses.map (fun (n, a) => respond n a false)
  let adopted := state.report.observations.map (adoptObservation responses)
  let rejected := responses.filter (fun row => row.getObjValAs? String "status" matches .ok "rejectedCertificate")
  let mut above := #[]
  let mut over := #[]
  for (n, a) in borrowed.map (0, ·) ++ state.responses do
    let budget ← a.entry.query.getObjValAs? Nat "productionLimit"
    if a.used.any (· > budget) then
      above := above.push (responseRow n a a.status (some "used operations exceed the production limit"))
    if comparisonExceeded a then
      over := over.push (responseRow n a a.status (match rejectReason a with | some reason => some reason | none => a.reason))
  let repeated := state.issued.any fun rows =>
    rows.size == state.report.rows.size && rows.all (fun entry => state.report.rows.any (sameOccurrence entry))
  -- 別候補の正規の打ち切りは採った表の判定を変えない（設計書 07-04「Properties proved」）。
  let blocking := state.blockingStops.any fun (_, a) =>
    !(trial.verdict.isOk && a.entry.candidate != trial.candidate && validComparisonStop a)
  let failure := if blocking then some "comparisonStepsExhausted"
    else if !rejected.isEmpty then some "rejectedCertificates"
    else if state.report.integrityError then some "incomplete certificate query recalculation"
    else match selection, trial.verdict with
      | .error why, _ => some why
      | .ok _, .ok () => none
      | .ok _, .error (.cover key reason) => some s!"required check failed at {repr key}: {repr reason}"
      | .ok _, .error (.typing _) =>
        if state.report.rows.isEmpty then some "no progress: no new or changed pending query"
        else if repeated then some "repeated certificate query state"
        else if state.round ≥ ProofAnswerData.maxRounds then some "proof response round limit exceeded"
        else none
  let next := if !accepted && failure.isNone then some state.report else none
  let stage := if failure.isSome then "failed" else if next.isSome then "collected" else "rechecked"
  let exchange := Json.mkObj [("basis", toJson basis), ("round", toJson state.round),
    ("observations", Json.arr (adopted ++ state.report.errors)),
    ("stage", toJson stage), ("reason", toJson failure), ("responses", Json.arr responses),
    ("rejectedCertificates", Json.arr rejected), ("aboveProductionLimit", Json.arr above),
    ("comparisonLimitExceeded", Json.arr over), ("changes", Json.arr state.changes),
    ("tableTrials", toJson ((trials.map fun trial => Json.mkObj [
      ("candidate", candidateJson trial.candidate), ("certificates", toJson trial.rows.length),
      ("accepted", toJson trial.verdict.isOk), ("tried", toJson true)]) ++
      untried.map fun (candidate, count) => Json.mkObj [
        ("candidate", candidateJson candidate), ("certificates", toJson count),
        ("accepted", Json.null), ("tried", toJson false)])),
    ("selectedBodies", Json.arr selected), ("nextRound", toJson (next.map fun _ => state.round + 1))]
  return ⟨trial.verdict, exchange, trial.rows.map Prod.snd, next, state.round, failure.isSome⟩

def readJson (file : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

private structure QueryOptions where
  queryDir : System.FilePath
  multiplier : Nat
  answerFiles : Option (System.FilePath × System.FilePath) := none

private def positiveLimit (name value : String) : IO Nat := do
  let some n := value.toNat? | throw (IO.userError s!"invalid {name}")
  unless 0 < n && n ≤ 18446744073709551615 do
    throw (IO.userError s!"{name} must be in 1..u64::MAX")
  return n

private def parseOptions (args : List String) : IO (Option Nat × Option QueryOptions) := do
  let (rest, steps) ← match args.reverse with
    | value :: "--proof-steps" :: reversed => do
      if reversed.contains "--proof-steps" then
        throw (IO.userError "--proof-steps may only be used once")
      pure (reversed.reverse, some (← positiveLimit "proof steps" value))
    | _ => pure (args, none)
  let query ← match rest with
    | [] => pure none
    | ["--write-queries", queryDir, "--proof-multiplier", multiplier] =>
      pure (some {queryDir, multiplier := ← positiveLimit "proof multiplier" multiplier})
    | ["--read-answers", answer, "--write-queries", queryDir, "--write-certificates", certs,
        "--proof-multiplier", multiplier] =>
      pure (some {
        queryDir, multiplier := ← positiveLimit "proof multiplier" multiplier,
        answerFiles := some (answer, certs)})
    | _ => throw (IO.userError "unexpected or incomplete surfaceCheckAll arguments")
  return (steps, query)

private structure ExchangeIO where
  options : QueryOptions
  remaining : IO.Ref (List Json)
  queryRuns : IO.Ref (Array Json)
  certificateRuns : IO.Ref (Array Json)
  corpusSha256 : String
  builtinsSha256 : String
  stdlibSha256 : String
  budget : ProofQueries.Budget

private def ExchangeIO.basis (io : ExchangeIO) (group input : String) (target : Option Target) : ProofQueries.Basis := {
  key := Json.mkObj [("group", toJson group), ("input", toJson input),
    ("kind", toJson "program"), ("name", Json.null)]
  entry := match target with
    | some t => t.entry
    | none => Json.mkObj [("mode", toJson "program"), ("target", Json.null), ("variant", toJson "original")]
  corpusSha256 := io.corpusSha256, builtinsSha256 := io.builtinsSha256, stdlibSha256 := io.stdlibSha256
  proofSteps := io.budget, proofMultiplier := io.options.multiplier }

private def newExchangeIO (options : QueryOptions) (steps : Option Nat) (corpus builtins stdlib : String) :
    IO ExchangeIO := do
  let basis ← match options.answerFiles with
    | none => pure []
    | some (index, _) => do
      let doc ← readJson index.toString
      unless (← IO.ofExcept (doc.getObjValAs? Nat "version")) == 1 do
        throw (IO.userError "invalid answer index version")
      let runs ← IO.ofExcept (doc.getObjValAs? (List Json) "runs")
      let basis ← IO.ofExcept (runs.mapM fun run => run.getObjVal? "basis")
      unless basis.eraseDups.length == basis.length do
        throw (IO.userError "duplicate answer run basis")
      pure basis
  return {
    options, remaining := ← IO.mkRef basis, queryRuns := ← IO.mkRef #[],
    certificateRuns := ← IO.mkRef #[], corpusSha256 := ← ProofQueries.digest corpus,
    builtinsSha256 := ← ProofQueries.digest builtins, stdlibSha256 := ← ProofQueries.digest stdlib,
    budget := match steps with
      | some value => ⟨value, "--proof-steps"⟩
      | none => ⟨defaultProofSteps, "leanDefault"⟩}

private def ExchangeIO.read (io : ExchangeIO) (basis : ProofQueries.Basis) : IO (List ProofAnswerData.AnswerRound) := do
  match io.options.answerFiles with
  | none => return []
  | some (index, _) =>
    let remaining ← io.remaining.get
    if !remaining.contains (toJson basis) then return []
    let rounds ← ProofAnswerData.read basis index
    io.remaining.set (remaining.erase (toJson basis))
    return rounds

private def indexRun (basis : ProofQueries.Basis) (rounds : List Json) : Json :=
  Json.mkObj [("basis", toJson basis), ("rounds", toJson rounds)]

private def ExchangeIO.write (io : ExchangeIO) (basis : ProofQueries.Basis) (result : ExchangeResult) :
    IO Unit := do
  let queries ← io.queryRuns.get
  let rounds ← match result.next with
    | none => pure []
    | some report => do
      let round := result.round + 1
      let ref ← ProofQueries.writeArtifact io.options.queryDir s!"queries-{queries.size}.json"
        (ProofQueries.roundDocument basis round report)
      pure [Json.mkObj [("round", toJson round), ("queries", ref)]]
  io.queryRuns.set (queries.push (indexRun basis rounds))
  if let some (_, dir) := io.options.answerFiles then
    let tables ← io.certificateRuns.get
    let ref ← ProofQueries.writeArtifact dir s!"certificates-{tables.size}.json"
      (Json.mkObj [("logicCertificates", toJson result.table)])
    io.certificateRuns.set (tables.push (indexRun basis [
      Json.mkObj [("round", toJson result.round), ("certificates", ref)]]))

private def writeIndex (dir : System.FilePath) (runs : Array Json) : IO Unit := do
  let index := Json.mkObj [("version", toJson (1 : Nat)), ("runs", Json.arr runs)]
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "index.json") (index.pretty ++ "\n")

open ProofQueries ProofAnswerData CertificateScan in
private def originalAnswers (io : ExchangeIO) (p : Prepared) (group input : String) :
    IO (Array Answer) := do
  let basis := io.basis group input none
  let rounds ← io.read basis
  if rounds.isEmpty then return #[]
  IO.ofExcept do
    -- 収集を再現して応答の束だけを検証する。全プログラムの判定は surfaceCheck が行う。
    let observe := scanAnswers p.input p.materials basis.proofMultiplier none
    let mut state : ExchangeState := {report := ← observe #[]}
    for round in rounds do
      if state.report.integrityError then throw "invalid original certificate query collection"
      state ← advance basis observe state round
    for (round, answer) in state.responses do
      -- 証明書を伴わない打ち切りは借りないので断らない。採否は未変換の入口（surfaceCheck）が決める。
      if (answer.certified matches .error _) && state.blockingStops.any (fun (n, stopped) =>
          round == n && sameOccurrence answer.entry stopped.entry) then
        throw s!"original comparisonStepsExhausted in round {round} at {repr answer.entry.key}"
      if let some reason := rejectReason answer then
        throw s!"original rejected certificate in round {round} at {repr answer.entry.key}: {reason}"
    return state.active.filter (fun answer => state.report.seen.any (sameOccurrence answer.entry))

open ProofQueries ProofAnswerData CertificateScan in
private def borrowAnswers (report : ProofQueries.Report) (original : Array Answer) : Array Answer := Id.run do
  let mut borrowed := #[]
  for row in report.rows do
    let compatible := fun (answer : Answer) =>
      sameOccurrence row answer.entry &&
      (match row.original, answer.entry.original with
       | some a, some b => a.premises == b.premises && a.goal == b.goal && a.sorts == b.sorts
       | _, _ => false) &&
      (answer.certified matches .ok (some _))
    if let some answer := original.find? compatible then
      borrowed := borrowed.push {answer with entry := row}
  return borrowed

open ProofQueries ProofAnswerData CertificateScan in
private def checkExchange (io : ExchangeIO) (p : Prepared) (m : Materials) (group input : String)
    (target : Target) (original : Array Answer) : IO ExchangeResult := do
  let q := {p.input with D := m.declarations}
  let basis := io.basis group input (some target)
  let observe := scanAnswers q m basis.proofMultiplier (some target)
  let check := target.check p m basis.proofMultiplier
  let rounds ← io.read basis
  let result ← IO.ofExcept do
    let initial ← observe #[]
    let borrowed := borrowAnswers initial original
    let (report, active, changes) ←
      if borrowed.isEmpty then pure (initial, #[], #[])
      else refresh observe initial borrowed (borrowed.size + 1) borrowed
    let mut state : ExchangeState := {report, active, changes}
    for round in rounds do
      let before ← finishExchange q m target basis check state borrowed
      unless before.next.isSome do throw s!"response supplied after the exchange ended at {target.name}"
      state ← advance basis observe state round
    finishExchange q m target basis check state borrowed
  let result := if io.options.answerFiles.isNone && !result.failed then
    {result with exchange := result.exchange.setObjVal! "stage" (toJson "collected")}
    else result
  io.write basis result
  return result

private def inputOutcome (group input status : String) (reasons : List String) : Json :=
  Json.mkObj [("group",toJson group),("input",toJson input),("status",toJson status),("reasons",toJson reasons)]

private def checkInput (r : Report) (input : Benitoite.Exchange.Input)
    (b : Benitoite.Exchange.BuiltinInput) (p : Prepared) (own : UserBodies)
    (io : Option ExchangeIO) : IO Report := do
  let before := r.counts
  let bodies := normalizeBodies p own
  let m := bodies.materials
  let bad := (b.prims.filter fun x => !x.unconvertibleTypes.isEmpty).map (·.name)
  let targets := m.defs.map (fun (n, _) => Target.definition n) ++
    m.impls.map (fun (n, _) => Target.implementation n)
  let original ← match io with
    | none => pure #[]
    | some io => originalAnswers io p input.group input.name
  let mut r := { r with
    inputs := r.inputs + 1,
    definitions := r.definitions + own.definitions.length, implementations := r.implementations + own.implementations.length }
  let mut proofFailed := false
  for target in targets do
    let user := match target with
      | .definition n => own.definitions.contains n
      | .implementation n => own.implementations.contains n
    let (result, exchange, failed) ← match io, user with
      | some io, true => do
        try
          let result ← checkExchange io p m input.group input.name target original
          pure (result.verdict, some result.exchange, result.failed)
        catch e =>
          let result ← IO.ofExcept (target.check p m io.options.multiplier [])
          let basis := io.basis input.group input.name (some target)
          let failed := Json.mkObj [("basis",toJson basis),("round",toJson (0 : Nat)),
            ("observations",Json.arr #[]),("stage",toJson "failed"),("reason",toJson e.toString)]
          pure (result, some failed, true)
      | _, _ => do
        let result ← IO.ofExcept (target.check p m 1 [])
        pure (result, none, !result.isOk)
    r ← IO.ofExcept (recordBody r input p bodies bad own target result exchange)
    proofFailed := proofFailed || failed
  r := recordOutside r input p
  let allChecked := r.counts.outOfScope == before.outOfScope && r.counts.lazyRestriction == before.lazyRestriction &&
    r.counts.mismatched == before.mismatched && !proofFailed
  return { r with
    proofFailed := r.proofFailed || proofFailed
    fullyCheckedInputs := r.fullyCheckedInputs + if allChecked then 1 else 0 }

/-- 呼び出し元は `V19.readHeader` で版を照合した三文書から行を得る（設計書 07-04「Exchange format versions」）。 -/
private def runV19 (doc : V19.StandardDocument)
    (rows : List (Benitoite.Exchange.Input × V19.BuiltinInput × V19.StdlibInput))
    (steps : Option Nat) (io : Option ExchangeIO) : IO Report := do
  let mut r : Report := {}
  let mut eligible := 0
  for (input, b, s) in rows do
    if input.excluded.isEmpty then
      eligible := eligible + 1
      try
        let (normalized, b, p, own) ← IO.ofExcept do
          if io.isSome && !input.logicCertificates.isEmpty then
            throw "proof exchange requires an empty certificate table in the original corpus"
          let normalized ← normalizeV19 doc.catalog input s
          let own ← userBodies normalized
          let (normalized, b, s) ← doc.materialize b s normalized
          let p ← match steps with
            | none => prepareCanonical normalized b s doc.operators
            | some n => prepareWithProofSteps normalized b s doc.operators n
          if !p.constructors || !p.records || !p.implNames then throw "invalid declaration tables"
          if p.materials.effects.any (fun (n, _) => (p.input.B.effects n).isSome) then
            throw "effect name overlaps a builtin effect"
          for (n, reasons) in p.outside do
            if reasons.isEmpty || reasons.any (·.trimAscii.isEmpty) then
              throw s!"unconverted definition lacks a reason: {n}"
          for n in own.definitions do
            unless p.input.defs.contains n && (lookup p.materials.defs n).isSome do
              throw s!"source definition body is missing from the prepared program: {n}"
          for n in own.implementations do
            unless p.input.impls.contains n && (lookup p.materials.impls n).isSome do
              throw s!"source implementation body is missing from the prepared program: {n}"
          return (normalized, b, p, own)
        let checked ← checkInput r normalized b p own io
        r := {checked with inputOutcomes := checked.inputOutcomes.push (inputOutcome input.group input.name "checked" [])}
        if !p.unknownBuiltins.isEmpty then
          r := { r with unknownBuiltins := r.unknownBuiltins.push (input.name, p.unknownBuiltins) }
      catch e =>
        r := { r with
          counts.preparationFailure := r.counts.preparationFailure + 1
          inputOutcomes := r.inputOutcomes.push (inputOutcome input.group input.name "preparationFailed" [e.toString])
          preparationErrors := r.preparationErrors.push (Json.mkObj [
            ("group", toJson input.group), ("input", toJson input.name), ("reason", toJson e.toString)]) }
      if eligible % 100 == 0 then
        IO.println s!"surfaceCheckAll: inputs={eligible} mismatches={r.counts.mismatched}"
    else
      r := { r with
        excluded := r.excluded + 1,
        inputOutcomes := r.inputOutcomes.push (inputOutcome input.group input.name "excluded" input.excluded) }
  return r

def run (args : List String) : IO UInt32 := do
  let corpusFile :: builtinFile :: stdlibFile :: reportFile :: rest := args
    | throw (IO.userError ("usage: surfaceCheckAll corpus.json builtins.json stdlib-decls.json report.json" ++
      " [[--read-answers ANSWER_INDEX] --write-queries QUERIES [--write-certificates CERTIFICATES]" ++
      " --proof-multiplier POSITIVE] [--proof-steps POSITIVE]"))
  let (steps, query) ← parseOptions rest
  let start ← IO.monoNanosNow
  let corpusText ← IO.FS.readFile corpusFile
  let raw ← IO.ofExcept (Json.parse corpusText)
  let inputs ← IO.ofExcept (raw.getObjValAs? (Array Json) "inputs")
  let keys ← IO.ofExcept (inputs.mapM fun input => do
    return ((← input.getObjValAs? String "group"), (← input.getObjValAs? String "name")))
  -- 三文書の読取りは元の列を検査する。拒否時の報告も、判明している各鍵を一回ずつ挙げる。
  let keys := keys.toList.eraseDups.toArray
  let inputKeys := keys.map fun (group, input) =>
    Json.mkObj [("group",toJson group),("input",toJson input)]
  let effective := match steps with | some limit => limit | none => defaultProofSteps
  let writeReport := fun (output : Json) =>
    IO.FS.writeFile reportFile (output.pretty ++ "\n")
  let prepared : Except String (V19.StandardDocument ×
      List (Benitoite.Exchange.Input × V19.BuiltinInput × V19.StdlibInput) × List Nat × Option ExchangeIO) ← try
    let builtinsText ← IO.FS.readFile builtinFile
    let stdlibText ← IO.FS.readFile stdlibFile
    let rawB ← IO.ofExcept (Json.parse builtinsText)
    let rawS ← IO.ofExcept (Json.parse stdlibText)
    let doc ← V19.loadStandardDocument
    let (corpus, rows) ← IO.ofExcept (doc.readInputs raw rawB rawS)
    let some annotations := corpus.annotations | throw (IO.userError "missing exchange field: annotations")
    let expectedTail ← IO.ofExcept (annotations.getObjValAs? (List Nat) "tailMatch")
    let io ← query.mapM fun options => newExchangeIO options steps corpusText builtinsText stdlibText
    pure (.ok (doc, rows, expectedTail, io))
  catch e => pure (.error e.toString)
  let .ok (doc, rows, expectedTail, io) := prepared | do
    let .error reason := prepared | throw (IO.userError "missing preparation result")
    writeReport <| Json.mkObj [("version",toJson (2 : Nat)),("effectiveDefaultProofSteps",toJson effective),
      ("inputKeys",toJson inputKeys),("inputOutcomes",toJson (keys.map fun (group, input) =>
        inputOutcome group input "notReached" [reason])),
      ("counts",toJson ({preparationFailure := 1} : Counts)),("preparationErrors",toJson [reason])]
    (← IO.getStderr).putStrLn s!"surfaceCheckAll: {reason}"
    return 2
  let mut r ← runV19 doc rows steps io
  if let some io := io then
    let remaining ← io.remaining.get
    if !remaining.isEmpty then
      let reason := s!"unrecognized or unconsumed answer bases: {(toJson remaining).compress}"
      r := {r with
        counts.preparationFailure := r.counts.preparationFailure + 1,
        preparationErrors := r.preparationErrors.push (toJson reason)}
    writeIndex io.options.queryDir (← io.queryRuns.get)
    if let some (_, certs) := io.options.answerFiles then
      writeIndex certs (← io.certificateRuns.get)
  let tailMatchAgrees := expectedTail == [r.tailMatches, r.replacements]
  let stop ← IO.monoNanosNow
  let counts := toJson r.counts
  let mismatches := r.outcomes.filter fun j =>
    (j.getObjValAs? String "category").toOption == some "mismatched"
  let output := Json.mkObj [("mismatchClasses",Json.mkObj [
    ("leanFalseRejection",toJson (0 : Nat)),
    ("exporter",toJson (0 : Nat)),("requiresReview",toJson mismatches.size)]),
    ("tailMatchAgrees",toJson tailMatchAgrees),("expectedTailMatch",toJson expectedTail),
    ("effectiveDefaultProofSteps",toJson effective),("version",toJson (2 : Nat)),("counts",counts),
    ("inputKeys",toJson inputKeys),("inputOutcomes",toJson r.inputOutcomes),
    ("inputs",toJson r.inputs),("excludedInputs",toJson r.excluded),("fullyCheckedInputs",toJson r.fullyCheckedInputs),
    ("definitions",toJson r.definitions),("implementations",toJson r.implementations),
    ("standardBodies",toJson r.standardBodies),
    ("tailMatches",toJson r.tailMatches),("replacements",toJson r.replacements),("nonUnitReplacements",toJson r.nonUnitReplacements),
    ("mismatchExamples",toJson (r.outcomes.filter fun j =>
      (j.getObjValAs? String "category").toOption == some "mismatched")),
    ("nonTopRanges",toJson (Benitoite.Exchange.countNonTopRanges (toJson inputs))),
    ("elapsedNanos",toJson (stop-start)),("outcomes",toJson r.outcomes),("preparationErrors",toJson r.preparationErrors),
    -- 標準表にも名前の写しにもない組込みの名前ごとの入力の数と、入力ごとの名前（照らさずに残す）。
    ("unknownBuiltins",Json.mkObj (((r.unknownBuiltins.toList.flatMap (·.2)).eraseDups.map fun n =>
      (n, toJson (r.unknownBuiltins.toList.filter (·.2.contains n)).length)))),
    ("unknownBuiltinInputs",Json.arr (r.unknownBuiltins.map fun (i, ns) =>
      Json.mkObj [("input",toJson i),("names",toJson ns)]))]
  writeReport output
  IO.println counts.compress
  if r.counts.preparationFailure > 0 then return 2
  if r.inputs == 0 || r.outcomes.isEmpty then return 1
  let passed := if io.isSome then !r.proofFailed else r.counts.mismatched == 0
  return if passed && tailMatchAgrees then 0 else 1
end SurfaceCheck.Batch
