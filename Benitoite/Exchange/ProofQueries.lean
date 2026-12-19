import Benitoite.Release.Refinement.Surface.CertificateScan
import Benitoite.Exchange.RefinedJson

/-! 問い合わせの文書は準備に渡した三文書の実バイトと照会の順序を保持する。 -/
namespace Benitoite.Exchange.ProofQueries
open Lean hiding Term
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface
open CertificateScan

structure Budget where
  value : Nat
  source : String
  deriving ToJson

structure Basis where
  key : Json
  entry : Json
  corpusSha256 : String
  builtinsSha256 : String
  stdlibSha256 : String
  proofSteps : Budget
  proofMultiplier : Nat
  deriving ToJson

def digest (bytes : String) : IO String := do
  let output ← IO.Process.run {cmd := "sha256sum"} (some bytes)
  let value := String.ofList (output.toList.take 64)
  unless value.length == 64 && value.toList.all (fun c =>
      ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) do
    throw <| IO.userError "invalid SHA-256 digest"
  return value

def candidateJson (c : Candidate) : Json :=
  Json.mkObj [("bindingMode", toJson (match c.bindingMode with
      | .related => "related"
      | .ordinary => "ordinary")),
    ("closeValues", toJson c.closeValues), ("operatorRelations", toJson c.operatorRelations)]

private def occurrenceFields (outcome : BodyOutcome) (key : Key) : List (String × Json) :=
  [("path", toJson key.path), ("index", toJson key.index),
    ("candidate", candidateJson outcome.candidate)]

/-- sort が無く、前提とゴールのどこからも参照しないスロット。照会から省き、番号を詰める。 -/
def omittedSortSlots (query : Query) : List Nat :=
  query.sorts.zipIdx.foldr (fun (sort, i) slots =>
    if sort.isNone && ValueSlot.predFree i query.goal && query.premises.all (ValueSlot.predFree i)
    then i :: slots else slots) []

/-- 番号 `i` を集まりの値（列・対応・集合・データ）のスロットの中だけで参照するか。`Pred.Sorted` は
スロットの中の項に sort を求めず、参照できること（`Term.References`、`Ctx.Readable`）だけを求める。
sort の無い参照できる値（型パラメータの型の値など）は、この位置でだけ照会に残せる。
集まりの値のスロットに入る前に現れる欄の射影の受け手（簡約の後も残るもの）の中の参照は認めない。
これは承認されなかった射影を従来どおり交換の対象外にする制限であり、`Pred.Sorted` の要件ではない。
スロットの中に入れ子で現れる射影は辿らない。 -/
def slotOnlyTerm (i : Nat) : Term → Bool
  | .var j => j != i
  | .field _ t => ValueSlot.termFree i t
  | .measure _ t | .neg t | .scale _ t => slotOnlyTerm i t
  | .add a b => slotOnlyTerm i a && slotOnlyTerm i b
  | .app _ _ xs => xs.all fun | none => true | some t => ValueSlot.termFree i t
  | _ => true

/-- 述語の全ての項で `slotOnlyTerm` が成り立つか。 -/
def slotOnlyPred (i : Nat) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b =>
    slotOnlyTerm i a && slotOnlyTerm i b
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _
  | .constructorIs a _ => slotOnlyTerm i a
  | .and p q | .or p q => slotOnlyPred i p && slotOnlyPred i q
  | .not p => slotOnlyPred i p

/-- 照会に残すスロットと、送る sort（`none` は sort を持たない参照できる値）。sort の無いスロットは、
参照しなければ省き（`omittedSortSlots`）、参照できて（`readable`）集まりの値のスロットの中だけで参照する
（`slotOnlyPred`）なら sort なしで残す。参照できない位置（継続、型のない位置）を参照する照会と、sort を
求める位置から sort の無いスロットを参照する照会は断る。送信（`queryJson`）と再検査
（`ProofAnswerData.replay`）は同じこの判定を使う。 -/
def keptSlots (q : Query) : Except String (List (Nat × Option «Sort»)) := do
  let omitted := omittedSortSlots q
  let mut kept : Array (Nat × Option «Sort») := #[]
  for (s, i) in q.sorts.zipIdx do
    unless omitted.contains i do
      match s with
      | some sort => kept := kept.push (i, some sort)
      | none =>
        unless q.readable.getD i false do
          throw s!"unreadable value slot {i}"
        unless (q.goal :: q.premises).all (slotOnlyPred i) do
          throw s!"missing sort for value slot {i}"
        kept := kept.push (i, none)
  return kept.toList

/-- 照会の整数射影は再検査と同じ宣言の照合で簡約する。測度を読む欄を簡約できる場合と、
元の項に sort が未確定のスロットが残る場合に、簡約した形で照会を送る。 -/
def encodedQuery (q : Query) : Query :=
  -- 測度の入力 sort に整数はない。整数欄だけの照会を新たに簡約しない。
  let measuredField := fun t => match t with
    | .field r _ => !(r.result == .integer) && q.projection t
    | _ => false
  let hasMeasuredProjection := (q.goal :: q.premises).any fun p =>
    !predEq (IntegerProjection.predicate measuredField p) p
  let missing := q.sorts.zipIdx.any fun (sort, i) =>
    sort.isNone && !(ValueSlot.predFree i q.goal && q.premises.all (ValueSlot.predFree i))
  if hasMeasuredProjection || missing then
    {q with
      goal := IntegerProjection.predicate q.projection q.goal
      premises := q.premises.map (IntegerProjection.predicate q.projection)}
  else q

theorem encodedQuery_sound (q : Query) (ν : ObservationEnv) (η : ObservationEnvModel) :
    (predBind ν (encodedQuery q).goal).interpret ι η = (predBind ν q.goal).interpret ι η ∧
      (encodedQuery q).premises.map (fun p => (predBind ν p).interpret ι η) =
        q.premises.map (fun p => (predBind ν p).interpret ι η) := by
  unfold encodedQuery
  dsimp only
  split
  · refine ⟨IntegerProjection.predicate_sound _ _ _ _, ?_⟩
    rw [List.map_map]
    exact List.map_congr_left fun p _ => IntegerProjection.predicate_sound q.projection p ν η
  · exact ⟨rfl, rfl⟩

private def queryJson (outcome : BodyOutcome) (row : CertificateScan.Observation) (query : Query)
    (omitted : List Nat) :
    Except (String × String) (Json × (Term → Bool)) := do
  unless (query.key.index :: query.key.path).all (· ≤ 4294967295) do
    throw ("key", "path or index is outside u32")
  unless (query.goal :: query.premises).all (fun p => decide (p.WF query.sorts.length)) do
    throw ("sorts", "missing sort for value slot outside the context")
  -- 残すスロットは再検査と同じ `keptSlots` で決める。sort なしで残すスロットは `null` の sort で
  -- 送る（受け手は参照できるだけの値として扱う）。
  let kept ← (keptSlots query).mapError fun problem => ("sorts", problem)
  let sorts : Array (Option «Sort») := (kept.map Prod.snd).toArray
  let originalSlots : Array Nat := (kept.map Prod.fst).toArray
  let rename := predBind fun i => some (.var (i - (omitted.countP (· < i))))
  let approve (term : Term) : Bool :=
    decide (term.VarsIn (· < originalSlots.size)) &&
      query.projection (termBind (fun i => originalSlots[i]?.map Term.var) term)
  let premises := query.premises.map rename
  let goal := rename query.goal
  let project := IntegerProjection.predicate approve
  unless (project goal :: premises.map project).all (fun p => decide (p.WF sorts.size)) do
    throw ("sorts", "projection refers to a value slot outside the query")
  return (Json.mkObj (occurrenceFields outcome query.key ++ [
    ("premises", toJson premises), ("goal", toJson goal), ("sorts", toJson sorts),
    ("productionLimit", toJson (query.productionLimit.getD outcome.productionLimit)), ("comparisonLimit", toJson query.limit),
    ("priority", toJson outcome.priority), ("dependsOn", toJson (row.dependsOn.map fun key =>
      Json.mkObj (occurrenceFields outcome key)))]), approve)

structure Entry where
  key : Key
  candidate : Candidate
  query : Json
  omitted : List Nat := []
  original : Option Query := none
  dependencies : List Key := []
  compactProjection : Option (Term → Bool) := none

def Entry.sameKey (l r : Entry) : Bool :=
  l.key == r.key && l.candidate == r.candidate

def Entry.sameContext (l r : Entry) : Bool :=
  l.omitted == r.omitted &&
    ["premises", "goal", "sorts", "productionLimit", "comparisonLimit"].all fun name =>
      match l.query.getObjVal? name, r.query.getObjVal? name with
      | .ok x, .ok y => x == y
      | _, _ => false

def insert (rows : Array Entry) (new : Entry) : Except String (Array Entry) := do
  for row in rows do
    if row.sameKey new then
      if row.query == new.query && row.omitted == new.omitted then return rows
      throw s!"certificate query collision at {repr new.key} in {(candidateJson new.candidate).compress}"
  return rows.push new

structure Report where
  rows : Array Entry := #[]
  seen : Array Entry := #[]
  observations : Array Json := #[]
  errors : Array Json := #[]
  incomplete : Bool := false
  integrityError : Bool := false

private def error (e : Check.Error) (candidate : Option Candidate) : Json :=
  Json.mkObj [("path", toJson e.path),
    ("stage", toJson (if e.kind == .unknown then "inference" else "formation")),
    ("candidate", toJson (candidate.map candidateJson)), ("reason", toJson e.reason)]

private def obligationName : Obligation → String
  | .required => "required"
  | .branchFact => "branchFact"
  | .andSubtype => "andSubtype"
  | .andFalse => "andFalse"
  | .join => "join"

private def scanBody (report : Report) (body : BodyOutcome) : Except String Report := do
  let draft ← match body.outcome with
    | .ok draft => pure draft
    | .error err =>
      let stopped := err.toError.kind == .unknown
      return {report with
        errors := report.errors.push (error err.toError (some body.candidate))
        incomplete := report.incomplete || stopped
        integrityError := report.integrityError || stopped}
  let mut result := report
  for key in draft.inconsistentQueries do
    result := {result with
      errors := result.errors.push (Json.mkObj (occurrenceFields body key ++ [
        ("stage", toJson "query"), ("reason", toJson "query content differs between inference and checking")])),
      incomplete := true
      integrityError := true}
  if !draft.formed && draft.inconsistentQueries.isEmpty then
    result := {result with errors := result.errors.push (
      error ⟨body.path, "type formation failed", .rejected⟩ (some body.candidate))}
  for row in draft.observations do
    let status := match row.evidence with
      | .internal => "internal"
      | .supplied => "undetermined"
      | .pending => "required"
      | .unusedBranchFact => "unused"
      | .declined => "required"
      | .rejected => "rejectedCertificate"
      | .stopped _ => "unsupported"
    let failed := match row.evidence with
      | .stopped _ | .rejected => true
      | .pending | .unusedBranchFact | .declined | .internal | .supplied => false
    if draft.formed || failed then
      let encoded := encodedQuery row.query
      let omitted := omittedSortSlots encoded
      let unclamped := row.query.productionLimit.getD body.productionLimit * body.comparisonMultiplier
      let role : Option Obligation := match row.evidence with
        | .unusedBranchFact => some Obligation.branchFact
        | _ => (draft.obligations.find? (fun entry => entry.1 == row.query.key)).map Prod.snd
      let metadata := [("obligation", toJson (role.map obligationName)),
        ("omittedSortSlots", Json.mkObj [("count", toJson omitted.length), ("indices", toJson omitted)])] ++
        (if unclamped > row.query.limit then
          [("comparisonLimitUnclamped", toJson unclamped), ("comparisonLimit", toJson row.query.limit)]
        else [])
      let reason := match row.evidence with
        | .stopped r => toJson (reprStr r)
        | .rejected => toJson "supplied certificate rejected"
        | .declined => toJson "required query was not proved"
        | .unusedBranchFact => toJson "branch fact not assumed in checked replay"
        | _ => Json.null
      match queryJson body row encoded omitted with
      | .ok (json, approve) =>
        let entry : Entry := ⟨row.query.key, body.candidate, json, omitted, some row.query,
          row.dependsOn, some approve⟩
        let seen ← match row.evidence with
          | .unusedBranchFact => pure result.seen
          | _ => insert result.seen entry
        let observation := Json.mkObj ([("query", json), ("status", toJson status), ("reason", reason)] ++ metadata)
        let rows ← match row.evidence with
          | .pending => insert result.rows entry
          | _ => pure result.rows
        result := {result with
          rows
          seen
          observations := result.observations.push observation
          incomplete := result.incomplete || failed
          integrityError := result.integrityError || failed}
      | .error (field, problem) =>
        let observation := Json.mkObj (occurrenceFields body row.query.key ++ [
          ("status", toJson (if failed then status else "unsupported")), ("stage", toJson "query"),
          ("missing", toJson field), ("reason", toJson problem), ("proofFailure", reason)] ++ metadata)
        result := {result with
          observations := result.observations.push observation
          incomplete := true
          integrityError := true}
  return result

def report (scan : ScanResult) (_multiplier : Nat) : Except String Report :=
  let errors := scan.formationErrors.toArray.map fun e => error e none
  let paths := (scan.bodies.map (·.path)).eraseDups
  let incomplete := !errors.isEmpty || paths.any fun path =>
    !scan.bodies.any fun body => body.path == path &&
      match body.outcome with
      | .ok draft => draft.canContinue
      | .error _ => false
  scan.bodies.foldlM scanBody {errors, incomplete}

def roundDocument (basis : Basis) (round : Nat) (report : Report) : Json :=
  Json.mkObj [("version", toJson (5 : Nat)), ("basis", toJson basis),
    ("round", toJson round), ("queryRows", Json.arr (report.rows.map (·.query)))]

def document (basis : Basis) (report : Report) : Json := roundDocument basis 1 report

def writeArtifact (directory : System.FilePath) (name : String) (value : Json) : IO Json := do
  let bytes := value.pretty ++ "\n"
  let sha256 ← digest bytes
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / name) bytes
  return Json.mkObj [("path", toJson name), ("bytes", toJson bytes.utf8ByteSize), ("sha256", toJson sha256)]

def writeIndex (directory : System.FilePath) (basis : Basis) (rounds : List Json) : IO Unit := do
  let entry := Json.mkObj [("basis", toJson basis), ("rounds", toJson rounds)]
  -- 索引は照会・応答の文書とは別の包み形式であり、版 1 のままである。
  let index := Json.mkObj [("version", toJson (1 : Nat)), ("runs", Json.arr #[entry])]
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "index.json") (index.pretty ++ "\n")

def writeRound (directory : System.FilePath) (basis : Basis) (n : Nat) (report : Report) : IO Unit := do
  let ref ← writeArtifact directory "queries.json" (roundDocument basis n report)
  writeIndex directory basis [Json.mkObj [("round", toJson n), ("queries", ref)]]

/-- 初回は一つの未変換プログラムを選ぶ。索引は成果物の参照（`writeArtifact` の戻り値）で照会文書を指す。 -/
def write (directory : System.FilePath) (basis : Basis) (report : Report) : IO Unit := do
  writeRound directory basis 1 report

end Benitoite.Exchange.ProofQueries
