import SurfaceCheck.Walk
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.ProofRecheck

/-! 契約名とソース順を保持する独立した交換の入口。
設計書 07-04「Properties proved」の検査対象と既存形式を区別する。 -/
open Lean Benitoite.Exchange Benitoite.Exchange.CheckInput Benitoite.Release.Refinement.Surface.CheckTables


/-- 型付けの誤りの位置と理由。会計の打ち切り（unknown）は拒否と分けて書く。 -/
def errorJson (e : Benitoite.Release.Refinement.Surface.Check.Error) : Json :=
  match e.kind with
  | .rejected => Json.mkObj [("path", toJson e.path), ("reason", toJson e.reason)]
  | .unknown => Json.mkObj [("path", toJson e.path), ("reason", toJson e.reason), ("kind", toJson "unknown")]

/-- 型付けの誤りは従来の形（`error`）、必須の判定の拒否は出現の鍵と診断 E0519 の理由（`cover`）で書く。 -/
def resultJson : Except Benitoite.Release.Refinement.Surface.CheckAccept.EntryError Unit → Json
  | .ok _ => Json.mkObj [("ok", toJson true)]
  | .error (.typing e) => Json.mkObj [("ok", toJson false), ("error", errorJson e)]
  | .error (.cover k f) => Json.mkObj [("ok", toJson false),
      ("cover", Json.mkObj [("key", encodeKey k), ("reason", encodeCoverFailure f)])]

open Benitoite.Release.Refinement.Surface in
/-- 予算の超過の補足。本体か全体か、操作数か保持数か。 -/
private def limitFailureJson (f : ScopeState.LimitFailure) : Json :=
  Json.mkObj [
    ("scope", toJson (match f.scope with | .body => "body" | .whole => "whole")),
    ("resource", toJson (match f.resource with | .operations => "operations" | .items => "items"))]

/-- 一つの局所解析の最後の Run。超過で止まっていればその補足、止まっていなければ null と、全体の操作数を書く。 -/
private def runJson (stopped : Option Benitoite.Release.Refinement.Surface.ScopeState.LimitFailure)
    (wholeOperations : Nat) : Json :=
  Json.mkObj [("stopped", match stopped with | none => Json.null | some f => limitFailureJson f),
    ("wholeOperations", toJson wholeOperations)]

open Benitoite.Release.Refinement.Surface in
/-- 報告の `scopeRuns`。本体ごとの旧の由来の解析と At の成功値の解析の最後の Run
（設計書 07-04「Exchange format versions」の必須の判定の予算入力の段落）。 -/
def scopeRunsJson (runs : List CheckAccept.BodyRuns) : Json :=
  Json.arr (runs.map fun r => Json.mkObj [("key", encodeKey r.key),
    ("legacy", runJson (r.legacy.exceeded.map fun | .budgetExceeded f => f) r.legacy.budget.wholeOperations),
    ("at", runJson r.atRun.exceeded r.atRun.budget.wholeOperations)]).toArray

def readJson (file : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

private structure QueryOptions where
  directory : System.FilePath
  multiplier : Nat
  answers : Option (System.FilePath × System.FilePath) := none

private def positiveLimit (name value : String) : IO Nat := do
  let some n := value.toNat? | throw (IO.userError s!"invalid {name}")
  unless 0 < n && n ≤ 18446744073709551615 do
    throw (IO.userError s!"{name} must be in 1..u64::MAX")
  return n

private def splitProofSteps (args : List String) : IO (List String × Option Nat) := do
  match args.reverse with
  | value :: "--proof-steps" :: reversed => do
    if reversed.contains "--proof-steps" then
      throw (IO.userError "--proof-steps may only be used once")
    return (reversed.reverse, some (← positiveLimit "proof steps" value))
  | _ =>
    if args.contains "--proof-steps" then
      throw (IO.userError "--proof-steps requires a value and must be last")
    return (args, none)

open Benitoite.Release.Refinement.Surface in
private def runQueries (opts : QueryOptions) (prepared : Prepared) (steps : Option Nat) (group name : String)
    (corpus builtins stdlib : String) :
    IO (Except CheckAccept.EntryError Unit × Json × Bool) := do
  let q := prepared.input
  let budget : ProofQueries.Budget :=
    {value := q.proofSteps, source := if steps.isSome then "--proof-steps" else "leanDefault"}
  let basis : ProofQueries.Basis := {
    key := Json.mkObj [("group", toJson group), ("input", toJson name),
      ("kind", toJson "program"), ("name", Json.null)]
    entry := Json.mkObj [("mode", toJson "program"), ("target", Json.null),
      ("variant", toJson "original")]
    corpusSha256 := ← ProofQueries.digest corpus
    builtinsSha256 := ← ProofQueries.digest builtins
    stdlibSha256 := ← ProofQueries.digest stdlib
    proofSteps := budget
    proofMultiplier := opts.multiplier }
  if let some (answerIndex, certificates) := opts.answers then
    let rounds ← ProofAnswerData.read basis answerIndex
    let rechecked ← IO.ofExcept (ProofRecheck.run q prepared.accept prepared.materials.program basis rounds)
    ProofRecheck.writeTable certificates basis rechecked
    match rechecked.next with
    | some (n, rows) => ProofQueries.writeRound opts.directory basis n rows
    | none => ProofQueries.writeIndex opts.directory basis []
    return (rechecked.verdict, rechecked.exchange, rechecked.complete || rechecked.next.isSome)
  let (verdict, scan) := CertificateScan.observe q prepared.accept prepared.materials.program opts.multiplier
  let result : Except String ProofQueries.Report := match scan with
    | .error err => .error s!"{err.path}: {err.reason}"
    | .ok scan => ProofQueries.report scan opts.multiplier
  match result with
  | .error reason =>
    return (verdict, Json.mkObj [
      ("basis", toJson basis), ("round", toJson (1 : Nat)), ("observations", Json.arr #[]),
      ("stage", toJson "failed"), ("reason", toJson reason)], false)
  | .ok rows =>
    ProofQueries.write opts.directory basis rows
    let failure := match verdict with
      | .error (.cover key reason) => some s!"required check failed at {repr key}: {repr reason}"
      | _ =>
        if rows.incomplete then some "incomplete certificate query collection"
        else if !verdict.isOk && rows.rows.isEmpty then
          some "strict entry failed and the walk produced no external query"
        else none
    return (verdict, Json.mkObj [
      ("basis", toJson basis), ("round", toJson (1 : Nat)),
      ("observations", Json.arr (rows.observations ++ rows.errors)),
      ("stage", toJson (if failure.isSome then "failed" else "collected")),
      ("reason", toJson failure)], failure.isNone)

open Benitoite.Release.Refinement.Surface in
/-- 節リストは残りの節で子 1、本体で子 0 を取る。 -/
private def clauseAt : List Nat → Clauses → Except String (Benitoite.Release.OpRef × Nat)
  | 0 :: _, .cons op _ _ _ _ _ n => pure (op, n)
  | 1 :: rest, .cons _ _ _ _ cs _ _ => clauseAt rest cs
  | _, _ => throw "invalid handler clause observation path"

open Benitoite.Release.Refinement.Surface in
/-- 表層の位置までに開いた節の範囲束縛を、関数・メソッドの範囲束縛に加える。 -/
private def observationRanges (q : Check.Input) (nodes : Array SurfaceCheck.Node) (path : List Nat)
    (base : List Benitoite.Scope.Domain.Kind) : Except String (List Benitoite.Scope.Domain.Kind) := do
  let mut kinds := base
  for node in nodes do
    if let .handleE _ cs := node.expr then
      let clausePath := node.path ++ [1]
      if path.take clausePath.length == clausePath then
        let (op, n) ← clauseAt (path.drop clausePath.length) cs
        if n != 0 then
          let .user name := op | throw "only user operation clauses bind range arguments"
          let some decl := q.D.ops name | throw s!"unknown operation: {name}"
          if n != decl.rkinds.length then throw s!"operation clause range count mismatch: {name}"
          kinds := decl.rkinds ++ kinds
  return kinds

open Benitoite.Release.Refinement.Surface in
/-- 元の定義と表層の位置で節を引き、準備済みの表から差し引きの判定を計算する。 -/
private def handlerObservations (input : Input) (prepared : Prepared) : Except String (List Json) := do
  let keys := input.handlerObservations.map fun row => (row.definition, row.path, toJson row.effect)
  if keys.eraseDups.length != keys.length then throw "duplicate handler observation"
  let q := prepared.input
  let walks ← (input.handlerObservations.map (·.definition)).eraseDups.mapM fun name => do
    let [definition] := input.definitions.filter (·.name == name)
      | throw s!"handler observation must identify one definition: {name}"
    let .inScope s _ := definition.scope | throw s!"handler observation definition has no body: {name}"
    let (path, body) ← match s.implementation, s.method with
      | none, none => do
        let key ← functionKey name
        let some d := lookup prepared.materials.defs key
          | throw s!"unknown handler observation definition: {name}"
        pure ([0, q.defs.idxOf key, 1], d.body)
      | some i, some n => do
        let some impl := lookup prepared.materials.impls i
          | throw s!"unknown handler observation implementation: {i}"
        let some d := lookup impl.methods n | throw s!"unknown handler observation method: {n}"
        pure ([1, q.impls.idxOf i, 1, q.methods.idxOf n], d.body)
      | _, _ => throw s!"invalid handler observation body: {name}"
    return (name, (s.header.rangeParams, ((SurfaceCheck.walkBlock q none .tail path none body).run {}).2.nodes))
  input.handlerObservations.mapM fun row => do
    let some (base, nodes) := lookup walks row.definition
      | throw s!"unknown handler observation definition: {row.definition}"
    let some node := nodes.find? (·.path == row.path)
      | throw s!"unknown handler observation path: {row.definition}/{row.path}"
    let .handleE _ clauses := node.expr | throw s!"not a handler: {row.definition}/{row.path}"
    let .name label ix := row.effect | throw "handler observation requires a named effect"
    let fields ← (toJson row).getObj?
    let cs := clauses.skeleton
    let some ops := Benitoite.Release.Refinement.effOps q.D.core q.B label
      | throw s!"unknown handler observation effect: {label}"
    if !ops.any (Benitoite.Release.Refinement.handles cs) then
      throw s!"effect has no clause at handler observation path: {label}"
    match q.B.effKind label with
    | none =>
      if ix != .top then throw s!"unscoped handler observation range must be Top: {label}"
    | some kind =>
      let ranges ← observationRanges q nodes row.path base
      if !CheckOpenArguments.rangeArgument ranges ix kind then
        throw s!"handler observation range kind mismatch: {label}"
    if !q.formation.atoms.contains (.name label ix) then
      throw s!"handler observation effect is not in the formation atom list: {label}"
    let issues := Benitoite.Release.Refinement.issuesSelected q.D.core q.B label
    let removed := (Benitoite.Release.Refinement.handled q.D.core q.B cs).atoms (.name label ix)
    return Json.mkObj (fields.toArray.toList ++
      [("leanIssuesSelected", toJson issues), ("leanHandled", toJson removed)])

/-- IO を挟んで計算し、同じ純粋な検査結果の共有を計測に混ぜない。関数だけを選ぶ検査も、全プログラムの入口と
同じ位置・view・証明の上限を使う（`CheckTables.checkProgram`）。 -/
@[noinline] def timedCheck (q : Benitoite.Release.Refinement.Surface.Check.Input) (A : Benitoite.Release.Refinement.Surface.CheckAccept.AcceptInput)
    (m : Materials) (selected : Option String) :
    IO (Except Benitoite.Release.Refinement.Surface.CheckAccept.EntryError Unit × Nat) := do
  let start ← IO.monoNanosNow
  -- 型検査器の入口は型付けの検査に必須の判定の受理を組み込む（`CheckAccept.checkProgramAccepted`）。
  let outcome ← match selected with
    | none => pure (Benitoite.Release.Refinement.Surface.CheckAccept.checkProgramAccepted q A m.program)
    | some name =>
      let some d := m.program.defs name | throw (IO.userError s!"not an ordinary definition: {name}")
      let bodyQ := { q with D := q.D.withView (m.functionViews name), proofSteps := q.functionSteps name }
      pure <| match Benitoite.Release.Refinement.Surface.CheckDeclarations.checkDef bodyQ [0, q.defs.idxOf name] d with
        | .error e => .error (.typing e)
        | .ok () => match Benitoite.Release.Refinement.Surface.CheckAccept.acceptDef A name d with
          | .error (k, f) => .error (.cover k f)
          | .ok () => .ok ()
  -- 結果のタグを評価してから時計を読む。
  let encoded := (resultJson outcome).compress
  if encoded.isEmpty then throw (IO.userError "empty result")
  let stop ← IO.monoNanosNow
  return (outcome, (stop - start))

def run (args : List String) : IO UInt32 := do
  let corpusFile :: builtinFile :: stdlibFile :: group :: name :: report :: rest := args
    | throw (IO.userError ("usage: surfaceCheck corpus.json builtins.json stdlib-decls.json group input report.json" ++
        " [fn:ID [repetitions] | [--read-answers ANSWER_INDEX] --write-queries QUERIES" ++
        " [--write-certificates CERTIFICATES] --proof-multiplier POSITIVE] [--proof-steps POSITIVE]"))
  let (rest, steps) ← splitProofSteps rest
  let (selected, repetitions, query) ← match rest with
    | ["--read-answers", index, "--write-queries", directory,
        "--write-certificates", certificates, "--proof-multiplier", multiplier] =>
      pure (none, 1, some {
        directory, multiplier := ← positiveLimit "proof multiplier" multiplier,
        answers := some (index, certificates)})
    | ["--write-queries", directory, "--proof-multiplier", multiplier] =>
      pure (none, 1, some {directory, multiplier := ← positiveLimit "proof multiplier" multiplier})
    | [] => pure (none, 1, none)
    | key :: other => do
      if key.startsWith "--" then
        throw (IO.userError s!"unexpected or incomplete option: {key}")
      match other with
      | [] => pure (some key, 1, none)
      | [count] => match count.toNat? with
        | some n => if n == 0 then throw (IO.userError "repetitions must be positive") else pure (some key, n, none)
        | none => throw (IO.userError "invalid repetition count")
      | _ => throw (IO.userError "unexpected arguments")
  let start ← IO.monoNanosNow
  let corpusText ← IO.FS.readFile corpusFile
  let builtinsText ← IO.FS.readFile builtinFile
  let stdlibText ← IO.FS.readFile stdlibFile
  let rawCorpus ← IO.ofExcept (Json.parse corpusText)
  let rawB ← IO.ofExcept (Json.parse builtinsText)
  let rawS ← IO.ofExcept (Json.parse stdlibText)
  -- `V19.readHeader` は三文書の旧版を本文の検査に入る前に拒否する（設計書 07-04「Exchange format versions」）。
  let doc ← V19.loadStandardDocument
  let (input, b, s, operators, prepared) ← IO.ofExcept do
    let (_, rows) ← doc.readInputs rawCorpus rawB rawS
    let some (input, builtin, refs) := rows.find? (fun (i, _, _) => i.group == group && i.name == name)
      | throw s!"missing input: {group}/{name}"
    unless input.excluded.isEmpty do throw s!"Rust check excluded input: {input.excluded}"
    if query.isSome && !input.logicCertificates.isEmpty then
      throw "proof exchange requires an empty certificate table in the original corpus"
    let normalized ← normalizeV19 doc.catalog input refs
    let (input, b, s) ← doc.materialize builtin refs normalized
    let prepared ← match steps with
      | none => prepareCanonical input b s doc.operators
      | some n => prepareWithProofSteps input b s doc.operators n
    return (input, b, s, doc.operators, prepared)
  if !prepared.outside.isEmpty then throw (IO.userError s!"out of scope definitions: {prepared.outside}")
  if !prepared.constructors || !prepared.records || !prepared.implNames then
    throw (IO.userError s!"table checks: constructors={prepared.constructors} records={prepared.records} implNames={prepared.implNames}")
  let observations ← IO.ofExcept (handlerObservations input prepared)
  let ready ← IO.monoNanosNow
  let mut times : List Nat := []
  let mut result : Except Benitoite.Release.Refinement.Surface.CheckAccept.EntryError Unit := .ok ()
  let mut proofFields := []
  let exitCode : UInt32 ← match query with
    | none => do
      for _ in List.range repetitions do
        let (outcome, ns) ← timedCheck prepared.input prepared.accept prepared.materials selected
        result := outcome
        times := times ++ [ns]
      pure (if result matches .ok _ then 0 else 1)
    | some options => do
      let (verdict, exchange, complete) ← runQueries options prepared steps group name corpusText builtinsText stdlibText
      result := verdict
      times := [(← IO.monoNanosNow) - ready]
      proofFields := [("proofExchange", exchange)]
      pure (if complete then 0 else 1)
  -- 受理と同じ表で、本体ごとの二つの局所解析の最後の Run を計算する（計時の外）。
  let runs := match selected with
    | none => Benitoite.Release.Refinement.Surface.CheckAccept.programRuns prepared.accept prepared.input
        prepared.materials.program
    | some key => match prepared.materials.program.defs key with
      | some d => [Benitoite.Release.Refinement.Surface.CheckAccept.bodyRuns prepared.accept key
          d.coreParams.length d.body]
      | none => []
  let output := Json.mkObj ([
    ("group", toJson group), ("input", toJson name), ("definition", toJson selected),
    ("effectiveDefaultProofSteps", toJson prepared.input.proofSteps),
    ("preparationNanos", toJson (ready - start)), ("checkNanos", toJson times),
    ("atoms", toJson (atomsFor input b s operators)),
    ("definitions", toJson prepared.materials.defs.length),
    ("implementations", toJson prepared.materials.impls.length),
    ("trustedFunctions", toJson prepared.materials.trustedFuns.length),
    ("unknownBuiltins", toJson prepared.unknownBuiltins),
    ("trustedImplementations", toJson prepared.materials.trustedImpls.length),
    ("constructorsOk", toJson prepared.constructors), ("recordsOk", toJson prepared.records),
    ("implNamesOk", toJson prepared.implNames),
    ("handlerObservations", toJson observations), ("result", resultJson result),
    ("scopeRuns", scopeRunsJson runs)] ++ proofFields)
  IO.FS.writeFile report (output.pretty ++ "\n")
  IO.println output.compress
  return exitCode

def main (args : List String) : IO UInt32 := do
  try run args catch e =>
    (← IO.getStderr).putStrLn s!"surfaceCheck: {e}"
    return 2
