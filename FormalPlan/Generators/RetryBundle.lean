/-
Offline generator & certificate archive tools in pure Lean 4:
- `gen-budget`: budget boundary sources
- `gen-catalog`: the standard catalog
- `pack-certs`: standard bundle certificate archives
- `retry-bundle` + `checkActions`: bundle recheck trace extraction

Split by command into submodules (`Budget`, `RetryBundle`, `PackCerts`,
`CatalogGen`) so a stage's task key depends only on the command it runs.
All submodules keep the `FormalPlan.Generators` namespace.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec
import FormalCore.CliArgs
import FormalPlan.LakeArgs

namespace FormalPlan.Generators
open Lean
open FormalCore.CliArgs
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

-- ============================================================================
-- 2. retry-bundle & checkActions
-- ============================================================================

private def bundleExpectedCounts (bundle : Nat) : Option Nat :=
  match bundle with
  | 1 => some 4
  | 3 => some 0
  | 4 => some 0
  | _ => none

/-- The comparison limit every row of a bundle query is first answered with. -/
private def initialLimit : Nat := 40960

private def searchLimit : Nat := 250000

/-- The reason of a response that stopped at its comparison limit; only
    such rows are searched again. -/
private def stepsExhausted : String := "comparisonStepsExhausted"

/-- Extract only `checkCertificate` phase actions and renumber created/destroyed tickets locally. -/
def checkActions (actions : Array Json) : Except String (Array Json) := do
  let mut started := false
  let mut origNext : Nat := 0
  let mut checkNext : Nat := 0
  let mut live : Std.HashMap Nat (String × Option Nat) := {}
  let mut result : Array Json := #[]
  for action in actions do
    let obj ← action.getObj?
    let entries := obj.toArray
    if entries.size != 1 then
      throw "action must have exactly one tag"
    let (tag, val) := entries[0]!
    if tag == "work" then
      let phase ← reqStr val "phase" "work"
      if phase == "checkCertificate" then
        started := true
        result := result.push action
      else if started then
        throw "a different work phase follows certificate checking"
    else if tag == "create" then
      let cleanup ← reqStr val "cleanup" "create"
      if started then
        live := live.insert origNext (cleanup, some checkNext)
        checkNext := checkNext + 1
        result := result.push action
      else
        live := live.insert origNext (cleanup, none)
      origNext := origNext + 1
    else if tag == "destroy" then
      let ticket ← reqArr val "ticket" "destroy"
      if ticket.size != 2 then throw "destroy ticket must be [index, cleanup]"
      let idx ← ticket[0]!.getNat?
      let cleanup ← ticket[1]!.getStr?
      match live[idx]? with
      | none => throw s!"unknown live ticket {idx}"
      | some (expected, local?) =>
        live := live.erase idx
        if cleanup != expected then
          throw "ticket cleanup differs from its creation"
        if let some loc := local? then
          result := result.push (Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson loc, toJson cleanup])])])
    else
      throw s!"unknown action: {tag}"
  if !started || !live.isEmpty then
    throw "missing check phase or tickets still live"
  return result

private def retryRowKey (row : Json) : Except String String := do
  let pathArr ← reqArr row "path" "retry row"
  let idx ← reqNat row "index" "retry row"
  let prio ← reqNat row "priority" "retry row"
  return s!"{canonical (Json.arr pathArr)}#{idx}#{prio}"

private def indexRetryRows (rows : Array Json) : Except String (Array String × Std.HashMap String Json) := do
  let mut order : Array String := Array.mkEmpty rows.size
  let mut byKey : Std.HashMap String Json := {}
  for row in rows do
    let k ← retryRowKey row
    if byKey.contains k then
      throw s!"duplicate query or response key: {k}"
    order := order.push k
    byKey := byKey.insert k row
  return (order, byKey)

/-- A row with its `comparisonLimit` replaced, for comparing a retried query with its original. -/
private def withLimit (row : Json) (limit : Nat) : Json :=
  row.setObjVal! "comparisonLimit" (toJson limit)

/-- What one retry run observed: the counts of the initial query, the stopped
    priority-0 rows that were searched again (in query order), and the
    retried responses. -/
structure RetryRun where
  queryRows : Nat
  priorityZero : Nat
  stops : Array Json
  retried : Array Json
  rows : Array Json

/-- Answer the bundle query with `solver`, search the stopped priority-0 rows
    again at `searchLimit`, and attach the certificate check traces as
    `boundedCheck`. Every row of the query must carry the initial limit, and
    every stopped priority-0 row must have stopped at that limit
    (`comparisonStepsExhausted`); a priority-0 row stopped for another
    reason fails the run. `expectedStops` is the number of rows searched
    again; the solver is called a second time even when it is zero. -/
def runRetryBundleWith (expectedStops : Nat) (solver queryFile outputFile : System.FilePath) :
    IO RetryRun := do
  let query ← readFileStrict queryFile
  let queryRows ← IO.ofExcept (reqArr query "queryRows" "query")
  let (qOrder, qByKey) ← IO.ofExcept (indexRetryRows queryRows)
  for i in [:queryRows.size] do
    let lim ← IO.ofExcept (reqNat queryRows[i]! "comparisonLimit" "queryRow")
    if lim != initialLimit then
      throw (IO.userError s!"unexpected initial comparisonLimit {lim} for {qOrder[i]!} (expected {initialLimit})")
  let solve (qPath : System.FilePath) : IO (Array Json) := do
    let r ← runSimple { cmd := solver.toString, args := #[qPath.toString] }
    if r.exitCode != 0 then throw (IO.userError s!"solver failed (exit {r.exitCode}): {r.stderr}")
    let j ← IO.ofExcept (parseStrict r.stdout)
    IO.ofExcept (reqArr j "rows" "solver output")
  let origRows ← solve queryFile
  let (oOrder, oByKey) ← IO.ofExcept (indexRetryRows origRows)
  if qOrder != oOrder then
    throw (IO.userError "Rust responses differ from the requested keys or order")
  let mut selected : Array (Nat × String × Json) := #[]
  let mut priorityZero := 0
  for i in [:queryRows.size] do
    let k := qOrder[i]!
    let qr := qByKey[k]!
    let orow := oByKey[k]!
    if (orow.getObjVal? "boundedCheck").toOption.isSome then
      throw (IO.userError s!"unexpected boundedCheck in the initial response for {k}")
    let qCand ← IO.ofExcept (reqField qr "candidate" "queryRow")
    let oCand ← IO.ofExcept (reqField orow "candidate" "responseRow")
    if canonical qCand != canonical oCand then
      throw (IO.userError s!"Rust response candidate differs from query for {k}")
    let prio ← IO.ofExcept (reqNat qr "priority" "queryRow")
    if prio == 0 then priorityZero := priorityZero + 1
    let status ← IO.ofExcept (reqStr orow "status" "responseRow")
    if prio == 0 && status == "stopped" then
      let reason ← IO.ofExcept (reqStr orow "reason" "stopped responseRow")
      if reason != stepsExhausted then
        throw (IO.userError s!"unexpected stop reason {reason} for {k} (expected {stepsExhausted})")
      selected := selected.push (i, k, withLimit qr searchLimit)
  if selected.size != expectedStops then
    throw (IO.userError s!"expected {expectedStops} stops, got {selected.size}")
  let tmpBase := outputFile.parent.getD (System.FilePath.mk ".")
  IO.FS.createDirAll tmpBase
  let tmpPath : System.FilePath := tmpBase / s!".benitoite-retry-{← IO.monoNanosNow}.tmp.json"
  let mut retriedInfo : Array Json := #[]
  let mut updated := origRows
  try
    let retryDoc := query.setObjVal! "queryRows" (Json.arr (selected.map (fun (_, _, r) => r)))
    IO.FS.writeFile tmpPath (retryDoc.compress ++ "\n")
    let retried ← solve tmpPath
    let (rOrder, rByKey) ← IO.ofExcept (indexRetryRows retried)
    let selOrder := selected.map (fun (_, k, _) => k)
    if selOrder != rOrder then
      throw (IO.userError "separate search responses differ from the requested keys or order")
    for j in [:selected.size] do
      let (origIdx, k, srow) := selected[j]!
      -- The retried query differs from the original only in its limit.
      if canonical (withLimit srow initialLimit) != canonical (queryRows[origIdx]!) then
        throw (IO.userError s!"retried query differs from the original beyond comparisonLimit for {k}")
      let rrow := rByKey[k]!
      let sCand ← IO.ofExcept (reqField srow "candidate" "selected")
      let rCand ← IO.ofExcept (reqField rrow "candidate" "retried")
      if canonical sCand != canonical rCand then
        throw (IO.userError s!"retried candidate mismatch for {k}")
      let st ← IO.ofExcept (reqStr rrow "status" "retried")
      if st != "proved" then throw (IO.userError s!"retried query {k} status={st}")
      let usedOps ← IO.ofExcept (reqNat rrow "usedOperations" "retried")
      let acts ← IO.ofExcept (reqArr rrow "actions" "retried")
      if !(initialLimit < usedOps && usedOps <= searchLimit) then
        throw (IO.userError s!"retried usedOperations {usedOps} out of ({initialLimit}, {searchLimit}] for {k}")
      if usedOps != acts.size then
        throw (IO.userError s!"retried usedOperations {usedOps} != actions.size {acts.size} for {k}")
      let cert ← IO.ofExcept (reqField rrow "certificate" "retried")
      if cert.isNull then
        throw (IO.userError s!"retried certificate is null for {k}")
      let checked ← IO.ofExcept (checkActions acts)
      if checked.isEmpty || checked.size > initialLimit then
        throw (IO.userError s!"check trace length {checked.size} out of bounds for {k}")
      let bc := Json.mkObj [
        ("certificate", cert),
        ("actions", Json.arr checked),
        ("usedOperations", toJson checked.size)
      ]
      updated := updated.set! origIdx (updated[origIdx]!.setObjVal! "boundedCheck" bc)
      retriedInfo := retriedInfo.push (Json.mkObj [
        ("path", ← IO.ofExcept (reqField srow "path" "selected")),
        ("index", ← IO.ofExcept (reqField srow "index" "selected")),
        ("comparisonLimit", toJson searchLimit),
        ("usedOperations", toJson usedOps),
        ("actions", toJson acts.size),
        ("checkActions", toJson checked.size)
      ])
    -- Only the selected rows gain `boundedCheck`; every other row is the initial response.
    for i in [:updated.size] do
      let selectedHere := selected.any (fun (x, _, _) => x == i)
      let hasCheck := (updated[i]!.getObjVal? "boundedCheck").toOption.isSome
      if hasCheck != selectedHere then
        throw (IO.userError s!"unexpected boundedCheck at row {i}")
      if !selectedHere && updated[i]! != origRows[i]! then
        throw (IO.userError s!"unselected response changed at row {i}")
    IO.FS.writeFile outputFile ((Json.mkObj [("rows", Json.arr updated)]).compress ++ "\n")
  finally
    if (← tmpPath.pathExists) then IO.FS.removeFile tmpPath
  let stops ← selected.mapM fun (_, _, srow) => do
    return Json.mkObj [
      ("path", ← IO.ofExcept (reqField srow "path" "selected")),
      ("index", ← IO.ofExcept (reqField srow "index" "selected")),
      ("priority", toJson (0 : Nat))
    ]
  return { queryRows := queryRows.size, priorityZero, stops, retried := retriedInfo, rows := updated }

def runRetryBundle (bundle : Nat) (solver queryFile outputFile : System.FilePath) : IO UInt32 := do
  let expectedStops ← match bundleExpectedCounts bundle with
    | some n => pure n
    | none => throw (IO.userError s!"unsupported bundle number: {bundle} (expected 1, 3, or 4)")
  let _ ← runRetryBundleWith expectedStops solver queryFile outputFile
  return 0

-- ----------------------------------------------------------------------------
-- The real retry: queries, the processor's bundle solver, and the recheck
-- ----------------------------------------------------------------------------

/-- The fixed-certificate entries of the archive that were built from a
    separate search: their action list starts in the certificate check
    phase (an ordinary proved response starts with the search). Returned as
    canonical `[body, path, index]` keys for the bodies in `bodies`. -/
def archiveRetriedKeys (archive : Json) (bodies : Array String) : Except String (Array String) := do
  let dict ← reqArr archive "actions" "certificate archive"
  let rows ← reqArr archive "bodies" "certificate archive"
  let mut keys : Array String := #[]
  for body in bodies do
    let matching := rows.filter fun r => (r.getObjValAs? String "capture").toOption == some body
    let [row] := matching.toList | throw s!"certificate archive has no single body {body}"
    for entry in (← reqArr row "entries" s!"archive body {body}") do
      let acts ← reqArr entry "actions" s!"archive entry of {body}"
      let some first := acts[0]? | throw s!"archive entry of {body} has no actions"
      let pair ← first.getArr?
      let some idx := pair[0]? | throw s!"archive entry of {body} has an invalid action run"
      let action ← match dict[(← idx.getNat?)]? with
        | some a => pure a
        | none => throw s!"archive action index out of range in {body}"
      let isCheck := match action.getObjVal? "work" with
        | .ok w => (w.getObjValAs? String "phase").toOption == some "checkCertificate"
        | .error _ => false
      if isCheck then
        let path ← reqField entry "path" s!"archive entry of {body}"
        let index ← reqField entry "index" s!"archive entry of {body}"
        keys := keys.push (canonical (Json.arr #[toJson body, path, index]))
  return keys.qsort (· < ·)

/-- The stopped rows of a run as canonical `[body, path, index]` keys: a
    function path is `0 :: position :: path` and `deferred[position]` names
    the body. -/
def stopKeys (deferred : Array String) (stops : Array Json) : Except String (Array String) := do
  let mut keys : Array String := #[]
  for s in stops do
    let path ← reqArr s "path" "stop"
    let index ← reqField s "index" "stop"
    let some head := path[0]? | throw "empty stop path"
    let some pos := path[1]? | throw "short stop path"
    unless (← head.getNat?) == 0 do throw "stop path is not a function body path"
    let some body := deferred[(← pos.getNat?)]? | throw "stop path position outside the deferred bodies"
    keys := keys.push (canonical (Json.arr #[toJson body, Json.arr (path.extract 2 path.size), index]))
  return keys.qsort (· < ·)

/-- Run one `lake env lean --run` step of `tests/StandardBundleCertificates.lean`;
    the step must exit 0 and write `produced`. A non-empty
    `BENITOITE_LAKE_ARGS` is refused, as in the runner (`FormalPlan.LakeArgs`). -/
def runLeanStep (lake : String) (args : Array String) (produced : System.FilePath)
    (label : String) : IO (Option String) := do
  if let some e := LakeArgs.lakeArgsError (← IO.getEnv "BENITOITE_LAKE_ARGS") then
    return some s!"{label} refused: {e}"
  let r ← runSimple { cmd := lake, args := #["env", "lean", "-M", "12288", "--run"] ++ args }
  IO.print r.stdout
  if r.exitCode != 0 then
    return some s!"{label} failed (exit {r.exitCode}): {r.stderr}"
  unless (← produced.pathExists) do
    return some s!"{label} wrote no output: {produced}"
  return none

/-- The real retry of bundle `bundle`: collect the queries, answer and search
    again with the processor's bundle solver, recheck the fixed certificates
    in Lean, and compare the stopped rows with the archive. A failed step
    ends the run before the later steps; no earlier output is read. -/
private def runRetryBundleRealSteps (bundle : Nat) (solver : System.FilePath) (lake : String)
    (sandbox out : System.FilePath) : IO UInt32 := do
  let fail (msg : String) : IO UInt32 := do
    IO.eprintln s!"retry-bundle: bundle {bundle}: {msg}"
    return 1
  let some expectedStops := bundleExpectedCounts bundle
    | fail "unsupported bundle number (expected 1, 3, or 4)"
  let test := sandbox / "tests" / "StandardBundleCertificates.lean"
  let sb := sandbox / "standard-bodies"
  let material := #[(sb / "standard-bodies-input.json").toString,
    (sb / "standard-bodies-builtins.json").toString, (sb / "standard-bodies-operators.json").toString]
  let archivePath := sandbox / "Benitoite" / "Exchange" / "standard" / "bundle-certificates.json"
  let queries := out / s!"queries-{bundle}.json"
  let retried := out / s!"retried-{bundle}.json"
  let replayed := out / s!"replayed-{bundle}.json"
  let report := out / "retry-bundle.json"
  IO.FS.createDirAll out
  for f in [queries, retried, replayed, report] do
    if (← f.pathExists) then return (← fail s!"output already exists: {f}")
  let n := toString bundle
  match (← runLeanStep lake (#[test.toString, "queries", n] ++ material ++ #[queries.toString])
      queries "queries") with
  | some e => return (← fail e)
  | none => pure ()
  let run ← try
      pure (Except.ok (← runRetryBundleWith expectedStops solver queries retried))
    catch e => pure (Except.error (toString e))
  let run ← match run with
    | .ok r => pure r
    | .error e => return (← fail s!"retry: {e}")
  match (← runLeanStep lake
      (#[test.toString, "replay", n] ++ material ++ #[retried.toString, replayed.toString])
      replayed "replay") with
  | some e => return (← fail e)
  | none => pure ()
  let checked ← try
      let qdoc ← readFileStrict queries
      let deferred ← IO.ofExcept ((reqArr qdoc "deferred" "query").bind
        fun a => a.mapM fun j => j.getStr?)
      let actual ← IO.ofExcept (stopKeys deferred run.stops)
      let expected ← IO.ofExcept (archiveRetriedKeys (← readFileStrict archivePath) deferred)
      let fixedDoc ← readFileStrict replayed
      let mut fixed := 0
      for body in deferred do
        fixed := fixed + (← IO.ofExcept (fixedDoc.getObjValAs? (Array Json) body)).size
      pure (Except.ok (actual, expected, fixed))
    catch e => pure (Except.error (toString e))
  let (actual, expected, fixed) ← match checked with
    | .ok r => pure r
    | .error e => return (← fail s!"check: {e}")
  if actual != expected then
    return (← fail s!"stopped rows {actual} differ from the separately searched archive entries {expected}")
  writePretty report (Json.mkObj [
    ("ok", toJson true),
    ("bundle", toJson bundle),
    ("queryRows", toJson run.queryRows),
    ("priorityZero", toJson run.priorityZero),
    ("comparisonLimit", toJson initialLimit),
    ("searchLimit", toJson searchLimit),
    ("stops", Json.arr run.stops),
    ("stopKeys", toJson actual),
    ("archiveRetriedKeys", toJson expected),
    ("retried", Json.arr run.retried),
    ("boundedChecks", toJson (run.rows.filter (fun r => (r.getObjVal? "boundedCheck").toOption.isSome)).size),
    ("fixedCertificates", toJson fixed),
    ("counts", Json.mkObj [
      ("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ])
  IO.println s!"retry-bundle: bundle {bundle}: {run.queryRows} queries, {run.stops.size} stops searched again, {fixed} fixed certificates rechecked"
  return 0

/-- `runRetryBundleRealSteps` with every failure ending in exit 1: a thrown
    IO error (Lake that cannot be started, an output that cannot be written)
    ends the same way as a failed step. -/
def runRetryBundleReal (bundle : Nat) (solver : System.FilePath) (lake : String)
    (sandbox out : System.FilePath) : IO UInt32 := do
  try
    runRetryBundleRealSteps bundle solver lake sandbox out
  catch e =>
    IO.eprintln s!"retry-bundle: bundle {bundle}: {e}"
    return 1

-- ----------------------------------------------------------------------------
-- Self-test
-- ----------------------------------------------------------------------------

private def selfTestDir : IO System.FilePath := do
  match ← IO.getEnv "BENITOITE_FORMAL_TMP" with
  | some d =>
    if d.isEmpty then IO.FS.createTempDir else do
      let dir := System.FilePath.mk d / s!"retry-bundle-self-test-{← IO.monoNanosNow}"
      IO.FS.createDirAll dir
      pure dir
  | none => IO.FS.createTempDir

/-- Stand-in solvers that keep the solver's contract (one argument, the
    `rows` document on standard output, an empty document for an empty
    query) or break it, run through `runRetryBundleWith`. -/
def retrySolverSelfTest : IO (Array Json) := do
  let base ← selfTestDir
  try
    let cand := Json.mkObj [("bindingMode", toJson "related"), ("closeValues", toJson true),
      ("operatorRelations", toJson true)]
    let qrow (index prio : Nat) := Json.mkObj [("path", toJson [0, 0, 1]), ("index", toJson index),
      ("priority", toJson prio), ("candidate", cand), ("comparisonLimit", toJson (40960 : Nat)),
      ("goal", toJson "truth")]
    let query := Json.mkObj [("deferred", toJson ["fn:0"]), ("queryRows", Json.arr #[qrow 0 0, qrow 1 1])]
    let qfile := base / "queries.json"
    IO.FS.writeFile qfile (query.compress ++ "\n")
    -- The row that does not stop carries another initial limit.
    let otherLimitQuery := query.setObjVal! "queryRows"
      (Json.arr #[qrow 0 0, (qrow 1 1).setObjVal! "comparisonLimit" (toJson (40959 : Nat))])
    let otherLimitQfile := base / "queries-other-limit.json"
    IO.FS.writeFile otherLimitQfile (otherLimitQuery.compress ++ "\n")
    let resp (index prio : Nat) (status : String) (extra : List (String × Json) := []) :=
      Json.mkObj ([("path", toJson [0, 0, 1]), ("index", toJson index), ("priority", toJson prio),
        ("candidate", cand), ("status", toJson status), ("reason", Json.null),
        ("usedOperations", toJson (10 : Nat)), ("certificate", Json.null),
        ("actions", Json.arr #[])] ++ extra)
    let rowsDoc (rows : Array Json) := (Json.mkObj [("rows", Json.arr rows)]).compress
    let search := Json.mkObj [("work", Json.mkObj [("phase", toJson "search"), ("op", toJson "node")])]
    let check := Json.mkObj [("work", Json.mkObj [("phase", toJson "checkCertificate"), ("op", toJson "node")])]
    let create := Json.mkObj [("create", Json.mkObj [("cleanup", toJson "node")])]
    let destroy := Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (0 : Nat), toJson "node"])])]
    let acts := (Array.replicate 40958 search) ++ #[check, create, destroy]
    let initialNoStop := #[resp 0 0 "proved", resp 1 1 "unproved"]
    let stoppedFor (reason : String) := (resp 0 0 "stopped").setObjVal! "reason" (toJson reason)
    let initialStop := #[stoppedFor "comparisonStepsExhausted", resp 1 1 "unproved"]
    let initialOtherStop := #[stoppedFor "coefficientRepresentation", resp 1 1 "unproved"]
    let retryRow := (resp 0 0 "proved").setObjVal! "usedOperations" (toJson acts.size)
      |>.setObjVal! "certificate" (toJson "certificate")
      |>.setObjVal! "actions" (Json.arr acts)
    let file (name text : String) : IO String := do
      IO.FS.writeFile (base / name) (text ++ "\n")
      return (base / name).toString
    let initialNoStopF ← file "initial-no-stop.json" (rowsDoc initialNoStop)
    let initialStopF ← file "initial-stop.json" (rowsDoc initialStop)
    let initialOtherStopF ← file "initial-other-stop.json" (rowsDoc initialOtherStop)
    let retryF ← file "retry.json" (rowsDoc #[retryRow])
    let retryStoppedF ← file "retry-stopped.json" (rowsDoc #[retryRow.setObjVal! "status" (toJson "stopped")])
    let reversedF ← file "reversed.json" (rowsDoc initialNoStop.reverse)
    let checkedF ← file "checked.json" (rowsDoc #[(resp 0 0 "proved").setObjVal! "boundedCheck" Json.null, resp 1 1 "unproved"])
    let noRowsF ← file "no-rows.json" "{\"responses\":[]}"
    let emptyMark := base / "empty-called"
    let otherLimitMark := base / "other-limit-solver-called"
    let script (name initial : String) (exitCode : Nat := 0) (retry : String := retryF)
        (mark : Option System.FilePath := none) : IO System.FilePath := do
      let path := base / name
      IO.FS.writeFile path ("#!/bin/sh\n" ++
        (match mark with | some m => s!": > '{m}'\n" | none => "") ++
        "[ \"$#\" -eq 1 ] || exit 64\n" ++
        "case \"$(cat \"$1\")\" in\n" ++
        s!"  *'\"queryRows\":[]'*) : > '{emptyMark}'; echo '\{\"rows\":[]}' ;;\n" ++
        s!"  *'\"comparisonLimit\":250000'*) cat '{retry}' ;;\n" ++
        s!"  *) cat '{initial}' ;;\n" ++
        "esac\n" ++ s!"exit {exitCode}\n")
      IO.setAccessRights path { user := { read := true, write := true, execution := true } }
      return path
    let mut cases : Array Json := #[]
    -- Positive: no stop. The second call gets an empty query and answers an empty document.
    let solverOk ← script "solver-no-stop" initialNoStopF
    let r ← runRetryBundleWith 0 solverOk qfile (base / "out-no-stop.json")
    unless (← emptyMark.pathExists) do throw (IO.userError "stand-in solver was not called with the empty query")
    unless r.stops.isEmpty && r.rows == initialNoStop do
      throw (IO.userError "retry without stops changed the responses")
    cases := cases.push (Json.mkObj [("name", toJson "stand-in-solver-empty-retry"), ("kind", toJson "accept"),
      ("outputLen", toJson r.rows.size), ("reason", Json.null)])
    -- Positive: one stop, searched again at the separate limit.
    let solverStop ← script "solver-stop" initialStopF
    let r ← runRetryBundleWith 1 solverStop qfile (base / "out-stop.json")
    let bc ← IO.ofExcept (reqField r.rows[0]! "boundedCheck" "retried row")
    unless (bc.getObjValAs? Nat "usedOperations").toOption == some 3 &&
        r.rows[1]! == initialStop[1]! &&
        (r.rows[0]!.setObjVal! "boundedCheck" Json.null) == (initialStop[0]!.setObjVal! "boundedCheck" Json.null) do
      throw (IO.userError "retry with one stop attached an unexpected boundedCheck")
    cases := cases.push (Json.mkObj [("name", toJson "stand-in-solver-one-retry"), ("kind", toJson "accept"),
      ("outputLen", toJson r.rows.size), ("reason", Json.null)])
    -- The last two runs would pass without the initial-limit and stop-reason
    -- checks: their solvers answer every call, and each expects the stops
    -- the run would then search again.
    let negatives : List (String × System.FilePath × System.FilePath × Nat × String) := [
      ("solver-exits-non-zero", ← script "solver-exit" initialNoStopF 3, qfile, 0, "solver failed (exit 3)"),
      ("solver-output-without-rows", ← script "solver-no-rows" noRowsF, qfile, 0, "rows"),
      ("solver-keys-in-another-order", ← script "solver-reversed" reversedF, qfile, 0,
        "differ from the requested keys or order"),
      ("initial-response-with-bounded-check", ← script "solver-checked" checkedF, qfile, 0,
        "unexpected boundedCheck in the initial response"),
      ("stop-count-differs", ← script "solver-stop-2" initialStopF, qfile, 0, "expected 0 stops, got 1"),
      ("initial-limit-differs-on-a-row-that-does-not-stop",
        ← script "solver-other-limit" initialNoStopF (mark := some otherLimitMark),
        otherLimitQfile, 0, "unexpected initial comparisonLimit 40959"),
      ("priority-zero-stopped-for-another-reason", ← script "solver-other-stop" initialOtherStopF, qfile, 1,
        "unexpected stop reason coefficientRepresentation"),
      -- The separate search answers with a correct row except for its status.
      ("retried-query-stopped", ← script "solver-retry-stopped" initialStopF (retry := retryStoppedF), qfile, 1,
        "status=stopped")
    ]
    for (cname, solver, cqfile, stops, needle) in negatives do
      let out := base / s!"out-{cname}.json"
      let rejected ← try
          let _ ← runRetryBundleWith stops solver cqfile out
          pure none
        catch e => pure (some (toString e))
      match rejected with
      | none => throw (IO.userError s!"retry accepted a broken stand-in solver: {cname}")
      | some e =>
        if (e.splitOn needle).length < 2 then
          throw (IO.userError s!"{cname}: expected error containing '{needle}', got '{e}'")
        if (← out.pathExists) then
          throw (IO.userError s!"{cname}: a rejected retry wrote its output")
      cases := cases.push (Json.mkObj [("name", toJson cname), ("kind", toJson "reject"),
        ("outputLen", toJson (0 : Nat)), ("reason", toJson needle)])
    -- The initial limits are checked before the solver is called.
    if (← otherLimitMark.pathExists) then
      throw (IO.userError "the solver was called before the initial limit was rejected")
    -- The real retry ends with exit 1 when an IO operation throws: here its
    -- output directory would be under a regular file.
    let realOut := qfile / "real-out"
    let code ← runRetryBundleReal 1 solverOk "lake" base realOut
    unless code == 1 do
      throw (IO.userError s!"real retry with an output under a file exited {code}, expected 1")
    cases := cases.push (Json.mkObj [("name", toJson "real-retry-output-cannot-be-created"), ("kind", toJson "reject"),
      ("outputLen", toJson (0 : Nat)), ("reason", toJson "exit 1")])
    return cases
  finally
    if (← base.pathExists) then IO.FS.removeDirAll base

def runRetryBundleSelfTestDetailed : IO (Nat × Nat × Array Json) := do
  let search := Json.mkObj [("work", Json.mkObj [("phase", toJson "search"), ("op", toJson "node")])]
  let check := Json.mkObj [("work", Json.mkObj [("phase", toJson "checkCertificate"), ("op", toJson "node")])]
  let create := Json.mkObj [("create", Json.mkObj [("cleanup", toJson "node")])]
  let otherCreate := Json.mkObj [("create", Json.mkObj [("cleanup", toJson "key")])]
  let destroySearch := Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (0 : Nat), toJson "key"])])]
  let destroyCheck := Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (1 : Nat), toJson "node"])])]
  let actions := #[search, otherCreate, check, create, destroySearch, destroyCheck]
  let expected := #[check, create, Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (0 : Nat), toJson "node"])])]]
  let mut cases : Array Json := #[]
  match checkActions actions with
  | .ok actual =>
    if actual != expected then throw (IO.userError "certificate check trace differs")
    cases := cases.push (Json.mkObj [
      ("name", toJson "positive-check-trace"), ("kind", toJson "accept"),
      ("outputLen", toJson actual.size), ("output", Json.arr actual), ("reason", Json.null)
    ])
  | .error e => throw (IO.userError s!"checkActions positive case failed: {e}")
  let negatives : List (String × Array Json × String) := [
    ("different-work-phase", #[check, search], "different work phase"),
    ("tickets-still-live", actions.pop, "tickets still live"),
    ("ticket-cleanup-differs", actions.pop.push (Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (1 : Nat), toJson "key"])])]), "ticket cleanup differs"),
    ("missing-check-phase", #[search], "missing check phase")
  ]
  for (cname, bad, needle) in negatives do
    match checkActions bad with
    | .ok _ => throw (IO.userError s!"accepted invalid action trace: {needle}")
    | .error e =>
      if (e.splitOn needle).length < 2 then
        throw (IO.userError s!"expected error containing '{needle}', got '{e}'")
      cases := cases.push (Json.mkObj [
        ("name", toJson cname), ("kind", toJson "reject"),
        ("outputLen", toJson (0 : Nat)), ("reason", toJson needle)
      ])
  cases := cases ++ (← retrySolverSelfTest)
  let pos := (cases.filter fun c => (c.getObjValAs? String "kind").toOption == some "accept").size
  return (pos, cases.size - pos, cases)

def runRetryBundleSelfTest : IO (Nat × Nat) := do
  let (p, n, _) ← runRetryBundleSelfTestDetailed
  return (p, n)

/-- `retry-bundle` command entry point (self-test output JSON and exit
    code are decided here, so the stage key captures them). -/
def cliMainRetryBundle (args : List String) : IO UInt32 := do
  if cliHasFlag args "--self-test" then
    let (posN, negN, cases) ← runRetryBundleSelfTestDetailed
    if let some out ← cliOptAbsOpt args "--output" then
      writePretty out (Json.mkObj [
        ("ok", toJson true),
        ("positive", toJson posN),
        ("negative", toJson negN),
        ("cases", Json.arr cases),
        ("counts", Json.mkObj [
          ("matched", toJson (posN + negN)), ("mismatched", toJson (0 : Nat)),
          ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
          ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
        ])
      ])
    IO.println s!"retry-bundle self-test: {posN} positive and {negN} negative cases passed"
    return 0
  else if let some bStr := cliGetOpt args "--real" then
    let some b := bStr.toNat? | throw (IO.userError s!"bad bundle: {bStr}")
    let some solver := cliGetOpt args "--solver" | throw (IO.userError "missing --solver")
    let some lake := cliGetOpt args "--lake" | throw (IO.userError "missing --lake")
    runRetryBundleReal b (← toAbsPath solver) lake (← cliReqAbsOpt args "--sandbox")
      (← cliReqAbsOpt args "--output")
  else
    match args with
    | [bStr, solver, qf, out] =>
      let b ← match bStr.toNat? with | some n => pure n | none => throw (IO.userError s!"bad bundle: {bStr}")
      runRetryBundle b (← toAbsPath solver) (← toAbsPath qf) (← toAbsPath out)
    | _ => throw (IO.userError "retry-bundle requires --self-test, --real <bundle> --solver <bin> --lake <lake> --sandbox <dir> --output <dir>, or <bundle> <solver> <query> <output>")

end FormalPlan.Generators
