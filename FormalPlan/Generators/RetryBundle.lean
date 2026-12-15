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

namespace FormalPlan.Generators
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

-- ============================================================================
-- 2. retry-bundle & checkActions
-- ============================================================================

private def bundleExpectedCounts (bundle : Nat) : Option Nat :=
  match bundle with
  | 1 => some 12
  | 3 => some 1
  | 4 => some 11
  | _ => none

private def searchLimit : Nat := 250000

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
  return (1, negatives.length, cases)

def runRetryBundleSelfTest : IO (Nat × Nat) := do
  let (p, n, _) ← runRetryBundleSelfTestDetailed
  return (p, n)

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

def runRetryBundle (bundle : Nat) (solver queryFile outputFile : System.FilePath) : IO UInt32 := do
  let expectedStops ← match bundleExpectedCounts bundle with
    | some n => pure n
    | none => throw (IO.userError s!"unsupported bundle number: {bundle} (expected 1, 3, or 4)")
  let query ← readFileStrict queryFile
  let queryRows ← IO.ofExcept (reqArr query "queryRows" "query")
  let (qOrder, qByKey) ← IO.ofExcept (indexRetryRows queryRows)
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
  for i in [:queryRows.size] do
    let k := qOrder[i]!
    let qr := qByKey[k]!
    let orow := oByKey[k]!
    let qCand ← IO.ofExcept (reqField qr "candidate" "queryRow")
    let oCand ← IO.ofExcept (reqField orow "candidate" "responseRow")
    if canonical qCand != canonical oCand then
      throw (IO.userError s!"Rust response candidate differs from query for {k}")
    let prio ← IO.ofExcept (reqNat qr "priority" "queryRow")
    let status ← IO.ofExcept (reqStr orow "status" "responseRow")
    if prio == 0 && status == "stopped" then
      let origLim ← IO.ofExcept (reqNat qr "comparisonLimit" "queryRow")
      if origLim != 40960 then
        throw (IO.userError s!"unexpected original comparisonLimit: {origLim}")
      selected := selected.push (i, k, qr.setObjVal! "comparisonLimit" (toJson searchLimit))
  if selected.size != expectedStops then
    throw (IO.userError s!"bundle {bundle}: expected {expectedStops} stops, got {selected.size}")
  let tmpBase := outputFile.parent.getD (System.FilePath.mk ".")
  IO.FS.createDirAll tmpBase
  let tmpPath : System.FilePath := tmpBase / s!".benitoite-retry-{bundle}-{← IO.monoNanosNow}.tmp.json"
  try
    let retryDoc := query.setObjVal! "queryRows" (Json.arr (selected.map (fun (_, _, r) => r)))
    IO.FS.writeFile tmpPath (retryDoc.compress ++ "\n")
    let retried ← solve tmpPath
    let (rOrder, rByKey) ← IO.ofExcept (indexRetryRows retried)
    let selOrder := selected.map (fun (_, k, _) => k)
    if selOrder != rOrder then
      throw (IO.userError "separate search responses differ from the requested keys or order")
    let mut updated := origRows
    for j in [:selected.size] do
      let (origIdx, k, srow) := selected[j]!
      let rrow := rByKey[k]!
      let sCand ← IO.ofExcept (reqField srow "candidate" "selected")
      let rCand ← IO.ofExcept (reqField rrow "candidate" "retried")
      if canonical sCand != canonical rCand then
        throw (IO.userError s!"retried candidate mismatch for {k}")
      let st ← IO.ofExcept (reqStr rrow "status" "retried")
      if st != "proved" then throw (IO.userError s!"retried query {k} status={st}")
      let usedOps ← IO.ofExcept (reqNat rrow "usedOperations" "retried")
      let acts ← IO.ofExcept (reqArr rrow "actions" "retried")
      if !(40960 < usedOps && usedOps <= searchLimit) then
        throw (IO.userError s!"retried usedOperations {usedOps} out of (40960, {searchLimit}] for {k}")
      if usedOps != acts.size then
        throw (IO.userError s!"retried usedOperations {usedOps} != actions.size {acts.size} for {k}")
      let cert ← IO.ofExcept (reqField rrow "certificate" "retried")
      if cert.isNull then
        throw (IO.userError s!"retried certificate is null for {k}")
      let checked ← IO.ofExcept (checkActions acts)
      if checked.isEmpty || checked.size > 40960 then
        throw (IO.userError s!"check trace length {checked.size} out of bounds for {k}")
      let bc := Json.mkObj [
        ("certificate", cert),
        ("actions", Json.arr checked),
        ("usedOperations", toJson checked.size)
      ]
      updated := updated.set! origIdx (updated[origIdx]!.setObjVal! "boundedCheck" bc)
    IO.FS.writeFile outputFile ((Json.mkObj [("rows", Json.arr updated)]).compress ++ "\n")
  finally
    if (← tmpPath.pathExists) then IO.FS.removeFile tmpPath
  return 0



private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def cliGetMultiOpt (args : List String) (flag : String) : List String :=
  let rec go : List String → List String
    | k :: v :: rest => if k == flag then v :: go rest else go (v :: rest)
    | _ => []
  go args

private def cliReqAbsOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => toAbsPath (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

private def cliOptAbsOpt (args : List String) (flag : String) : IO (Option System.FilePath) := do
  match cliGetOpt args flag with
  | some p => pure (some (← toAbsPath (System.FilePath.mk p)))
  | none => pure none

private def cliOptNatStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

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
  else
    match args with
    | [bStr, solver, qf, out] =>
      let b ← match bStr.toNat? with | some n => pure n | none => throw (IO.userError s!"bad bundle: {bStr}")
      runRetryBundle b (← toAbsPath solver) (← toAbsPath qf) (← toAbsPath out)
    | _ => throw (IO.userError "retry-bundle requires --self-test or <bundle> <solver> <query> <output>")

end FormalPlan.Generators
