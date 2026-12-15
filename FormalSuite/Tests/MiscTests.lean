/-
Resource-trace v1 verification and P1-scope streaming memory regression tests
(the `resource_trace.lean` wrapper plus the named-final checks).
-/
import Lean.Data.Json
import Benitoite.Exchange.ResourceTraceCheck
import Benitoite.Interval.UniqueJson
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalSuite.Harness
import FormalSuite.Exchange.P1Scope
import FormalSuite.Exchange.Named
import FormalSuite.Exchange.Range
import FormalSuite.Exchange.Expectations
import FormalSuite.Exchange.Group3Programs
import FormalSuite.Exchange.Group4Range
import FormalSuite.Proof.SurfaceExchange
import FormalSuite.Interval.Vm

namespace FormalSuite.Tests.MiscTests
open Lean
open Benitoite.Release.Refinement.ResourceTraceCheck
open Benitoite.Interval.Exchange
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalSuite.Harness
open FormalSuite.Exchange.P1Scope

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"[misc-tests] {label}: assertion failed")

/-- Check a single raw resource-trace JSON string matching `tests/resource_trace.lean`:
    parse/decode errors -> `(2, e, 0)`, trace verification errors -> `(1, name ++ ": " ++ e, 0)`,
    accepted -> `(0, name, rows.length)`. -/
def checkTraceRawDetailed (raw : String) : (Nat × String × Nat) :=
  match UniqueJson.parse raw >>= decodeInput with
  | .error e => (2, e, 0)
  | .ok inp =>
    match checkResourceTrace inp with
    | .error e => (1, s!"{inp.name}: {e}", 0)
    | .ok _ => (0, inp.name, inp.rows.length)

/-- Check a single raw resource-trace JSON string via `UniqueJson.parse >>= decodeInput >>= checkResourceTrace`. -/
def checkTraceRaw (raw : String) : Except String Nat := do
  let j ← UniqueJson.parse raw
  let inp ← decodeInput j
  let _ ← checkResourceTrace inp
  return inp.rows.length

private partial def setJsonPath (j : Json) (path : List String) (v : Json) : Except String Json :=
  match path with
  | [] => .ok v
  | [k] =>
    if let some idx := k.toNat? then
      match j with
      | .arr xs => if idx < xs.size then .ok (.arr (xs.set! idx v)) else throw "index OOB"
      | _ => throw "expected arr"
    else
      match j with
      | .obj _ => .ok (j.setObjVal! k v)
      | _ => throw "expected obj"
  | k :: rest =>
    if let some idx := k.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then do return .arr (xs.set! idx (← setJsonPath xs[idx]! rest v))
        else throw "index OOB"
      | _ => throw "expected arr"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j k "setJsonPath"
        return j.setObjVal! k (← setJsonPath cur rest v)
      | _ => throw "expected obj"

private partial def delJsonPath (j : Json) (path : List String) (delKey : String) : Except String Json :=
  match path with
  | [] => do
    let kvs ← j.getObj?
    return Json.mkObj (kvs.toArray.toList.filter (·.1 != delKey))
  | k :: rest =>
    if let some idx := k.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then do return .arr (xs.set! idx (← delJsonPath xs[idx]! rest delKey))
        else throw "index OOB"
      | _ => throw "expected arr"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j k "delJsonPath"
        return j.setObjVal! k (← delJsonPath cur rest delKey)
      | _ => throw "expected obj"

/-- Full `resource-compare` stage:
    verifies all 3 real traces (`file-reader`, `file-writer`, `http-exchange`) with exact row counts
    AND all 23 mutations (22 structural/semantic mutations + `duplicate-version.json`) with exact
    rejection layer (`code == 1` vs `code == 2`) and message substring. -/
def runResourceTraceDir (tracesDir : System.FilePath) (outReport? : Option System.FilePath := none) : IO UInt32 := do
  let expectedCases : List (String × Nat) := [("file-reader", 4), ("file-writer", 7), ("http-exchange", 4)]
  let mut rawMap : Std.HashMap String String := {}
  let mut jsonMap : Std.HashMap String Json := {}
  let mut casesOut : Array Json := #[]
  let mut maxCode : Nat := 0
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  -- 1. Verify the 3 real positive traces
  for (name, expRows) in expectedCases do
    let path := tracesDir / s!"{name}.json"
    if !(← path.pathExists) then
      throw (IO.userError s!"resource-compare: missing trace file {path}")
    let raw ← IO.FS.readFile path
    let (_, sha) ← hashFile path
    let j ← IO.ofExcept (parseStrict raw)
    rawMap := rawMap.insert name raw
    jsonMap := jsonMap.insert name j
    let (code, msg, rows) := checkTraceRawDetailed raw
    maxCode := max maxCode code
    let ok := code == 0 && rows == expRows && msg == name
    if ok then matched := matched + 1 else mismatched := mismatched + 1
    casesOut := casesOut.push (Json.mkObj [
      ("path", toJson s!"{name}.json"), ("code", toJson code), ("message", toJson msg),
      ("rows", toJson rows), ("sha256", toJson sha)
    ])
  -- 2. Verify all 22 mutations from `MUTATIONS`
  let mutations : List (String × String × List String × Option Json × Nat × String) := [
    ("version", "file-reader", ["version"], some (toJson "resource-trace-v0"), 2, "unsupported resource trace version"),
    ("empty", "file-reader", ["rows"], some (Json.arr #[]), 1, "empty trace"),
    ("missing-event", "file-reader", ["rows", "0", "event"], none, 2, "expected precisely"),
    ("sequence", "file-reader", ["rows", "1", "seq"], some (toJson (0 : Nat)), 1, "row 1:"),
    ("issued-id", "file-reader", ["rows", "0", "result", "detail"], some (toJson (1 : Nat)), 1, "row 0:"),
    ("issued-again", "file-reader", ["rows", "1", "id"], some (toJson (1 : Nat)), 1, "row 1: unknown resource ID"),
    ("before", "file-reader", ["rows", "2", "before", "closed"], some (toJson false), 1, "row 2:"),
    ("kind", "file-reader", ["rows", "1", "kind"], some (toJson "automatic"), 1, "row 1:"),
    ("drop-explicit", "file-reader", ["rows", "2", "event"], some (toJson "none"), 1, "row 2:"),
    ("invent-automatic", "file-reader", ["rows", "3", "event"], some (toJson "release"), 1, "row 3:"),
    ("second-release", "file-reader", ["rows", "3", "releaseStarted"], some (toJson true), 1, "row 3:"),
    ("target", "file-reader", ["rows", "0", "targets"], some (toJson #["other.txt"]), 1, "row 0:"),
    ("release-kind", "file-reader", ["rows", "3", "key"], some (toJson "File.Handle"), 1, "row 3:"),
    ("lost-writer-failure", "file-writer", ["rows", "0", "after", "failure"], some Json.null, 1, "row 0:"),
    ("changed-writer-failure", "file-writer", ["rows", "1", "result", "detail"], some (toJson "new failure"), 1, "row 1:"),
    ("close-lost-writer-failure", "file-writer", ["rows", "4", "result", "detail"], some (toJson "new failure"), 1, "row 4:"),
    ("flush-omitted-release", "file-writer", ["rows", "6", "releaseStarted"], some (toJson false), 1, "row 6:"),
    ("writer-wrong-target", "file-writer", ["rows", "2", "targets"], some (toJson #["readonly"]), 1, "row 2:"),
    ("http-phase", "http-exchange", ["rows", "0", "after", "responded"], some (toJson false), 1, "row 0:"),
    ("http-request", "http-exchange", ["rows", "0", "after", "request", "path"], some (toJson "/other"), 1, "row 0:"),
    ("wrong-second-response", "http-exchange", ["rows", "1", "result", "detail"], some (toJson "releasedExchangeUsed"), 1, "row 1:"),
    ("wrong-released-response", "http-exchange", ["rows", "3", "result", "detail"], some (toJson "responseSentTwice"), 1, "row 3:")
  ]
  for (mName, srcName, pathParts, val?, expCode, expMsg) in mutations do
    let baseJ := jsonMap[srcName]!
    let altered ← match val? with
      | none =>
        let parentPath := pathParts.dropLast
        let delKey := pathParts.getLast!
        IO.ofExcept (delJsonPath baseJ parentPath delKey)
      | some v =>
        IO.ofExcept (setJsonPath baseJ pathParts v)
    let rawMut := altered.compress
    let sha := hashString rawMut
    let (code, msg, rows) := checkTraceRawDetailed rawMut
    maxCode := max maxCode code
    let ok := code == expCode && rows == 0 && (msg.splitOn expMsg).length > 1
    if ok then matched := matched + 1 else mismatched := mismatched + 1
    casesOut := casesOut.push (Json.mkObj [
      ("path", toJson s!"{mName}.json"), ("code", toJson code), ("message", toJson msg),
      ("rows", toJson rows), ("sha256", toJson sha)
    ])
  -- 3. Verify `duplicate-version.json` mutation
  let readerRaw := rawMap["file-reader"]!
  let dupRaw := "{\"version\":\"resource-trace-v0\"," ++ (readerRaw.drop 1).toString
  let (dCode, dMsg, dRows) := checkTraceRawDetailed dupRaw
  maxCode := max maxCode dCode
  let dupOk := dCode == 2 && dRows == 0 && (dMsg.splitOn "duplicate JSON field: version").length > 1
  if dupOk then matched := matched + 1 else mismatched := mismatched + 1
  casesOut := casesOut.push (Json.mkObj [
    ("path", toJson "duplicate-version.json"), ("code", toJson dCode), ("message", toJson dMsg),
    ("rows", toJson dRows), ("sha256", toJson (hashString dupRaw))
  ])
  let okAll := mismatched == 0 && maxCode == 2 && matched == expectedCases.length + mutations.length + 1
  if let some out := outReport? then
    if let some p := out.parent then IO.FS.createDirAll p
    writePretty out (Json.mkObj [
      ("version", toJson "resource-trace-v1"),
      ("readerExit", toJson maxCode),
      ("cases", Json.arr casesOut),
      ("counts", Json.mkObj [
        ("matched", toJson matched), ("mismatched", toJson mismatched),
        ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
        ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
      ])
    ])
  IO.println s!"{expectedCases.length} traces, 15 rows accepted; {mutations.length + 1} mutations rejected (matched={matched}, mismatched={mismatched})"
  return if okAll then 0 else 1

/-- Independent resource-trace positive + negative mutation suite (all in-process, zero temp files!). -/
private def testResourceTraceSuite (env : SuiteEnv) : IO Nat := do
  let dir := env.roots.formal / "tests" / "resource_trace_v1"
  let mut checks : Nat := 0
  for name in ["file-reader.json", "file-writer.json", "http-exchange.json"] do
    let raw ← IO.FS.readFile (dir / name)
    match checkTraceRaw raw with
    | .ok rowCount =>
      assertTrue s!"resource_trace {name} non-empty rows" (rowCount > 0)
      checks := checks + 1
    | .error e => throw (IO.userError s!"resource_trace {name} failed: {e}")
    -- Negative 1: duplicate version key in raw JSON rejected
    let dupRaw := raw.replace "\"version\":" "\"version\":1,\"version\":"
    match checkTraceRaw dupRaw with
    | .ok _ => throw (IO.userError s!"resource_trace {name}: duplicate key not rejected")
    | .error _ => checks := checks + 1
    -- Negative 2: wrong version (2) rejected
    let j ← IO.ofExcept (parseStrict raw)
    let badVer := (j.setObjVal! "version" (toJson (2 : Nat))).compress
    match checkTraceRaw badVer with
    | .ok _ => throw (IO.userError s!"resource_trace {name}: bad version not rejected")
    | .error _ => checks := checks + 1
    -- Negative 3: empty events rejected
    let badEv := (j.setObjVal! "events" (Json.arr #[])).compress
    match checkTraceRaw badEv with
    | .ok _ => throw (IO.userError s!"resource_trace {name}: empty events not rejected")
    | .error _ => checks := checks + 1
  return checks

/-- Self-tests for `program-desugar` manifest count gate (excluded array truthiness + exact field sets). -/
private def testProgramDesugarGateSuite : IO Nat := do
  let mkEntry (grp nm : String) (defs : Nat) (excl : Json) (scopes : Json) : Json :=
    Json.mkObj [("group", Json.str grp), ("name", Json.str nm), ("definitions", toJson defs),
                ("excluded", excl), ("scopes", scopes)]
  let programs : Array Json := #[
    mkEntry "golden" "ok.bnt" 3 (Json.arr #[]) (Json.mkObj [("inScope", toJson (3 : Nat))]),
    mkEntry "golden" "rej.bnt" 0 (Json.arr #[Json.str "Some(E0501)"]) (Json.mkObj []),
    mkEntry "golden" "p1.bnt" 2 Json.null (Json.mkObj [("inScope", toJson (2 : Nat))]),
    mkEntry "random" "r0.bnt" 4 (Json.arr #[]) (Json.mkObj [("inScope", toJson (4 : Nat))])
  ]
  let removed : Std.HashMap String (Array String) :=
    ({} : Std.HashMap String (Array String)).insert "golden\x00p1.bnt" #["Task.all"]
  let mkRep (gm gmis go ge : Nat) (gProgExtra : List (String × Json) := []) (omitExcl : Bool := false) : Json :=
    let baseGProg : List (String × Json) :=
      [("matched", toJson gm), ("mismatched", toJson gmis), ("outside", toJson go)] ++
      (if omitExcl then [] else [("excluded", toJson ge)]) ++ gProgExtra
    Json.mkObj [
      ("mismatches", Json.arr #[]),
      ("golden", Json.mkObj [
        ("programs", Json.mkObj baseGProg),
        ("definitions", Json.mkObj [("matched", toJson (3 : Nat)), ("mismatched", toJson (0 : Nat)),
                                    ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
      ]),
      ("random", Json.mkObj [
        ("programs", Json.mkObj [("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)),
                                 ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]),
        ("definitions", Json.mkObj [("matched", toJson (4 : Nat)), ("mismatched", toJson (0 : Nat)),
                                    ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
      ])
    ]
  -- 1. Positive: exact match with non-empty excluded array counted as excluded=1, p1Outside as outside=1
  let (expJ, _, err1?) ← IO.ofExcept (FormalSuite.Exchange.Group3Programs.evaluateProgramDesugarGate (mkRep 1 0 0 1) programs removed)
  assertTrue "program-desugar positive synthetic manifest passes" err1?.isNone
  let gExpProg ← IO.ofExcept ((← IO.ofExcept (expJ.getObjVal? "golden")).getObjVal? "programs")
  assertTrue "program-desugar expected golden excluded == 1" ((gExpProg.getObjValAs? Nat "excluded").toOption == some 1)
  assertTrue "program-desugar expected golden outside == 1" ((gExpProg.getObjValAs? Nat "outside").toOption == some 1)
  -- 2. Negative: matched off by 1 fails gate
  let (_, _, err2?) ← IO.ofExcept (FormalSuite.Exchange.Group3Programs.evaluateProgramDesugarGate (mkRep 2 0 0 1) programs removed)
  assertTrue "program-desugar negative matched off-by-1 rejected" err2?.isSome
  -- 3. Negative: missing `excluded` field fails strict exact-keys check
  match FormalSuite.Exchange.Group3Programs.evaluateProgramDesugarGate (mkRep 1 0 0 1 [] true) programs removed with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] program-desugar accepted report missing excluded key")
  -- 4. Negative: extra unexpected field fails strict exact-keys check
  match FormalSuite.Exchange.Group3Programs.evaluateProgramDesugarGate (mkRep 1 0 0 1 [("extra", toJson (0 : Nat))] false) programs removed with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] program-desugar accepted report with extra key")
  return 6

/-- Self-tests for proof-exchange strict verifiers (`checkQueryLimitsStrict`, `verifyRoundComparisonStops`,
    `verifyProofDispositions`, `verifyProofRunFromDisk`, `verifyBatchCountsFromOutcomes`,
    `validateProofReportHeader`, `validateRoundState`). -/
private def testSurfaceExchangeVerificationSuite (env : SuiteEnv) : IO Nat := do
  let bodyLim : FormalSuite.Proof.SurfaceExchange.BodyLimits := {
    functions := #[some 73]
    implCount := 0
  }
  let mkQuery (prod cmp : Nat) (mode : String := "related") : Json :=
    Json.mkObj [
      ("path", Json.arr #[toJson (0 : Nat), toJson (0 : Nat), toJson (1 : Nat), toJson (0 : Nat)]),
      ("index", toJson (0 : Nat)),
      ("candidate", Json.mkObj [("bindingMode", Json.str mode), ("closeValues", Json.bool true), ("operatorRelations", Json.bool true)]),
      ("premises", Json.arr #[]),
      ("goal", Json.str "0 <= v0"),
      ("sorts", Json.arr #[Json.str "integer"]),
      ("productionLimit", toJson prod),
      ("comparisonLimit", toJson cmp)
    ]
  -- 1. Positive query limit check
  IO.ofExcept (FormalSuite.Proof.SurfaceExchange.checkQueryLimitsStrict #[mkQuery 73 730] 10 bodyLim 100000)
  -- 2. Negative: comparisonLimit off by 1 rejected
  match FormalSuite.Proof.SurfaceExchange.checkQueryLimitsStrict #[mkQuery 73 731] 10 bodyLim 100000 with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] checkQueryLimitsStrict accepted comparisonLimit off by 1")
  -- 3. Negative: productionLimit differing from body effectiveProofSteps rejected
  match FormalSuite.Proof.SurfaceExchange.checkQueryLimitsStrict #[mkQuery 74 740] 10 bodyLim 100000 with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] checkQueryLimitsStrict accepted mismatched productionLimit")
  -- 4a. Negative: required selected candidate comparison-limit exhaustion rejected
  let q0 := mkQuery 73 730 "related"
  let qOther := mkQuery 73 730 "ordinary"
  let pk0 ← IO.ofExcept (FormalSuite.Proof.SurfaceExchange.queryPairKey q0)
  let pkOther ← IO.ofExcept (FormalSuite.Proof.SurfaceExchange.queryPairKey qOther)
  let issEx := Json.mkObj [("observations", Json.arr #[
    Json.mkObj [("query", q0), ("obligation", Json.str "required")],
    Json.mkObj [("query", qOther), ("obligation", Json.str "required")]
  ])]
  let qDoc := Json.mkObj [("queryRows", Json.arr #[q0, qOther])]
  let exhOut : FormalSuite.Proof.SurfaceExchange.AnsweredOutcome := {
    pairKey := pk0, status := "comparisonStepsExhausted", usedOperations := some 730, productionLimit := 73
  }
  let candRelated := Json.mkObj [("bindingMode", Json.str "related"), ("closeValues", Json.bool true), ("operatorRelations", Json.bool true)]
  let candOrdinary := Json.mkObj [("bindingMode", Json.str "ordinary"), ("closeValues", Json.bool true), ("operatorRelations", Json.bool true)]
  match FormalSuite.Proof.SurfaceExchange.verifyRoundComparisonStops 1 issEx qDoc #[exhOut] (some (canonical candRelated)) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] verifyRoundComparisonStops accepted required selected candidate stop")
  -- 4b. Positive: required non-selected candidate comparison-limit exhaustion ALLOWED when another candidate is uniquely selected
  let recheckSelected := Json.mkObj [
    ("stage", Json.str "rechecked"), ("reason", Json.null),
    ("tableTrials", Json.arr #[
      Json.mkObj [("candidate", candRelated), ("tried", Json.bool true), ("accepted", Json.bool true)],
      Json.mkObj [("candidate", candOrdinary), ("tried", Json.bool true), ("accepted", Json.bool false)]
    ])
  ]
  let selCand? := FormalSuite.Proof.SurfaceExchange.uniqueSelectedCandidate recheckSelected
  assertTrue "uniqueSelectedCandidate selects uniquely accepted tried candidate" (selCand? == some (canonical candRelated))
  let exhOther : FormalSuite.Proof.SurfaceExchange.AnsweredOutcome := {
    pairKey := pkOther, status := "comparisonStepsExhausted", usedOperations := some 730, productionLimit := 73
  }
  let okExh ← IO.ofExcept (FormalSuite.Proof.SurfaceExchange.verifyRoundComparisonStops 1 issEx qDoc #[exhOther] selCand?)
  assertTrue "non-selected candidate required stop allowed and recorded" (okExh.contains (1, pkOther))
  -- 5. Negative: missing disposition in final `responses` rejected
  let srcs : Std.HashMap (Nat × String) (String × Option Nat) :=
    ({} : Std.HashMap (Nat × String) (String × Option Nat)).insert (1, pk0) ("proved", some 2)
  let emptyRecheck := Json.mkObj [
    ("stage", Json.str "rechecked"), ("reason", Json.null), ("nextRound", Json.null),
    ("responses", Json.arr #[]), ("rejectedCertificates", Json.arr #[]),
    ("aboveProductionLimit", Json.arr #[]), ("comparisonLimitExceeded", Json.arr #[]),
    ("observations", Json.arr #[])
  ]
  match FormalSuite.Proof.SurfaceExchange.verifyProofDispositions emptyRecheck #[q0] #[{ pairKey := pk0, status := "proved", usedOperations := some 2, productionLimit := 73 }] srcs {} true none with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] verifyProofDispositions accepted missing response disposition")
  -- 6. Real disk re-read positive & negative (`verifyProofRunFromDisk`)
  let tmpDisk ← workspaceTmpDir env.roots "proof-disk-verify"
  try
    let origEntry := Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]
    let basis := Json.mkObj [("entry", origEntry)]
    let qFile := tmpDisk / "queries-1.json"
    let rFile := tmpDisk / "responses-1.json"
    let issFile := tmpDisk / "issued-0.json"
    let certFile := tmpDisk / "certificates-1.json"
    let recFile := tmpDisk / "recheck-1.json"
    let qDiskDoc := Json.mkObj [
      ("version", toJson (1 : Nat)), ("basis", basis), ("round", toJson (1 : Nat)),
      ("queryRows", Json.arr #[q0])
    ]
    writePretty qFile qDiskDoc
    let (_, qDiskSha) ← hashFile qFile
    let rDiskDoc := Json.mkObj [
      ("version", toJson (1 : Nat)), ("basis", basis), ("round", toJson (1 : Nat)),
      ("queriesSha256", Json.str qDiskSha),
      ("responses", Json.arr #[Json.mkObj [
        ("path", Json.arr #[toJson (0 : Nat), toJson (0 : Nat), toJson (1 : Nat), toJson (0 : Nat)]),
        ("index", toJson (0 : Nat)), ("candidate", candRelated),
        ("status", Json.str "proved"), ("reason", Json.null),
        ("usedOperations", toJson (2 : Nat)), ("certificate", Json.mkObj [("use", Json.mkObj [("index", toJson (0 : Nat))])]),
        ("actions", Json.arr #[Json.mkObj [], Json.mkObj []])
      ]])
    ]
    writePretty rFile rDiskDoc
    let (_, rDiskSha) ← hashFile rFile
    let issDoc := Json.mkObj [
      ("group", Json.str "golden"), ("input", Json.str "probe.bnt"), ("definition", Json.null),
      ("proofExchange", Json.mkObj [
        ("basis", basis), ("stage", Json.str "collected"), ("reason", Json.null),
        ("nextRound", toJson (1 : Nat)),
        ("observations", Json.arr #[Json.mkObj [("query", q0), ("obligation", Json.str "required")]])
      ])
    ]
    writePretty issFile issDoc
    let (_, issDiskSha) ← hashFile issFile
    let certDoc := Json.mkObj [("logicCertificates", Json.arr #[])]
    writePretty certFile certDoc
    let (_, certDiskSha) ← hashFile certFile
    let dispRow := Json.mkObj [
      ("path", Json.arr #[toJson (0 : Nat), toJson (0 : Nat), toJson (1 : Nat), toJson (0 : Nat)]),
      ("index", toJson (0 : Nat)), ("candidate", candRelated),
      ("query", q0), ("round", toJson (1 : Nat)), ("status", Json.str "used"), ("usedOperations", toJson (2 : Nat))
    ]
    let goodRecheck := Json.mkObj [
      ("basis", basis), ("stage", Json.str "rechecked"), ("reason", Json.null),
      ("round", toJson (1 : Nat)), ("nextRound", Json.null),
      ("responses", Json.arr #[dispRow]), ("rejectedCertificates", Json.arr #[]),
      ("aboveProductionLimit", Json.arr #[]), ("comparisonLimitExceeded", Json.arr #[]),
      ("observations", Json.arr #[])
    ]
    let recDoc := Json.mkObj [
      ("group", Json.str "golden"), ("input", Json.str "probe.bnt"), ("definition", Json.null),
      ("proofExchange", goodRecheck)
    ]
    writePretty recFile recDoc
    let (_, recDiskSha) ← hashFile recFile
    let inCycleAss ← IO.ofExcept (FormalSuite.Proof.SurfaceExchange.computeProofAssessment
      #[q0] #[{ pairKey := pk0, status := "proved", usedOperations := some 2, productionLimit := 73 }] goodRecheck none true)
    let runObj : FormalSuite.Proof.SurfaceExchange.AnswerRun := {
      tag := canonical origEntry
      basis := basis
      rounds := #[{
        round := 1, queriesPath := qFile, responsesPath := rFile,
        queriesSha256 := qDiskSha, responsesSha256 := rDiskSha,
        certificatesPath := some certFile, certificatesSha256 := certDiskSha,
        recheckPath := some recFile, recheckSha256 := recDiskSha,
        issuedPath := some issFile, issuedSha256 := issDiskSha
      }]
      finalReportPath := recFile
    }
    -- 6a. Positive disk re-read passes
    let (diskAss, _) ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false inCycleAss
    assertTrue "disk recomputed assessment needed == 1" ((diskAss.getObjValAs? Nat "needed").toOption == some 1)
    -- 6b. Negative: tampering response file on disk is caught by SHA check
    IO.FS.writeFile rFile ((← IO.FS.readFile rFile) ++ " ")
    let mut errSha := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false inCycleAss
    catch e => errSha := toString e
    assertTrue s!"verifyProofRunFromDisk rejects tampered disk response artifact (got '{errSha}')" ((errSha.splitOn "response").length > 1 && (errSha.splitOn "SHA-256").length > 1)
    -- 6c. Negative: mismatched in-cycle assessment rejected through real `verifyProofRunFromDisk`
    writePretty rFile rDiskDoc
    let badInCycle := inCycleAss.setObjVal! "needed" (toJson (99 : Nat))
    let mut errAss := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false badInCycle
    catch e => errAss := toString e
    assertTrue s!"verifyProofRunFromDisk rejects mismatched in-cycle assessment (got '{errAss}')" ((errAss.splitOn "assessment").length > 1)
    -- 6d. Negative: tampering certificate snapshot on disk caught by SHA check
    IO.FS.writeFile certFile ((← IO.FS.readFile certFile) ++ " ")
    let mut errCertSha := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false inCycleAss
    catch e => errCertSha := toString e
    assertTrue s!"verifyProofRunFromDisk rejects tampered certificate snapshot (got '{errCertSha}')" ((errCertSha.splitOn "certificate snapshot SHA-256").length > 1)
    writePretty certFile certDoc
    -- 6e. Negative: tampering recheck report on disk caught by SHA check
    IO.FS.writeFile recFile ((← IO.FS.readFile recFile) ++ " ")
    let mut errRecSha := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false inCycleAss
    catch e => errRecSha := toString e
    assertTrue s!"verifyProofRunFromDisk rejects tampered recheck report (got '{errRecSha}')" ((errRecSha.splitOn "recheck report SHA-256").length > 1)
    writePretty recFile recDoc
    -- 6f. Negative: tampering issuance report on disk caught by SHA check
    IO.FS.writeFile issFile ((← IO.FS.readFile issFile) ++ " ")
    let mut errIssSha := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk runObj goodRecheck {} "golden" "probe.bnt" false inCycleAss
    catch e => errIssSha := toString e
    assertTrue s!"verifyProofRunFromDisk rejects tampered issuance report (got '{errIssSha}')" ((errIssSha.splitOn "issuance report SHA-256").length > 1)
    -- 6g. Negative: issuance report with wrong stage or wrong nextRound rejected even with matching SHA
    let badIssDoc := Json.mkObj [
      ("group", Json.str "golden"), ("input", Json.str "probe.bnt"), ("definition", Json.null),
      ("proofExchange", Json.mkObj [
        ("basis", basis), ("stage", Json.str "rechecked"), ("reason", Json.null),
        ("nextRound", toJson (1 : Nat)),
        ("observations", Json.arr #[Json.mkObj [("query", q0), ("obligation", Json.str "required")]])
      ])
    ]
    writePretty issFile badIssDoc
    let (_, badIssSha) ← hashFile issFile
    let badIssRun : FormalSuite.Proof.SurfaceExchange.AnswerRun :=
      { runObj with rounds := #[{ runObj.rounds[0]! with issuedSha256 := badIssSha }] }
    let mut errIssStage := ""
    try
      let _ ← FormalSuite.Proof.SurfaceExchange.verifyProofRunFromDisk badIssRun goodRecheck {} "golden" "probe.bnt" false inCycleAss
    catch e => errIssStage := toString e
    assertTrue s!"verifyProofRunFromDisk rejects issuance stage != collected (got '{errIssStage}')" ((errIssStage.splitOn "invalid issuance report").length > 1)
    -- 6h. Positive: candidateKeyVariants counts same (path, index) with distinct contexts across candidates
    let qVar := qOther.setObjVal! "premises" (Json.arr #[Json.str "p1"])
    let multiAss ← IO.ofExcept (FormalSuite.Proof.SurfaceExchange.computeProofAssessment #[q0, qVar] #[] emptyRecheck none true)
    assertTrue "computeProofAssessment accumulates needed == 2 across multiple queries"
      ((multiAss.getObjValAs? Nat "needed").toOption == some 2)
    assertTrue "computeProofAssessment detects candidateKeyVariants == 1"
      ((multiAss.getObjValAs? Nat "candidateKeyVariants").toOption == some 1)
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmpDisk.toString] }
  -- 7. Batch row shape & counts negatives
  let validChk := Json.mkObj [
    ("status", Json.str "accepted"), ("phase", Json.str "requiredCheck"),
    ("code", Json.null), ("location", Json.null), ("reason", Json.null)
  ]
  let badCountsBatch := Json.mkObj [
    ("counts", Json.mkObj [("matched", toJson (2 : Nat)), ("mismatched", toJson (0 : Nat)),
      ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)),
      ("tailMatchNormalized", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]),
    ("outcomes", Json.arr #[Json.mkObj [
      ("category", Json.str "matched"), ("unconvertiblePrims", Json.arr #[]), ("check", validChk)
    ]])
  ]
  match FormalSuite.Proof.SurfaceExchange.verifyBatchCountsFromOutcomes badCountsBatch with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] verifyBatchCountsFromOutcomes accepted mismatched batch counts")
  -- 7b. Negative: `{"category":"matched","check":null}` rejected
  let nullChkBatch := Json.mkObj [
    ("counts", Json.mkObj [("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)),
      ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)),
      ("tailMatchNormalized", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]),
    ("outcomes", Json.arr #[Json.mkObj [
      ("category", Json.str "matched"), ("unconvertiblePrims", Json.arr #[]), ("check", Json.null)
    ]])
  ]
  match FormalSuite.Proof.SurfaceExchange.verifyBatchCountsFromOutcomes nullChkBatch with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] verifyBatchCountsFromOutcomes accepted matched row with null check")
  -- 7c. Negative: accepted check with phase="typing" rejected
  let badPhaseBatch := Json.mkObj [
    ("counts", Json.mkObj [("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)),
      ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)),
      ("tailMatchNormalized", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]),
    ("outcomes", Json.arr #[Json.mkObj [
      ("category", Json.str "matched"), ("unconvertiblePrims", Json.arr #[]),
      ("check", validChk.setObjVal! "phase" (Json.str "typing"))
    ]])
  ]
  match FormalSuite.Proof.SurfaceExchange.verifyBatchCountsFromOutcomes badPhaseBatch with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] verifyBatchCountsFromOutcomes accepted accepted check with typing phase")
  -- 8. Report top-level header negatives (`validateProofReportHeader`)
  let badSingleHdr := Json.mkObj [
    ("group", Json.str "golden"), ("input", Json.str "a.bnt"), ("definition", Json.str "fn:0"),
    ("proofExchange", Json.mkObj [("basis", Json.mkObj [("entry", Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")])])])
  ]
  match FormalSuite.Proof.SurfaceExchange.validateProofReportHeader badSingleHdr "golden" "a.bnt" false with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] validateProofReportHeader accepted non-null definition in strict report")
  let badBatchHdr := Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("inputKeys", Json.arr #[Json.mkObj [("group", Json.str "golden"), ("input", Json.str "a.bnt")]]),
    ("inputOutcomes", Json.arr #[Json.mkObj [("status", Json.str "checked")]]),
    ("preparationErrors", Json.arr #[]), ("tailMatchAgrees", Json.bool true), ("outcomes", Json.arr #[Json.mkObj []])
  ]
  match FormalSuite.Proof.SurfaceExchange.validateProofReportHeader badBatchHdr "golden" "a.bnt" true with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] validateProofReportHeader accepted batch report version != 2")
  -- 9. Round-state transition negatives (`validateRoundState`)
  let peCollected := Json.mkObj [("stage", Json.str "collected"), ("nextRound", Json.null)]
  match FormalSuite.Proof.SurfaceExchange.validateRoundState peCollected true 0 true 0 none true false with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] validateRoundState accepted batch round-0 ending in collected when original present")
  let peEmptyBatch := Json.mkObj [("stage", Json.str "collected"), ("nextRound", toJson (1 : Nat))]
  match FormalSuite.Proof.SurfaceExchange.validateRoundState peEmptyBatch true 0 false 0 (some 1) true false with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] validateRoundState accepted empty proof round in batch mode")
  let peBadNext := Json.mkObj [("stage", Json.str "collected"), ("nextRound", toJson (2 : Nat))]
  match FormalSuite.Proof.SurfaceExchange.validateRoundState peBadNext false 1 false 1 (some 1) false false with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] validateRoundState accepted mismatched nextRound")
  return 23

/-- Self-tests for `scopeRunsMatch` (5 cases),
    `buildBudgetWholeRow`/`evaluateBudgetWholeGate` (4 budget-timeout cases),
    approval-table rejection of mutated/missing expectation rows, and `validateExchangeTriple`. -/
private def testBudgetAndExpectationsSuite (env : SuiteEnv) : IO Nat := do
  -- 1. `scopeRunsMatch` (5 cases)
  let runsLegacy := Json.mkObj [("stopped", Json.null), ("wholeOperations", toJson (49159 : Nat))]
  let runsAt := Json.mkObj [
    ("stopped", Json.mkObj [("scope", Json.str "whole"), ("resource", Json.str "operations")]),
    ("wholeOperations", toJson (65536 : Nat))
  ]
  let observed := Json.mkObj [
    ("budget", Json.arr #[Json.mkObj [
      ("defaultLimits", Json.bool true),
      ("scopeRuns", Json.arr #[Json.mkObj [
        ("key", Json.mkObj [("definition", Json.str ".sample"), ("surfacePreorder", toJson (0 : Nat))]),
        ("legacy", runsLegacy), ("at", runsAt)
      ]])
    ]])
  ]
  let report := Json.mkObj [
    ("scopeRuns", Json.arr #[
      Json.mkObj [
        ("key", Json.mkObj [("definition", Json.str "fn:1"), ("surfacePreorder", toJson (0 : Nat))]),
        ("legacy", runsLegacy), ("at", Json.mkObj [("stopped", Json.null), ("wholeOperations", toJson (10 : Nat))])
      ],
      Json.mkObj [
        ("key", Json.mkObj [("definition", Json.str "fn:43"), ("surfacePreorder", toJson (0 : Nat))]),
        ("legacy", runsLegacy), ("at", runsAt)
      ]
    ])
  ]
  assertTrue "scopeRunsMatch positive fn:43" (FormalSuite.Exchange.Group4Range.scopeRunsMatch report observed "fn:43")
  let badLegacyRep := Json.mkObj [
    ("scopeRuns", Json.arr #[Json.mkObj [
      ("key", Json.mkObj [("definition", Json.str "fn:43"), ("surfacePreorder", toJson (0 : Nat))]),
      ("legacy", runsLegacy.setObjVal! "wholeOperations" (toJson (49160 : Nat))), ("at", runsAt)
    ]])
  ]
  assertTrue "scopeRunsMatch rejects legacy.wholeOperations off by 1" (!FormalSuite.Exchange.Group4Range.scopeRunsMatch badLegacyRep observed "fn:43")
  let badAtRep := Json.mkObj [
    ("scopeRuns", Json.arr #[Json.mkObj [
      ("key", Json.mkObj [("definition", Json.str "fn:43"), ("surfacePreorder", toJson (0 : Nat))]),
      ("legacy", runsLegacy), ("at", runsAt.setObjVal! "stopped" Json.null)
    ]])
  ]
  assertTrue "scopeRunsMatch rejects at.stopped == null" (!FormalSuite.Exchange.Group4Range.scopeRunsMatch badAtRep observed "fn:43")
  assertTrue "scopeRunsMatch rejects empty report" (!FormalSuite.Exchange.Group4Range.scopeRunsMatch (Json.mkObj []) observed "fn:43")
  assertTrue "scopeRunsMatch rejects missing body fn:2" (!FormalSuite.Exchange.Group4Range.scopeRunsMatch report observed "fn:2")
  -- 2. Budget timeout rows (4 cases)
  let fixedTimeout := Json.mkObj [
    ("key", FormalSuite.Exchange.Group4Range.budgetWholeRowKey),
    ("reason", Json.str "budgetWholeInnerTimeout"),
    ("comparison", Json.str "notComparable"),
    ("batch", Json.null),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "E0519"), ("location", Json.null)]),
    ("lean", Json.mkObj [("status", Json.str "unknown"), ("code", Json.null), ("location", Json.null)])
  ]
  let inv : Std.HashSet String := Std.HashSet.ofList ["surfaceCheck.log"]
  let timedOutExit : FormalSuite.Exchange.Group4Range.BudgetProcessExit := { code := none, signal := none, timedOut := true }
  -- 2a. Approved timeout at 600s -> notComparable + gate ok
  let (rowAppr, _) ← IO.ofExcept (FormalSuite.Exchange.Group4Range.buildBudgetWholeRow #[fixedTimeout] observed timedOutExit (600 * 1000000000) 600 "surfaceCheck.log" none none)
  assertTrue "approved timeout comparison == notComparable" ((rowAppr.getObjValAs? String "comparison").toOption == some "notComparable")
  let cntsAppr ← IO.ofExcept (FormalSuite.Exchange.Group4Range.evaluateBudgetWholeGate #[fixedTimeout] rowAppr timedOutExit inv)
  assertTrue "approved timeout counts.notComparable == 1" (cntsAppr.notComparable == 1)
  -- 2b. Unapproved timeout -> mismatched + gate error
  let (rowUnappr, _) ← IO.ofExcept (FormalSuite.Exchange.Group4Range.buildBudgetWholeRow #[] observed timedOutExit (600 * 1000000000) 600 "surfaceCheck.log" none none)
  assertTrue "unapproved timeout comparison == mismatched" ((rowUnappr.getObjValAs? String "comparison").toOption == some "mismatched")
  match FormalSuite.Exchange.Group4Range.evaluateBudgetWholeGate #[] rowUnappr timedOutExit inv with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] unapproved budget timeout passed gate")
  -- 2c. Short timeout (60s < 600s) -> mismatched + gate error
  let (rowShort, _) ← IO.ofExcept (FormalSuite.Exchange.Group4Range.buildBudgetWholeRow #[fixedTimeout] observed timedOutExit (60 * 1000000000) 600 "surfaceCheck.log" none none)
  assertTrue "short timeout comparison == mismatched" ((rowShort.getObjValAs? String "comparison").toOption == some "mismatched")
  match FormalSuite.Exchange.Group4Range.evaluateBudgetWholeGate #[fixedTimeout] rowShort timedOutExit inv with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] short budget timeout passed gate")
  -- 2d. Signal kill (signal=9, timedOut=false) -> mismatched + gate error
  let sigExit : FormalSuite.Exchange.Group4Range.BudgetProcessExit := { code := none, signal := some 9, timedOut := false }
  let (rowSig, _) ← IO.ofExcept (FormalSuite.Exchange.Group4Range.buildBudgetWholeRow #[fixedTimeout] observed sigExit (600 * 1000000000) 600 "surfaceCheck.log" none none)
  assertTrue "signal kill comparison == mismatched" ((rowSig.getObjValAs? String "comparison").toOption == some "mismatched")
  match FormalSuite.Exchange.Group4Range.evaluateBudgetWholeGate #[fixedTimeout] rowSig sigExit inv with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] signal-killed budget run passed gate")
  -- 3. Mutated approval reason rejected by `evaluateBudgetWholeGate`
  let badReasonFixed := fixedTimeout.setObjVal! "reason" (Json.str "otherReason")
  match FormalSuite.Exchange.Group4Range.evaluateBudgetWholeGate #[badReasonFixed] rowAppr timedOutExit inv with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "[misc-tests] mutated approval reason passed gate")
  -- 4. Expectation row & `validateRustRejection` validation (excluded rows, ISO date, approval decision docs)
  let dummySha := "0000000000000000000000000000000000000000000000000000000000000000"
  let validLoc := Json.mkObj [
    ("source", Json.str "testdata/a.bnt"), ("start", toJson (1 : Nat)), ("end", toJson (5 : Nat)),
    ("path", Json.null), ("index", Json.null)
  ]
  let mkExclRow (rustSt leanSt rsn : String) (code loc : Json) (dt : String := "2026-11-26")
      (decPath : String := "scripts/check/fixtures/formal-surface-approval.md") : Json :=
    Json.mkObj [
      ("key", Json.mkObj [("group", Json.str "golden"), ("input", Json.str "ex.bnt"), ("kind", Json.str "program"), ("name", Json.null)]),
      ("comparison", Json.str "excluded"),
      ("rust", Json.mkObj [("status", Json.str rustSt), ("code", code), ("location", loc)]),
      ("lean", Json.mkObj [("status", Json.str leanSt), ("code", Json.null), ("location", Json.null)]),
      ("batch", Json.null),
      ("reason", Json.str rsn),
      ("evidence", Json.arr #[Json.mkObj [("repo", Json.str "formal"), ("path", Json.str "scripts/check/fixtures/formal-surface-approval.md"), ("bytes", toJson (10 : Nat)), ("sha256", Json.str dummySha)]]),
      ("approval", Json.mkObj [("date", Json.str dt), ("reviewer", Json.str "reviewer"), ("decision", Json.mkObj [("repo", Json.str "formal"), ("path", Json.str decPath)])])
    ]
  let assertErrContains {α : Type} (label needle : String) (res : Except String α) : IO Unit := do
    match res with
    | .ok _ => throw (IO.userError s!"[misc-tests] {label}: expected error containing '{needle}', but succeeded")
    | .error msg =>
      if (msg.splitOn needle).length < 2 then
        throw (IO.userError s!"[misc-tests] {label}: expected '{needle}' in error '{msg}'")
  -- 4a. Positive: valid excluded rustDiagnostic & noMainFile rows pass (including `a..b` relative path)
  let okDiagRow := mkExclRow "rejected" "notRun" "rustDiagnostic" (Json.str "E0402") validLoc
  let _ ← IO.ofExcept (FormalSuite.Exchange.Expectations.validateExpectationRow okDiagRow)
  let okDotDotNameLoc := validLoc.setObjVal! "source" (Json.str "dir/a..b.bnt")
  let _ ← IO.ofExcept (FormalSuite.Exchange.Expectations.validateExpectationRow
    (mkExclRow "rejected" "notRun" "rustDiagnostic" (Json.str "E0402") okDotDotNameLoc))
  let okNoMainRow := mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null
  let _ ← IO.ofExcept (FormalSuite.Exchange.Expectations.validateExpectationRow okNoMainRow)
  -- 4b. Negative: excluded row with lean.status != notRun rejected
  assertErrContains "excluded row with lean=rejected" "invalid exclusion"
    (FormalSuite.Exchange.Expectations.validateExpectationRow (mkExclRow "rejected" "rejected" "rustDiagnostic" (Json.str "E0402") validLoc))
  -- 4c. Negative: excluded rustDiagnostic with non-E[0-9]{4} code rejected
  assertErrContains "excluded row with invalid Rust code W0401" "missing or invalid Rust rejection code"
    (FormalSuite.Exchange.Expectations.validateExpectationRow (mkExclRow "rejected" "notRun" "rustDiagnostic" (Json.str "W0401") validLoc))
  -- 4d. Negative: excluded rustDiagnostic with start > end rejected
  let badSpanLoc := validLoc.setObjVal! "start" (toJson (10 : Nat))
  assertErrContains "excluded row with start > end location" "invalid Rust primary diagnostic location"
    (FormalSuite.Exchange.Expectations.validateExpectationRow (mkExclRow "rejected" "notRun" "rustDiagnostic" (Json.str "E0402") badSpanLoc))
  -- 4e. Negative: excluded noMainFile with non-null code rejected
  assertErrContains "excluded noMainFile with code" "unexpected diagnostic for NoMainFile"
    (FormalSuite.Exchange.Expectations.validateExpectationRow (mkExclRow "rejected" "notRun" "noMainFile" (Json.str "E0402") Json.null))
  -- 4f. Negative: invalid ISO date in approval.date rejected
  assertErrContains "expectation row with invalid ISO date 2026-02-30" "invalid ISO date day"
    (FormalSuite.Exchange.Expectations.validateExpectationRow (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null "2026-02-30"))
  -- 4g. Negative: non-canonical relative paths (`./a`, `a//b`, `a/`) rejected in location/decision
  for badRel in ["./a.bnt", "a//b.bnt", "a/"] do
    assertErrContains s!"non-canonical location source {badRel}" "invalid location source"
      (FormalSuite.Exchange.Expectations.validateExpectationRow
        (mkExclRow "rejected" "notRun" "rustDiagnostic" (Json.str "E0402") (validLoc.setObjVal! "source" (Json.str badRel))))
  assertErrContains "non-canonical approval decision path ./doc.md" "invalid approval decision path"
    (FormalSuite.Exchange.Expectations.validateExpectationRow
      (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null "2026-11-26" "./doc.md"))
  -- 4h. Negative: verifyComparisonRows excluded branch rejects invalid Rust code W0401
  let badExclKey := Json.mkObj [("group", Json.str "golden"), ("input", Json.str "bad-excl"), ("kind", Json.str "program"), ("name", Json.null)]
  let badExclExp := Json.mkObj [
    ("key", badExclKey), ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "W0401"), ("location", validLoc)]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null)]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic")
  ]
  let badExclAct := Json.mkObj [
    ("key", badExclKey), ("comparison", Json.str "excluded"),
    ("rust", Json.mkObj [("status", Json.str "rejected"), ("code", Json.str "W0401"), ("location", validLoc), ("detail", Json.str "bad")]),
    ("lean", Json.mkObj [("status", Json.str "notRun"), ("code", Json.null), ("location", Json.null), ("detail", Json.str "notRun")]),
    ("batch", Json.null), ("reason", Json.str "rustDiagnostic"),
    ("witnesses", Json.arr #[Json.str "surface.json"]), ("proof", Json.null)
  ]
  assertErrContains "verifyComparisonRows excluded branch rejects W0401" "missing or invalid Rust rejection code"
    (FormalSuite.Exchange.Expectations.verifyComparisonRows "surface-all" #[badExclKey] #[badExclExp] #[badExclAct] (Std.HashSet.ofList ["surface.json"]))
  -- 4i. Negative: missing approval.decision file rejected by verifyExpectationDecisionDocs
  let missingDecRow := mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null "2026-11-26" "scripts/check/fixtures/does-not-exist-approval.md"
  let mut caughtMissingDec := false
  try
    FormalSuite.Exchange.Expectations.verifyExpectationDecisionDocs env.roots #[missingDecRow]
  catch _ => caughtMissingDec := true
  assertTrue "verifyExpectationDecisionDocs rejects missing approval decision document" caughtMissingDec
  -- 4j. Negative: processor:docs/ (case-insensitive) forbidden in both evidence and approval.decision
  let procDocsDecRow := (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null).setObjVal! "approval"
    (Json.mkObj [("date", Json.str "2026-11-26"), ("reviewer", Json.str "reviewer"),
                 ("decision", Json.mkObj [("repo", Json.str "processor"), ("path", Json.str "docs/old.md")])])
  assertErrContains "processor:docs/ approval decision rejected" "forbidden processor docs reference"
    (FormalSuite.Exchange.Expectations.validateExpectationRow procDocsDecRow)
  let procDocsUpperDecRow := (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null).setObjVal! "approval"
    (Json.mkObj [("date", Json.str "2026-11-26"), ("reviewer", Json.str "reviewer"),
                 ("decision", Json.mkObj [("repo", Json.str "processor"), ("path", Json.str "Docs/old.md")])])
  assertErrContains "processor:Docs/ approval decision rejected (case-insensitive)" "forbidden processor docs reference"
    (FormalSuite.Exchange.Expectations.validateExpectationRow procDocsUpperDecRow)
  let procDocsEvRow := (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null).setObjVal! "evidence"
    (Json.arr #[Json.mkObj [("repo", Json.str "processor"), ("path", Json.str "docs/old.md"), ("bytes", toJson (10 : Nat)), ("sha256", Json.str dummySha)]])
  assertErrContains "processor:docs/ evidence rejected" "forbidden processor docs reference"
    (FormalSuite.Exchange.Expectations.validateExpectationRow procDocsEvRow)
  let procDocsUpperEvRow := (mkExclRow "rejected" "notRun" "noMainFile" Json.null Json.null).setObjVal! "evidence"
    (Json.arr #[Json.mkObj [("repo", Json.str "processor"), ("path", Json.str "Docs/old.md"), ("bytes", toJson (10 : Nat)), ("sha256", Json.str dummySha)]])
  assertErrContains "processor:Docs/ evidence rejected (case-insensitive)" "forbidden processor docs reference"
    (FormalSuite.Exchange.Expectations.validateExpectationRow procDocsUpperEvRow)
  -- 5. `validateExchangeTriple` body-limits & constants validation (`validateCorpusBodyLimits` / `validateCorpusConstants`)
  let cVer ← IO.ofExcept (FormalCore.Repo.Roots.exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (FormalCore.Repo.Roots.exchangeVersionForRole "table")
  let mkTriple (defs : Array Json) (consts : Array Json := #[]) (withImpls : Bool := true) : Json × Json × Json :=
    let baseFields : List (String × Json) := [
      ("group", Json.str "golden"), ("name", Json.str "p.bnt"),
      ("constants", Json.arr consts), ("definitions", Json.arr defs)
    ] ++ (if withImpls then [("impls", Json.arr #[])] else [])
    let inp := Json.mkObj baseFields
    let sideInp := Json.mkObj [("group", Json.str "golden"), ("name", Json.str "p.bnt")]
    let corpus := Json.mkObj [("version", toJson cVer), ("standardTable", Json.mkObj []), ("inputs", Json.arr #[inp])]
    let side := Json.mkObj [("version", toJson tVer), ("standardTable", Json.mkObj []), ("inputs", Json.arr #[sideInp])]
    (corpus, side, side)
  let mkInScopeDef (eff : Json) (explicit : Json) (implVal : Json := Json.null) (methVal : Json := Json.null) : Json :=
    Json.mkObj [("scope", Json.mkObj [("inScope", Json.mkObj [("surface", Json.mkObj [
      ("effectiveProofSteps", eff),
      ("header", Json.mkObj [("proofSteps", explicit)]),
      ("implementation", implVal),
      ("method", methVal)
    ])])])]
  let okConst := Json.mkObj [
    ("package", Json.str "Main"), ("name", Json.str "C"),
    ("ty", Json.str "Int"), ("body", Json.mkObj []), ("effectiveProofSteps", toJson (10 : Nat))
  ]
  -- 5a. Positive: valid user body + superclass unit + constant passes
  let (cOk, bOk, sOk) := mkTriple #[mkInScopeDef (toJson (100 : Nat)) (toJson (100 : Nat)), mkInScopeDef Json.null Json.null (Json.str "I") Json.null] #[okConst]
  let _ ← IO.ofExcept (FormalSuite.Exchange.Expectations.validateExchangeTriple cOk bOk sOk)
  -- 5b. Negative: user body with effectiveProofSteps == null rejected (independent=false)
  let (cNull, bNull, sNull) := mkTriple #[mkInScopeDef Json.null Json.null]
  assertErrContains "validateExchangeTriple user body null effectiveProofSteps" "requires positive effectiveProofSteps"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cNull bNull sNull)
  -- 5c. Negative: header.proofSteps != effectiveProofSteps rejected
  let (cDiff, bDiff, sDiff) := mkTriple #[mkInScopeDef (toJson (100 : Nat)) (toJson (99 : Nat))]
  assertErrContains "validateExchangeTriple mismatched header.proofSteps" "differs from effectiveProofSteps"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cDiff bDiff sDiff)
  -- 5d. Negative: superclass unit with non-null effectiveProofSteps rejected
  let (cSup, bSup, sSup) := mkTriple #[mkInScopeDef (toJson (10 : Nat)) Json.null (Json.str "I") Json.null]
  assertErrContains "validateExchangeTriple superclass unit with proof step limit" "superclass unit has a proof step limit"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cSup bSup sSup)
  -- 5e. Negative: method body without implementation rejected
  let (cMeth, bMeth, sMeth) := mkTriple #[mkInScopeDef (toJson (10 : Nat)) Json.null Json.null (Json.str "m")]
  assertErrContains "validateExchangeTriple method body without implementation" "method body lacks implementation"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cMeth bMeth sMeth)
  -- 5f. Negative: invalid definition scope keys rejected
  let (cSc, bSc, sSc) := mkTriple #[Json.mkObj [("scope", Json.mkObj [("inScope", Json.mkObj []), ("accessor", Json.mkObj [])])]]
  assertErrContains "validateExchangeTriple multiple scope keys" "invalid generated definition scope"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cSc bSc sSc)
  -- 5g. Negative: constant with null effectiveProofSteps rejected (independent=false)
  let (cBadC, bBadC, sBadC) := mkTriple #[] #[okConst.setObjVal! "effectiveProofSteps" Json.null]
  assertErrContains "validateExchangeTriple constant null effectiveProofSteps" "requires positive effectiveProofSteps"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cBadC bBadC sBadC)
  -- 5h. Negative: missing `impls` array on corpus input rejected
  let (cNoImpls, bNoImpls, sNoImpls) := mkTriple #[] #[] false
  assertErrContains "validateExchangeTriple missing impls array" "impls"
    (FormalSuite.Exchange.Expectations.validateExchangeTriple cNoImpls bNoImpls sNoImpls)
  return 32

def runMiscTests (env : SuiteEnv) (outPath? : Option System.FilePath := none) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let n1 ← testResourceTraceSuite env
  let n3 ← FormalSuite.Exchange.Named.runAtCorrespondenceSelfTest
  let n4 ← FormalSuite.Interval.Vm.runVmSelfTests
  assertTrue "shiftVmSpecs == 108" (FormalSuite.Interval.Vm.shiftVmSpecs.size == 108)
  let n5 ← FormalSuite.Exchange.Range.verifyKnownDifferenceManifest env.roots
  let n6 ← testProgramDesugarGateSuite
  let n7 ← testSurfaceExchangeVerificationSuite env
  let n8 ← testBudgetAndExpectationsSuite env
  let t1 ← IO.monoMsNow
  let total := n1 + n3 + n4 + 1 + n5 + n6 + n7 + n8
  let summary := Json.mkObj [
    ("ok", toJson true),
    ("elapsedMs", toJson (t1 - t0)),
    ("checks", toJson total),
    ("counts", Json.mkObj [
      ("matched", toJson total), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ]
  if let some out := outPath? then writePretty out summary
  IO.println s!"misc-tests: PASSED ({total} checks: resource-trace + AtDelta/atMutations + VM normalizer/108-shifts + kd-manifest + program-desugar-gate + proof-exchange-verify + budget-expectations in {t1 - t0}ms)"
  return 0


private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

private def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def cliReqPathOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => pure (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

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

private def cliOptNatNonNegStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid non-negative integer for {flag}: '{s}'")

private def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

/-- `misc-tests` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let env ← loadSuiteEnv
  runMiscTests env ((cliGetOpt args "--output").map System.FilePath.mk)

/-- `resource-trace` command entry point. -/
def cliMainResourceTrace (args : List String) : IO UInt32 := do
  let t ← match cliGetOpt args "--traces" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --traces")
  let o := (cliGetOpt args "--output").map System.FilePath.mk
  runResourceTraceDir t o

end FormalSuite.Tests.MiscTests
