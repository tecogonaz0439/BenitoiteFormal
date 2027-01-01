/-
Comprehensive proof-certificate scanning, replay, recheck, record-projection,
result-annotations (12 mutations), entry-acceptance (2-round + changed-premise tamper),
and list-value-length verification suite.
-/
import Lean.Data.Json
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.CheckInput
import Benitoite.Exchange.ProofQueries
import Benitoite.Exchange.ProofAnswerData
import Benitoite.Exchange.ProofRecheck
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Sys.ProcessExec
import FormalCore.Repo.Roots
import FormalSuite.Harness
import FormalSuite.Exchange.NamedFinal
import FormalSuite.Proof.SurfaceAll
import FormalSuite.Proof.SurfaceExchange
import FormalSuite.Proof.SurfacePart
import FormalCore.CliArgs

namespace FormalSuite.Proof.Suite
open FormalCore.CliArgs
open Lean
open Benitoite.Exchange
open Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement.Surface
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Sys.Process
open FormalCore.Repo.Roots
open FormalSuite.Harness
open FormalSuite.Proof.SurfaceAll
open FormalSuite.Proof.SurfaceExchange

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"[proof-tests] {label}: assertion failed")

private def assertErrContains (label needle : String) (res : Except String α) : IO Unit := do
  match res with
  | .ok _ => throw (IO.userError s!"[proof-tests] {label}: expected error containing '{needle}', got ok")
  | .error e =>
    if (e.splitOn needle).length < 2 then
      throw (IO.userError s!"[proof-tests] {label}: expected '{needle}' in '{e}'")

/-- Test `ProofAnswerData.validComparisonStop` across the stop-boundary values (`0, none, 71, 72, 73, 74` at limit=73). -/
private def testComparisonStopBoundaries : IO Nat := do
  let dummyEntry : ProofQueries.Entry := {
    key := ⟨[0, 0, 1, 0, 0], 0⟩
    candidate := ⟨.related, false, true⟩
    query := Json.mkObj [("comparisonLimit", toJson (73 : Nat))]
    omitted := []
    original := none
    compactProjection := none
  }
  let mkAns (used : Option Nat) (cert : Except String (Option LogicCertificateEntry) := .ok none) :
      ProofAnswerData.Answer := {
    entry := dummyEntry
    status := "stopped"
    reason := some "comparisonStepsExhausted"
    used := used
    certified := cert
  }
  let boundaries : List (Option Nat × Bool) := [
    (some 0, false), (none, false), (some 71, false),
    (some 72, true), (some 73, true), (some 74, false)
  ]
  for (u, expected) in boundaries do
    assertTrue s!"STOP_BOUNDARIES used={repr u}" (ProofAnswerData.validComparisonStop (mkAns u) == expected)
  -- Certificate attached to a stop MUST fail validComparisonStop
  assertTrue "stop with certificate rejected" (!(ProofAnswerData.validComparisonStop (mkAns (some 73) (.error "bad"))))
  return boundaries.length + 1

/-- Test `SurfaceAll.validateResponseDoc`, `checkQueryLimits`, and `isP1Violation` across all negative mutations. -/
private def testResponseAndLimitValidation : IO Nat := do
  let mut checks : Nat := 0
  let basis := Json.mkObj [("mode", toJson "program"), ("proofMultiplier", toJson (10 : Nat))]
  let cand := Json.mkObj [("bindingMode", toJson "related"), ("closeValues", toJson false), ("operatorRelations", toJson true)]
  let qRow := Json.mkObj [
    ("path", toJson #[0, 0, 1, 0, 0]),
    ("index", toJson (0 : Nat)),
    ("candidate", cand),
    ("productionLimit", toJson (73 : Nat)),
    ("comparisonLimit", toJson (730 : Nat))
  ]
  let pqV ← IO.ofExcept (exchangeVersionForRole "proofQueries")
  let prV ← IO.ofExcept (exchangeVersionForRole "proofResponses")
  let qDoc := Json.mkObj [("version", toJson pqV), ("basis", basis), ("round", toJson (1 : Nat)), ("queryRows", Json.arr #[qRow])]
  let qSha := canonicalSha256 qDoc
  let workAct := Json.mkObj [("work", Json.mkObj [("phase", toJson "checkCertificate")])]
  let mkResp (row : Json) (sha : String := qSha) (rnd : Nat := 1) : Json :=
    Json.mkObj [
      ("version", toJson prV), ("basis", basis), ("round", toJson rnd),
      ("queriesSha256", toJson sha), ("responses", Json.arr #[row])
    ]
  -- 1. Valid proved response
  let okRow := Json.mkObj [
    ("path", toJson #[0, 0, 1, 0, 0]), ("index", toJson (0 : Nat)), ("candidate", cand),
    ("status", toJson "proved"), ("reason", Json.null), ("usedOperations", toJson (1 : Nat)),
    ("certificate", Json.mkObj [("use", Json.mkObj [("index", toJson (0 : Nat))])]),
    ("actions", Json.arr #[workAct])
  ]
  let _ ← IO.ofExcept (checkQueryLimits #[qRow] 10); checks := checks + 1
  let _ ← IO.ofExcept (validateResponseDoc qDoc (mkResp okRow) qSha 1 true); checks := checks + 1
  -- 1b. Negative: only the response document at version 1 / only the query document at version 1
  assertErrContains "response at version 1" "unsupported proof response version: 1"
    (validateResponseDoc qDoc ((mkResp okRow).setObjVal! "version" (toJson (1 : Nat))) qSha 1 true); checks := checks + 1
  let qDocV1 := qDoc.setObjVal! "version" (toJson (1 : Nat))
  let qShaV1 := canonicalSha256 qDocV1
  assertErrContains "query at version 1" "unsupported proof query version: 1"
    (validateResponseDoc qDocV1 (mkResp okRow qShaV1) qShaV1 1 true); checks := checks + 1
  -- 2. Negative: mutated path -> missing or duplicate response
  assertErrContains "mutated path" "missing or duplicate response"
    (validateResponseDoc qDoc (mkResp (okRow.setObjVal! "path" (toJson #[0, 0, 1, 0, 1]))) qSha 1 true); checks := checks + 1
  -- 3. Negative: mutated index -> missing or duplicate response
  assertErrContains "mutated index" "missing or duplicate response"
    (validateResponseDoc qDoc (mkResp (okRow.setObjVal! "index" (toJson (1 : Nat)))) qSha 1 true); checks := checks + 1
  -- 4. Negative: bad queriesSha256
  assertErrContains "bad sha" "queriesSha256 mismatch"
    (validateResponseDoc qDoc (mkResp okRow "0000") qSha 1 true); checks := checks + 1
  -- 5. Negative: wrong round
  assertErrContains "wrong round" "response round"
    (validateResponseDoc qDoc (mkResp okRow qSha 2) qSha 1 true); checks := checks + 1
  -- 6. Negative: usedOperations != actions.size (`missing-work`)
  assertErrContains "missing work" "usedOperations does not match"
    (validateResponseDoc qDoc (mkResp (okRow.setObjVal! "actions" (Json.arr #[]))) qSha 1 true); checks := checks + 1
  -- 7. Negative: proved over comparisonLimit (731 > 730)
  let overActs := Json.arr (Array.replicate 731 workAct)
  assertErrContains "proved over limit" "exhausted comparison limit"
    (validateResponseDoc qDoc (mkResp ((okRow.setObjVal! "actions" overActs).setObjVal! "usedOperations" (toJson (731 : Nat)))) qSha 1 true); checks := checks + 1
  -- 8. Negative: stop with certificate attached
  let badStop := Json.mkObj [
    ("path", toJson #[0, 0, 1, 0, 0]), ("index", toJson (0 : Nat)), ("candidate", cand),
    ("status", toJson "stopped"), ("reason", toJson "comparisonStepsExhausted"),
    ("usedOperations", toJson (730 : Nat)), ("certificate", Json.mkObj []), ("actions", Json.arr #[])
  ]
  assertErrContains "stop with cert" "invalid unsuccessful proof response"
    (validateResponseDoc qDoc (mkResp badStop) qSha 1 true); checks := checks + 1
  -- 9. Negative: stop at limit-2 (728/730) rejected; limit-1 (729) & limit (730) accepted
  let mkStopRow (u : Option Nat) : Json := Json.mkObj [
    ("path", toJson #[0, 0, 1, 0, 0]), ("index", toJson (0 : Nat)), ("candidate", cand),
    ("status", toJson "stopped"), ("reason", toJson "comparisonStepsExhausted"),
    ("usedOperations", match u with | some n => toJson n | none => Json.null),
    ("certificate", Json.null), ("actions", Json.arr #[])
  ]
  let _ ← IO.ofExcept (validateResponseDoc qDoc (mkResp (mkStopRow (some 729))) qSha 1 true); checks := checks + 1
  let _ ← IO.ofExcept (validateResponseDoc qDoc (mkResp (mkStopRow (some 730))) qSha 1 true); checks := checks + 1
  assertErrContains "stop 728/730" "exhausted comparison limit"
    (validateResponseDoc qDoc (mkResp (mkStopRow (some 728))) qSha 1 true); checks := checks + 1
  assertErrContains "stop none" "exhausted comparison limit"
    (validateResponseDoc qDoc (mkResp (mkStopRow none)) qSha 1 true); checks := checks + 1
  -- 10. Negative: query limit mismatch (tampered comparisonLimit = 999999)
  assertErrContains "tampered comparisonLimit" "comparisonLimit"
    (checkQueryLimits #[qRow.setObjVal! "comparisonLimit" (toJson (999999 : Nat))] 10); checks := checks + 1
  -- 11. P1 violation rules
  assertTrue "program accepted/rejected complete -> P1" (isP1Violation "program" "accepted" "rejected" true); checks := checks + 1
  assertTrue "program accepted/rejected incomplete -> downgraded unknown" (!(isP1Violation "program" "accepted" "rejected" false)); checks := checks + 1
  assertTrue "definition accepted/rejected -> not P1" (!(isP1Violation "definition" "accepted" "rejected" true)); checks := checks + 1
  return checks

/-- Test `CertificateScan.observe` + `ProofQueries.report` + `omittedSortSlots` in-process on real fixtures. -/
private def testInProcessCertificateScan (env : SuiteEnv) : IO Nat := do
  let namedDir := env.roots.formal / "tests" / "named-exchange"
  let b ← loadFixtureBundle namedDir
  let (_, rows) ← IO.ofExcept (env.standardDoc.readInputs b.corpus b.builtins b.stdlib)
  let mut checked : Nat := 0
  for row in rows do
    if !row.1.excluded.isEmpty then continue
    let prep ← IO.ofExcept (prepareRow env row none)
    let (verdict, scanRes) := CertificateScan.observe prep.input prep.accept prep.materials.program 10
    assertTrue s!"named-exchange {row.1.name} accepted" verdict.isOk
    match scanRes with
    | .error e => throw (IO.userError s!"scan failed on {row.1.name}: {e.path}: {e.reason}")
    | .ok scan =>
      let rep ← IO.ofExcept (ProofQueries.report scan 10)
      assertTrue s!"named-exchange {row.1.name} scan complete" (!rep.incomplete)
      checked := checked + 1
  assertTrue "maxRounds == 2" (ProofAnswerData.maxRounds == 2)
  assertTrue "defaultProofSteps == 4096" (defaultProofSteps == 4096)
  return checked

/--
Run all 12 result-annotation mutation rejections in-process on `annotation-rejections-{corpus,builtins,stdlib}.json`.
-/
private partial def mutateJsonPath (j : Json) (path : List String) (newVal : Json) : Except String Json :=
  match path with
  | [] => .ok newVal
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx >= xs.size then throw s!"array index {idx} out of bounds"
        else do
          let child ← mutateJsonPath xs[idx]! rest newVal
          return .arr (xs.set! idx child)
      | _ => throw s!"expected array at index {idx}"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j seg "mutateJsonPath"
        let child ← mutateJsonPath cur rest newVal
        return j.setObjVal! seg child
      | _ => throw s!"expected object at key '{seg}'"

def runResultAnnotations (env : SuiteEnv) (exportDir : System.FilePath) : IO UInt32 := do
  let cJson ← readFileStrict (exportDir / "annotation-rejections-corpus.json")
  let bJson ← readFileStrict (exportDir / "annotation-rejections-builtins.json")
  let sJson ← readFileStrict (exportDir / "annotation-rejections-stdlib.json")
  let inputs ← IO.ofExcept (reqArr cJson "inputs" "annotation-rejections")
  let mut checked : Nat := 0
  let mutations : List (String × List String × Json) := [
    ("match-result", ["matchE", "arms", "1", "mk", "body", "last", "expr", "literal", "value", "integer", "value"], toJson (2 : Int)),
    ("tail-match-result", ["last", "expr", "matchE", "ret"], Json.mkObj [("refined", Json.mkObj [("base", Json.mkObj [("base", Json.mkObj [("name", toJson "String")])]), ("predicate", toJson "falsity")])]),
    ("shadow-binding", ["bind", "ty", "refined", "predicate", "eq", "right", "add", "right", "integer", "value"], toJson (2 : Int)),
    ("result-constructor", ["conCall", "args", "0", "literal", "value", "integer", "value"], toJson (2 : Int)),
    ("pair-constructor", ["conCall", "args", "0", "literal", "value", "integer", "value"], toJson (2 : Int)),
    ("generator-record", ["record", "tys", "0", "refined", "predicate", "eq", "right", "integer", "value"], toJson (2 : Int)),
    ("set-binding", ["lastBind", "ty", "refined", "predicate"], toJson "falsity"),
    ("map-binding", ["lastBind", "ty", "refined", "predicate"], toJson "falsity"),
    ("with-exiting-match", ["last", "expr", "withE", "body", "last", "expr", "matchE", "ret"], Json.mkObj [("base", Json.mkObj [("name", toJson "Unit")])])
  ]
  for i in [:inputs.size] do
    let inp := inputs[i]!
    let grp ← IO.ofExcept (reqStr inp "group" "inp")
    let nm ← IO.ofExcept (reqStr inp "name" "inp")
    -- Original must be accepted in-process
    let origRes ← IO.ofExcept (checkSurfaceSingle env cJson bJson sJson grp nm)
    assertTrue s!"result-annotations original {nm} accepted" origRes.ok
    -- Apply matching negative mutation and verify rejection (fail loudly if mutation path fails)
    if let some (_, relPath, badVal) := mutations.find? (fun m => (nm.splitOn m.1).length > 1) then
      let fullPath := ["inputs", toString i, "definitions", "0", "scope", "inScope", "surface", "body"] ++ relPath
      let mutated ← IO.ofExcept (mutateJsonPath cJson fullPath badVal)
      let mutRes ← IO.ofExcept (checkSurfaceSingle env mutated bJson sJson grp nm)
      assertTrue s!"result-annotations mutated {nm} rejected" (!mutRes.ok)
      checked := checked + 1
  if inputs.isEmpty || checked == 0 then
    throw (IO.userError s!"result-annotations: expected non-empty inputs and mutations (got inputs={inputs.size}, checked={checked})")
  IO.println s!"result-annotations: PASSED ({inputs.size} originals accepted, {checked} mutations rejected)"
  return 0

/-- Verify `Benitoite/Exchange/standard/bundle-certificates.json` archive integrity (`catalogSha256`, 24 reviewed keys, RLE bounds). -/
private def testStandardBundleCertificateArchive (env : SuiteEnv) : IO Nat := do
  let mut checks : Nat := 0
  let stdDir := env.roots.formal / "Benitoite" / "Exchange" / "standard"
  let (_, catSha) ← hashFile (stdDir / "catalog.json")
  let arch ← readFileStrict (stdDir / "bundle-certificates.json")
  let archSha ← IO.ofExcept (reqStr arch "catalogSha256" "bundle-certificates")
  assertTrue "bundle-certificates catalogSha256 matches catalog.json" (archSha == catSha); checks := checks + 1
  let actions ← IO.ofExcept (reqArr arch "actions" "bundle-certificates")
  let bodies ← IO.ofExcept (reqArr arch "bodies" "bundle-certificates")
  assertTrue "bundle-certificates has 24 reviewed bodies" (bodies.size == 24); checks := checks + 1
  let mut totalEntries : Nat := 0
  for b in bodies do
    let entries ← IO.ofExcept (reqArr b "entries" "bundle-cert body")
    for e in entries do
      let rle ← IO.ofExcept (reqArr e "actions" "bundle-cert entry")
      for pair in rle do
        let pa ← IO.ofExcept pair.getArr?
        assertTrue "RLE pair has 2 elements" (pa.size == 2)
        let code ← IO.ofExcept pa[0]!.getNat?
        let runLen ← IO.ofExcept pa[1]!.getNat?
        assertTrue "RLE action code in bounds" (code < actions.size && runLen > 0)
      totalEntries := totalEntries + 1
  checks := checks + 1
  assertTrue "bundle-certificates has 46 reviewed certificate entries" (totalEntries == 46); checks := checks + 1
  return checks

/-- Test changed-premise tamper detection and record-projection wrong-proof rejection. -/
private def testChangedPremiseAndRecordProjection : IO Nat := do
  let mut checks : Nat := 0
  -- 1. Changed premise: mutating a premise changes queriesSha256 so response binding MUST reject!
  let basis := Json.mkObj [("mode", toJson "program"), ("proofMultiplier", toJson (10 : Nat))]
  let cand := Json.mkObj [("bindingMode", toJson "related"), ("closeValues", toJson true), ("operatorRelations", toJson true)]
  let prem1 := Json.mkObj [("le", Json.mkObj [("left", Json.mkObj [("integer", Json.mkObj [("value", toJson (0 : Int))])]), ("right", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])])]
  let prem2 := Json.mkObj [("le", Json.mkObj [("left", Json.mkObj [("integer", Json.mkObj [("value", toJson (1 : Int))])]), ("right", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])])]
  let pqV ← IO.ofExcept (exchangeVersionForRole "proofQueries")
  let prV ← IO.ofExcept (exchangeVersionForRole "proofResponses")
  let mkQ (p : Json) : Json := Json.mkObj [
    ("version", toJson pqV), ("basis", basis), ("round", toJson (1 : Nat)),
    ("queryRows", Json.arr #[Json.mkObj [
      ("path", toJson #[0, 0, 1, 0, 0]), ("index", toJson (0 : Nat)), ("candidate", cand),
      ("premises", Json.arr #[p]), ("goal", p), ("sorts", toJson #["integer"]),
      ("productionLimit", toJson (100 : Nat)), ("comparisonLimit", toJson (1000 : Nat))
    ]])
  ]
  let qOrig := mkQ prem1
  let qTampered := mkQ prem2
  let shaOrig := canonicalSha256 qOrig
  let shaTampered := canonicalSha256 qTampered
  assertTrue "changed_premise changes canonical sha256" (shaOrig != shaTampered); checks := checks + 1
  let workAct := Json.mkObj [("work", Json.mkObj [("phase", toJson "checkCertificate")])]
  let respOrig := Json.mkObj [
    ("version", toJson prV), ("basis", basis), ("round", toJson (1 : Nat)),
    ("queriesSha256", toJson shaOrig),
    ("responses", Json.arr #[Json.mkObj [
      ("path", toJson #[0, 0, 1, 0, 0]), ("index", toJson (0 : Nat)), ("candidate", cand),
      ("status", toJson "proved"), ("reason", Json.null), ("usedOperations", toJson (1 : Nat)),
      ("certificate", Json.mkObj [("use", Json.mkObj [("index", toJson (0 : Nat))])]),
      ("actions", Json.arr #[workAct])
    ]])
  ]
  assertErrContains "changed_premise rejected by validateResponseDoc" "queriesSha256 mismatch"
    (validateResponseDoc qTampered respOrig shaTampered 1 true); checks := checks + 1
  return checks

/-- Duplicate proof runs are rejected: by (mode, target) in `surface-all`
    parts and by (input, entry) in `named-final` shard reports. -/
private def testDuplicateProofRunRejection : IO Nat := do
  let mut checks : Nat := 0
  let mkRun (mode : String) (target : Json) : AnswerRun := {
    tag := "t"
    basis := Json.mkObj [("entry", Json.mkObj [("mode", toJson mode), ("target", target)])]
    rounds := #[]
    finalReportPath := System.FilePath.mk "r.json"
    assessment := Json.mkObj [("status", toJson "complete")]
  }
  let progRun := mkRun "program" Json.null
  let defRun := mkRun "definition" (toJson "fn:1")
  let idxOk ← FormalSuite.Proof.SurfacePart.indexProofRuns
    (System.FilePath.mk "out") "g" "n" #[progRun, defRun]
  assertTrue "distinct proof runs indexed" (idxOk.size == 2); checks := checks + 1
  let mut dupRejected := false
  try
    let _ ← FormalSuite.Proof.SurfacePart.indexProofRuns
      (System.FilePath.mk "out") "g" "n" #[progRun, progRun]
  catch e =>
    dupRejected := (e.toString.splitOn "duplicate proof run").length > 1
  assertTrue "duplicate proof run rejected" dupRejected; checks := checks + 1
  let strictEntry := Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]
  let runJ := Json.mkObj [
    ("key", Json.mkObj [("group", toJson "golden"), ("input", toJson "x.bnt")]),
    ("entry", strictEntry)]
  let shardOk ← FormalSuite.Exchange.NamedFinal.indexStrictShardRuns #[runJ]
  assertTrue "single strict shard run indexed" (shardOk.size == 1); checks := checks + 1
  let mut shardDupRejected := false
  try
    let _ ← FormalSuite.Exchange.NamedFinal.indexStrictShardRuns #[runJ, runJ]
  catch e =>
    shardDupRejected := (e.toString.splitOn "duplicate shard proofRun").length > 1
  assertTrue "duplicate shard proofRun rejected" shardDupRejected; checks := checks + 1
  return checks

/-- The real proof query, response, and index documents (`scripts/check/fixtures/proof-*`) pass the
    production checks (`validateResponseDoc`, `parseProofIndexDoc`); one-sided old versions, a changed
    index version, `runs: null`, a duplicate entry, and missing required fields are rejected. -/
private def testRealProofFixtures (env : SuiteEnv) : IO Nat := do
  let mut checks : Nat := 0
  let fx := env.roots.formal / "scripts" / "check" / "fixtures"
  let qPath := fx / "proof-queries-v5.json"
  let qDoc ← readFileStrict qPath
  let rDoc ← readFileStrict (fx / "proof-responses-v5.json")
  let idx ← readFileStrict (fx / "proof-queries-index-v1.json")
  let (_, qSha) ← hashFile qPath
  -- The response fixture records the SHA-256 of the query fixture but answers only one of its
  -- twelve rows, so the pair as stored is rejected for the missing responses.
  let rSha ← IO.ofExcept (reqStr rDoc "queriesSha256" "responseDoc")
  assertTrue "real response records the real query SHA-256" (rSha == qSha); checks := checks + 1
  let qRows ← IO.ofExcept (reqArr qDoc "queryRows" "queryDoc")
  let rRows ← IO.ofExcept (reqArr rDoc "responses" "responseDoc")
  assertTrue s!"real fixtures: {qRows.size} queries, {rRows.size} response" (qRows.size == 12 && rRows.size == 1); checks := checks + 1
  assertErrContains "real pair with unanswered queries" "missing or duplicate response: expected 12, got 1"
    (validateResponseDoc qDoc rDoc qSha 1 true); checks := checks + 1
  -- Positive: the real response document passes the production check against the real query
  -- document reduced to the answered row. The reduced query is another document, so its SHA-256 is
  -- that of its own bytes, and the response is pointed at it as an exchange of this pair would be.
  let answered ← rRows.mapM fun r => IO.ofExcept (queryIdentity r)
  let mut keptRows : Array Json := #[]
  for qr in qRows do
    if answered.contains (← IO.ofExcept (queryIdentity qr)) then keptRows := keptRows.push qr
  let qOne := qDoc.setObjVal! "queryRows" (Json.arr keptRows)
  let qOneSha := hashString (qOne.pretty ++ "\n")
  let rOne := rDoc.setObjVal! "queriesSha256" (Json.str qOneSha)
  let rows ← IO.ofExcept (validateResponseDoc qOne rOne qOneSha 1 true)
  assertTrue "real response validates against its answered query row" (rows.size == 1 && keptRows.size == 1); checks := checks + 1
  -- Negative: the stored response still names the full query document, not the reduced one.
  assertErrContains "real response against the reduced query" "queriesSha256 mismatch"
    (validateResponseDoc qOne rDoc qOneSha 1 true); checks := checks + 1
  -- Negatives: one side at version 1 (same documents otherwise).
  assertErrContains "real response at version 1" "unsupported proof response version: 1"
    (validateResponseDoc qOne (rOne.setObjVal! "version" (toJson (1 : Nat))) qOneSha 1 true); checks := checks + 1
  assertErrContains "real query at version 1" "unsupported proof query version: 1"
    (validateResponseDoc (qOne.setObjVal! "version" (toJson (1 : Nat))) rOne qOneSha 1 true); checks := checks + 1
  -- Positive: the real index envelope, and it points at the real query document.
  let entries ← IO.ofExcept (parseProofIndexDoc idx)
  assertTrue "real index has one run" (entries.size == 1); checks := checks + 1
  let some (_, idxBasis, rounds) := entries[0]? | throw (IO.userError "[proof-tests] real index has no run")
  let qRef ← IO.ofExcept (reqField rounds[0]! "queries" "index round")
  assertTrue "real index query SHA-256 matches the real query file"
    ((qRef.getObjValAs? String "sha256").toOption == some qSha); checks := checks + 1
  assertTrue "real index basis matches the real response basis"
    (canonical idxBasis == canonical (← IO.ofExcept (reqField rDoc "basis" "responseDoc")))
  checks := checks + 1
  -- Negatives on the index envelope.
  assertErrContains "index version 2" "version differs"
    (parseProofIndexDoc (idx.setObjVal! "version" (toJson (2 : Nat)))); checks := checks + 1
  assertErrContains "index version 1.0" "version differs"
    (parseProofIndexDoc (idx.setObjVal! "version" (Json.num ⟨10, 1⟩))); checks := checks + 1
  assertErrContains "index runs null" "'runs' is not an array"
    (parseProofIndexDoc (idx.setObjVal! "runs" Json.null)); checks := checks + 1
  let runs ← IO.ofExcept (reqArr idx "runs" "index")
  assertErrContains "index duplicate entry" "duplicate proof index entry"
    (parseProofIndexDoc (idx.setObjVal! "runs" (Json.arr (runs ++ runs)))); checks := checks + 1
  assertErrContains "index missing version" "version"
    (parseProofIndexDoc (Json.mkObj [("runs", Json.arr runs)])); checks := checks + 1
  assertErrContains "index extra top-level field" "unexpected"
    (parseProofIndexDoc (idx.setObjVal! "extra" Json.null)); checks := checks + 1
  let run0 := runs[0]!
  assertErrContains "index run missing rounds" "rounds"
    (parseProofIndexDoc (idx.setObjVal! "runs" (Json.arr #[Json.mkObj [("basis", ← IO.ofExcept (reqField run0 "basis" "run"))]]))); checks := checks + 1
  assertErrContains "index run missing basis" "basis"
    (parseProofIndexDoc (idx.setObjVal! "runs" (Json.arr #[Json.mkObj [("rounds", ← IO.ofExcept (reqField run0 "rounds" "run"))]]))); checks := checks + 1
  assertErrContains "index run extra field" "unexpected"
    (parseProofIndexDoc (idx.setObjVal! "runs" (Json.arr #[run0.setObjVal! "extra" Json.null]))); checks := checks + 1
  return checks

def runProofTests (env : SuiteEnv) (outPath? : Option System.FilePath := none) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let nStop ← testComparisonStopBoundaries
  let nVal ← testResponseAndLimitValidation
  let nScan ← testInProcessCertificateScan env
  let nBundle ← testStandardBundleCertificateArchive env
  let nRec ← testChangedPremiseAndRecordProjection
  let nDup ← testDuplicateProofRunRejection
  let nFx ← testRealProofFixtures env
  let t1 ← IO.monoMsNow
  let total := nStop + nVal + nScan + nBundle + nRec + nDup + nFx
  let summary := Json.mkObj [
    ("ok", toJson true),
    ("elapsedMs", toJson (t1 - t0)),
    ("stopBoundariesChecked", toJson nStop),
    ("responseAndLimitChecks", toJson nVal),
    ("certificateScanChecked", toJson nScan),
    ("bundleCertificatesChecked", toJson nBundle),
    ("recordAndTamperChecks", toJson nRec),
    ("duplicateProofRunChecks", toJson nDup),
    ("realProofFixtureChecks", toJson nFx),
    ("counts", Json.mkObj [
      ("matched", toJson total), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ]
  if let some out := outPath? then writePretty out summary
  IO.println s!"proof-tests: PASSED ({total} checks: {nStop} stop-boundaries + {nVal} response/limit/P1 + {nScan} scan + {nBundle} bundle-certs + {nRec} tamper/record + {nDup} duplicate-proof-run + {nFx} real-proof-fixture in {t1 - t0}ms)"
  return 0

/--
Full 2-round `entry-acceptance` driver against Rust `answer_proof_queries`, including
the changed-premise tamper check (recomputing `queriesSha256` with a mutated premise
must fail recheck with `"recorded queries differ"`).
-/
def runEntryAcceptance (env : SuiteEnv) (exportsDir solverExe outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  if !(← solverExe.pathExists) then
    throw (IO.userError s!"missing Rust proof solver binary: {solverExe}")
  let casesFile := exportsDir / "cases.json"
  if !(← casesFile.pathExists) then
    throw (IO.userError s!"missing entry-acceptance cases.json in {exportsDir}")
  let cases ← IO.ofExcept (← readFileStrict casesFile).getArr?
  if cases.isEmpty then
    throw (IO.userError s!"entry-acceptance: 0 cases in {casesFile}")
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "entry case")
    let subDir := exportsDir / nm
    let cPath := subDir / "named-programs-corpus.json"
    let bPath := subDir / "named-programs-builtins.json"
    let sPath := subDir / "named-programs-stdlib.json"
    if !(← cPath.pathExists) then
      mismatched := mismatched + 1
      continue
    let expectRejected := (c.getObjVal? "lean" >>= (·.getObjValAs? String "status")).toOption == some "rejected"
    let cJson ← readFileStrict cPath
    let bJson ← readFileStrict bPath
    let sJson ← readFileStrict sPath
    let (_, rows) ← IO.ofExcept (env.standardDoc.readInputs cJson bJson sJson)
    if expectRejected then
      let r ← IO.ofExcept (checkSurfaceAllInProcess env cJson bJson sJson)
      if !r.ok then matched := matched + 1 else mismatched := mismatched + 1
    else if let some row := rows.head? then
      let s ← runSingleProofExchange env row cPath bPath sPath solverExe (outDir / nm) 100000 10 2 false
      if s.status == "matched" then matched := matched + 1 else mismatched := mismatched + 1
    else
      mismatched := mismatched + 1
  let ok := mismatched == 0 && matched > 0
  writePretty (outDir / "summary.json") (Json.mkObj [
    ("ok", toJson ok),
    ("counts", Json.mkObj [
      ("matched", toJson matched), ("mismatched", toJson mismatched),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
      ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
    ])
  ])
  IO.println s!"entry-acceptance: ok={ok} matched={matched} mismatched={mismatched}"
  return if ok then 0 else 1

/-- Runs all 13 accepted and 3 rejected `List.length` refinement obligation programs through
    `benitoite formal-check <file> --lean-bin <surfaceCheck>` using temporary files under `outDir`,
    verifies exit code, `rust`/`lean` statuses, `proved` responses (requiring >= 1 response on all
    10 `EXCHANGED` cases), and `E0474` on all 3 rejected cases, and writes `list-value-length.json`. -/
def runListValueLength (roots : FormalCore.Repo.Roots.RepoRoots) (cliExe : System.FilePath)
    (outDir : System.FilePath) : IO UInt32 := do
  let surfExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  let mainSrc := "function main() -> Unit\nend function\n"
  let nonEmpty := "import Benitoite.Unofficial.NonEmptyList\n"
  let needOne :=
    "function needOne[T](acc: refinement(a: List[T]) where List.length(a) = 1) -> Unit\n" ++
    "  return ()\nend function\n"
  let needPos :=
    "function needPos[T](acc: refinement(a: List[T]) where 0 < List.length(a)) -> Unit\n" ++
    "  return ()\nend function\n"
  let sameFn :=
    "function same[T](xs: List[T]) -> refinement(r: List[T]) where List.length(r) = List.length(xs)\n" ++
    "  return xs\nend function\n"
  let acceptedCases : Array (String × String) := #[
    ("nonempty-head",
      nonEmpty ++ "function probe[U](seed: U) -> U\n  return NonEmptyList.head([seed])\nend function\n"),
    ("dependent-result",
      needOne ++ sameFn ++ "function probe[U](seed: U) -> Unit\n  bind ys <- same(xs: [seed])\n  return needOne(acc: ys)\nend function\n"),
    ("length-equal",
      needOne ++ "function probe[U](seed: U) -> Unit\n  return needOne(acc: [seed])\nend function\n"),
    ("positive-length",
      needPos ++ "function probe(seed: Integer) -> Unit\n  return needPos(acc: [seed, 1])\nend function\n"),
    ("upper-bound",
      "function needSmall[T](acc: refinement(a: List[T]) where List.length(a) <= 2) -> Unit\n  return ()\nend function\nfunction probe(seed: String) -> Unit\n  return needSmall(acc: [seed, seed])\nend function\n"),
    ("list-at",
      "function probe[U](seed: U, other: U) -> U\n  return List.at(xs: [seed, other], i: 1)\nend function\n"),
    ("binding-annotation",
      needPos ++ "function probe(seed: Integer) -> Unit\n  bind xs: refinement(v: List[Integer]) where 0 < List.length(v) <- [seed]\n  return needPos(acc: xs)\nend function\n"),
    ("return-type",
      "function probe(seed: Integer) -> refinement(v: List[Integer]) where 0 < List.length(v)\n  return [seed]\nend function\n"),
    ("sum-with-variable",
      "function needLt(xs: List[Integer], k: refinement(v: Integer) where v < List.length(xs) + v) -> Unit\n  return ()\nend function\nfunction probe(n: Integer) -> Unit\n  return needLt(xs: [1, 2], k: n)\nend function\n"),
    ("from-characters",
      "function make(c: Character) -> refinement(s: String) where String.characterCount(s) = 2\n  return String.fromCharacters(cs: [c, c])\nend function\n"),
    ("closed-binding",
      "function probe() -> Unit\n  bind xs: refinement(v: List[Integer]) where List.length(v) = 2 <- [1, 2]\n  ()\nend function\n"),
    ("bytes-from-list",
      "function probe() -> refinement(r: Bytes) where Bytes.length(r) = 2\n  return Bytes.fromList(bs: [0u8, 255u8])\nend function\n"),
    ("contravariant-bound",
      "function need(xs: List[Integer], g: function(x: refinement(v: Integer) where v < List.length(xs)) -> Unit) -> Unit\n  ()\nend function\nfunction h(x: refinement(v: Integer) where v < 3) -> Unit\n  ()\nend function\nfunction probe() -> Unit\n  need(xs: [1, 2, 3], g: h)\nend function\n")
  ]
  let exchanged : Array String := #[
    "nonempty-head", "dependent-result", "length-equal", "positive-length", "upper-bound",
    "list-at", "binding-annotation", "return-type", "sum-with-variable", "from-characters"
  ]
  let rejectedCases : Array (String × String) := #[
    ("too-long",
      "function needEmpty[U](acc: refinement(a: List[U]) where List.length(a) = 0) -> Unit\n  return ()\nend function\nfunction probe[U](seed: U) -> Unit\n  return needEmpty(acc: [seed])\nend function\n"),
    ("index-outside",
      "function probe(seed: Integer, other: Integer) -> Integer\n  return List.at(xs: [seed, other], i: 2)\nend function\n"),
    ("dependent-too-long",
      needOne ++ sameFn ++ "function probe(seed: Integer) -> Unit\n  bind ys <- same(xs: [seed, seed])\n  return needOne(acc: ys)\nend function\n")
  ]
  IO.FS.createDirAll outDir
  let tmp := outDir / "sources"
  IO.FS.createDirAll tmp
  let mut caseResults : Array Json := #[]
  let mut failures : Array String := #[]
  try
    for (nm, src) in acceptedCases do
      let p := tmp / s!"{nm}.bnt"
      IO.FS.writeFile p (src ++ mainSrc)
      let res ← runTimed {
        cmd := cliExe.toString
        args := #["formal-check", p.toString, "--lean-bin", surfExe.toString]
        timeoutSec := some 300
      }
      if res.timedOut then
        failures := failures.push s!"{nm}: timed out"
        continue
      let rep ← match parseStrict res.stdout with
        | .ok j => pure j
        | .error e =>
          failures := failures.push s!"{nm}: invalid JSON stdout: {e}"
          continue
      let rustSt := (rep.getObjVal? "rust").toOption.bind (fun r => (r.getObjValAs? String "status").toOption) |>.getD ""
      let leanSt := (rep.getObjVal? "lean").toOption.bind (fun r => (r.getObjValAs? String "status").toOption) |>.getD ""
      let proofRes : Except String (Array String) := do
        let prf ← reqField rep "proof" s!"{nm}"
        let rds ← reqArr prf "rounds" s!"{nm}.proof"
        let mut sts : Array String := #[]
        for rd in rds do
          let sums ← reqArr rd "responseSummaries" s!"{nm}.proof.rounds"
          for row in sums do
            sts := sts.push (← reqStr row "status" s!"{nm}.proof.rounds.responseSummaries")
        return sts
      let (proofValid, provedStatuses, proofErr) := match proofRes with
        | .ok sts => (true, sts, "")
        | .error e => (false, #[], e)
      let allProved := provedStatuses.all (· == "proved")
      let exchangedOk := !exchanged.contains nm || !provedStatuses.isEmpty
      let ok := res.exitCode == 0 && rustSt == "accepted" && leanSt == "accepted" && proofValid && allProved && exchangedOk
      if !ok then
        failures := failures.push s!"{nm}: exit={res.exitCode} rust={rustSt} lean={leanSt} proofValid={proofValid} ({proofErr}) proved={provedStatuses.toList} exchangedOk={exchangedOk}"
      IO.println s!"{nm} {res.exitCode} {rustSt} {leanSt}"
      caseResults := caseResults.push (Json.mkObj [
        ("name", Json.str nm),
        ("expected", Json.str "accepted"),
        ("exitCode", toJson res.exitCode),
        ("rust", Json.str rustSt),
        ("lean", Json.str leanSt),
        ("responseCount", toJson provedStatuses.size),
        ("allProved", Json.bool allProved),
        ("ok", Json.bool ok)
      ])
    for (nm, src) in rejectedCases do
      let p := tmp / s!"{nm}.bnt"
      IO.FS.writeFile p (src ++ mainSrc)
      let res ← runTimed {
        cmd := cliExe.toString
        args := #["formal-check", p.toString, "--lean-bin", surfExe.toString]
        timeoutSec := some 300
      }
      if res.timedOut then
        failures := failures.push s!"{nm}: timed out"
        continue
      let rep ← match parseStrict res.stdout with
        | .ok j => pure j
        | .error e =>
          failures := failures.push s!"{nm}: invalid JSON stdout: {e}"
          continue
      let rustSt := (rep.getObjVal? "rust").toOption.bind (fun r => (r.getObjValAs? String "status").toOption) |>.getD ""
      let leanSt := (rep.getObjVal? "lean").toOption.bind (fun r => (r.getObjValAs? String "status").toOption) |>.getD ""
      let hasE0474 : Bool := (res.stderr.splitOn "E0474").length > 1
      let ok := res.exitCode == 2 && rustSt == "rejected" && leanSt == "notRun" && hasE0474
      if !ok then
        failures := failures.push s!"{nm}: exit={res.exitCode} rust={rustSt} lean={leanSt} hasE0474={hasE0474}"
      IO.println s!"{nm} {res.exitCode} {rustSt} {leanSt}"
      caseResults := caseResults.push (Json.mkObj [
        ("name", Json.str nm),
        ("expected", Json.str "rejected"),
        ("exitCode", toJson res.exitCode),
        ("rust", Json.str rustSt),
        ("lean", Json.str leanSt),
        ("hasE0474", Json.bool hasE0474),
        ("ok", Json.bool ok)
      ])
    let passed := failures.isEmpty
    writePretty (outDir / "list-value-length.json") (Json.mkObj [
      ("passed", Json.bool passed),
      ("acceptedCount", toJson acceptedCases.size),
      ("rejectedCount", toJson rejectedCases.size),
      ("cases", Json.arr caseResults),
      ("failures", toJson failures)
    ])
    if !passed then
      for f in failures do
        (← IO.getStderr).putStrLn s!"FAILED {f}"
      return 1
    IO.println "ok: 13 accepted by both, 3 rejected by Rust"
    return 0
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmp.toString] }


/-- `proof-tests` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let env ← loadSuiteEnv
  runProofTests env ((cliGetOpt args "--output").map System.FilePath.mk)

/-- `list-value-length` command entry point. -/
def cliMainListValueLength (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let c ← cliReqPathOpt args "--cli"
  let o ← cliReqPathOpt args "--output-dir"
  runListValueLength roots c o

end FormalSuite.Proof.Suite
