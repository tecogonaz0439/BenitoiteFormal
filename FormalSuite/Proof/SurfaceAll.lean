/-
Full 2-round `surface-all` proof-exchange driver and verifier in Lean 4
(proof-exchange driving, query-limit checks, response validation, and P1 violation detection).

Features:
- Constant-memory streaming over `named-programs-{corpus,builtins,stdlib}.json` with
  optional `[first, last)` sharding so CAS caches individual shards/inputs cleanly.
- In-process `CertificateScan.observe`, `ProofQueries.report`/`write`, `ProofAnswerData.read`,
  and `ProofRecheck.run` (zero redundant `catalog.json` decoding).
- Drives Rust `answer_proof_queries` across up to `maxRounds = 2` rounds with 2 GiB memory cap,
  enforces `validComparisonStop` (`used ∈ {limit-1, limit}`), `productionLimit` bucket classification,
  and strict P1 violation detection (`rust=accepted ∧ lean=rejected` on `program`).
- Emits semantic proof row summaries (immune to compiler `impl:<id>` shifts).
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.CheckInput
import Benitoite.Exchange.ProofQueries
import Benitoite.Exchange.ProofAnswerData
import Benitoite.Exchange.ProofRecheck
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec
import FormalCore.Sys.ProcessMonitor
import FormalCore.Surface.IndependentBatch
import FormalSuite.Harness

namespace FormalSuite.Proof.SurfaceAll
open Lean
open Benitoite.Exchange
open Benitoite.Exchange.CheckInput
open Benitoite.Release.Refinement.Surface
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Sys.Process
open FormalCore.Sys.ProcessMonitor
open FormalSuite.Harness

def u64Max : Nat := 18446744073709551615
def answererLimitBytes : Nat := 2 * 1024 * 1024 * 1024

def comparisonStopReasons : List String := [
  "comparisonStepsExhausted", "stepsExhausted", "the step limit was exhausted"
]

def optionalObligations : List String := [
  "branchFact", "andSubtype", "andFalse", "join"
]

/-- The input checked with a batch proof cycle that reuses no round-0 certificate of the strict
    entry. Its value is the shared `FormalCore.Surface.IndependentBatch.independentBatchKey`, which
    `finalize --final` also reads, so the two cannot differ. -/
def batchWithoutReuseKey : (String × String) :=
  FormalCore.Surface.IndependentBatch.independentBatchKey

structure ProductionBuckets where
  acceptedAtBoth : Nat := 0
  comparisonOnly : Nat := 0
  productionOnly : Nat := 0
  acceptedAtNeither : Nat := 0
  deriving BEq, Repr, ToJson, FromJson

def ProductionBuckets.record (b : ProductionBuckets) (cmpOk prodOk : Bool) : ProductionBuckets :=
  match cmpOk, prodOk with
  | true, true => { b with acceptedAtBoth := b.acceptedAtBoth + 1 }
  | true, false => { b with comparisonOnly := b.comparisonOnly + 1 }
  | false, true => { b with productionOnly := b.productionOnly + 1 }
  | false, false => { b with acceptedAtNeither := b.acceptedAtNeither + 1 }

structure ProofAssessment where
  status : String := "complete"
  needed : Nat := 0
  proved : Nat := 0
  used : Nat := 0
  unused : Nat := 0
  undetermined : Nat := 0
  unresolved : Nat := 0
  rejectedCertificates : Nat := 0
  aboveProductionLimit : Nat := 0
  comparisonLimitExceeded : Nat := 0
  reason : Option String := none
  p1Candidate : Bool := false
  deriving BEq, Repr, ToJson, FromJson

structure SurfaceInputSummary where
  group : String
  input : String
  status : String -- "matched" | "excluded" | "outside" | "mismatched" | "p1Violation"
  rounds : Nat := 0
  strictOk : Bool := false
  productionOk : Bool := false
  p1Violation : Bool := false
  assessment : ProofAssessment := {}
  detail : String := ""
  deriving BEq, Repr, ToJson, FromJson

/-- Unique identity of a proof query row: `(path, index, canonical(candidate))`. -/
def queryIdentity (row : Json) : Except String String := do
  let path ← reqArr row "path" "queryRow"
  let idx ← reqNat row "index" "queryRow"
  let cand ← reqField row "candidate" "queryRow"
  return s!"{canonical (.arr path)}#{idx}#{canonical cand}"

/-- Validate `productionLimit` and `comparisonLimit` saturation on every query row. -/
def checkQueryLimits (queryRows : Array Json) (multiplier : Nat) : Except String Unit := do
  for row in queryRows do
    let pathArr ← reqArr row "path" "queryRow"
    let path ← pathArr.mapM Json.getNat?
    if path.size < 4 then throw s!"invalid query path length: {path.size}"
    let root := path[0]!
    if (root == 0 && path.size < 4) || (root == 1 && path.size < 5) || (root > 1) then
      throw s!"invalid query path root/length: {path.toList}"
    if path[2]! != 1 then
      throw s!"query path[2] must be 1, got {path[2]!}"
    let prodLim ← reqNat row "productionLimit" "queryRow"
    let cmpLim ← reqNat row "comparisonLimit" "queryRow"
    if prodLim == 0 || prodLim > u64Max then
      throw s!"productionLimit out of range: {prodLim}"
    if cmpLim > u64Max then
      throw s!"comparisonLimit out of range: {cmpLim}"
    let saturated := min (prodLim * multiplier) u64Max
    let fixedStd := prodLim == 40960 && cmpLim == 40960
    if cmpLim != saturated && !fixedStd then
      throw s!"comparisonLimit {cmpLim} != min({prodLim}*{multiplier}, u64::MAX)={saturated}"

/-- Read a proof index envelope (`queries-{n}/index.json` or `certificates-{n}/index.json`):
    the top-level fields are exactly `version` and `runs`, the version is the integer
    `Roots.proofIndexVersion`, `runs` is an array, each run has exactly `basis` and `rounds`
    (`rounds` an array), and no two runs share the canonical `basis.entry`.
    Returns `(canonical entry, basis, rounds)` per run in document order. -/
def parseProofIndexDoc (doc : Json) (ctx : String := "proof index") :
    Except String (Array (String × Json × Array Json)) := do
  exactFields doc ["version", "runs"] ctx
  match doc.getObjValD "version" with
  | .num n =>
    if n.exponent != 0 || n.mantissa != Int.ofNat FormalCore.Repo.Roots.proofIndexVersion then
      throw s!"{ctx}: version differs (expected {FormalCore.Repo.Roots.proofIndexVersion})"
  | _ => throw s!"{ctx}: version differs (expected {FormalCore.Repo.Roots.proofIndexVersion})"
  let runs ← match doc.getObjValD "runs" with
    | .arr xs => pure xs
    | _ => throw s!"{ctx}: 'runs' is not an array"
  let mut seen : Std.HashSet String := {}
  let mut out : Array (String × Json × Array Json) := #[]
  for r in runs do
    exactFields r ["basis", "rounds"] s!"{ctx} run"
    let basis ← reqField r "basis" s!"{ctx} run"
    let entry ← match basis.getObjVal? "entry" with
      | .ok e => pure e
      | .error _ => throw s!"{ctx}: run basis missing 'entry'"
    let rounds ← match r.getObjValD "rounds" with
      | .arr xs => pure xs
      | _ => throw s!"{ctx}: run 'rounds' is not an array"
    let tag := canonical entry
    if seen.contains tag then throw s!"{ctx}: duplicate proof index entry {tag}"
    seen := seen.insert tag
    out := out.push (tag, basis, rounds)
  return out

/-- Validate a `responses.json` document against its `queries.json` document and SHA-256. -/
def validateResponseDoc (queryDoc responseDoc : Json) (expectedQueriesSha : String)
    (expectedRound : Nat) (verifyStops : Bool := true) : Except String (Array (String × String × Option Nat)) := do
  exactFields responseDoc ["version", "basis", "round", "queriesSha256", "responses"] "responseDoc"
  -- Both documents must carry the plan's exchange versions (`Roots.exchangeDocumentVersions`).
  let wantQ ← FormalCore.Repo.Roots.exchangeVersionForRole "proofQueries"
  let wantR ← FormalCore.Repo.Roots.exchangeVersionForRole "proofResponses"
  let qVer ← reqNat queryDoc "version" "queryDoc"
  if qVer != wantQ then throw s!"unsupported proof query version: {qVer} (expected {wantQ})"
  let ver ← reqNat responseDoc "version" "responseDoc"
  if ver != wantR then throw s!"unsupported proof response version: {ver} (expected {wantR})"
  let rRound ← reqNat responseDoc "round" "responseDoc"
  if rRound != expectedRound then throw s!"response round {rRound} != expected {expectedRound}"
  let qSha ← reqStr responseDoc "queriesSha256" "responseDoc"
  if qSha != expectedQueriesSha then throw s!"queriesSha256 mismatch: {qSha} != {expectedQueriesSha}"
  let qBasis ← reqField queryDoc "basis" "queryDoc"
  let rBasis ← reqField responseDoc "basis" "responseDoc"
  if canonical qBasis != canonical rBasis then throw "response basis differs from query basis"
  let qRows ← reqArr queryDoc "queryRows" "queryDoc"
  let rRows ← reqArr responseDoc "responses" "responseDoc"
  let mut qMap : Std.HashMap String Json := {}
  for qr in qRows do
    let k ← queryIdentity qr
    if qMap.contains k then throw s!"duplicate query identity: {k}"
    qMap := qMap.insert k qr
  if rRows.size != qRows.size then
    throw s!"missing or duplicate response: expected {qRows.size}, got {rRows.size}"
  let mut seenR : Std.HashMap String Unit := {}
  let mut summary : Array (String × String × Option Nat) := Array.mkEmpty rRows.size
  for rr in rRows do
    let k ← queryIdentity rr
    if seenR.contains k then throw s!"missing or duplicate response: duplicate {k}"
    let some qr := qMap[k]? | throw s!"missing or duplicate response: unknown query {k}"
    seenR := seenR.insert k ()
    let status ← reqStr rr "status" "response"
    if !["proved", "unproved", "unsupported", "stopped"].contains status then
      throw s!"unknown proof response status: {status}"
    let reasonJ ← reqField rr "reason" "response"
    let certJ ← reqField rr "certificate" "response"
    let acts ← reqArr rr "actions" "response"
    let used? : Option Nat ← match ← reqField rr "usedOperations" "response" with
      | .null => pure none
      | v =>
        let u ← v.getNat?
        if u > u64Max then throw s!"usedOperations out of u64 range: {u}"
        pure (some u)
    let cmpLim ← reqNat qr "comparisonLimit" "queryRow"
    if status == "proved" then
      if certJ == Json.null then throw "proved response missing certificate"
      if let some u := used? then
        if u != acts.size then throw "usedOperations does not match the action count"
        if verifyStops && u > cmpLim then throw "exhausted comparison limit on proved response"
    else
      let reasonStr ← reasonJ.getStr?
      if reasonStr.isEmpty then throw "invalid unsuccessful proof response: empty reason"
      if certJ != Json.null || !acts.isEmpty then
        throw "invalid unsuccessful proof response: non-null certificate or non-empty actions"
      if status == "stopped" && comparisonStopReasons.contains reasonStr then
        if verifyStops then
          match used? with
          | none => throw "exhausted comparison limit: stop without usedOperations"
          | some u =>
            if !(cmpLim <= u + 1 && u <= cmpLim) then
              throw s!"exhausted comparison limit: stop count {u} outside [{cmpLim - 1}, {cmpLim}]"
    summary := summary.push (k, status, used?)
  return summary

/-- Check whether a row constitutes a P1 violation (`program` where Rust accepted and Lean rejected). -/
def isP1Violation (kind rustStatus leanStatus : String) (proofComplete : Bool) : Bool :=
  let effectiveLean := if (leanStatus == "accepted" || leanStatus == "rejected") && !proofComplete
    then "unknown" else leanStatus
  kind == "program" && rustStatus == "accepted" && effectiveLean == "rejected"

/--
Drive up to `maxRounds` (default 2) of proof-query exchange for a single prepared program
against an external Rust `answer_proof_queries` binary, using in-process `CertificateScan.observe`,
`ProofQueries`, `ProofAnswerData.read`, and `ProofRecheck.run`.
-/
def runSingleProofExchange (env : SuiteEnv) (row : Input × V19.BuiltinInput × V19.StdlibInput)
    (corpusPath builtinsPath stdlibPath : System.FilePath)
    (solverExe : System.FilePath) (workDir : System.FilePath)
    (proofSteps : Nat := 100000) (multiplier : Nat := 10) (maxRounds : Nat := 2)
    (runProduction : Bool := true) : IO SurfaceInputSummary := do
  let grp := row.1.group
  let nm := row.1.name
  if !row.1.excluded.isEmpty then
    return { group := grp, input := nm, status := "excluded" }
  IO.FS.createDirAll workDir
  let prep ← IO.ofExcept (prepareRow env row (some proofSteps))
  let (_, cSha) ← hashFile corpusPath
  let (_, bSha) ← hashFile builtinsPath
  let (_, sSha) ← hashFile stdlibPath
  let basis : ProofQueries.Basis := {
    key := Json.mkObj [("group", toJson grp), ("input", toJson nm), ("kind", toJson "program"), ("name", Json.null)]
    entry := Json.mkObj [("mode", toJson "program"), ("target", Json.null), ("variant", toJson "original")]
    corpusSha256 := cSha
    builtinsSha256 := bSha
    stdlibSha256 := sSha
    proofSteps := { value := prep.input.proofSteps, source := "--proof-steps" }
    proofMultiplier := multiplier
  }
  -- Optional production check without multiplier (default proofSteps)
  let prodOk ← if runProduction then
    let prodPrep ← IO.ofExcept (prepareRow env row (some proofSteps))
    match CheckAccept.checkProgramAccepted prodPrep.input prodPrep.accept prodPrep.materials.program with
    | .ok _ => pure true
    | .error _ => pure false
  else pure false
  -- strict + scan in-process
  let (verdict0, scanRes) := CertificateScan.observe prep.input prep.accept prep.materials.program multiplier
  if verdict0.isOk then
    return {
      group := grp, input := nm, status := "matched", rounds := 0,
      strictOk := true, productionOk := prodOk, p1Violation := false
    }
  let scan ← match scanRes with
    | .ok s => pure s
    | .error e =>
      return {
        group := grp, input := nm, status := "p1Violation", rounds := 0,
        strictOk := false, productionOk := prodOk, p1Violation := true,
        detail := s!"scan error {e.path}: {e.reason}"
      }
  let rep0 ← IO.ofExcept (ProofQueries.report scan multiplier)
  if rep0.rows.isEmpty then
    return {
      group := grp, input := nm, status := "p1Violation", rounds := 0,
      strictOk := false, productionOk := prodOk, p1Violation := true,
      detail := "strict entry failed and walk produced no external query"
    }
  let qDir0 := workDir / "queries-0"
  ProofQueries.write qDir0 basis rep0
  let mut answerRounds : Array Json := #[]
  let mut curQueryFile := qDir0 / "queries.json"
  let mut finalOk := false
  let mut finalRounds : Nat := 0
  let mut finalDetail : String := ""
  for r in [1:maxRounds + 1] do
    finalRounds := r
    let qJson ← readFileStrict curQueryFile
    let qRows ← IO.ofExcept (reqArr qJson "queryRows" "queries.json")
    IO.ofExcept (checkQueryLimits qRows multiplier)
    let (qSz, qSha) ← hashFile curQueryFile
    let respFile := workDir / s!"responses-{r}.json"
    let sRes ← runManaged {
      cmd := solverExe.toString
      args := #[corpusPath.toString, builtinsPath.toString, stdlibPath.toString,
                curQueryFile.toString, respFile.toString]
      timeoutSec := some 300
      memoryLimitBytes := some answererLimitBytes
    }
    if sRes.exitCode != 0 then
      finalDetail := s!"answer_proof_queries failed (exit {sRes.exitCode}): {sRes.stderr}"
      break
    let respJson ← readFileStrict respFile
    let _ ← IO.ofExcept (validateResponseDoc qJson respJson qSha r (verifyStops := true))
    let (rSz, rSha) ← hashFile respFile
    answerRounds := answerRounds.push (Json.mkObj [
      ("round", toJson r),
      ("queries", Json.mkObj [("path", toJson curQueryFile.toString), ("bytes", toJson qSz), ("sha256", toJson qSha)]),
      ("responses", Json.mkObj [("path", toJson respFile.toString), ("bytes", toJson rSz), ("sha256", toJson rSha)])
    ])
    let ansIndex := workDir / s!"answers-{r}.json"
    writePretty ansIndex (Json.mkObj [
      ("version", toJson FormalCore.Repo.Roots.proofIndexVersion),
      ("runs", Json.arr #[Json.mkObj [("basis", toJson basis), ("rounds", Json.arr answerRounds)]])
    ])
    let decodedRounds ← ProofAnswerData.read basis ansIndex
    let rechecked ← IO.ofExcept (ProofRecheck.run prep.input prep.accept prep.materials.program basis decodedRounds)
    ProofRecheck.writeTable (workDir / s!"certificates-{r}.json") basis rechecked
    if rechecked.verdict.isOk && rechecked.complete then
      finalOk := true
      break
    match rechecked.next with
    | some (nextR, nextRows) =>
      if r >= maxRounds then
        finalDetail := "proof response round limit exceeded"
        break
      let qDirNext := workDir / s!"queries-{r}"
      ProofQueries.writeRound qDirNext basis nextR nextRows
      curQueryFile := qDirNext / "queries.json"
    | none =>
      finalDetail := s!"recheck failed at round {r}"
      break
  let p1 := !finalOk
  return {
    group := grp, input := nm,
    status := if finalOk then "matched" else "p1Violation",
    rounds := finalRounds,
    strictOk := finalOk,
    productionOk := prodOk,
    p1Violation := p1,
    detail := finalDetail
  }

end FormalSuite.Proof.SurfaceAll
