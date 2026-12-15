/-
Faithful Lean 4 implementations of the program, sharded, batch3 profile, and named-input stages:
- `program-desugar`, `program-builtins`, `program-coverage` (3 stages)
- `desugar`, `builtins`, `coverage-program` (3 per-input sharded stages)
- `batch-profile-{b3,blocks,g2,g3,k3,k4,m1,t3}` (8 stages)
- `named-input-{named-types,named-declarations,named-calls,named-static-calls,
  named-positional-holes,named-annotation-only,independent-program,extensible-package,
  generated-record-property,checked-index-replay}` (10 stages)

All stages invoke the real compiled Lean binaries (`desugarDiff`, `builtinCheck`,
`coverageDiff`, `coverageProgramDiff`, `surfaceCheck`, `surfaceCheckAll`) and
`answer_proof_queries` where proof exchange is required.
-/
import Lean.Data.Json
import Std.Data.HashSet
import Std.Data.HashMap
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Crypto.Sha256
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec
import FormalSuite.Exchange.P1Scope
import FormalSuite.Proof.SurfaceExchange
import FormalSuite.Exchange.Group3Standalone

namespace FormalSuite.Exchange.Group3Programs
open Lean
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Crypto.Sha256
open FormalCore.Repo.Roots
open FormalCore.Sys.Process
open FormalSuite.Exchange.P1Scope
open FormalSuite.Proof.SurfaceExchange
open FormalSuite.Exchange.Group3Standalone

/-- Lightweight direct spawn with strict wall-clock timeout (parent `formalSuite` is already
    monitored as a process group for aggregate RSS). Avoids per-case `perl`/`ps` fork overhead
    when iterating over 1,000+ sharded inputs. -/
private def runFastTimed (exe : System.FilePath) (args : Array String) (timeoutSec : Nat := 60) :
    IO (Nat × String × String × Bool) := do
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := args
    stdin := .null
    stdout := .piped
    stderr := .piped
    setsid := true
  }
  let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let doneRef ← IO.mkRef false
  let timedOutRef ← IO.mkRef false
  let watchTask ← IO.asTask (prio := .dedicated) do
    let limitMs := timeoutSec * 1000
    while !(← doneRef.get) do
      let now ← IO.monoMsNow
      if now - t0 > limitMs then
        timedOutRef.set true
        try child.kill catch _ => pure ()
        break
      IO.sleep 100
  let code ← child.wait
  doneRef.set true
  let _ := watchTask.get
  let stdout ← IO.ofExcept outTask.get
  let stderr ← IO.ofExcept errTask.get
  return (code.toNat, stdout, stderr, ← timedOutRef.get)

private def runToolTimed (exe : System.FilePath) (args : Array String) (timeoutSec : Nat := 600) :
    IO (Nat × String × String) := do
  let res ← runTimed {
    cmd := exe.toString
    args := args
    timeoutSec := some timeoutSec
  }
  if res.timedOut then
    throw (IO.userError s!"{exe} timed out after {timeoutSec}s")
  return (res.exitCode, res.stdout, res.stderr)

private def hasExactKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kvs => kvs.size == keys.length && keys.all (fun k => kvs.contains k)
  | _ => false

private def jObjSet (j : Json) (k : String) (v : Json) : Except String Json :=
  match j with
  | .obj kvs =>
    let has := kvs.contains k
    let base := kvs.toList.map fun (k', v') => if k' == k then (k', v) else (k', v')
    return Json.mkObj (if has then base else base ++ [(k, v)])
  | _ => throw s!"expected JSON object to set '{k}'"

private def mkBaseTy (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", Json.str name)])]

/-! ## 1. Whole-program stages (`program-desugar`, `program-builtins`, `program-coverage`) -/

/-- Truthiness of `entry.get("excluded")`: non-empty JSON array or `true`. -/
def isManifestExcluded (entry : Json) : Except String Bool :=
  match entry.getObjVal? "excluded" with
  | .ok (.arr xs) => pure (!xs.isEmpty)
  | .ok .null => pure false
  | .ok (.bool b) => pure b
  | .error _ => pure false
  | .ok other => throw s!"program-desugar: invalid excluded field: {Json.compress other}"

private def parseExactCountFields (lbl : String) (obj : Json) : Except String (Nat × Nat × Nat × Nat) := do
  exactFields obj ["matched", "mismatched", "outside", "excluded"] lbl
  let m ← reqNat obj "matched" lbl
  let mis ← reqNat obj "mismatched" lbl
  let o ← reqNat obj "outside" lbl
  let e ← reqNat obj "excluded" lbl
  return (m, mis, o, e)

private def countsJson (m mis o e : Nat) : Json :=
  Json.mkObj [
    ("matched", toJson m), ("mismatched", toJson mis),
    ("outside", toJson o), ("excluded", toJson e)
  ]

/--
Pure expected-count calculation for `program-desugar` (`computeProgramDesugarExpected`).
Returns `(expectedByGroup, droppedByGroup, totalMatchedDefs)`.
-/
def computeProgramDesugarExpected (programs : Array Json)
    (removedMap : Std.HashMap String (Array String)) :
    Except String (Json × Json × Nat) := do
  let mut expPairs : List (String × Json) := []
  let mut dropPairs : List (String × Json) := []
  let mut totalMatchedDefs : Nat := 0
  for group in ["golden", "random"] do
    let mut expProgM := 0; let mut expProgO := 0; let mut expProgE := 0
    let mut expDefM := 0; let mut expDefO := 0
    let mut dropProgO := 0; let mut dropDefO := 0
    for entry in programs do
      if (entry.getObjValAs? String "group").toOption != some group then continue
      let nm ← entry.getObjValAs? String "name"
      let defs ← entry.getObjValAs? Nat "definitions"
      let excluded ← isManifestExcluded entry
      let pk := group ++ "\x00" ++ nm
      if removedMap.contains pk then
        if excluded then throw s!"program-desugar: removed P1 input '{nm}' is excluded"
        expProgO := expProgO + 1; dropProgO := dropProgO + 1
        expDefO := expDefO + defs; dropDefO := dropDefO + defs
        continue
      let scopes ← match entry.getObjVal? "scopes" with
        | .ok (.obj kvs) => pure kvs
        | _ => throw s!"program-desugar: '{nm}' missing scopes"
      let mut outCnt := 0; let mut sumCnt := 0
      for (sk, sv) in scopes.toArray do
        if sk != "inScope" && sk != "accessor" && sk != "outOfScope" then
          throw s!"program-desugar: '{nm}' invalid scope key '{sk}'"
        let v ← sv.getNat?
        sumCnt := sumCnt + v
        if sk == "outOfScope" then outCnt := v
      if sumCnt != defs then
        throw s!"program-desugar: '{nm}' scope sum ({sumCnt}) != definitions ({defs})"
      expDefO := expDefO + outCnt
      expDefM := expDefM + (defs - outCnt)
      if excluded then
        if defs != 0 then throw s!"program-desugar: excluded '{nm}' has definitions"
        expProgE := expProgE + 1
      else if outCnt > 0 || defs == 0 then
        expProgO := expProgO + 1
      else
        expProgM := expProgM + 1
    totalMatchedDefs := totalMatchedDefs + expDefM
    expPairs := expPairs ++ [(group, Json.mkObj [
      ("programs", countsJson expProgM 0 expProgO expProgE),
      ("definitions", countsJson expDefM 0 expDefO 0)
    ])]
    dropPairs := dropPairs ++ [(group, Json.mkObj [
      ("programs", countsJson 0 0 dropProgO 0),
      ("definitions", countsJson 0 0 dropDefO 0)
    ])]
  if totalMatchedDefs == 0 then
    throw "program-desugar: no comparable definitions in manifest"
  return (Json.mkObj expPairs, Json.mkObj dropPairs, totalMatchedDefs)

/--
Pure gate verification of a `desugarDiff` report against `exchange-manifest.json` programs
and `removedMap`. Compares exact 4-key count objects (rejecting missing or extra keys).
Returns `(expectedJson, observedJson, gateError?)`.
-/
def evaluateProgramDesugarGate (report : Json) (programs : Array Json)
    (removedMap : Std.HashMap String (Array String)) :
    Except String (Json × Json × Option String) := do
  let (expectedJson, droppedJson, _) ← computeProgramDesugarExpected programs removedMap
  let mut obsPairs : List (String × Json) := []
  let mut firstErr : Option String := none
  match report.getObjVal? "mismatches" with
  | .ok (.arr ms) =>
    if !ms.isEmpty then
      firstErr := some s!"program desugar mismatches: {ms.size} found"
  | _ => throw "program-desugar: report missing mismatches array"
  for group in ["golden", "random"] do
    let gRep ← report.getObjVal? group
    let gExp ← expectedJson.getObjVal? group
    let gDrop ← droppedJson.getObjVal? group
    let mut kindObsPairs : List (String × Json) := []
    for kind in ["programs", "definitions"] do
      let kRep ← gRep.getObjVal? kind
      let kExp ← gExp.getObjVal? kind
      let kDrop ← gDrop.getObjVal? kind
      let (om, omis, oo, oe) ← parseExactCountFields s!"program-desugar/{group}.{kind}" kRep
      let (_, _, dropO, _) ← parseExactCountFields s!"dropped/{group}.{kind}" kDrop
      let obsObj := countsJson om omis (oo + dropO) oe
      kindObsPairs := kindObsPairs ++ [(kind, obsObj)]
      if firstErr.isNone && canonical obsObj != canonical kExp then
        firstErr := some s!"{group}: desugar {kind}: expected {canonical kExp}, got {canonical obsObj} (including {dropO} removed P1 outside)"
    obsPairs := obsPairs ++ [(group, Json.mkObj kindObsPairs)]
  return (expectedJson, Json.mkObj obsPairs, firstErr)

private def checkProgramDesugarCounts (formalRoot : System.FilePath) (report : Json)
    (removed : Array OutsideInputRow) (gateSummaryPath : System.FilePath) : IO Unit := do
  let manifest ← readFileStrict (formalRoot / "exchange" / "desugar_export" / "exchange-manifest.json")
  let programs ← match manifest.getObjVal? "programs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "exchange-manifest.json missing programs")
  let byGroup := manifest.getObjVal? "p1OutsideByGroup" |>.toOption
  let expMap ← expectedInputsMap programs byGroup
  let mut fixedNonEmpty : Std.HashMap String (Array String) := {}
  for (pk, names) in expMap.toArray do
    if !names.isEmpty then fixedNonEmpty := fixedNonEmpty.insert pk (names.qsort (· < ·))
  let mut removedMap : Std.HashMap String (Array String) := {}
  for r in removed do
    removedMap := removedMap.insert (r.group ++ "\x00" ++ r.input) (r.names.qsort (· < ·))
  if removedMap.size != fixedNonEmpty.size then
    throw (IO.userError s!"program-desugar: removed P1 count ({removedMap.size}) != manifest expected ({fixedNonEmpty.size})")
  for (pk, names) in fixedNonEmpty.toArray do
    if removedMap[pk]? != some names then
      throw (IO.userError s!"program-desugar: removed P1 names mismatch for key")
  let (expJson, obsJson, err?) ← IO.ofExcept (evaluateProgramDesugarGate report programs removedMap)
  let summary := Json.mkObj [
    ("passed", Json.bool err?.isNone),
    ("expected", expJson),
    ("observed", obsJson),
    ("error", match err? with | some e => Json.str e | none => Json.null)
  ]
  writePretty gateSummaryPath summary
  if let some err := err? then
    throw (IO.userError err)

def runProgramStage (formalRoot : System.FilePath) (stage : String)
    (toolBin : System.FilePath) (desugarDir workDir : System.FilePath)
    (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let scopeDir := workDir / "p1-scope"
  let removed ← prepareScopedProgramDocuments formalRoot desugarDir scopeDir true (stage != "program-coverage")
  let scC := scopeDir / "named-programs-corpus.json"
  let scB := scopeDir / "named-programs-builtins.json"
  let scS := scopeDir / "named-programs-stdlib.json"
  let scCov := scopeDir / "named-programs-coverage.json"
  try
    match stage with
    | "program-desugar" =>
      let repPath := outReport.getD (workDir / "report.json")
      let (rc, _, err) ← runToolTimed toolBin #[scC.toString, scB.toString, scS.toString, repPath.toString] 600
      if rc != 0 then throw (IO.userError s!"program-desugar: desugarDiff exited {rc}: {err}")
      let rep ← readFileStrict repPath
      checkProgramDesugarCounts formalRoot rep removed (workDir / "gate-summary.json")
      IO.println s!"program-desugar: verified ({removed.size} P1-outside inputs filtered, 0 mismatches)"
    | "program-builtins" =>
      let repPath := outReport.getD (workDir / "builtin-report.json")
      let (rc, _, err) ← runToolTimed toolBin #[scC.toString, scB.toString, scS.toString, repPath.toString] 600
      if rc != 0 then throw (IO.userError s!"program-builtins: builtinCheck exited {rc}: {err}")
      let rep ← readFileStrict repPath
      let checked ← IO.ofExcept (rep.getObjValAs? Nat "checkedInputs")
      let errs ← match rep.getObjVal? "errors" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "builtinCheck missing errors")
      let inps ← match rep.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "builtinCheck missing inputs")
      let sm ← IO.ofExcept (rep.getObjValAs? Nat "summaryMismatchCount")
      let nc ← IO.ofExcept (rep.getObjValAs? Nat "nonconvergedCount")
      if checked == 0 || !errs.isEmpty || inps.size != checked || sm != 0 || nc != 0 then
        throw (IO.userError s!"program-builtins gate failed: checked={checked}, errs={errs.size}, sm={sm}, nc={nc}")
      IO.println s!"program-builtins: verified ({checked} inputs, 0 errors)"
    | "program-coverage" =>
      let repPath := outReport.getD (workDir / "named-programs-coverage-report.json")
      let (rc, _, err) ← runToolTimed toolBin #[scCov.toString, scB.toString, repPath.toString] 600
      if rc != 0 then throw (IO.userError s!"program-coverage: coverageProgramDiff exited {rc}: {err}")
      let rep ← readFileStrict repPath
      let cases ← IO.ofExcept (rep.getObjValAs? Nat "cases")
      let matched ← IO.ofExcept (rep.getObjValAs? Nat "matched")
      let mismatched ← IO.ofExcept (rep.getObjValAs? Nat "mismatched")
      let fuel ← IO.ofExcept (rep.getObjValAs? Nat "fuelExhausted")
      if cases == 0 || matched != cases || mismatched != 0 || fuel != 0 then
        throw (IO.userError s!"program-coverage gate failed: cases={cases}, matched={matched}, mismatched={mismatched}, fuel={fuel}")
      IO.println s!"program-coverage: verified ({matched}/{cases} cases matched)"
    | other => throw (IO.userError s!"unknown program stage: {other}")
  finally
    -- Remove multi-GB filtered corpus intermediate after gate check; preserve
    -- `p1-scope/scoped-hashes.json`, `p1-scope/outside-inputs.json`, `gate-summary.json`, and report JSON.
    for f in [scC, scB, scS, scCov] do
      if (← f.pathExists) then IO.FS.removeFile f

/-! ## 2. Per-input sharded comparison stages (`desugar`, `builtins`, `coverage-program`) -/

private def writeSingleInputFile (dst : System.FilePath) (hdr : StreamHeader)
    (rawElem : ByteArray) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  let h ← IO.FS.Handle.mk dst .write
  h.putStr "{"
  for (k, v) in hdr.fields do
    h.putStr (Json.compress (.str k) ++ ":" ++ Json.compress v ++ ",")
  h.putStr "\"inputs\":["
  h.write rawElem
  h.putStr "]}\n"
  h.flush

/--
Per-input comparison stage for `desugar`, `builtins`, or `coverage-program`, matching
per-input shard comparison 1-to-1:
- Validates corpus and sidecar versions (from `Roots.exchangeVersionForRole`) and `standardTable`.
- Launches the real compiled Lean binary on EVERY selected input (never silently skipping
  excluded, P1-outside, outOfScope, or empty inputs into a passing bucket).
- Applies the exact per-input comparison judgment (the input must own the definition, exact 4-key `definitions`,
  `len(definitions) > 0`, `count > 0`, `rc == 0`) to classify each item as
  `comparison = "matched" | "mismatched"` and `leanStatus = "accepted" | "unknown"`.
-/
def runProgramShardStage (formalRoot : System.FilePath) (stage : String)
    (toolBin : System.FilePath) (desugarDir workDir : System.FilePath)
    (outReport : System.FilePath) (perCaseTimeoutSec : Nat := 60)
    (filterKeys : Option (Std.HashSet String) := none)
    (allowMismatches : Bool := false)
    (firstIdx : Nat := 0) (lastIdx? : Option Nat := none) : IO Unit := do
  if perCaseTimeoutSec == 0 then
    throw (IO.userError s!"{stage}: per-case timeout must be positive (got 0)")
  IO.FS.createDirAll workDir
  let catalog ← loadCatalogInfo formalRoot
  let cPath := desugarDir / "named-programs-corpus.json"
  let bPath := desugarDir / "named-programs-builtins.json"
  let sPath := desugarDir / "named-programs-stdlib.json"
  let covPath := desugarDir / "named-programs-coverage.json"
  let corpusVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tableVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covProgVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")

  let loadSidecar (p : System.FilePath) (expVer : Nat) (lbl : String) :
      IO (StreamHeader × Array (String × String) × Std.HashMap String (ByteArray × Json)) := do
    let orderRef ← IO.mkRef (#[] : Array (String × String))
    let mapRef ← IO.mkRef ({} : Std.HashMap String (ByteArray × Json))
    let hdr ← streamArrayFile p "inputs" fun _ _ raw => do
      let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"{lbl} invalid UTF-8")
      let elem ← IO.ofExcept (parseStrict txt)
      let g ← IO.ofExcept (elem.getObjValAs? String "group")
      let n ← IO.ofExcept (elem.getObjValAs? String "name")
      let pk := g ++ "\x00" ++ n
      orderRef.modify (·.push (g, n))
      mapRef.modify (·.insert pk (raw, elem))
    match hdr.get? "version" with
    | some (.num v) => if v != (expVer : JsonNumber) then throw (IO.userError s!"{lbl}: version mismatch {v}")
    | _ => throw (IO.userError s!"{lbl}: missing version")
    if lbl != "coverage" then
      let some stbl := hdr.get? "standardTable"
        | throw (IO.userError s!"{lbl}: missing standardTable")
      if canonical stbl != canonical catalog.identityJson then
        throw (IO.userError s!"{lbl}: standardTable identity mismatch")
    return (hdr, ← orderRef.get, ← mapRef.get)

  let (bHdr, bOrder, bMap) ← loadSidecar bPath tableVer "builtins"
  let (sHdr, sOrder, sMap) ← loadSidecar sPath tableVer "stdlib"
  if bOrder != sOrder then throw (IO.userError s!"{stage}: builtins/stdlib input order differs")
  let covData? ← if stage == "coverage-program" then do
    let d ← loadSidecar covPath covProgVer "coverage"
    if d.2.1 != bOrder then throw (IO.userError "coverage-program: coverage/builtins order differs")
    pure (some d)
  else pure none

  -- Read and verify actual corpus header (version + standardTable) before launching binaries
  let cHdr ← streamArrayFile cPath "inputs" fun _ _ _ => pure ()
  match cHdr.get? "version" with
  | some (.num v) => if v != (corpusVer : JsonNumber) then throw (IO.userError s!"{stage}: corpus version mismatch {v}")
  | _ => throw (IO.userError s!"{stage}: corpus missing version")
  let some cStdTbl := cHdr.get? "standardTable"
    | throw (IO.userError s!"{stage}: corpus missing standardTable")
  if canonical cStdTbl != canonical catalog.identityJson then
    throw (IO.userError s!"{stage}: corpus standardTable identity mismatch")

  -- Compute full-corpus P1-outside keys and check against approved expectations
  let approvedOutside ← P1Scope.loadApprovedOutside formalRoot
  let mut p1Outside : Std.HashSet String := {}
  let mut unapprovedOutside : Array String := #[]
  for (g, n) in bOrder do
    let pk := g ++ "\x00" ++ n
    let outs ← IO.ofExcept (outsideReferences catalog.outsideNames bMap[pk]!.2 sMap[pk]!.2)
    if !outs.isEmpty then
      p1Outside := p1Outside.insert pk
      if !approvedOutside.contains pk then
        unapprovedOutside := unapprovedOutside.push s!"{g}/{n}"

  let matchedRef ← IO.mkRef (0 : Nat)
  let mismatchedRef ← IO.mkRef (0 : Nat)
  let itemsRef ← IO.mkRef (#[] : Array Json)
  let errorsRef ← IO.mkRef (#[] : Array String)
  let invTotalRef ← IO.mkRef (0 : Nat)
  let invExclRef ← IO.mkRef (0 : Nat)
  let invOutRef ← IO.mkRef (0 : Nat)
  let invEmptyCovRef ← IO.mkRef (0 : Nat)
  let invUnappRef ← IO.mkRef (#[] : Array String)

  let pendingRef ← IO.mkRef (#[] : Array (String × String × String × ByteArray × Nat))

  let flushBatch : IO Unit := do
    let batch ← pendingRef.modifyGet fun arr => (arr, #[])
    if batch.isEmpty then return
    let workerCount : Nat := min 4 batch.size
    let chunkSize : Nat := (batch.size + workerCount - 1) / workerCount
    let runSlice (wid startIdx endIdx : Nat) : IO (Nat × Nat × Array Json × Array String) := do
      let wDir := workDir / s!"w{wid}"
      IO.FS.createDirAll wDir
      let mut locM := 0; let mut locMis := 0
      let mut locItems : Array Json := #[]
      let mut locErrs : Array String := #[]
      for bi in [startIdx:endIdx] do
        let (g, n, pk, raw, defSz) := batch[bi]!
        let keyStr := s!"{g}/{n}"
        if stage == "coverage-program" then
          let some (covHdr, _, covMap) := covData? | throw (IO.userError "missing coverage data")
          let (covRaw, covElem) := covMap[pk]!
          let ms := match covElem.getObjVal? "matches" with | .ok (.arr xs) => xs.size | _ => 0
          let bs := match covElem.getObjVal? "bindings" with | .ok (.arr xs) => xs.size | _ => 0
          let cnt := ms + bs
          let s0 := wDir / "source-0.json"
          let s1 := wDir / "source-1.json"
          let repP := wDir / "single-report.json"
          if (← repP.pathExists) then IO.FS.removeFile repP
          writeSingleInputFile s0 covHdr covRaw
          writeSingleInputFile s1 bHdr bMap[pk]!.1
          let (rc, _, err, timedOut) ← runFastTimed toolBin #[s0.toString, s1.toString, repP.toString] perCaseTimeoutSec
          let ok ← if !timedOut && rc == 0 && (← repP.pathExists) then do
            let rep ← readFileStrict repP
            pure (
              cnt > 0 &&
              (rep.getObjValAs? Nat "cases").toOption == some cnt &&
              (rep.getObjValAs? Nat "matched").toOption == some cnt &&
              (rep.getObjValAs? Nat "mismatched").toOption == some 0 &&
              (rep.getObjValAs? Nat "fuelExhausted").toOption == some 0 &&
              (rep.getObjValAs? Nat "outOfScope").toOption == some 0 &&
              (rep.getObjValAs? Nat "inputs").toOption == some 1
            )
          else pure false
          if ok then
            locM := locM + 1
            locItems := locItems.push (Json.mkObj [
              ("group", Json.str g), ("name", Json.str n),
              ("comparison", Json.str "matched"), ("leanStatus", Json.str "accepted")
            ])
          else
            locMis := locMis + 1
            locErrs := locErrs.push s!"{keyStr}: coverageProgramDiff mismatched rc={rc} timedOut={timedOut} {err}"
            locItems := locItems.push (Json.mkObj [
              ("group", Json.str g), ("name", Json.str n),
              ("comparison", Json.str "mismatched"), ("leanStatus", Json.str "unknown")
            ])
        else
          let s0 := wDir / "source-0.json"
          let s1 := wDir / "source-1.json"
          let s2 := wDir / "source-2.json"
          let repP := wDir / "single-report.json"
          if (← repP.pathExists) then IO.FS.removeFile repP
          writeSingleInputFile s0 cHdr raw
          writeSingleInputFile s1 bHdr bMap[pk]!.1
          writeSingleInputFile s2 sHdr sMap[pk]!.1
          let (rc, _, err, timedOut) ← runFastTimed toolBin #[s0.toString, s1.toString, s2.toString, repP.toString] perCaseTimeoutSec
          if stage == "desugar" then
            let ok ← if !timedOut && rc == 0 && (← repP.pathExists) then do
              let rep ← readFileStrict repP
              match rep.getObjVal? g, rep.getObjVal? "mismatches" with
              | .ok gObj, .ok (.arr ms) =>
                match gObj.getObjVal? "programs", gObj.getObjVal? "definitions" with
                | .ok pObj, .ok dObj =>
                  match parseExactCountFields "programs" pObj, parseExactCountFields "definitions" dObj with
                  | .ok (pm, pmis, po, pe), .ok (dm, dmis, do_, de) =>
                    let ownsInput := pm + pmis + po + pe == 1
                    pure (ownsInput && defSz > 0 && dm == defSz && dmis == 0 && do_ == 0 && de == 0 && ms.isEmpty)
                  | _, _ => pure false
                | _, _ => pure false
              | _, _ => pure false
            else pure false
            if ok then
              locM := locM + 1
              locItems := locItems.push (Json.mkObj [
                ("group", Json.str g), ("name", Json.str n),
                ("comparison", Json.str "matched"), ("leanStatus", Json.str "accepted")
              ])
            else
              locMis := locMis + 1
              locErrs := locErrs.push s!"{keyStr}: desugarDiff mismatched rc={rc} timedOut={timedOut} {err}"
              locItems := locItems.push (Json.mkObj [
                ("group", Json.str g), ("name", Json.str n),
                ("comparison", Json.str "mismatched"), ("leanStatus", Json.str "unknown")
              ])
          else
            let ok ← if !timedOut && rc == 0 && (← repP.pathExists) then do
              let rep ← readFileStrict repP
              let errs := match rep.getObjVal? "errors" with | .ok (.arr xs) => xs.size | _ => 1
              let inps := match rep.getObjVal? "inputs" with | .ok (.arr xs) => xs | _ => #[]
              let pairOk := inps.size == 1 &&
                (inps[0]!.getObjValAs? String "group").toOption == some g &&
                (inps[0]!.getObjValAs? String "name").toOption == some n
              pure (
                (rep.getObjValAs? Nat "checkedInputs").toOption == some 1 &&
                errs == 0 &&
                (rep.getObjValAs? Nat "summaryMismatchCount").toOption == some 0 &&
                (rep.getObjValAs? Nat "nonconvergedCount").toOption == some 0 &&
                pairOk
              )
            else pure false
            if ok then
              locM := locM + 1
              locItems := locItems.push (Json.mkObj [
                ("group", Json.str g), ("name", Json.str n),
                ("comparison", Json.str "matched"), ("leanStatus", Json.str "accepted")
              ])
            else
              locMis := locMis + 1
              locErrs := locErrs.push s!"{keyStr}: builtinCheck mismatched rc={rc} timedOut={timedOut} {err}"
              locItems := locItems.push (Json.mkObj [
                ("group", Json.str g), ("name", Json.str n),
                ("comparison", Json.str "mismatched"), ("leanStatus", Json.str "unknown")
              ])
      return (locM, locMis, locItems, locErrs)
    let mut tasks : Array (Task (Except IO.Error (Nat × Nat × Array Json × Array String))) := #[]
    for w in [:workerCount] do
      let s := w * chunkSize
      let e := min batch.size (s + chunkSize)
      if s < e then
        tasks := tasks.push (← IO.asTask (prio := .dedicated) (runSlice w s e))
    for t in tasks do
      let (lm, lmis, litems, lerrs) ← IO.ofExcept t.get
      matchedRef.modify (· + lm)
      mismatchedRef.modify (· + lmis)
      itemsRef.modify (· ++ litems)
      errorsRef.modify (· ++ lerrs)

  let _ ← streamArrayFile cPath "inputs" fun idx _ raw => do
    let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError "corpus invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let g ← IO.ofExcept (elem.getObjValAs? String "group")
    let n ← IO.ofExcept (elem.getObjValAs? String "name")
    if idx >= bOrder.size || bOrder[idx]! != (g, n) then
      throw (IO.userError s!"{stage}: corpus/builtins input order mismatch at {idx}")
    let pk := g ++ "\x00" ++ n
    invTotalRef.modify (· + 1)
    let excluded ← IO.ofExcept (isManifestExcluded elem)
    if excluded then
      invExclRef.modify (· + 1)
      if let some (_, _, covMap) := covData? then
        let covElem := covMap[pk]!.2
        let ms := match covElem.getObjVal? "matches" with | .ok (.arr xs) => xs.size | _ => 0
        let bs := match covElem.getObjVal? "bindings" with | .ok (.arr xs) => xs.size | _ => 0
        if ms > 0 || bs > 0 then
          throw (IO.userError s!"{stage}: excluded input {g}/{n} has non-empty coverage rows (matches={ms}, bindings={bs})")
    else if p1Outside.contains pk then
      invOutRef.modify (· + 1)
      if !approvedOutside.contains pk then
        invUnappRef.modify (·.push s!"{g}/{n}")
    else if let some (_, _, covMap) := covData? then
      let covElem := covMap[pk]!.2
      let ms := match covElem.getObjVal? "matches" with | .ok (.arr xs) => xs.size | _ => 0
      let bs := match covElem.getObjVal? "bindings" with | .ok (.arr xs) => xs.size | _ => 0
      if ms + bs == 0 then invEmptyCovRef.modify (· + 1)
    let keyStr := s!"{g}/{n}"
    if let some fk := filterKeys then
      if !fk.contains keyStr then return
    else
      if idx < firstIdx then return
      if let some l := lastIdx? then
        if idx >= l then return
      -- Full local plan stage: run every comparable input after verifying excluded/outside/empty invariants.
      if excluded || p1Outside.contains pk then return
      if stage == "coverage-program" then
        if let some (_, _, covMap) := covData? then
          let covElem := covMap[pk]!.2
          let ms := match covElem.getObjVal? "matches" with | .ok (.arr xs) => xs.size | _ => 0
          let bs := match covElem.getObjVal? "bindings" with | .ok (.arr xs) => xs.size | _ => 0
          if ms + bs == 0 then return
    let defs ← match elem.getObjVal? "definitions" with
      | .ok (.arr ds) => pure ds
      | _ => throw (IO.userError s!"{keyStr}: missing definitions")
    pendingRef.modify (·.push (g, n, pk, raw, defs.size))
    if (← pendingRef.get).size >= 32 then
      flushBatch
  flushBatch

  let mCnt ← matchedRef.get
  let misCnt ← mismatchedRef.get
  let errs ← errorsRef.get
  let invTot ← invTotalRef.get
  let invEx ← invExclRef.get
  let invOut ← invOutRef.get
  let invEmp ← invEmptyCovRef.get
  let invUnapp ← invUnappRef.get
  let _ := unapprovedOutside
  let reportObj := Json.mkObj [
    ("stage", Json.str stage),
    ("ok", Json.bool (misCnt == 0 && errs.isEmpty && invUnapp.isEmpty && mCnt > 0)),
    ("counts", Json.mkObj [
      ("matched", toJson mCnt), ("mismatched", toJson misCnt)
    ]),
    ("inventory", Json.mkObj [
      ("total", toJson invTot), ("excluded", toJson invEx),
      ("p1Outside", toJson invOut), ("emptyCoverage", toJson invEmp),
      ("unapprovedOutside", Json.arr (invUnapp.map Json.str))
    ]),
    ("errors", Json.arr (errs.map Json.str)),
    ("items", Json.arr (← itemsRef.get))
  ]
  writePretty outReport reportObj
  if !invUnapp.isEmpty then
    throw (IO.userError s!"{stage}: unapproved p1Outside inputs detected: {invUnapp.toList}")
  if !allowMismatches && (misCnt > 0 || !errs.isEmpty || mCnt == 0) then
    throw (IO.userError s!"{stage}: failed (matched={mCnt}, mismatched={misCnt}, errors={errs.size})")
  IO.println s!"{stage}: completed (matched={mCnt}, mismatched={misCnt}, totalInventory={invTot})"

/-! ## 3. Batch3 Profiles (all 8 `batch-profile-{b3,blocks,g2,g3,k3,k4,m1,t3}`) -/

private partial def rewriteTailReturnRet (block : Json) (newRet : Json) : Except String (Json × Json) := do
  match block.getObjVal? "last" with
  | .ok lastObj =>
    let expr ← lastObj.getObjVal? "expr"
    let retE ← expr.getObjVal? "returnE"
    let oldRet ← retE.getObjVal? "ret"
    let retE' ← jObjSet retE "ret" newRet
    let expr' ← jObjSet expr "returnE" retE'
    let last' ← jObjSet lastObj "expr" expr'
    let block' ← jObjSet block "last" last'
    return (oldRet, block')
  | .error _ =>
    match block with
    | .obj kvs =>
      let [(k, v)] := kvs.toList | throw "expected single-key block step"
      let rest ← v.getObjVal? "rest"
      let (oldRet, rest') ← rewriteTailReturnRet rest newRet
      let v' ← jObjSet v "rest" rest'
      return (oldRet, Json.mkObj [(k, v')])
    | _ => throw "expected JSON object for block"

private def checkBatch3BuilderSources (formalRoot : System.FilePath) (corpus : Json) : IO Unit := do
  let cInputs ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "batch3: missing inputs")
  let some buildersItem := cInputs.find? (fun i => (i.getObjValAs? String "name").toOption == some "builders")
    | return
  let indep ← readFileStrict (formalRoot / "tests" / "batch4-exchange" / "corpus.json")
  let indepDefs ← match (← IO.ofExcept ((← IO.ofExcept (indep.getObjVal? "inputs")).getArr?)) with
    | arr =>
      if arr.isEmpty then throw (IO.userError "batch4 independent corpus empty")
      match arr[0]!.getObjVal? "definitions" with | .ok (.arr ds) => pure ds | _ => throw (IO.userError "batch4 missing defs")
  let actualDefs ← match buildersItem.getObjVal? "definitions" with
    | .ok (.arr ds) => pure ds
    | _ => throw (IO.userError "batch3 builders missing defs")
  for (actualName, expId) in [("stringCopy", 201), ("listCopy", 202), ("bytesLength", 203), ("interleaved", 205), ("typeRow", 207)] do
    let some actDef := actualDefs.find? (fun d => ((d.getObjValAs? String "name").toOption.getD "").startsWith (actualName ++ " ("))
      | throw (IO.userError s!"batch3/b3: missing builder def '{actualName}'")
    let some expDef := indepDefs.find? (fun d => ((d.getObjValAs? String "name").toOption.getD "").endsWith s!"(fn:{expId})")
      | throw (IO.userError s!"batch3/b3: missing independent def fn:{expId}")
    let actIn ← IO.ofExcept ((← IO.ofExcept (actDef.getObjVal? "scope")).getObjVal? "inScope")
    let expIn ← IO.ofExcept ((← IO.ofExcept (expDef.getObjVal? "scope")).getObjVal? "inScope")
    let actSurf ← IO.ofExcept (actIn.getObjVal? "surface")
    let mut expSurf ← IO.ofExcept (expIn.getObjVal? "surface")
    let mut expCore ← IO.ofExcept (expIn.getObjVal? "core")
    if (expSurf.getObjVal? "effectiveProofSteps").toOption != some Json.null then
      throw (IO.userError s!"batch3/b3/{actualName}: expected null effectiveProofSteps")
    expSurf ← IO.ofExcept (jObjSet expSurf "effectiveProofSteps" (toJson (100000 : Nat)))
    for k in ["package", "coverageView"] do
      expSurf ← IO.ofExcept (jObjSet expSurf k (← IO.ofExcept (actSurf.getObjVal? k)))
    if expId == 207 then
      let adjustLayer (layer : Json) : IO Json := do
        let hdr ← IO.ofExcept (layer.getObjVal? "header")
        let retElem ← IO.ofExcept ((← IO.ofExcept ((← IO.ofExcept (hdr.getObjVal? "ret")).getObjVal? "list")).getObjVal? "elem")
        let hdr1 ← IO.ofExcept (jObjSet hdr "names" (Json.arr #[Json.str "callback"]))
        let hdr2 ← IO.ofExcept (jObjSet hdr1 "params" (Json.arr #[retElem]))
        IO.ofExcept (jObjSet layer "header" hdr2)
      expSurf ← adjustLayer expSurf
      expCore ← adjustLayer expCore
    let actBody ← IO.ofExcept (actSurf.getObjVal? "body")
    let (actTailRet, _) ← IO.ofExcept (rewriteTailReturnRet actBody (mkBaseTy "Unit"))
    if canonical actTailRet != canonical (mkBaseTy "Unit") then
      throw (IO.userError s!"batch3/b3/{actualName}: actual tail return ret != Unit")
    let expBody ← IO.ofExcept (expSurf.getObjVal? "body")
    let expHdrRet ← IO.ofExcept ((← IO.ofExcept (expSurf.getObjVal? "header")).getObjVal? "ret")
    let (expTailRet, expBody') ← IO.ofExcept (rewriteTailReturnRet expBody (mkBaseTy "Unit"))
    if canonical expTailRet != canonical expHdrRet then
      throw (IO.userError s!"batch3/b3/{actualName}: expected tail return ret != header.ret")
    expSurf ← IO.ofExcept (jObjSet expSurf "body" expBody')
    let expIn' ← IO.ofExcept (jObjSet (← IO.ofExcept (jObjSet expIn "surface" expSurf)) "core" expCore)
    if canonical actIn != canonical expIn' then
      throw (IO.userError s!"batch3/b3/{actualName}: independent surface/core differ")
  -- Check `numbering` input's `received` dict and `numbering` handler clause dict + resume
  let some numItem := cInputs.find? (fun i => (i.getObjValAs? String "name").toOption == some "numbering")
    | throw (IO.userError "batch3/b3: missing 'numbering' input")
  let numDefs ← match numItem.getObjVal? "definitions" with | .ok (.arr ds) => pure ds | _ => throw (IO.userError "batch3/b3: numbering missing defs")
  let findSurf (fn : String) : IO Json := do
    let some d := numDefs.find? (fun d => ((d.getObjValAs? String "name").toOption.getD "").startsWith (fn ++ " ("))
      | throw (IO.userError s!"batch3/b3/numbering: missing '{fn}'")
    IO.ofExcept ((← IO.ofExcept ((← IO.ofExcept (d.getObjVal? "scope")).getObjVal? "inScope")).getObjVal? "surface")
  let recSurf ← findSurf "received"
  let recDict ← IO.ofExcept (
    recSurf.getObjVal? "body" >>= (·.getObjVal? "builderBind") >>= (·.getObjVal? "rest") >>=
    (·.getObjVal? "last") >>= (·.getObjVal? "expr") >>= (·.getObjVal? "returnE") >>=
    (·.getObjVal? "inner") >>= (·.getObjVal? "methName") >>= (·.getObjVal? "dict"))
  let expRecDict := Json.mkObj [("local", Json.mkObj [("index", toJson (2 : Nat))])]
  if canonical recDict != canonical expRecDict then
    throw (IO.userError "batch3/b3: received dictionary must count the cell")
  let numSurf ← findSurf "numbering"
  let clauses ← IO.ofExcept (
    numSurf.getObjVal? "body" >>= (·.getObjVal? "last") >>= (·.getObjVal? "expr") >>=
    (·.getObjVal? "returnE") >>= (·.getObjVal? "inner") >>= (·.getObjVal? "handleE") >>= (·.getObjVal? "clauses"))
  let clause0 ← match clauses with | .arr xs => if xs.isEmpty then throw (IO.userError "empty clauses") else pure xs[0]! | _ => throw (IO.userError "bad clauses")
  let discardNode ← IO.ofExcept (
    clause0.getObjVal? "body" >>= (·.getObjVal? "builderBind") >>= (·.getObjVal? "rest") >>=
    (·.getObjVal? "bind") >>= (·.getObjVal? "rest") >>= (·.getObjVal? "discard"))
  let clauseDict ← IO.ofExcept (
    discardNode.getObjVal? "expr" >>= (·.getObjVal? "call") >>= (·.getObjVal? "callee") >>=
    (·.getObjVal? "methName") >>= (·.getObjVal? "dict") >>= (·.getObjVal? "clause"))
  let expClauseDict := Json.mkObj [
    ("outer", toJson (0 : Nat)), ("arity", toJson (1 : Nat)), ("dictCount", toJson (1 : Nat)),
    ("constraint", toJson (0 : Nat)), ("depth", toJson (2 : Nat))
  ]
  if canonical clauseDict != canonical expClauseDict then
    throw (IO.userError s!"batch3/b3: clause dictionary depth differs: {canonical clauseDict}")
  let resumeNode ← IO.ofExcept (
    discardNode.getObjVal? "rest" >>= (·.getObjVal? "last") >>= (·.getObjVal? "expr") >>= (·.getObjVal? "resume"))
  let expResume := Json.mkObj [
    ("index", toJson (2 : Nat)),
    ("inner", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])
  ]
  if canonical resumeNode != canonical expResume then
    throw (IO.userError s!"batch3/b3: resume and ordinary local numbering differs: {canonical resumeNode}")

private def checkK4UserAccessorCollision (surfaceCheckBin : System.FilePath)
    (corpus stdlib : Json) (bPath sPath workDir : System.FilePath) : IO Unit := do
  let sInputs ← match stdlib.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "k4: stdlib missing inputs")
  let sRefs ← match sInputs[0]!.getObjVal? "standardRefs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "k4: missing standardRefs")
  let targetKey := "Benitoite.Range.CheckedInteger.minimum"
  let mut bindings : Array String := #[]
  for r in sRefs do
    if (r.getObjValAs? String "kind").toOption == some "accessor" then
      match r.getObjVal? "keys" with
      | .ok (.arr ks) =>
        if ks.size >= 2 && ks[1]!.getStr?.toOption == some targetKey then
          bindings := bindings.push (← IO.ofExcept ks[0]!.getStr?)
      | _ => pure ()
  if bindings.size != 1 then
    throw (IO.userError s!"k4: expected unique accessor binding for {targetKey}, got {bindings.size}")
  let binding := bindings[0]!
  -- Rename definitions[0].name to `probe ({binding})`
  let cInputs ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "k4: corpus missing inputs")
  let defs0 ← match cInputs[0]!.getObjVal? "definitions" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "k4: missing definitions")
  if !hasExactKeys (← IO.ofExcept (defs0[0]!.getObjVal? "scope")) ["inScope"] then
    throw (IO.userError "k4: accessor collision fixture needs an ordinary definition")
  let def0' ← IO.ofExcept (jObjSet defs0[0]! "name" (Json.str s!"probe ({binding})"))
  let inp0' ← IO.ofExcept (jObjSet cInputs[0]! "definitions" (Json.arr (defs0.set! 0 def0')))
  let mutCorpus ← IO.ofExcept (jObjSet corpus "inputs" (Json.arr (cInputs.set! 0 inp0')))
  let malPath := workDir / "accessor-collision.json"
  let repPath := workDir / "accessor-collision-report.json"
  if (← repPath.pathExists) then IO.FS.removeFile repPath
  writePretty malPath mutCorpus
  let (rc, _, err) ← runToolTimed surfaceCheckBin #[
    malPath.toString, bPath.toString, sPath.toString, "golden", "range", repPath.toString
  ] 60
  let expErr := s!"surfaceCheck: input declaration overlaps standard key: {binding}"
  if rc != 2 || err.trimAscii.toString != expErr || (← repPath.pathExists) then
    throw (IO.userError s!"k4: accessor collision failed: rc={rc}, stderr='{err.trimAscii.toString}'")
  IO.println s!"batch-profile-k4: user accessor collision rejected ({binding})"

def runBatchProfile (formalRoot : System.FilePath) (sixBins : SixToolBins) (solverBin : System.FilePath)
    (profile : String) (profileDir workDir : System.FilePath)
    (outReport : System.FilePath) : IO Unit := do
  IO.FS.createDirAll workDir
  let b3Manifest ← readFileStrict (formalRoot / "exchange" / "desugar_export" / "batch3" / "manifest.json")
  let expected ← IO.ofExcept ((← IO.ofExcept (b3Manifest.getObjVal? "profiles")).getObjVal? profile)
  let cPath := profileDir / "corpus.json"
  let bPath := profileDir / "builtins.json"
  let sPath := profileDir / "stdlib.json"
  let covPath := profileDir / "coverage.json"
  let covProgPath := profileDir / "coverage-program.json"
  let corpus ← readFileStrict cPath
  let builtins ← readFileStrict bPath
  let stdlib ← readFileStrict sPath
  let coverage ← readFileStrict covPath
  let covProg ← readFileStrict covProgPath
  -- Validate versions from central exchangeDocumentVersions
  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covVer ← IO.ofExcept (exchangeVersionForRole "coverage")
  let covPVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")
  for (lbl, doc, ver) in [("corpus", corpus, cVer), ("builtins", builtins, tVer), ("stdlib", stdlib, tVer),
                          ("coverage", coverage, covVer), ("coverage-program", covProg, covPVer)] do
    if (doc.getObjValAs? Nat "version").toOption != some ver then
      throw (IO.userError s!"batch-profile-{profile}: {lbl} version != {ver}")
  -- Verify sidecar input (group, name) sets match corpus
  let extractPairs (doc : Json) (lbl : String) : IO (Array (String × String)) := do
    let arr ← match doc.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"batch-profile-{profile}: {lbl} missing inputs")
    let pairs ← arr.mapM fun r => do
      return (← IO.ofExcept (r.getObjValAs? String "group"), ← IO.ofExcept (r.getObjValAs? String "name"))
    return pairs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let cPairs ← extractPairs corpus "corpus"
  for (lbl, doc) in [("builtins", builtins), ("stdlib", stdlib), ("coverage-program", covProg)] do
    let sPairs ← extractPairs doc lbl
    if sPairs != cPairs then
      throw (IO.userError s!"batch-profile-{profile}: {lbl} input set differs from corpus")
  -- P1 scope verification
  let catalog ← loadCatalogInfo formalRoot
  let mut p1St := ScopeReportState.init catalog (workDir / "p1-scope.json")
  let expInputsObj ← match expected.getObjVal? "inputs" with | .ok (.obj kvs) => pure kvs | _ => throw (IO.userError "batch3 manifest missing inputs")
  let mut expScopeMap : Std.HashMap String (Array String) := {}
  for (nm, _) in expInputsObj.toArray do
    let outs ← match expected.getObjVal? "p1Outside" with
      | .ok (.obj okvs) =>
        match okvs.get? nm with
        | some (.arr xs) => xs.mapM (fun x => IO.ofExcept x.getStr?)
        | _ => pure #[]
      | _ => pure #[]
    expScopeMap := expScopeMap.insert ("golden\x00" ++ nm) outs
  p1St ← p1St.addExports corpus builtins stdlib expScopeMap false

  -- b3 builder sources check
  if profile == "b3" then
    checkBatch3BuilderSources formalRoot corpus
  -- k4 accessor collision check
  if profile == "k4" then
    checkK4UserAccessorCollision sixBins.surfaceCheck corpus stdlib bPath sPath workDir

  -- Validate corpus input counts, scopes, surfaceChecks, coverage counts
  let cInputs ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "empty corpus")
  let mut names : Array String := #[]
  let mut defCount : Nat := 0
  let mut surfCount : Nat := 0
  for item in cInputs do
    let g ← IO.ofExcept (item.getObjValAs? String "group")
    let nm ← IO.ofExcept (item.getObjValAs? String "name")
    if g != "golden" then throw (IO.userError s!"batch-profile-{profile}/{nm}: group != golden")
    match item.getObjVal? "excluded" with
    | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"batch-profile-{profile}/{nm}: excluded")
    | _ => throw (IO.userError s!"batch-profile-{profile}/{nm}: missing excluded")
    let defs ← match item.getObjVal? "definitions" with | .ok (.arr ds) => pure ds | _ => throw (IO.userError "missing defs")
    let expDefN ← IO.ofExcept ((← IO.ofExcept ((Json.obj expInputsObj).getObjVal? nm)).getNat?)
    if defs.size != expDefN then
      throw (IO.userError s!"batch-profile-{profile}/{nm}: def count {defs.size} != manifest {expDefN}")
    names := names.push nm
    let mut implSet : Std.HashSet String := {}
    for d in defs do
      if !hasExactKeys (← IO.ofExcept (d.getObjVal? "scope")) ["inScope"] then
        throw (IO.userError s!"batch-profile-{profile}/{nm}: definition not inScope")
      defCount := defCount + 1
      let surf ← IO.ofExcept ((← IO.ofExcept ((← IO.ofExcept (d.getObjVal? "scope")).getObjVal? "inScope")).getObjVal? "surface")
      match surf.getObjVal? "implementation" with
      | .ok .null => surfCount := surfCount + 1
      | .ok (.str imp) => implSet := implSet.insert imp
      | _ => throw (IO.userError s!"batch-profile-{profile}/{nm}: invalid implementation field")
    surfCount := surfCount + implSet.size
  let expDefs ← IO.ofExcept (expected.getObjValAs? Nat "definitions")
  let expSurf ← IO.ofExcept (expected.getObjValAs? Nat "surfaceChecks")
  let expCov ← IO.ofExcept (expected.getObjValAs? Nat "coverageCases")
  let expProgCov ← IO.ofExcept (expected.getObjValAs? Nat "programCoverageCases")
  if defCount != expDefs || surfCount != expSurf then
    throw (IO.userError s!"batch-profile-{profile}: totals ({defCount}, {surfCount}) != manifest ({expDefs}, {expSurf})")
  -- Check coverage-program total
  let cpInputs ← match covProg.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing coverage-program inputs")
  let mut cpTotal : Nat := 0
  for row in cpInputs do
    let ms := match row.getObjVal? "matches" with | .ok (.arr xs) => xs.size | _ => 0
    let bs := match row.getObjVal? "bindings" with | .ok (.arr xs) => xs.size | _ => 0
    cpTotal := cpTotal + ms + bs
  if cpTotal != expProgCov then
    throw (IO.userError s!"batch-profile-{profile}: programCoverageCases {cpTotal} != manifest {expProgCov}")

  -- Run 6 entries: coverageDiff, coverageProgramDiff, desugarDiff, builtinCheck, surfaceCheck, surfaceCheckAll
  let covRepP := workDir / "coverageDiff.json"
  let (covRc, _, covErr) ← runToolTimed sixBins.coverageDiff #[covPath.toString, covRepP.toString] 300
  if covRc != 0 then throw (IO.userError s!"batch-profile-{profile}: coverageDiff rc={covRc} {covErr}")
  let covRep ← readFileStrict covRepP
  if (covRep.getObjValAs? Nat "matched").toOption != some expCov ||
      (covRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
      (covRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError s!"batch-profile-{profile}: coverageDiff mismatch")

  let cpRepP := workDir / "coverageProgramDiff.json"
  let expCpRc := if expProgCov == 0 then 1 else 0
  let (cpRc, _, cpErr) ← runToolTimed sixBins.coverageProgramDiff #[covProgPath.toString, bPath.toString, cpRepP.toString] 300
  if cpRc != expCpRc then
    throw (IO.userError s!"batch-profile-{profile}: coverageProgramDiff expected rc={expCpRc}, got {cpRc} {cpErr}")
  let cpRep ← readFileStrict cpRepP
  if (cpRep.getObjValAs? Nat "matched").toOption != some expProgCov ||
      (cpRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
      (cpRep.getObjValAs? Nat "outOfScope").toOption != some 0 ||
      (cpRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError s!"batch-profile-{profile}: coverageProgramDiff mismatch")

  let desRepP := workDir / "desugarDiff.json"
  let (desRc, _, desErr) ← runToolTimed sixBins.desugarDiff #[cPath.toString, bPath.toString, sPath.toString, desRepP.toString] 300
  if desRc != 0 then throw (IO.userError s!"batch-profile-{profile}: desugarDiff rc={desRc} {desErr}")
  let desRep ← readFileStrict desRepP
  let gDefs ← IO.ofExcept ((← IO.ofExcept (desRep.getObjVal? "golden")).getObjVal? "definitions")
  let expGDefs := Json.mkObj [("matched", toJson expDefs), ("mismatched", toJson (0 : Nat)),
    ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
  if canonical gDefs != canonical expGDefs || (desRep.getObjVal? "mismatches").toOption != some (Json.arr #[]) then
    throw (IO.userError s!"batch-profile-{profile}: desugarDiff mismatch")

  let biRepP := workDir / "builtinCheck.json"
  let (biRc, _, biErr) ← runToolTimed sixBins.builtinCheck #[cPath.toString, bPath.toString, sPath.toString, biRepP.toString] 300
  if biRc != 0 then throw (IO.userError s!"batch-profile-{profile}: builtinCheck rc={biRc} {biErr}")
  let biRep ← readFileStrict biRepP
  if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
      (biRep.getObjValAs? Nat "summaryMismatchCount").toOption != some 0 ||
      (biRep.getObjValAs? Nat "checkedInputs").toOption != some cInputs.size then
    throw (IO.userError s!"batch-profile-{profile}: builtinCheck mismatch")

  -- Surface checks: use SurfaceExchange (+ answer_proof_queries) for g3 and k4; direct binaries for others
  let mut scAllRep : Json := Json.null
  let mut scReps : Array Json := #[]
  if profile == "g3" || profile == "k4" then
    let exBins : BinPaths := {
      formalRoot := formalRoot
      surfaceCheck := sixBins.surfaceCheck
      surfaceCheckAll := sixBins.surfaceCheckAll
      solver := solverBin
    }
    let sx ← runSurfaceExchange exBins cPath bPath sPath (workDir / s!"{profile}-proof") { independent := false }
    if sx.outsideCount != 0 then
      throw (IO.userError s!"batch-profile-{profile}: surface input out of scope")
    for nm in names do
      let some rep := sx.originals["golden\x00" ++ nm]?
        | throw (IO.userError s!"batch-profile-{profile}: missing strict report for '{nm}'")
      let res ← IO.ofExcept (rep.getObjVal? "result")
      if canonical res != canonical (Json.mkObj [("ok", Json.bool true)]) then
        throw (IO.userError s!"batch-profile-{profile}/{nm}: strict surfaceCheck rejected")
      let tmpP := workDir / s!"surfaceCheck-{nm}.json"
      writePretty tmpP rep
      p1St ← p1St.observe "golden" nm 0 tmpP ""
      scReps := scReps.push rep
    scAllRep := sx.batchReport
  else
    for nm in names do
      let repP := workDir / s!"surfaceCheck-{nm}.json"
      let (rc, _, err) ← runToolTimed sixBins.surfaceCheck #[
        cPath.toString, bPath.toString, sPath.toString, "golden", nm, repP.toString
      ] 120
      p1St ← p1St.observe "golden" nm rc repP err
      if rc != 0 then throw (IO.userError s!"batch-profile-{profile}/{nm}: surfaceCheck rc={rc} {err}")
      let rep ← readFileStrict repP
      let res ← IO.ofExcept (rep.getObjVal? "result")
      if canonical res != canonical (Json.mkObj [("ok", Json.bool true)]) then
        throw (IO.userError s!"batch-profile-{profile}/{nm}: surfaceCheck rejected")
      scReps := scReps.push rep
    let allP := workDir / "surfaceCheckAll.json"
    let (allRc, _, allErr) ← runToolTimed sixBins.surfaceCheckAll #[
      cPath.toString, bPath.toString, sPath.toString, allP.toString
    ] 300
    if allRc != 0 then throw (IO.userError s!"batch-profile-{profile}: surfaceCheckAll rc={allRc} {allErr}")
    scAllRep ← readFileStrict allP

  p1St.write
  let expCounts := Json.mkObj [
    ("matched", toJson expSurf), ("mismatched", toJson (0 : Nat)),
    ("outOfScope", toJson (0 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)),
    ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
  ]
  if canonical (← IO.ofExcept (scAllRep.getObjVal? "counts")) != canonical expCounts then
    throw (IO.userError s!"batch-profile-{profile}: surfaceCheckAll counts mismatch")
  checkStandardBodyChecks formalRoot scAllRep corpus stdlib {} {}

  let emptyComps := if expProgCov == 0 then #[Json.str "coverageProgramDiff"] else #[]
  let (_, cSha) ← hashFile cPath
  let (_, bSha) ← hashFile bPath
  let (_, sSha) ← hashFile sPath
  let (_, covSha) ← hashFile covPath
  let (_, cpSha) ← hashFile covProgPath
  let finalRep := Json.mkObj [
    ("ok", Json.bool true),
    ("profile", Json.str profile),
    ("inputs", Json.arr (names.map Json.str)),
    ("definitions", toJson defCount),
    ("surface_checks", toJson surfCount),
    ("empty_comparisons", Json.arr emptyComps),
    ("files", Json.mkObj [
      ("corpus", Json.str cSha),
      ("builtins", Json.str bSha),
      ("stdlib", Json.str sSha),
      ("coverage", Json.str covSha),
      ("coverage-program", Json.str cpSha)
    ]),
    ("results", Json.mkObj [
      ("coverageDiff", Json.arr #[covRep]),
      ("coverageProgramDiff", Json.arr #[cpRep]),
      ("desugarDiff", Json.arr #[desRep]),
      ("builtinCheck", Json.arr #[biRep]),
      ("surfaceCheck", Json.arr scReps),
      ("surfaceCheckAll", Json.arr #[scAllRep])
    ])
  ]
  writePretty outReport finalRep
  IO.println s!"batch-profile-{profile}: {names.size} inputs, {expDefs} defs, {expSurf} surface checks verified across 6 entries"

/-! ## 4. Individual Named Inputs (all 10 `named-input-<stem>`) -/

private partial def stripCandidates : Json → Json
  | .arr xs => Json.arr (xs.map stripCandidates)
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) =>
      if k == "candidates" then (k, Json.arr #[]) else (k, stripCandidates v))
  | other => other

private partial def countNonTopRanges : Json → Nat
  | .arr xs => xs.foldl (fun acc x => acc + countNonTopRanges x) 0
  | .obj kvs =>
    kvs.toArray.foldl (fun acc (k, v) =>
      if k == "candidates" then acc
      else
        let ixAdd :=
          if k == "ix" then
            match v with
            | .obj vkvs =>
              match vkvs.get? "fixed" with
              | some (.str "top") => 0
              | some _ => 1
              | none => 0
            | _ => 0
          else 0
        let rangesAdd :=
          if k == "ranges" then
            match v with
            | .arr rs => rs.foldl (fun a r =>
                if canonical r == canonical (Json.mkObj [("fixed", Json.str "top")]) then a else a + 1) 0
            | _ => 0
          else 0
        acc + ixAdd + rangesAdd + countNonTopRanges v) 0
  | _ => 0

private def checkNamedDeclarationsRanges (corpus : Json) : IO Nat := do
  let inputs ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing inputs")
  let defs ← match inputs[0]!.getObjVal? "definitions" with | .ok (.arr ds) => pure ds | _ => throw (IO.userError "missing defs")
  let projDefs := defs.filter fun d => ((d.getObjValAs? String "name").toOption.getD "").startsWith "project ("
  if projDefs.size != 1 then
    throw (IO.userError s!"named-declarations: expected unique 'project' definition, got {projDefs.size}")
  let actualRange ← IO.ofExcept (
    projDefs[0]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") >>=
    (·.getObjVal? "body") >>= (·.getObjVal? "bind") >>= (·.getObjVal? "ty") >>=
    (·.getObjVal? "data") >>= (·.getObjVal? "args") >>= fun
      | .arr xs => if xs.isEmpty then throw "empty data args" else xs[0]!.getObjVal? "opaqueApp" >>= (·.getObjVal? "ix")
      | _ => throw "args not array")
  let expRange := Json.mkObj [("fixed", Json.mkObj [("path", Json.mkObj [("tree", Json.arr #[Json.str "data"])])])]
  if canonical actualRange != canonical expRange then
    throw (IO.userError s!"named-declarations: project bind.ty range differs: {canonical actualRange}")
  let cnt := countNonTopRanges corpus
  if cnt != 17 then
    throw (IO.userError s!"named-declarations: nonTopRanges={cnt}, expected 17")
  return cnt

private partial def collectFieldOwners (j : Json) (acc : Std.HashSet String) : Std.HashSet String :=
  match j with
  | .arr xs => xs.foldl (fun a x => collectFieldOwners x a) acc
  | .obj kvs =>
    let a1 := match j.getObjVal? "field" with
      | .ok fld =>
        match fld.getObjVal? "ref" with
        | .ok ref =>
          match ref.getObjValAs? String "owner" with
          | .ok ow => acc.insert ow
          | _ => acc
        | _ => acc
      | _ => acc
    kvs.toArray.foldl (fun a (_, v) => collectFieldOwners v a) a1
  | _ => acc

private partial def mapCertificatePremises (j : Json) (change : Nat → Nat → Nat)
    (cntRef : IO.Ref Nat) : IO Json := do
  match j with
  | .arr xs => return Json.arr (← xs.mapM (mapCertificatePremises · change cntRef))
  | .obj kvs =>
    let newPairs ← kvs.toList.mapM fun (k, v) => do
      if k == "combine" then
        match v with
        | .obj ckvs =>
          let newCombinePairs ← ckvs.toList.mapM fun (ck, cv) => do
            if ck == "terms" then
              match cv with
              | .arr terms =>
                let mut largest : Nat := 0
                for t in terms do
                  match t with
                  | .arr ts =>
                    if !ts.isEmpty then
                      let idx ← IO.ofExcept ts[0]!.getNat?
                      if idx > largest then largest := idx
                  | _ => pure ()
                let newTerms ← terms.mapM fun t => do
                  match t with
                  | .arr ts =>
                    if ts.isEmpty then return t
                    let idx ← IO.ofExcept ts[0]!.getNat?
                    let idx' := change idx largest
                    cntRef.modify (· + 1)
                    return Json.arr (ts.set! 0 (toJson idx'))
                  | _ => return t
                return (ck, Json.arr newTerms)
              | _ => return (ck, ← mapCertificatePremises cv change cntRef)
            else
              return (ck, ← mapCertificatePremises cv change cntRef)
          return (k, Json.mkObj newCombinePairs)
        | _ => return (k, ← mapCertificatePremises v change cntRef)
      else
        return (k, ← mapCertificatePremises v change cntRef)
    return Json.mkObj newPairs
  | other => return other

/-- External replay check with tamper refusal (`checkExternalReplay`) for `checked-index-replay`. -/
private def checkExternalReplay (sixBins : SixToolBins) (proofDir : System.FilePath)
    (stem : String) (expectedOwner : String) (expectedQueries expectedUsed : Nat) : IO Unit := do
  let proofRep ← readFileStrict (proofDir / "proof-report.json")
  let runs ← match proofRep.getObjVal? "proofRuns" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing proofRuns")
  let progOrigRuns := runs.filter fun r =>
    match r.getObjVal? "entry" with
    | .ok e => (e.getObjValAs? String "mode").toOption == some "program" &&
               (e.getObjValAs? String "variant").toOption == some "original"
    | _ => false
  if progOrigRuns.size != 1 then
    throw (IO.userError s!"{stem}: expected 1 strict program run, got {progOrigRuns.size}")
  let run := progOrigRuns[0]!
  let rounds ← match run.getObjVal? "rounds" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing rounds")
  let answeredRounds := rounds.filter fun r => (r.getObjValAs? Nat "round").toOption.getD 0 > 0
  if answeredRounds.size != 1 then
    throw (IO.userError s!"{stem}: external replay needs 1 answered round, got {answeredRounds.size}")
  let ans := answeredRounds[0]!
  let ansRound ← IO.ofExcept (ans.getObjValAs? Nat "round")
  let qRel ← IO.ofExcept ((← IO.ofExcept (ans.getObjVal? "queries")).getObjValAs? String "path")
  let rRel ← IO.ofExcept ((← IO.ofExcept (ans.getObjVal? "responses")).getObjValAs? String "path")
  let qPath := proofDir / qRel
  let rPath := proofDir / rRel
  let qDoc ← readFileStrict qPath
  let rDoc ← readFileStrict rPath
  let qRows ← match qDoc.getObjVal? "queryRows" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing queryRows")
  let rRows ← match rDoc.getObjVal? "responses" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "missing responses")
  if qRows.size != expectedQueries then
    throw (IO.userError s!"{stem}: expected {expectedQueries} external queries, got {qRows.size}")
  let mut obligKeys : Std.HashSet String := {}
  let mut prios : Array Nat := #[]
  for q in qRows do
    let owners := collectFieldOwners q {}
    if !owners.contains expectedOwner then
      throw (IO.userError s!"{stem}: external query missing {expectedOwner} projection")
    let p ← IO.ofExcept (q.getObjVal? "path")
    let ix ← IO.ofExcept (q.getObjVal? "index")
    obligKeys := obligKeys.insert (canonical (Json.arr #[p, ix]))
    prios := prios.push (← IO.ofExcept (q.getObjValAs? Nat "priority"))
  let expPrios : Array Nat := (List.range qRows.size).toArray
  if obligKeys.size != 1 || prios.qsort (· < ·) != expPrios then
    throw (IO.userError s!"{stem}: external queries are not candidates of one obligation with priorities 0..{qRows.size - 1}")
  if rRows.size != qRows.size || rRows.any (fun r => (r.getObjValAs? String "status").toOption != some "proved") then
    throw (IO.userError s!"{stem}: Rust did not prove every external query")

  -- Strict final report check
  let finalRel ← IO.ofExcept ((← IO.ofExcept (run.getObjVal? "final")).getObjValAs? String "path")
  let finalPath := proofDir / finalRel
  let finalRep ← readFileStrict finalPath
  let pe ← IO.ofExcept (finalRep.getObjVal? "proofExchange")
  let peResps ← match pe.getObjVal? "responses" with | .ok (.arr xs) => pure xs | _ => pure #[]
  let usedStrict := (peResps.filter fun r => (r.getObjValAs? String "status").toOption == some "used").size
  if canonical (← IO.ofExcept (finalRep.getObjVal? "result")) != canonical (Json.mkObj [("ok", Json.bool true)]) ||
      (pe.getObjValAs? String "stage").toOption != some "rechecked" ||
      (pe.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) ||
      usedStrict != expectedUsed then
    throw (IO.userError s!"{stem}: strict recheck did not use the external certificate (used={usedStrict})")

  -- Batch round-0 reuse check
  let inputDir := (finalPath.parent.getD proofDir).parent.getD proofDir
  let batchRep ← readFileStrict (inputDir / "batch" / "report-0.json")
  let bCounts ← IO.ofExcept (batchRep.getObjVal? "counts")
  let bMatched ← IO.ofExcept (bCounts.getObjValAs? Nat "matched")
  let mut bSum : Nat := 0
  match bCounts with
  | .obj kvs => for (_, v) in kvs.toArray do bSum := bSum + (v.getNat?.toOption.getD 0)
  | _ => pure ()
  let bOutcomes ← match batchRep.getObjVal? "outcomes" with | .ok (.arr xs) => pure xs | _ => pure #[]
  let mut bUsedCnt : Nat := 0
  let mut allRoundZero := true
  for o in bOutcomes do
    if let .ok bpe := o.getObjVal? "proofExchange" then
      if let .ok (.arr bresps) := bpe.getObjVal? "responses" then
        for r in bresps do
          if (r.getObjValAs? String "status").toOption == some "used" then
            bUsedCnt := bUsedCnt + 1
            if (r.getObjValAs? Nat "round").toOption != some 0 then allRoundZero := false
  if bMatched != bSum || bUsedCnt != expectedUsed || !allRoundZero then
    throw (IO.userError s!"{stem}: batch recheck did not reuse certificate in round 0 (used={bUsedCnt})")

  -- Two tamper replays: `shifted` and `rotated` on BOTH `surfaceCheck` and `surfaceCheckAll`
  let exDir := inputDir / "exchange"
  let exFiles := #[
    (exDir / "corpus.json").toString,
    (exDir / "builtins.json").toString,
    (exDir / "stdlib.json").toString
  ]
  let opts := #["--proof-multiplier", "10", "--proof-steps", "100000"]
  let mutations : List (String × (Nat → Nat → Nat)) := [
    ("shifted", fun i _ => i + 1),
    ("rotated", fun i largest => (i + 1) % (largest + 1))
  ]
  let basis ← IO.ofExcept (qDoc.getObjVal? "basis")
  for (label, fn) in mutations do
    let mut newResps : Array Json := #[]
    for r in rRows do
      let cert ← IO.ofExcept (r.getObjVal? "certificate")
      let cntRef ← IO.mkRef (0 : Nat)
      let cert' ← mapCertificatePremises cert fn cntRef
      if (← cntRef.get) == 0 || canonical cert' == canonical cert then
        throw (IO.userError s!"{stem}: {label} certificate did not change")
      newResps := newResps.push (← IO.ofExcept (jObjSet r "certificate" cert'))
    let tamperedResp ← IO.ofExcept (jObjSet rDoc "responses" (Json.arr newResps))
    let work := proofDir / s!"tamper-{label}"
    IO.FS.createDirAll work
    let wQ := work / "queries.json"
    let wR := work / "responses.json"
    let wIdx := work / "index.json"
    IO.FS.writeBinFile wQ (← IO.FS.readBinFile qPath)
    writePretty wR tamperedResp
    let qRef ← makeArtifactRef work wQ
    let rRef ← makeArtifactRef work wR
    writePretty wIdx (Json.mkObj [
      ("version", toJson (1 : Nat)),
      ("runs", Json.arr #[Json.mkObj [
        ("basis", basis),
        ("rounds", Json.arr #[Json.mkObj [("round", toJson ansRound), ("queries", qRef), ("responses", rRef)]])
      ]])
    ])
    -- Test on surfaceCheck (strict -> exit 1, stage=failed, reason=rejectedCertificates, len=6)
    let scOut := work / "surfaceCheck"
    IO.FS.createDirAll scOut
    let scRepP := scOut / "report.json"
    let (scRc, _, _) ← runToolTimed sixBins.surfaceCheck (exFiles ++ #[
      "golden", stem, scRepP.toString, "--read-answers", wIdx.toString,
      "--write-queries", (scOut / "queries").toString,
      "--write-certificates", (scOut / "certificates").toString
    ] ++ opts) 60
    let scRep ← readFileStrict scRepP
    let scPe ← IO.ofExcept (scRep.getObjVal? "proofExchange")
    let scRej ← match scPe.getObjVal? "rejectedCertificates" with | .ok (.arr xs) => pure xs | _ => pure #[]
    let scOk := scRc == 1 &&
      (scPe.getObjValAs? String "stage").toOption == some "failed" &&
      (scPe.getObjValAs? String "reason").toOption == some "rejectedCertificates" &&
      scRej.size == qRows.size &&
      scRej.all (fun x => (x.getObjValAs? String "status").toOption == some "rejectedCertificate")
    if !scOk then
      throw (IO.userError s!"{stem}: surfaceCheck did not reject {label} certificates (rc={scRc})")
    -- Test on surfaceCheckAll (batch -> exit 2, matched=0, preparationFailure=1, exact reason)
    let saOut := work / "surfaceCheckAll"
    IO.FS.createDirAll saOut
    let saRepP := saOut / "report.json"
    let (saRc, _, _) ← runToolTimed sixBins.surfaceCheckAll (exFiles ++ #[
      saRepP.toString, "--read-answers", wIdx.toString,
      "--write-queries", (saOut / "queries").toString,
      "--write-certificates", (saOut / "certificates").toString
    ] ++ opts) 60
    let saRep ← readFileStrict saRepP
    let saCnts ← IO.ofExcept (saRep.getObjVal? "counts")
    let ioArr ← match saRep.getObjVal? "inputOutcomes" with | .ok (.arr xs) => pure xs | _ => pure #[]
    let mut prepReasons : Array String := #[]
    for row in ioArr do
      if (row.getObjValAs? String "status").toOption == some "preparationFailed" then
        if let .ok (.arr rs) := row.getObjVal? "reasons" then
          for x in rs do
            if let .ok s := x.getStr? then prepReasons := prepReasons.push s
    let expPref := s!"original rejected certificate in round {ansRound} "
    let expSuff := ": malformed certificate or actions"
    let saOk := saRc == 2 &&
      (saCnts.getObjValAs? Nat "matched").toOption == some 0 &&
      (saCnts.getObjValAs? Nat "preparationFailure").toOption == some 1 &&
      prepReasons.size == 1 &&
      prepReasons[0]!.startsWith expPref &&
      prepReasons[0]!.endsWith expSuff
    if !saOk then
      throw (IO.userError s!"{stem}: surfaceCheckAll did not reject {label} certificates (rc={saRc}, reasons={prepReasons.toList})")
  IO.println s!"{stem}: external replay verified ({qRows.size} {expectedOwner} queries, shifted & rotated rejected at both entries)"

def runNamedInput (formalRoot : System.FilePath) (sixBins : SixToolBins) (solverBin : System.FilePath)
    (stem : String) (desugarDir workDir : System.FilePath) (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll workDir
  IO.FS.createDirAll outDir
  let manifest ← readFileStrict (formalRoot / "exchange" / "desugar_export" / "exchange-manifest.json")
  let namedArr ← match manifest.getObjVal? "named" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "exchange-manifest.json missing 'named'")
  let some entry := namedArr.find? (fun e => (e.getObjValAs? String "stem").toOption == some stem)
    | throw (IO.userError s!"named-input: unknown stem '{stem}' in exchange-manifest.json")

  let catalog ← loadCatalogInfo formalRoot
  let p1Out := outDir / s!"p1-scope-{stem}.json"
  let mut p1St := ScopeReportState.init catalog p1Out
  let expP1Outs ← match entry.getObjVal? "p1Outside" with
    | .ok (.arr xs) => xs.mapM (fun x => IO.ofExcept x.getStr?)
    | _ => pure #[]
  let expScopeMap := ({} : Std.HashMap String (Array String)).insert ("golden\x00" ++ stem) expP1Outs
  p1St ← compareStem desugarDir (stem ++ "-") expScopeMap p1St false

  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covPVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")
  -- Reject non-empty preparationRejected in manifest
  match entry.getObjVal? "preparationRejected" with
  | .ok (.arr xs) =>
    if !xs.isEmpty then
      throw (IO.userError s!"{stem}: unexpected preparationRejected in manifest ({xs.size} entries)")
  | .ok .null => pure ()
  | .error _ => pure ()
  | .ok other =>
    throw (IO.userError s!"{stem}: invalid preparationRejected in manifest: {Json.compress other}")
  let mut cPath := desugarDir / s!"{stem}-corpus.json"
  let bPath := desugarDir / s!"{stem}-builtins.json"
  let sPath := desugarDir / s!"{stem}-stdlib.json"
  let corpus ← readFileStrict cPath
  let builtins ← readFileStrict bPath
  let stdlib ← readFileStrict sPath
  if (corpus.getObjValAs? Nat "version").toOption != some cVer then
    throw (IO.userError s!"{stem}: corpus version != {cVer}")
  let cInputs ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"{stem}: missing inputs")
  if cInputs.size != 1 then throw (IO.userError s!"{stem}: expected 1 corpus input")
  let item := cInputs[0]!
  if (item.getObjValAs? String "group").toOption != some "golden" ||
      (item.getObjValAs? String "name").toOption != some stem then
    throw (IO.userError s!"{stem}: input identity mismatch")
  match item.getObjVal? "excluded" with
  | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"{stem}: input excluded")
  | _ => throw (IO.userError s!"{stem}: missing excluded")
  let defs ← match item.getObjVal? "definitions" with | .ok (.arr ds) => pure ds | _ => throw (IO.userError s!"{stem}: missing defs")
  let expDefs ← IO.ofExcept (entry.getObjValAs? Nat "definitions")
  if defs.size != expDefs then
    throw (IO.userError s!"{stem}: definitions count {defs.size} != {expDefs}")
  -- Check scopes
  let mut inScopeCount : Nat := 0
  match entry.getObjVal? "scopes" with
  | .ok (.obj expSc) =>
    let mut gotSc : Std.HashMap String Nat := {}
    for d in defs do
      match d.getObjVal? "scope" with
      | .ok (.obj kvs) =>
        if kvs.size != 1 then throw (IO.userError s!"{stem}: ambiguous scope")
        let sk := kvs.toList.head!.1
        gotSc := gotSc.insert sk (gotSc.getD sk 0 + 1)
      | _ => throw (IO.userError s!"{stem}: invalid scope")
    let gotJson := Json.mkObj (gotSc.toList.map fun (k, v) => (k, toJson v))
    if canonical gotJson != canonical (.obj expSc) then
      throw (IO.userError s!"{stem}: scopes mismatch: got {canonical gotJson}")
    inScopeCount := gotSc.getD "inScope" 0
  | _ =>
    for d in defs do
      if !hasExactKeys (← IO.ofExcept (d.getObjVal? "scope")) ["inScope"] then
        throw (IO.userError s!"{stem}: definition outside inScope")
    inScopeCount := defs.size
  for (lbl, tbl) in [("builtins", builtins), ("stdlib", stdlib)] do
    if (tbl.getObjValAs? Nat "version").toOption != some tVer then
      throw (IO.userError s!"{stem}: {lbl} version != {tVer}")
    let inps ← match tbl.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"{stem}: {lbl} missing inputs")
    if inps.size != 1 || (inps[0]!.getObjValAs? String "group").toOption != some "golden" ||
        (inps[0]!.getObjValAs? String "name").toOption != some stem then
      throw (IO.userError s!"{stem}: {lbl} input identity mismatch")

  -- Optional rangeComparison (must be registered in known range-comparison table)
  let mut rangeCount? : Option Nat := none
  let mut effectiveCorpus := corpus
  if (entry.getObjValAs? Bool "rangeComparison").toOption == some true then
    if stem != "named-declarations" then
      throw (IO.userError s!"{stem}: unexpected rangeComparison stem without registered expectation")
    let stripped := stripCandidates corpus
    let cnt ← checkNamedDeclarationsRanges stripped
    rangeCount? := some cnt
    effectiveCorpus := stripped
    cPath := workDir / s!"{stem}-ranges-corpus.json"
    writePretty cPath stripped

  -- Proof exchange (`surfaceCheck` + `answer_proof_queries` + `surfaceCheckAll`)
  let isIndep := stem == "named-types" || stem == "named-static-calls"
  let exBins : BinPaths := {
    formalRoot := formalRoot
    surfaceCheck := sixBins.surfaceCheck
    surfaceCheckAll := sixBins.surfaceCheckAll
    solver := solverBin
  }
  let proofDir := workDir / s!"{stem}-proof"
  let sx ← runSurfaceExchange exBins cPath bPath sPath proofDir { independent := isIndep }
  if sx.outsideCount != 0 then
    throw (IO.userError s!"{stem}: individual named surface input out of scope")
  -- Optional externalReplay (`checked-index-replay`)
  if let .ok er := entry.getObjVal? "externalReplay" then
    let ow ← IO.ofExcept (er.getObjValAs? String "owner")
    let qs ← IO.ofExcept (er.getObjValAs? Nat "queries")
    let us ← IO.ofExcept (er.getObjValAs? Nat "used")
    checkExternalReplay sixBins proofDir stem ow qs us

  let some scRep := sx.originals["golden\x00" ++ stem]?
    | throw (IO.userError s!"{stem}: missing strict surfaceCheck report")
  let scRepPath := outDir / s!"{stem}-surfaceCheck-report.json"
  writePretty scRepPath scRep
  let scAllRepPath := outDir / s!"{stem}-surfaceCheckAll-report.json"
  writePretty scAllRepPath sx.batchReport
  p1St ← p1St.observe "golden" stem 0 scRepPath ""
  p1St.write

  -- Verify strict surfaceCheck result, surfaceCheckAll counts, standardBodyChecks
  if canonical (← IO.ofExcept (scRep.getObjVal? "result")) != canonical (Json.mkObj [("ok", Json.bool true)]) then
    throw (IO.userError s!"{stem}: strict surfaceCheck rejected")
  let expSurfChecks := (entry.getObjValAs? Nat "surfaceChecks").toOption.getD inScopeCount
  let expCounts := Json.mkObj [
    ("matched", toJson expSurfChecks), ("mismatched", toJson (0 : Nat)),
    ("outOfScope", toJson (0 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)),
    ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
  ]
  if canonical (← IO.ofExcept (sx.batchReport.getObjVal? "counts")) != canonical expCounts then
    throw (IO.userError s!"{stem}: surfaceCheckAll counts mismatch")
  checkStandardBodyChecks formalRoot sx.batchReport effectiveCorpus stdlib {} {}

  -- Run desugarDiff & builtinCheck
  let desRepP := workDir / s!"{stem}-desugarDiff-report.json"
  let (desRc, _, desErr) ← runToolTimed sixBins.desugarDiff #[cPath.toString, bPath.toString, sPath.toString, desRepP.toString] 300
  if desRc != 0 then throw (IO.userError s!"{stem}: desugarDiff rc={desRc} {desErr}")
  let desRep ← readFileStrict desRepP
  let gDefs ← IO.ofExcept ((← IO.ofExcept (desRep.getObjVal? "golden")).getObjVal? "definitions")
  let expGDefs := Json.mkObj [("matched", toJson expDefs), ("mismatched", toJson (0 : Nat)),
    ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
  if canonical gDefs != canonical expGDefs || (desRep.getObjVal? "mismatches").toOption != some (Json.arr #[]) then
    throw (IO.userError s!"{stem}: desugarDiff mismatch")
  if let some rc := rangeCount? then
    if (desRep.getObjValAs? Nat "nonTopRanges").toOption != some rc ||
        (sx.batchReport.getObjValAs? Nat "nonTopRanges").toOption != some rc then
      throw (IO.userError s!"{stem}: nonTopRanges mismatch (expected {rc})")

  let biRepP := workDir / s!"{stem}-builtinCheck-report.json"
  let (biRc, _, biErr) ← runToolTimed sixBins.builtinCheck #[cPath.toString, bPath.toString, sPath.toString, biRepP.toString] 300
  if biRc != 0 then throw (IO.userError s!"{stem}: builtinCheck rc={biRc} {biErr}")
  let biRep ← readFileStrict biRepP
  if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) then
    throw (IO.userError s!"{stem}: builtinCheck errors non-empty")

  -- Optional coverage check
  match entry.getObjVal? "coverage" with
  | .ok (.obj covExp) =>
    let covPath := desugarDir / s!"{stem}-coverage.json"
    let covDoc ← readFileStrict covPath
    if (covDoc.getObjValAs? Nat "version").toOption != some covPVer then
      throw (IO.userError s!"{stem}: coverage version != {covPVer}")
    let covInps ← match covDoc.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"{stem}: coverage missing inputs")
    if covInps.size != 1 || (covInps[0]!.getObjValAs? String "group").toOption != some "golden" ||
        (covInps[0]!.getObjValAs? String "name").toOption != some stem then
      throw (IO.userError s!"{stem}: coverage identity mismatch")
    let mut covSum : Nat := 0
    for (ck, cv) in covExp.toArray do
      let expN ← IO.ofExcept cv.getNat?
      let gotN := match covInps[0]!.getObjVal? ck with | .ok (.arr xs) => xs.size | _ => 999999
      if gotN != expN then throw (IO.userError s!"{stem}: coverage.{ck} {gotN} != {expN}")
      covSum := covSum + expN
    if covSum > 0 then
      let cpRepP := workDir / s!"{stem}-coverage-report.json"
      let (cpRc, _, cpErr) ← runToolTimed sixBins.coverageProgramDiff #[covPath.toString, bPath.toString, cpRepP.toString] 300
      if cpRc != 0 then throw (IO.userError s!"{stem}: coverageProgramDiff rc={cpRc} {cpErr}")
      let cpRep ← readFileStrict cpRepP
      if (cpRep.getObjValAs? Nat "matched").toOption != some covSum ||
          (cpRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
          (cpRep.getObjValAs? Nat "outOfScope").toOption != some 0 ||
          (cpRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
        throw (IO.userError s!"{stem}: coverageProgramDiff mismatch")
  | _ => pure ()

  IO.println s!"named-input-{stem}: verified ({expDefs} defs, {expSurfChecks} surface checks)"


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

/-- `program-stage` command entry point. -/
def cliMainProgramStage (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let st ← match cliGetOpt args "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
  let d ← cliReqPathOpt args "--desugar"
  let w ← cliReqPathOpt args "--work"
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let bins := FormalSuite.Exchange.Group3Standalone.mkSixToolBins roots
  let toolBin := match st with
    | "program-desugar" => bins.desugarDiff
    | "program-builtins" => bins.builtinCheck
    | "program-coverage" => bins.coverageProgramDiff
    | _ => bins.desugarDiff
  runProgramStage fRoot st toolBin d w outOpt
  return 0

/-- `program-shard` command entry point. -/
def cliMainProgramShard (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let st ← match cliGetOpt args "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
  let d ← cliReqPathOpt args "--desugar"
  let w ← cliReqPathOpt args "--work"
  let o ← cliReqPathOpt args "--output"
  let perCase ← cliOptNatStrict args "--per-case-timeout" 60
  let firstIdx ← cliOptNatNonNegStrict args "--first" 0
  let lastIdx? ← cliOptNatMaybeStrict args "--last"
  let fk? ← match cliGetOpt args "--filter-keys" with
    | none => pure none
    | some p => do
      let txt ← IO.FS.readFile (System.FilePath.mk p)
      let mut set : Std.HashSet String := {}
      for line in txt.splitOn "\n" do
        let tr := line.trimAscii.toString
        if !tr.isEmpty then set := set.insert tr
      pure (some set)
  let bins := FormalSuite.Exchange.Group3Standalone.mkSixToolBins roots
  let toolBin := match st with
    | "desugar" => bins.desugarDiff
    | "builtins" => bins.builtinCheck
    | "coverage-program" => bins.coverageProgramDiff
    | _ => bins.desugarDiff
  runProgramShardStage fRoot st toolBin d w o perCase fk? (cliHasFlag args "--allow-mismatches") firstIdx lastIdx?
  return 0

/-- `batch-profile` command entry point. -/
def cliMainBatchProfile (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let prof ← match cliGetOpt args "--profile" with | some s => pure s | none => throw (IO.userError "missing --profile")
  let r ← cliReqPathOpt args "--rust-dir"
  let s := match cliGetOpt args "--solver" with
    | some p => System.FilePath.mk p
    | none => System.FilePath.mk "/nonexistent-solver"
  let w ← cliReqPathOpt args "--work"
  let o ← cliReqPathOpt args "--output"
  let bins := FormalSuite.Exchange.Group3Standalone.mkSixToolBins roots
  runBatchProfile fRoot bins s prof r w o
  return 0

/-- `named-input` command entry point. -/
def cliMainNamedInput (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let stem ← match cliGetOpt args "--stem" with | some s => pure s | none => throw (IO.userError "missing --stem")
  let d ← cliReqPathOpt args "--desugar"
  let s ← cliReqPathOpt args "--solver"
  let w ← cliReqPathOpt args "--work"
  let o ← cliReqPathOpt args "--output"
  let bins := FormalSuite.Exchange.Group3Standalone.mkSixToolBins roots
  runNamedInput fRoot bins s stem d w o
  return 0

end FormalSuite.Exchange.Group3Programs
