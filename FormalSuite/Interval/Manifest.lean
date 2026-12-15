/-
Full Lean implementation of the `interval-manifest` full-comparison stage
(`checkSourceManifest`, `checkIndependentManifest`, `requireSourceEvidence`,
`verifyRangeCounts`).

Verifies:
1. `input-manifest.json` integrity (`verifyIntervalInputs`).
2. All 10 `sourceDirNames` manifest/material/observation alignment, exclusions, coverage,
   and `intervalDiff analyze` reader-only check on `interval-manifest-corpus.json`.
3. Independent 5-profile + `flow-containers` `fuel-selection.json` manifests.
4. `profile-manifest.json` (10 profile/mode entries), `real-source-summary.json` (all 10 dirs,
   per-input report verification, recomputed `computeComparisonEvidence`, `requireSourceEvidence`
   including the `negativeAll` union and `negativeAbsentFor` exemption guards), VM summaries,
   `batch3/g2` `Log.formatRecord` call & 6-tool SHA-256 verification.
5. Downstream range verification (`range-source-comparison`, `range-budget-comparison`,
   `range-known-differences`) against fixed independent expectation tables.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Benitoite.Interval.Exchange
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalSuite.Interval.Collect
import FormalSuite.Interval.Compare

namespace FormalSuite.Interval.Manifest
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalSuite.Interval.Collect
open FormalSuite.Interval.Compare

private def requiredProfileSet : List String := ["base", "flow", "width", "range", "domain"]

private def sixToolNames : List String := [
  "builtinCheck", "coverageDiff", "coverageProgramDiff",
  "desugarDiff", "surfaceCheck", "surfaceCheckAll"
]

private def negativeCommon : List String := [
  "integer", "returnedInteger", "returnedWidths", "after", "context", "next", "warnings"
]

private def negativeFields : List String := ["candidates", "integer", "width", "independent"]

private def negativeExclusion : List String :=
  allowedExclusionReasons.flatMap fun r => negativeFields.map fun f => s!"{r}-{f}"

private def negativeUnknown : List String := ["unknownExclusionReason", "unknownOutsideReason"]

private def negativeAll : List String :=
  negativeCommon ++ negativeExclusion ++ negativeUnknown ++ ["independent", "userWarnings", "phasePosition"]

private def negativeAbsentFor (dirName : String) : List String :=
  if dirName == "programs" then ["phasePosition"]
  else if dirName == "identity" then negativeExclusion ++ negativeUnknown ++ ["phasePosition"]
  else if dirName == "manifest/manifest-interval" then ["independent"]
  else if dirName == "range/interval" then negativeExclusion ++ negativeUnknown ++ ["phasePosition"]
  else negativeExclusion ++ negativeUnknown ++ ["independent", "phasePosition"]

/-- Read a count field, stored as a decimal string or a natural number. A missing or non-numeric
    count is an error; it is never read as 0. -/
private def reqCount (j : Json) (fld : String) : IO Nat := do
  match j.getObjVal? fld with
  | .ok (.str s) =>
    match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"count field '{fld}' is not a natural number: {s}")
  | .ok v =>
    match v.getNat? with
    | .ok n => pure n
    | .error _ => throw (IO.userError s!"count field '{fld}' is not a natural number")
  | .error _ => throw (IO.userError s!"missing count field '{fld}'")

private def readIntervalReport (path : System.FilePath) : IO Json := do
  let rep ← readFileStrict path
  if (rep.getObjValAs? String "kind").toOption != some "interval-report" ||
     (rep.getObjValAs? Nat "version").toOption != some exchangeVersion then
    throw (IO.userError s!"unsupported interval report kind or version: {path}")
  return rep

-- ============================================================================
-- 1. `checkSourceManifest` and `checkIndependentManifest`
-- ============================================================================

def checkSourceManifest (srcDir outDir intervalDiffExe : System.FilePath) : IO Json := do
  IO.FS.createDirAll outDir
  let manCur ← openJsonArrayCursor (srcDir / "interval-manifest.json") "inputs"
  let matCur ← openJsonArrayCursor (srcDir / "interval-material.json") "inputs"
  let obsCur ← openJsonArrayCursor (srcDir / "interval-observations.json") "inputs"
  let mut seenPairs : Std.HashSet String := {}
  let mut countsMap : Std.HashMap String Nat := {}
  let mut expected : Array (String × Array String × Nat) := #[]
  let mut rejected : Array Json := #[]
  repeat do
    let some row ← manCur.nextJson? | break
    let grp ← IO.ofExcept (reqStr row "group" "manifest")
    let nm ← IO.ofExcept (reqStr row "name" "manifest")
    let pairKey := s!"{grp}\x00{nm}"
    if seenPairs.contains pairKey then
      throw (IO.userError s!"checkSourceManifest ({srcDir}): duplicate manifest input ({grp}, {nm})")
    seenPairs := seenPairs.insert pairKey
    let outside ← IO.ofExcept (validateExclusionRows row)
    let rCounts ← IO.ofExcept (reqField row "counts" "manifest")
    match rCounts with
    | .obj kvs =>
      for (k, v) in kvs.toArray do
        let n ← reqCount (Json.mkObj [(k, v)]) k
        countsMap := countsMap.insert k (countsMap[k]?.getD 0 + n)
    | _ => pure ()
    let checker ← IO.ofExcept (reqStr row "checker" "manifest")
    if checker == "failed" then
      if !outside.isEmpty then
        throw (IO.userError s!"checkSourceManifest ({srcDir}): unchecked input has exclusions: {nm}")
      continue
    if checker != "succeeded" || (row.getObjValAs? Bool "enumerationComplete").toOption != some true then
      throw (IO.userError s!"checkSourceManifest ({srcDir}): incomplete enumeration ({grp}, {nm})")
    let inpName ← IO.ofExcept (reqStr row "input" "manifest")
    let some mat ← matCur.nextJson? | throw (IO.userError s!"checkSourceManifest: material ended before {inpName}")
    let some obs ← obsCur.nextJson? | throw (IO.userError s!"checkSourceManifest: observations ended before {inpName}")
    if (mat.getObjValAs? String "name").toOption != some inpName ||
       (obs.getObjValAs? String "name").toOption != some inpName then
      throw (IO.userError s!"checkSourceManifest: material/observation name mismatch at {inpName}")
    let exclBodies ← IO.ofExcept (validateExclusions row obs)
    let exclArr ← IO.ofExcept (reqArr row "excluded" "manifest")
    let mut exclDefNames : Std.HashSet String := {}
    for er in exclArr do
      exclDefNames := exclDefNames.insert (← IO.ofExcept (reqStr er "definition" "excluded"))
    let matMods ← IO.ofExcept (reqArr mat "modules" "material")
    let mut rootNames : Array String := #[]
    for m in matMods do
      for d in (← IO.ofExcept (reqArr m "definitions" "module")) do
        rootNames := rootNames.push (← IO.ofExcept (reqStr d "name" "def"))
    let rowDefs ← IO.ofExcept (reqArr row "definitions" "manifest")
    let mut expRootNames : Array String := #[]
    let mut flatMan : Array String := #[]
    for rd in rowDefs do
      let sNm ← IO.ofExcept (reqStr (← IO.ofExcept (reqField rd "source" "def")) "name" "def.source")
      if !exclDefNames.contains sNm then expRootNames := expRootNames.push sNm
      for bk in (← IO.ofExcept (reqArr rd "manifest" "def")) do
        flatMan := flatMan.push (← IO.ofExcept bk.getStr?)
    if rootNames != expRootNames then
      throw (IO.userError s!"checkSourceManifest ({inpName}): root definition names differ")
    if (← reqCount rCounts "inputDefinitions") != rootNames.size + exclArr.size then
      throw (IO.userError s!"checkSourceManifest ({inpName}): inputDefinitions count differs")
    let rowMan ← IO.ofExcept ((← IO.ofExcept (reqArr row "manifest" "manifest")).mapM (·.getStr?))
    let mut manSet : Std.HashSet String := {}
    for k in rowMan do manSet := manSet.insert k
    if rowMan != flatMan || manSet.size != rowMan.size || rowMan.size != (← reqCount rCounts "allBodies") then
      throw (IO.userError s!"checkSourceManifest ({inpName}): source body manifest order or count differs")
    let obsMap ← IO.ofExcept (validateObservedBodies obs)
    IO.ofExcept (validateCoverage row obsMap)
    let rowBodies ← IO.ofExcept (reqArr row "bodies" "manifest")
    for (fld, flag) in [("topBodies", "top"), ("bottomBodies", "bottom"),
                        ("informativeBodies", "informative"), ("depthBodies", "depth")] do
      let cnt := rowBodies.foldl (init := 0) fun acc b =>
        if (b.getObjValAs? Bool flag).toOption == some true then acc + 1 else acc
      if cnt != (← reqCount rCounts fld) then
        throw (IO.userError s!"checkSourceManifest ({inpName}): body count mismatch on {fld}")
    for b in rowBodies do
      let bDef ← IO.ofExcept (reqStr b "definition" "body")
      let valAvail := (b.getObjValAs? Bool "valueAvailable").toOption == some true
      if valAvail then
        if !exclBodies.contains bDef && (b.getObjVal? "top").toOption == some Json.null then
          throw (IO.userError s!"checkSourceManifest ({inpName}): non-excluded valueAvailable body has null top: {bDef}")
      else
        if (b.getObjValAs? Bool "informative").toOption == some true then
          throw (IO.userError s!"checkSourceManifest ({inpName}): unavailable body marked informative: {bDef}")
    let nonExclMan := rowMan.filter (!exclBodies.contains ·)
    expected := expected.push (inpName, nonExclMan, rootNames.size)
    for er in exclArr do
      match er with
      | .obj kvs => rejected := rejected.push (Json.mkObj (("input", Json.str inpName) :: kvs.toArray.toList))
      | _ => pure ()
  if (← matCur.nextJson?).isSome || (← obsCur.nextJson?).isSome then
    throw (IO.userError s!"checkSourceManifest ({srcDir}): trailing material or observations")
  if expected.isEmpty || countsMap["informativeBodies"]?.getD 0 == 0 then
    throw (IO.userError s!"checkSourceManifest ({srcDir}): empty or allTop source observations")
  -- Run `intervalDiff analyze` on each shard of `interval-manifest-corpus.json`
  let shardFiles ← resolveIndexFiles (srcDir / "interval-manifest-corpus.json")
  let mut expCursor : Nat := 0
  for idx in [:shardFiles.size] do
    let shard := shardFiles[idx]!
    let repFile := if shardFiles.size == 1 then "source-manifest.report.json" else s!"source-manifest-{idx}.report.json"
    let repPath := outDir / repFile
    let r ← runSimple {
      cmd := intervalDiffExe.toString
      args := #["analyze", shard.toString, repPath.toString]
    }
    if r.exitCode != 1 || !(← repPath.pathExists) then
      throw (IO.userError s!"checkSourceManifest ({shard}): expected exit 1, got {r.exitCode}: {r.stderr}")
    let rep ← readIntervalReport repPath
    if (rep.getObjValAs? Bool "matched").toOption != some true ||
       (rep.getObjValAs? Bool "accepted").toOption != some false ||
       (rep.getObjValAs? String "comparedCount").toOption != some "0" ||
       (rep.getObjValAs? String "informativeCount").toOption != some "0" ||
       (rep.getObjVal? "acceptanceReasons").toOption != some (toJson #["emptyComparison", "allTop"]) ||
       (rep.getObjValAs? String "excludedCount").toOption != some "0" ||
       (rep.getObjValAs? String "phaseDepthCount").toOption != some "0" then
      throw (IO.userError s!"checkSourceManifest ({shard}): unexpected reader report: {rep.compress}")
    let repInps ← IO.ofExcept (reqArr rep "inputs" "reader report")
    for actual in repInps do
      if h : expCursor < expected.size then
        let (expName, expBodies, expRoots) := expected[expCursor]
        expCursor := expCursor + 1
        let actName ← IO.ofExcept (reqStr actual "name" "actual")
        let actMan ← IO.ofExcept ((← IO.ofExcept (reqArr actual "manifest" "actual")).mapM (·.getStr?))
        let actBodies ← IO.ofExcept (reqArr actual "bodies" "actual")
        let actUnprod ← IO.ofExcept (reqArr actual "unproducedBodies" "actual")
        let unprodDefs ← IO.ofExcept (actUnprod.mapM (reqStr · "definition" "unproduced"))
        let unprodMismatches ← IO.ofExcept (actUnprod.mapM (reqArr · "mismatches" "unproduced"))
        let unprodClean := unprodMismatches.all (·.isEmpty)
        let actRootCnt ← reqCount (← IO.ofExcept (reqField actual "counts" "actual")) "inputDefinitions"
        if actName != expName || actMan != expBodies || !actBodies.isEmpty ||
           unprodDefs != expBodies || !unprodClean || actRootCnt != expRoots then
          throw (IO.userError s!"checkSourceManifest ({expName}): reader manifest mismatch")
      else
        throw (IO.userError s!"checkSourceManifest ({srcDir}): extra reader input")
  if expCursor != expected.size then
    throw (IO.userError s!"checkSourceManifest ({srcDir}): missing reader input ({expCursor} < {expected.size})")
  let countsJson := Json.mkObj ((countsMap.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, Lean.toJson v))
  return Json.mkObj [
    ("inputs", Lean.toJson seenPairs.size),
    ("excluded", Json.arr rejected),
    ("counts", countsJson),
    ("manifestMatched", Json.bool true),
    ("readerExit", Lean.toJson (1 : Nat)),
    ("legacyInputCount", Json.null),
    ("supplementalSourceCount", Lean.toJson (0 : Nat)),
    ("legacyInputsPreserved", Json.null),
    ("rustAnalysisCompared", Json.bool false),
    ("vmCompared", Json.bool false)
  ]

def checkIndependentManifest (comparisonDir : System.FilePath) : IO (Array Json) := do
  let selections ← IO.ofExcept ((← readFileStrict (comparisonDir / "fuel-selection.json")).getArr?)
  let mut results : Array Json := #[]
  let mut profSet : Std.HashSet String := {}
  for sel in selections do
    let prof ← IO.ofExcept (reqStr sel "profile" "fuel-selection")
    let attempts ← IO.ofExcept (reqArr sel "attempts" "fuel-selection")
    let attempt := attempts.size - 1
    let (label, inputName) :=
      if prof == "flow-containers" then ("fuel-selected", "fuel-selected.json")
      else (s!"{prof}-analyze-{attempt}", s!"{prof}-analyze-{attempt}.input.json")
    let corpus ← readFileStrict (comparisonDir / inputName)
    let report ← readIntervalReport (comparisonDir / s!"{label}.report.json")
    let infCnt ← reqCount report "informativeCount"
    if (report.getObjValAs? Bool "matched").toOption != some true ||
       (report.getObjValAs? Bool "accepted").toOption != some true ||
       infCnt == 0 ||
       (report.getObjValAs? String "excludedCount").toOption != some "0" ||
       (report.getObjValAs? String "phaseDepthCount").toOption != some "0" then
      throw (IO.userError s!"checkIndependentManifest ({prof}): report gate failed")
    let cInps ← IO.ofExcept (reqArr corpus "inputs" "corpus")
    let rInps ← IO.ofExcept (reqArr report "inputs" "report")
    if cInps.size != rInps.size then
      throw (IO.userError s!"checkIndependentManifest ({prof}): input count mismatch")
    let mut roots : Nat := 0
    let mut bodies : Nat := 0
    for i in [:cInps.size] do
      let src := cInps[i]!
      let act := rInps[i]!
      let mut expNames : Array String := #[]
      for mod in (← IO.ofExcept (reqArr src "modules" "src")) do
        let defs ← IO.ofExcept (reqArr mod "definitions" "mod")
        roots := roots + defs.size
        for d in defs do
          expNames := expNames.push (← IO.ofExcept (reqStr d "name" "def"))
      if let .ok (.arr ebs) := src.getObjVal? "expectedBodies" then
        for eb in ebs do
          expNames := expNames.push (← IO.ofExcept (reqStr eb "definition" "expectedBody"))
      let mut expSet : Std.HashSet String := {}
      for nm in expNames do expSet := expSet.insert nm
      if expSet.size != expNames.size then
        throw (IO.userError s!"checkIndependentManifest ({prof}): duplicate expected body name")
      let actMan ← IO.ofExcept ((← IO.ofExcept (reqArr act "manifest" "act")).mapM (·.getStr?))
      let mut actSet : Std.HashSet String := {}
      for nm in actMan do actSet := actSet.insert nm
      if expSet.size != actSet.size || !expSet.toList.all (actSet.contains ·) then
        throw (IO.userError s!"checkIndependentManifest ({prof}): manifest set mismatch")
      bodies := bodies + expNames.size
    let pm ← IO.ofExcept (reqField report "profileManifest" "report")
    if (pm.getObjValAs? String "definitionCount").toOption != some (toString roots) ||
       (pm.getObjValAs? String "bodyCount").toOption != some (toString bodies) ||
       (report.getObjValAs? String "comparedCount").toOption != some (toString bodies) then
      throw (IO.userError s!"checkIndependentManifest ({prof}): profileManifest count mismatch")
    let rProf ← IO.ofExcept (reqStr report "profile" "report")
    profSet := profSet.insert rProf
    results := results.push (Json.mkObj [
      ("profile", Json.str rProf),
      ("label", Json.str prof),
      ("inputs", Lean.toJson cInps.size),
      ("definitions", Lean.toJson roots),
      ("bodies", Lean.toJson bodies),
      ("informative", Lean.toJson infCnt),
      ("manifestMatched", Json.bool true)
    ])
  if profSet.size != requiredProfileSet.length || !requiredProfileSet.all (profSet.contains ·) then
    throw (IO.userError "checkIndependentManifest: required profiles incomplete")
  return results

/-- Read the required `phaseStops` phases and `excluded` rows of one source
    evidence row. Both fields are mandatory: a missing field is an error,
    never an empty list. -/
def parseSourceRowStops (src : Json) (name : String) : Except String (Array String × Array Json) := do
  let pStops ← reqArr src "phaseStops" name
  let pPhases ← pStops.mapM (reqStr · "phase" s!"{name}.phaseStops")
  let excl ← reqArr src "excluded" name
  return (pPhases, excl)

-- ============================================================================
-- 2. `requireSourceEvidence`
-- ============================================================================

private def requireSourceEvidence (sources : Array Json) (evidences : Array ComparisonEvidence) : IO Unit := do
  if sources.size != sourceDirNames.length || evidences.size != sourceDirNames.length then
    throw (IO.userError "missing source evidence")
  let mut negUnion : Std.HashSet String := {}
  let mut totalNonBot : Nat := 0
  let mut totalNonTopRet : Nat := 0
  for i in [:sourceDirNames.length] do
    let name := sourceDirNames[i]!
    let src := sources[i]!
    let act := evidences[i]!
    let srcNonBot ← reqCount src "nonBottomInformativeBodies"
    let srcUserW ← reqCount src "userWarnings"
    if srcNonBot != act.nonBottomInformativeBodies then
      throw (IO.userError s!"{name}: source evidence differs: nonBottomInformativeBodies ({srcNonBot} != {act.nonBottomInformativeBodies})")
    if srcUserW != act.userWarnings then
      throw (IO.userError s!"{name}: source evidence differs: userWarnings ({srcUserW} != {act.userWarnings})")
    if canonical (← IO.ofExcept (reqField src "bodyReturns" name)) != canonical act.bodyReturns.toJson then
      throw (IO.userError s!"{name}: source return evidence differs: bodyReturns")
    if canonical (← IO.ofExcept (reqField src "independentReturns" name)) != canonical act.independentReturns.toJson then
      throw (IO.userError s!"{name}: source return evidence differs: independentReturns")
    if act.nonBottomInformativeBodies == 0 && act.userWarnings == 0 && act.nonTopIndependentInputs == 0 then
      throw (IO.userError s!"{name}: no non-Bottom informative body, user warning or non-Top independent input")
    let negArr ← IO.ofExcept ((← IO.ofExcept (reqArr src "negativeCases" name)).mapM (·.getStr?))
    let mut cases : Std.HashSet String := {}
    for c in negArr do
      if cases.contains c then throw (IO.userError s!"{name}: duplicate negative case '{c}'")
      if !negativeAll.contains c then throw (IO.userError s!"{name}: unknown negative case '{c}'")
      cases := cases.insert c
      negUnion := negUnion.insert c
    let absent := negativeAbsentFor name
    for req in negativeCommon do
      if !cases.contains req then throw (IO.userError s!"{name}: required negative case missing: {req}")
    for req in negativeAll do
      if !absent.contains req && !cases.contains req then
        throw (IO.userError s!"{name}: required negative case missing: {req}")
    if absent.contains "independent" && (← reqCount src "independentCandidates") != 0 then
      throw (IO.userError s!"{name}: independent exemption has warning candidates")
    let (pPhases, excl) ← IO.ofExcept (parseSourceRowStops src name)
    if absent.contains "phasePosition" && pPhases.contains "discovery" then
      throw (IO.userError s!"{name}: phasePosition exemption has discovery stop")
    if absent.any (fun a => negativeExclusion.contains a || negativeUnknown.contains a) && !excl.isEmpty then
      throw (IO.userError s!"{name}: exclusion exemption has excluded definitions")
    totalNonBot := totalNonBot + act.nonBottomInformativeBodies
    totalNonTopRet := totalNonTopRet + act.bodyReturns.nonTop + act.independentReturns.nonTop
  if totalNonBot == 0 then
    throw (IO.userError "no non-Bottom informative body across source collections")
  if totalNonTopRet == 0 then
    throw (IO.userError "no non-Top return range across source collections")
  for req in negativeAll do
    if !negUnion.contains req then
      throw (IO.userError s!"negative case union incomplete: missing '{req}'")

-- ============================================================================
-- 3. `verifyRangeCounts`
-- ============================================================================

private def verifyRangeCounts (roots : RepoRoots) (desugarDir : System.FilePath) : IO (List (String × Json)) := do
  let procEx := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export"
  let formEx := roots.formal / "exchange" / "desugar_export"
  let srcExpPath := procEx / "range-sources" / "expected.json"
  let repExpPath := formEx / "range-sources" / "report-expected.json"
  let budExpPath := procEx / "range-budget" / "expected.json"
  -- 3a. range-source-comparison/summary.json
  let rs ← readFileStrict (desugarDir / "range-source-comparison" / "summary.json")
  if (rs.getObjValAs? String "status").toOption != some "passed" ||
     (rs.getObjValAs? Nat "groups").toOption.getD 0 == 0 ||
     (rs.getObjValAs? Nat "definitions").toOption.getD 0 == 0 ||
     (rs.getObjValAs? Nat "rejections").toOption.getD 0 == 0 ||
     (rs.getObjValAs? Nat "excluded").toOption.getD 0 == 0 then
    throw (IO.userError "range source comparison missing or incomplete")
  let sixE ← IO.ofExcept ((← IO.ofExcept (reqArr rs "sixEntries" "rangeSources")).mapM (·.getStr?))
  if sixE.qsort (· < ·) != sixToolNames.toArray then
    throw (IO.userError "range source six entries missing or duplicated")
  let rsNonTopObj ← IO.ofExcept ((← IO.ofExcept (reqField rs "nonTopRanges" "rangeSources")).getObj?)
  if rsNonTopObj.isEmpty || !rsNonTopObj.toArray.all (fun (_, v) => (v.getNat?.toOption.getD 0) > 0) then
    throw (IO.userError "range source group all Top or absent")
  let srcExpCases ← IO.ofExcept (reqArr (← readFileStrict srcExpPath) "cases" "range-sources/expected.json")
  let mut checkedCases : Array (String × Json) := #[]
  let mut expPrepRej : Std.HashMap String Json := {}
  let mut reqRanges : Array (String × Json) := #[]
  let mut topRanges : Array (String × Json) := #[]
  let mut checkedDefSum : Nat := 0
  for c in srcExpCases do
    if (c.getObjValAs? Nat "exit").toOption == some 0 then
      let nm ← IO.ofExcept (reqStr c "name" "case")
      let minNT ← reqCount c "nonTopRangesMinimum"
      if minNT > 0 then reqRanges := reqRanges.push (nm, c) else topRanges := topRanges.push (nm, c)
      if let .ok pr := c.getObjVal? "preparationRejected" then
        expPrepRej := expPrepRej.insert nm pr
      else
        checkedCases := checkedCases.push (nm, c)
        checkedDefSum := checkedDefSum + (← reqCount c "definitions")
  let surf ← IO.ofExcept (reqField rs "surfaceCheck" "rangeSources")
  let expSurfCounts := Json.mkObj [
    ("matched", Lean.toJson checkedCases.size),
    ("mismatched", Lean.toJson (0 : Nat)),
    ("preparationRejected", Lean.toJson expPrepRej.size)
  ]
  if canonical (← IO.ofExcept (reqField surf "counts" "surfaceCheck")) != canonical expSurfCounts then
    throw (IO.userError "range source surface counts differ from independent expectations")
  let surfOutcomes ← IO.ofExcept (reqArr surf "outcomes" "surfaceCheck")
  let rejOutcomes := surfOutcomes.filter fun e => (e.getObjValAs? String "outcome").toOption == some "preparationRejected"
  if rejOutcomes.size != expPrepRej.size then
    throw (IO.userError "range source preparation rejections count differs")
  for ro in rejOutcomes do
    let nm ← IO.ofExcept (reqStr ro "name" "outcome")
    let causes ← IO.ofExcept (reqField ro "causes" "outcome")
    match expPrepRej[nm]? with
    | some ec =>
      if canonical causes != canonical ec then
        throw (IO.userError s!"range source preparation rejection causes differ for {nm}")
    | none => throw (IO.userError s!"unexpected range source preparation rejection: {nm}")
  if (rs.getObjValAs? Nat "groups").toOption != some checkedCases.size ||
     (rs.getObjValAs? Nat "definitions").toOption != some checkedDefSum then
    throw (IO.userError "range source groups or definition counts differ from independent expectations")
  if rsNonTopObj.toArray.size != reqRanges.size then
    throw (IO.userError "range source nonTop groups count differs")
  for (nm, c) in reqRanges do
    let actVal := (rsNonTopObj.get? nm).bind (·.getNat?.toOption)
    let expVal := (c.getObjValAs? Nat "nonTopRanges").toOption
    if actVal != expVal then
      throw (IO.userError s!"range source nonTopRanges differs for {nm}: {repr actVal} != {repr expVal}")
  let rsTopObj ← IO.ofExcept ((← IO.ofExcept (reqField rs "topCompatibility" "rangeSources")).getObj?)
  if rsTopObj.toArray.size != topRanges.size then
    throw (IO.userError "range source topCompatibility groups count differs")
  for (nm, c) in topRanges do
    let some actVal := (rsTopObj.get? nm).bind (·.getNat?.toOption)
      | throw (IO.userError s!"range source topCompatibility missing {nm}")
    let minNT ← reqCount c "nonTopRangesMinimum"
    if actVal < minNT then throw (IO.userError s!"range source topCompatibility below min for {nm}")
    if let .ok exact := c.getObjValAs? Nat "nonTopRanges" then
      if actVal != exact then throw (IO.userError s!"range source topCompatibility differs for {nm}")
  let succArr ← IO.ofExcept (reqArr rs "successes" "rangeSources")
  if succArr.size != checkedCases.size then
    throw (IO.userError "range source successes count differs")
  for i in [:checkedCases.size] do
    let (expNm, expC) := checkedCases[i]!
    let sRow := succArr[i]!
    if (sRow.getObjValAs? String "name").toOption != some expNm ||
       (sRow.getObjValAs? Nat "definitions").toOption != (expC.getObjValAs? Nat "definitions").toOption ||
       (sRow.getObjValAs? Bool "allDefinitionsChecked").toOption != some true then
      throw (IO.userError s!"range source definition manifest incomplete at {expNm}")
  let repCases ← IO.ofExcept (reqArr (← readFileStrict repExpPath) "cases" "report-expected.json")
  let expCmds := repCases.foldl (init := 0) fun acc c =>
    let isDoc := (c.getObjVal? "expected" >>= (·.getObjValAs? Bool "doc")).toOption == some true
    acc + (if isDoc then 1 else 2)
  let expRepSub := Json.mkObj [
    ("inputs", Lean.toJson repCases.size),
    ("commands", Lean.toJson expCmds),
    ("status", Json.str "passed")
  ]
  if canonical (← IO.ofExcept (reqField rs "reportSubset" "rangeSources")) != canonical expRepSub then
    throw (IO.userError "fixed reporting subset comparison incomplete")
  -- 3b. range-budget-comparison/summary.json
  let bud ← readFileStrict (desugarDir / "range-budget-comparison" / "summary.json")
  let budCases ← IO.ofExcept (reqArr bud "cases" "rangeBudgets")
  let mut budNames : Std.HashSet String := {}
  for c in budCases do budNames := budNames.insert (← IO.ofExcept (reqStr c "name" "budget case"))
  if budCases.size != 3 || budNames.size != 3 then
    throw (IO.userError "range budget cases missing or duplicated")
  let leanBud := budCases.filter fun c => (c.getObjVal? "key").isOk
  let cmpBud := leanBud.filter fun c => (c.getObjValAs? String "lean").toOption == some "compared"
  let rejBud := leanBud.filter fun c => (c.getObjValAs? String "lean").toOption == some "preparationRejected"
  if (bud.getObjValAs? Bool "success").toOption != some true ||
     (bud.getObjValAs? Nat "rustOnlyCases").toOption != some 1 ||
     leanBud.size != 2 || cmpBud.size + rejBud.size != 2 ||
     (bud.getObjValAs? Nat "leanComparedCases").toOption != some cmpBud.size ||
     (bud.getObjValAs? Nat "requiredReasonComparisons").toOption != some cmpBud.size ||
     (bud.getObjValAs? Nat "leanPreparationRejectedCases").toOption != some rejBud.size then
    throw (IO.userError "range budget comparison incomplete")
  if !rejBud.isEmpty then
    throw (IO.userError "range budget preparation rejections differ from expected empty set")
  for c in leanBud do
    if (c.getObjValAs? Nat "nonTopRangesWithoutCandidates").toOption.getD 0 == 0 ||
       (c.getObjValAs? Nat "definitions").toOption.getD 0 == 0 then
      throw (IO.userError "range budget comparison empty or all Top")
  let budExpCases ← IO.ofExcept (reqArr (← readFileStrict budExpPath) "cases" "range-budget/expected.json")
  let mut expStops : List (String × Json) := []
  let mut expMismatches : Array Json := #[]
  for c in budExpCases do
    let nm ← IO.ofExcept (reqStr c "name" "budget expected case")
    let rawFirst := (c.getObjVal? "firstStopPreorder").toOption.getD Json.null
    let corrFirst := match c.getObjVal? "firstStopPreorderCorrection" >>= (·.getObjVal? "value") with
      | .ok v => v
      | .error _ => rawFirst
    expStops := expStops ++ [(nm, corrFirst)]
    if canonical rawFirst != canonical corrFirst then
      expMismatches := expMismatches.push (Json.mkObj [
        ("name", Json.str nm), ("expected", rawFirst), ("actual", corrFirst)
      ])
  if canonical (← IO.ofExcept (reqField bud "auxiliaryFirstStops" "rangeBudgets")) != canonical (Json.mkObj expStops) then
    throw (IO.userError "range budget auxiliary stop differs from corrected expectation")
  if canonical (← IO.ofExcept (reqField bud "auxiliaryExpectedMismatches" "rangeBudgets")) != canonical (Json.arr expMismatches) ||
     (bud.getObjValAs? Nat "auxiliaryExpectedMismatchCount").toOption != some expMismatches.size then
    throw (IO.userError "range budget auxiliary mismatch set differs")
  -- 3c. range-known-differences/summary.json
  let kd ← readFileStrict (desugarDir / "range-known-differences" / "summary.json")
  let expKdExcl := Json.mkObj [("E0711", Lean.toJson (1 : Nat)), ("leanStringPrecision", Lean.toJson (1 : Nat))]
  if (kd.getObjValAs? Bool "success").toOption != some true ||
     canonical (← IO.ofExcept (reqField kd "exclusions" "knownDifferences")) != canonical expKdExcl then
    throw (IO.userError "range known exclusions differ")
  let kdCases ← IO.ofExcept (reqArr kd "cases" "knownDifferences")
  let mut kdNames : Std.HashSet String := {}
  let mut ctrlCount : Nat := 0
  for c in kdCases do
    kdNames := kdNames.insert (← IO.ofExcept (reqStr c "name" "kd case"))
    if (c.getObjVal? "exclusion").toOption == some Json.null then ctrlCount := ctrlCount + 1
  if kdCases.size != 3 || kdNames.size != 3 || ctrlCount != 1 then
    throw (IO.userError "range known exclusions or accepted control missing")
  let (_, srcExpSha) ← hashFile srcExpPath
  let (_, repExpSha) ← hashFile repExpPath
  return [
    ("rangeSources", rs),
    ("rangeSourceExpectedHashes", Json.mkObj [("sources", Json.str srcExpSha), ("reports", Json.str repExpSha)]),
    ("rangeBudgets", bud),
    ("rangeBudgetPreparationRejected", Json.arr #[]),
    ("rangeKnownDifferences", kd)
  ]

-- ============================================================================
-- 4. `counts`
-- ============================================================================

private partial def hasLogFormatRecordCall (v : Json) : Bool :=
  match v with
  | .obj kvs =>
    let direct := match v.getObjVal? "call" >>= (·.getObjVal? "callee") with
      | .ok callee => (callee.compress.splitOn "Log.formatRecord").length > 1
      | .error _ => false
    direct || kvs.toArray.any (fun (_, c) => hasLogFormatRecordCall c)
  | .arr xs => xs.any hasLogFormatRecordCall
  | _ => false

private def isSourceAnalysisReportName (name : String) : Bool :=
  if !name.startsWith "source-analysis-" || !name.endsWith ".report.json" then false
  else
    let mid := ((name.drop "source-analysis-".length).dropEnd ".report.json".length).toString
    !mid.isEmpty && mid.all Char.isDigit

private def verifyCounts (roots : RepoRoots) (desugarDir intervalDir : System.FilePath) : IO Json := do
  let comparison := intervalDir / "comparison"
  -- 4a. profile-manifest.json
  let profilesDoc ← readFileStrict (comparison / "profile-manifest.json")
  let reqProfs ← IO.ofExcept ((← IO.ofExcept (reqArr profilesDoc "requiredProfiles" "profile-manifest")).mapM (·.getStr?))
  if reqProfs.qsort (· < ·) != requiredProfileSet.toArray.qsort (· < ·) then
    throw (IO.userError "required profiles differ")
  let profRows ← IO.ofExcept (reqArr profilesDoc "profiles" "profile-manifest")
  if profRows.size != 10 then throw (IO.userError s!"expected 10 profile/mode rows, got {profRows.size}")
  let mut pmSet : Std.HashSet (String × String) := {}
  for p in profRows do
    let pr ← IO.ofExcept (reqStr p "profile" "profile row")
    let md ← IO.ofExcept (reqStr p "mode" "profile row")
    if !requiredProfileSet.contains pr || (md != "analyze" && md != "eval") then
      throw (IO.userError s!"unexpected profile/mode: ({pr}, {md})")
    pmSet := pmSet.insert (pr, md)
    if (← reqCount p "comparedCount") == 0 then
      throw (IO.userError s!"empty independent comparison on ({pr}, {md})")
    if md == "analyze" && (p.getObjValAs? String "excludedCount").toOption != some "0" then
      throw (IO.userError s!"independent analysis exclusion on {pr}")
  if pmSet.size != 10 then throw (IO.userError "missing or duplicate profile/mode")
  -- 4b. real-source-summary.json + all 10 sourceDirNames
  let sources ← IO.ofExcept ((← readFileStrict (comparison / "real-source-summary.json")).getArr?)
  if sources.size != sourceDirNames.length then
    throw (IO.userError s!"missing real source comparison: got {sources.size}, expected {sourceDirNames.length}")
  let mut evidences : Array ComparisonEvidence := #[]
  for idx in [:sourceDirNames.length] do
    let name := sourceDirNames[idx]!
    let src := sources[idx]!
    if (src.getObjValAs? Bool "rustLeanMatched").toOption != some true ||
       (← reqCount src "comparedBodies") == 0 ||
       (← reqCount src "informativeBodies") == 0 then
      throw (IO.userError s!"{name}: empty/allTop source comparison")
    if (src.getObjValAs? String "depthExcluded").toOption != some "0" ||
       (src.getObjValAs? String "phaseDepth").toOption != some "0" then
      throw (IO.userError s!"{name}: depth exclusion")
    let logDir := comparison / s!"real-source-{idx}"
    let subSummary ← readFileStrict (logDir / "source-analysis-summary.json")
    if canonical src != canonical subSummary then
      throw (IO.userError s!"{name}: source summary differs from real-source-{idx}/source-analysis-summary.json")
    -- Collect top-level `source-analysis-<n>.report.json` filenames; verify count, exact set,
    -- and `comparedCount` sum inside the single lockstep pass below (avoids parsing reports twice).
    let dirEntries ← logDir.readDir
    let mut repFileSet : Std.HashSet String := {}
    for e in dirEntries do
      if isSourceAnalysisReportName e.fileName then
        repFileSet := repFileSet.insert e.fileName
    let expInputs ← reqCount src "inputs"
    if repFileSet.size != expInputs then
      throw (IO.userError s!"{name}: source reports count {repFileSet.size} != {expInputs}")
    let mut repCmpSum : Nat := 0
    let mut seenRepFiles : Std.HashSet String := {}
    -- Lockstep constant-memory verification of manifest + observations against saved reports
    -- in small 4-way parallel batches (preserves exact order and every check).
    let manCur ← openJsonArrayCursor (intervalDir / name / "interval-manifest.json") "inputs"
    let obsCur ← openJsonArrayCursor (intervalDir / name / "interval-observations.json") "inputs"
    let mut tot : ComparisonEvidence := {}
    let mut succeededCount : Nat := 0
    repeat do
      let mut rawBatch : Array ByteArray := #[]
      for _ in [:16] do
        match ← manCur.nextRaw? with
        | some raw => rawBatch := rawBatch.push raw
        | none => break
      if rawBatch.isEmpty then break
      let parseManTasks : Array (IO Json) := rawBatch.map fun raw => do
        let txt ← match String.fromUTF8? raw with
          | some s => pure s
          | none => throw (IO.userError s!"{name}: invalid UTF-8 in interval-manifest.json")
        IO.ofExcept (parseStrict txt)
      let expRows ← runParallel 4 parseManTasks
      let mut workBatch : Array (Nat × Json × Array Json × ByteArray) := #[]
      for expRow in expRows do
        let outside ← IO.ofExcept (validateExclusionRows expRow)
        let chk ← IO.ofExcept (reqStr expRow "checker" name)
        if chk == "failed" then
          if !outside.isEmpty then throw (IO.userError s!"{name}: unchecked input has exclusions")
          continue
        if chk != "succeeded" then throw (IO.userError s!"{name}: invalid checker status '{chk}'")
        let num := succeededCount
        succeededCount := succeededCount + 1
        let some obsRaw ← obsCur.nextRaw? | throw (IO.userError s!"{name}: observations ended early at {num}")
        let repFileName := s!"source-analysis-{num}.report.json"
        seenRepFiles := seenRepFiles.insert repFileName
        workBatch := workBatch.push (num, expRow, outside, obsRaw)
      let verifyTasks : Array (IO (Nat × ComparisonEvidence)) := workBatch.map fun (num, expRow, outside, obsRaw) => do
        let obsTxt ← match String.fromUTF8? obsRaw with
          | some s => pure s
          | none => throw (IO.userError s!"{name}: invalid UTF-8 in interval-observations.json")
        let obsRow ← IO.ofExcept (parseStrict obsTxt)
        let expInp ← IO.ofExcept (reqStr expRow "input" name)
        if (obsRow.getObjValAs? String "name").toOption != some expInp then
          throw (IO.userError s!"{name}: observation order differs at {expInp}")
        let stem := s!"source-analysis-{num}"
        let repPath := logDir / s!"{stem}.report.json"
        let rep ←
          if !outside.isEmpty then
            let r ← readFileStrict repPath
            if (r.getObjValAs? String "kind").toOption != some "source-analysis-with-exclusions" then
              throw (IO.userError s!"{name}: expected source-analysis-with-exclusions")
            let nDefs := (← IO.ofExcept (reqArr expRow "definitions" name)).size
            if nDefs < outside.size then
              throw (IO.userError s!"{name}: more exclusions ({outside.size}) than definitions ({nDefs}) at {expInp}")
            let expChildren : Array String := (Array.range (nDefs - outside.size)).map fun i => s!"{stem}-definition-{i}.report.json"
            let actChildren ← IO.ofExcept ((← IO.ofExcept (reqArr r "definitionReports" name)).mapM (·.getStr?))
            if actChildren != expChildren then
              throw (IO.userError s!"{name}: source definition reports differ")
            for ch in expChildren do
              let _ ← readIntervalReport (logDir / ch)
            pure r
          else
            readIntervalReport repPath
        let cmpN ← reqCount rep "comparedCount"
        let some repInp0 := (← IO.ofExcept (reqArr rep "inputs" name))[0]?
          | throw (IO.userError s!"{name}: source report has no input at {expInp}")
        let rCounts ← IO.ofExcept (reqField expRow "counts" name)
        let analyzed ← reqCount rCounts "analyzedBodies"
        let excluded ← reqCount rCounts "excludedBodies"
        -- Compare as signed integers; reject instead of letting `Nat` subtraction saturate at 0.
        if excluded > analyzed then
          throw (IO.userError s!"{name}: excludedBodies {excluded} > analyzedBodies {analyzed} at {expInp}")
        let expCmp := analyzed - excluded
        if (rep.getObjValAs? Bool "matched").toOption != some true ||
           (repInp0.getObjValAs? String "name").toOption != some expInp ||
           canonical (← IO.ofExcept (reqField repInp0 "manifest" name)) != canonical (← IO.ofExcept (reqField expRow "manifest" name)) ||
           cmpN != expCmp then
          throw (IO.userError s!"{name}: source report/manifest differs at {expInp}")
        let ev ← IO.ofExcept (computeComparisonEvidence expRow rep obsRow)
        return (cmpN, ev)
      let batchRes ← runParallel 4 verifyTasks
      for (cmpN, ev) in batchRes do
        repCmpSum := repCmpSum + cmpN
        tot := {
          nonBottomInformativeBodies := tot.nonBottomInformativeBodies + ev.nonBottomInformativeBodies
          informativeBottomBodies := tot.informativeBottomBodies + ev.informativeBottomBodies
          nonTopIndependentInputs := tot.nonTopIndependentInputs + ev.nonTopIndependentInputs
          userWarnings := tot.userWarnings + ev.userWarnings
          bodyReturns := tot.bodyReturns.add ev.bodyReturns
          independentReturns := tot.independentReturns.add ev.independentReturns
        }
    if expInputs != succeededCount || seenRepFiles.size != repFileSet.size ||
       !repFileSet.toList.all (seenRepFiles.contains ·) then
      throw (IO.userError s!"{name}: source input count differs ({expInputs} != {succeededCount}) or report filename mismatch")
    let srcCmp ← reqCount src "comparedBodies"
    if repCmpSum != srcCmp then
      throw (IO.userError s!"{name}: source report comparedCount sum {repCmpSum} != {srcCmp}")
    if (← obsCur.nextJson?).isSome then
      throw (IO.userError s!"{name}: extra source observation")
    evidences := evidences.push tot
  requireSourceEvidence sources evidences
  -- 4c. VM summaries
  let arith ← readFileStrict (comparison / "vm" / "vm-summary.json")
  let ranged ← readFileStrict (comparison / "vm" / "range" / "range-vm-summary.json")
  let shifts ← readFileStrict (comparison / "vm" / "shifts" / "shift-vm-summary.json")
  let aCmp ← reqCount arith "compared"
  let aRuns := (← IO.ofExcept (reqArr arith "runs" "vm-summary")).size
  let rCmp ← reqCount ranged "compared"
  let rRuns := (← IO.ofExcept (reqArr ranged "runs" "range-vm-summary")).size
  if aCmp == 0 || aCmp != aRuns || rCmp == 0 || rCmp != rRuns then
    throw (IO.userError "empty VM comparison")
  if (arith.getObjValAs? Nat "excluded").toOption != some 0 ||
     (ranged.getObjValAs? Nat "evaluationExcluded").toOption != some 0 then
    throw (IO.userError "VM evaluation exclusion non-zero")
  let sCmp ← reqCount shifts "compared"
  let sInd ← reqCount shifts "independentOnly"
  let sVmRuns ← reqCount shifts "vmRuns"
  let sRuns := (← IO.ofExcept (reqArr shifts "runs" "shift-vm-summary")).size
  if sCmp == 0 || sInd == 0 || sCmp + sInd != sVmRuns || sVmRuns != sRuns then
    throw (IO.userError "shift comparison counts differ")
  let sExclObj ← IO.ofExcept ((← IO.ofExcept (reqField shifts "evaluationExcluded" "shifts")).getObj?)
  let mut sExclSum : Nat := 0
  for (k, v) in sExclObj.toArray do
    let n ← match v.getNat? with
      | .ok n => pure n
      | .error _ => throw (IO.userError s!"shift evaluationExcluded '{k}' is not a natural number")
    sExclSum := sExclSum + n
  if sExclSum != sInd then
    throw (IO.userError "shift independent-only counts differ")
  -- 4d. Log (`batch3/g2`) direct call & 6-tool report hash check
  let logCorpus ← readFileStrict (desugarDir / "batch3" / "g2" / "corpus.json")
  let logInps ← IO.ofExcept (reqArr logCorpus "inputs" "g2/corpus.json")
  let some logInp := logInps.find? (fun i => (i.getObjValAs? String "name").toOption == some "log-standard")
    | throw (IO.userError "log-standard input missing from batch3/g2/corpus.json")
  if !hasLogFormatRecordCall logInp then
    throw (IO.userError "Log.formatRecord direct call missing")
  let logRep ← readFileStrict (desugarDir / "batch3" / "g2-exchange-results.json")
  if (logRep.getObjVal? "inputs").toOption != some (toJson #["log-standard"]) then
    throw (IO.userError "Log six-entry report inputs differ")
  let resObj ← IO.ofExcept ((← IO.ofExcept (reqField logRep "results" "g2-exchange-results")).getObj?)
  let resTools := (resObj.toArray.map Prod.fst).qsort (· < ·)
  if resTools != sixToolNames.toArray then
    throw (IO.userError "Log six-entry report tools differ")
  let filesField ← IO.ofExcept (reqField logRep "files" "g2-exchange-results")
  let filesObj ← IO.ofExcept filesField.getObj?
  for (fn, shaJ) in filesObj.toArray do
    let expSha ← IO.ofExcept shaJ.getStr?
    let (_, actSha) ← hashFile (desugarDir / "batch3" / "g2" / s!"{fn}.json")
    if actSha != expSha then
      throw (IO.userError s!"Log input hash differs for {fn}.json")
  -- 4e. Downstream range counts
  let rangeFields ← verifyRangeCounts roots desugarDir
  return Json.mkObj (rangeFields ++ [
    ("profiles", Json.arr profRows),
    ("sourceDirectories", toJson sourceDirNames.toArray),
    ("realSources", Json.arr sources),
    ("sourceEvidence", Json.arr (evidences.map ComparisonEvidence.toJson)),
    ("vm", Json.mkObj [
      ("arithmetic", Lean.toJson aCmp),
      ("range", Lean.toJson rCmp),
      ("rangeSelectedOut", (ranged.getObjVal? "selectedOut").toOption.getD (Json.arr #[])),
      ("shifts", Lean.toJson sCmp),
      ("shiftsIndependentOnly", Lean.toJson sInd),
      ("shiftsExcluded", (shifts.getObjVal? "evaluationExcluded").toOption.getD Json.null)
    ]),
    ("log", Json.mkObj [
      ("input", Json.str "log-standard"),
      ("entries", toJson sixToolNames.toArray),
      ("inputHashes", filesField)
    ])
  ])

-- ============================================================================
-- 5. Main entry point (`formalSuite interval-manifest`)
-- ============================================================================

def runIntervalManifest (roots : RepoRoots) (coverageDir desugarDir intervalDir : System.FilePath)
    (intervalDiffExe? : Option System.FilePath := none)
    (outDir? : Option System.FilePath := none)
    (verifyInputManifest : Bool := true) : IO UInt32 := do
  let exe ← IO.FS.realPath (intervalDiffExe?.getD (roots.formal / ".lake" / "build" / "bin" / "intervalDiff"))
  let writeBase := outDir?.getD intervalDir
  IO.FS.createDirAll writeBase
  if verifyInputManifest then
    let _ ← verifyIntervalInputs coverageDir desugarDir intervalDir
  let mut realSources : Array Json := #[]
  for idx in [:sourceDirNames.length] do
    let name := sourceDirNames[idx]!
    let srcOut := writeBase / "manifests" / toString idx
    let res ← checkSourceManifest (intervalDir / name) srcOut exe
    match res with
    | .obj kvs => realSources := realSources.push (Json.mkObj (("directory", Json.str name) :: kvs.toArray.toList))
    | _ => throw (IO.userError s!"unexpected checkSourceManifest result for {name}")
  let ind ← checkIndependentManifest (intervalDir / "comparison")
  let manCmp := Json.mkObj [
    ("realSources", Json.arr realSources),
    ("independent", Json.arr ind)
  ]
  IO.FS.writeFile (writeBase / "manifest-comparison.json") (manCmp.compress ++ "\n")
  let cnts ← verifyCounts roots desugarDir intervalDir
  let manDoc := Json.mkObj [
    ("kind", Json.str "formal-interval-run"),
    ("version", Lean.toJson (1 : Nat)),
    ("counts", cnts)
  ]
  IO.FS.writeFile (writeBase / "manifest.json") (manDoc.compress ++ "\n")
  IO.println "interval manifest: all inputs, reports, hashes and counts agree"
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

/-- `interval-manifest` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot := (cliGetOpt args "--formal-root").map System.FilePath.mk |>.getD roots.formal
  let pRoot := (cliGetOpt args "--processor-root").map System.FilePath.mk |>.getD roots.processor
  let adjRoots := { roots with formal := fRoot, processor := pRoot }
  let cov ← cliReqPathOpt args "--coverage-dir"
  let des ← cliReqPathOpt args "--desugar-dir"
  let intD ← cliReqPathOpt args "--interval-dir"
  let exe? := (cliGetOpt args "--executable").map System.FilePath.mk
  let out? := (cliGetOpt args "--output").map System.FilePath.mk
  runIntervalManifest adjRoots cov des intD exe? out? (!cliHasFlag args "--no-verify-inputs")

end FormalSuite.Interval.Manifest
