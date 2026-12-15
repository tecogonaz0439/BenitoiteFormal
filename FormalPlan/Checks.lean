/-
Repository input integrity checks (`evidence`, `shared`),
Lean axiom audit checker,
and surface expectation draft generation.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Process

namespace FormalPlan.Checks
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

private def allowedAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- References under `processor:docs/` (case-insensitive for APFS safety) are forbidden
    for expectation evidence and approval decisions. -/
def isForbiddenProcessorDocs (repo rel : String) : Bool :=
  let lo := rel.toLower
  repo == "processor" && (lo == "docs" || lo.startsWith "docs/")

/-- Collect all `(repoRole, relPath)` evidence and approval decision references
    declared in `formal-surface-expectations.json`. -/
def listEvidenceRefs (roots : RepoRoots) : IO (Array (String × String)) := do
  let source := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let j ← readFileStrict source
  let rows ← IO.ofExcept j.getArr?
  let mut out : Array (String × String) := #[]
  for row in rows do
    let evs ← IO.ofExcept (reqArr row "evidence" "expectation")
    for ref in evs do
      let repo ← IO.ofExcept (reqStr ref "repo" "evidence")
      let rel ← IO.ofExcept (reqStr ref "path" "evidence")
      if isForbiddenProcessorDocs repo rel then
        throw (IO.userError s!"forbidden processor docs reference in evidence: {repo}:{rel}")
      out := out.push (repo, rel)
    let app ← IO.ofExcept (reqField row "approval" "expectation")
    let dec ← IO.ofExcept (reqField app "decision" "approval")
    let dRepo ← IO.ofExcept (reqStr dec "repo" "decision")
    let dRel ← IO.ofExcept (reqStr dec "path" "decision")
    if isForbiddenProcessorDocs dRepo dRel then
      throw (IO.userError s!"forbidden processor docs reference in approval decision: {dRepo}:{dRel}")
    out := out.push (dRepo, dRel)
  return out

/-- Snapshot the directory state (`isDir`, `hasMainBnt`, sorted entry names) of every
    `noMainFile` row in `formal-surface-expectations.json` so `check-evidence` task keys
    reflect additions or removals of `main.bnt` inside those processor directories. -/
def snapshotNoMainFileDirs (roots : RepoRoots) : IO Json := do
  let source := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let j ← readFileStrict source
  let rows ← IO.ofExcept j.getArr?
  let mut entries : Array (String × Json) := #[]
  let mut seen : Std.HashSet String := {}
  for row in rows do
    if (row.getObjValAs? String "reason").toOption == some "noMainFile" then
      let key ← IO.ofExcept (reqField row "key" "expectation")
      let input ← IO.ofExcept (reqStr key "input" "expectation.key")
      if !seen.contains input then
        seen := seen.insert input
        let dirRel := s!"crates/benitoite-cli/{input}"
        let _ ← IO.ofExcept (checkRelative dirRel)
        let dirPath := roots.processor / dirRel
        let isDir ← dirPath.isDir
        let hasMain ← (dirPath / "main.bnt").pathExists
        let names : Array String ← if isDir then do
          let ds ← dirPath.readDir
          pure ((ds.map (·.fileName)).qsort (· < ·))
        else pure #[]
        entries := entries.push (input, Json.mkObj [
          ("isDir", Json.bool isDir),
          ("hasMainBnt", Json.bool hasMain),
          ("entries", toJson names)
        ])
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  return Json.mkObj sorted.toList

private def parseStringArray (j : Json) (ctx : String) : Except String (Array String) := do
  let arr ← j.getArr?
  let mut out : Array String := #[]
  for item in arr do
    match item.getStr? with
    | .ok s => out := out.push s
    | .error e => throw s!"{ctx}: expected string array element: {e}"
  return out

private def loadFragmentRejectionsMap (path : System.FilePath) : IO (Std.HashMap String Json) := do
  let doc ← readFileStrict path
  let arr ← IO.ofExcept doc.getArr?
  let mut m : Std.HashMap String Json := {}
  for item in arr do
    let inp ← IO.ofExcept (reqStr item "input" "fragment-rejection")
    if m.contains inp then
      throw (IO.userError s!"duplicate fragment rejection input: {inp}")
    m := m.insert inp item
  return m

private def loadFragmentOrderMap (path : System.FilePath) : IO (Std.HashMap String Json) := do
  let doc ← readFileStrict path
  let arr ← IO.ofExcept doc.getArr?
  let mut m : Std.HashMap String Json := {}
  for item in arr do
    let inp ← IO.ofExcept (reqStr item "input" "fragment-order")
    if m.contains inp then
      throw (IO.userError s!"duplicate fragment order approval input: {inp}")
    m := m.insert inp item
  return m

private def loadRoutingManifestMap (path : System.FilePath) : IO (Std.HashMap (String × String) (Array String)) := do
  let doc ← readFileStrict path
  let arr ← IO.ofExcept doc.getArr?
  let mut m : Std.HashMap (String × String) (Array String) := {}
  for item in arr do
    let grp ← IO.ofExcept (reqStr item "group" "routing-manifest")
    let nm ← IO.ofExcept (reqStr item "name" "routing-manifest")
    let exclJson ← IO.ofExcept (reqField item "excluded" "routing-manifest")
    let excl ← IO.ofExcept (parseStringArray exclJson "routing-manifest.excluded")
    m := m.insert (grp, nm) excl
  return m

private def loadExchangeOutsideMap (path : System.FilePath) : IO (Std.HashMap (String × String) (Array String)) := do
  let doc ← readFileStrict path
  let progs ← IO.ofExcept (reqArr doc "programs" "exchange-manifest")
  let byGroupObj := match doc.getObjVal? "p1OutsideByGroup" with
    | .ok v => v
    | .error _ => Json.mkObj []
  let mut m : Std.HashMap (String × String) (Array String) := {}
  for p in progs do
    let grp ← IO.ofExcept (reqStr p "group" "exchange-manifest.program")
    let nm ← IO.ofExcept (reqStr p "name" "exchange-manifest.program")
    let names ← match p.getObjVal? "p1Outside" with
      | .ok v => IO.ofExcept (parseStringArray v "program.p1Outside")
      | .error _ =>
        match byGroupObj.getObjVal? grp with
        | .ok v => IO.ofExcept (parseStringArray v "p1OutsideByGroup")
        | .error _ => pure #[]
    m := m.insert (grp, nm) names
  return m

private def loadCatalogOutsideSet (path : System.FilePath) : IO (Std.HashSet String) := do
  let doc ← readFileStrict path
  let outsideArr ← IO.ofExcept (reqField doc "outside" "catalog")
  let outsideNames ← IO.ofExcept (parseStringArray outsideArr "catalog.outside")
  let mut s : Std.HashSet String := {}
  for nm in outsideNames do
    s := s.insert nm
  let defs ← IO.ofExcept (reqArr doc "definitions" "catalog")
  for d in defs do
    let scopeJson ← IO.ofExcept (reqField d "scope" "catalog.definition")
    let scopeObj ← IO.ofExcept scopeJson.getObj?
    if (scopeObj.get? "outOfScope").isSome then
      let k ← IO.ofExcept (reqStr d "key" "catalog.definition")
      s := s.insert k
  return s

private def checkDiagJsonEvidence (full : System.FilePath) (rustStatus : String)
    (rustCode rustLoc : Json) : IO Unit := do
  if rustStatus != "rejected" then
    throw (IO.userError s!".diag.json evidence requires rust.status='rejected', got '{rustStatus}'")
  let raw ← IO.FS.readFile full
  let mut firstError? : Option Json := none
  for rawLine in raw.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let d ← match parseStrict line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"invalid NDJSON line: {e}")
    let sev ← IO.ofExcept (reqStr d "severity" "diagnostic")
    if sev == "error" && firstError?.isNone then
      firstError? := some d
  let some first := firstError?
    | throw (IO.userError "contains no error diagnostics (input appears accepted)")
  let code ← IO.ofExcept (reqStr first "code" "diagnostic")
  if Json.str code != rustCode then
    throw (IO.userError s!"diagnostic code mismatch: file has '{code}', expectation has {canonical rustCode}")
  let prim ← IO.ofExcept (reqField first "primary" "diagnostic")
  let actualLoc : Json ←
    if prim == Json.null then
      pure Json.null
    else do
      let file ← IO.ofExcept (reqStr prim "file" "diagnostic.primary")
      let stObj ← IO.ofExcept (reqField prim "start" "diagnostic.primary")
      let enObj ← IO.ofExcept (reqField prim "end" "diagnostic.primary")
      let st ← IO.ofExcept (reqNat stObj "offset" "diagnostic.primary.start")
      let en ← IO.ofExcept (reqNat enObj "offset" "diagnostic.primary.end")
      pure (Json.mkObj [
        ("source", Json.str file),
        ("start", toJson st),
        ("end", toJson en),
        ("path", Json.null),
        ("index", Json.null)
      ])
  if canonical actualLoc != canonical rustLoc then
    throw (IO.userError s!"primary location mismatch: file has {canonical actualLoc}, expectation has {canonical rustLoc}")

private def checkModeEvidence (roots : RepoRoots) (full : System.FilePath)
    (rel input reason : String) : IO Unit := do
  let raw ← IO.FS.readFile full
  let mode := raw.trimAscii.toString
  let validModes : List String := ["check", "run", "test", "fmt", "fmt-check"]
  if !validModes.contains mode then
    throw (IO.userError s!"invalid mode '{mode}'")
  -- Verify `.mode` path corresponds to `input` (`<input>.mode` or `<stem>.mode`)
  let expectedNoExt := if input.endsWith ".bnt" then (input.dropEnd 4).toString else input
  let exp1 := s!"crates/benitoite-cli/{input}.mode"
  let exp2 := s!"crates/benitoite-cli/{expectedNoExt}.mode"
  if rel != exp1 && rel != exp2 then
    throw (IO.userError s!"mode file '{rel}' does not correspond to input '{input}'")
  if reason == "noMainFile" then
    if mode != "run" && mode != "test" then
      throw (IO.userError s!"noMainFile expects mode 'run' or 'test', got '{mode}'")
    let dirRel := s!"crates/benitoite-cli/{input}"
    let _ ← IO.ofExcept (checkRelative dirRel)
    let dirPath := roots.processor / dirRel
    if !(← dirPath.isDir) then
      throw (IO.userError s!"noMainFile input directory missing: {dirRel}")
    if (← (dirPath / "main.bnt").pathExists) then
      throw (IO.userError s!"noMainFile directory unexpectedly contains main.bnt: {dirRel}")
  else if reason == "rustDiagnostic" then
    if !(["check", "run", "fmt", "fmt-check"].contains mode) then
      throw (IO.userError s!"rustDiagnostic unexpected mode '{mode}'")
  else
    throw (IO.userError s!"unexpected .mode evidence for reason '{reason}'")

private def checkBntEvidence (full : System.FilePath) (rel : String) (rustLoc : Json) : IO Unit := do
  let bytes ← IO.FS.readBinFile full
  if bytes.isEmpty then
    throw (IO.userError "empty .bnt source file")
  if rustLoc != Json.null then
    let src ← IO.ofExcept (reqStr rustLoc "source" "rust.location")
    let st ← IO.ofExcept (reqNat rustLoc "start" "rust.location")
    let en ← IO.ofExcept (reqNat rustLoc "end" "rust.location")
    if rel != s!"crates/benitoite-cli/{src}" && rel != src then
      throw (IO.userError s!"source path '{rel}' does not match location source '{src}'")
    if st > en || en > bytes.size then
      throw (IO.userError s!"location byte range [{st}, {en}) exceeds source size {bytes.size}")

private def checkBudgetEvidenceDoc (doc : Json) (key : Json) (comparison reason : String)
    (rustObj leanObj : Json) : Except String Unit := do
  let dKey ← reqField doc "key" "budget-evidence"
  if canonical dKey != canonical key then
    throw s!"key mismatch: {canonical dKey} != {canonical key}"
  let dCmp ← reqStr doc "comparison" "budget-evidence"
  let dRsn ← reqStr doc "reason" "budget-evidence"
  let dExit ← reqNat doc "exitCode" "budget-evidence"
  if dCmp != comparison || dRsn != reason || dExit != 1 then
    throw s!"comparison/reason/exitCode mismatch (got {dCmp}/{dRsn}/exit={dExit})"
  let dRust ← reqField doc "rust" "budget-evidence"
  let dLean ← reqField doc "lean" "budget-evidence"
  for fld in ["status", "code", "location"] do
    let a ← reqField dRust fld "budget-evidence.rust"
    let b ← reqField rustObj fld "expectation.rust"
    if canonical a != canonical b then
      throw s!"rust.{fld} mismatch: {canonical a} != {canonical b}"
    let la ← reqField dLean fld "budget-evidence.lean"
    let lb ← reqField leanObj fld "expectation.lean"
    if canonical la != canonical lb then
      throw s!"lean.{fld} mismatch: {canonical la} != {canonical lb}"
  let leanOk ← reqBool dLean "ok" "budget-evidence.lean"
  let cover ← reqField dLean "cover" "budget-evidence.lean"
  let coverRsn ← reqStr cover "reason" "budget-evidence.lean.cover"
  let coverKey ← reqField cover "key" "budget-evidence.lean.cover"
  let coverDef ← reqStr coverKey "definition" "budget-evidence.lean.cover.key"
  let _ ← reqNat coverKey "surfacePreorder" "budget-evidence.lean.cover.key"
  if leanOk != false || coverRsn != "budgetExceeded" || coverDef.isEmpty then
    throw s!"lean cover evidence invalid (ok={leanOk}, cover.reason={coverRsn}, def={coverDef})"
  -- `scopeRuns` is recorded at the top level of the evidence document (approval-time copy of
  -- the analysis runs); the stage output itself is compared by the `budget-whole-inner` stage.
  let sRuns ← reqArr doc "scopeRuns" "budget-evidence"
  if sRuns.isEmpty then
    throw "budget-evidence.scopeRuns must be non-empty"
  let coverRun? := sRuns.find? fun sr =>
    (sr.getObjVal? "key" >>= (·.getObjValAs? String "definition")).toOption == some coverDef
  let some coverRun := coverRun?
    | throw s!"budget-evidence.scopeRuns missing entry for cover definition '{coverDef}'"
  let atStop ← reqField (← reqField coverRun "at" "budget-evidence.scopeRuns") "stopped" "budget-evidence.scopeRuns.at"
  if canonical atStop != canonical (Json.mkObj [("scope", Json.str "whole"), ("resource", Json.str "operations")]) then
    throw s!"budget-evidence.scopeRuns '{coverDef}' did not stop on whole operations: {canonical atStop}"

/--
Verify every evidence reference and approval decision document in an expectations file
using semantic fact checks (NOT byte-size or SHA-256 comparison).
Rejects any reference under `processor:docs/`.
Returns `(checkedRefs, checkedDecisions, errors)`.
-/
def checkEvidenceFile (roots : RepoRoots) (source : System.FilePath) : IO (Nat × Nat × Array String) := do
  let j ← readFileStrict source
  let rows ← IO.ofExcept j.getArr?
  let mut count : Nat := 0
  let mut decisionCount : Nat := 0
  let mut errors : Array String := #[]
  let mut seenDecisions : Std.HashSet (String × String) := {}
  let mut fragMap? : Option (Std.HashMap String Json) := none
  let mut orderMap? : Option (Std.HashMap String Json) := none
  let mut routingMap? : Option (Std.HashMap (String × String) (Array String)) := none
  let mut exchangeMap? : Option (Std.HashMap (String × String) (Array String)) := none
  let mut catalogSet? : Option (Std.HashSet String) := none
  let mut budgetDoc? : Option Json := none

  for row in rows do
    let key ← IO.ofExcept (reqField row "key" "expectation")
    let group ← IO.ofExcept (reqStr key "group" "expectation.key")
    let input ← IO.ofExcept (reqStr key "input" "expectation.key")
    let comparison ← IO.ofExcept (reqStr row "comparison" "expectation")
    let reason ← IO.ofExcept (reqStr row "reason" "expectation")
    let rustObj ← IO.ofExcept (reqField row "rust" "expectation")
    let leanObj ← IO.ofExcept (reqField row "lean" "expectation")
    let rustStatus ← IO.ofExcept (reqStr rustObj "status" "expectation.rust")
    let rustCode ← IO.ofExcept (reqField rustObj "code" "expectation.rust")
    let rustLoc ← IO.ofExcept (reqField rustObj "location" "expectation.rust")
    let leanStatus ← IO.ofExcept (reqStr leanObj "status" "expectation.lean")
    let evs ← IO.ofExcept (reqArr row "evidence" "expectation")
    for ref in evs do
      let repo ← IO.ofExcept (reqStr ref "repo" "evidence")
      let rel ← IO.ofExcept (reqStr ref "path" "evidence")
      count := count + 1
      try
        if isForbiddenProcessorDocs repo rel then
          throw (IO.userError s!"forbidden processor docs reference: {repo}:{rel}")
        let base ← IO.ofExcept (roots.forRole repo)
        let full ← resolveSafeFile base rel
        if repo == "processor" && rel.endsWith ".diag.json" then
          checkDiagJsonEvidence full rustStatus rustCode rustLoc
        else if repo == "processor" && rel.endsWith ".mode" then
          checkModeEvidence roots full rel input reason
        else if repo == "processor" && rel.endsWith ".bnt" then
          checkBntEvidence full rel rustLoc
        else if repo == "formal" && rel == "scripts/check/fixtures/formal-fragment-rejections.json" then
          let fmap ← match fragMap? with
            | some m => pure m
            | none =>
              let m ← loadFragmentRejectionsMap full
              fragMap? := some m
              pure m
          let some entry := fmap[input]?
            | throw (IO.userError s!"input '{input}' missing from formal-fragment-rejections.json")
          let eCode ← IO.ofExcept (reqStr entry "code" "fragment-rejection")
          let eLoc ← IO.ofExcept (reqField entry "location" "fragment-rejection")
          let eRsn ← IO.ofExcept (reqStr entry "reason" "fragment-rejection")
          if rustStatus != "rejected" || Json.str eCode != rustCode || canonical eLoc != canonical rustLoc || eRsn.isEmpty then
            throw (IO.userError s!"fragment rejection mismatch for '{input}'")
        else if repo == "formal" && rel == "scripts/check/fixtures/formal-fragment-order-approval.json" then
          let omap ← match orderMap? with
            | some m => pure m
            | none =>
              let m ← loadFragmentOrderMap full
              orderMap? := some m
              pure m
          let some entry := omap[input]?
            | throw (IO.userError s!"input '{input}' missing from formal-fragment-order-approval.json")
          let firstCode ← IO.ofExcept (reqStr entry "firstCode" "fragment-order")
          let codes ← IO.ofExcept (parseStringArray (← IO.ofExcept (reqField entry "codes" "fragment-order")) "fragment-order.codes")
          let eRsn ← IO.ofExcept (reqStr entry "reason" "fragment-order")
          let appDate ← IO.ofExcept (reqStr entry "approvalDate" "fragment-order")
          if rustStatus != "rejected" || codes.isEmpty || codes[0]! != firstCode || Json.str firstCode != rustCode || eRsn.isEmpty || appDate.isEmpty then
            throw (IO.userError s!"fragment order approval mismatch for '{input}'")
          -- Cross-check EVERY code in `codes` against processor `routing-manifest.json`'s `excluded` sequence
          let rmap ← match routingMap? with
            | some m => pure m
            | none =>
              let rmFull ← resolveSafeFile roots.processor "crates/benitoite-cli/tests/desugar_export/routing-manifest.json"
              let m ← loadRoutingManifestMap rmFull
              routingMap? := some m
              pure m
          let some excl := rmap[(group, input)]?
            | throw (IO.userError s!"fragment order approval ({group}, {input}) missing from routing-manifest.json")
          let exclTags := excl.map fun s => (s.splitOn ":").headD ""
          let wantTags := codes.map fun c => s!"Some({c})"
          if exclTags != wantTags then
            throw (IO.userError s!"fragment order approval codes {wantTags.toList} differ from routing-manifest excluded {exclTags.toList} for '{input}'")
        else if repo == "formal" && rel == "scripts/check/fixtures/formal-budget-rejection-evidence.json" then
          let bdoc ← match budgetDoc? with
            | some d => pure d
            | none =>
              let d ← readFileStrict full
              budgetDoc? := some d
              pure d
          IO.ofExcept (checkBudgetEvidenceDoc bdoc key comparison reason rustObj leanObj)
        else if repo == "processor" && rel == "crates/benitoite-cli/tests/desugar_export/routing-manifest.json" then
          let rmap ← match routingMap? with
            | some m => pure m
            | none =>
              let m ← loadRoutingManifestMap full
              routingMap? := some m
              pure m
          let some excl := rmap[(group, input)]?
            | throw (IO.userError s!"({group}, {input}) missing from routing-manifest.json")
          if reason == "noMainFile" then
            if excl.size != 1 || !excl[0]!.startsWith "entry: NoMainFile " || !hasSubstr excl[0]! input then
              throw (IO.userError s!"routing-manifest excluded for ({group}, {input}) is not NoMainFile referencing '{input}'")
          else if reason == "rustDiagnostic" then
            let codeStr ← IO.ofExcept rustCode.getStr?
            let headTag := match excl[0]? with
              | some s => (s.splitOn ":").headD ""
              | none => ""
            if headTag != s!"Some({codeStr})" then
              throw (IO.userError s!"routing-manifest first diagnostic '{headTag}' != Some({codeStr})")
          else
            throw (IO.userError s!"unexpected routing-manifest evidence for reason '{reason}'")
        else if repo == "formal" && rel == "exchange/desugar_export/exchange-manifest.json" then
          let emap ← match exchangeMap? with
            | some m => pure m
            | none =>
              let m ← loadExchangeOutsideMap full
              exchangeMap? := some m
              pure m
          let names := emap.getD (group, input) #[]
          if comparison != "notComparable" || reason != "outOfScope" || rustStatus != "accepted" || leanStatus != "outOfScope" || names.isEmpty then
            throw (IO.userError s!"({group}, {input}) is not declared as P1 outOfScope in exchange-manifest.json")
        else if repo == "formal" && rel == "Benitoite/Exchange/standard/catalog.json" then
          let cset ← match catalogSet? with
            | some s => pure s
            | none =>
              let s ← loadCatalogOutsideSet full
              catalogSet? := some s
              pure s
          let emap ← match exchangeMap? with
            | some m => pure m
            | none =>
              let exPath ← resolveSafeFile roots.formal "exchange/desugar_export/exchange-manifest.json"
              let m ← loadExchangeOutsideMap exPath
              exchangeMap? := some m
              pure m
          let names := emap.getD (group, input) #[]
          if comparison != "notComparable" || reason != "outOfScope" || names.isEmpty then
            throw (IO.userError s!"({group}, {input}) has no P1 outside names for catalog check")
          for nm in names do
            if !cset.contains nm then
              throw (IO.userError s!"outside name '{nm}' for ({group}, {input}) not in catalog outside set")
        else
          throw (IO.userError s!"unsupported evidence kind: {repo}:{rel}")
      catch e =>
        errors := errors.push s!"{repo}:{rel} ({group}/{input}): {e}"
    let app ← IO.ofExcept (reqField row "approval" "expectation")
    let dec ← IO.ofExcept (reqField app "decision" "approval")
    let dRepo ← IO.ofExcept (reqStr dec "repo" "decision")
    let dRel ← IO.ofExcept (reqStr dec "path" "decision")
    if !seenDecisions.contains (dRepo, dRel) then
      seenDecisions := seenDecisions.insert (dRepo, dRel)
      decisionCount := decisionCount + 1
      try
        if isForbiddenProcessorDocs dRepo dRel then
          throw (IO.userError s!"forbidden processor docs reference: {dRepo}:{dRel}")
        let base ← IO.ofExcept (roots.forRole dRepo)
        let full ← resolveSafeFile base dRel
        let txt ← IO.FS.readFile full
        if txt.trimAscii.toString.isEmpty then
          throw (IO.userError "approval decision document is empty")
      catch e =>
        errors := errors.push s!"approval decision {dRepo}:{dRel}: {e}"
  if count == 0 then
    throw (IO.userError "no surface expectation evidence")
  return (count, decisionCount, errors)

/--
Verify expectation evidence facts and approval decision documents in
`scripts/check/fixtures/formal-surface-expectations.json`.
Strictly requires `repo` ("formal" | "processor") on every reference, rejects
any reference under `processor:docs/`, and compares semantic facts rather than byte hashes.
-/
def checkEvidence (roots : RepoRoots) : IO UInt32 := do
  let source := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let (count, decisionCount, errors) ← checkEvidenceFile roots source
  for err in errors do
    (← IO.getStderr).putStrLn err
  IO.println s!"surface expectation evidence: {count} references checked, {decisionCount} approval decisions checked, {errors.size} mismatched"
  return if errors.isEmpty then 0 else 1

/--
Verify byte-for-byte identity of shared formal inputs copied into `Benitoite`
(`crates/benitoite-cli/formal-shared/manifest.json`).
Fails loudly (exit 1 / error) if manifest is missing, malformed, or empty.
-/
def checkShared (roots : RepoRoots) : IO UInt32 := do
  let source := roots.processor / "crates" / "benitoite-cli" / "formal-shared" / "manifest.json"
  if !(← source.pathExists) then
    throw (IO.userError s!"missing shared inputs manifest: {source}")
  let j ← readFileStrict source
  let entries ← IO.ofExcept (reqArr j "files" "shared manifest")
  if entries.isEmpty then
    throw (IO.userError "no shared input copies in manifest")
  let mut failures : Nat := 0
  for entry in entries do
    let fRel ← IO.ofExcept (reqStr entry "formal" "shared entry")
    let pRel ← IO.ofExcept (reqStr entry "processor" "shared entry")
    let orig ← resolveSafeFile roots.formal fRel
    let copy ← resolveSafeFile roots.processor pRel
    let (sz1, sha1) ← hashFile orig
    let (sz2, sha2) ← hashFile copy
    if sz1 != sz2 || sha1 != sha2 then
      (← IO.getStderr).putStrLn s!"formal:{fRel} and processor:{pRel}: copies differ"
      failures := failures + 1
  IO.println s!"shared inputs: {entries.size} pairs checked, {failures} mismatched"
  return if failures == 0 then 0 else 1

structure AxiomAuditResult where
  reports : Nat := 0
  scanConstants : Option Nat := none
  seenAxioms : Array String := #[]
  sorryFound : Bool := false
  badAxioms : Array String := #[]
  errors : Array String := #[]
  passed : Bool := true
  deriving BEq, Repr, ToJson, FromJson

private def parseAxiomBracketList (content : String) : Array String × Array String := Id.run do
  let mut seen : Array String := #[]
  let mut bad : Array String := #[]
  let trimmed := content.trimAscii.toString
  if trimmed.isEmpty then return (#[], #[])
  for raw in trimmed.splitOn "," do
    let ax := raw.trimAscii.toString
    if !ax.isEmpty then
      seen := seen.push ax
      if !allowedAxioms.contains ax then
        bad := bad.push ax
  return (seen, bad)

/--
Audit Lean `#print axioms` + `Benitoite axiom scan:` output.
Rejects `declaration uses 'sorry'`, missing/malformed/zero-constant scan summary (unless `localAudit`),
unterminated axiom lists, empty reports, and any axiom outside `{propext, Quot.sound, Classical.choice}`.
-/
def auditAxiomLog (text : String) (localAudit : Bool := false) : AxiomAuditResult := Id.run do
  let mut reports : Nat := 0
  let mut scanCount : Option Nat := none
  let mut seenAxioms : Array String := #[]
  let mut sorryFound : Bool := false
  let mut badAxioms : Array String := #[]
  let mut errors : Array String := #[]
  let mut inBracket := false
  let mut bracketBuf := ""
  for rawLine in text.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if hasSubstr line "declaration uses 'sorry'" || hasSubstr line "declaration uses `sorry`" then
      sorryFound := true
      errors := errors.push "output contains declaration uses 'sorry'"
    if line.startsWith "Benitoite axiom scan:" then
      if scanCount.isSome then
        errors := errors.push "duplicate Benitoite axiom scan summary"
      else
        let afterPrefix := (line.drop "Benitoite axiom scan:".length).trimAscii.toString
        match afterPrefix.splitOn " constants; axioms: [" with
        | [countStr, rest] =>
          let countCanon := countStr.trimAscii.toString
          match countCanon.toNat? with
          | none => errors := errors.push s!"malformed scan constant count: {countStr}"
          | some n =>
            if countCanon != toString n then
              errors := errors.push s!"malformed scan constant count: {countStr}"
            else if n == 0 then
              errors := errors.push "Benitoite axiom scan reported 0 constants"
            else
              scanCount := some n
              if !rest.endsWith "]" then
                errors := errors.push "unterminated axiom list in scan summary"
              else
                let inner := (rest.dropEnd 1).toString
                let (s, b) := parseAxiomBracketList inner
                seenAxioms := seenAxioms ++ s
                badAxioms := badAxioms ++ b
        | _ => errors := errors.push s!"malformed Benitoite axiom scan line: {line}"
    else if inBracket then
      bracketBuf := bracketBuf ++ " " ++ line
      if hasSubstr line "]" then
        inBracket := false
        match bracketBuf.splitOn "]" with
        | inner :: _ =>
          let (s, b) := parseAxiomBracketList inner
          seenAxioms := seenAxioms ++ s
          badAxioms := badAxioms ++ b
        | [] => pure ()
        bracketBuf := ""
    else if hasSubstr line " does not depend on any axioms" then
      reports := reports + 1
    else if hasSubstr line " depends on axioms:" && !hasSubstr line " depends on axioms: [" then
      errors := errors.push s!"missing axiom list for: {line}"
    else if hasSubstr line " depends on axioms: [" then
      reports := reports + 1
      match line.splitOn " depends on axioms: [" with
      | _ :: rest :: _ =>
        if hasSubstr rest "]" then
          match rest.splitOn "]" with
          | inner :: _ =>
            let (s, b) := parseAxiomBracketList inner
            seenAxioms := seenAxioms ++ s
            badAxioms := badAxioms ++ b
          | [] => pure ()
        else
          inBracket := true
          bracketBuf := rest
      | _ => errors := errors.push s!"malformed depends on axioms line: {line}"
  if inBracket then
    errors := errors.push "unterminated axiom dependency list"
  if reports == 0 then
    errors := errors.push "no #print axioms report found"
  if !localAudit && scanCount.isNone then
    errors := errors.push "missing Benitoite axiom scan summary"
  if badAxioms.any (· == "sorryAx") then
    sorryFound := true
  if !badAxioms.isEmpty then
    errors := errors.push s!"disallowed axioms: {String.intercalate ", " badAxioms.toList}"
  let uniqSeen := (seenAxioms.toList.eraseDups.toArray).qsort (· < ·)
  let uniqBad := (badAxioms.toList.eraseDups.toArray).qsort (· < ·)
  return {
    reports := reports
    scanConstants := scanCount
    seenAxioms := uniqSeen
    sorryFound := sorryFound
    badAxioms := uniqBad
    errors := errors
    passed := errors.isEmpty
  }

/-- Run `lake env lean -M 12288 <auditFile>` and audit its axioms directly.
    Always sets `BENITOITE_TYPE_AUDIT_AXIOMS_ONLY=1` and unsets `BENITOITE_MEASURE_FIXTURE`
    so `tests/refinement_type_audit.lean` never writes outside the workspace.
    When `logOutPath?` is provided, writes the raw combined stdout/stderr log for downstream
    stages (`check-axioms`). -/
def runAndAuditAxioms (roots : RepoRoots) (auditFile : String) (localAudit : Bool := false)
    (outPath? : Option System.FilePath := none)
    (logOutPath? : Option System.FilePath := none) : IO UInt32 := do
  let res ← runSimple {
    cmd := "lake"
    args := #["env", "lean", "-M", "12288", auditFile]
    cwd := some roots.formal
    env := #[
      ("BENITOITE_TYPE_AUDIT_AXIOMS_ONLY", some "1"),
      ("BENITOITE_MEASURE_FIXTURE", none)
    ]
  }
  let combined := res.stdout ++ "\n" ++ res.stderr
  if let some logOut := logOutPath? then
    if let some parent := logOut.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile logOut combined
  let audit := auditAxiomLog combined localAudit
  if let some out := outPath? then
    writePretty out (toJson audit)
  if res.exitCode != 0 || !audit.passed then
    (← IO.getStderr).putStrLn s!"axiom audit failed for {auditFile}: exit={res.exitCode}, errors={audit.errors.toList}"
    return 1
  IO.println s!"axiom audit passed ({auditFile}): {audit.reports} reports, scanConstants={audit.scanConstants}"
  return 0

/-- Build pre-approval draft expectations from `formal-fragment-rejections.json` and `formal-surface-expectations.json`. -/
def draftExpectations (roots : RepoRoots) (outputPath : System.FilePath) : IO UInt32 := do
  let fragPath := roots.formal / "scripts" / "check" / "fixtures" / "formal-fragment-rejections.json"
  let expPath := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let frags ← IO.ofExcept (← readFileStrict fragPath).getArr?
  let exps ← IO.ofExcept (← readFileStrict expPath).getArr?
  let draft := Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("fragmentRejections", Json.arr frags),
    ("approvedExpectations", Json.arr exps),
    ("unexplained", Json.arr #[])
  ]
  writePretty outputPath draft
  IO.println s!"wrote draft expectations ({frags.size} fragments, {exps.size} approved) to {outputPath}"
  return 0

end FormalPlan.Checks
