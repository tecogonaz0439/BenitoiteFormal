/-
Repository input integrity checks (`evidence`, `shared` — matching `tamura/scripts/check/check_repository_inputs.py`),
Lean axiom audit checker (matching `scripts/check/formal_axioms.awk`),
and surface expectation draft generation.
-/
import Lean.Data.Json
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
      out := out.push (repo, rel)
    let app ← IO.ofExcept (reqField row "approval" "expectation")
    let dec ← IO.ofExcept (reqField app "decision" "approval")
    let dRepo ← IO.ofExcept (reqStr dec "repo" "decision")
    let dRel ← IO.ofExcept (reqStr dec "path" "decision")
    out := out.push (dRepo, dRel)
  return out

/--
Verify SHA-256 & byte-length pins and approval decision documents in
`scripts/check/fixtures/formal-surface-expectations.json`.
Strictly requires `repo` ("formal" | "processor") on every reference, with NO heuristic path guessing.
-/
def checkEvidence (roots : RepoRoots) : IO UInt32 := do
  let source := roots.formal / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  let j ← readFileStrict source
  let rows ← IO.ofExcept j.getArr?
  let mut count : Nat := 0
  let mut decisionCount : Nat := 0
  let mut failures : Nat := 0
  let mut seenDecisions : Std.HashSet (String × String) := {}
  for row in rows do
    let evs ← IO.ofExcept (reqArr row "evidence" "expectation")
    for ref in evs do
      let repo ← IO.ofExcept (reqStr ref "repo" "evidence")
      let rel ← IO.ofExcept (reqStr ref "path" "evidence")
      let expBytes ← IO.ofExcept (reqNat ref "bytes" "evidence")
      let expSha ← IO.ofExcept (reqStr ref "sha256" "evidence")
      count := count + 1
      try
        let base ← IO.ofExcept (roots.forRole repo)
        let full ← resolveSafeFile base rel
        let (sz, sha) ← hashFile full
        if sz != expBytes || sha != expSha then
          (← IO.getStderr).putStrLn s!"{repo}:{rel}: expected {expBytes} bytes, SHA-256 {expSha}; actual {sz} bytes, SHA-256 {sha}"
          failures := failures + 1
      catch e =>
        (← IO.getStderr).putStrLn s!"{repo}:{rel}: {e}"
        failures := failures + 1
    let app ← IO.ofExcept (reqField row "approval" "expectation")
    let dec ← IO.ofExcept (reqField app "decision" "approval")
    let dRepo ← IO.ofExcept (reqStr dec "repo" "decision")
    let dRel ← IO.ofExcept (reqStr dec "path" "decision")
    if !seenDecisions.contains (dRepo, dRel) then
      seenDecisions := seenDecisions.insert (dRepo, dRel)
      decisionCount := decisionCount + 1
      try
        let base ← IO.ofExcept (roots.forRole dRepo)
        let _ ← resolveSafeFile base dRel
      catch e =>
        (← IO.getStderr).putStrLn s!"approval decision {dRepo}:{dRel}: {e}"
        failures := failures + 1
  if count == 0 then
    throw (IO.userError "no surface expectation evidence")
  IO.println s!"surface expectation evidence: {count} references checked, {decisionCount} approval decisions checked, {failures} mismatched"
  return if failures == 0 then 0 else 1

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
Audit Lean `#print axioms` + `Benitoite axiom scan:` output (replaces `formal_axioms.awk`).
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
    if hasSubstr line "declaration uses 'sorry'" then
      sorryFound := true
      errors := errors.push "output contains declaration uses 'sorry'"
    if line.startsWith "Benitoite axiom scan:" then
      if scanCount.isSome then
        errors := errors.push "duplicate Benitoite axiom scan summary"
      else
        let afterPrefix := (line.drop "Benitoite axiom scan:".length).trimAscii.toString
        match afterPrefix.splitOn " constants; axioms: [" with
        | [countStr, rest] =>
          match countStr.trimAscii.toString.toNat? with
          | none => errors := errors.push s!"malformed scan constant count: {countStr}"
          | some 0 => errors := errors.push "Benitoite axiom scan reported 0 constants"
          | some n =>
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
