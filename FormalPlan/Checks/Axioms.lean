/-
Axiom audit (`check-axioms`), split out of `FormalPlan/Checks.lean` so the
axiom-audit stage keys depend only on this module's closure.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec

namespace FormalPlan.Checks
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

private def allowedAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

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

/-- `check-axioms` command entry point (argument interpretation, output
    JSON, and exit-code decision live here so the stage key captures them). -/
def cliMainCheckAxioms (args : List String) : IO UInt32 := do
  let localAudit := cliHasFlag args "--local-audit"
  let outPath ← cliOptAbsOpt args "--output"
  if let some logFile ← cliOptAbsOpt args "--file" then
    let txt ← IO.FS.readFile logFile
    let audit := auditAxiomLog txt localAudit
    if let some out := outPath then writePretty out (toJson audit)
    if !audit.passed then
      (← IO.getStderr).putStrLn s!"axiom audit failed: {audit.errors.toList}"
      return 1
    IO.println s!"axiom audit passed: {audit.reports} reports"
    return 0
  else if let some leanFile := cliGetOpt args "--run-audit" then
    let roots ← resolveRoots
    let logOut ← cliOptAbsOpt args "--log-out"
    runAndAuditAxioms roots leanFile localAudit outPath logOut
  else
    throw (IO.userError "check-axioms requires --file <log> or --run-audit <leanFile>")

end FormalPlan.Checks
