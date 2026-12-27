/-
Shared formal-surface expectations validation, row-level approval comparison (`verifyComparisonRows`),
approved budget timeout rules (`isApprovedBudgetTimeout`), batch-row structural
validation (`validateBatchField`), Rust rejection validation (`validateRustRejection`), and exchange-document
input alignment (`validateExchangeTriple`, `validateCorpusBodyLimits`, `validateCorpusConstants`).
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs

namespace FormalSuite.Exchange.Expectations
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs

def maxProofSteps : Nat := 18446744073709551615

def allowedRepoRoles : Array String := #["formal", "processor"]

private def isSafeRelativePath (s : String) : Bool :=
  (checkRelative s).isOk

private def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def isHexLowerChar (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f')

/-- Validate an ISO 8601 calendar date (`YYYY-MM-DD`, matching `datetime.date.fromisoformat`). -/
def validateIsoDate (s : String) : Except String Unit := do
  let cs := s.toList
  if cs.length != 10 then
    throw s!"invalid ISO date (expected YYYY-MM-DD): {s}"
  if cs[4]! != '-' || cs[7]! != '-' then
    throw s!"invalid ISO date separators: {s}"
  let yStr := String.ofList (cs.take 4)
  let mStr := String.ofList ((cs.drop 5).take 2)
  let dStr := String.ofList (cs.drop 8)
  if !(yStr.toList.all isAsciiDigit && mStr.toList.all isAsciiDigit && dStr.toList.all isAsciiDigit) then
    throw s!"invalid ISO date digits: {s}"
  let y := yStr.toNat!
  let m := mStr.toNat!
  let d := dStr.toNat!
  if y < 1 || m < 1 || m > 12 then
    throw s!"invalid ISO date year/month: {s}"
  let leap := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
  let maxDay := match m with
    | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
    | 4 | 6 | 9 | 11 => 30
    | 2 => if leap then 29 else 28
    | _ => 0
  if d < 1 || d > maxDay then
    throw s!"invalid ISO date day: {s}"

def allowedExpectedComparisons : Array String :=
  #["knownNarrower", "notComparable", "expectedRejection", "excluded"]

def allowedComparisons : Array String :=
  #["matched", "mismatched", "notReached", "knownNarrower", "notComparable", "expectedRejection", "excluded"]

def allowedStatuses : Array String :=
  #["accepted", "rejected", "unknown", "preparationFailed", "outOfScope", "notRun"]

private def hasExactKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kvs => kvs.size == keys.length && keys.all (fun k => (kvs.get? k).isSome)
  | _ => false

def isNonEmptyStr : Json → Bool
  | .str s => !s.isEmpty
  | _ => false

def isNullOrNonEmptyStr : Json → Bool
  | .null => true
  | .str s => !s.isEmpty
  | _ => false

def validateLocation (j : Json) : Except String Unit := do
  match j with
  | .null => pure ()
  | .obj _ =>
    if !hasExactKeys j ["source", "start", "end", "path", "index"] then
      throw s!"invalid location keys: {canonical j}"
    match ← reqField j "source" "location" with
    | .null => pure ()
    | .str s =>
      if !isSafeRelativePath s then
        throw s!"invalid location source: {s}"
    | other => throw s!"invalid location source: {canonical other}"
    for f in ["start", "end", "index"] do
      match ← reqField j f "location" with
      | .null => pure ()
      | v => let _ ← v.getNat?; pure ()
    match ← reqField j "path" "location" with
    | .null => pure ()
    | .arr xs =>
      for x in xs do let _ ← x.getNat?; pure ()
    | other => throw s!"invalid location path: {canonical other}"
  | _ => throw s!"invalid location value: {canonical j}"

/-- Validate Rust rejection shape (matching `validateRustRejection`):
    either `(reason == "noMainFile", code == null, location == null)` or
    `(reason == "rustDiagnostic", code =~ /^E[0-9]{4}$/, location null or valid primary span)`. -/
def validateRustRejection (code loc : Json) (reason : String) : Except String Unit := do
  if reason == "noMainFile" then
    if code != Json.null || loc != Json.null then
      throw "unexpected diagnostic for NoMainFile"
    return ()
  if reason != "rustDiagnostic" then
    throw s!"missing or invalid Rust rejection reason: {reason}"
  let codeStr ← match code with
    | .str s => pure s
    | _ => throw "missing or invalid Rust rejection code"
  let cs := codeStr.toList
  if cs.length != 5 || cs[0]! != 'E' || !(cs.drop 1).all isAsciiDigit then
    throw s!"missing or invalid Rust rejection code: {codeStr}"
  validateLocation loc
  if loc != Json.null then
    let srcOk := match loc.getObjVal? "source" with
      | .ok (.str s) => isSafeRelativePath s
      | _ => false
    let start? := (loc.getObjValAs? Nat "start").toOption
    let end? := (loc.getObjValAs? Nat "end").toOption
    let pathNull := (loc.getObjVal? "path").toOption == some Json.null
    let idxNull := (loc.getObjVal? "index").toOption == some Json.null
    match start?, end? with
    | some st, some en =>
      if !(srcOk && st <= en && pathNull && idxNull) then
        throw s!"invalid Rust primary diagnostic location: {canonical loc}"
    | _, _ =>
      throw s!"invalid Rust primary diagnostic location: {canonical loc}"

/-- Exact key canonicalization for `(group, input, kind, name)`. -/
def rowKeyCanon (key : Json) : Except String String := do
  if !hasExactKeys key ["group", "input", "kind", "name"] then
    throw s!"invalid row key fields: {canonical key}"
  let grp ← reqStr key "group" "rowKey"
  let inp ← reqStr key "input" "rowKey"
  let kind ← reqStr key "kind" "rowKey"
  if grp.isEmpty || inp.isEmpty || kind.isEmpty then
    throw s!"empty row key component: {canonical key}"
  let nm ← reqField key "name" "rowKey"
  if !isNullOrNonEmptyStr nm then
    throw s!"invalid row key name: {canonical key}"
  return canonical key

/-- Validate a judgment object (`validateJudgment`). -/
def validateJudgment (j : Json) (expected : Bool) : Except String String := do
  let reqKeys := if expected then ["status", "code", "location"] else ["status", "code", "location", "detail"]
  if !hasExactKeys j reqKeys then
    throw s!"judgment fields differ from {reqKeys}: {canonical j}"
  let st ← reqStr j "status" "judgment"
  if !allowedStatuses.contains st then
    throw s!"unknown judgment status: {st}"
  let code ← reqField j "code" "judgment"
  if !isNullOrNonEmptyStr code then
    throw s!"invalid judgment code: {canonical code}"
  let loc ← reqField j "location" "judgment"
  validateLocation loc
  if !expected then
    let det ← reqField j "detail" "judgment"
    if st != "accepted" && det == Json.null then
      throw s!"non-accepted judgment ({st}) missing detail"
  return st

/-- Validate a batch row (`validateBatchField`). -/
def validateBatchField (batch : Json) : Except String Unit := do
  if batch == Json.null then return ()
  if !hasExactKeys batch ["category", "unconvertiblePrims", "check"] then
    throw s!"invalid batch keys: {canonical batch}"
  let cat ← reqStr batch "category" "batch"
  if cat.isEmpty then throw "empty batch category"
  let prims ← reqArr batch "unconvertiblePrims" "batch"
  for p in prims do
    if !isNonEmptyStr p then throw s!"invalid unconvertiblePrims item: {canonical p}"
  let chk ← reqField batch "check" "batch"
  if chk == Json.null then
    if cat != "unconverted" then
      throw s!"missing batch check for category '{cat}'"
    return ()
  if cat == "unconverted" then
    throw "unconverted row has a batch check"
  if !hasExactKeys chk ["status", "phase", "code", "location", "reason"] then
    throw s!"invalid batch check keys: {canonical chk}"
  let st ← reqStr chk "status" "batch.check"
  if !(["accepted", "rejected", "unknown"].contains st) then
    throw s!"unknown batch check status: {st}"
  let ph ← reqStr chk "phase" "batch.check"
  if ph != "typing" && ph != "requiredCheck" then
    throw s!"unknown batch check phase: {ph}"
  let code ← reqField chk "code" "batch.check"
  if !isNullOrNonEmptyStr code then throw s!"invalid batch check code: {canonical code}"
  let loc ← reqField chk "location" "batch.check"
  validateLocation loc
  let rsn ← reqField chk "reason" "batch.check"
  if st == "accepted" then
    if ph != "requiredCheck" || code != Json.null || loc != Json.null || rsn != Json.null then
      throw s!"invalid successful batch check: {canonical chk}"
  else
    if rsn == Json.null || loc == Json.null then
      throw s!"missing batch check reason or location: {canonical chk}"

/-- Validate one expectation row from `formal-surface-expectations.json` (`validateExpectationRow`). -/
def validateExpectationRow (row : Json) : Except String String := do
  if !hasExactKeys row ["key", "comparison", "rust", "lean", "batch", "reason", "evidence", "approval"] then
    throw s!"expectation row keys differ: {canonical row}"
  let rk ← rowKeyCanon (← reqField row "key" "expectation")
  let cmp ← reqStr row "comparison" "expectation"
  if !allowedExpectedComparisons.contains cmp then
    throw s!"invalid expectation comparison: {cmp}"
  let rsn ← reqStr row "reason" "expectation"
  if rsn.isEmpty then throw "expectation row has empty reason"
  let rustObj ← reqField row "rust" "expectation"
  let leanObj ← reqField row "lean" "expectation"
  let rustSt ← validateJudgment rustObj true
  let leanSt ← validateJudgment leanObj true
  if cmp == "excluded" then
    if !(rustSt == "rejected" && leanSt == "notRun") then
      throw s!"{rk}: invalid exclusion (expected rust=rejected, lean=notRun; got {rustSt}, {leanSt})"
    validateRustRejection (← reqField rustObj "code" "expectation.rust") (← reqField rustObj "location" "expectation.rust") rsn
  validateBatchField (← reqField row "batch" "expectation")
  let evs ← reqArr row "evidence" "expectation"
  if evs.isEmpty then throw "expectation row has empty evidence"
  let mut seenEv : Std.HashSet (String × String) := {}
  for ev in evs do
    if !hasExactKeys ev ["repo", "path", "bytes", "sha256"] then
      throw s!"invalid expectation evidence entry: {canonical ev}"
    let repo ← reqStr ev "repo" "evidence"
    if !allowedRepoRoles.contains repo then
      throw s!"unknown evidence repository role: {repo}"
    let rel ← reqStr ev "path" "evidence"
    if !isSafeRelativePath rel then
      throw s!"invalid evidence path: {rel}"
    let relLo := rel.toLower
    if repo == "processor" && (relLo == "docs" || relLo.startsWith "docs/") then
      throw s!"forbidden processor docs reference in evidence: {repo}:{rel}"
    if seenEv.contains (repo, rel) then
      throw s!"duplicate expectation evidence entry: {repo}:{rel}"
    seenEv := seenEv.insert (repo, rel)
    let _ ← reqNat ev "bytes" "evidence"
    let sha ← reqStr ev "sha256" "evidence"
    if sha.length != 64 || !sha.toList.all isHexLowerChar then
      throw s!"invalid evidence sha256: {sha}"
  let app ← reqField row "approval" "expectation"
  if !hasExactKeys app ["date", "reviewer", "decision"] then
    throw s!"invalid expectation approval entry: {canonical app}"
  let dt ← reqStr app "date" "approval"
  validateIsoDate dt
  let rev ← reqStr app "reviewer" "approval"
  if rev.isEmpty then throw "expectation approval has empty reviewer"
  let dec ← reqField app "decision" "approval"
  if !hasExactKeys dec ["repo", "path"] then
    throw s!"invalid expectation approval decision: {canonical dec}"
  let decRepo ← reqStr dec "repo" "decision"
  if !allowedRepoRoles.contains decRepo then
    throw s!"unknown approval decision repository role: {decRepo}"
  let decRel ← reqStr dec "path" "decision"
  if !isSafeRelativePath decRel then
    throw s!"invalid approval decision path: {decRel}"
  let decRelLo := decRel.toLower
  if decRepo == "processor" && (decRelLo == "docs" || decRelLo.startsWith "docs/") then
    throw s!"forbidden processor docs reference in approval decision: {decRepo}:{decRel}"
  return rk

/-- Verify that every row's `approval.decision` document exists in its declared repository. -/
def verifyExpectationDecisionDocs (roots : RepoRoots) (rows : Array Json) : IO Unit := do
  let mut checked : Std.HashSet (String × String) := {}
  for row in rows do
    let app ← IO.ofExcept (reqField row "approval" "expectation")
    let dec ← IO.ofExcept (reqField app "decision" "approval")
    let repo ← IO.ofExcept (reqStr dec "repo" "decision")
    let rel ← IO.ofExcept (reqStr dec "path" "decision")
    if !checked.contains (repo, rel) then
      let base ← IO.ofExcept (roots.forRole repo)
      let _ ← resolveSafeFile base rel
      checked := checked.insert (repo, rel)

/-- Load and validate all expectation rows from `formal-surface-expectations.json`.
    When `roots?` is supplied, also verifies that every `approval.decision` document exists. -/
def loadExpectations (path : System.FilePath) (roots? : Option RepoRoots := none) : IO (Array Json) := do
  let doc ← readFileStrict path
  let arr ← match doc with
    | .arr xs => pure xs
    | _ => throw (IO.userError s!"{path}: expectations file must be a JSON array")
  let mut seen : Std.HashSet String := {}
  for row in arr do
    let rk ← IO.ofExcept (validateExpectationRow row)
    if seen.contains rk then
      throw (IO.userError s!"{path}: duplicate expectation row for {rk}")
    seen := seen.insert rk
  if let some roots := roots? then
    verifyExpectationDecisionDocs roots arr
  return arr

/-- The expectation rows of the given inputs: every row whose key's `(group, input)` is one of
    `inputs`, whatever its `kind` and `name`. A stage that compares these inputs must observe
    each of them (`verifyComparisonRows` refuses an expected row it does not see), so no row of
    a compared input is skipped because the stage did not produce its key. -/
def filterExpectationsForInputs (allRows : Array Json) (inputs : Array (String × String)) :
    Except String (Array Json) := do
  let want : Std.HashSet (String × String) := inputs.foldl (fun s k => s.insert k) {}
  let mut out : Array Json := #[]
  for r in allRows do
    let k ← reqField r "key" "expectation"
    let g ← reqStr k "group" "expectation.key"
    let i ← reqStr k "input" "expectation.key"
    if want.contains (g, i) then
      out := out.push r
  return out

/-- Check approved budget-whole-inner timeout row (`isApprovedBudgetTimeout`). -/
def isApprovedBudgetTimeout (stage : String) (expectedRows : Array Json) : Bool :=
  if stage != "budget-whole-inner" then false
  else
    let targetKey := Json.mkObj [
      ("group", Json.str "golden"),
      ("input", Json.str "budget-whole-inner"),
      ("kind", Json.str "program"),
      ("name", Json.null)
    ]
    let targetRust := Json.mkObj [
      ("status", Json.str "rejected"),
      ("code", Json.str "E0519"),
      ("location", Json.null)
    ]
    let targetLean := Json.mkObj [
      ("status", Json.str "unknown"),
      ("code", Json.null),
      ("location", Json.null)
    ]
    expectedRows.any fun row =>
      (row.getObjVal? "key").toOption.map canonical == some (canonical targetKey) &&
      (row.getObjValAs? String "comparison").toOption == some "notComparable" &&
      (row.getObjValAs? String "reason").toOption == some "budgetWholeInnerTimeout" &&
      (row.getObjVal? "batch").toOption == some Json.null &&
      (row.getObjVal? "rust").toOption.map canonical == some (canonical targetRust) &&
      (row.getObjVal? "lean").toOption.map canonical == some (canonical targetLean)

private def terminalStatuses (row : Json) : Except String (String × String) := do
  let rust ← reqStr (← reqField row "rust" "row") "status" "row.rust"
  let mut lean ← reqStr (← reqField row "lean" "row") "status" "row.lean"
  let proof ← reqField row "proof" "row"
  if (lean == "accepted" || lean == "rejected") && proof != Json.null then
    let pst := (proof.getObjValAs? String "status").toOption.getD ""
    let prsn := (proof.getObjVal? "reason").toOption.getD Json.null
    let pp1 := (proof.getObjValAs? Bool "p1Candidate").toOption.getD true
    if pst != "complete" || prsn != Json.null || pp1 then
      lean := "unknown"
  return (rust, lean)

private def judgmentFixedMatches (actualSide fixedSide : Json) : Bool :=
  ["status", "code", "location"].all fun f =>
    match actualSide.getObjVal? f, fixedSide.getObjVal? f with
    | .ok a, .ok b => canonical a == canonical b
    | _, _ => false

structure ComparisonCounts where
  matched : Nat := 0
  mismatched : Nat := 0
  notReached : Nat := 0
  knownNarrower : Nat := 0
  notComparable : Nat := 0
  expectedRejection : Nat := 0
  excluded : Nat := 0
  deriving BEq, Repr, ToJson, FromJson

/--
Verify every comparison row against `expectedRows` (from `formal-surface-expectations.json`)
and `rowKeys`, rejecting unapproved differences, P1 violations, mismatched/notReached rows,
field discrepancies, invalid exclusions, and unobserved approved differences (`verifyComparisonRows`).
-/
def verifyComparisonRows (stage : String) (rowKeys : Array Json) (expectedRows : Array Json)
    (actualRows : Array Json) (inventoryPaths : Std.HashSet String) : Except String ComparisonCounts := do
  if actualRows.isEmpty then
    throw s!"{stage}: comparison produced zero rows"
  let mut wantKeys : Std.HashSet String := {}
  for k in rowKeys do
    wantKeys := wantKeys.insert (← rowKeyCanon k)
  let mut expMap : Std.HashMap String Json := {}
  for er in expectedRows do
    let rk ← rowKeyCanon (← reqField er "key" "expectedRow")
    if expMap.contains rk then throw s!"{stage}: duplicate expected row key {rk}"
    expMap := expMap.insert rk er
  let mut actualKeys : Std.HashSet String := {}
  let mut observedDiffs : Std.HashSet String := {}
  let mut counts : ComparisonCounts := {}
  for row in actualRows do
    if !hasExactKeys row ["key", "rust", "lean", "batch", "comparison", "reason", "witnesses", "proof"] then
      throw s!"{stage}: comparison row fields differ: {canonical row}"
    let key ← reqField row "key" "row"
    let rk ← rowKeyCanon key
    if actualKeys.contains rk then
      throw s!"{stage}: duplicate comparison row key {rk}"
    actualKeys := actualKeys.insert rk
    let rustObj ← reqField row "rust" "row"
    let leanObj ← reqField row "lean" "row"
    let _ ← validateJudgment rustObj false
    let _ ← validateJudgment leanObj false
    let batchObj ← reqField row "batch" "row"
    validateBatchField batchObj
    let witnesses ← reqArr row "witnesses" "row"
    if witnesses.isEmpty then
      throw s!"{stage}: row {rk} has empty witnesses"
    for w in witnesses do
      let ws ← match w with | .str s => pure s | _ => throw s!"{stage}: non-string witness"
      if !inventoryPaths.contains ws then
        throw s!"{stage}: witness '{ws}' missing from inventory"
    let (rustSt, leanSt) ← terminalStatuses row
    let kind ← reqStr key "kind" "row.key"
    if kind == "program" && rustSt == "accepted" && leanSt == "rejected" then
      throw s!"{stage}: P1 violation on {rk}"
    let cmp ← reqStr row "comparison" "row"
    if !allowedComparisons.contains cmp then
      throw s!"{stage}: unknown comparison '{cmp}'"
    if cmp == "mismatched" || cmp == "notReached" then
      throw s!"{stage}: row {rk} failed with comparison='{cmp}'"
    let proofObj ← reqField row "proof" "row"
    if proofObj != Json.null then
      let pst := (proofObj.getObjValAs? String "status").toOption.getD ""
      let prsn := (proofObj.getObjVal? "reason").toOption.getD Json.null
      let pp1 := (proofObj.getObjValAs? Bool "p1Candidate").toOption.getD true
      if pst != "complete" || prsn != Json.null || pp1 then
        throw s!"{stage}: incomplete proof on {rk}"
    let rsnVal ← reqField row "reason" "row"
    if cmp == "matched" then
      if rustSt != leanSt || (rustSt != "accepted" && rustSt != "rejected") || rsnVal != Json.null then
        throw s!"{stage}: invalid matched row on {rk}"
      let rCode ← reqField rustObj "code" "rust"
      let lCode ← reqField leanObj "code" "lean"
      let rLoc ← reqField rustObj "location" "rust"
      let lLoc ← reqField leanObj "location" "lean"
      if canonical rCode != canonical lCode || canonical rLoc != canonical lLoc then
        throw s!"{stage}: matched row code/location differs on {rk}"
      if batchObj != Json.null then
        let bCat ← reqStr batchObj "category" "batch"
        if ["unconverted", "outOfScope", "lazyRestriction"].contains bCat then
          throw s!"{stage}: matched row has non-comparable batch category '{bCat}'"
        let bChk ← reqField batchObj "check" "batch"
        let bSt ← reqStr bChk "status" "batch.check"
        if bSt != leanSt then
          throw s!"{stage}: batch check status '{bSt}' != lean '{leanSt}'"
      counts := { counts with matched := counts.matched + 1 }
    else
      let some fixed := expMap[rk]?
        | throw s!"{rk}: unapproved difference (comparison={cmp})"
      observedDiffs := observedDiffs.insert rk
      for fld in ["comparison", "batch", "reason"] do
        let av ← reqField row fld "row"
        let fv ← reqField fixed fld "fixed"
        if canonical av != canonical fv then
          throw s!"{rk}: approved difference field '{fld}' mismatch: actual={canonical av} vs expected={canonical fv}"
      if !judgmentFixedMatches rustObj (← reqField fixed "rust" "fixed") then
        throw s!"{rk}: approved difference rust judgment mismatch"
      if !judgmentFixedMatches leanObj (← reqField fixed "lean" "fixed") then
        throw s!"{rk}: approved difference lean judgment mismatch"
      if cmp == "knownNarrower" then
        if !(rustSt == "rejected" && leanSt == "accepted") then
          throw s!"{rk}: knownNarrower requires (rejected, accepted), got ({rustSt}, {leanSt})"
        counts := { counts with knownNarrower := counts.knownNarrower + 1 }
      else if cmp == "excluded" then
        let rsnStr ← reqStr row "reason" "row"
        if !(rustSt == "rejected" && leanSt == "notRun") then
          throw s!"{rk}: excluded requires (rejected, notRun)"
        validateRustRejection (← reqField rustObj "code" "rust") (← reqField rustObj "location" "rust") rsnStr
        counts := { counts with excluded := counts.excluded + 1 }
      else if cmp == "expectedRejection" then
        if !(rustSt == "rejected" || leanSt == "rejected") then
          throw s!"{rk}: expectedRejection requires at least one rejected side"
        counts := { counts with expectedRejection := counts.expectedRejection + 1 }
      else if cmp == "notComparable" then
        counts := { counts with notComparable := counts.notComparable + 1 }
  if actualKeys.size != wantKeys.size || actualKeys.toArray.any (fun k => !wantKeys.contains k) then
    throw s!"{stage}: actual row keys differ from planned rowKeys"
  if observedDiffs.size != expMap.size || expMap.toArray.any (fun (k, _) => !observedDiffs.contains k) then
    throw s!"{stage}: approved difference not observed"
  let hasCompared := counts.matched + counts.expectedRejection > 0 ||
    (isApprovedBudgetTimeout stage expectedRows && counts.notComparable == 1)
  if !hasCompared then
    throw s!"{stage}: part has zero compared or verified rejection rows"
  return counts

private def validateProofStepVal (v : Json) (allowNull : Bool) (ctx : String) : Except String (Option Nat) := do
  match v with
  | .null =>
    if allowNull then return none
    else throw s!"{ctx}: requires positive effectiveProofSteps"
  | _ =>
    let n ← v.getNat?
    if n == 0 || n > maxProofSteps then
      throw s!"{ctx}: effectiveProofSteps out of range ({n})"
    return some n

/-- Validate `constants` array on a corpus input (matching `validateCorpusConstants`). -/
def validateCorpusConstants (inp : Json) (independent : Bool := false) : Except String Unit := do
  let consts ← reqArr inp "constants" "corpus.input"
  let mut seen : Std.HashSet String := {}
  for row in consts do
    if !hasExactKeys row ["package", "name", "ty", "body", "effectiveProofSteps"] then
      throw s!"invalid constant fields (effectiveProofSteps is required): {canonical row}"
    let pkg ← reqStr row "package" "constant"
    if pkg.isEmpty then throw "invalid constant package"
    let nm ← reqStr row "name" "constant"
    if nm.isEmpty || seen.contains nm then
      throw s!"invalid or duplicate constant name: {nm}"
    seen := seen.insert nm
    let stepsVal ← reqField row "effectiveProofSteps" "constant"
    let _ ← validateProofStepVal stepsVal independent s!"constant '{nm}'"

/-- Validate `definitions` scope and proof-step limits on a corpus input
    (matching `validateCorpusBodyLimits`). -/
def validateCorpusBodyLimits (inp : Json) (independent : Bool := false) : Except String Unit := do
  validateCorpusConstants inp independent
  let _ ← reqArr inp "impls" "corpus.input"
  let defs ← reqArr inp "definitions" "corpus.input"
  for d in defs do
    let scope ← reqField d "scope" "definition"
    let scopeKeys := match scope with
      | .obj kvs => kvs.toList.map Prod.fst
      | _ => []
    if !(scopeKeys == ["inScope"] || scopeKeys == ["accessor"] || scopeKeys == ["outOfScope"]) then
      throw s!"invalid generated definition scope: {canonical scope}"
    if let .ok inSc := scope.getObjVal? "inScope" then
      let surf ← reqField inSc "surface" "inScope"
      let selectedVal ← reqField surf "effectiveProofSteps" "surface"
      let hdr ← reqField surf "header" "surface"
      let explicitVal ← reqField hdr "proofSteps" "surface.header"
      let owner ← reqField surf "implementation" "surface"
      let method ← reqField surf "method" "surface"
      if owner != Json.null && method == Json.null then
        if selectedVal != Json.null || explicitVal != Json.null then
          throw "superclass unit has a proof step limit"
      else
        if owner == Json.null && method != Json.null then
          throw "method body lacks implementation"
        let selNat? ← validateProofStepVal selectedVal independent "generated body"
        match explicitVal with
        | .null => pure ()
        | _ =>
          let expNat ← explicitVal.getNat?
          if selNat? != some expNat then
            throw s!"header.proofSteps ({expNat}) differs from effectiveProofSteps ({selNat?})"

/-- Validate exchange document triple (`corpus`, `builtins`, `stdlib`):
    versions, non-empty unique `(group, name)` key order alignment, equal `standardTable`,
    constants shape, and body proof-step limits (`validateExchangeTriple`, `validateCorpusConstants`,
    and `validateCorpusBodyLimits`). -/
def validateExchangeTriple (corpus builtins stdlib : Json) (independent : Bool := false) :
    Except String (Array (String × String)) := do
  let cVer ← exchangeVersionForRole "corpus"
  let tVer ← exchangeVersionForRole "table"
  if (corpus.getObjValAs? Nat "version").toOption != some cVer then
    throw s!"corpus version mismatch (expected {cVer})"
  if (builtins.getObjValAs? Nat "version").toOption != some tVer then
    throw s!"builtins version mismatch (expected {tVer})"
  if (stdlib.getObjValAs? Nat "version").toOption != some tVer then
    throw s!"stdlib version mismatch (expected {tVer})"
  let cTbl ← reqField corpus "standardTable" "corpus"
  let bTbl ← reqField builtins "standardTable" "builtins"
  let sTbl ← reqField stdlib "standardTable" "stdlib"
  if canonical bTbl != canonical cTbl || canonical sTbl != canonical cTbl then
    throw "corpus, builtins, and stdlib standardTable differ"
  let extractKeys (doc : Json) (lbl : String) : Except String (Array (String × String)) := do
    let inps ← reqArr doc "inputs" lbl
    let mut seen : Std.HashSet (String × String) := {}
    let mut out : Array (String × String) := Array.mkEmpty inps.size
    for inp in inps do
      let g ← reqStr inp "group" lbl
      let n ← reqStr inp "name" lbl
      if seen.contains (g, n) then
        throw s!"{lbl}: duplicate input ({g}, {n})"
      seen := seen.insert (g, n)
      out := out.push (g, n)
    return out
  let cKeys ← extractKeys corpus "corpus"
  let bKeys ← extractKeys builtins "builtins"
  let sKeys ← extractKeys stdlib "stdlib"
  if cKeys.isEmpty then throw "corpus has zero inputs"
  if cKeys != bKeys || cKeys != sKeys then
    throw "corpus and sidecar input order differs"
  let cInps ← reqArr corpus "inputs" "corpus"
  for inp in cInps do
    validateCorpusBodyLimits inp independent
  return cKeys

end FormalSuite.Exchange.Expectations
