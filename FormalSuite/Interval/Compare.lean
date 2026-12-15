/-
Full single-pass streaming interval comparison, 3-file corpus synthesis (`manifest` + `material` +
`observations`), per-definition exclusion splitting (`compareExcluding`), structural/warning
verification (`compareStructure` / `compareWarnings`), negative mutation probes (`runNegativeProbes`),
and chunked >8 MiB raw source validation in Lean 4.

Replaces `formal_interval.py`, `interval_artifacts.py`, `check-manifest.py`,
`interval_source_compare.py`, `prepare-range.py`, and `surface_keys.py`.
Calls `Benitoite.Interval.Exchange.{validateSourceObservations, validateSourceExclusions,
readCorpus, analyzeCorpus}` directly in-process with zero subprocess spawning.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Benitoite.Interval.Exchange
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Sys.Fs

namespace FormalSuite.Interval.Compare
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Sys.Fs

def sourceDirNames : List String := [
  "programs", "identity", "manifest/manifest-interval", "range/interval",
  "vm/original", "vm/instrumented",
  "vm/range/original", "vm/range/instrumented",
  "vm/shifts/original", "vm/shifts/instrumented"
]

/-- Exact integer width bounds matching `interval_artifacts.py:BOUNDS`. -/
def widthBounds : List (String × String × String) := [
  ("integer", "-9223372036854775808", "9223372036854775807"),
  ("Integer8", "-128", "127"),
  ("Integer16", "-32768", "32767"),
  ("Integer32", "-2147483648", "2147483647"),
  ("UnsignedInteger16", "0", "65535"),
  ("UnsignedInteger32", "0", "4294967295"),
  ("UnsignedInteger64", "0", "18446744073709551615")
]

def outsideReasonMap : List (String × String) := [
  ("range variable outside the exchange version", "outsideRangeVariable"),
  ("generated tester", "outsideGeneratedTester")
]

def allowedExclusionReasons : List String :=
  outsideReasonMap.map Prod.snd

def countFieldNames : List String := [
  "inputDefinitions", "unsupportedBodies", "bodyBudgetExceeded",
  "unidentifiedBodies", "wholeBudgetSkipped"
]

def causeToCode (cause : String) : Option String :=
  match cause with
  | "zeroDivisor" => some "W0401"
  | "overflow" => some "W0402"
  | "outsideDomain" => some "W0404"
  | _ => none

def warningCodes : List String := ["Some(W0401)", "Some(W0402)", "Some(W0404)"]

def zeroBodyStateJson : Json :=
  Json.mkObj [("operations", toJson "0"), ("temporary", toJson "0"), ("saved", toJson "0"), ("peak", toJson "0")]

def zeroUsageJson : Json :=
  Json.mkObj [("operations", toJson "0"), ("saved", toJson "0"), ("peak", toJson "0")]

/-- Read a decimal-string count. Like the Python reader (`int(x[field])`), a missing or
    non-numeric field is an error rather than 0. -/
private def parseNatField (j : Json) (field : String) : Except String Nat := do
  let s ← reqStr j field "count"
  match s.toNat? with
  | some n => pure n
  | none => throw s!"count field '{field}' is not a natural number: '{s}'"

/-- Lenient read used only to build a different value for a negative probe's mutation. -/
private def mutationNatField (j : Json) (field : String) : Nat :=
  ((j.getObjValAs? String field).toOption.bind String.toNat?).getD 0

private def parseNatStr (s : String) (ctx : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => throw s!"{ctx}: invalid natural number '{s}'"

/-- Check whether `name` is a valid `%body:<owner>:<idx>` separate body key. -/
def splitSeparateKey (name : String) : Option (String × Nat × Nat) :=
  match name.splitOn "%body:" with
  | [owner, rest] =>
    if owner.isEmpty then none
    else match rest.splitOn ":" with
      | [oStr, iStr] =>
        match oStr.toNat?, iStr.toNat? with
        | some o, some i => some (owner, o, i)
        | _, _ => none
      | _ => none
  | _ => none

def isFullBounds (kind : String) (v : Json) : Bool :=
  if v == toJson "top" then true
  else match widthBounds.find? (·.1 == kind) with
    | none => false
    | some (_, lo, hi) =>
      match v.getObjVal? "closed" with
      | .ok (.arr #[.str a, .str b]) => a == lo && b == hi
      | _ => false

def isNoInfoInterval (kind : String) (v : Json) : Bool :=
  v == toJson "bottom" || isFullBounds kind v

/-- Canonicalize full closed bounds to `"top"` on `integer`, `widths`, `returnedInteger`, `returnedWidths`. -/
def canonicalizeApprox (val : Json) : Json := Id.run do
  let mut out := val
  if let .ok iv := val.getObjVal? "integer" then
    if isFullBounds "integer" iv then out := out.setObjVal! "integer" (toJson "top")
  if let .ok rv := val.getObjVal? "returnedInteger" then
    if isFullBounds "integer" rv then out := out.setObjVal! "returnedInteger" (toJson "top")
  for fld in ["widths", "returnedWidths"] do
    if let .ok (.obj ws) := val.getObjVal? fld then
      let mapped := ws.toArray.toList.map fun (k, v) =>
        (k, if isFullBounds k v then toJson "top" else v)
      out := out.setObjVal! fld (Json.mkObj mapped)
  return out

/-- Parse Rust debug halt string (`Depth`, `Exceeded(LimitFailure { ... })`, `AnalysisBudget(...)`). -/
def parseHalt (debug : String) : Except String Json := do
  if debug == "Depth" then return toJson "depth"
  let inner :=
    if debug.startsWith "AnalysisBudget(" && debug.endsWith ")" then
      ((debug.drop "AnalysisBudget(".length).dropEnd 1).toString
    else debug
  let (kind, rest) ←
    if inner.startsWith "Exceeded(" && inner.endsWith ")" then
      pure ("exceeded", ((inner.drop "Exceeded(".length).dropEnd 1).toString)
    else if inner.startsWith "Unidentified(" && inner.endsWith ")" then
      pure ("unidentified", ((inner.drop "Unidentified(".length).dropEnd 1).toString)
    else throw s!"unknown Rust stop: {debug}"
  let scope ←
    if (rest.splitOn "scope: Body").length > 1 then pure "body"
    else if (rest.splitOn "scope: Whole").length > 1 then pure "whole"
    else throw s!"unknown Rust stop scope: {debug}"
  let resource ←
    if (rest.splitOn "resource: Operations").length > 1 then pure "operations"
    else if (rest.splitOn "resource: Items").length > 1 then pure "items"
    else throw s!"unknown Rust stop resource: {debug}"
  return Json.mkObj [("kind", toJson kind), ("scope", toJson scope), ("resource", toJson resource)]

/-- Convert Rust observation `coverage` + `unsupported` into exchange `coverage` JSON. -/
def parseCoverage (row : Json) : Except String Json := do
  let raw ← reqStr row "coverage" "observation body"
  if raw.startsWith "Stopped(" && raw.endsWith ")" then
    let inner := ((raw.drop "Stopped(".length).dropEnd 1).toString
    return Json.mkObj [("stopped", ← parseHalt inner)]
  if raw != "Prepared" then
    throw s!"unexpected observation coverage: {raw}"
  let unsup := (row.getObjValAs? Bool "unsupported").toOption.getD false
  return toJson (if unsup then "unsupported" else "complete")

/-- Compute `finish(contextBudget)`: fold `body.saved` into `whole.saved` and zero `body`. -/
def finishBudget (ctxBudget : Json) : Except String Json := do
  let body ← reqField ctxBudget "body" "contextBudget"
  let whole ← reqField ctxBudget "whole" "contextBudget"
  let bSaved ← parseNatField body "saved"
  let wOps ← reqStr whole "operations" "contextBudget.whole"
  let wSaved ← parseNatField whole "saved"
  let wPeak ← reqStr whole "peak" "contextBudget.whole"
  return Json.mkObj [
    ("body", zeroBodyStateJson),
    ("whole", Json.mkObj [
      ("operations", toJson wOps),
      ("saved", toJson (toString (wSaved + bSaved))),
      ("peak", toJson wPeak)
    ])
  ]

/-- Whole-budget state for per-definition exclusion splitting (`compareExcluding`). -/
structure BudgetLedgerState where
  operations : Nat := 0
  saved : Nat := 0
  peak : Nat := 0
  deriving BEq, Repr, ToJson, FromJson

def BudgetLedgerState.enterModule (s : BudgetLedgerState) : BudgetLedgerState :=
  { operations := s.operations + 1, saved := s.saved, peak := max s.peak (s.saved + 1) }

def BudgetLedgerState.applyBody (s : BudgetLedgerState) (ops saved peak : Nat) : BudgetLedgerState :=
  { operations := s.operations + ops, saved := s.saved + saved, peak := max s.peak (s.saved + peak) }

def BudgetLedgerState.toUsageJson (s : BudgetLedgerState) : Json :=
  Json.mkObj [
    ("operations", toJson (toString s.operations)),
    ("saved", toJson (toString s.saved)),
    ("peak", toJson (toString s.peak))
  ]

/-- Validate `observation["bodies"]` structure (trailing `whole`, unique definitions/separates, valid coverage). -/
def validateObservedBodies (observation : Json) : Except String (Std.HashMap String Json) := do
  let bodies ← reqArr observation "bodies" "observation"
  if bodies.isEmpty then throw "observation.bodies is empty"
  let last := bodies[bodies.size - 1]!
  let lastKind ← reqStr last "kind" "observation.bodies[last]"
  let lastDef ← reqStr last "definition" "observation.bodies[last]"
  if lastKind != "whole" || !lastDef.isEmpty then
    throw s!"last observation body must be whole with empty definition, got ({lastKind}, '{lastDef}')"
  let mut map : Std.HashMap String Json := {}
  for i in [:bodies.size - 1] do
    let row := bodies[i]!
    let kind ← reqStr row "kind" "observation.body"
    let defName ← reqStr row "definition" "observation.body"
    if defName.isEmpty then throw "empty definition in observation.bodies"
    if map.contains defName then throw s!"duplicate observed body: {defName}"
    if kind == "definition" then
      if (defName.splitOn "%body:").length > 1 then
        throw s!"definition body contains %body: {defName}"
    else if kind == "separate" then
      if (splitSeparateKey defName).isNone then
        throw s!"invalid separate body key: {defName}"
    else
      throw s!"unknown observation body kind: {kind}"
    map := map.insert defName row
  return map

/-- Find the stop reason for an unobserved body in `manifest["whole"]`. -/
def unobservedReason (name : String) (whole : Json) : Except String String := do
  let owner := (name.splitOn "%body:").head!
  let mut remaining : Array String := #[]
  if let .ok (.arr rds) := whole.getObjVal? "remainingDefinitions" then
    for r in rds do
      if let .ok s := r.getStr? then remaining := remaining.push s
  if let .ok (.arr rms) := whole.getObjVal? "remainingModules" then
    for mod in rms do
      if let .ok ds := mod.getArr? then
        for d in ds do
          if let .ok s := d.getStr? then remaining := remaining.push s
  if remaining.contains owner then
    let reason ← reqStr whole "stopped" s!"missing whole stop for {name}"
    if reason.isEmpty then throw s!"empty whole stop for {name}"
    return reason
  let phases ← reqArr whole "phases" "whole"
  for phase in phases do
    if (phase.getObjValAs? String "definition").toOption == some owner then
      for fld in ["entry", "discovery", "queue"] do
        if let .ok st := phase.getObjVal? fld then
          if let .ok stopped := st.getObjValAs? String "stopped" then
            if stopped.isEmpty then throw s!"invalid phase stop for {name}.{fld}"
            return stopped
      if let .ok stopped := phase.getObjValAs? String "embeddedStop" then
        if !stopped.isEmpty then return stopped
  throw s!"missing body without stop: {name}"

/-- Validate `manifest["bodies"]` coverage against observed bodies (`interval_artifacts.py:validate_coverage`). -/
def validateCoverage (manifest : Json) (observed : Std.HashMap String Json) : Except String Unit := do
  let whole ← reqField manifest "whole" "manifest"
  let rows ← reqArr manifest "bodies" "manifest"
  let manKeys ← reqArr manifest "manifest" "manifest"
  let mut seen : Std.HashSet String := {}
  if rows.size != manKeys.size then
    throw s!"body manifest length {rows.size} != manifest {manKeys.size}"
  for i in [:rows.size] do
    let row := rows[i]!
    let nm ← reqStr row "definition" "manifest.body"
    let mk ← manKeys[i]!.getStr?
    if nm != mk then throw s!"body manifest differs at {i}: {nm} != {mk}"
    if seen.contains nm then throw s!"duplicate body in manifest: {nm}"
    seen := seen.insert nm
  for (nm, _) in observed.toList do
    if !seen.contains nm then
      throw s!"observation outside body manifest: {nm}"
  let counts ← reqField manifest "counts" "manifest"
  let analyzedN ← parseNatField counts "analyzedBodies"
  let notAnalyzedN ← parseNatField counts "notAnalyzedBodies"
  if analyzedN != observed.size then
    throw s!"analyzed body count {analyzedN} != observed {observed.size}"
  if notAnalyzedN != rows.size - observed.size then
    throw s!"unobserved body count {notAnalyzedN} != {rows.size - observed.size}"
  for row in rows do
    let nm ← reqStr row "definition" "manifest.body"
    let cov ← reqStr row "coverage" "manifest.body"
    let analyzed ← reqBool row "analyzed" "manifest.body"
    let isObs := observed.contains nm
    if analyzed != isObs then
      throw s!"body observed status differs for {nm}: analyzed={analyzed}, observed={isObs}"
    match observed[nm]? with
    | some ob =>
      let obCov ← reqStr ob "coverage" "observed body"
      if cov != obCov then throw s!"body coverage differs for {nm}: {cov} != {obCov}"
    | none =>
      if cov != "notAnalyzed" then throw s!"unobserved body coverage differs for {nm}: {cov}"
      let _ ← unobservedReason nm whole

/-- Validate `manifest["excluded"]` rows and counts (`interval_artifacts.py:exclusion_rows`). -/
def validateExclusionRows (manifest : Json) : Except String (Array Json) := do
  let rows ← reqArr manifest "excluded" "manifest"
  let mut seenDefs : Std.HashSet String := {}
  let mut bodyCount : Nat := 0
  for row in rows do
    let nm ← reqStr row "definition" "excluded"
    if nm.isEmpty || seenDefs.contains nm then
      throw s!"duplicate or empty excluded definition: {nm}"
    seenDefs := seenDefs.insert nm
    let reasons ← reqArr row "reasons" "excluded"
    if reasons.isEmpty then throw s!"empty exclusion reasons for {nm}"
    let mut rStrs : Array String := #[]
    for r in reasons do
      let rs ← r.getStr?
      if !allowedExclusionReasons.contains rs then
        throw s!"unsupported exclusion reason '{rs}' for {nm}"
      rStrs := rStrs.push rs
    let sortedUnique := (rStrs.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
    if rStrs != sortedUnique then
      throw s!"unordered or duplicate exclusion reasons for {nm}"
    let bodies ← reqArr row "bodies" "excluded"
    if bodies.isEmpty || bodies[0]! != toJson nm then
      throw s!"missing excluded root body for {nm}"
    let mut seenBodies : Std.HashSet String := {}
    for bi in [:bodies.size] do
      let bk ← bodies[bi]!.getStr?
      if bi > 0 then
        match splitSeparateKey bk with
        | some (owner, _, _) => if owner != nm then throw s!"wrong excluded body owner: {bk} != {nm}"
        | none => throw s!"invalid excluded separate key: {bk}"
      if seenBodies.contains bk then throw s!"duplicate excluded body: {bk}"
      seenBodies := seenBodies.insert bk
    bodyCount := bodyCount + bodies.size
  let counts ← reqField manifest "counts" "manifest"
  let expDefs ← reqStr counts "excludedDefinitions" "counts"
  let expBodies ← reqStr counts "excludedBodies" "counts"
  if expDefs != toString rows.size then
    throw s!"excludedDefinitions count {expDefs} != {rows.size}"
  if expBodies != toString bodyCount then
    throw s!"excludedBodies count {expBodies} != {bodyCount}"
  return rows

/-- Full exclusion + observation non-informativeness + phase discovery verification. -/
def validateExclusions (manifest observation : Json) : Except String (Std.HashSet String) := do
  let exclRows ← validateExclusionRows manifest
  let observed ← validateObservedBodies observation
  let defs ← reqArr manifest "definitions" "manifest"
  let mut defOutside : Std.HashMap String (Array String) := {}
  for d in defs do
    let src ← reqField d "source" "definition"
    let nm ← reqStr src "name" "definition.source"
    let outArr := match d.getObjVal? "outside" with | .ok (.arr xs) => xs | _ => #[]
    if !outArr.isEmpty then
      let mut mapped : Array String := #[]
      for r in outArr do
        let rs ← r.getStr?
        match outsideReasonMap.find? (·.1 == rs) with
        | some (_, code) => mapped := mapped.push code
        | none => throw s!"unsupported exclusion reason (outside): '{rs}' in {nm}"
      let sorted := (mapped.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
      defOutside := defOutside.insert nm sorted
  let mut excludedBodies : Std.HashSet String := {}
  let phases? : Option (Array Json) := (manifest.getObjVal? "whole" >>= (·.getObjVal? "phases") >>= (·.getArr?)).toOption
  for row in exclRows do
    let nm ← reqStr row "definition" "excluded"
    let reasons ← reqArr row "reasons" "excluded"
    let rStrs ← reasons.mapM (·.getStr?)
    match defOutside[nm]? with
    | none => throw s!"excluded definition '{nm}' has no outside reasons in manifest"
    | some exp => if rStrs != exp then throw s!"unsupported exclusion reason mismatch for {nm}"
    let bodies ← reqArr row "bodies" "excluded"
    let mut bodyKeys : Array String := #[]
    for b in bodies do
      let bName ← b.getStr?
      bodyKeys := bodyKeys.push bName
      excludedBodies := excludedBodies.insert bName
      let ob ← match observed[bName]? with
        | some o => pure o
        | none => throw s!"excluded observation missing: {bName}"
      let cands ← reqArr ob "candidates" "excluded body"
      if !cands.isEmpty then throw s!"excluded candidates non-empty in {bName}"
      let val ← reqField ob "value" "excluded body"
      if let .ok iv := val.getObjVal? "integer" then
        if !isNoInfoInterval "integer" iv then throw s!"excluded informative interval (integer) in {bName}"
      if let .ok (.obj ws) := val.getObjVal? "widths" then
        for (wk, wv) in ws.toArray do
          if !isNoInfoInterval wk wv then throw s!"excluded informative interval ({wk}) in {bName}"
      if let .ok (.arr inds) := ob.getObjVal? "independent" then
        for ind in inds do
          let ic ← reqArr ind "candidates" "excluded independent"
          if !ic.isEmpty then throw s!"excluded independent candidates non-empty in {bName}"
    -- When `manifest.whole.phases` is present, verify excluded discovery completeness & inventory
    if let some phases := phases? then
      let phase? := phases.find? (fun p => (p.getObjValAs? String "definition").toOption == some nm)
      let phase ← match phase? with
        | some p => pure p
        | none => throw s!"excluded phase missing for {nm}"
      let eOk := (phase.getObjValAs? String "entry").toOption == some "complete"
      let dOk := (phase.getObjValAs? String "discovery").toOption == some "complete"
      let qOk := (phase.getObjValAs? String "queue").toOption == some "complete"
      let embOk := (phase.getObjVal? "embeddedStop").toOption == some Json.null
      if !(eOk && dOk && qOk && embOk) then
        throw s!"excluded discovery incomplete for {nm}"
      let pend := match phase.getObjVal? "pending" with | .ok (.arr xs) => xs | _ => #[]
      if !pend.isEmpty then throw s!"excluded discovery has pending items for {nm}"
      let disc := match phase.getObjVal? "discovered" with | .ok (.arr xs) => xs | _ => #[]
      let mut expectedBodies : Array String := #[nm]
      for d in disc do
        if (d.getObjValAs? Bool "ready").toOption != some true then
          throw s!"excluded discovered item not ready for {nm}"
        expectedBodies := expectedBodies.push (← reqStr d "definition" "discovered")
      if bodyKeys != expectedBodies then
        throw s!"excluded discovery inventory differs for {nm}"
  if exclRows.size != defOutside.size then
    throw s!"excluded definitions count {exclRows.size} != outside definitions {defOutside.size}"
  return excludedBodies

/-- Extract correspondence entry tables for all non-outside definitions and their embedded bodies. -/
def extractCorrespondence (manifest : Json) : Except String (Std.HashMap String (Array Json)) := do
  let defs ← reqArr manifest "definitions" "manifest"
  let mut rows : Std.HashMap String (Array Json) := {}
  for d in defs do
    let outArr := match d.getObjVal? "outside" with | .ok (.arr xs) => xs | _ => #[]
    if !outArr.isEmpty then continue
    let src ← reqField d "source" "definition"
    let nm ← reqStr src "name" "definition.source"
    let corr ← reqArr d "correspondence" "definition"
    rows := rows.insert nm corr
    if let .ok (.arr embs) := d.getObjVal? "embedded" then
      for child in embs do
        let cName ← reqStr child "name" "embedded"
        let cCorr ← reqArr child "correspondence" "embedded"
        rows := rows.insert cName cCorr
  return rows

/-- Compute primary warning span from correspondence entries (`interval_source_compare.py:warning_primary`). -/
def warningPrimary (warning : Json) (entries : Array Json) : Except String Json := do
  let keyArr ← reqArr warning "key" "warning"
  if keyArr.size < 2 then throw "warning key must have 2 elements"
  let preStr ← keyArr[1]!.getStr?
  let pre ← parseNatStr preStr "warning preorder"
  if pre >= entries.size then throw s!"warning preorder {pre} out of range ({entries.size})"
  let entry := entries[pre]!
  let cause ← reqStr warning "cause" "warning"
  if cause == "overflow" then
    return ← reqField entry "span" "correspondence entry"
  let entryPre ← reqStr entry "preorder" "correspondence entry"
  let mut children : Array Json := #[]
  for e in entries do
    if (e.getObjValAs? String "parent").toOption == some entryPre then
      children := children.push e
  if cause == "zeroDivisor" then
    if children.size != 2 then throw s!"zeroDivisor expects 2 children, got {children.size}"
    return ← reqField children[1]! "span" "rhs child"
  if cause != "outsideDomain" then throw s!"unknown warning cause: {cause}"
  let expr ← reqField entry "expression" "entry"
  let call ← reqField expr "call" "outsideDomain expr"
  let posArr ← reqArr call "positions" "call"
  let mut pos1Idx : Option Nat := none
  for pi in [:posArr.size] do
    if (posArr[pi]!.getNat?).toOption == some 1 then pos1Idx := some pi
  let idx ← match pos1Idx with
    | some p => pure p
    | none => throw "outsideDomain call missing argument position 1"
  if children.size != 3 || 1 + idx >= children.size then
    throw s!"outsideDomain expects 3 children, got {children.size}"
  reqField children[1 + idx]! "span" "domain arg child"

/-- Validate and translate one Rust observation candidate into an exchange warning (`candidate`). -/
def buildCandidate (c : Json) (defName : String) (entries : Array Json)
    (sites : Std.HashMap String String) : Except String Json := do
  let preStr ← reqStr c "preorder" "candidate"
  let pre ← parseNatStr preStr "candidate preorder"
  if pre >= entries.size then throw s!"candidate preorder {pre} out of range"
  let entry := entries[pre]!
  if (entry.getObjValAs? String "preorder").toOption != some preStr then
    throw s!"candidate preorder mismatch at {defName}:{preStr}"
  if (entry.getObjVal? "node").toOption != (c.getObjVal? "node").toOption then
    throw s!"candidate node mismatch at {defName}:{preStr}"
  if (entry.getObjVal? "span").toOption != (c.getObjVal? "originSpan").toOption then
    throw s!"candidate originSpan mismatch at {defName}:{preStr}"
  if (entry.getObjValAs? Bool "acquired").toOption != some true then
    throw s!"candidate entry not acquired at {defName}:{preStr}"
  let expr ← reqField entry "expression" "entry"
  let opStr ← reqStr c "operation" "candidate"
  let opJson ←
    if opStr.startsWith "Binary(" then
      let bin ← reqField expr "binary" "binary expr"
      let bOp ← reqStr bin "op" "binary"
      let expectedName := match bOp with
        | "add" => "Binary(Add)" | "sub" => "Binary(Sub)" | "mul" => "Binary(Mul)"
        | "intDiv" => "Binary(IntDiv)" | "mod" => "Binary(Mod)" | other => s!"Binary({other})"
      if opStr != expectedName then throw s!"candidate binary op mismatch: {opStr} != {expectedName}"
      pure (Json.mkObj [("binary", toJson bOp), ("type", ← reqField bin "operand" "binary")])
    else if opStr == "Neg" then
      let neg ← reqField expr "neg" "neg expr"
      pure (Json.mkObj [("neg", ← reqField neg "operand" "neg")])
    else if opStr.startsWith "Standard {" then
      let call ← reqField expr "call" "call expr"
      let callee ← reqField call "callee" "call"
      let decl ←
        if let .ok pn := callee.getObjVal? "primName" then reqStr pn "name" "primName"
        else if let .ok fn := callee.getObjVal? "funName" then reqStr fn "name" "funName"
        else throw s!"standard candidate callee has neither primName nor funName at {defName}:{preStr}"
      let siteName ← match sites[decl]? with
        | some s => pure s
        | none => throw s!"standard declaration missing from apiAt/standards: {decl}"
      if (opStr.splitOn s!"name: \"{siteName}\"").length < 2 then
        throw s!"standard site mismatch: {decl} ({siteName}) not in {opStr}"
      pure (Json.mkObj [("standard", toJson decl)])
    else
      throw s!"unsupported candidate operation: {opStr}"
  let cause ← reqStr c "cause" "candidate"
  let w := Json.mkObj [("key", Json.arr #[toJson defName, toJson preStr]), ("operation", opJson), ("cause", toJson cause)]
  let expectedPrim ← warningPrimary w entries
  let actualPrim ← reqField c "primary" "candidate"
  if actualPrim != expectedPrim then
    throw s!"candidate primary span mismatch at {defName}:{preStr}"
  return w

/-- Build exchange `expected` object from a single observed body (`interval_source_compare.py:expectation`). -/
def buildExpectation (row : Json) (entries : Array Json) (sites : Std.HashMap String String) : Except String Json := do
  let defName ← reqStr row "definition" "observed body"
  let val := canonicalizeApprox (← reqField row "value" "observed body")
  let rawCands ← reqArr row "candidates" "observed body"
  let warns ← rawCands.mapM (fun c => buildCandidate c defName entries sites)
  let cov ← parseCoverage row
  let ctxBudget ← reqField row "contextBudget" "observed body"
  let after ← finishBudget ctxBudget
  let nextStr ← reqStr row "next" "observed body"
  let unsup := (row.getObjValAs? Bool "unsupported").toOption.getD false
  let mut idents : Array Json := #[]
  for e in entries do
    if (e.getObjValAs? Bool "acquired").toOption == some true then
      let pre ← reqStr e "preorder" "entry"
      idents := idents.push (Json.arr #[toJson defName, toJson pre])
  let ctx := Json.mkObj [
    ("budget", ctxBudget),
    ("next", Json.arr #[toJson defName, toJson nextStr]),
    ("identities", Json.arr idents),
    ("unsupported", toJson unsup)
  ]
  let rawInds := match row.getObjVal? "independent" with | .ok (.arr xs) => xs | _ => #[]
  let mut inds : Array Json := #[]
  for child in rawInds do
    let cVal0 := canonicalizeApprox (← reqField child "value" "independent")
    -- Remove `mayFail` from independent value
    let cVal := match cVal0 with
      | .obj kvs => Json.mkObj (kvs.toArray.toList.filter (·.1 != "mayFail"))
      | other => other
    let cUnsup := (child.getObjValAs? Bool "unsupported").toOption.getD false
    let cCov ← match child.getObjVal? "stopped" with
      | .ok (.str stopStr) => pure (Json.mkObj [("stopped", ← parseHalt stopStr)])
      | _ => pure (toJson (if cUnsup then "unsupported" else "complete"))
    let cStart ← reqStr child "start" "independent"
    let cCands ← reqArr child "candidates" "independent"
    let cWarns ← cCands.mapM (fun c => buildCandidate c defName entries sites)
    let cEntry := cVal
      |>.setObjVal! "key" (Json.arr #[toJson defName, toJson cStart])
      |>.setObjVal! "coverage" cCov
      |>.setObjVal! "warnings" (Json.arr cWarns)
    inds := inds.push cEntry
  return val
    |>.setObjVal! "warnings" (Json.arr warns)
    |>.setObjVal! "coverage" cov
    |>.setObjVal! "after" after
    |>.setObjVal! "context" ctx
    |>.setObjVal! "independent" (Json.arr inds)

/-- Merge `manifest` + `material` + `observations` into a single `interval-corpus` input row. -/
def mergeInputExpected (material manifest observation : Json)
    (obs : Std.HashMap String Json) (entries : Std.HashMap String (Array Json))
    (excludedKeys : Std.HashSet String) : Except String Json := do
  -- Build standard declaration -> site name map restricted to `apiAt`
  let apiAt ← reqArr material "apiAt" "material"
  let mut declSet : Std.HashSet String := {}
  for a in apiAt do
    declSet := declSet.insert (← reqStr a "declaration" "apiAt")
  let standards ← reqArr material "standards" "material"
  let mut sites : Std.HashMap String String := {}
  for s in standards do
    let decl ← reqStr s "declaration" "standard"
    if declSet.contains decl then
      sites := sites.insert decl (← reqStr s "name" "standard")
  let whole ← reqField manifest "whole" "manifest"
  let expectedFor (nm : String) : Except String Json := do
    match obs[nm]? with
    | some ob =>
      let es ← match entries[nm]? with
        | some xs => pure xs
        | none => throw s!"missing correspondence entries for {nm}"
      buildExpectation ob es sites
    | none =>
      let stopStr ← unobservedReason nm whole
      return Json.mkObj [("notAnalyzed", ← parseHalt stopStr)]
  let mods ← reqArr material "modules" "material"
  let mut outMods : Array Json := #[]
  for m in mods do
    let defs ← reqArr m "definitions" "module"
    let mut outDefs : Array Json := #[]
    for d in defs do
      let nm ← reqStr d "name" "definition"
      let exp ← if excludedKeys.contains nm then pure Json.null else expectedFor nm
      outDefs := outDefs.push (if excludedKeys.contains nm then d else d.setObjVal! "expected" exp)
    outMods := outMods.push (m.setObjVal! "definitions" (Json.arr outDefs))
  let manKeys ← reqArr manifest "manifest" "manifest"
  let mut expBodies : Array Json := #[]
  for mk in manKeys do
    let nm ← mk.getStr?
    if (nm.splitOn "%body:").length > 1 && !excludedKeys.contains nm then
      expBodies := expBodies.push (Json.mkObj [("definition", toJson nm), ("expected", ← expectedFor nm)])
  let counts ← reqField manifest "counts" "manifest"
  let mut countPairs : List (String × Json) := []
  for f in countFieldNames do
    countPairs := countPairs ++ [(f, ← reqField counts f "manifest.counts")]
  let wholeAfter ← reqField whole "after" "manifest.whole"
  let inpExpected := Json.mkObj [
    ("after", Json.mkObj [("body", zeroBodyStateJson), ("whole", wholeAfter)]),
    ("counts", Json.mkObj countPairs)
  ]
  let _ := observation
  return material
    |>.setObjVal! "modules" (Json.arr outMods)
    |>.setObjVal! "expectedBodies" (Json.arr expBodies)
    |>.setObjVal! "expected" inpExpected

/-- Invoke `Benitoite.Interval.Exchange.{readCorpus, analyzeCorpus}` directly in-process on 1 input. -/
def runAnalyzeSingle (profile : String) (inp : Json) : Except String Comparison := do
  let doc := Json.mkObj [
    ("kind", toJson "interval-corpus"),
    ("version", toJson exchangeVersion),
    ("surfaceVersion", toJson embeddedSurfaceVersion),
    ("traversalVersion", toJson (1 : Nat)),
    ("profile", toJson profile),
    ("inputs", Json.arr #[inp])
  ]
  let corpus ← readCorpus (canonical doc)
  return analyzeCorpus corpus

/--
Per-definition exclusion splitting (`interval_source_compare.py:compare_excluding`),
running `analyzeCorpus` directly in-process for every non-excluded definition while preserving
exact whole-budget state across excluded definitions.
-/
def compareExcluding (profile : String) (inp manifest observation : Json)
    (obs : Std.HashMap String Json) (excludedNames : Std.HashSet String) :
    Except String Json := do
  let whole ← reqField manifest "whole" "manifest"
  if (whole.getObjVal? "stopped").toOption != some Json.null then
    throw "excluded input has whole stop"
  let rDefs := match whole.getObjVal? "remainingDefinitions" with | .ok (.arr xs) => xs | _ => #[]
  let rMods := match whole.getObjVal? "remainingModules" with | .ok (.arr xs) => xs | _ => #[]
  if !rDefs.isEmpty || !rMods.isEmpty then throw "excluded input has remaining definitions/modules"
  let mods ← reqArr inp "modules" "input"
  let manDefs ← reqArr manifest "definitions" "manifest"
  let expBodiesAll ← reqArr inp "expectedBodies" "input"
  let initial ← reqField inp "initial" "input"
  let initBody ← reqField initial "body" "input.initial"
  let mut state : BudgetLedgerState := {}
  let mut defCursor : Nat := 0
  let mut allBodies : Array Json := #[]
  let mut allProgress : Array Json := #[]
  let mut compManifest : Array Json := #[]
  let mut totalCompared : Nat := 0
  let mut totalInformative : Nat := 0
  let mut anyAccepted : Bool := false
  for mod in mods do
    let modName ← reqStr mod "name" "module"
    state := state.enterModule
    let modDefs ← reqArr mod "definitions" "module"
    while defCursor < manDefs.size do
      let recJ := manDefs[defCursor]!
      let src ← reqField recJ "source" "manifest.def"
      let recMod ← reqStr src "module" "manifest.def.source"
      if recMod != modName then break
      defCursor := defCursor + 1
      let defName ← reqStr src "name" "manifest.def.source"
      let before := state
      let recMan ← reqArr recJ "manifest" "manifest.def"
      let mut recManSet : Std.HashSet String := {}
      let mut unsupBodies : Nat := 0
      for bKeyJ in recMan do
        let bKey ← bKeyJ.getStr?
        recManSet := recManSet.insert bKey
        let ob ← match obs[bKey]? with
          | some o => pure o
          | none => throw s!"missing observed body {bKey} in excluded input"
        if (ob.getObjValAs? String "coverage").toOption != some "Prepared" then
          throw s!"excluded input has stopped body {bKey}"
        let usage ← reqField ob "usage" "observed body"
        state := state.applyBody (← parseNatField usage "operations") (← parseNatField usage "saved") (← parseNatField usage "peak")
        let bUnsup := (ob.getObjValAs? Bool "unsupported").toOption.getD false
        let indUnsup := match ob.getObjVal? "independent" with
          | .ok (.arr cs) => cs.any (fun c => (c.getObjValAs? Bool "unsupported").toOption == some true)
          | _ => false
        if bUnsup || indUnsup then unsupBodies := unsupBodies + 1
      if excludedNames.contains defName then continue
      let defJson ← match modDefs.find? (fun d => (d.getObjValAs? String "name").toOption == some defName) with
        | some d => pure d
        | none => throw s!"definition {defName} missing from material module {modName}"
      let beforeWhole := Json.mkObj [
        ("operations", toJson (toString (before.operations - 1))),
        ("saved", toJson (toString before.saved)),
        ("peak", toJson (toString before.peak))
      ]
      let singleExpBodies := expBodiesAll.filter fun eb =>
        match (eb.getObjValAs? String "definition").toOption with
        | some k => recManSet.contains k
        | none => false
      let singleCounts := Json.mkObj [
        ("inputDefinitions", toJson "1"),
        ("unsupportedBodies", toJson (toString unsupBodies)),
        ("bodyBudgetExceeded", toJson "0"),
        ("unidentifiedBodies", toJson "0"),
        ("wholeBudgetSkipped", toJson "0")
      ]
      let single := inp
        |>.setObjVal! "modules" (Json.arr #[Json.mkObj [("name", toJson modName), ("definitions", Json.arr #[defJson])]])
        |>.setObjVal! "initial" (Json.mkObj [("body", initBody), ("whole", beforeWhole)])
        |>.setObjVal! "expectedBodies" (Json.arr singleExpBodies)
        |>.setObjVal! "expected" (Json.mkObj [
          ("after", Json.mkObj [("body", initBody), ("whole", state.toUsageJson)]),
          ("counts", singleCounts)
        ])
      let res ← runAnalyzeSingle profile single
      if !res.matched then
        throw s!"compareExcluding mismatch on {defName}: {res.report.compress}"
      if res.accepted then anyAccepted := true
      let repInputs ← reqArr res.report "inputs" "analyze report"
      let rInp := repInputs[0]!
      if (rInp.getObjVal? "manifest").toOption != some (Json.arr recMan) then
        throw s!"included definition manifest differs for {defName}"
      if let .ok (.arr bs) := rInp.getObjVal? "bodies" then allBodies := allBodies ++ bs
      if let .ok (.arr ps) := rInp.getObjVal? "progress" then allProgress := allProgress ++ ps
      compManifest := compManifest ++ recMan
      totalCompared := totalCompared + (← parseNatField res.report "comparedCount")
      totalInformative := totalInformative + (← parseNatField res.report "informativeCount")
  if defCursor != manDefs.size then throw "source module order differs in compareExcluding"
  let wholeAfter ← reqField whole "after" "manifest.whole"
  if state.toUsageJson != wholeAfter then
    throw s!"excluded input budget ledger differs: {state.toUsageJson.compress} != {wholeAfter.compress}"
  let _ := observation
  let row := Json.mkObj [
    ("name", ← reqField inp "name" "input"),
    ("manifest", ← reqField manifest "manifest" "manifest"),
    ("comparisonManifest", Json.arr compManifest),
    ("bodies", Json.arr allBodies),
    ("progress", Json.arr allProgress),
    ("phaseStops", Json.arr #[]),
    ("bodyStops", Json.arr #[]),
    ("remainingDefinitions", Json.arr #[]),
    ("remainingModules", Json.arr #[]),
    ("unproducedBodies", Json.arr #[])
  ]
  return Json.mkObj [
    ("kind", toJson "source-analysis-with-exclusions"),
    ("matched", toJson true),
    ("accepted", toJson anyAccepted),
    ("comparedCount", toJson (toString totalCompared)),
    ("informativeCount", toJson (toString totalInformative)),
    ("excludedCount", toJson "0"),
    ("phaseDepthCount", toJson "0"),
    ("inputs", Json.arr #[row])
  ]

/-- Verify Lean report structure (`manifest`, `progress`, `phaseStops`, `bodyStops`) against Rust manifest. -/
def compareStructure (lean manifest : Json) (observed : Std.HashMap String Json) : Except String Unit := do
  let whole ← reqField manifest "whole" "manifest"
  if (lean.getObjVal? "manifest").toOption != (manifest.getObjVal? "manifest").toOption then
    throw "lean manifest differs from rust manifest"
  if (lean.getObjVal? "remainingDefinitions").toOption != (whole.getObjVal? "remainingDefinitions").toOption then
    throw "remainingDefinitions mismatch"
  if (lean.getObjVal? "remainingModules").toOption != (whole.getObjVal? "remainingModules").toOption then
    throw "remainingModules mismatch"
  let exclArr := match manifest.getObjVal? "excluded" with | .ok (.arr xs) => xs | _ => #[]
  let mut exclNames : Std.HashSet String := {}
  for e in exclArr do
    if let .ok nm := e.getObjValAs? String "definition" then exclNames := exclNames.insert nm
  let mut expProgress : Array Json := #[]
  let mut expPhases : Array (String × Option String × Json) := #[]
  if let .ok (.str stopStr) := whole.getObjVal? "stopped" then
    expPhases := expPhases.push ("whole", none, ← parseHalt stopStr)
  let phases ← reqArr whole "phases" "manifest.whole"
  for p in phases do
    let defName ← reqStr p "definition" "phase"
    if exclNames.contains defName then continue
    let entryDone := (p.getObjValAs? String "entry").toOption == some "complete"
    let discStarted := (p.getObjVal? "discovery").toOption != some Json.null
    let discDone := (p.getObjValAs? String "discovery").toOption == some "complete"
    let queueDone := (p.getObjValAs? String "queue").toOption == some "complete"
    let pend ← reqField p "pending" "phase"
    expProgress := expProgress.push (Json.mkObj [
      ("definition", toJson defName), ("entryPrepared", toJson entryDone),
      ("discoveryStarted", toJson discStarted), ("discoveryComplete", toJson discDone),
      ("queuePrepared", toJson queueDone), ("pending", pend)
    ])
    for fld in ["entry", "discovery", "queue"] do
      if let .ok obj := p.getObjVal? fld then
        if let .ok stopStr := obj.getObjValAs? String "stopped" then
          expPhases := expPhases.push (fld, some defName, ← parseHalt stopStr)
    if let .ok (.str embStop) := p.getObjVal? "embeddedStop" then
      expPhases := expPhases.push ("embedded", some defName, ← parseHalt embStop)
  let leanProg ← reqArr lean "progress" "lean"
  if leanProg != expProgress then
    throw "lean progress differs from manifest phases"
  let leanPhases ← reqArr lean "phaseStops" "lean"
  if leanPhases.size != expPhases.size then
    throw s!"phaseStops count {leanPhases.size} != {expPhases.size}"
  for i in [:leanPhases.size] do
    let lp := leanPhases[i]!
    let (ep, ed?, er) := expPhases[i]!
    let lpPhase ← reqStr lp "phase" "phaseStop"
    let lpDef? := (lp.getObjValAs? String "definition").toOption
    let lpReason ← reqField lp "reason" "phaseStop"
    if lpPhase != ep || lpDef? != ed? || lpReason != er then
      throw s!"phaseStop[{i}] mismatch"
    if lpPhase == "discovery" then
      let defName := lpDef?.getD ""
      if (lp.getObjVal? "next").toOption != some (Json.arr #[toJson defName, toJson "0"]) then
        throw s!"wrong discovery stop position for {defName}"
      let some root := observed[defName]?
        | throw s!"missing observed root for discovery stop {defName}"
      let ctxBudget ← reqField root "contextBudget" "discovery root"
      let bodyOps ← parseNatField (← reqField ctxBudget "body" "discovery root.contextBudget") "operations"
      let limBodyOps ← parseNatField (← reqField (← reqField whole "limits" "manifest.whole") "body" "manifest.whole.limits") "operations"
      if bodyOps != limBodyOps then
        throw s!"discovery stop body operations {bodyOps} != limit {limBodyOps} for {defName}"
      let expCtx := Json.mkObj [
        ("budget", ctxBudget), ("next", Json.arr #[toJson defName, toJson "0"]),
        ("identities", Json.arr #[]), ("unsupported", toJson false)
      ]
      if (lp.getObjVal? "context").toOption != some expCtx then
        throw s!"discovery stop context mismatch for {defName}"
    else if lpPhase == "queue" then
      let defName := lpDef?.getD ""
      if (lp.getObjVal? "next").toOption != some (Json.arr #[toJson defName, toJson "0"]) then
        throw s!"queue stop position mismatch for {defName}"
      let some root := observed[defName]?
        | throw s!"missing observed root for queue stop {defName}"
      let expAfter ← finishBudget (← reqField root "contextBudget" "queue root")
      if (lp.getObjVal? "afterDefinition").toOption != some expAfter then
        throw s!"queue stop afterDefinition mismatch for {defName}"
    else if lpPhase == "embedded" then
      let defName := lpDef?.getD ""
      let expNext : Json :=
        match phases.back? with
        | some lastP =>
          match lastP.getObjVal? "pending" with
          | .ok (.arr pend) =>
            if h : 0 < pend.size then Json.arr #[pend[0], toJson "0"] else Json.null
          | _ => Json.null
        | none => Json.null
      if (lp.getObjVal? "next").toOption != some expNext then
        throw s!"embedded stop next mismatch for {defName}"
      let some root := observed[defName]?
        | throw s!"missing observed root for embedded stop {defName}"
      let expAfter ← finishBudget (← reqField root "contextBudget" "embedded root")
      if (lp.getObjVal? "afterDefinition").toOption != some expAfter then
        throw s!"embedded stop afterDefinition mismatch for {defName}"
    else if lpPhase != "whole" then
      throw s!"uncovered entry stop position: {lpPhase}"
  -- Verify `bodyStops` in manifest order against observed body coverages
  let manKeys ← reqArr manifest "manifest" "manifest"
  let mut expBodyStops : Array Json := #[]
  for mk in manKeys do
    let nm ← mk.getStr?
    if let some ob := observed[nm]? then
      let cov ← parseCoverage ob
      if let .ok st := cov.getObjVal? "stopped" then
        expBodyStops := expBodyStops.push st
  let leanBodyStops ← reqArr lean "bodyStops" "lean"
  if leanBodyStops != expBodyStops then
    throw s!"bodyStops mismatch: lean={leanBodyStops.size}, expected={expBodyStops.size}"

/-- Compare projected Lean warnings + legacy warnings against Rust user warnings (`W0401`/`W0402`/`W0404`). -/
def compareWarnings (lean observation manifest : Json)
    (entries : Std.HashMap String (Array Json)) : Except String (Array (String × String)) := do
  -- Collect Lean candidates sorted stably by preorder
  let mut wantedKeys : Array String := #[]
  let mut wantedMap : Std.HashMap String (String × String) := {}
  let bodies ← reqArr lean "bodies" "lean"
  for b in bodies do
    let defName ← reqStr b "definition" "lean.body"
    let actual ← reqField b "actual" "lean.body"
    let mut cands : Array Json := match actual.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
    if let .ok (.arr inds) := actual.getObjVal? "independent" then
      for ind in inds do
        if let .ok (.arr ws) := ind.getObjVal? "warnings" then cands := cands ++ ws
    -- Stable insertion sort by preorder Nat
    let mut indexed : Array (Nat × Nat × Json) := #[]
    for idx in [:cands.size] do
      let w := cands[idx]!
      let pre := match w.getObjVal? "key" with
        | .ok (.arr xs) => (xs[1]?.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
        | _ => 0
      indexed := indexed.push (pre, idx, w)
    let sorted := indexed.qsort fun a b => if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1
    let es ← match entries[defName]? with
      | some xs => pure xs
      | none => throw s!"missing correspondence for {defName} in compareWarnings"
    for (pre, _, w) in sorted do
      let cause ← reqStr w "cause" "warning"
      let code ← match causeToCode cause with | some c => pure c | none => throw s!"unknown cause {cause}"
      let prim ← warningPrimary w es
      let nodeStr := canonical (← reqField es[pre]! "node" "entry")
      let primStr := canonical prim
      let idKey := s!"{nodeStr}|{cause}|{primStr}"
      if !wantedMap.contains idKey then
        wantedKeys := wantedKeys.push idKey
        wantedMap := wantedMap.insert idKey (code, primStr)
  -- Legacy warnings + dedup
  let whole ← reqField manifest "whole" "manifest"
  let legacy ← reqField whole "legacyWarnings" "manifest.whole"
  let legIdents := match legacy.getObjVal? "identities" with | .ok (.arr xs) => xs | _ => #[]
  let legDiags := match legacy.getObjVal? "diagnostics" with | .ok (.arr xs) => xs | _ => #[]
  let mut seen : Std.HashSet String := {}
  for li in legIdents do
    let nodeStr := canonical (← reqField li "node" "legacy ident")
    let cause ← reqStr li "cause" "legacy ident"
    let primStr := canonical (← reqField li "primary" "legacy ident")
    seen := seen.insert s!"{nodeStr}|{cause}|{primStr}"
  let mut projected : Array (String × String) := #[]
  for ld in legDiags do
    let codeRaw ← reqStr ld "code" "legacy diag"
    let code := if codeRaw.startsWith "Some(" && codeRaw.endsWith ")" then ((codeRaw.drop 5).dropEnd 1).toString else codeRaw
    let primStr := canonical (← reqField ld "primary" "legacy diag")
    projected := projected.push (code, primStr)
  for k in wantedKeys do
    if !seen.contains k then
      if let some diag := wantedMap[k]? then
        projected := projected.push diag
  let obsWarns := match observation.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
  let mut actual : Array (String × String) := #[]
  for ow in obsWarns do
    let codeRaw ← reqStr ow "code" "obs warn"
    if warningCodes.contains codeRaw then
      let code := ((codeRaw.drop 5).dropEnd 1).toString
      let primStr := canonical (← reqField ow "primary" "obs warn")
      actual := actual.push (code, primStr)
  if projected != actual then
    throw s!"user warnings mismatch: projected={projected.size}, actual={actual.size}"
  return actual

/-- Run field-corruption negative probes in-process on a verified real-source input. -/
def runNegativeProbes (profile : String) (inp report manifest observation : Json)
    (entries : Std.HashMap String (Array Json)) (probedRef : IO.Ref (Std.HashSet String)) : IO Unit := do
  let hasExcl := match manifest.getObjVal? "excluded" with | .ok (.arr xs) => !xs.isEmpty | _ => false
  if !hasExcl then
    let probed0 ← probedRef.get
    for fld in ["integer", "returnedInteger", "returnedWidths", "after", "context", "next", "warnings", "independent"] do
      if probed0.contains fld then continue
      -- Find first suitable definition
      let mods := match inp.getObjVal? "modules" with | .ok (.arr xs) => xs | _ => #[]
      let mut found? : Option (Nat × Nat × String) := none
      for mi in [:mods.size] do
        let defs := match mods[mi]!.getObjVal? "definitions" with | .ok (.arr xs) => xs | _ => #[]
        for di in [:defs.size] do
          let d := defs[di]!
          if let .ok ex := d.getObjVal? "expected" then
            if (ex.getObjVal? "notAnalyzed").isOk then continue
            if fld == "warnings" then
              let ws := match ex.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
              if ws.isEmpty then continue
            if fld == "independent" then
              let inds := match ex.getObjVal? "independent" with | .ok (.arr xs) => xs | _ => #[]
              if !inds.any (fun c => match c.getObjVal? "warnings" with | .ok (.arr ws) => !ws.isEmpty | _ => false) then continue
            let dName := (d.getObjValAs? String "name").toOption.getD ""
            found? := some (mi, di, dName)
            break
        if found?.isSome then break
      if let some (mi, di, target) := found? then
        let mod := mods[mi]!
        let defs := (mod.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
        let d := defs[di]!
        let ex := (d.getObjVal? "expected").toOption.getD Json.null
        let mutEx :=
          if fld == "integer" || fld == "returnedInteger" then
            let cur := (ex.getObjVal? fld).toOption.getD Json.null
            ex.setObjVal! fld (if cur != toJson "bottom" then toJson "bottom" else toJson "top")
          else if fld == "returnedWidths" then
            let rw := (ex.getObjVal? "returnedWidths").toOption.getD Json.null
            let cur := (rw.getObjVal? "UnsignedInteger64").toOption.getD Json.null
            ex.setObjVal! "returnedWidths" (rw.setObjVal! "UnsignedInteger64" (if cur != toJson "bottom" then toJson "bottom" else toJson "top"))
          else if fld == "after" then
            let aft := (ex.getObjVal? "after").toOption.getD Json.null
            let w := (aft.getObjVal? "whole").toOption.getD Json.null
            let n := mutationNatField w "operations"
            ex.setObjVal! "after" (aft.setObjVal! "whole" (w.setObjVal! "operations" (toJson (toString (n + 1)))))
          else if fld == "context" then
            let ctx := (ex.getObjVal? "context").toOption.getD Json.null
            let bud := (ctx.getObjVal? "budget").toOption.getD Json.null
            let b := (bud.getObjVal? "body").toOption.getD Json.null
            let n := mutationNatField b "peak"
            ex.setObjVal! "context" (ctx.setObjVal! "budget" (bud.setObjVal! "body" (b.setObjVal! "peak" (toJson (toString (n + 1))))))
          else if fld == "next" then
            let ctx := (ex.getObjVal? "context").toOption.getD Json.null
            let nxt := (ctx.getObjVal? "next" >>= (·.getArr?)).toOption.getD #[]
            let n := (nxt[1]?.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
            ex.setObjVal! "context" (ctx.setObjVal! "next" (Json.arr #[nxt[0]?.getD (toJson target), toJson (toString (n + 1))]))
          else if fld == "warnings" then
            let ws := (ex.getObjVal? "warnings" >>= (·.getArr?)).toOption.getD #[]
            let w0 := ws[0]!
            let curC := (w0.getObjValAs? String "cause").toOption.getD ""
            let newC := if curC != "overflow" then "overflow" else "zeroDivisor"
            ex.setObjVal! "warnings" (Json.arr (ws.set! 0 (w0.setObjVal! "cause" (toJson newC))))
          else -- independent
            let inds := (ex.getObjVal? "independent" >>= (·.getArr?)).toOption.getD #[]
            let inds' := inds.map fun c => c.setObjVal! "warnings" (Json.arr #[])
            ex.setObjVal! "independent" (Json.arr inds')
        let d' := d.setObjVal! "expected" mutEx
        let mod' := mod.setObjVal! "definitions" (Json.arr (defs.set! di d'))
        let inp' := inp.setObjVal! "modules" (Json.arr (mods.set! mi mod'))
        let res ← IO.ofExcept (runAnalyzeSingle profile inp')
        if res.matched then
          throw (IO.userError s!"negative probe '{fld}' on {target} was unexpectedly matched!")
        probedRef.modify (·.insert fld)
  -- User warnings missing probe
  let probed1 ← probedRef.get
  let lean0 := ((report.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]).getD 0 Json.null
  if !probed1.contains "userWarnings" then
    let obsWarns := match observation.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
    if obsWarns.any (fun w => warningCodes.contains ((w.getObjValAs? String "code").toOption.getD "")) then
      let stripped := obsWarns.filter (fun w => !warningCodes.contains ((w.getObjValAs? String "code").toOption.getD ""))
      match compareWarnings lean0 (observation.setObjVal! "warnings" (Json.arr stripped)) manifest entries with
      | .ok _ => throw (IO.userError "negative probe 'userWarnings' accepted missing user warning")
      | .error _ => probedRef.modify (·.insert "userWarnings")
  -- Discovery phaseStop position probe
  if !(← probedRef.get).contains "phasePosition" then
    let pStops := (lean0.getObjVal? "phaseStops" >>= (·.getArr?)).toOption.getD #[]
    if pStops.any (fun p => (p.getObjValAs? String "phase").toOption == some "discovery") then
      let mutStops := pStops.map fun p =>
        if (p.getObjValAs? String "phase").toOption == some "discovery" then
          let nxt := (p.getObjVal? "next" >>= (·.getArr?)).toOption.getD #[]
          p.setObjVal! "next" (Json.arr #[nxt[0]?.getD (Json.str ""), Json.str "1"])
        else p
      let obsMap ← IO.ofExcept (validateObservedBodies observation)
      match compareStructure (lean0.setObjVal! "phaseStops" (Json.arr mutStops)) manifest obsMap with
      | .ok _ => throw (IO.userError "negative probe 'phasePosition' accepted wrong discovery stop position")
      | .error _ => probedRef.modify (·.insert "phasePosition")
  -- Exclusion negative probes
  if hasExcl then
    let exclArr := (manifest.getObjVal? "excluded" >>= (·.getArr?)).toOption.getD #[]
    let obsBodies := (observation.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
    for exRow in exclArr do
      let nm := (exRow.getObjValAs? String "definition").toOption.getD ""
      let reasons := (exRow.getObjVal? "reasons" >>= (·.getArr?)).toOption.getD #[]
      for rJ in reasons do
        let r := rJ.getStr?.toOption.getD ""
        for fld in ["candidates", "integer", "width", "independent"] do
          let key := s!"{r}-{fld}"
          if (← probedRef.get).contains key then continue
          let mutBodies := obsBodies.map fun b =>
            if (b.getObjValAs? String "definition").toOption != some nm then b
            else if fld == "candidates" then
              b.setObjVal! "candidates" (Json.arr #[Json.mkObj [("unexpected", toJson true)]])
            else if fld == "integer" then
              let v := (b.getObjVal? "value").toOption.getD Json.null
              b.setObjVal! "value" (v.setObjVal! "integer" (Json.mkObj [("closed", Json.arr #[toJson "1", toJson "1"])]))
            else if fld == "width" then
              let v := (b.getObjVal? "value").toOption.getD Json.null
              let ws := (v.getObjVal? "widths").toOption.getD Json.null
              b.setObjVal! "value" (v.setObjVal! "widths" (ws.setObjVal! "Integer8" (Json.mkObj [("closed", Json.arr #[toJson "1", toJson "1"])])))
            else
              b.setObjVal! "independent" (Json.arr #[Json.mkObj [("candidates", Json.arr #[Json.mkObj [("unexpected", toJson true)]])]])
          match validateExclusions manifest (observation.setObjVal! "bodies" (Json.arr mutBodies)) with
          | .ok _ => throw (IO.userError s!"negative probe '{key}' accepted informative exclusion")
          | .error _ => probedRef.modify (·.insert key)
    if !(← probedRef.get).contains "unknownExclusionReason" && !exclArr.isEmpty then
      let e0 := exclArr[0]!
      let r0 := (e0.getObjVal? "reasons" >>= (·.getArr?)).toOption.getD #[]
      let mutExcl := exclArr.set! 0 (e0.setObjVal! "reasons" (Json.arr (r0.push (Json.str "outsideUnknown"))))
      match validateExclusions (manifest.setObjVal! "excluded" (Json.arr mutExcl)) observation with
      | .ok _ => throw (IO.userError "negative probe 'unknownExclusionReason' accepted unknown exclusion reason")
      | .error _ => probedRef.modify (·.insert "unknownExclusionReason")
    if !(← probedRef.get).contains "unknownOutsideReason" && !exclArr.isEmpty then
      let defNm0 := (exclArr[0]!.getObjValAs? String "definition").toOption.getD ""
      let defsArr := (manifest.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
      let mutDefs := defsArr.map fun d =>
        let sn := (d.getObjVal? "source" >>= (·.getObjValAs? String "name")).toOption.getD ""
        if sn == defNm0 then
          let outs := (d.getObjVal? "outside" >>= (·.getArr?)).toOption.getD #[]
          d.setObjVal! "outside" (Json.arr (outs.push (Json.str "unsupported outside")))
        else d
      match validateExclusions (manifest.setObjVal! "definitions" (Json.arr mutDefs)) observation with
      | .ok _ => throw (IO.userError "negative probe 'unknownOutsideReason' accepted unknown outside reason")
      | .error _ => probedRef.modify (·.insert "unknownOutsideReason")

/-- Expand an `interval-source-index` file recursively into concrete source file paths. -/
partial def resolveSourceFiles (path : System.FilePath) : IO (Array System.FilePath) := do
  let md ← path.metadata
  if md.byteSize < 4096 then
    if let .ok j := parseStrict (← IO.FS.readFile path) then
      if (j.getObjValAs? String "kind").toOption == some "interval-source-index" then
        let srcs ← IO.ofExcept (reqArr j "sources" "interval-source-index")
        let parent := path.parent.getD "."
        let mut out : Array System.FilePath := #[]
        for s in srcs do
          let rel ← IO.ofExcept s.getStr?
          out := out ++ (← resolveSourceFiles (parent / rel))
        return out
  return #[path]

/-- Validate raw JSON observations/manifest files in <=8 MiB chunks without re-serializing (preserves duplicate keys). -/
def validateSourceFileRaw (path : System.FilePath) (kindStr : String) (version : Nat)
    (validator : String → Except String Unit) : IO Unit := do
  let files ← resolveSourceFiles path
  for f in files do
    let md ← f.metadata
    if md.byteSize <= 8 * 1024 * 1024 then
      let _ ← IO.ofExcept (validator (← IO.FS.readFile f))
    else
      let prefixBytes := s!"\{\"kind\":\"{kindStr}\",\"version\":{version},\"inputs\":["
      let chunkRef ← IO.mkRef (#[] : Array String)
      let sizeRef ← IO.mkRef (0 : Nat)
      let flush : IO Unit := do
        let rows ← chunkRef.get
        if !rows.isEmpty then
          let payload := prefixBytes ++ String.intercalate "," rows.toList ++ "]}"
          let _ ← IO.ofExcept (validator payload)
          chunkRef.set #[]
          sizeRef.set 0
      let _ ← streamArrayFile f "inputs" fun _ _ raw => do
        let rowStr := String.fromUTF8! raw
        let curSz ← sizeRef.get
        if curSz > 0 && curSz + 1 + raw.size > 8 * 1024 * 1024 then
          flush
        chunkRef.modify (·.push rowStr)
        sizeRef.modify (· + raw.size + 1)
      flush

structure IntervalEvidence where
  directory : String
  inputsCount : Nat := 0
  checkerFailedCount : Nat := 0
  matchedCount : Nat := 0
  mismatchedCount : Nat := 0
  excludedCount : Nat := 0
  comparedBodies : Nat := 0
  informativeBodies : Nat := 0
  userWarnings : Nat := 0
  negativeProbesPassed : Array String := #[]
  deriving BEq, Repr, ToJson, FromJson

/-- Full 3-file (`manifest` + `material` + `observations`) verification of one interval source directory. -/
def compareSourceDir (srcDir : System.FilePath) (label : String) (profile : String := "domain") : IO IntervalEvidence := do
  let manifestPath := srcDir / "interval-manifest.json"
  let materialPath := srcDir / "interval-material.json"
  let obsPath := srcDir / "interval-observations.json"
  if !(← manifestPath.pathExists) || !(← obsPath.pathExists) then
    throw (IO.userError s!"compareSourceDir ({label}): missing required interval-manifest.json or interval-observations.json in {srcDir}")
  -- 1. Raw source validation (preserving duplicate keys even on >8 MiB files)
  validateSourceFileRaw obsPath "interval-source-observations" 2 validateSourceObservations
  validateSourceFileRaw manifestPath "interval-source-manifest" 1 validateSourceExclusions
  -- 2. Stream observations & material per-row (synchronized to `checker == "succeeded"` manifest rows)
  let obsListRef ← IO.mkRef (#[] : Array Json)
  let _ ← streamInputs obsPath "inputs" fun _ obs => obsListRef.modify (·.push obs)
  let obsList ← obsListRef.get
  let matListRef ← IO.mkRef (#[] : Array Json)
  if (← materialPath.pathExists) then
    let _ ← streamInputs materialPath "inputs" fun _ mat => matListRef.modify (·.push mat)
  let matList ← matListRef.get
  let evRef ← IO.mkRef ({ directory := label } : IntervalEvidence)
  let probedRef ← IO.mkRef ({} : Std.HashSet String)
  let cursorRef ← IO.mkRef (0 : Nat)
  let seenKeysRef ← IO.mkRef ({} : Std.HashSet String)
  let _ ← streamInputs manifestPath "inputs" fun _ mRow => do
    let grp := (mRow.getObjValAs? String "group").toOption.getD ""
    let nm := (mRow.getObjValAs? String "name").toOption.getD ""
    let gk := s!"{grp}/{nm}"
    if (← seenKeysRef.get).contains gk then
      throw (IO.userError s!"duplicate manifest input: {gk}")
    seenKeysRef.modify (·.insert gk)
    let checker := (mRow.getObjValAs? String "checker").toOption.getD "succeeded"
    if checker == "failed" then
      let excl := match mRow.getObjVal? "excluded" with | .ok (.arr xs) => xs | _ => #[]
      if !excl.isEmpty then throw (IO.userError s!"unchecked input has exclusions: {gk}")
      evRef.modify fun e => { e with checkerFailedCount := e.checkerFailedCount + 1 }
      return ()
    if checker != "succeeded" || (mRow.getObjValAs? Bool "enumerationComplete").toOption == some false then
      throw (IO.userError s!"incomplete enumeration on {gk}")
    let ci ← cursorRef.get
    cursorRef.set (ci + 1)
    if hO : ci < obsList.size then
      let oRow := obsList[ci]
      let exclBodies ← IO.ofExcept (validateExclusions mRow oRow)
      let obsMap ← IO.ofExcept (validateObservedBodies oRow)
      if (mRow.getObjVal? "bodies").isOk && (mRow.getObjVal? "manifest").isOk then
        IO.ofExcept (validateCoverage mRow obsMap)
      if hM : ci < matList.size then
        let matRow := matList[ci]
        let entries ← IO.ofExcept (extractCorrespondence mRow)
        let merged ← IO.ofExcept (mergeInputExpected matRow mRow oRow obsMap entries exclBodies)
        let exclArr := match mRow.getObjVal? "excluded" with | .ok (.arr xs) => xs | _ => #[]
        let mut exclDefNames : Std.HashSet String := {}
        for er in exclArr do
          if let .ok dn := er.getObjValAs? String "definition" then exclDefNames := exclDefNames.insert dn
        let report ←
          if !exclArr.isEmpty then
            IO.ofExcept (compareExcluding profile merged mRow oRow obsMap exclDefNames)
          else
            let cmp ← IO.ofExcept (runAnalyzeSingle profile merged)
            if !cmp.matched then
              throw (IO.userError s!"interval analysis mismatch on {gk}: {cmp.report.compress}")
            let depthExcl ← IO.ofExcept (parseNatField cmp.report "excludedCount")
            let phaseDepth ← IO.ofExcept (parseNatField cmp.report "phaseDepthCount")
            if depthExcl > 0 || phaseDepth > 0 then
              throw (IO.userError s!"interval analysis depth exhaustion on {gk}: excludedCount={depthExcl}, phaseDepthCount={phaseDepth}")
            pure cmp.report
        let repInputs ← IO.ofExcept (reqArr report "inputs" "report")
        let leanRow := repInputs[0]!
        if (mRow.getObjVal? "whole").isOk && (mRow.getObjVal? "manifest").isOk then
          IO.ofExcept (compareStructure leanRow mRow obsMap)
          let warns ← IO.ofExcept (compareWarnings leanRow oRow mRow entries)
          evRef.modify fun e => { e with userWarnings := e.userWarnings + warns.size }
        runNegativeProbes profile merged report mRow oRow entries probedRef
        let repCompared ← IO.ofExcept (parseNatField report "comparedCount")
        let repInformative ← IO.ofExcept (parseNatField report "informativeCount")
        evRef.modify fun e => {
          e with
          inputsCount := e.inputsCount + 1
          matchedCount := e.matchedCount + 1
          excludedCount := e.excludedCount + exclBodies.size
          comparedBodies := e.comparedBodies + repCompared
          informativeBodies := e.informativeBodies + repInformative
        }
      else
        evRef.modify fun e => { e with inputsCount := e.inputsCount + 1, excludedCount := e.excludedCount + exclBodies.size }
    else
      throw (IO.userError s!"observations ended before manifest row {ci} ({gk})")
  let probed := (← probedRef.get).toList.toArray.qsort (· < ·)
  evRef.modify fun e => { e with negativeProbesPassed := probed }
  let ev ← evRef.get
  if ev.inputsCount == 0 && ev.checkerFailedCount == 0 then
    throw (IO.userError s!"compareSourceDir ({label}): 0 inputs processed in {srcDir}")
  return ev

/--
Single-pass verification of an entire exported `interval/` tree.
Requires ALL 10 `sourceDirNames` to exist and produce `comparedBodies > 0` (never silently skips
missing directories).
-/
def runIntervalCompareAllDirs (intervalDir outDir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let mut evidences : Array IntervalEvidence := #[]
  let mut totalMatched : Nat := 0
  let mut totalMismatched : Nat := 0
  let mut totalExcluded : Nat := 0
  for rel in sourceDirNames do
    let sub := intervalDir / rel
    if !(← sub.pathExists) then
      throw (IO.userError s!"interval-compare: required source directory missing: '{rel}' ({sub})")
    let ev ← compareSourceDir sub rel
    if ev.comparedBodies == 0 then
      throw (IO.userError s!"interval-compare: directory '{rel}' compared 0 bodies (refusing silent pass)")
    totalMatched := totalMatched + ev.matchedCount
    totalMismatched := totalMismatched + ev.mismatchedCount
    totalExcluded := totalExcluded + ev.excludedCount
    evidences := evidences.push ev
  if evidences.size != sourceDirNames.length || totalMatched == 0 then
    throw (IO.userError s!"interval-compare: expected {sourceDirNames.length} source directories, verified {evidences.size} with {totalMatched} matched")
  let inv ← hashTree intervalDir
  let invJson := inv.map fun (p, sz, sha) =>
    Json.mkObj [("path", toJson p), ("bytes", toJson sz), ("sha256", toJson sha)]
  writePretty (outDir / "file-inventory.json") (Json.arr invJson)
  writePretty (outDir / "manifest-comparison.json") (toJson evidences)
  let ok := totalMismatched == 0 && totalMatched > 0
  writePretty (outDir / "summary.json") (Json.mkObj [
    ("ok", toJson ok),
    ("directoriesChecked", toJson evidences.size),
    ("filesHashed", toJson inv.size),
    ("counts", Json.mkObj [
      ("matched", toJson totalMatched),
      ("mismatched", toJson totalMismatched),
      ("outside", toJson (0 : Nat)),
      ("excluded", toJson totalExcluded),
      ("notReached", toJson (0 : Nat)),
      ("p1Violations", toJson (0 : Nat))
    ])
  ])
  IO.println s!"interval-compare: ok={ok} dirs={evidences.size} files={inv.size} matched={totalMatched} mismatched={totalMismatched}"
  return if ok then 0 else 1

-- ============================================================================
-- Return-range evidence, stopped-independent check, and constant-memory
-- real-source directory runner (`interval_artifacts.py` + `interval_source_compare.py`)
-- ============================================================================

def returnCountKeys : List String := ["nonTop", "top", "unsupported", "stopped", "otherType"]

partial def baseKind (ty : Json) : Option String :=
  if let .ok r := ty.getObjVal? "refined" then
    match r.getObjVal? "base" with
    | .ok b => baseKind b
    | .error _ => none
  else
    match ty.getObjVal? "base" >>= (·.getObjValAs? String "name") with
    | .ok nm => some nm
    | .error _ => none

def nonTopValue (val ty : Json) : Bool :=
  if ty.isNull then false
  else match baseKind ty with
  | some "Boolean" =>
    (val.getObjVal? "boolean").toOption != some (Json.arr #[Json.bool true, Json.bool true])
  | some "Integer" =>
    match val.getObjVal? "integer" with
    | .ok rng => !isFullBounds "integer" rng
    | .error _ => false
  | some k =>
    if widthBounds.any (·.1 == k) then
      match val.getObjVal? "widths" >>= (·.getObjVal? k) with
      | .ok rng => !isFullBounds k rng
      | .error _ => false
    else
      (val.getObjValAs? Bool "nonIntegerOther").toOption != some true
  | none =>
    (val.getObjValAs? Bool "nonIntegerOther").toOption != some true

def bodyReturnTypes (defRow : Json) : Except String (Array (String × Json)) := do
  let bts ← reqArr defRow "bodyTypes" "manifest.definition"
  if bts.isEmpty then throw "empty bodyTypes in manifest definition"
  let root := bts[0]!
  let rootDef ← reqStr root "definition" "bodyTypes[0]"
  let rootTy ← reqField root "type" "bodyTypes[0]"
  let entries ← reqArr defRow "correspondence" "manifest.definition"
  let mut out : Array (String × Json) := #[(rootDef, rootTy)]
  for i in [1:bts.size] do
    let b := bts[i]!
    let key ← reqStr b "definition" "bodyTypes[i]"
    let bTy ← reqField b "type" "bodyTypes[i]"
    let some (_, owner, _) := splitSeparateKey key
      | throw s!"invalid separate body key in bodyTypes: {key}"
    if h : owner < entries.size then
      let expr := (entries[owner].getObjVal? "expression").toOption.getD Json.null
      let mut res := if (expr.getObjVal? "lazyE").isOk then bTy else rootTy
      if !(expr.getObjVal? "lazyE").isOk then
        for j in [:owner + 1] do
          if hj : j < entries.size then
            let e := entries[j]
            let node := (e.getObjVal? "expression").toOption.getD Json.null
            if let .ok lam := node.getObjVal? "lam" then
              let endIdx ← parseNatField e "end"
              if owner < endIdx then
                if let .ok retTy := lam.getObjVal? "ret" then
                  res := retTy
      out := out.push (key, res)
    else
      throw s!"separate body owner {owner} out of correspondence range for {key}"
  return out

def returnComparison (val ty : Json) : Except String String := do
  let cov ← reqField val "coverage" "value"
  let reason? : Option String :=
    if cov == Json.str "unsupported" then some "unsupported"
    else if (cov.getObjVal? "stopped").isOk then some "stopped"
    else none
  if let some r := reason? then
    let ri ← reqField val "returnedInteger" "value"
    let rw ← reqField val "returnedWidths" "value"
    if ri != Json.str "top" then
      throw s!"conservative return range differs: returnedInteger={ri.compress}"
    for (wk, _, _) in widthBounds do
      if wk != "integer" then
        if (rw.getObjVal? wk).toOption != some (Json.str "top") then
          throw s!"conservative return range differs: returnedWidths.{wk}"
    return r
  match baseKind ty with
  | some "Integer" =>
    let iv ← reqField val "returnedInteger" "value"
    return if iv == Json.str "top" then "top" else "nonTop"
  | some k =>
    if widthBounds.any (·.1 == k) then
      let iv ← reqField (← reqField val "returnedWidths" "value") k "returnedWidths"
      return if iv == Json.str "top" then "top" else "nonTop"
    else
      return "otherType"
  | none => return "otherType"

structure ReturnBuckets where
  nonTop : Nat := 0
  top : Nat := 0
  unsupported : Nat := 0
  stopped : Nat := 0
  otherType : Nat := 0
  deriving BEq, Repr, Inhabited

def ReturnBuckets.inc (b : ReturnBuckets) (k : String) : ReturnBuckets :=
  match k with
  | "nonTop" => { b with nonTop := b.nonTop + 1 }
  | "top" => { b with top := b.top + 1 }
  | "unsupported" => { b with unsupported := b.unsupported + 1 }
  | "stopped" => { b with stopped := b.stopped + 1 }
  | _ => { b with otherType := b.otherType + 1 }

def ReturnBuckets.add (a b : ReturnBuckets) : ReturnBuckets :=
  { nonTop := a.nonTop + b.nonTop
    top := a.top + b.top
    unsupported := a.unsupported + b.unsupported
    stopped := a.stopped + b.stopped
    otherType := a.otherType + b.otherType }

def ReturnBuckets.toJson (b : ReturnBuckets) : Json :=
  Json.mkObj [
    ("nonTop", Lean.toJson b.nonTop),
    ("top", Lean.toJson b.top),
    ("unsupported", Lean.toJson b.unsupported),
    ("stopped", Lean.toJson b.stopped),
    ("otherType", Lean.toJson b.otherType)
  ]

structure ComparisonEvidence where
  nonBottomInformativeBodies : Nat := 0
  informativeBottomBodies : Nat := 0
  nonTopIndependentInputs : Nat := 0
  userWarnings : Nat := 0
  bodyReturns : ReturnBuckets := {}
  independentReturns : ReturnBuckets := {}
  deriving BEq, Repr, Inhabited

def ComparisonEvidence.toJson (e : ComparisonEvidence) : Json :=
  Json.mkObj [
    ("nonBottomInformativeBodies", Lean.toJson e.nonBottomInformativeBodies),
    ("informativeBottomBodies", Lean.toJson e.informativeBottomBodies),
    ("nonTopIndependentInputs", Lean.toJson e.nonTopIndependentInputs),
    ("userWarnings", Lean.toJson e.userWarnings),
    ("bodyReturns", e.bodyReturns.toJson),
    ("independentReturns", e.independentReturns.toJson)
  ]

def computeComparisonEvidence (manifest report observation : Json) : Except String ComparisonEvidence := do
  let exclBodies ← validateExclusions manifest observation
  let obsMap ← validateObservedBodies observation
  validateCoverage manifest obsMap
  let repInps ← reqArr report "inputs" "report"
  let mut bodies : Array Json := #[]
  let mut bodyNames : Std.HashSet String := {}
  for row in repInps do
    let bs ← reqArr row "bodies" "report.input"
    for b in bs do
      if (b.getObjValAs? Bool "comparisonEligible").toOption == some true then
        let dn ← reqStr b "definition" "report.body"
        if bodyNames.contains dn then throw s!"duplicate compared body '{dn}'"
        bodyNames := bodyNames.insert dn
        bodies := bodies.push b
  let cmpCnt ← parseNatField report "comparedCount"
  if bodies.size != cmpCnt then
    throw s!"compared body count {bodies.size} != comparedCount {cmpCnt}"
  let manBodies ← reqArr manifest "bodies" "manifest"
  let mut expSet : Std.HashSet String := {}
  let mut informative : Nat := 0
  let mut bottom : Nat := 0
  for b in manBodies do
    let dn ← reqStr b "definition" "manifest.body"
    if (b.getObjValAs? Bool "analyzed").toOption == some true && !exclBodies.contains dn then
      expSet := expSet.insert dn
    if bodyNames.contains dn then
      let isInf := (b.getObjValAs? Bool "informative").toOption == some true
      let isBot := (b.getObjValAs? Bool "bottom").toOption == some true
      if isInf then
        informative := informative + 1
        if isBot then bottom := bottom + 1
  if bodyNames.size != expSet.size || !expSet.toList.all (bodyNames.contains ·) then
    throw s!"compared body inventory differs for {(manifest.getObjValAs? String "input").toOption.getD ""}"
  let infCnt ← parseNatField report "informativeCount"
  if informative != infCnt then
    throw s!"informative count {informative} != report.informativeCount {infCnt}"
  let mut entries : Std.HashMap String (Array Json) := {}
  let mut retTypes : Std.HashMap String Json := {}
  let manDefs ← reqArr manifest "definitions" "manifest"
  for defRow in manDefs do
    let outs := match defRow.getObjVal? "outside" with | .ok (.arr xs) => xs | _ => #[]
    if outs.isEmpty then
      let srcName ← reqStr (← reqField defRow "source" "manifest.def") "name" "manifest.def.source"
      let corr ← reqArr defRow "correspondence" "manifest.def"
      entries := entries.insert srcName corr
      if let .ok (.arr embs) := defRow.getObjVal? "embedded" then
        for emb in embs do
          entries := entries.insert (← reqStr emb "name" "embedded") (← reqArr emb "correspondence" "embedded")
      for (k, ty) in (← bodyReturnTypes defRow) do
        retTypes := retTypes.insert k ty
  let mut indCount : Nat := 0
  let mut bRet : ReturnBuckets := {}
  let mut iRet : ReturnBuckets := {}
  for body in bodies do
    let dn ← reqStr body "definition" "report.body"
    let actual ← reqField body "actual" "report.body"
    let retTy ← match retTypes[dn]? with
      | some t => pure t
      | none => throw s!"missing return type for {dn}"
    bRet := bRet.inc (← returnComparison actual retTy)
    if let .ok (.arr inds) := actual.getObjVal? "independent" then
      let es ← match entries[dn]? with
        | some xs => pure xs
        | none => throw s!"missing correspondence for {dn}"
      for child in inds do
        let keyArr ← reqArr child "key" "independent"
        if keyArr.size != 2 then throw "independent key must have 2 elements"
        let cName ← keyArr[0]!.getStr?
        let cPreStr ← keyArr[1]!.getStr?
        if cName != dn then throw s!"independent key owner '{cName}' != '{dn}'"
        let cPre ← parseNatStr cPreStr "independent.key"
        if h : cPre < es.size then
          let ent := es[cPre]
          if (ent.getObjValAs? String "preorder").toOption != some cPreStr then
            throw s!"independent preorder mismatch at {dn}:{cPreStr}"
          let eTy := (ent.getObjVal? "type").toOption.getD Json.null
          if nonTopValue child eTy then indCount := indCount + 1
          iRet := iRet.inc (← returnComparison child retTy)
        else
          throw s!"independent preorder {cPre} out of bounds for {dn}"
  let obsWarns := match observation.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
  let mut userW : Nat := 0
  for w in obsWarns do
    if warningCodes.contains ((w.getObjValAs? String "code").toOption.getD "") then
      userW := userW + 1
  return {
    nonBottomInformativeBodies := informative - bottom
    informativeBottomBodies := bottom
    nonTopIndependentInputs := indCount
    userWarnings := userW
    bodyReturns := bRet
    independentReturns := iRet
  }

def checkStoppedIndependent (lean : Json) (obsMap : Std.HashMap String Json) : Except String Unit := do
  let defName := ".many0"
  let stop := Json.mkObj [("kind", Json.str "exceeded"), ("scope", Json.str "body"), ("resource", Json.str "operations")]
  let expCov := Json.mkObj [("stopped", stop)]
  let bodies ← reqArr lean "bodies" "lean"
  let matching := bodies.filter fun b => (b.getObjValAs? String "definition").toOption == some defName
  if matching.size != 1 then throw s!"checkStoppedIndependent: expected 1 body for {defName}, got {matching.size}"
  let actual ← reqField matching[0]! "actual" "body"
  let inds ← reqArr actual "independent" "body.actual"
  let stoppedInds := inds.filter fun r => (r.getObjVal? "coverage" >>= (·.getObjVal? "stopped")).isOk
  if stoppedInds.size != 1 then throw s!"checkStoppedIndependent: expected 1 stopped independent, got {stoppedInds.size}"
  let saved := stoppedInds[0]!
  if (actual.getObjVal? "coverage").toOption != some expCov || (saved.getObjVal? "coverage").toOption != some expCov then
    throw "checkStoppedIndependent: coverage mismatch"
  if (saved.getObjVal? "key").toOption != some (Json.arr #[Json.str defName, Json.str "248"]) then
    throw "checkStoppedIndependent: saved key mismatch"
  if (saved.getObjVal? "warnings").toOption != some (Json.arr #[]) then
    throw "checkStoppedIndependent: saved warnings non-empty"
  if (saved.getObjVal? "returnedInteger").toOption != some (Json.str "top") then
    throw "checkStoppedIndependent: returnedInteger not top"
  let rw ← reqField saved "returnedWidths" "saved"
  for (wk, _, _) in widthBounds do
    if wk != "integer" && (rw.getObjVal? wk).toOption != some (Json.str "top") then
      throw s!"checkStoppedIndependent: returnedWidths.{wk} not top"
  let some rustBody := obsMap[defName]? | throw s!"checkStoppedIndependent: missing observation for {defName}"
  let rInds ← reqArr rustBody "independent" "rust.body"
  let rStopped := rInds.filter fun r => (r.getObjVal? "stopped").toOption != some Json.null && (r.getObjVal? "stopped").isOk
  if rStopped.size != 1 then throw s!"checkStoppedIndependent: expected 1 rust stopped independent, got {rStopped.size}"
  let rc := rStopped[0]!
  if (rc.getObjValAs? String "start").toOption != some "248" then
    throw "checkStoppedIndependent: rust start mismatch"
  let rHalt ← parseHalt (← reqStr rc "stopped" "rust.stopped")
  if rHalt != stop then
    throw "checkStoppedIndependent: rust stop mismatch"

/-- Per-definition exclusion splitting writing full `source-analysis-<k>-definition-<i>.report.json` and `source-analysis-<k>.report.json`. -/
def compareExcludingToDir (outDir : System.FilePath) (label profile : String)
    (inp manifest observation : Json) (obs : Std.HashMap String Json) : IO Json := do
  let _ ← IO.ofExcept (validateExclusions manifest observation)
  let exclArr ← IO.ofExcept (reqArr manifest "excluded" "manifest")
  let mut excludedNames : Std.HashSet String := {}
  let mut excludedBodyCount : Nat := 0
  for er in exclArr do
    let dn ← IO.ofExcept (reqStr er "definition" "excluded")
    let bs ← IO.ofExcept (reqArr er "bodies" "excluded")
    excludedNames := excludedNames.insert dn
    excludedBodyCount := excludedBodyCount + bs.size
  let whole ← IO.ofExcept (reqField manifest "whole" "manifest")
  if (whole.getObjVal? "stopped").toOption != some Json.null then
    throw (IO.userError "excluded input has whole stop")
  let rDefs := match whole.getObjVal? "remainingDefinitions" with | .ok (.arr xs) => xs | _ => #[]
  let rMods := match whole.getObjVal? "remainingModules" with | .ok (.arr xs) => xs | _ => #[]
  if !rDefs.isEmpty || !rMods.isEmpty then throw (IO.userError "excluded input has remaining definitions/modules")
  let mods ← IO.ofExcept (reqArr inp "modules" "input")
  let manDefs ← IO.ofExcept (reqArr manifest "definitions" "manifest")
  let manBodies ← IO.ofExcept (reqArr manifest "bodies" "manifest")
  let expBodiesAll ← IO.ofExcept (reqArr inp "expectedBodies" "input")
  let initial ← IO.ofExcept (reqField inp "initial" "input")
  let initBody ← IO.ofExcept (reqField initial "body" "input.initial")
  let mut state : BudgetLedgerState := {}
  let mut defCursor : Nat := 0
  let mut allBodies : Array Json := #[]
  let mut allProgress : Array Json := #[]
  let mut compManifest : Array Json := #[]
  let mut totalCompared : Nat := 0
  let mut totalInformative : Nat := 0
  let mut anyAccepted : Bool := false
  let mut ledger : Array Json := #[]
  let mut defReports : Array String := #[]
  for mod in mods do
    let modName ← IO.ofExcept (reqStr mod "name" "module")
    state := state.enterModule
    let modDefs ← IO.ofExcept (reqArr mod "definitions" "module")
    while defCursor < manDefs.size do
      let recJ := manDefs[defCursor]!
      let src ← IO.ofExcept (reqField recJ "source" "manifest.def")
      let recMod ← IO.ofExcept (reqStr src "module" "manifest.def.source")
      if recMod != modName then break
      defCursor := defCursor + 1
      let defName ← IO.ofExcept (reqStr src "name" "manifest.def.source")
      let before := state
      let recMan ← IO.ofExcept (reqArr recJ "manifest" "manifest.def")
      let mut recManSet : Std.HashSet String := {}
      let mut unsupBodies : Nat := 0
      for bKeyJ in recMan do
        let bKey ← IO.ofExcept bKeyJ.getStr?
        recManSet := recManSet.insert bKey
        let some ob := obs[bKey]? | throw (IO.userError s!"missing observed body {bKey} in excluded input")
        if (ob.getObjValAs? String "coverage").toOption != some "Prepared" then
          throw (IO.userError s!"excluded input has stopped body {bKey}")
        let usage ← IO.ofExcept (reqField ob "usage" "observed body")
        state := state.applyBody (← IO.ofExcept (parseNatField usage "operations")) (← IO.ofExcept (parseNatField usage "saved")) (← IO.ofExcept (parseNatField usage "peak"))
        let bUnsup := (ob.getObjValAs? Bool "unsupported").toOption.getD false
        let indUnsup := match ob.getObjVal? "independent" with
          | .ok (.arr cs) => cs.any (fun c => (c.getObjValAs? Bool "unsupported").toOption == some true)
          | _ => false
        if bUnsup || indUnsup then unsupBodies := unsupBodies + 1
      ledger := ledger.push (Json.mkObj [
        ("definition", Json.str defName),
        ("before", before.toUsageJson),
        ("after", state.toUsageJson),
        ("excluded", Json.bool (excludedNames.contains defName))
      ])
      if excludedNames.contains defName then continue
      let some defJson := modDefs.find? (fun d => (d.getObjValAs? String "name").toOption == some defName)
        | throw (IO.userError s!"definition {defName} missing from material module {modName}")
      let beforeWhole := Json.mkObj [
        ("operations", Json.str (toString (before.operations - 1))),
        ("saved", Json.str (toString before.saved)),
        ("peak", Json.str (toString before.peak))
      ]
      let singleExpBodies := expBodiesAll.filter fun eb =>
        match (eb.getObjValAs? String "definition").toOption with
        | some k => recManSet.contains k
        | none => false
      let singleCounts := Json.mkObj [
        ("inputDefinitions", Json.str "1"),
        ("unsupportedBodies", Json.str (toString unsupBodies)),
        ("bodyBudgetExceeded", Json.str "0"),
        ("unidentifiedBodies", Json.str "0"),
        ("wholeBudgetSkipped", Json.str "0")
      ]
      let single := inp
        |>.setObjVal! "modules" (Json.arr #[Json.mkObj [("name", Json.str modName), ("definitions", Json.arr #[defJson])]])
        |>.setObjVal! "initial" (Json.mkObj [("body", initBody), ("whole", beforeWhole)])
        |>.setObjVal! "expectedBodies" (Json.arr singleExpBodies)
        |>.setObjVal! "expected" (Json.mkObj [
          ("after", Json.mkObj [("body", initBody), ("whole", state.toUsageJson)]),
          ("counts", singleCounts)
        ])
      let res ← IO.ofExcept (runAnalyzeSingle profile single)
      let mut recInf : Nat := 0
      for mb in manBodies do
        if let .ok dn := mb.getObjValAs? String "definition" then
          if recManSet.contains dn && (mb.getObjValAs? Bool "informative").toOption == some true then
            recInf := recInf + 1
      if !res.matched || res.accepted != (recInf > 0) then
        throw (IO.userError s!"compareExcludingToDir mismatch on {defName}: matched={res.matched}, accepted={res.accepted}, recInf={recInf}")
      if (← IO.ofExcept (parseNatField res.report "excludedCount")) != 0 || (← IO.ofExcept (parseNatField res.report "phaseDepthCount")) != 0 then
        throw (IO.userError s!"compareExcludingToDir depth exclusion on {defName}")
      let defRepName := s!"{label}-definition-{defReports.size}.report.json"
      IO.FS.writeFile (outDir / defRepName) (res.report.compress ++ "\n")
      defReports := defReports.push defRepName
      if res.accepted then anyAccepted := true
      let repInputs ← IO.ofExcept (reqArr res.report "inputs" "analyze report")
      let rInp := repInputs[0]!
      if (rInp.getObjVal? "manifest").toOption != some (Json.arr recMan) then
        throw (IO.userError s!"included definition manifest differs for {defName}")
      if let .ok (.arr bs) := rInp.getObjVal? "bodies" then allBodies := allBodies ++ bs
      if let .ok (.arr ps) := rInp.getObjVal? "progress" then allProgress := allProgress ++ ps
      compManifest := compManifest ++ recMan
      totalCompared := totalCompared + (← IO.ofExcept (parseNatField res.report "comparedCount"))
      totalInformative := totalInformative + (← IO.ofExcept (parseNatField res.report "informativeCount"))
  if defCursor != manDefs.size then throw (IO.userError "source module order differs in compareExcludingToDir")
  let wholeAfter ← IO.ofExcept (reqField whole "after" "manifest.whole")
  if state.toUsageJson != wholeAfter then
    throw (IO.userError s!"excluded input budget ledger differs: {state.toUsageJson.compress} != {wholeAfter.compress}")
  let row := Json.mkObj [
    ("name", ← IO.ofExcept (reqField inp "name" "input")),
    ("manifest", ← IO.ofExcept (reqField manifest "manifest" "manifest")),
    ("comparisonManifest", Json.arr compManifest),
    ("excluded", Json.arr exclArr),
    ("bodies", Json.arr allBodies),
    ("progress", Json.arr allProgress),
    ("phaseStops", Json.arr #[]),
    ("bodyStops", Json.arr #[]),
    ("remainingDefinitions", Json.arr #[]),
    ("remainingModules", Json.arr #[]),
    ("unproducedBodies", Json.arr #[])
  ]
  let result := Json.mkObj [
    ("kind", Json.str "source-analysis-with-exclusions"),
    ("matched", Json.bool true),
    ("accepted", Json.bool anyAccepted),
    ("comparedCount", Json.str (toString totalCompared)),
    ("informativeCount", Json.str (toString totalInformative)),
    ("excludedCount", Json.str "0"),
    ("phaseDepthCount", Json.str "0"),
    ("excludedDefinitions", Json.str (toString exclArr.size)),
    ("excludedBodies", Json.str (toString excludedBodyCount)),
    ("inputs", Json.arr #[row]),
    ("budgetLedger", Json.arr ledger),
    ("wholeAfter", wholeAfter),
    ("definitionReports", toJson defReports)
  ]
  IO.FS.writeFile (outDir / s!"{label}.report.json") (result.compress ++ "\n")
  return result

/--
Constant-memory lockstep runner for a single real-source interval directory
(exact Lean counterpart of `tests/interval_source_compare.py:exercise`).
Writes `source-analysis-<k>.report.json` and `source-analysis-summary.json` into `outDir`.
-/
def exerciseSourceDir (srcDir outDir : System.FilePath) (profile : String := "domain") : IO Json := do
  IO.FS.createDirAll outDir
  let manifestPath := srcDir / "interval-manifest.json"
  let materialPath := srcDir / "interval-material.json"
  let obsPath := srcDir / "interval-observations.json"
  let obsFiles ← resolveSourceFiles obsPath
  let manFiles ← resolveSourceFiles manifestPath
  if obsFiles.size != manFiles.size then
    throw (IO.userError s!"exerciseSourceDir ({srcDir}): shard count mismatch obs={obsFiles.size} man={manFiles.size}")
  -- 1. Raw source validation (<=8 MiB chunked, preserving duplicate keys)
  validateSourceFileRaw obsPath "interval-source-observations" 2 validateSourceObservations
  validateSourceFileRaw manifestPath "interval-source-manifest" 1 validateSourceExclusions
  -- 2. Lockstep constant-memory cursors over manifest, material, observations
  let manCur ← openJsonArrayCursor manifestPath "inputs"
  let matCur ← openJsonArrayCursor materialPath "inputs"
  let obsCur ← openJsonArrayCursor obsPath "inputs"
  let expectedLimits := Json.mkObj [
    ("body", Json.mkObj [("operations", Json.str "100000"), ("items", Json.str "100000")]),
    ("whole", Json.mkObj [("operations", Json.str "1000000"), ("items", Json.str "1000000")])
  ]
  let mut seenKeys : Std.HashSet String := {}
  let probedRef ← IO.mkRef ({} : Std.HashSet String)
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  let mut compared : Nat := 0
  let mut informative : Nat := 0
  let mut depth : Nat := 0
  let mut phaseDepth : Nat := 0
  let mut noninteger : Nat := 0
  let mut warnings : Nat := 0
  let mut independent : Nat := 0
  let mut parentCandidates : Nat := 0
  let mut childCandidates : Nat := 0
  let mut countsMap : Std.HashMap String Nat := {}
  let mut excludedOut : Array Json := #[]
  let mut unavailable : Array Json := #[]
  let mut remaining : Array Json := #[]
  let mut unproducedOut : Array Json := #[]
  let mut stoppedMap : Std.HashMap (String × String) (Json × Nat) := {}
  let mut bodyRet : ReturnBuckets := {}
  let mut indRet : ReturnBuckets := {}
  repeat do
    let some mRow ← manCur.nextJson? | break
    let grp ← IO.ofExcept (reqStr mRow "group" "manifest")
    let nm ← IO.ofExcept (reqStr mRow "name" "manifest")
    let gk := s!"{grp}\x00{nm}"
    if seenKeys.contains gk then
      throw (IO.userError s!"duplicate input ({grp}, {nm})")
    seenKeys := seenKeys.insert gk
    let checker ← IO.ofExcept (reqStr mRow "checker" "manifest")
    if checker == "failed" then
      let excl := match mRow.getObjVal? "excluded" with | .ok (.arr xs) => xs | _ => #[]
      if !excl.isEmpty then throw (IO.userError s!"unchecked input has exclusions: ({grp}, {nm})")
      failed := failed + 1
      continue
    let inpName ← IO.ofExcept (reqStr mRow "input" "manifest")
    if checker != "succeeded" || (mRow.getObjValAs? Bool "enumerationComplete").toOption != some true then
      throw (IO.userError s!"incomplete enumeration: {inpName}")
    let some matRow ← matCur.nextJson? | throw (IO.userError s!"material ended before {inpName}")
    let some obsRow ← obsCur.nextJson? | throw (IO.userError s!"observations ended before {inpName}")
    if (matRow.getObjValAs? String "name").toOption != some inpName ||
       (obsRow.getObjValAs? String "name").toOption != some inpName then
      throw (IO.userError s!"input name alignment mismatch at {inpName}")
    if (matRow.getObjVal? "limits").toOption != some expectedLimits then
      throw (IO.userError s!"normal limits changed on {inpName}")
    let exclBodies ← IO.ofExcept (validateExclusions mRow obsRow)
    let obsMap ← IO.ofExcept (validateObservedBodies obsRow)
    IO.ofExcept (validateCoverage mRow obsMap)
    let entries ← IO.ofExcept (extractCorrespondence mRow)
    let merged ← IO.ofExcept (mergeInputExpected matRow mRow obsRow obsMap entries exclBodies)
    let mCounts ← IO.ofExcept (reqField mRow "counts" "manifest")
    let expInf ← IO.ofExcept (parseNatField mCounts "informativeBodies")
    let expAna ← IO.ofExcept (parseNatField mCounts "analyzedBodies")
    let expExclB ← IO.ofExcept (parseNatField mCounts "excludedBodies")
    let exclArr := match mRow.getObjVal? "excluded" with | .ok (.arr xs) => xs | _ => #[]
    let stem := s!"source-analysis-{checked}"
    let report ←
      if !exclArr.isEmpty then
        compareExcludingToDir outDir stem profile merged mRow obsRow obsMap
      else
        let cmp ← IO.ofExcept (runAnalyzeSingle profile merged)
        IO.FS.writeFile (outDir / s!"{stem}.report.json") (cmp.report.compress ++ "\n")
        if !cmp.matched then
          throw (IO.userError s!"interval analysis mismatch on {inpName}: {cmp.report.compress}")
        if cmp.accepted != (expInf > 0) then
          throw (IO.userError s!"interval analysis acceptance mismatch on {inpName}: accepted={cmp.accepted}, expInf={expInf}")
        pure cmp.report
    let rExcl ← IO.ofExcept (parseNatField report "excludedCount")
    let rPDepth ← IO.ofExcept (parseNatField report "phaseDepthCount")
    let rCmp ← IO.ofExcept (parseNatField report "comparedCount")
    let rInf ← IO.ofExcept (parseNatField report "informativeCount")
    if rExcl != 0 || rPDepth != 0 then
      throw (IO.userError s!"depth exclusion on {inpName}: excluded={rExcl}, phaseDepth={rPDepth}")
    if rCmp != expAna - expExclB then
      throw (IO.userError s!"comparedCount {rCmp} != {expAna} - {expExclB} on {inpName}")
    if rInf != expInf then
      throw (IO.userError s!"informativeCount {rInf} != {expInf} on {inpName}")
    checked := checked + 1
    compared := compared + rCmp
    informative := informative + rInf
    depth := depth + rExcl
    phaseDepth := phaseDepth + rPDepth
    if nm == "nonintegerMatch" then noninteger := noninteger + 1
    for er in exclArr do
      match er with
      | .obj kvs => excludedOut := excludedOut.push (Json.mkObj (("input", Json.str inpName) :: kvs.toArray.toList))
      | _ => pure ()
    let repInputs ← IO.ofExcept (reqArr report "inputs" "report")
    if repInputs.size != 1 then throw (IO.userError s!"expected 1 report input on {inpName}")
    let lean := repInputs[0]!
    if (lean.getObjValAs? String "name").toOption != some inpName then
      throw (IO.userError s!"report input name mismatch on {inpName}")
    IO.ofExcept (compareStructure lean mRow obsMap)
    if inpName == "interval-budget:bodyBudget" then
      IO.ofExcept (checkStoppedIndependent lean obsMap)
    let actualW ← IO.ofExcept (compareWarnings lean obsRow mRow entries)
    let ev ← IO.ofExcept (computeComparisonEvidence mRow report obsRow)
    bodyRet := bodyRet.add ev.bodyReturns
    indRet := indRet.add ev.independentReturns
    if nm == "nonintegerMatch" then
      let hasMatchE := entries.toList.any fun (_, rows) =>
        rows.any fun e => (e.getObjVal? "expression" >>= (·.getObjVal? "matchE")).isOk
      let leanBodies := (lean.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
      let noBodyWarns := leanBodies.all fun b =>
        ((b.getObjVal? "actual" >>= (·.getObjVal? "warnings") >>= (·.getArr?)).toOption.getD #[]).isEmpty
      if !hasMatchE || !noBodyWarns || !actualW.isEmpty || leanBodies.size != 1 then
        throw (IO.userError s!"nonintegerMatch invariant violated on {inpName}")
    warnings := warnings + actualW.size
    let leanBodies := (lean.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
    for b in leanBodies do
      if let .ok act := b.getObjVal? "actual" then
        parentCandidates := parentCandidates + ((act.getObjVal? "warnings" >>= (·.getArr?)).toOption.getD #[]).size
        for c in (act.getObjVal? "independent" >>= (·.getArr?)).toOption.getD #[] do
          childCandidates := childCandidates + ((c.getObjVal? "warnings" >>= (·.getArr?)).toOption.getD #[]).size
    for ps in (lean.getObjVal? "phaseStops" >>= (·.getArr?)).toOption.getD #[] do
      let ph ← IO.ofExcept (reqStr ps "phase" "phaseStop")
      let rsn ← IO.ofExcept (reqField ps "reason" "phaseStop")
      let k := (ph, canonical rsn)
      let prev := match stoppedMap[k]? with | some (_, c) => c | none => 0
      stoppedMap := stoppedMap.insert k (rsn, prev + 1)
    for rd in (lean.getObjVal? "remainingDefinitions" >>= (·.getArr?)).toOption.getD #[] do
      remaining := remaining.push (Json.mkObj [("input", Json.str inpName), ("definition", rd)])
    for rm in (lean.getObjVal? "remainingModules" >>= (·.getArr?)).toOption.getD #[] do
      if let .arr modDefs := rm then
        for d in modDefs do
          remaining := remaining.push (Json.mkObj [("input", Json.str inpName), ("definition", d)])
    for ub in (lean.getObjVal? "unproducedBodies" >>= (·.getArr?)).toOption.getD #[] do
      match ub with
      | .obj kvs => unproducedOut := unproducedOut.push (Json.mkObj (("input", Json.str inpName) :: kvs.toArray.toList))
      | _ => pure ()
    for (_, ob) in obsMap.toList do
      independent := independent + ((ob.getObjVal? "independent" >>= (·.getArr?)).toOption.getD #[]).size
    match mCounts with
    | .obj kvs =>
      for (k, v) in kvs.toArray do
        let n := (v.getStr?.toOption >>= String.toNat?).getD 0
        countsMap := countsMap.insert k (countsMap[k]?.getD 0 + n)
    | _ => pure ()
    for pr in (lean.getObjVal? "progress" >>= (·.getArr?)).toOption.getD #[] do
      if (pr.getObjValAs? Bool "discoveryComplete").toOption == some false then
        unavailable := unavailable.push (Json.mkObj [
          ("input", Json.str inpName),
          ("definition", (pr.getObjVal? "definition").toOption.getD Json.null),
          ("discoveryStarted", (pr.getObjVal? "discoveryStarted").toOption.getD Json.null),
          ("discoveryComplete", (pr.getObjVal? "discoveryComplete").toOption.getD Json.null),
          ("pending", (pr.getObjVal? "pending").toOption.getD Json.null)
        ])
    runNegativeProbes profile merged report mRow obsRow entries probedRef
  if (← matCur.nextJson?).isSome || (← obsCur.nextJson?).isSome then
    throw (IO.userError s!"exerciseSourceDir ({srcDir}): extra trailing material or observations rows")
  if checked == 0 || informative == 0 then
    throw (IO.userError s!"exerciseSourceDir ({srcDir}): empty or allTop real source collection")
  let countsJson := Json.mkObj ((countsMap.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v))
  let phaseStopsArr := (stoppedMap.toList.toArray.qsort (fun a b =>
    if a.1.1 != b.1.1 then a.1.1 < b.1.1 else a.1.2 < b.1.2)).map fun ((ph, _), (rsn, cnt)) =>
    Json.mkObj [("phase", Json.str ph), ("reason", rsn), ("count", toJson cnt)]
  let negCases := (← probedRef.get).toList.toArray.qsort (· < ·)
  let nonBotInf := countsMap["informativeBodies"]?.getD 0 - countsMap["bottomBodies"]?.getD 0
  let summary := Json.mkObj [
    ("kind", Json.str "real-source-analysis"),
    ("counts", countsJson),
    ("inputs", toJson checked),
    ("checkerFailed", toJson failed),
    ("comparedBodies", Json.str (toString compared)),
    ("informativeBodies", Json.str (toString informative)),
    ("depthExcluded", Json.str (toString depth)),
    ("phaseDepth", Json.str (toString phaseDepth)),
    ("excluded", Json.arr excludedOut),
    ("incompleteDiscovery", Json.arr unavailable),
    ("independentInputs", toJson independent),
    ("userWarnings", toJson warnings),
    ("parentCandidates", toJson parentCandidates),
    ("independentCandidates", toJson childCandidates),
    ("phaseStops", Json.arr phaseStopsArr),
    ("notStartedDefinitions", Json.arr remaining),
    ("unproducedBodies", Json.arr unproducedOut),
    ("nonintegerMatchInputs", toJson noninteger),
    ("nonBottomInformativeBodies", toJson nonBotInf),
    ("negativeCases", toJson negCases),
    ("rustLeanMatched", Json.bool true),
    ("vmCompared", Json.bool false),
    ("bodyReturns", bodyRet.toJson),
    ("independentReturns", indRet.toJson)
  ]
  writePretty (outDir / "source-analysis-summary.json") summary
  return summary

end FormalSuite.Interval.Compare
