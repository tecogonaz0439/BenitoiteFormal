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

private def parseNatField (j : Json) (field : String) : Nat :=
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
  let bSaved := parseNatField body "saved"
  let wOps := (whole.getObjValAs? String "operations").toOption.getD "0"
  let wSaved := parseNatField whole "saved"
  let wPeak := (whole.getObjValAs? String "peak").toOption.getD "0"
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
  let analyzedN := parseNatField counts "analyzedBodies"
  let notAnalyzedN := parseNatField counts "notAnalyzedBodies"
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
        state := state.applyBody (parseNatField usage "operations") (parseNatField usage "saved") (parseNatField usage "peak")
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
      totalCompared := totalCompared + parseNatField res.report "comparedCount"
      totalInformative := totalInformative + parseNatField res.report "informativeCount"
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
      if let some root := observed[defName]? then
        let ctxBudget ← reqField root "contextBudget" "discovery root"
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
      if let some root := observed[defName]? then
        let expAfter ← finishBudget (← reqField root "contextBudget" "queue root")
        if (lp.getObjVal? "afterDefinition").toOption != some expAfter then
          throw s!"queue stop afterDefinition mismatch for {defName}"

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
            let n := parseNatField w "operations"
            ex.setObjVal! "after" (aft.setObjVal! "whole" (w.setObjVal! "operations" (toJson (toString (n + 1)))))
          else if fld == "context" then
            let ctx := (ex.getObjVal? "context").toOption.getD Json.null
            let bud := (ctx.getObjVal? "budget").toOption.getD Json.null
            let b := (bud.getObjVal? "body").toOption.getD Json.null
            let n := parseNatField b "peak"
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
  if !probed1.contains "userWarnings" then
    let obsWarns := match observation.getObjVal? "warnings" with | .ok (.arr xs) => xs | _ => #[]
    if obsWarns.any (fun w => warningCodes.contains ((w.getObjValAs? String "code").toOption.getD "")) then
      let stripped := obsWarns.filter (fun w => !warningCodes.contains ((w.getObjValAs? String "code").toOption.getD ""))
      let lean := ((report.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]).getD 0 Json.null
      match compareWarnings lean (observation.setObjVal! "warnings" (Json.arr stripped)) manifest entries with
      | .ok _ => throw (IO.userError "negative probe 'userWarnings' accepted missing user warning")
      | .error _ => probedRef.modify (·.insert "userWarnings")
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
            let depthExcl := parseNatField cmp.report "excludedCount"
            let phaseDepth := parseNatField cmp.report "phaseDepthCount"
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
        evRef.modify fun e => {
          e with
          inputsCount := e.inputsCount + 1
          matchedCount := e.matchedCount + 1
          excludedCount := e.excludedCount + exclBodies.size
          comparedBodies := e.comparedBodies + parseNatField report "comparedCount"
          informativeBodies := e.informativeBodies + parseNatField report "informativeCount"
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

/--
Entry point for `formalSuite interval-compare`.
Explicitly unported (exits 2) until `interval-collect` (`programs/` source directory synthesis)
and `interval-manifest` parity verification are implemented in the interval porting round.
-/
def runIntervalCompare (_intervalDir _outDir : System.FilePath) : IO UInt32 := do
  throw (IO.userError "interval-compare is unported: requires interval-collect ('programs' source dir), full 10-directory evidence, and interval-manifest parity verification")

end FormalSuite.Interval.Compare
