/-
Offline generator & certificate archive tools in pure Lean 4:
- `gen-budget` (replaces `scripts/check/generate-budget.py`)
- `gen-catalog` (replaces `Benitoite/Exchange/standard/generate.py`)
- `pack-certs` (replaces `tests/pack_standard_bundle_certificates.py`)
- `retry-bundle` + `checkActions` (replaces `tests/standard_bundle_retry.py`)
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Process

namespace FormalPlan.Generators
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Process

-- ============================================================================
-- 1. gen-budget (replaces scripts/check/generate-budget.py)
-- ============================================================================

private def budgetPadding (count : Nat) : String := Id.run do
  let mut arms : Array String := #[]
  let mut arm : Nat := 0
  let mut start : Nat := 0
  while start < count do
    let chunk := min 32 (count - start)
    let mut body := s!" case {arm} ->\n"
    for i in [:chunk] do
      body := body ++ s!" bind padding{i} <- Scope.checkPathInAt(bases: bases, pattern: \"\{root}/a\", path: input)\n"
    body := body ++ " ()\n"
    arms := arms.push body
    arm := arm + 1
    start := start + 32
  return " match 0 with\n" ++ String.join arms.toList ++ " case _ -> ()\n end match\n"

def runGenBudget (roots : RepoRoots) (outputDir : System.FilePath) (probe? : Option Nat := none) : IO UInt32 := do
  IO.FS.createDirAll outputDir
  let templatePath := roots.processor / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "at-entry" / "based-projection.bnt"
  let rawBase ← IO.FS.readFile templatePath
  let base := (rawBase.replace "bind checked <-" "bind checked: Result[Scope.PathIn[\"{root}/a\"], Scope.ScopeError] <-")
    |>.replace "input: String)" "input: String, pattern: String)"
  let (startStr, tailStr) ← match base.splitOn " bind checked" with
    | s :: t :: rest => pure (s, String.intercalate " bind checked" (t :: rest))
    | _ => throw (IO.userError s!"unexpected template layout in {templatePath}")
  let mut cases : Array Json := #[]
  let addCase (name source : String) (accepted : Bool) (ops : Nat) : IO Json := do
    IO.FS.writeFile (outputDir / s!"{name}.bnt") source
    let mut fields : List (String × Json) := [
      ("name", toJson name),
      ("accepted", toJson accepted),
      ("lean", toJson "AtScopeLower.lowerArms / AtScopeLower.Run.step / AtScopeLower.Run.enter"),
      ("sourceOperationCeiling", toJson ops)
    ]
    if !accepted then
      let cpSrc := (source.replace "Scope.PathIn[\"{root}/a\"]" "Scope.PathIn")
        |>.replace "bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: \"{root}/a\","
                   "bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: pattern,"
      let cpName := s!"{name}-counterpart.bnt"
      IO.FS.writeFile (outputDir / cpName) cpSrc
      fields := fields ++ [
        ("counterpart", toJson cpName),
        ("code", toJson "E0519"),
        ("mutation", Json.mkObj [
          ("atPattern", toJson "{root}/a"),
          ("replaceTop", Json.mkObj [
            ("based", Json.mkObj [
              ("base", toJson "root"),
              ("pattern", Json.mkObj [("exact", toJson #["a"])])
            ])
          ])
        ])
      ]
    return Json.mkObj fields
  match probe? with
  | some n =>
    cases := cases.push (← addCase "budget-probe" (startStr ++ budgetPadding n ++ " bind checked" ++ tailStr) true (n * 4 + 6))
  | none =>
    cases := cases.push (← addCase "budget-at-limit" (startStr ++ budgetPadding 4094 ++ " bind checked" ++ tailStr) true 16382)
    cases := cases.push (← addCase "budget-past-limit" (startStr ++ budgetPadding 4095 ++ " bind checked" ++ tailStr) false 16384)
    let chunk := "lambda() -> String\n" ++ budgetPadding 4096 ++ " return \"padding\"\n end lambda"
    let trimmedTail := (if tailStr.endsWith "end function\n" then (tailStr.dropEnd "end function\n".length).toString else tailStr).trimAsciiEnd.toString
    let inner := "lambda() -> String\n bind checked" ++ trimmedTail ++ "\n end lambda"
    let mut whole := startStr
    for _ in [:4] do
      whole := whole ++ " bind _ <- invoke(action: " ++ chunk ++ ")\n"
    whole := whole ++ " bind exhausted <- Scope.checkPathInAt(bases: bases, pattern: \"{root}/a\", path: input)\n"
    whole := whole ++ " return invoke(action: " ++ inner ++ ")\nend function\n"
    whole := whole ++ "function invoke(action: function() -> String) -> String\n return action()\nend function\n"
    cases := cases.push (← addCase "budget-whole-inner" whole false 65536)
  writePretty (outputDir / "cases.json") (Json.arr cases)
  let entries ← outputDir.readDir
  let bntFiles := (entries.filter (·.fileName.endsWith ".bnt")).qsort (fun a b => a.fileName < b.fileName)
  let mut artifacts : Array Json := #[]
  for f in bntFiles do
    let (sz, sha) ← hashFile f.path
    artifacts := artifacts.push (Json.mkObj [("file", toJson f.fileName), ("bytes", toJson sz), ("sha256", toJson sha)])
  let artJson := Json.arr artifacts
  writePretty (outputDir / "source-artifacts.json") artJson
  IO.println artJson.compress
  return 0

-- ============================================================================
-- 2. retry-bundle & checkActions (replaces tests/standard_bundle_retry.py)
-- ============================================================================

private def bundleExpectedCounts (bundle : Nat) : Option Nat :=
  match bundle with
  | 1 => some 12
  | 3 => some 1
  | 4 => some 11
  | _ => none

private def searchLimit : Nat := 250000

/-- Extract only `checkCertificate` phase actions and renumber created/destroyed tickets locally. -/
def checkActions (actions : Array Json) : Except String (Array Json) := do
  let mut started := false
  let mut origNext : Nat := 0
  let mut checkNext : Nat := 0
  let mut live : Std.HashMap Nat (String × Option Nat) := {}
  let mut result : Array Json := #[]
  for action in actions do
    let obj ← action.getObj?
    let entries := obj.toArray
    if entries.size != 1 then
      throw "action must have exactly one tag"
    let (tag, val) := entries[0]!
    if tag == "work" then
      let phase ← reqStr val "phase" "work"
      if phase == "checkCertificate" then
        started := true
        result := result.push action
      else if started then
        throw "a different work phase follows certificate checking"
    else if tag == "create" then
      let cleanup ← reqStr val "cleanup" "create"
      if started then
        live := live.insert origNext (cleanup, some checkNext)
        checkNext := checkNext + 1
        result := result.push action
      else
        live := live.insert origNext (cleanup, none)
      origNext := origNext + 1
    else if tag == "destroy" then
      let ticket ← reqArr val "ticket" "destroy"
      if ticket.size != 2 then throw "destroy ticket must be [index, cleanup]"
      let idx ← ticket[0]!.getNat?
      let cleanup ← ticket[1]!.getStr?
      match live[idx]? with
      | none => throw s!"unknown live ticket {idx}"
      | some (expected, local?) =>
        live := live.erase idx
        if cleanup != expected then
          throw "ticket cleanup differs from its creation"
        if let some loc := local? then
          result := result.push (Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson loc, toJson cleanup])])])
    else
      throw s!"unknown action: {tag}"
  if !started || !live.isEmpty then
    throw "missing check phase or tickets still live"
  return result

def runRetryBundleSelfTestDetailed : IO (Nat × Nat × Array Json) := do
  let search := Json.mkObj [("work", Json.mkObj [("phase", toJson "search"), ("op", toJson "node")])]
  let check := Json.mkObj [("work", Json.mkObj [("phase", toJson "checkCertificate"), ("op", toJson "node")])]
  let create := Json.mkObj [("create", Json.mkObj [("cleanup", toJson "node")])]
  let otherCreate := Json.mkObj [("create", Json.mkObj [("cleanup", toJson "key")])]
  let destroySearch := Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (0 : Nat), toJson "key"])])]
  let destroyCheck := Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (1 : Nat), toJson "node"])])]
  let actions := #[search, otherCreate, check, create, destroySearch, destroyCheck]
  let expected := #[check, create, Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (0 : Nat), toJson "node"])])]]
  let mut cases : Array Json := #[]
  match checkActions actions with
  | .ok actual =>
    if actual != expected then throw (IO.userError "certificate check trace differs")
    cases := cases.push (Json.mkObj [
      ("name", toJson "positive-check-trace"), ("kind", toJson "accept"),
      ("outputLen", toJson actual.size), ("output", Json.arr actual), ("reason", Json.null)
    ])
  | .error e => throw (IO.userError s!"checkActions positive case failed: {e}")
  let negatives : List (String × Array Json × String) := [
    ("different-work-phase", #[check, search], "different work phase"),
    ("tickets-still-live", actions.pop, "tickets still live"),
    ("ticket-cleanup-differs", actions.pop.push (Json.mkObj [("destroy", Json.mkObj [("ticket", Json.arr #[toJson (1 : Nat), toJson "key"])])]), "ticket cleanup differs"),
    ("missing-check-phase", #[search], "missing check phase")
  ]
  for (cname, bad, needle) in negatives do
    match checkActions bad with
    | .ok _ => throw (IO.userError s!"accepted invalid action trace: {needle}")
    | .error e =>
      if (e.splitOn needle).length < 2 then
        throw (IO.userError s!"expected error containing '{needle}', got '{e}'")
      cases := cases.push (Json.mkObj [
        ("name", toJson cname), ("kind", toJson "reject"),
        ("outputLen", toJson (0 : Nat)), ("reason", toJson needle)
      ])
  return (1, negatives.length, cases)

def runRetryBundleSelfTest : IO (Nat × Nat) := do
  let (p, n, _) ← runRetryBundleSelfTestDetailed
  return (p, n)

private def retryRowKey (row : Json) : Except String String := do
  let pathArr ← reqArr row "path" "retry row"
  let idx ← reqNat row "index" "retry row"
  let prio ← reqNat row "priority" "retry row"
  return s!"{canonical (Json.arr pathArr)}#{idx}#{prio}"

private def indexRetryRows (rows : Array Json) : Except String (Array String × Std.HashMap String Json) := do
  let mut order : Array String := Array.mkEmpty rows.size
  let mut byKey : Std.HashMap String Json := {}
  for row in rows do
    let k ← retryRowKey row
    if byKey.contains k then
      throw s!"duplicate query or response key: {k}"
    order := order.push k
    byKey := byKey.insert k row
  return (order, byKey)

def runRetryBundle (bundle : Nat) (solver queryFile outputFile : System.FilePath) : IO UInt32 := do
  let expectedStops ← match bundleExpectedCounts bundle with
    | some n => pure n
    | none => throw (IO.userError s!"unsupported bundle number: {bundle} (expected 1, 3, or 4)")
  let query ← readFileStrict queryFile
  let queryRows ← IO.ofExcept (reqArr query "queryRows" "query")
  let (qOrder, qByKey) ← IO.ofExcept (indexRetryRows queryRows)
  let solve (qPath : System.FilePath) : IO (Array Json) := do
    let r ← runSimple { cmd := solver.toString, args := #[qPath.toString] }
    if r.exitCode != 0 then throw (IO.userError s!"solver failed (exit {r.exitCode}): {r.stderr}")
    let j ← IO.ofExcept (parseStrict r.stdout)
    IO.ofExcept (reqArr j "rows" "solver output")
  let origRows ← solve queryFile
  let (oOrder, oByKey) ← IO.ofExcept (indexRetryRows origRows)
  if qOrder != oOrder then
    throw (IO.userError "Rust responses differ from the requested keys or order")
  let mut selected : Array (Nat × String × Json) := #[]
  for i in [:queryRows.size] do
    let k := qOrder[i]!
    let qr := qByKey[k]!
    let orow := oByKey[k]!
    let qCand ← IO.ofExcept (reqField qr "candidate" "queryRow")
    let oCand ← IO.ofExcept (reqField orow "candidate" "responseRow")
    if canonical qCand != canonical oCand then
      throw (IO.userError s!"Rust response candidate differs from query for {k}")
    let prio ← IO.ofExcept (reqNat qr "priority" "queryRow")
    let status ← IO.ofExcept (reqStr orow "status" "responseRow")
    if prio == 0 && status == "stopped" then
      let origLim ← IO.ofExcept (reqNat qr "comparisonLimit" "queryRow")
      if origLim != 40960 then
        throw (IO.userError s!"unexpected original comparisonLimit: {origLim}")
      selected := selected.push (i, k, qr.setObjVal! "comparisonLimit" (toJson searchLimit))
  if selected.size != expectedStops then
    throw (IO.userError s!"bundle {bundle}: expected {expectedStops} stops, got {selected.size}")
  let tmpBase := outputFile.parent.getD (System.FilePath.mk ".")
  IO.FS.createDirAll tmpBase
  let tmpPath : System.FilePath := tmpBase / s!".benitoite-retry-{bundle}-{← IO.monoNanosNow}.tmp.json"
  try
    let retryDoc := query.setObjVal! "queryRows" (Json.arr (selected.map (fun (_, _, r) => r)))
    IO.FS.writeFile tmpPath (retryDoc.compress ++ "\n")
    let retried ← solve tmpPath
    let (rOrder, rByKey) ← IO.ofExcept (indexRetryRows retried)
    let selOrder := selected.map (fun (_, k, _) => k)
    if selOrder != rOrder then
      throw (IO.userError "separate search responses differ from the requested keys or order")
    let mut updated := origRows
    for j in [:selected.size] do
      let (origIdx, k, srow) := selected[j]!
      let rrow := rByKey[k]!
      let sCand ← IO.ofExcept (reqField srow "candidate" "selected")
      let rCand ← IO.ofExcept (reqField rrow "candidate" "retried")
      if canonical sCand != canonical rCand then
        throw (IO.userError s!"retried candidate mismatch for {k}")
      let st ← IO.ofExcept (reqStr rrow "status" "retried")
      if st != "proved" then throw (IO.userError s!"retried query {k} status={st}")
      let usedOps ← IO.ofExcept (reqNat rrow "usedOperations" "retried")
      let acts ← IO.ofExcept (reqArr rrow "actions" "retried")
      if !(40960 < usedOps && usedOps <= searchLimit) then
        throw (IO.userError s!"retried usedOperations {usedOps} out of (40960, {searchLimit}] for {k}")
      if usedOps != acts.size then
        throw (IO.userError s!"retried usedOperations {usedOps} != actions.size {acts.size} for {k}")
      let cert ← IO.ofExcept (reqField rrow "certificate" "retried")
      if cert.isNull then
        throw (IO.userError s!"retried certificate is null for {k}")
      let checked ← IO.ofExcept (checkActions acts)
      if checked.isEmpty || checked.size > 40960 then
        throw (IO.userError s!"check trace length {checked.size} out of bounds for {k}")
      let bc := Json.mkObj [
        ("certificate", cert),
        ("actions", Json.arr checked),
        ("usedOperations", toJson checked.size)
      ]
      updated := updated.set! origIdx (updated[origIdx]!.setObjVal! "boundedCheck" bc)
    IO.FS.writeFile outputFile ((Json.mkObj [("rows", Json.arr updated)]).compress ++ "\n")
  finally
    if (← tmpPath.pathExists) then IO.FS.removeFile tmpPath
  return 0

-- ============================================================================
-- 3. pack-certs (replaces tests/pack_standard_bundle_certificates.py)
-- ============================================================================

private def expectedCertCounts : List (String × Nat) := [
  ("fn:160", 1), ("fn:161", 5), ("fn:162", 1), ("fn:163", 7), ("fn:187", 1),
  ("fn:188", 1), ("fn:202", 1), ("fn:203", 1), ("fn:916", 2), ("fn:973", 23),
  ("fn:980", 4), ("fn:981", 3), ("fn:982", 3), ("fn:1128", 6), ("fn:1149", 11),
  ("fn:1162", 13), ("fn:1165", 1), ("fn:1166", 1), ("fn:1173", 9), ("fn:1174", 1),
  ("fn:1184", 1), ("fn:1187", 2), ("fn:1188", 1)
]

def runPackCerts (catalogPath capturePath outputPath : System.FilePath) (tablePaths : List System.FilePath) : IO UInt32 := do
  let (_, catalogSha) ← hashFile catalogPath
  let catalog ← readFileStrict catalogPath
  let capture ← readFileStrict capturePath
  let catDefs ← IO.ofExcept (reqArr catalog "definitions" "catalog")
  let capDefs ← IO.ofExcept (reqArr capture "definitions" "capture")
  if catDefs.size != capDefs.size then
    throw (IO.userError "catalog and capture have different definition counts")
  let mut keyOrder : Array String := #[]
  let mut keyMap : Std.HashMap String String := {}
  for i in [:capDefs.size] do
    let name ← IO.ofExcept (reqStr capDefs[i]! "name" "capture def")
    let defKey ← IO.ofExcept (reqStr catDefs[i]! "key" "catalog def")
    let parts := name.splitOn " ("
    if parts.length < 2 then throw (IO.userError s!"invalid capture key: {name}")
    let tail := parts.getLast!
    if !tail.endsWith ")" then throw (IO.userError s!"invalid capture key: {name}")
    let localKey := (tail.dropEnd 1).toString
    if keyMap.contains localKey then throw (IO.userError s!"duplicate capture key: {localKey}")
    keyMap := keyMap.insert localKey defKey
    keyOrder := keyOrder.push localKey
  let mut bodies : Std.HashMap String (Array Json) := {}
  for tf in tablePaths do
    let tj ← readFileStrict tf
    let obj ← IO.ofExcept tj.getObj?
    for (name, entriesJ) in obj.toArray do
      if bodies.contains name then throw (IO.userError s!"duplicate certified definition: {name}")
      let entries ← IO.ofExcept entriesJ.getArr?
      let mut positions : Std.HashMap String Unit := {}
      for e in entries do
        let pathArr ← IO.ofExcept (reqArr e "path" s!"certificate entry {name}")
        let idx ← IO.ofExcept (reqNat e "index" s!"certificate entry {name}")
        if pathArr.isEmpty then
          throw (IO.userError s!"invalid certificate position (empty path): {name}")
        let firstPos ← IO.ofExcept pathArr[0]!.getNat?
        if firstPos != 1 then
          throw (IO.userError s!"invalid certificate position (path[0] != 1): {name}")
        let posKey := s!"{canonical (Json.arr pathArr)}#{idx}"
        if positions.contains posKey then
          throw (IO.userError s!"duplicate certificate position {posKey}: {name}")
        positions := positions.insert posKey ()
      bodies := bodies.insert name entries
  -- Verify expected reviewed counts
  if bodies.size != expectedCertCounts.length then
    throw (IO.userError "certificate counts differ from reviewed keys")
  for (fnKey, expN) in expectedCertCounts do
    match bodies[fnKey]? with
    | some es => if es.size != expN then throw (IO.userError s!"certificate count mismatch for {fnKey}")
    | none => throw (IO.userError s!"missing reviewed key {fnKey}")
  let mut dict : Array Json := #[]
  let mut codes : Std.HashMap String Nat := {}
  let mut packed : Array Json := #[]
  for localKey in keyOrder do
    if let some entries := bodies[localKey]? then
      let mut packedEntries : Array Json := #[]
      for row in entries do
        let acts ← IO.ofExcept (reqArr row "actions" "entry")
        let mut rle : Array Json := #[]
        let mut curWire : Option String := none
        let mut curCode : Nat := 0
        let mut curRun : Nat := 0
        for a in acts do
          let w := canonical a
          let code ← match codes[w]? with
            | some c => pure c
            | none =>
              let c := dict.size
              dict := dict.push a
              codes := codes.insert w c
              pure c
          if curWire == some w then
            curRun := curRun + 1
          else
            if curWire.isSome then
              rle := rle.push (Json.arr #[toJson curCode, toJson curRun])
            curWire := some w
            curCode := code
            curRun := 1
        if curWire.isSome then
          rle := rle.push (Json.arr #[toJson curCode, toJson curRun])
        packedEntries := packedEntries.push (row.setObjVal! "actions" (Json.arr rle))
      packed := packed.push (Json.mkObj [
        ("name", toJson keyMap[localKey]!),
        ("capture", toJson localKey),
        ("entries", Json.arr packedEntries)
      ])
  if packed.size != expectedCertCounts.length then
    throw (IO.userError s!"certified definition missing from capture: packed {packed.size}, expected {expectedCertCounts.length}")
  let archive := Json.mkObj [
    ("catalogSha256", toJson catalogSha),
    ("actions", Json.arr dict),
    ("bodies", Json.arr packed)
  ]
  IO.FS.writeFile outputPath (archive.compress ++ "\n")
  return 0

-- ============================================================================
-- 4. gen-catalog (replaces Benitoite/Exchange/standard/generate.py)
-- ============================================================================

private def opaqueRenames : List (String × String) := [
  ("IO.File.Reader", "File.Reader"),
  ("IO.File.Writer", "File.Writer"),
  ("IO.Random.Generator", "Benitoite.IO.Random.Generator"),
  ("Network.Http.Listener", "Http.Listener"),
  ("Network.Http.Exchange", "Http.Exchange"),
  ("Network.Http.RequestIn", "Http.RequestIn")
]

private def oldShowTargets : List String := [
  "Integer", "Float", "Integer8", "Integer16", "Integer32",
  "UnsignedInteger16", "UnsignedInteger32", "UnsignedInteger64",
  "Float32", "Decimal", "Byte"
]

private def skipCanonicalFields : List String := [
  "string", "literal", "annotations", "scopeAcceptance",
  "constructorName", "typeName", "fields", "names"
]

private def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

private partial def canonCatalogValue (names : Std.HashMap String String)
    (opaqueById : Std.HashMap Nat Json) (v : Json) (field : String := "") : Except String Json := do
  if skipCanonicalFields.contains field then return v
  match v with
  | .arr xs => return .arr (← xs.mapM (canonCatalogValue names opaqueById · ""))
  | .obj kvs =>
    let entries := kvs.toArray
    if entries.size == 1 && entries[0]!.1 == "opaque" then
      let op := entries[0]!.2
      let opName ← reqStr op "name" "opaque"
      match opName.splitOn ":" with
      | head :: rest =>
        let argsStr := String.intercalate ":" rest
        let oid ← match head.toNat? with | some n => pure n | none => throw s!"bad opaque id: {opName}"
        let row ← match opaqueById[oid]? with | some r => pure r | none => throw s!"unknown opaque id: {oid}"
        let argsJ ← parseStrict argsStr
        let argsArr ← argsJ.getArr?
        let arity ← reqNat row "arity" "opaque"
        if argsArr.size != arity then throw s!"wrong arity for {opName}"
        let rowName ← reqStr row "name" "opaque"
        let ix ← reqField op "ix" "opaque"
        return Json.mkObj [("opaqueApp", Json.mkObj [
          ("name", toJson rowName),
          ("args", ← canonCatalogValue names opaqueById (.arr argsArr) ""),
          ("ix", ← canonCatalogValue names opaqueById ix "")
        ])]
      | _ => throw s!"invalid opaque name: {opName}"
    else
      let mut out : List (String × Json) := []
      for (k, child) in entries do
        out := (k, ← canonCatalogValue names opaqueById child k) :: out
      return Json.mkObj out.reverse
  | .str s =>
    if let some rep := names[s]? then return .str rep
    match s.splitOn ":" with
    | [head, "[]"] =>
      if isAllDigits head then
        if let some oid := head.toNat? then
          if let some row := opaqueById[oid]? then
            return .str (← reqStr row "name" "opaque")
      return .str s
    | _ => return .str s
  | other => return other

def runGenCatalog (capturePath bodiesPath keysPath outputPath : System.FilePath) : IO UInt32 := do
  let capture ← readFileStrict capturePath
  let bodies ← readFileStrict bodiesPath
  let keys ← readFileStrict keysPath
  let table ← IO.ofExcept (reqField capture "table" "capture")
  let rawPrims ← IO.ofExcept (reqArr keys "primitives" "keys")
  let rawEffects ← IO.ofExcept (reqArr keys "effects" "keys")
  let rawDataKeys ← IO.ofExcept (reqArr keys "data" "keys")
  let coreNamesArr ← IO.ofExcept (reqArr keys "coreNames" "keys")
  let coreNames ← IO.ofExcept (coreNamesArr.mapM Json.getStr?)
  let mut names : Std.HashMap String String := {}
  let mut primitivesOut : Array Json := #[]
  for pair in rawPrims do
    let arr ← IO.ofExcept pair.getArr?
    let loc ← IO.ofExcept arr[0]!.getStr?
    let nm ← IO.ofExcept arr[1]!.getStr?
    let mapped := if nm == "%Map.replaceValues" then "Map.replaceValues" else nm
    names := names.insert loc mapped
    primitivesOut := primitivesOut.push (Json.arr #[toJson loc, toJson mapped])
  for pair in rawEffects do
    let arr ← IO.ofExcept pair.getArr?
    let loc ← IO.ofExcept arr[0]!.getStr?
    let nm ← IO.ofExcept arr[1]!.getStr?
    names := names.insert loc nm
  let mut dataBySource : Std.HashMap String Json := {}
  for row in rawDataKeys do
    let src ← IO.ofExcept (reqStr row "source" "keys.data")
    if dataBySource.contains src then
      throw (IO.userError s!"duplicate catalog key in keys.data.source: {src}")
    dataBySource := dataBySource.insert src row
  let tableDataDecls ← IO.ofExcept (reqArr table "dataDecls" "table")
  let mut dataByLocal : Std.HashMap String Json := {}
  for row in tableDataDecls do
    let nm ← IO.ofExcept (reqStr row "name" "dataDecl")
    if dataByLocal.contains nm then
      throw (IO.userError s!"duplicate catalog key in dataDecls.name: {nm}")
    dataByLocal := dataByLocal.insert nm row
  let bindings ← IO.ofExcept (reqArr capture "bindings" "capture")
  let mut decls : Array Json := #[]
  for row in bindings do
    let loc ← IO.ofExcept (reqStr row "local" "binding")
    let source ← IO.ofExcept (reqStr row "source" "binding")
    let kind ← IO.ofExcept (reqStr row "kind" "binding")
    let pub := if source.startsWith "Benitoite." then (source.drop "Benitoite.".length).toString else source
    if kind == "constructor" then continue
    let key : String ←
      if kind == "data" then
        let dRow := dataBySource[source]!
        let k ← IO.ofExcept (reqStr dRow "key" "data key")
        let actualCtors ← IO.ofExcept (reqArr dataByLocal[loc]! "ctors" "dataDecl")
        let expCtors ← IO.ofExcept (reqArr dRow "constructors" "data key")
        if actualCtors.size != expCtors.size then
          throw (IO.userError s!"constructor count mismatch: {source}")
        for i in [:actualCtors.size] do
          let cLocal ← IO.ofExcept (reqStr actualCtors[i]! "name" "ctor")
          let cName ← IO.ofExcept expCtors[i]!.getStr?
          names := names.insert cLocal cName
        pure k
      else if kind == "accessor" then
        match source.splitOn "#accessor/" with
        | [owner, ordStr] =>
          let ord ← match ordStr.toNat? with | some n => pure n | none => throw (IO.userError s!"bad accessor ordinal: {source}")
          let accs ← IO.ofExcept (reqArr dataBySource[owner]! "accessors" "data key")
          if ord >= accs.size then
            throw (IO.userError s!"accessor ordinal out of range: {source}")
          let pair ← IO.ofExcept accs[ord]!.getArr?
          if pair.size < 2 then
            throw (IO.userError s!"malformed accessor pair: {source}")
          let slot ← IO.ofExcept pair[0]!.getNat?
          if slot != ord then
            throw (IO.userError s!"accessor order mismatch: {source} (slot {slot} != {ord})")
          IO.ofExcept pair[1]!.getStr?
        | _ => throw (IO.userError s!"bad accessor source: {source}")
      else if kind == "method" then
        let owner := (pub.splitOn "#method/").head!
        let label ← IO.ofExcept (reqStr row "label" "method")
        pure s!"{owner}.{label}"
      else if let some existing := names[loc]? then
        pure existing
      else if kind == "function" && coreNames.contains s!"%{pub}.refined" then
        pure s!"%{pub}.refined"
      else if kind == "function" && coreNames.contains pub then
        pure pub
      else if ["class", "effect", "operation", "effectAlias"].contains kind then
        pure pub
      else
        let isPub ← IO.ofExcept (reqBool row "public" "binding")
        pure (if isPub then source else s!"stdlib:{source}")
    names := names.insert loc key
    decls := decls.push (Json.mkObj [("kind", toJson kind), ("source", toJson source), ("key", toJson key)])
  for row in bindings do
    if (row.getObjValAs? String "kind").toOption == some "constructor" then
      let loc ← IO.ofExcept (reqStr row "local" "binding")
      let src ← IO.ofExcept (reqStr row "source" "binding")
      decls := decls.push (Json.mkObj [("kind", toJson "constructor"), ("source", toJson src), ("key", toJson names[loc]!)])
  -- Implementations
  let rawImpls ← IO.ofExcept (reqArr capture "implementations" "capture")
  let mut implsOut : Array Json := #[]
  let mut implNames : Std.HashMap String Unit := {}
  for row in rawImpls do
    let clsLocal ← IO.ofExcept (reqStr row "class" "impl")
    let cls := names[clsLocal]!
    let display ← IO.ofExcept (reqStr row "display" "impl")
    let modName ← IO.ofExcept (reqStr row "module" "impl")
    let implLocal ← IO.ofExcept (reqStr row "local" "impl")
    let target ← match display.splitOn "[" with
      | _ :: rest :: more => pure (String.intercalate "[" (rest :: more))
      | _ => throw (IO.userError s!"missing implementation target in {display}")
    if !target.endsWith "]" then throw (IO.userError s!"invalid implementation target in {display}")
    let targetInner := (target.dropEnd 1).toString
    let key :=
      if (cls == "Trait.Show" && oldShowTargets.contains targetInner) ||
         ((cls == "Trait.Semigroup" || cls == "Trait.Monoid") && targetInner == "String") then
        s!"{cls}.{targetInner}"
      else s!"stdlib:{modName}.{cls}[{target}"
    if implNames.contains key then
      throw (IO.userError s!"duplicate implementation: {key}")
    implNames := implNames.insert key ()
    names := names.insert implLocal key
    let mArr ← IO.ofExcept (reqArr row "methods" "impl")
    let memArr ← IO.ofExcept (reqArr row "members" "impl")
    if mArr.size != memArr.size then throw (IO.userError s!"method count mismatch: {key}")
    let mut methodsOut : Array Json := #[]
    for i in [:mArr.size] do
      let mLoc ← IO.ofExcept mArr[i]!.getStr?
      let memLoc ← IO.ofExcept memArr[i]!.getStr?
      let declName := names[mLoc]!
      let shortName := (declName.splitOn ".").getLast!
      let memKey := s!"{key}.{shortName}"
      names := names.insert memLoc memKey
      methodsOut := methodsOut.push (Json.arr #[toJson declName, toJson memKey])
    let supArr ← IO.ofExcept (reqArr row "supers" "impl")
    let mut supersOut : Array Json := #[]
    for sJ in supArr do
      let sLoc ← IO.ofExcept sJ.getStr?
      let sName := names[sLoc]!
      let shortName := (sName.splitOn ".").getLast!
      supersOut := supersOut.push (Json.arr #[toJson sName, toJson s!"{key}.super.{shortName}"])
    implsOut := implsOut.push (Json.mkObj [
      ("key", toJson key), ("source", toJson display), ("module", toJson modName),
      ("cls", toJson cls), ("methods", Json.arr methodsOut), ("supers", Json.arr supersOut)
    ])
  -- Opaque map
  let rawOpaque ← IO.ofExcept (reqArr capture "opaque" "capture")
  let mut opaqueById : Std.HashMap Nat Json := {}
  let mut opaqueList : Array Json := #[]
  for row in rawOpaque do
    let oid ← IO.ofExcept (reqNat row "id" "opaque")
    let nm ← IO.ofExcept (reqStr row "name" "opaque")
    let mapped := (opaqueRenames.find? (·.1 == nm)).map Prod.snd |>.getD nm
    let updated := row.setObjVal! "name" (toJson mapped)
    opaqueById := opaqueById.insert oid updated
    opaqueList := opaqueList.push updated
  -- Canonicalizer
  let canon (v : Json) (f : String := "") := canonCatalogValue names opaqueById v f
  let normalized ← IO.ofExcept (canon table "")
  let normDataDecls ← IO.ofExcept (reqArr normalized "dataDecls" "normalized")
  let mut normByKey : Std.HashMap String Json := {}
  for d in normDataDecls do
    let nm ← IO.ofExcept (reqStr d "name" "dataDecl")
    if normByKey.contains nm then
      throw (IO.userError s!"duplicate catalog key in normalized dataDecls.name: {nm}")
    normByKey := normByKey.insert nm d
  if normByKey.size != rawDataKeys.size then
    throw (IO.userError s!"Rust and Lean data keys differ: expected {rawDataKeys.size}, got {normByKey.size}")
  let mut normDataOrdered : Array Json := #[]
  for d in rawDataKeys do
    let k ← IO.ofExcept (reqStr d "key" "keys.data")
    match normByKey[k]? with
    | some entry => normDataOrdered := normDataOrdered.push entry
    | none => throw (IO.userError s!"Rust and Lean data keys differ: missing {k}")
  let rawDefs ← IO.ofExcept (reqArr bodies "definitions" "bodies")
  let mut capturedDefs : Array Json := #[]
  for row in rawDefs do
    let nm ← IO.ofExcept (reqStr row "name" "def")
    let parts := nm.splitOn " ("
    if parts.length < 2 then throw (IO.userError s!"missing definition key: {nm}")
    let tail := parts.getLast!
    if !tail.endsWith ")" then throw (IO.userError s!"missing definition key: {nm}")
    let loc := (tail.dropEnd 1).toString
    let key := names[loc]!
    let mut scope ← IO.ofExcept (canon (← IO.ofExcept (reqField row "scope" "def")) "")
    if let .ok inSc := scope.getObjVal? "inScope" then
      let surf ← IO.ofExcept (reqField inSc "surface" "inScope")
      let pkg ← IO.ofExcept (reqStr surf "package" "surface")
      let mut covView : Array Json := #[]
      for entry in normDataOrdered do
        if (entry.getObjValAs? Bool "extensible").toOption == some true &&
           (entry.getObjValAs? String "package").toOption != some pkg then
          covView := covView.push (← IO.ofExcept (reqField entry "name" "data"))
      let surf' := surf.setObjVal! "coverageView" (Json.arr covView)
      scope := scope.setObjVal! "inScope" (inSc.setObjVal! "surface" surf')
    capturedDefs := capturedDefs.push (Json.mkObj [("key", toJson key), ("scope", scope)])
  let sortedDecls := decls.qsort fun a b =>
    let ka := (a.getObjValAs? String "kind").toOption.getD ""
    let kb := (b.getObjValAs? String "kind").toOption.getD ""
    if ka != kb then ka < kb
    else (a.getObjValAs? String "source").toOption.getD "" < (b.getObjValAs? String "source").toOption.getD ""
  let rawRecs ← IO.ofExcept (reqArr bodies "records" "bodies")
  let mut recsOut : Array Json := #[]
  for r in rawRecs do
    let cr ← IO.ofExcept (canon r "")
    let flds ← IO.ofExcept (reqArr r "fields" "record")
    let mut fOut : Array Json := #[]
    for pair in flds do
      let pa ← IO.ofExcept pair.getArr?
      fOut := fOut.push (Json.arr #[pa[0]!, ← IO.ofExcept (canon pa[1]! "")])
    recsOut := recsOut.push (cr.setObjVal! "fields" (Json.arr fOut))
  let catalog := Json.mkObj [
    ("revision", toJson (1 : Nat)),
    ("profile", toJson "default"),
    ("keys", Json.arr sortedDecls),
    ("primitives", ← IO.ofExcept (reqField normalized "prims" "normalized")),
    ("primitiveKeys", Json.arr primitivesOut),
    ("effects", ← IO.ofExcept (reqField normalized "effects" "normalized")),
    ("effectKeys", Json.arr rawEffects),
    ("effectAliases", ← IO.ofExcept (canon (← IO.ofExcept (reqField capture "effectAliases" "capture")) "")),
    ("data", Json.arr normDataOrdered),
    ("opaque", Json.arr opaqueList),
    ("operators", ← IO.ofExcept (canon (← IO.ofExcept (reqField capture "operators" "capture")) "")),
    ("outside", ← IO.ofExcept (reqField keys "outside" "keys")),
    ("statePure", ← IO.ofExcept (reqField normalized "statePure" "normalized")),
    ("effKinds", ← IO.ofExcept (reqField normalized "effKinds" "normalized")),
    ("valKinds", ← IO.ofExcept (reqField normalized "valKinds" "normalized")),
    ("admitsR", ← IO.ofExcept (reqField normalized "admitsR" "normalized")),
    ("valContents", ← IO.ofExcept (reqField normalized "valContents" "normalized")),
    ("classes", ← IO.ofExcept (canon (← IO.ofExcept (reqField bodies "classes" "bodies")) "")),
    ("implementations", Json.arr implsOut),
    ("records", Json.arr recsOut),
    ("aliases", ← IO.ofExcept (canon (← IO.ofExcept (reqField capture "aliases" "capture")) "")),
    ("constants", ← IO.ofExcept (canon (← IO.ofExcept (reqField bodies "constants" "bodies")) "")),
    ("implSignatures", ← IO.ofExcept (canon (← IO.ofExcept (reqField bodies "impls" "bodies")) "")),
    ("definitions", Json.arr capturedDefs)
  ]
  let wire := canonical catalog ++ "\n"
  if let some p := outputPath.parent then IO.FS.createDirAll p
  IO.FS.writeFile outputPath wire
  let dig := hashString wire
  if let some p1 := outputPath.parent then
    if let some p2 := p1.parent then
      let digLean :=
        "/-! standard/catalog.json の SHA-256。formalPlan gen-catalog が生成する。 -/\n" ++
        "namespace Benitoite.Exchange.V19\n" ++
        s!"def standardCatalogDigest : String := \"{dig}\"\n" ++
        "end Benitoite.Exchange.V19\n"
      IO.FS.writeFile (p2 / "StandardDigest.lean") digLean
  return 0

end FormalPlan.Generators
