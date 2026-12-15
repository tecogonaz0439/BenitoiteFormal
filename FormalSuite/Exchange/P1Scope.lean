/-
Faithful Lean 4 implementation of P1 scope classification, streaming bundle filtering,
and standard body expectation verification (`checkStandardBodyChecks`).

Uses constant-memory streaming (`FormalCore.Json.Stream`) for large `named-programs-*.json`
documents while strictly matching the catalog identity, resolved-reference extraction,
manifest coverage, and transitive standard-body closure rules of design doc 07-04.
-/
import Lean.Data.Json
import Std.Data.HashSet
import Std.Data.HashMap
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Crypto.Sha256
import FormalCore.Repo.Roots

namespace FormalSuite.Exchange.P1Scope
open Lean
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Crypto.Sha256
open FormalCore.Repo.Roots

structure CatalogInfo where
  revision : Json
  profile : Json
  digest : String
  outsideNames : Std.HashSet String
  outsideList : Array String
  rawCatalog : Json

def CatalogInfo.identityJson (c : CatalogInfo) : Json :=
  Json.mkObj [
    ("revision", c.revision),
    ("profile", c.profile),
    ("digest", Json.str c.digest)
  ]

def loadCatalogInfo (formalRoot : System.FilePath) : IO CatalogInfo := do
  let catalogPath := formalRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json"
  let (_, digest) ← hashFile catalogPath
  let raw ← readFileStrict catalogPath
  let rev ← IO.ofExcept (raw.getObjVal? "revision")
  let prof ← IO.ofExcept (raw.getObjVal? "profile")
  let mut outSet : Std.HashSet String := {}
  match raw.getObjVal? "outside" with
  | .ok (.arr xs) =>
    for x in xs do
      let s ← IO.ofExcept x.getStr?
      outSet := outSet.insert s
  | _ => throw (IO.userError s!"{catalogPath}: missing or invalid 'outside' array")
  match raw.getObjVal? "definitions" with
  | .ok (.arr rows) =>
    for row in rows do
      match row.getObjVal? "scope" with
      | .ok (.obj kvs) =>
        if kvs.contains "outOfScope" then
          let k ← IO.ofExcept (row.getObjValAs? String "key")
          outSet := outSet.insert k
      | _ => pure ()
  | _ => throw (IO.userError s!"{catalogPath}: missing or invalid 'definitions' array")
  let outList := outSet.toArray.qsort (· < ·)
  return {
    revision := rev
    profile := prof
    digest := digest
    outsideNames := outSet
    outsideList := outList
    rawCatalog := raw
  }

/--
Extract resolved standard references from a single input's `builtins` and `stdlib` rows.
Mirrors `references`:
  1. `builtins.primitives` with `kind == "primitive"` -> `name`
  2. `stdlib.functions` -> `bodyKey`
  3. `stdlib.standardRefs` with `kind == "primitive"` -> `keys[1]`
  4. `stdlib.impls` -> `bodyKeys.methods` ++ `bodyKeys.supers` (second element of each pair)
-/
def resolvedReferences (builtinsRow stdlibRow : Json) : Except String (Std.HashSet String) := do
  let mut refs : Std.HashSet String := {}
  match builtinsRow.getObjVal? "primitives" with
  | .ok (.arr ps) =>
    for p in ps do
      let kind ← p.getObjValAs? String "kind"
      if kind == "primitive" then
        let name ← p.getObjValAs? String "name"
        refs := refs.insert name
  | _ => throw "builtins row missing 'primitives' array"
  match stdlibRow.getObjVal? "functions" with
  | .ok (.arr fs) =>
    for f in fs do
      let bk ← f.getObjValAs? String "bodyKey"
      refs := refs.insert bk
  | _ => throw "stdlib row missing 'functions' array"
  match stdlibRow.getObjVal? "standardRefs" with
  | .ok (.arr srs) =>
    for sr in srs do
      let kind ← sr.getObjValAs? String "kind"
      if kind == "primitive" then
        match sr.getObjVal? "keys" with
        | .ok (.arr ks) =>
          if ks.size < 2 then throw "stdlib standardRef 'keys' has fewer than 2 items"
          let k1 ← ks[1]!.getStr?
          refs := refs.insert k1
        | _ => throw "stdlib standardRef missing 'keys' array"
  | _ => throw "stdlib row missing 'standardRefs' array"
  match stdlibRow.getObjVal? "impls" with
  | .ok (.arr ims) =>
    for im in ims do
      let bks ← im.getObjVal? "bodyKeys"
      for field in ["methods", "supers"] do
        match bks.getObjVal? field with
        | .ok (.arr pairs) =>
          for pair in pairs do
            match pair with
            | .arr ps =>
              if ps.size < 2 then throw s!"stdlib impl bodyKeys.{field} entry too short"
              let k ← ps[1]!.getStr?
              refs := refs.insert k
            | _ => throw s!"stdlib impl bodyKeys.{field} entry not array"
        | _ => throw s!"stdlib impl bodyKeys missing '{field}'"
  | _ => throw "stdlib row missing 'impls' array"
  return refs

def outsideReferences (outsideSet : Std.HashSet String) (builtinsRow stdlibRow : Json) :
    Except String (Array String) := do
  let refs ← resolvedReferences builtinsRow stdlibRow
  let mut found : Array String := #[]
  for r in refs.toArray do
    if outsideSet.contains r then
      found := found.push r
  return found.qsort (· < ·)

private def pairKey (g n : String) : String := g ++ "\x00" ++ n

private def extractGroupName (row : Json) : Except String (String × String) := do
  let g ← row.getObjValAs? String "group"
  let n ← row.getObjValAs? String "name"
  return (g, n)

private def isRowExcluded (row : Json) : Except String Bool := do
  match row.getObjVal? "excluded" with
  | .ok (.arr xs) => return !xs.isEmpty
  | _ => throw "corpus row missing 'excluded' array"

structure ScopeRow where
  group : String
  name : String
  outsideNames : Option (Array String)
  outcome : String
  reason : Option Json := none
  deriving BEq, Inhabited

def ScopeRow.toJsonObj (r : ScopeRow) : Json :=
  let base : List (String × Json) := [
    ("group", Json.str r.group),
    ("name", Json.str r.name),
    ("outsideNames", match r.outsideNames with
      | none => Json.null
      | some xs => Json.arr (xs.map Json.str)),
    ("outcome", Json.str r.outcome)
  ]
  match r.reason with
  | none => Json.mkObj base
  | some rsn => Json.mkObj (base ++ [("reason", rsn)])

structure ScopeReportState where
  catalog : CatalogInfo
  output : System.FilePath
  order : Array (String × String) := #[]
  rows : Std.HashMap String ScopeRow := {}
  unlisted : Array (String × String) := #[]

def ScopeReportState.init (catalog : CatalogInfo) (output : System.FilePath) : ScopeReportState :=
  { catalog := catalog, output := output }

def ScopeReportState.checkIdentity (st : ScopeReportState) (tableVal : Json) (label : String) : IO Unit := do
  if canonical tableVal != canonical st.catalog.identityJson then
    throw (IO.userError s!"P1 export catalog identity differs in {label}")

def ScopeReportState.addRow (st : ScopeReportState) (g n : String)
    (names expectedNames : Array String) (outcome : String) : IO ScopeReportState := do
  let pk := pairKey g n
  if st.rows.contains pk then
    throw (IO.userError s!"({g}, {n}): duplicate P1 input")
  let expSorted := expectedNames.qsort (· < ·)
  if names != expSorted then
    throw (IO.userError s!"({g}, {n}): P1 outside names: expected {expSorted.toList}, got {names.toList}")
  let row : ScopeRow := {
    group := g
    name := n
    outsideNames := if outcome == "rustRejected" then none else some names
    outcome := outcome
  }
  return { st with order := st.order.push (g, n), rows := st.rows.insert pk row }

def ScopeReportState.addInput (st : ScopeReportState) (g n : String) (excluded : Bool)
    (bRow sRow : Json) (expected : Std.HashMap String (Array String)) : IO ScopeReportState := do
  let names ← IO.ofExcept (outsideReferences st.catalog.outsideNames bRow sRow)
  let outcome ← if excluded then
    if !names.isEmpty then
      throw (IO.userError s!"({g}, {n}): excluded input has standard references")
    pure "rustRejected"
  else if !names.isEmpty then
    pure "outside"
  else
    pure "uncompared"
  let exp := expected.getD (pairKey g n) #[]
  st.addRow g n names exp outcome

def ScopeReportState.observe (st : ScopeReportState) (g n : String) (exitCode : Nat)
    (reportPath : System.FilePath) (stderrText : String) : IO ScopeReportState := do
  let pk := pairKey g n
  let some row := st.rows[pk]?
    | throw (IO.userError s!"({g}, {n}): observe called for unknown input")
  if row.outcome != "uncompared" then return st
  if (exitCode == 0 || exitCode == 1) && (← reportPath.pathExists) then
    let rep ← readFileStrict reportPath
    let rg ← IO.ofExcept (rep.getObjValAs? String "group")
    let ri ← IO.ofExcept (rep.getObjValAs? String "input")
    if rg != g || ri != n then
      throw (IO.userError s!"({g}, {n}): surface report is for a different input ({rg}, {ri})")
    let res ← IO.ofExcept (rep.getObjVal? "result")
    if exitCode == 0 && canonical res == canonical (Json.mkObj [("ok", Json.bool true)]) then
      return { st with rows := st.rows.insert pk { row with outcome := "accepted" } }
    else if exitCode == 1 then
      match res.getObjValAs? Bool "ok", res.getObjVal? "error" with
      | .ok false, .ok err =>
        return { st with rows := st.rows.insert pk { row with outcome := "rejected", reason := some err } }
      | _, _ => return st
    else return st
  else if exitCode == 2 && stderrText.trimAscii.toString.startsWith "surfaceCheck: " then
    return { st with rows := st.rows.insert pk { row with outcome := "rejected", reason := some (Json.str stderrText.trimAscii.toString) } }
  else
    return st

def ScopeReportState.write (st : ScopeReportState) : IO Unit := do
  if st.order.isEmpty then
    throw (IO.userError "empty P1 scope report")
  let mut counts : Std.HashMap String Nat := {}
  let mut inputsJson : Array Json := #[]
  for (g, n) in st.order do
    let row := st.rows[pairKey g n]!
    inputsJson := inputsJson.push row.toJsonObj
    counts := counts.insert row.outcome (counts.getD row.outcome 0 + 1)
  let countPairs := (counts.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v)
  let unlistedJson := st.unlisted.map fun (g, n) => Json.mkObj [("group", Json.str g), ("name", Json.str n)]
  let report := Json.mkObj [
    ("catalogOutsideNames", Json.arr (st.catalog.outsideList.map Json.str)),
    ("inputs", Json.arr inputsJson),
    ("counts", Json.mkObj countPairs),
    ("unlistedInputs", Json.arr unlistedJson)
  ]
  writePretty st.output report

private def indexRowsStrict (rows : Array Json) (label : String) :
    IO (Array (String × String) × Std.HashMap String Json) := do
  let mut order : Array (String × String) := #[]
  let mut map : Std.HashMap String Json := {}
  for row in rows do
    let (g, n) ← IO.ofExcept (extractGroupName row)
    let pk := pairKey g n
    if map.contains pk then
      throw (IO.userError s!"{label}: duplicate P1 input key ({g}, {n})")
    order := order.push (g, n)
    map := map.insert pk row
  return (order, map)

def ScopeReportState.addExports (st : ScopeReportState) (corpus builtins stdlib : Json)
    (expected : Std.HashMap String (Array String)) (allowUnlisted : Bool := false) : IO ScopeReportState := do
  for (lbl, doc) in [("corpus", corpus), ("builtins", builtins), ("stdlib", stdlib)] do
    let tbl ← IO.ofExcept (doc.getObjVal? "standardTable")
    st.checkIdentity tbl lbl
  let cRows ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "corpus missing inputs")
  let bRows ← match builtins.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "builtins missing inputs")
  let sRows ← match stdlib.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "stdlib missing inputs")
  let (cOrder, cMap) ← indexRowsStrict cRows "corpus"
  let (_, bMap) ← indexRowsStrict bRows "builtins"
  let (_, sMap) ← indexRowsStrict sRows "stdlib"
  if cOrder.isEmpty || cMap.size != bMap.size || cMap.size != sMap.size then
    throw (IO.userError "P1 input coverage differs")
  for (g, n) in cOrder do
    let pk := pairKey g n
    if !bMap.contains pk || !sMap.contains pk then
      throw (IO.userError s!"P1 input coverage differs: missing ({g}, {n})")
  for (epk, _) in expected.toArray do
    if !cMap.contains epk then
      throw (IO.userError s!"P1 input coverage differs: expected key missing from corpus")
  let mut unlisted : Array (String × String) := #[]
  for (g, n) in cOrder do
    if !expected.contains (pairKey g n) then
      unlisted := unlisted.push (g, n)
  let unlistedSorted := unlisted.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  if !unlistedSorted.isEmpty && !allowUnlisted then
    throw (IO.userError s!"P1 inputs missing from manifest: {unlistedSorted.toList}")
  let mut cur := { st with unlisted := st.unlisted ++ unlistedSorted }
  for (g, n) in cOrder do
    let pk := pairKey g n
    let excl ← IO.ofExcept (isRowExcluded cMap[pk]!)
    cur ← cur.addInput g n excl bMap[pk]! sMap[pk]! expected
  return cur

/--
Constant-memory streaming version of `addExports` for the large `named-programs-*.json` files
.
Streams corpus to record `(group, name, excluded)` only, then streams builtins and stdlib to
compute resolved outside references without keeping the full corpus in memory.
-/
def ScopeReportState.addStreamedExports (st : ScopeReportState)
    (corpusPath builtinsPath stdlibPath : System.FilePath)
    (expected : Std.HashMap String (Array String)) (allowUnlisted : Bool := true) : IO ScopeReportState := do
  -- Pass 1: stream corpus (keep only (group, name, excluded))
  let cOrderRef ← IO.mkRef (#[] : Array (String × String))
  let cExclRef ← IO.mkRef ({} : Std.HashMap String Bool)
  let cHdr ← streamArrayFile corpusPath "inputs" fun _ _ raw => do
    let txt ← match String.fromUTF8? raw with
      | some s => pure s
      | none => throw (IO.userError s!"{corpusPath}: invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let (g, n) ← IO.ofExcept (extractGroupName elem)
    let excl ← IO.ofExcept (isRowExcluded elem)
    let pk := pairKey g n
    let curMap ← cExclRef.get
    if curMap.contains pk then
      throw (IO.userError s!"{corpusPath}: duplicate P1 input key ({g}, {n})")
    cOrderRef.modify (·.push (g, n))
    cExclRef.modify (·.insert pk excl)
  match cHdr.get? "standardTable" with
  | some tbl => st.checkIdentity tbl corpusPath.toString
  | none => throw (IO.userError s!"{corpusPath}: missing standardTable")
  let cOrder ← cOrderRef.get
  let cExcl ← cExclRef.get
  if cOrder.isEmpty then
    throw (IO.userError s!"{corpusPath}: empty inputs")
  -- Pass 2: stream builtins (keep only primitive names per key)
  let bRefsRef ← IO.mkRef ({} : Std.HashMap String (Array String))
  let bHdr ← streamArrayFile builtinsPath "inputs" fun _ _ raw => do
    let txt ← match String.fromUTF8? raw with
      | some s => pure s
      | none => throw (IO.userError s!"{builtinsPath}: invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let (g, n) ← IO.ofExcept (extractGroupName elem)
    let pk := pairKey g n
    let cur ← bRefsRef.get
    if cur.contains pk then
      throw (IO.userError s!"{builtinsPath}: duplicate P1 input key ({g}, {n})")
    let mut prims : Array String := #[]
    match elem.getObjVal? "primitives" with
    | .ok (.arr ps) =>
      for p in ps do
        let kind ← IO.ofExcept (p.getObjValAs? String "kind")
        if kind == "primitive" then
          let nm ← IO.ofExcept (p.getObjValAs? String "name")
          if st.catalog.outsideNames.contains nm then
            prims := prims.push nm
    | _ => throw (IO.userError s!"{builtinsPath}: row ({g}, {n}) missing primitives")
    bRefsRef.modify (·.insert pk prims)
  match bHdr.get? "standardTable" with
  | some tbl => st.checkIdentity tbl builtinsPath.toString
  | none => throw (IO.userError s!"{builtinsPath}: missing standardTable")
  let bRefs ← bRefsRef.get
  -- Pass 3: stream stdlib (keep only outside names per key)
  let sRefsRef ← IO.mkRef ({} : Std.HashMap String (Array String))
  let sHdr ← streamArrayFile stdlibPath "inputs" fun _ _ raw => do
    let txt ← match String.fromUTF8? raw with
      | some s => pure s
      | none => throw (IO.userError s!"{stdlibPath}: invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let (g, n) ← IO.ofExcept (extractGroupName elem)
    let pk := pairKey g n
    let cur ← sRefsRef.get
    if cur.contains pk then
      throw (IO.userError s!"{stdlibPath}: duplicate P1 input key ({g}, {n})")
    let mut outs : Array String := #[]
    match elem.getObjVal? "functions" with
    | .ok (.arr fs) =>
      for f in fs do
        let bk ← IO.ofExcept (f.getObjValAs? String "bodyKey")
        if st.catalog.outsideNames.contains bk then outs := outs.push bk
    | _ => throw (IO.userError s!"{stdlibPath}: row ({g}, {n}) missing functions")
    match elem.getObjVal? "standardRefs" with
    | .ok (.arr srs) =>
      for sr in srs do
        let kind ← IO.ofExcept (sr.getObjValAs? String "kind")
        if kind == "primitive" then
          match sr.getObjVal? "keys" with
          | .ok (.arr ks) =>
            if ks.size < 2 then throw (IO.userError s!"{stdlibPath}: short standardRef keys")
            let k1 ← IO.ofExcept ks[1]!.getStr?
            if st.catalog.outsideNames.contains k1 then outs := outs.push k1
          | _ => throw (IO.userError s!"{stdlibPath}: invalid standardRef keys")
    | _ => throw (IO.userError s!"{stdlibPath}: row ({g}, {n}) missing standardRefs")
    match elem.getObjVal? "impls" with
    | .ok (.arr ims) =>
      for im in ims do
        let bks ← IO.ofExcept (im.getObjVal? "bodyKeys")
        for field in ["methods", "supers"] do
          match bks.getObjVal? field with
          | .ok (.arr pairs) =>
            for pair in pairs do
              match pair with
              | .arr ps =>
                if ps.size < 2 then throw (IO.userError s!"{stdlibPath}: short bodyKeys.{field}")
                let k ← IO.ofExcept ps[1]!.getStr?
                if st.catalog.outsideNames.contains k then outs := outs.push k
              | _ => throw (IO.userError s!"{stdlibPath}: invalid bodyKeys.{field}")
          | _ => throw (IO.userError s!"{stdlibPath}: missing bodyKeys.{field}")
    | _ => throw (IO.userError s!"{stdlibPath}: row ({g}, {n}) missing impls")
    sRefsRef.modify (·.insert pk outs)
  match sHdr.get? "standardTable" with
  | some tbl => st.checkIdentity tbl stdlibPath.toString
  | none => throw (IO.userError s!"{stdlibPath}: missing standardTable")
  let sRefs ← sRefsRef.get
  -- Verify coverage
  if cExcl.size != bRefs.size || cExcl.size != sRefs.size then
    throw (IO.userError "P1 input coverage differs (size mismatch)")
  for (g, n) in cOrder do
    let pk := pairKey g n
    if !bRefs.contains pk || !sRefs.contains pk then
      throw (IO.userError s!"P1 input coverage differs: missing ({g}, {n})")
  for (epk, _) in expected.toArray do
    if !cExcl.contains epk then
      throw (IO.userError "P1 input coverage differs: expected key missing from corpus")
  let mut unlisted : Array (String × String) := #[]
  for (g, n) in cOrder do
    if !expected.contains (pairKey g n) then
      unlisted := unlisted.push (g, n)
  let unlistedSorted := unlisted.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  if !unlistedSorted.isEmpty && !allowUnlisted then
    throw (IO.userError s!"P1 inputs missing from manifest: {unlistedSorted.toList}")
  let mut cur := { st with unlisted := st.unlisted ++ unlistedSorted }
  for (g, n) in cOrder do
    let pk := pairKey g n
    let excl := cExcl[pk]!
    let mut nameSet : Std.HashSet String := {}
    for x in bRefs[pk]! do nameSet := nameSet.insert x
    for x in sRefs[pk]! do nameSet := nameSet.insert x
    let names := nameSet.toArray.qsort (· < ·)
    let outcome ← if excl then
      if !names.isEmpty then
        throw (IO.userError s!"({g}, {n}): excluded input has standard references")
      pure "rustRejected"
    else if !names.isEmpty then
      pure "outside"
    else
      pure "uncompared"
    let exp := expected.getD pk #[]
    cur ← cur.addRow g n names exp outcome
  return cur

def compareStem (dir : System.FilePath) (stem : String)
    (expected : Std.HashMap String (Array String)) (st : ScopeReportState)
    (allowUnlisted : Bool := false) : IO ScopeReportState := do
  let corpus ← readFileStrict (dir / s!"{stem}corpus.json")
  let builtins ← readFileStrict (dir / s!"{stem}builtins.json")
  let stdlib ← readFileStrict (dir / s!"{stem}stdlib.json")
  st.addExports corpus builtins stdlib expected allowUnlisted

private def parseStringArray (j : Json) : Except String (Array String) := do
  match j with
  | .arr xs => xs.mapM (·.getStr?)
  | _ => throw "expected JSON string array"

def expectedInputsMap (rows : Array Json) (byGroup : Option Json := none) :
    IO (Std.HashMap String (Array String)) := do
  let mut defaults : Std.HashMap String (Array String) := {}
  if let some bg := byGroup then
    match bg with
    | .obj kvs =>
      for (k, v) in kvs.toArray do
        defaults := defaults.insert k (← IO.ofExcept (parseStringArray v))
    | _ => throw (IO.userError "p1OutsideByGroup must be an object")
  let mut res : Std.HashMap String (Array String) := {}
  for row in rows do
    let (g, n) ← IO.ofExcept (extractGroupName row)
    let pk := pairKey g n
    if res.contains pk then
      throw (IO.userError s!"duplicate P1 expected key ({g}, {n})")
    let outs ← match row.getObjVal? "p1Outside" with
      | .ok v => IO.ofExcept (parseStringArray v)
      | .error _ => pure (defaults.getD g #[])
    res := res.insert pk outs
  return res

/-- Verify P1 scope for a single batch3 profile (writes `p1-scope.json`). -/
def runBatch3Scope (catalog : CatalogInfo) (profileDir : System.FilePath) (expectedProfile : Json) :
    IO ScopeReportState := do
  let mut inputsMap : Std.HashSet String := {}
  match expectedProfile.getObjVal? "inputs" with
  | .ok (.obj kvs) =>
    for (k, _) in kvs.toArray do inputsMap := inputsMap.insert k
  | _ => throw (IO.userError "batch3 manifest profile missing 'inputs' object")
  let mut outsideByInput : Std.HashMap String (Array String) := {}
  match expectedProfile.getObjVal? "p1Outside" with
  | .ok (.obj kvs) =>
    for (k, v) in kvs.toArray do
      if !inputsMap.contains k then
        throw (IO.userError s!"P1 outside names for an unknown batch3 input: {k}")
      outsideByInput := outsideByInput.insert k (← IO.ofExcept (parseStringArray v))
  | .error _ => pure ()
  | _ => throw (IO.userError "batch3 manifest profile 'p1Outside' must be an object")
  let mut expected : Std.HashMap String (Array String) := {}
  for name in inputsMap.toArray do
    expected := expected.insert (pairKey "golden" name) (outsideByInput.getD name #[])
  let st := ScopeReportState.init catalog (profileDir / "p1-scope.json")
  let st' ← compareStem profileDir "" expected st false
  st'.write
  return st'

/-- Full `p1-scope` stage (mirrors `main`). -/
def runP1ScopeStage (formalRoot : System.FilePath) (exportsDir : System.FilePath)
    (rangeExpectedPath : System.FilePath) (outDir : System.FilePath) : IO Unit := do
  let catalog ← loadCatalogInfo formalRoot
  let manifestsDir := formalRoot / "exchange" / "desugar_export"
  let exManifest ← readFileStrict (manifestsDir / "exchange-manifest.json")
  -- 1. Named scope: 10 named stems + named-programs (streamed)
  let mut namedSt := ScopeReportState.init catalog (outDir / "p1-scope-named.json")
  match exManifest.getObjVal? "named" with
  | .ok (.arr entries) =>
    for entry in entries do
      let stem ← IO.ofExcept (entry.getObjValAs? String "stem")
      let outs ← match entry.getObjVal? "p1Outside" with
        | .ok v => IO.ofExcept (parseStringArray v)
        | .error _ => pure #[]
      let exp := ({} : Std.HashMap String (Array String)).insert (pairKey "golden" stem) outs
      namedSt ← compareStem exportsDir (stem ++ "-") exp namedSt false
  | _ => throw (IO.userError "exchange-manifest.json missing 'named' array")
  let progRows ← match exManifest.getObjVal? "programs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "exchange-manifest.json missing 'programs' array")
  let byGroup := exManifest.getObjVal? "p1OutsideByGroup" |>.toOption
  let progExp ← expectedInputsMap progRows byGroup
  namedSt ← namedSt.addStreamedExports
    (exportsDir / "named-programs-corpus.json")
    (exportsDir / "named-programs-builtins.json")
    (exportsDir / "named-programs-stdlib.json")
    progExp true
  namedSt.write
  -- 2. Batch3 scope: all 8 profiles
  let b3Manifest ← readFileStrict (manifestsDir / "batch3" / "manifest.json")
  match b3Manifest.getObjVal? "profiles" with
  | .ok (.obj profiles) =>
    for (profName, profExpected) in profiles.toArray do
      let profOut := outDir / "batch3" / profName
      IO.FS.createDirAll profOut
      -- Check against exportsDir / "batch3" / profName, write report to profOut / "p1-scope.json"
      let mut inputsSet : Std.HashSet String := {}
      match profExpected.getObjVal? "inputs" with
      | .ok (.obj kvs) => for (k, _) in kvs.toArray do inputsSet := inputsSet.insert k
      | _ => throw (IO.userError s!"batch3 manifest '{profName}' missing inputs")
      let mut outMap : Std.HashMap String (Array String) := {}
      match profExpected.getObjVal? "p1Outside" with
      | .ok (.obj kvs) =>
        for (k, v) in kvs.toArray do
          if !inputsSet.contains k then
            throw (IO.userError s!"P1 outside names for an unknown batch3 input: {k}")
          outMap := outMap.insert k (← IO.ofExcept (parseStringArray v))
      | .ok .null => pure ()
      | .error _ => pure ()
      | .ok other =>
        throw (IO.userError s!"batch3 manifest '{profName}': invalid p1Outside (expected object, got {Json.compress other})")
      let mut exp : Std.HashMap String (Array String) := {}
      for nm in inputsSet.toArray do
        exp := exp.insert (pairKey "golden" nm) (outMap.getD nm #[])
      let st := ScopeReportState.init catalog (profOut / "p1-scope.json")
      let st' ← compareStem (exportsDir / "batch3" / profName) "" exp st false
      st'.write
  | _ => throw (IO.userError "batch3/manifest.json missing 'profiles' object")
  -- 3. Range scope
  let rangeExpected ← readFileStrict rangeExpectedPath
  let rangeDir := exportsDir / "range-sources"
  let observed ← readFileStrict (rangeDir / "rust-observed.json")
  let expCases ← match rangeExpected.getObjVal? "cases" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "range-sources/expected.json missing 'cases'")
  let obsRows ← match observed with
    | .arr xs => pure xs
    | _ => throw (IO.userError "range-sources/rust-observed.json must be a JSON array")
  if expCases.size != obsRows.size then
    throw (IO.userError s!"P1 range source coverage differs: expected {expCases.size}, observed {obsRows.size}")
  let mut rangeSt := ScopeReportState.init catalog (outDir / "range-source-comparison" / "p1-scope.json")
  for i in [:expCases.size] do
    let row := expCases[i]!
    let actual := obsRows[i]!
    let eName ← IO.ofExcept (row.getObjValAs? String "name")
    let aName ← IO.ofExcept (actual.getObjValAs? String "name")
    if eName != aName then
      throw (IO.userError s!"P1 range source coverage differs at index {i}: expected '{eName}', got '{aName}'")
    let exitCode ← IO.ofExcept (row.getObjValAs? Nat "exit")
    let accepted ← IO.ofExcept (actual.getObjValAs? Bool "accepted")
    if accepted != (exitCode == 0) then
      throw (IO.userError s!"(golden, {eName}): Rust acceptance differs")
    let outs ← match row.getObjVal? "p1Outside" with
      | .ok v => IO.ofExcept (parseStringArray v)
      | .error _ => pure #[]
    if accepted then
      let exp := ({} : Std.HashMap String (Array String)).insert (pairKey "golden" eName) outs
      rangeSt ← compareStem (rangeDir / eName) "named-programs-" exp rangeSt false
    else
      rangeSt ← rangeSt.addRow "golden" eName #[] outs "rustRejected"
  rangeSt.write

structure OutsideInputRow where
  group : String
  input : String
  names : Array String
  definitions : Nat
  deriving BEq, Repr, ToJson, FromJson

private def writeStreamHeaderWithOverride (h : IO.FS.Handle) (hdr : StreamHeader)
    (overrideAnnotations : Option Json) (arrayField : String := "inputs") : IO Unit := do
  h.putStr "{"
  for (k, v) in hdr.fields do
    let val := if k == "annotations" then overrideAnnotations.getD v else v
    h.putStr (Json.compress (.str k) ++ ":" ++ Json.compress val ++ ",")
  h.putStr (Json.compress (.str arrayField) ++ ":[")

/-- Load approved `outOfScope` program keys (`group ++ "\x00" ++ input`) from `formal-surface-expectations.json`. -/
def loadApprovedOutside (formalRoot : System.FilePath) : IO (Std.HashSet String) := do
  let expPath := formalRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
  if !(← expPath.pathExists) then
    throw (IO.userError s!"missing approved surface expectations file: {expPath}")
  let expDoc ← readFileStrict expPath
  let entriesArr ← match expDoc with
    | .arr xs => pure xs
    | _ => match expDoc.getObjVal? "entries" with
      | .ok (.arr xs) => pure xs
      | _ => throw (IO.userError s!"invalid surface expectations JSON format at {expPath}")
  let mut approved : Std.HashSet String := {}
  for entry in entriesArr do
    let comp := (entry.getObjValAs? String "comparison").toOption.getD ""
    let reason := (entry.getObjValAs? String "reason").toOption.getD ""
    match entry.getObjVal? "key" with
    | .ok k =>
      let kind := (k.getObjValAs? String "kind").toOption.getD ""
      if kind == "program" && comp == "notComparable" && reason == "outOfScope" then
        let eg ← IO.ofExcept (k.getObjValAs? String "group")
        let ei ← IO.ofExcept (k.getObjValAs? String "input")
        approved := approved.insert (pairKey eg ei)
    | _ => pure ()
  return approved

/--
Streaming constant-memory implementation of the scoped-documents preparation
(`prepareScopedProgramDocuments`) plus the approved `outOfScope` check against
`scripts/check/fixtures/formal-surface-expectations.json`.
-/
def prepareScopedProgramDocuments (formalRoot srcDir outScopeDir : System.FilePath)
    (checkApprovedOutside : Bool := true) (writeCorpus : Bool := true) : IO (Array OutsideInputRow) := do
  let catalog ← loadCatalogInfo formalRoot
  let corpusPath := srcDir / "named-programs-corpus.json"
  let builtinsPath := srcDir / "named-programs-builtins.json"
  let stdlibPath := srcDir / "named-programs-stdlib.json"
  let coveragePath := srcDir / "named-programs-coverage.json"
  -- Pass 1: stream builtins & stdlib to determine exact outside references per input (and check identity + order)
  let bOrderRef ← IO.mkRef (#[] : Array (String × String))
  let bOutRef ← IO.mkRef ({} : Std.HashMap String (Array String))
  let bHdr ← streamArrayFile builtinsPath "inputs" fun _ _ raw => do
    let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError "builtins invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let (g, n) ← IO.ofExcept (extractGroupName elem)
    let pk := pairKey g n
    let mut found : Array String := #[]
    match elem.getObjVal? "primitives" with
    | .ok (.arr ps) =>
      for p in ps do
        if (← IO.ofExcept (p.getObjValAs? String "kind")) == "primitive" then
          let nm ← IO.ofExcept (p.getObjValAs? String "name")
          if catalog.outsideNames.contains nm then found := found.push nm
    | _ => throw (IO.userError s!"builtins ({g},{n}) missing primitives")
    bOrderRef.modify (·.push (g, n))
    bOutRef.modify (·.insert pk found)
  let corpusVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tableVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covProgVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")
  match bHdr.get? "version" with
  | some (.num v) => if v != (tableVer : JsonNumber) then throw (IO.userError s!"builtins version mismatch: {v}")
  | _ => throw (IO.userError "builtins missing version")
  match bHdr.get? "standardTable" with
  | some tbl => if canonical tbl != canonical catalog.identityJson then throw (IO.userError "builtins standardTable identity differs")
  | none => throw (IO.userError "builtins missing standardTable")
  let bOrder ← bOrderRef.get
  let bOut ← bOutRef.get

  let sOrderRef ← IO.mkRef (#[] : Array (String × String))
  let removedOrderRef ← IO.mkRef (#[] : Array (String × String × Array String))
  let removedSetRef ← IO.mkRef ({} : Std.HashSet String)
  let sHdr ← streamArrayFile stdlibPath "inputs" fun idx _ raw => do
    let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError "stdlib invalid UTF-8")
    let elem ← IO.ofExcept (parseStrict txt)
    let (g, n) ← IO.ofExcept (extractGroupName elem)
    if idx >= bOrder.size || bOrder[idx]! != (g, n) then
      throw (IO.userError "P1 scope sidecar input order differs")
    let pk := pairKey g n
    let mut set : Std.HashSet String := {}
    for x in bOut.getD pk #[] do set := set.insert x
    match elem.getObjVal? "functions" with
    | .ok (.arr fs) =>
      for f in fs do
        let bk ← IO.ofExcept (f.getObjValAs? String "bodyKey")
        if catalog.outsideNames.contains bk then set := set.insert bk
    | _ => throw (IO.userError s!"stdlib ({g},{n}) missing functions")
    match elem.getObjVal? "standardRefs" with
    | .ok (.arr srs) =>
      for sr in srs do
        if (← IO.ofExcept (sr.getObjValAs? String "kind")) == "primitive" then
          match sr.getObjVal? "keys" with
          | .ok (.arr ks) =>
            if ks.size < 2 then throw (IO.userError "stdlib short standardRef keys")
            let k1 ← IO.ofExcept ks[1]!.getStr?
            if catalog.outsideNames.contains k1 then set := set.insert k1
          | _ => throw (IO.userError "stdlib invalid standardRef keys")
    | _ => throw (IO.userError s!"stdlib ({g},{n}) missing standardRefs")
    match elem.getObjVal? "impls" with
    | .ok (.arr ims) =>
      for im in ims do
        let bks ← IO.ofExcept (im.getObjVal? "bodyKeys")
        for field in ["methods", "supers"] do
          match bks.getObjVal? field with
          | .ok (.arr pairs) =>
            for pair in pairs do
              match pair with
              | .arr ps =>
                if ps.size < 2 then throw (IO.userError s!"stdlib short bodyKeys.{field}")
                let k ← IO.ofExcept ps[1]!.getStr?
                if catalog.outsideNames.contains k then set := set.insert k
              | _ => throw (IO.userError s!"stdlib invalid bodyKeys.{field}")
          | _ => throw (IO.userError s!"stdlib missing bodyKeys.{field}")
    | _ => throw (IO.userError s!"stdlib ({g},{n}) missing impls")
    sOrderRef.modify (·.push (g, n))
    if !set.isEmpty then
      let sorted := set.toArray.qsort (· < ·)
      removedOrderRef.modify (·.push (g, n, sorted))
      removedSetRef.modify (·.insert pk)
  match sHdr.get? "version" with
  | some (.num v) => if v != (tableVer : JsonNumber) then throw (IO.userError s!"stdlib version mismatch: {v}")
  | _ => throw (IO.userError "stdlib missing version")
  match sHdr.get? "standardTable" with
  | some tbl => if canonical tbl != canonical catalog.identityJson then throw (IO.userError "stdlib standardTable identity differs")
  | none => throw (IO.userError "stdlib missing standardTable")
  if (← sOrderRef.get).size != bOrder.size then
    throw (IO.userError "P1 scope sidecar input count differs")

  let removedList ← removedOrderRef.get
  let removedSet ← removedSetRef.get

  -- Required check against approved outOfScope expectations in formal-surface-expectations.json
  if checkApprovedOutside then
    let expPath := formalRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json"
    if !(← expPath.pathExists) then
      throw (IO.userError s!"missing approved surface expectations file: {expPath}")
    let expDoc ← readFileStrict expPath
    let mut approved : Array (String × String) := #[]
    let entriesArr ← match expDoc with
      | .arr xs => pure xs
      | _ => match expDoc.getObjVal? "entries" with
        | .ok (.arr xs) => pure xs
        | _ => throw (IO.userError s!"invalid surface expectations JSON format at {expPath}")
    for entry in entriesArr do
      let comp := (entry.getObjValAs? String "comparison").toOption.getD ""
      let reason := (entry.getObjValAs? String "reason").toOption.getD ""
      match entry.getObjVal? "key" with
      | .ok k =>
        let kind := (k.getObjValAs? String "kind").toOption.getD ""
        if kind == "program" && comp == "notComparable" && reason == "outOfScope" then
          let eg ← IO.ofExcept (k.getObjValAs? String "group")
          let ei ← IO.ofExcept (k.getObjValAs? String "input")
          approved := approved.push (eg, ei)
      | _ => pure ()
    let approvedSorted := approved.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
    let actualSorted := (removedList.map (fun (g, n, _) => (g, n))).qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
    if actualSorted != approvedSorted then
      throw (IO.userError s!"removed P1 inputs ({actualSorted.size}) differ from approved outOfScope expectations ({approvedSorted.size})")

  IO.FS.createDirAll outScopeDir

  -- Pass 2: stream corpus -> write filtered corpus in O(1) RAM while recomputing `annotations` totals,
  -- recording definition counts for removed inputs, and hashing every kept row for downstream verification.
  let defCountsRef ← IO.mkRef ({} : Std.HashMap String Nat)
  let annTotalsRef ← IO.mkRef (({} : Std.HashMap String (Nat × Nat)).insert "tailMatch" (0, 0))
  let keptCorpusRef ← IO.mkRef (0 : Nat)
  let corpusHashesRef ← IO.mkRef (#[] : Array Json)
  let corpusHeaderRef ← IO.mkRef (Json.null)
  let cDst := outScopeDir / "named-programs-corpus.json"
  let cBodyTmp : System.FilePath := s!"{cDst}.body.tmp"
  let hBody? ← if writeCorpus then pure (some (← IO.FS.Handle.mk cBodyTmp .write)) else pure none
  try
    let cOrderCheckRef ← IO.mkRef (0 : Nat)
    let cHdr ← streamArrayFile corpusPath "inputs" fun idx _ raw => do
      let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError "corpus invalid UTF-8")
      let elem ← IO.ofExcept (parseStrict txt)
      let (g, n) ← IO.ofExcept (extractGroupName elem)
      if idx >= bOrder.size || bOrder[idx]! != (g, n) then
        throw (IO.userError "P1 scope document input order differs (corpus)")
      cOrderCheckRef.set (idx + 1)
      let pk := pairKey g n
      let defs ← match elem.getObjVal? "definitions" with
        | .ok (.arr ds) => pure ds
        | _ => throw (IO.userError s!"corpus ({g},{n}) missing definitions")
      if removedSet.contains pk then
        defCountsRef.modify (·.insert pk defs.size)
      else
        -- Accumulate annotation totals strictly from kept definitions
        let mut totals ← annTotalsRef.get
        for d in defs do
          match d.getObjVal? "annotations" with
          | .ok (.obj kvs) =>
            for (ak, av) in kvs.toArray do
              match av with
              | .arr vs =>
                if vs.size != 2 then
                  throw (IO.userError s!"corpus ({g},{n}): annotation '{ak}' must have length 2, got {vs.size}")
                let v0 ← IO.ofExcept vs[0]!.getNat?
                let v1 ← IO.ofExcept vs[1]!.getNat?
                let (a0, a1) := totals.getD ak (0, 0)
                totals := totals.insert ak (a0 + v0, a1 + v1)
              | other =>
                throw (IO.userError s!"corpus ({g},{n}): invalid annotation value for '{ak}': {Json.compress other}")
          | .ok .null => pure ()
          | .error _ => pure ()
          | .ok other =>
            throw (IO.userError s!"corpus ({g},{n}): invalid definition annotations object: {Json.compress other}")
        annTotalsRef.set totals
        let rowSha := hashBytes raw
        corpusHashesRef.modify (·.push (Json.mkObj [("group", Json.str g), ("input", Json.str n), ("sha256", Json.str rowSha)]))
        if let some hBody := hBody? then
          let k ← keptCorpusRef.modifyGet fun c => (c, c + 1)
          if k > 0 then hBody.putStr ","
          hBody.write raw
    if (← cOrderCheckRef.get) != bOrder.size then
      throw (IO.userError "P1 scope corpus input count differs")
    match cHdr.get? "version" with
    | some (.num v) => if v != (corpusVer : JsonNumber) then throw (IO.userError s!"corpus version mismatch: {v}")
    | _ => throw (IO.userError "corpus missing version")
    match cHdr.get? "standardTable" with
    | some tbl => if canonical tbl != canonical catalog.identityJson then throw (IO.userError "corpus standardTable identity differs")
    | none => throw (IO.userError "corpus missing standardTable")
    let annMap ← annTotalsRef.get
    let annJson := Json.mkObj (annMap.toList.map fun (k, (a, b)) => (k, Json.arr #[toJson a, toJson b]))
    let hdrFields := cHdr.fields.map fun (k, v) =>
      if k == "annotations" then (k, annJson) else (k, v)
    corpusHeaderRef.set (Json.mkObj hdrFields)
    if let some hBody := hBody? then
      hBody.flush
      let hout ← IO.FS.Handle.mk cDst .write
      writeStreamHeaderWithOverride hout cHdr (if (cHdr.get? "annotations").isSome then some annJson else none) "inputs"
      let hRead ← IO.FS.Handle.mk cBodyTmp .read
      repeat do
        let chunk ← hRead.read 65536
        if chunk.isEmpty then break
        hout.write chunk
      hout.putStr "]}\n"
      hout.flush
  finally
    if (← cBodyTmp.pathExists) then IO.FS.removeFile cBodyTmp

  -- Pass 3: stream builtins, stdlib, coverage and record per-row SHA-256 digests
  let filterSimple (src dst : System.FilePath) (expectedVer : Nat) (label : String) : IO (Json × Array Json) := do
    let tmp : System.FilePath := s!"{dst}.body.tmp"
    let hb ← IO.FS.Handle.mk tmp .write
    let rowHashesRef ← IO.mkRef (#[] : Array Json)
    try
      let keptRef ← IO.mkRef (0 : Nat)
      let cntRef ← IO.mkRef (0 : Nat)
      let hdr ← streamArrayFile src "inputs" fun idx _ raw => do
        let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"{label} invalid UTF-8")
        let elem ← IO.ofExcept (parseStrict txt)
        let (g, n) ← IO.ofExcept (extractGroupName elem)
        if idx >= bOrder.size || bOrder[idx]! != (g, n) then
          throw (IO.userError s!"P1 scope document input order differs ({label})")
        cntRef.set (idx + 1)
        if !removedSet.contains (pairKey g n) then
          let rowSha := hashBytes raw
          rowHashesRef.modify (·.push (Json.mkObj [("group", Json.str g), ("input", Json.str n), ("sha256", Json.str rowSha)]))
          let k ← keptRef.modifyGet fun c => (c, c + 1)
          if k > 0 then hb.putStr ","
          hb.write raw
      if (← cntRef.get) != bOrder.size then
        throw (IO.userError s!"P1 scope {label} input count differs")
      match hdr.get? "version" with
      | some (.num v) => if v != (expectedVer : JsonNumber) then throw (IO.userError s!"{label} version mismatch: {v}")
      | _ => throw (IO.userError s!"{label} missing version")
      hb.flush
      let hout ← IO.FS.Handle.mk dst .write
      writeStreamHeaderWithOverride hout hdr none "inputs"
      let hr ← IO.FS.Handle.mk tmp .read
      repeat do
        let chunk ← hr.read 65536
        if chunk.isEmpty then break
        hout.write chunk
      hout.putStr "]}\n"
      hout.flush
      return (Json.mkObj hdr.fields, ← rowHashesRef.get)
    finally
      if (← tmp.pathExists) then IO.FS.removeFile tmp

  let (bHdrJson, bRowHashes) ← filterSimple builtinsPath (outScopeDir / "named-programs-builtins.json") tableVer "builtins"
  let (sHdrJson, sRowHashes) ← filterSimple stdlibPath (outScopeDir / "named-programs-stdlib.json") tableVer "stdlib"
  let (covHdrJson, covRowHashes) ← filterSimple coveragePath (outScopeDir / "named-programs-coverage.json") covProgVer "coverage"

  -- Persist compact per-row SHA-256 index for downstream `named-final` verification even after multi-GB corpus cleanup
  let mkDocIndex (hdrJ : Json) (rows : Array Json) : Json :=
    Json.mkObj [("header", hdrJ), ("rows", Json.arr rows)]
  writePretty (outScopeDir / "scoped-hashes.json") (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("documents", Json.mkObj [
      ("named-programs-corpus.json", mkDocIndex (← corpusHeaderRef.get) (← corpusHashesRef.get)),
      ("named-programs-builtins.json", mkDocIndex bHdrJson bRowHashes),
      ("named-programs-stdlib.json", mkDocIndex sHdrJson sRowHashes),
      ("named-programs-coverage.json", mkDocIndex covHdrJson covRowHashes)
    ])
  ])

  let defCounts ← defCountsRef.get
  let outsideRows : Array OutsideInputRow := removedList.map fun (g, n, names) =>
    { group := g, input := n, names := names, definitions := defCounts.getD (pairKey g n) 0 }
  writePretty (outScopeDir / "outside-inputs.json") (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("inputs", toJson outsideRows)
  ])
  return outsideRows

/-! ## Standard body expectation verification (`checkStandardBodyChecks`) -/

private def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Extract all `"<prefix><digits>"` string literals from a Lean source string. -/
private def extractPrefixedNumberStrings (src : String) (prefixes : List String) : Array String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '"' then
      let start := i + 1
      let mut j := start
      while j < n && cs[j]! != '"' do
        if cs[j]! == '\\' && j + 1 < n then j := j + 2 else j := j + 1
      if j < n then
        let s := String.ofList (cs.extract start j).toList
        let matched := prefixes.any fun p =>
          if s.startsWith p then
            let rest := (s.drop p.length).toString
            !rest.isEmpty && rest.toList.all isDigitChar
          else false
        if matched then
          out := out.push s
        i := j + 1
      else
        break
    else
      i := i + 1
  return out

/-- Extract second string from every `("fn:<digits>", "<name>")` pair in `CoreLinks.lean`. -/
private def extractCoreLinks (src : String) : Std.HashSet String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Std.HashSet String := {}
  let mut i : Nat := 0
  while i + 6 < n do
    if cs[i]! == '(' && cs[i+1]! == '"' && cs[i+2]! == 'f' && cs[i+3]! == 'n' && cs[i+4]! == ':' then
      let mut j := i + 5
      let dStart := j
      while j < n && isDigitChar cs[j]! do j := j + 1
      if j > dStart && j + 4 < n && cs[j]! == '"' && cs[j+1]! == ',' && cs[j+2]! == ' ' && cs[j+3]! == '"' then
        let kStart := j + 4
        let mut k := kStart
        while k < n && cs[k]! != '"' do k := k + 1
        if k < n then
          let key := String.ofList (cs.extract kStart k).toList
          out := out.insert key
          i := k + 1
          continue
    i := i + 1
  return out

/-- Extract all `"fn:<digits>"` strings inside `def deferred : List String := [...]` blocks in `Inventory.lean`. -/
private def extractDeferredBundles (src : String) : Except String (Array (Array String)) := do
  let marker := "def deferred : List String := ["
  let parts := src.splitOn marker
  if parts.length <= 1 then
    throw "Inventory.lean: no 'def deferred' definitions found"
  let mut bundles : Array (Array String) := #[]
  for part in parts.tail! do
    match part.splitOn "]" with
    | inner :: _ =>
      bundles := bundles.push (extractPrefixedNumberStrings inner ["fn:"])
    | [] => throw "Inventory.lean: unterminated deferred list"
  return bundles

/-- Collect all referenced `(targetKind, name)` edges from a JSON subtree (`funName`, `funDicts`, `fnRef`, `impl`, `dict`). -/
private partial def collectStdRefEdges (j : Json) (acc : Array (String × String)) : Array (String × String) :=
  match j with
  | .arr xs => xs.foldl (fun a x => collectStdRefEdges x a) acc
  | .obj kvs =>
    kvs.toArray.foldl (fun a (k, v) =>
      let a1 :=
        if k == "funName" || k == "funDicts" || k == "fnRef" || k == "impl" || k == "dict" then
          match v.getObjValAs? String "name" with
          | .ok nm =>
            let tk := if k == "impl" || k == "dict" then "implementation" else "definition"
            a.push (tk, nm)
          | .error _ => a
        else a
      collectStdRefEdges v a1
    ) acc
  | _ => acc

/--
Indexed standard-body rows check (`checkStandardBodyRowsIndexed`).
Computes the transitive closure of expected standard functions & implementations from
`catalog.json` + `StandardBodyBundles/{CoreLinks,CatalogKeys,Inventory}.lean`, asserts
exact set equality of `standardBody == true` outcomes, `standardBodies` counts, zero
mismatched standard bodies, and `tailMatchAgrees == true`, and returns the verified count.
-/
def checkStandardBodyRowsIndexed (formalRoot : System.FilePath) (report : Json)
    (inputOrder : Array (String × String)) (sMap : Std.HashMap String Json)
    (excludedKeys : Std.HashSet String)
    (rejectedKeys : Std.HashSet String := {}) (outsideKeys : Std.HashSet String := {}) : IO Nat := do
  let exDir := formalRoot / "Benitoite" / "Exchange"
  let catalog ← readFileStrict (exDir / "standard" / "catalog.json")
  let bundlesDir := exDir / "StandardBodyBundles"
  let coreSrc ← IO.FS.readFile (bundlesDir / "CoreLinks.lean")
  let capSrc ← IO.FS.readFile (bundlesDir / "CatalogKeys.lean")
  let invSrc ← IO.FS.readFile (bundlesDir / "Inventory.lean")
  let core := extractCoreLinks coreSrc
  let captureKeys := extractPrefixedNumberStrings capSrc ["fn:", "impl:"]
  let rows ← match catalog.getObjVal? "definitions" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "catalog.json missing definitions")
  let mut capSet : Std.HashSet String := {}
  for ck in captureKeys do capSet := capSet.insert ck
  if captureKeys.size != capSet.size || captureKeys.size != rows.size then
    throw (IO.userError s!"standard body capture keys mismatch ({captureKeys.size} vs {rows.size})")
  let deferredBundles ← IO.ofExcept (extractDeferredBundles invSrc)
  if deferredBundles.size != 8 then
    throw (IO.userError s!"standard body bundles: expected 8, got {deferredBundles.size}")
  let mut waiting : Std.HashSet String := {}
  for b in deferredBundles do
    for k in b do
      if !capSet.contains k then
        throw (IO.userError s!"standard body deferred key not in capture keys: {k}")
      waiting := waiting.insert k
  let mut ineligible : Std.HashSet String := {}
  for i in [:rows.size] do
    if waiting.contains captureKeys[i]! then
      let rk ← IO.ofExcept (rows[i]!.getObjValAs? String "key")
      ineligible := ineligible.insert rk
  let mut bodies : Std.HashMap String Json := {}
  for row in rows do
    let rk ← IO.ofExcept (row.getObjValAs? String "key")
    if bodies.contains rk then throw (IO.userError s!"duplicate catalog definition key: {rk}")
    bodies := bodies.insert rk row
  let mut impls : Std.HashMap String Json := {}
  match catalog.getObjVal? "implementations" with
  | .ok (.arr xs) =>
    for row in xs do
      let rk ← IO.ofExcept (row.getObjValAs? String "key")
      if impls.contains rk then throw (IO.userError s!"duplicate catalog implementation key: {rk}")
      impls := impls.insert rk row
  | _ => throw (IO.userError "catalog.json missing implementations")
  let legacyList : List String :=
    ["Trait.Semigroup.String", "Trait.Monoid.String"] ++
    ["Integer", "Float", "Integer8", "Integer16", "Integer32", "UnsignedInteger16",
     "UnsignedInteger32", "UnsignedInteger64", "Float32", "Decimal", "Byte"].map (s!"Trait.Show.{·}")
  let mut legacy : Std.HashSet String := {}
  for k in legacyList do
    if !impls.contains k then
      throw (IO.userError s!"retained standard implementation key missing: {k}")
    legacy := legacy.insert k

  -- Verify preparationErrors match rejectedKeys
  let mut prepFailures : Std.HashSet String := {}
  let mut prepCount : Nat := 0
  match report.getObjVal? "preparationErrors" with
  | .ok (.arr errs) =>
    for e in errs do
      let g ← IO.ofExcept (e.getObjValAs? String "group")
      let i ← IO.ofExcept (e.getObjValAs? String "input")
      prepFailures := prepFailures.insert (pairKey g i)
      prepCount := prepCount + 1
  | _ => throw (IO.userError "surfaceCheckAll report missing preparationErrors")
  if prepCount != prepFailures.size || prepFailures.size != rejectedKeys.size ||
      prepFailures.toArray.any (fun k => !rejectedKeys.contains k) then
    throw (IO.userError "standard body expectation preparation rejections differ")

  if inputOrder.size != sMap.size || inputOrder.any (fun (g, n) => !sMap.contains (pairKey g n)) then
    throw (IO.userError "standard body expectation input keys differ")

  -- Compute expected set of `(group, input, kind, name)` encoded as 4-part null-separated key
  let mkQuad (g i k nm : String) : String := g ++ "\x00" ++ i ++ "\x00" ++ k ++ "\x00" ++ nm
  let mut expected : Std.HashSet String := {}
  for (g, n) in inputOrder do
    let pk := pairKey g n
    if excludedKeys.contains pk || rejectedKeys.contains pk || outsideKeys.contains pk then continue
    let sRow := sMap[pk]!
    let mut roots : Array String := #[]
    let mut retained : Std.HashSet String := {}
    match sRow.getObjVal? "impls" with
    | .ok (.arr ims) =>
      for im in ims do
        let bks ← IO.ofExcept (im.getObjVal? "bodyKeys")
        let imKey ← IO.ofExcept (bks.getObjValAs? String "implementation")
        roots := roots.push imKey
        if legacy.contains imKey then retained := retained.insert imKey
    | _ => throw (IO.userError "stdlib row missing impls")
    if retained.contains "Trait.Monoid.String" then
      retained := retained.insert "Trait.Semigroup.String"
    let mut pending : Array (String × String) := #[]
    match sRow.getObjVal? "functions" with
    | .ok (.arr fs) =>
      for f in fs do
        let bk ← IO.ofExcept (f.getObjValAs? String "bodyKey")
        pending := pending.push ("definition", bk)
    | _ => throw (IO.userError "stdlib row missing functions")
    for r in roots do pending := pending.push ("implementation", r)
    for r in retained.toArray do pending := pending.push ("implementation", r)
    let mut visited : Std.HashSet String := {}
    while !pending.isEmpty do
      let (kind, name) := pending.back!
      pending := pending.pop
      let vk := pairKey kind name
      if visited.contains vk then continue
      visited := visited.insert vk
      let mut members : Array String := #[]
      if kind == "definition" then
        if core.contains name then continue
        let some bRow := bodies[name]?
          | throw (IO.userError s!"catalog missing definition '{name}'")
        let scope ← IO.ofExcept (bRow.getObjVal? "scope")
        match scope with
        | .obj skvs =>
          if skvs.contains "accessor" then continue
          let inSc ← IO.ofExcept (scope.getObjVal? "inScope")
          let surf ← IO.ofExcept (inSc.getObjVal? "surface")
          let imp ← IO.ofExcept (surf.getObjVal? "implementation")
          if imp != Json.null then
            throw (IO.userError s!"standard definition '{name}' has non-null implementation")
          members := #[name]
        | _ => throw (IO.userError s!"catalog definition '{name}' scope not object")
      else if retained.contains name then
        members := #[]
      else
        let some imRow := impls[name]?
          | throw (IO.userError s!"catalog missing implementation '{name}'")
        members := #[name]
        match imRow.getObjVal? "methods" with
        | .ok (.arr ms) =>
          for m in ms do
            match m with
            | .arr ps =>
              if ps.size < 2 then throw (IO.userError s!"catalog impl '{name}' short method pair")
              members := members.push (← IO.ofExcept ps[1]!.getStr?)
            | _ => throw (IO.userError s!"catalog impl '{name}' invalid method pair")
        | _ => throw (IO.userError s!"catalog impl '{name}' missing methods")
      expected := expected.insert (mkQuad g n kind name)
      for member in members do
        if ineligible.contains member then
          throw (IO.userError s!"standard body awaits a certificate: {member}")
        let some mbRow := bodies[member]?
          | throw (IO.userError s!"catalog missing member body '{member}'")
        let inSc ← IO.ofExcept ((← IO.ofExcept (mbRow.getObjVal? "scope")).getObjVal? "inScope")
        pending := collectStdRefEdges inSc pending

  -- Verify actual outcomes in report
  let outcomes ← match report.getObjVal? "outcomes" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "surfaceCheckAll report missing outcomes")
  let mut actualKeys : Std.HashSet String := {}
  let mut stdCount : Nat := 0
  for row in outcomes do
    if (row.getObjValAs? Bool "standardBody").toOption == some true then
      stdCount := stdCount + 1
      let g ← IO.ofExcept (row.getObjValAs? String "group")
      let inp ← IO.ofExcept (row.getObjValAs? String "input")
      let kind ← IO.ofExcept (row.getObjValAs? String "kind")
      let defn ← IO.ofExcept (row.getObjValAs? String "definition")
      let cat ← IO.ofExcept (row.getObjValAs? String "category")
      if cat != "matched" && cat != "mismatched" then
        throw (IO.userError s!"standard body outcome invalid category: {cat}")
      if cat == "mismatched" then
        throw (IO.userError s!"standard body check failed: ({g}, {inp}, {kind}, {defn})")
      actualKeys := actualKeys.insert (mkQuad g inp kind defn)
  if stdCount != expected.size || actualKeys.size != expected.size ||
      actualKeys.toArray.any (fun k => !expected.contains k) ||
      expected.toArray.any (fun k => !actualKeys.contains k) then
    throw (IO.userError s!"standard body keys mismatch: expected {expected.size}, got {stdCount} (unique {actualKeys.size})")
  let sbObj ← IO.ofExcept (report.getObjVal? "standardBodies")
  let sbChecked ← IO.ofExcept (sbObj.getObjValAs? Nat "checked")
  let sbTail ← IO.ofExcept (sbObj.getObjValAs? Nat "tailNotCompared")
  if sbChecked != expected.size || sbTail != expected.size then
    throw (IO.userError s!"standard body counts mismatch: expected ({expected.size}, {expected.size}), got ({sbChecked}, {sbTail})")
  if rejectedKeys.isEmpty then
    if (report.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
      throw (IO.userError "source tail matches disagree (tailMatchAgrees != true)")
  return expected.size

def checkStandardBodyChecks (formalRoot : System.FilePath) (report corpus stdlib : Json)
    (rejectedKeys : Std.HashSet String := {}) (outsideKeys : Std.HashSet String := {}) : IO Unit := do
  let cRows ← match corpus.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "corpus missing inputs")
  let sRows ← match stdlib.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "stdlib missing inputs")
  let (cOrder, cMap) ← indexRowsStrict cRows "corpus"
  let (_, sMap) ← indexRowsStrict sRows "stdlib"
  let mut excludedKeys : Std.HashSet String := {}
  for (g, n) in cOrder do
    let pk := pairKey g n
    if (← IO.ofExcept (isRowExcluded cMap[pk]!)) then
      excludedKeys := excludedKeys.insert pk
  let _ ← checkStandardBodyRowsIndexed formalRoot report cOrder sMap excludedKeys rejectedKeys outsideKeys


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

/-- `p1-scope` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let fRoot ← cliReqPathOpt args "--formal-root"
  let e ← cliReqPathOpt args "--exports"
  let o ← cliReqPathOpt args "--output"
  let rangeExp ← cliReqPathOpt args "--range-expected"
  runP1ScopeStage fRoot e rangeExp o
  return 0

end FormalSuite.Exchange.P1Scope
