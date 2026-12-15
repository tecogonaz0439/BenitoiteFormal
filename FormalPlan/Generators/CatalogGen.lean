/-
Offline generator & certificate archive tools in pure Lean 4:
- `gen-budget`: budget boundary sources
- `gen-catalog`: the standard catalog
- `pack-certs`: standard bundle certificate archives
- `retry-bundle` + `checkActions`: bundle recheck trace extraction

Split by command into submodules (`Budget`, `RetryBundle`, `PackCerts`,
`CatalogGen`) so a stage's task key depends only on the command it runs.
All submodules keep the `FormalPlan.Generators` namespace.
-/
import Lean.Data.Json
import Std.Data.HashMap
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots

namespace FormalPlan.Generators
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots

-- ============================================================================
-- 4. gen-catalog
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

/-- `gen-catalog` command entry point. -/
def cliMainGenCatalog (args : List String) : IO UInt32 := do
  match args with
  | [cap, bod, keys, out] =>
    runGenCatalog (← toAbsPath cap) (← toAbsPath bod) (← toAbsPath keys) (← toAbsPath out)
  | _ => throw (IO.userError "gen-catalog requires <capture> <bodies> <keys> <output>")

end FormalPlan.Generators
