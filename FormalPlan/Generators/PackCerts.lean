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
-- 3. pack-certs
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

/-- `pack-certs` command entry point. -/
def cliMainPackCerts (args : List String) : IO UInt32 := do
  match args with
  | cat :: cap :: out :: t1 :: tRest =>
    let ts ← (t1 :: tRest).mapM (fun p => toAbsPath (System.FilePath.mk p))
    runPackCerts (← toAbsPath cat) (← toAbsPath cap) (← toAbsPath out) ts
  | _ => throw (IO.userError "pack-certs requires <catalog> <capture> <output> <table1> [table2...]")

end FormalPlan.Generators
