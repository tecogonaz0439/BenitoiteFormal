/-
Strict JSON parsing (rejecting duplicate object keys), exact field checks,
and deterministic canonical JSON serialization (sorted keys, compact separators).
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256

namespace FormalCore.Json.Strict
open Lean
open Std.Internal.Parsec Std.Internal.Parsec.String

private partial def parseValue : Parser Json := do
  let c ← peek!
  if c == '{' then
    skip; ws
    if (← peek!) == '}' then
      skip; ws
      return Json.mkObj []
    parseObject []
  else if c == '[' then
    skip; ws
    if (← peek!) == ']' then
      skip; ws
      return .arr #[]
    parseArray #[]
  else
    Json.Parser.anyCore
where
  parseObject (fields : List (String × Json)) : Parser Json := do
    Json.Parser.lookahead (· == '"') "object key"
    skip
    let key ← Json.Parser.str
    if fields.any (·.1 == key) then fail s!"duplicate JSON field: {key}"
    ws
    Json.Parser.lookahead (· == ':') ":"
    skip; ws
    let item ← parseValue
    let fields := (key, item) :: fields
    let c ← any
    if c == '}' then
      ws
      return Json.mkObj fields.reverse
    else if c == ',' then
      ws
      parseObject fields
    else fail "expected ',' or '}'"

  parseArray (items : Array Json) : Parser Json := do
    let item ← parseValue
    let c ← any
    if c == ']' then
      ws
      return .arr (items.push item)
    else if c == ',' then
      ws
      parseArray (items.push item)
    else fail "expected ',' or ']'"

/-- Parse JSON rejecting duplicate object keys anywhere in the tree. -/
def parseStrict (raw : String) : Except String Json :=
  (do ws; let j ← parseValue; eof; pure j : Parser Json).run raw

def readFileStrict (path : System.FilePath) : IO Json := do
  let raw ← IO.FS.readFile path
  match parseStrict raw with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: invalid JSON: {e}")

/-- Deterministic compact JSON with keys sorted lexicographically. -/
partial def canonical (j : Json) : String :=
  match j with
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => n.toString
  | .str s => Json.compress (.str s)
  | .arr xs =>
      let parts := xs.toList.map canonical
      "[" ++ String.intercalate "," parts ++ "]"
  | .obj kvs =>
      let sorted := kvs.toArray.qsort (fun a b => a.1 < b.1)
      let parts := sorted.toList.map fun (k, v) =>
        Json.compress (.str k) ++ ":" ++ canonical v
      "{" ++ String.intercalate "," parts ++ "}"

def canonicalSha256 (j : Json) : String :=
  FormalCore.Crypto.Sha256.hashString (canonical j)

def exactFields (j : Json) (allowed : List String) (ctx : String := "object") : Except String Unit := do
  let obj ← j.getObj?
  let keys := obj.toArray.toList.map Prod.fst
  for k in keys do
    if !allowed.contains k then
      throw s!"{ctx}: unexpected field '{k}'"
  for k in allowed do
    if !keys.contains k then
      throw s!"{ctx}: missing required field '{k}'"

def reqField (j : Json) (k : String) (ctx : String := "object") : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing field '{k}'"

def reqStr (j : Json) (k : String) (ctx : String := "object") : Except String String := do
  let v ← reqField j k ctx
  v.getStr?

def reqNat (j : Json) (k : String) (ctx : String := "object") : Except String Nat := do
  let v ← reqField j k ctx
  v.getNat?

def reqInt (j : Json) (k : String) (ctx : String := "object") : Except String Int := do
  let v ← reqField j k ctx
  v.getInt?

def reqBool (j : Json) (k : String) (ctx : String := "object") : Except String Bool := do
  let v ← reqField j k ctx
  v.getBool?

def reqArr (j : Json) (k : String) (ctx : String := "object") : Except String (Array Json) := do
  let v ← reqField j k ctx
  v.getArr?

def writePretty (path : System.FilePath) (j : Json) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path (j.pretty ++ "\n")

def writeCanonical (path : System.FilePath) (j : Json) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path (canonical j ++ "\n")

end FormalCore.Json.Strict
