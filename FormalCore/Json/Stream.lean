/-
Constant-memory streaming JSON array scanner for large corpus/manifest/observation files.
Reads raw bytes in chunks with a sliding cursor (no quadratic buffer slicing), extracts
header fields and streams each element of a named top-level array (default "inputs") one
by one, with transparent support for sharded `interval-source-index` v1 documents.
-/
import Lean.Data.Json
import FormalCore.Json.Strict

namespace FormalCore.Json.Stream
open Lean

private structure ByteScanner where
  handle : IO.FS.Handle
  buf : ByteArray := ByteArray.empty
  pos : Nat := 0
  base : Nat := 0
  eof : Bool := false
  chunkSize : Nat := 262144

private def ByteScanner.refill (s : ByteScanner) : IO ByteScanner := do
  if s.eof then return s
  let remaining := if s.pos < s.buf.size then s.buf.extract s.pos s.buf.size else ByteArray.empty
  let chunk ← s.handle.read s.chunkSize.toUSize
  if chunk.isEmpty then
    return { s with buf := remaining, base := s.base + s.pos, pos := 0, eof := true }
  else
    return { s with buf := remaining ++ chunk, base := s.base + s.pos, pos := 0 }

private def ByteScanner.peekByte (s : ByteScanner) : IO (Option UInt8 × ByteScanner) := do
  if s.pos < s.buf.size then
    return (some (s.buf.get! s.pos), s)
  if s.eof then
    return (none, s)
  let s' ← s.refill
  if s'.pos < s'.buf.size then
    return (some (s'.buf.get! s'.pos), s')
  else
    return (none, s')

private def ByteScanner.nextByte (s : ByteScanner) : IO (Option UInt8 × ByteScanner) := do
  let (b, s') ← s.peekByte
  match b with
  | none => return (none, s')
  | some v => return (some v, { s' with pos := s'.pos + 1 })

private def isWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

private partial def ByteScanner.skipWs (s : ByteScanner) : IO ByteScanner := do
  let (b, s') ← s.peekByte
  match b with
  | some v => if isWs v then ({ s' with pos := s'.pos + 1 }).skipWs else return s'
  | none => return s'

/-- Read a complete JSON string literal (starting at opening `"`), appending raw bytes to `out`. -/
private partial def ByteScanner.readStringRaw (s : ByteScanner) (out : ByteArray) : IO (ByteArray × ByteScanner) := do
  let (b0, s) ← s.nextByte
  if b0 != some 0x22 then throw (IO.userError "expected '\"' starting JSON string")
  let mut acc := out.push 0x22
  let mut cur := s
  let mut escaped := false
  repeat do
    let (mb, cur') ← cur.nextByte
    cur := cur'
    match mb with
    | none => throw (IO.userError "unterminated JSON string")
    | some b =>
      acc := acc.push b
      if escaped then
        escaped := false
      else if b == 0x5c then -- '\\'
        escaped := true
      else if b == 0x22 then -- '"'
        return (acc, cur)
  return (acc, cur)

/-- Read a single balanced JSON value into raw UTF-8 bytes without constructing an intermediate tree. -/
private partial def ByteScanner.readValueRaw (s : ByteScanner) : IO (Nat × ByteArray × ByteScanner) := do
  let s ← s.skipWs
  let startOff := s.base + s.pos
  let (mb, s) ← s.peekByte
  match mb with
  | none => throw (IO.userError "unexpected EOF while reading JSON value")
  | some b =>
    if b == 0x22 then
      let (raw, s') ← s.readStringRaw ByteArray.empty
      return (startOff, raw, s')
    else if b == 0x7b || b == 0x5b then -- '{' or '['
      let mut depth : Nat := 0
      let mut inStr := false
      let mut escaped := false
      let mut acc := ByteArray.emptyWithCapacity 1024
      let mut cur := s
      repeat do
        if cur.pos >= cur.buf.size then
          if cur.eof then throw (IO.userError "unterminated JSON container")
          cur ← cur.refill
          if cur.buf.size == 0 then throw (IO.userError "unterminated JSON container")
        -- Scan as far as possible in the current chunk without per-byte allocations
        let startIdx := cur.pos
        let mut i := startIdx
        let limit := cur.buf.size
        let mut done := false
        while i < limit && !done do
          let ch := cur.buf.get! i
          if inStr then
            if escaped then escaped := false
            else if ch == 0x5c then escaped := true
            else if ch == 0x22 then inStr := false
          else
            if ch == 0x22 then inStr := true
            else if ch == 0x7b || ch == 0x5b then depth := depth + 1
            else if ch == 0x7d || ch == 0x5d then
              if depth == 0 then throw (IO.userError "unbalanced JSON container")
              depth := depth - 1
              if depth == 0 then done := true
          i := i + 1
        acc := acc ++ cur.buf.extract startIdx i
        cur := { cur with pos := i }
        if done then
          return (startOff, acc, cur)
      return (startOff, acc, cur)
    else
      -- Primitive: number, true, false, null
      let mut acc := ByteArray.emptyWithCapacity 32
      let mut cur := s
      repeat do
        let (mb', cur') ← cur.peekByte
        cur := cur'
        match mb' with
        | none => break
        | some ch =>
          if isWs ch || ch == 0x2c || ch == 0x5d || ch == 0x7d then break
          acc := acc.push ch
          cur := { cur with pos := cur.pos + 1 }
      if acc.isEmpty then throw (IO.userError "empty JSON primitive")
      return (startOff, acc, cur)

/-- Decode a raw UTF-8 ByteArray containing a JSON string literal into its unescaped String. -/
private def decodeKey (raw : ByteArray) : IO String := do
  match String.fromUTF8? raw with
  | none => throw (IO.userError "invalid UTF-8 in JSON key")
  | some s =>
    match Json.parse s with
    | .ok (.str k) => return k
    | _ => throw (IO.userError s!"invalid JSON string key: {s}")

structure StreamHeader where
  fields : List (String × Json)
  deriving Inhabited

def StreamHeader.toJson (h : StreamHeader) : Json :=
  Json.mkObj h.fields

def StreamHeader.get? (h : StreamHeader) (k : String) : Option Json :=
  (h.fields.find? (·.1 == k)).map Prod.snd

/--
Stream every element of a named top-level array (e.g. `"inputs"`) from a single JSON file.
Header fields before and after the array are collected with duplicate-key rejection.
The callback receives `(elementIndex, byteOffset, rawElementBytes)` one element at a time.
-/
def streamArrayFile (path : System.FilePath) (arrayField : String := "inputs")
    (onElement : Nat → Nat → ByteArray → IO Unit) : IO StreamHeader := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : ByteScanner := { handle := h }
  -- Optional UTF-8 BOM
  let (b0, s1) ← s.peekByte
  s := s1
  if b0 == some 0xef then
    let (_, s2) ← s.nextByte
    let (b1, s3) ← s2.nextByte
    let (b2, s4) ← s3.nextByte
    if b1 != some 0xbb || b2 != some 0xbf then
      throw (IO.userError s!"{path}: invalid BOM")
    s := s4
  s ← s.skipWs
  let (openB, s1) ← s.nextByte
  if openB != some 0x7b then
    throw (IO.userError s!"{path}: expected top-level JSON object")
  s := ← s1.skipWs
  let mut seenKeys : List String := []
  let mut headerFields : List (String × Json) := []
  let mut foundArray := false
  let (closeMaybe, s2) ← s.peekByte
  s := s2
  if closeMaybe == some 0x7d then
    let (_, s3) ← s.nextByte
    s := s3
  else
    repeat do
      s ← s.skipWs
      let (keyRaw, s') ← s.readStringRaw ByteArray.empty
      let key ← decodeKey keyRaw
      if seenKeys.contains key then
        throw (IO.userError s!"{path}: duplicate top-level JSON field '{key}'")
      seenKeys := key :: seenKeys
      s ← s'.skipWs
      let (colon, s'') ← s.nextByte
      if colon != some 0x3a then
        throw (IO.userError s!"{path}: expected ':' after field '{key}'")
      s ← s''.skipWs
      if key == arrayField then
        foundArray := true
        let (arrOpen, sArr) ← s.nextByte
        if arrOpen != some 0x5b then
          throw (IO.userError s!"{path}: field '{arrayField}' must be a JSON array")
        s ← sArr.skipWs
        let (arrClose, sChk) ← s.peekByte
        s := sChk
        if arrClose == some 0x5d then
          let (_, sEnd) ← s.nextByte
          s := sEnd
        else
          let mut idx : Nat := 0
          repeat do
            let (off, elemRaw, sNext) ← s.readValueRaw
            onElement idx off elemRaw
            idx := idx + 1
            s ← sNext.skipWs
            let (sep, sSep) ← s.nextByte
            s := sSep
            if sep == some 0x5d then break
            else if sep == some 0x2c then continue
            else throw (IO.userError s!"{path}: expected ',' or ']' in '{arrayField}' at index {idx}")
      else
        let (_, valRaw, sNext) ← s.readValueRaw
        s := sNext
        match String.fromUTF8? valRaw with
        | none => throw (IO.userError s!"{path}: invalid UTF-8 in field '{key}'")
        | some txt =>
          match FormalCore.Json.Strict.parseStrict txt with
          | .error e => throw (IO.userError s!"{path}: invalid JSON in field '{key}': {e}")
          | .ok j => headerFields := headerFields ++ [(key, j)]
      s ← s.skipWs
      let (sep, sSep) ← s.nextByte
      s := sSep
      if sep == some 0x7d then break
      else if sep == some 0x2c then continue
      else throw (IO.userError s!"{path}: expected ',' or '}}'")
  s ← s.skipWs
  let (trailing, _) ← s.peekByte
  if trailing.isSome then
    throw (IO.userError s!"{path}: trailing data after top-level JSON object")
  if !foundArray then
    throw (IO.userError s!"{path}: missing required array field '{arrayField}'")
  return { fields := headerFields }

/--
Stream elements from either a regular `{..., "inputs": [...]}` file or an
`interval-source-index` v1 shard index file transparently in constant memory.
-/
partial def streamInputs (path : System.FilePath) (arrayField : String := "inputs")
    (onElement : Nat → Json → IO Unit) : IO StreamHeader := do
  -- Peek small prefix to detect `interval-source-index` without loading large files
  let md ← path.metadata
  if md.byteSize < 65536 then
    let txt ← IO.FS.readFile path
    if let .ok j := FormalCore.Json.Strict.parseStrict txt then
      if (j.getObjValAs? String "kind").toOption == some "interval-source-index" then
        let sources ← IO.ofExcept (j.getObjValAs? (Array String) "sources")
        let baseDir := path.parent.getD "."
        let globalIdxRef ← IO.mkRef (0 : Nat)
        let mut firstHeader : Option StreamHeader := none
        for rel in sources do
          let shardPath := baseDir / rel
          let hdr ← streamArrayFile shardPath arrayField fun _ _ raw => do
            let idx ← globalIdxRef.modifyGet fun n => (n, n + 1)
            let txt ← match String.fromUTF8? raw with
              | some s => pure s
              | none => throw (IO.userError s!"{shardPath}: invalid UTF-8 in element {idx}")
            let elem ← IO.ofExcept (FormalCore.Json.Strict.parseStrict txt)
            onElement idx elem
          if firstHeader.isNone then
            firstHeader := some hdr
        return firstHeader.getD { fields := [] }
  streamArrayFile path arrayField fun idx _ raw => do
    let txt ← match String.fromUTF8? raw with
      | some s => pure s
      | none => throw (IO.userError s!"{path}: invalid UTF-8 in element {idx}")
    let elem ← IO.ofExcept (FormalCore.Json.Strict.parseStrict txt)
    onElement idx elem

/-- Recursively expand `interval-source-index` v1 shard files into concrete source paths. -/
partial def resolveIndexFiles (path : System.FilePath) : IO (Array System.FilePath) := do
  let md ← path.metadata
  if md.byteSize < 65536 then
    let txt ← IO.FS.readFile path
    if let .ok j := FormalCore.Json.Strict.parseStrict txt then
      if (j.getObjValAs? String "kind").toOption == some "interval-source-index" then
        let sources ← IO.ofExcept (j.getObjValAs? (Array String) "sources")
        let baseDir := path.parent.getD "."
        let mut out : Array System.FilePath := #[]
        for rel in sources do
          out := out ++ (← resolveIndexFiles (baseDir / rel))
        return out
  return #[path]

private structure ActiveArrayFile where
  path : System.FilePath
  scanner : ByteScanner
  seenKeys : List String
  firstElem : Bool

private structure CursorState where
  remainingFiles : List System.FilePath
  arrayField : String
  active : Option ActiveArrayFile

/--
Pull-based constant-memory streaming cursor over a named top-level JSON array
(transparently spanning `interval-source-index` v1 shards).
Allows lockstep iteration over multiple multi-hundred-MB files (e.g. manifest + material + observations)
while holding only one element per stream in memory.
-/
structure JsonArrayCursor where
  private state : IO.Ref CursorState

private def openNextArrayFile (path : System.FilePath) (arrayField : String) : IO ActiveArrayFile := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : ByteScanner := { handle := h }
  let (b0, s1) ← s.peekByte
  s := s1
  if b0 == some 0xef then
    let (_, s2) ← s.nextByte
    let (b1, s3) ← s2.nextByte
    let (b2, s4) ← s3.nextByte
    if b1 != some 0xbb || b2 != some 0xbf then
      throw (IO.userError s!"{path}: invalid BOM")
    s := s4
  s ← s.skipWs
  let (openB, s1) ← s.nextByte
  if openB != some 0x7b then
    throw (IO.userError s!"{path}: expected top-level JSON object")
  s ← s1.skipWs
  let mut seenKeys : List String := []
  repeat do
    s ← s.skipWs
    let (closeMaybe, sChk) ← s.peekByte
    s := sChk
    if closeMaybe == some 0x7d then
      throw (IO.userError s!"{path}: missing required array field '{arrayField}'")
    let (keyRaw, s') ← s.readStringRaw ByteArray.empty
    let key ← decodeKey keyRaw
    if seenKeys.contains key then
      throw (IO.userError s!"{path}: duplicate top-level JSON field '{key}'")
    seenKeys := key :: seenKeys
    s ← s'.skipWs
    let (colon, s'') ← s.nextByte
    if colon != some 0x3a then
      throw (IO.userError s!"{path}: expected ':' after field '{key}'")
    s ← s''.skipWs
    if key == arrayField then
      let (arrOpen, sArr) ← s.nextByte
      if arrOpen != some 0x5b then
        throw (IO.userError s!"{path}: field '{arrayField}' must be a JSON array")
      s ← sArr.skipWs
      return { path := path, scanner := s, seenKeys := seenKeys, firstElem := true }
    else
      let (_, _, sNext) ← s.readValueRaw
      s ← sNext.skipWs
      let (sep, sSep) ← s.nextByte
      s := sSep
      if sep == some 0x2c then continue
      else if sep == some 0x7d then
        throw (IO.userError s!"{path}: missing required array field '{arrayField}'")
      else
        throw (IO.userError s!"{path}: expected ',' or '}}'")
  throw (IO.userError s!"{path}: missing required array field '{arrayField}'")

private def finishArrayFile (af : ActiveArrayFile) : IO Unit := do
  let mut s ← af.scanner.skipWs
  let mut seenKeys := af.seenKeys
  let (sep0, s0) ← s.nextByte
  s := s0
  if sep0 == some 0x7d then
    pure ()
  else if sep0 == some 0x2c then
    repeat do
      s ← s.skipWs
      let (keyRaw, s') ← s.readStringRaw ByteArray.empty
      let key ← decodeKey keyRaw
      if seenKeys.contains key then
        throw (IO.userError s!"{af.path}: duplicate top-level JSON field '{key}'")
      seenKeys := key :: seenKeys
      s ← s'.skipWs
      let (colon, s'') ← s.nextByte
      if colon != some 0x3a then
        throw (IO.userError s!"{af.path}: expected ':' after field '{key}'")
      s ← s''.skipWs
      let (_, _, sNext) ← s.readValueRaw
      s ← sNext.skipWs
      let (sep, sSep) ← s.nextByte
      s := sSep
      if sep == some 0x7d then break
      else if sep == some 0x2c then continue
      else throw (IO.userError s!"{af.path}: expected ',' or '}}'")
  else
    throw (IO.userError s!"{af.path}: expected ',' or '}}' after array")
  s ← s.skipWs
  let (trailing, _) ← s.peekByte
  if trailing.isSome then
    throw (IO.userError s!"{af.path}: trailing data after top-level JSON object")

def openJsonArrayCursor (path : System.FilePath) (arrayField : String := "inputs") : IO JsonArrayCursor := do
  let files ← resolveIndexFiles path
  let ref ← IO.mkRef ({ remainingFiles := files.toList, arrayField := arrayField, active := none } : CursorState)
  return { state := ref }

partial def JsonArrayCursor.nextRaw? (c : JsonArrayCursor) : IO (Option ByteArray) := do
  let st ← c.state.get
  match st.active with
  | none =>
    match st.remainingFiles with
    | [] => return none
    | f :: rest =>
      let af ← openNextArrayFile f st.arrayField
      c.state.set { st with remainingFiles := rest, active := some af }
      c.nextRaw?
  | some af =>
    let mut s ← af.scanner.skipWs
    if af.firstElem then
      let (b, sChk) ← s.peekByte
      s := sChk
      if b == some 0x5d then
        let (_, sEnd) ← s.nextByte
        finishArrayFile { af with scanner := sEnd }
        c.state.set { st with active := none }
        return ← c.nextRaw?
      let (_, elemRaw, sNext) ← s.readValueRaw
      c.state.set { st with active := some { af with scanner := sNext, firstElem := false } }
      return some elemRaw
    else
      let (sep, sSep) ← s.nextByte
      s := sSep
      if sep == some 0x5d then
        finishArrayFile { af with scanner := s }
        c.state.set { st with active := none }
        return ← c.nextRaw?
      else if sep == some 0x2c then
        let (_, elemRaw, sNext) ← s.readValueRaw
        c.state.set { st with active := some { af with scanner := sNext } }
        return some elemRaw
      else
        throw (IO.userError s!"{af.path}: expected ',' or ']' in '{st.arrayField}'")

def JsonArrayCursor.nextJson? (c : JsonArrayCursor) : IO (Option Json) := do
  match ← c.nextRaw? with
  | none => return none
  | some raw =>
    let txt ← match String.fromUTF8? raw with
      | some s => pure s
      | none => throw (IO.userError "invalid UTF-8 in streamed JSON element")
    let j ← IO.ofExcept (FormalCore.Json.Strict.parseStrict txt)
    return some j

end FormalCore.Json.Stream
