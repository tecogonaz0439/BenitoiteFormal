/-
The parts of shared input files that a task reads (`SliceSpec`), and their bytes.

A stage that reads only part of a large shared file (the surface expectations table, the
exchange manifest, the named-program bundle files) carries in its task key the digest of that
part instead of the whole file, and its sandbox holds exactly that part under the file's own
logical path. The key (`Prepare`) and the sandbox (`Cas.prepareIsolatedInputs`) render the part
with the functions of this module, and `Cas.verifyIsolatedInputs` hashes the staged file against
the key, so the bytes a stage can read are the bytes its key names: a stage that would read
outside its part finds nothing there (07-03 "Recording and citing results": a task key covers
the inputs the stage reads).

The checks that need a whole file (the duplicate and shape checks of the whole expectations
table, the order and count checks of the whole bundle files) run in stages whose keys carry the
whole file (`named-final`, `check-evidence`).
-/
import Lean.Data.Json
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream

namespace FormalPlan.InputSlice
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream

/-- The part of one input file that a stage reads. -/
inductive SliceSpec where
  /-- The rows of the expectations table (a JSON array) whose key names one of `inputs` as its
      `(group, input)`, in file order. -/
  | expectationInputs (inputs : Array (String × String))
  /-- The rows of the expectations table whose key's `(group, input)` falls in bucket `index`
      of `count` (`bucketOf`), in file order: the rows of the inputs of one `surface-all` shard. -/
  | expectationBucket (index count : Nat)
  /-- What the approved-outside check of the program stages reads
      (`P1Scope.loadApprovedOutside`, `prepareScopedProgramDocuments`): for each row with
      `key.kind = "program"`, `comparison = "notComparable"`, and `reason = "outOfScope"`, its
      `key`, `comparison`, and `reason`, in file order. -/
  | expectationOutOfScope
  /-- The named top-level fields of a JSON object (a field the file does not have is left out). -/
  | objectFields (fields : Array String)
  /-- The exchange manifest's `named` array restricted to the element whose `stem` is `stem`
      (what `named-input-<stem>` reads). Two elements with the stem are refused. -/
  | manifestNamedStem (stem : String)
  /-- A bundle file with an `inputs` array, restricted to the rows whose `(group, name)` falls in
      bucket `index` of `count` (`bucketOf`), in file order, followed by every header field; a
      header field in `blankFields` is written as `{}` (the shard replaces it before reading). -/
  | bundleBucket (index count : Nat) (blankFields : Array String)
  deriving BEq, Repr, ToJson, FromJson, Inhabited

/-- The suffix of the logical name under which a task key carries a part of a file. The sandbox
    holds the part under the logical name without the suffix. -/
def sliceSuffix : String := "#slice"

def sliceLogicalName (logicalName : String) : String := logicalName ++ sliceSuffix

/-- The logical file name of a key entry for a part (`X#slice` gives `X`). -/
def sliceBase? (keyLogicalName : String) : Option String :=
  match keyLogicalName.splitOn sliceSuffix with
  | [base, ""] => if base.isEmpty then none else some base
  | _ => none

private def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- The bucket of an input `(group, name)` among `count` buckets: the first eight hex digits of
    SHA-256 of `group`, a NUL, and `name`, modulo `count`. It depends on the input's own name
    only, so adding or removing an input never moves another input to another bucket. -/
def bucketOf (group name : String) (count : Nat) : Nat :=
  let h := hashString (group ++ "\x00" ++ name)
  let n := (h.toList.take 8).foldl (fun acc c => acc * 16 + hexVal c) 0
  n % (max 1 count)

/-- The `(group, input)` of an expectation row's key, when it has one. -/
def expectationInput? (row : Json) : Option (String × String) := do
  let k ← (row.getObjVal? "key").toOption
  let g ← (k.getObjValAs? String "group").toOption
  let i ← (k.getObjValAs? String "input").toOption
  pure (g, i)

private def isOutOfScopeRow (row : Json) : Bool :=
  let comp := (row.getObjValAs? String "comparison").toOption.getD ""
  let reason := (row.getObjValAs? String "reason").toOption.getD ""
  let kind := ((row.getObjVal? "key").toOption.bind fun k => (k.getObjValAs? String "kind").toOption).getD ""
  kind == "program" && comp == "notComparable" && reason == "outOfScope"

private def readArray (src : System.FilePath) : IO (Array Json) := do
  match ← readFileStrict src with
  | .arr xs => pure xs
  | _ => throw (IO.userError s!"{src}: a sliced expectations input must be a JSON array")

private def readObject (src : System.FilePath) : IO Json := do
  let doc ← readFileStrict src
  match doc with
  | .obj _ => pure doc
  | _ => throw (IO.userError s!"{src}: a sliced object input must be a JSON object")

private def jsonBytes (j : Json) : ByteArray := (canonical j ++ "\n").toUTF8

/-- The rows of an expectations table in bucket `index` of `count`. -/
def expectationBucketRows (rows : Array Json) (index count : Nat) : Array Json :=
  rows.filter fun r => match expectationInput? r with
    | some (g, i) => bucketOf g i count == index
    | none => false

/-- The bytes of a part that is not a bundle bucket, from the parsed whole document. -/
def renderFromDocument (doc : Json) (spec : SliceSpec) : Except String ByteArray := do
  match spec with
  | .expectationInputs inputs =>
    let rows ← doc.getArr?
    let sel := rows.filter fun r => match expectationInput? r with
      | some k => inputs.contains k
      | none => false
    pure (jsonBytes (Json.arr sel))
  | .expectationBucket index count =>
    let rows ← doc.getArr?
    pure (jsonBytes (Json.arr (expectationBucketRows rows index count)))
  | .expectationOutOfScope =>
    let rows ← doc.getArr?
    let sel := (rows.filter isOutOfScopeRow).map fun r =>
      Json.mkObj [
        ("key", (r.getObjVal? "key").toOption.getD Json.null),
        ("comparison", (r.getObjVal? "comparison").toOption.getD Json.null),
        ("reason", (r.getObjVal? "reason").toOption.getD Json.null)]
    pure (jsonBytes (Json.arr sel))
  | .objectFields fields =>
    let _ ← doc.getObj?
    let kept := fields.toList.filterMap fun f => (doc.getObjVal? f).toOption.map (f, ·)
    pure (jsonBytes (Json.mkObj kept))
  | .manifestNamedStem stem =>
    let _ ← doc.getObj?
    let named := match doc.getObjVal? "named" with
      | .ok (.arr xs) => xs
      | _ => #[]
    let sel := named.filter fun e => (e.getObjValAs? String "stem").toOption == some stem
    if sel.size > 1 then
      throw s!"exchange manifest has {sel.size} 'named' elements with stem '{stem}'"
    pure (jsonBytes (Json.mkObj [("named", Json.arr sel)]))
  | .bundleBucket .. => throw "a bundle bucket is rendered by streaming (streamBundleBucket)"

private def isBundleBucket : SliceSpec → Bool
  | .bundleBucket .. => true
  | _ => false

private def rowGroupName (src : System.FilePath) (idx : Nat) (raw : ByteArray) : IO (String × String) := do
  let txt ← match String.fromUTF8? raw with
    | some s => pure s
    | none => throw (IO.userError s!"{src}: inputs[{idx}] is not valid UTF-8")
  let row ← IO.ofExcept ((parseStrict txt).mapError fun e => IO.userError s!"{src}: inputs[{idx}]: {e}")
  let g ← IO.ofExcept ((reqStr row "group" s!"{src}: inputs[{idx}]").mapError IO.userError)
  let n ← IO.ofExcept ((reqStr row "name" s!"{src}: inputs[{idx}]").mapError IO.userError)
  return (g, n)

/-- The bytes after the rows of a bundle bucket: the closing bracket, every header field in file
    order (blanked ones as `{}`), the closing brace, and a newline. -/
private def bundleTail (hdr : StreamHeader) (blankFields : Array String) : ByteArray := Id.run do
  let mut s := "]"
  for (k, v) in hdr.fields do
    let v' := if blankFields.contains k then Json.mkObj [] else v
    s := s ++ "," ++ Json.compress (.str k) ++ ":" ++ canonical v'
  return (s ++ "}\n").toUTF8

private def bundleHead : ByteArray := "{\"inputs\":[".toUTF8

/-- Stream bucket `index` of `count` of a bundle file into `emit`: `{"inputs":[`, the raw bytes
    of the rows in the bucket in file order separated by commas, then `bundleTail`. -/
def streamBundleBucket (src : System.FilePath) (index count : Nat) (blankFields : Array String)
    (emit : ByteArray → IO Unit) : IO Unit := do
  emit bundleHead
  let firstRef ← IO.mkRef true
  let hdr ← streamArrayFile src "inputs" fun idx _ raw => do
    let (g, n) ← rowGroupName src idx raw
    if bucketOf g n count == index then
      if !(← firstRef.get) then emit ",".toUTF8
      firstRef.set false
      emit raw
  emit (bundleTail hdr blankFields)

/-- The size, SHA-256, and row count of every bucket of a bundle file in one pass, with the same
    framing as `streamBundleBucket` (whose output for bucket `i` has exactly these bytes). -/
def bundleBucketDigests (src : System.FilePath) (count : Nat) (blankFields : Array String) :
    IO (Array (Nat × String × Nat)) := do
  let n := max 1 count
  let statesRef ← IO.mkRef (Array.replicate n (FormalCore.Crypto.Sha256.update FormalCore.Crypto.Sha256.init bundleHead))
  let sizesRef ← IO.mkRef (Array.replicate n bundleHead.size)
  let rowsRef ← IO.mkRef (Array.replicate n (0 : Nat))
  let hdr ← streamArrayFile src "inputs" fun idx _ raw => do
    let (g, nm) ← rowGroupName src idx raw
    let b := bucketOf g nm n
    let rows ← rowsRef.get
    let sep : ByteArray := if rows[b]! == 0 then ByteArray.empty else ",".toUTF8
    statesRef.modify fun st => st.set! b (FormalCore.Crypto.Sha256.update (FormalCore.Crypto.Sha256.update (st.getD b FormalCore.Crypto.Sha256.init) sep) raw)
    sizesRef.modify fun sz => sz.set! b (sz[b]! + sep.size + raw.size)
    rowsRef.set (rows.set! b (rows[b]! + 1))
  let tail := bundleTail hdr blankFields
  let states ← statesRef.get
  let sizes ← sizesRef.get
  let rows ← rowsRef.get
  return (Array.range n).map fun b =>
    (sizes[b]! + tail.size, FormalCore.Crypto.Sha256.finishHex (FormalCore.Crypto.Sha256.update (states.getD b FormalCore.Crypto.Sha256.init) tail), rows[b]!)

/-- Write the part `spec` of `src` to `dst`. -/
def writeSlice (src dst : System.FilePath) (spec : SliceSpec) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  match spec with
  | .bundleBucket index count blank =>
    let h ← IO.FS.Handle.mk dst .write
    streamBundleBucket src index count blank (h.write ·)
    h.flush
  | _ =>
    let doc ← readFileStrict src
    let bytes ← IO.ofExcept ((renderFromDocument doc spec).mapError fun e => IO.userError s!"{src}: {e}")
    IO.FS.writeBinFile dst bytes

/-- The size and SHA-256 of the part `spec` of `src`, as `writeSlice` writes it. -/
def sliceDigest (src : System.FilePath) (spec : SliceSpec) : IO (Nat × String) := do
  match spec with
  | .bundleBucket index count blank =>
    let all ← bundleBucketDigests src count blank
    let some (sz, sha, _) := all[index]?
      | throw (IO.userError s!"{src}: bucket {index} out of range (count {count})")
    return (sz, sha)
  | _ =>
    let doc ← readFileStrict src
    let bytes ← IO.ofExcept ((renderFromDocument doc spec).mapError fun e => IO.userError s!"{src}: {e}")
    return (bytes.size, hashBytes bytes)

/-- Whether `spec` reads a bundle file by streaming (and so needs no parse of the whole file). -/
def SliceSpec.isStreamed (spec : SliceSpec) : Bool := isBundleBucket spec

end FormalPlan.InputSlice
