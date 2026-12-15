/-
Constant-memory streaming implementation of `interval-collect` and input-manifest verification (`verifyIntervalInputs`)
.

Streams all five interval export files (`interval-summary.json`, `interval-manifest.json`,
`interval-material.json`, `interval-manifest-corpus.json`, `interval-observations.json`)
across `named-programs-interval` and `independent-program-interval` in constant memory:
- Verifies header field equality across all sources of each file (and rejects trailing JSON).
- Verifies `(group, name)` order equality between `interval-manifest.json` and
  `named-programs-corpus.json` / `independent-program-corpus.json`.
- Rejects duplicate program input keys across the combined streams.
- Writes `programs/<filename>` (`interval-source-index` v1), `program-inputs.json`,
  and `input-manifest.json` (`formal-interval-inputs` v1).
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Sys.Fs

namespace FormalSuite.Interval.Collect
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Sys.Fs

def sourceFileNames : List String := [
  "interval-summary.json",
  "interval-manifest.json",
  "interval-material.json",
  "interval-manifest-corpus.json",
  "interval-observations.json"
]

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

/--
Fast O(n) zero-tree top-level JSON object scanner that extracts the string values of
`"group"`, `"name"`, and `"input"` at depth 1 without allocating a full `Lean.Json` tree
for multi-megabyte interval manifest/observation rows.
-/
private def scanTopKeys (raw : ByteArray) (stopOnName : Bool := false) (stopOnGroupName : Bool := false) :
    Except String (Option String × Option String × Option String) := Id.run do
  let n := raw.size
  let skipWs (i : Nat) : Nat := Id.run do
    let mut k := i
    while k < n && isWsByte (raw.get! k) do k := k + 1
    return k
  let readStrBounds (i : Nat) : Except String (Nat × Nat) := do
    if i >= n || raw.get! i != 0x22 then throw "expected '\"' in JSON object"
    let mut k := i + 1
    let mut esc := false
    while k < n do
      let b := raw.get! k
      if esc then esc := false
      else if b == 0x5c then esc := true
      else if b == 0x22 then return (i, k + 1)
      k := k + 1
    throw "unterminated JSON string"
  let decodeJsonStr (s e : Nat) : Except String String := do
    let sub := raw.extract s e
    let txt ← match String.fromUTF8? sub with | some t => .ok t | none => .error "invalid UTF-8 string"
    let j ← Json.parse txt
    j.getStr?
  let skipValue (i : Nat) : Except String Nat := do
    let i := skipWs i
    if i >= n then throw "unexpected EOF in JSON value"
    let b := raw.get! i
    if b == 0x22 then
      let (_, e) ← readStrBounds i
      return e
    else if b == 0x7b || b == 0x5b then
      let mut depth : Nat := 0
      let mut k := i
      let mut inStr := false
      let mut esc := false
      while k < n do
        let c := raw.get! k
        if inStr then
          if esc then esc := false
          else if c == 0x5c then esc := true
          else if c == 0x22 then inStr := false
        else
          if c == 0x22 then inStr := true
          else if c == 0x7b || c == 0x5b then depth := depth + 1
          else if c == 0x7d || c == 0x5d then
            depth := depth - 1
            if depth == 0 then return k + 1
        k := k + 1
      throw "unterminated JSON container"
    else
      let mut k := i
      while k < n do
        let c := raw.get! k
        if isWsByte c || c == 0x2c || c == 0x7d || c == 0x5d then break
        k := k + 1
      return k

  let mut i := skipWs 0
  if i >= n || raw.get! i != 0x7b then return .error "expected JSON object row"
  i := skipWs (i + 1)
  if i < n && raw.get! i == 0x7d then return .ok (none, none, none)
  let mut grp? : Option String := none
  let mut nm? : Option String := none
  let mut inp? : Option String := none
  while i < n do
    i := skipWs i
    let (ks, ke) ← match readStrBounds i with | .ok p => p | .error e => return .error e
    let key ← match decodeJsonStr ks ke with | .ok s => s | .error e => return .error e
    i := skipWs ke
    if i >= n || raw.get! i != 0x3a then return .error "expected ':' after object key"
    i := skipWs (i + 1)
    if (key == "group" || key == "name" || key == "input") && i < n && raw.get! i == 0x22 then
      let (vs, ve) ← match readStrBounds i with | .ok p => p | .error e => return .error e
      let val ← match decodeJsonStr vs ve with | .ok s => s | .error e => return .error e
      if key == "group" then grp? := some val
      else if key == "name" then nm? := some val
      else inp? := some val
      if stopOnName && nm?.isSome then return .ok (grp?, nm?, inp?)
      if stopOnGroupName && grp?.isSome && nm?.isSome then return .ok (grp?, nm?, inp?)
      i := ve
    else
      i ← match skipValue i with | .ok j => j | .error e => return .error e
    i := skipWs i
    if i < n && raw.get! i == 0x2c then
      i := i + 1
    else if i < n && raw.get! i == 0x7d then
      return .ok (grp?, nm?, inp?)
    else
      return .error "expected ',' or '}' in JSON object"
  return .error "unterminated JSON object"

/-- Recursively expand `interval-source-index` v1 files into concrete source paths,
    validating `version == 1`, non-empty `sources`, and rejecting index cycles. -/
private partial def resolveSourceFilesAux (visited : Std.HashSet String) (path : System.FilePath) :
    IO (Array System.FilePath) := do
  let realP ← IO.FS.realPath path
  let key := realP.toString
  if visited.contains key then
    throw (IO.userError s!"cyclic interval-source-index detected at {path}")
  let md ← path.metadata
  if md.byteSize < 4096 then
    if let .ok j := parseStrict (← IO.FS.readFile path) then
      if (j.getObjValAs? String "kind").toOption == some "interval-source-index" then
        if (j.getObjValAs? Nat "version").toOption != some 1 then
          throw (IO.userError s!"{path}: unsupported interval-source-index version")
        let srcs ← IO.ofExcept (reqArr j "sources" "interval-source-index")
        if srcs.isEmpty then
          throw (IO.userError s!"{path}: empty interval-source-index sources")
        let parent := path.parent.getD "."
        let nextVisited := visited.insert key
        let mut out : Array System.FilePath := #[]
        for s in srcs do
          let rel ← IO.ofExcept s.getStr?
          out := out ++ (← resolveSourceFilesAux nextVisited (parent / rel))
        return out
  return #[path]

def resolveSourceFiles (path : System.FilePath) : IO (Array System.FilePath) :=
  resolveSourceFilesAux {} path

private partial def resolveNormalizedPath (p : System.FilePath) : IO System.FilePath := do
  if (← p.pathExists) then
    IO.FS.realPath p
  else
    match p.parent, p.fileName with
    | some par, some fn =>
      if par.toString == p.toString then return p
      return (← resolveNormalizedPath par) / fn
    | _, _ => return p

/-- Compute POSIX relative path from `fromDir` to `target` (like `os.path.relpath`). -/
private def relPathBetween (fromDir target : System.FilePath) : IO String := do
  let a ← resolveNormalizedPath fromDir
  let b ← resolveNormalizedPath target
  let aParts := (a.toString.splitOn "/").filter (!·.isEmpty)
  let bParts := (b.toString.splitOn "/").filter (!·.isEmpty)
  let rec dropCommon : List String → List String → (List String × List String)
    | x :: xs, y :: ys => if x == y then dropCommon xs ys else (x :: xs, y :: ys)
    | xs, ys => (xs, ys)
  let (aRem, bRem) := dropCommon aParts bParts
  let ups := List.replicate aRem.length ".."
  let all := ups ++ bRem
  return if all.isEmpty then "." else String.intercalate "/" all

/-- Walk a root directory and collect `{root, path, bytes, sha256}` rows matching `inventory`. -/
private partial def walkRootFiles (rootLabel : String) (rootReal curDir : System.FilePath)
    (skipFile? : Option System.FilePath) : IO (Array (String × Json)) := do
  let mut out : Array (String × Json) := #[]
  if !(← curDir.pathExists) then return out
  let rootPrefix := rootReal.toString ++ "/"
  let entries ← curDir.readDir
  let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
  for entry in sorted do
    let p := entry.path
    if let some sk := skipFile? then
      if p.toString == sk.toString then continue
    let smd ← p.symlinkMetadata
    if smd.type == .symlink then
      throw (IO.userError s!"symlink rejected in interval artifact tree: {p}")
    let resolved ← IO.FS.realPath p
    if resolved.toString != rootReal.toString && !resolved.toString.startsWith rootPrefix then
      throw (IO.userError s!"artifact link leaves output directory: {p}")
    if (← p.isDir) then
      let sub ← walkRootFiles rootLabel rootReal p skipFile?
      out := out ++ sub
    else
      let rel := if p.toString.startsWith rootPrefix then (p.toString.drop rootPrefix.length).toString else entry.fileName
      let (sz, sha) ← hashFile p
      let row := Json.mkObj [
        ("root", Json.str rootLabel),
        ("path", Json.str rel),
        ("bytes", toJson sz),
        ("sha256", Json.str sha)
      ]
      out := out.push (s!"{rootLabel}\x00{rel}", row)
  return out

private def pathComponentsLt (a b : List String) : Bool :=
  match a, b with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then pathComponentsLt xs ys else x < y

def buildInventory (coverageDir desugarDir intervalDir : System.FilePath) : IO (Array Json) := do
  let covR ← IO.FS.realPath coverageDir
  let desR ← IO.FS.realPath desugarDir
  let intR ← IO.FS.realPath intervalDir
  let skipMan := some (intR / "manifest.json")
  let mut rows : Array (String × List String × Json) := #[]
  for (lbl, dir, sk) in [("coverage", covR, none), ("desugar", desR, none), ("interval", intR, skipMan)] do
    let r ← walkRootFiles lbl dir dir sk
    for (_, row) in r do
      let rel := (row.getObjValAs? String "path").toOption.getD ""
      rows := rows.push (lbl, rel.splitOn "/", row)
  let sorted := rows.qsort fun (la, pa, _) (lb, pb, _) =>
    if la == lb then pathComponentsLt pa pb else la < lb
  if sorted.isEmpty then
    throw (IO.userError "empty artifact inventory")
  return sorted.map (·.2.2)

private def headerCanonical (hdr : StreamHeader) : String :=
  canonical (Json.mkObj hdr.fields)

/--
Run `interval-collect` (`collect`).
When `writeInputManifest` is true (default), also hashes all non-report `.json`/`.bnt` artifacts
across `coverageDir`, `desugarDir`, and `intervalDir` into `intervalDir/input-manifest.json`.
-/
def runIntervalCollect (coverageDir desugarDir intervalDir : System.FilePath)
    (writeInputManifest : Bool := true)
    (indexBaseDir? : Option System.FilePath := none) : IO Json := do
  let programsDir := intervalDir / "programs"
  let indexBaseProgramsDir := (indexBaseDir?.getD intervalDir) / "programs"
  IO.FS.createDirAll programsDir
  let mut legacyPairs : Array (String × String) := #[]
  let mut fileCounts : List (String × Json) := []
  for filename in sourceFileNames do
    let mut expectedHeader? : Option String := none
    let mut seenNames : Std.HashSet String := {}
    let mut totalRows : Nat := 0
    for stem in ["named-programs", "independent-program"] do
      let srcDir := desugarDir / s!"{stem}-interval"
      let sources ← resolveSourceFiles (srcDir / filename)
      let pairsRef ← IO.mkRef (#[] : Array (String × String))
      let namesRef ← IO.mkRef (#[] : Array String)
      for src in sources do
        let hdr ← streamArrayFile src "inputs" fun _ _ raw => do
          if filename == "interval-summary.json" then
            pure ()
          else if filename == "interval-manifest.json" then
            let (grp?, nm?, inp?) ← IO.ofExcept (scanTopKeys raw false false)
            let some g := grp? | throw (IO.userError s!"{src}: manifest row missing group")
            let some n := nm? | throw (IO.userError s!"{src}: manifest row missing name")
            pairsRef.modify (·.push (g, n))
            let rowKey :=
              match inp? with
              | some v => v
              | none => s!"{g}\x00{n}"
            namesRef.modify (·.push rowKey)
          else
            let (grp?, nm?, _) ← IO.ofExcept (scanTopKeys raw true false)
            let rowKey :=
              match nm? with
              | some v => v
              | none => s!"{grp?.getD ""}\x00"
            namesRef.modify (·.push rowKey)
        let hc := headerCanonical hdr
        match expectedHeader? with
        | none => expectedHeader? := some hc
        | some prev =>
          if hc != prev then
            throw (IO.userError s!"{filename}: source headers differ ({hc} != {prev})")
      let ns ← namesRef.get
      for k in ns do
        if seenNames.contains k then
          throw (IO.userError s!"{filename}: duplicate program input '{k}'")
        seenNames := seenNames.insert k
      totalRows := totalRows + ns.size
      if filename == "interval-manifest.json" then
        let pairs ← pairsRef.get
        let beforeRef ← IO.mkRef (#[] : Array (String × String))
        let _ ← streamArrayFile (desugarDir / s!"{stem}-corpus.json") "inputs" fun _ _ raw => do
          let (grp?, nm?, _) ← IO.ofExcept (scanTopKeys raw false true)
          let some g := grp? | throw (IO.userError s!"{stem}-corpus.json: row missing group")
          let some n := nm? | throw (IO.userError s!"{stem}-corpus.json: row missing name")
          beforeRef.modify (·.push (g, n))
        let before ← beforeRef.get
        if pairs != before then
          throw (IO.userError s!"{stem}: legacy inputs differ (manifest={pairs.size}, corpus={before.size})")
        legacyPairs := legacyPairs ++ before
    let rel1 ← relPathBetween indexBaseProgramsDir (desugarDir / "named-programs-interval" / filename)
    let rel2 ← relPathBetween indexBaseProgramsDir (desugarDir / "independent-program-interval" / filename)
    let idxJson := Json.mkObj [
      ("kind", Json.str "interval-source-index"),
      ("version", toJson (1 : Nat)),
      ("sources", toJson #[rel1, rel2])
    ]
    IO.FS.writeFile (programsDir / filename) (idxJson.compress ++ "\n")
    fileCounts := fileCounts ++ [(filename, toJson totalRows)]

  let legacyJson := Json.mkObj [
    ("inputs", Json.arr (legacyPairs.map fun (g, n) => Json.mkObj [("group", Json.str g), ("name", Json.str n)]))
  ]
  IO.FS.writeFile (intervalDir / "program-inputs.json") (legacyJson.compress ++ "\n")

  let mut artifactCount : Nat := 0
  if writeInputManifest then
    let inv ← buildInventory coverageDir desugarDir intervalDir
    let exported := inv.filter fun row =>
      let p := (row.getObjValAs? String "path").toOption.getD ""
      let base := (System.FilePath.mk p).fileName.getD p
      (p.endsWith ".json" || p.endsWith ".bnt") && !hasSubstr base "report" && !hasSubstr base "results"
    artifactCount := exported.size
    let manJson := Json.mkObj [
      ("kind", Json.str "formal-interval-inputs"),
      ("version", toJson (1 : Nat)),
      ("artifacts", Json.arr exported)
    ]
    IO.FS.writeFile (intervalDir / "input-manifest.json") (manJson.compress ++ "\n")

  let summary := Json.mkObj [
    ("passed", Json.bool true),
    ("programInputCount", toJson legacyPairs.size),
    ("sourceFileRows", Json.mkObj fileCounts),
    ("inputManifestArtifacts", toJson artifactCount)
  ]
  writePretty (intervalDir / "collect-summary.json") summary
  IO.println s!"interval-collect: passed (programInputs={legacyPairs.size}, manifestArtifacts={artifactCount})"
  return summary

/-- Verify `intervalDir/input-manifest.json` against the current filesystem inventory (`verifyIntervalInputs`). -/
def verifyIntervalInputs (coverageDir desugarDir intervalDir : System.FilePath) : IO Nat := do
  let saved ← readFileStrict (intervalDir / "input-manifest.json")
  if (saved.getObjValAs? String "kind").toOption != some "formal-interval-inputs" ||
     (saved.getObjValAs? Nat "version").toOption != some 1 then
    throw (IO.userError "input manifest version differs")
  let arts ← IO.ofExcept (reqArr saved "artifacts" "input-manifest.json")
  if arts.isEmpty then throw (IO.userError "empty input manifest")
  let cur ← buildInventory coverageDir desugarDir intervalDir
  let mut curMap : Std.HashMap (String × String) Json := {}
  for row in cur do
    let r ← IO.ofExcept (reqStr row "root" "inventory")
    let p ← IO.ofExcept (reqStr row "path" "inventory")
    curMap := curMap.insert (r, p) row
  let mut seen : Std.HashSet (String × String) := {}
  for row in arts do
    let r ← IO.ofExcept (reqStr row "root" "input-manifest")
    let p ← IO.ofExcept (reqStr row "path" "input-manifest")
    if seen.contains (r, p) then throw (IO.userError s!"duplicate input manifest entry: {r}/{p}")
    seen := seen.insert (r, p)
    match curMap[(r, p)]? with
    | none => throw (IO.userError s!"export input missing: {r}/{p}")
    | some cRow =>
      if canonical cRow != canonical row then
        throw (IO.userError s!"export input hash differs: {r}/{p}")
  return arts.size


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

/-- `interval-collect` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let c ← cliReqPathOpt args "--coverage-dir"
  let d ← cliReqPathOpt args "--desugar-dir"
  let i ← cliReqPathOpt args "--interval-dir"
  let idxBase? := (cliGetOpt args "--index-base").map System.FilePath.mk
  let _ ← runIntervalCollect c d i (!cliHasFlag args "--no-manifest") idxBase?
  return 0

end FormalSuite.Interval.Collect
