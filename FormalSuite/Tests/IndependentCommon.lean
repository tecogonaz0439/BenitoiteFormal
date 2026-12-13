/-
Shared runner and JSON mutation helpers for the 8 ported independent exchange stages
(`width-independent`, `named-independent`, `extensible-independent`, `try-independent`,
`batch2-independent`, `batch3-independent`, `batch4-independent`, `range-independent`).

Every stage invokes the REAL compiled Lean executables in `.lake/build/bin/`
(`desugarDiff`, `builtinCheck`, `coverageDiff`, `coverageProgramDiff`, `surfaceCheck`,
`surfaceCheckAll`, `intervalDiff`) — zero envelope-only shortcuts — and records every
per-method and per-binary-call substantive verdict for `formalPlan parity-check`.
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.Process

namespace FormalSuite.Tests.IndependentCommon
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process

structure FiveFiles where
  corpus : Json
  builtins : Json
  stdlib : Json
  coverage : Json := Json.null
  coverageProgram : Json := Json.null

structure ToolResult where
  exitCode : Int
  stdout : String
  stderr : String
  report : Option Json := none

structure CallRecord where
  tool : String
  exitCode : Int
  verdict : String
  inputDigests : Array String := #[]
  stderrSummary : String := ""
  deriving BEq, ToJson, FromJson

structure MethodVerdict where
  name : String
  passed : Bool
  calls : Array CallRecord := #[]
  detail : Option String := none
  deriving BEq, ToJson, FromJson

structure StageVerdictReport where
  schemaVersion : Nat := 1
  stage : String
  passed : Bool
  methods : Array MethodVerdict := #[]
  deriving BEq, ToJson, FromJson

/-- Standard exchange versions from the single source of truth `FormalCore.Repo.Roots.exchangeDocumentVersions`. -/
def versionOf (file : String) : Nat :=
  match exchangeVersionForRole file with
  | .ok v => v
  | .error e => panic! e

def sixTools : List (String × List String) := [
  ("desugarDiff", ["corpus", "builtins", "stdlib"]),
  ("builtinCheck", ["corpus", "builtins", "stdlib"]),
  ("coverageDiff", ["coverage"]),
  ("coverageProgramDiff", ["coverage-program", "builtins"]),
  ("surfaceCheck", ["corpus", "builtins", "stdlib"]),
  ("surfaceCheckAll", ["corpus", "builtins", "stdlib"])
]

def corpusTools : List String := ["desugarDiff", "builtinCheck", "surfaceCheck", "surfaceCheckAll"]

def loadFiveFiles (dir : System.FilePath) (corpusFile : String := "corpus.json") : IO FiveFiles := do
  for req in [corpusFile, "builtins.json", "stdlib.json"] do
    if !(← (dir / req).pathExists) then
      throw (IO.userError s!"missing exchange file: {dir / req}")
  let c ← readFileStrict (dir / corpusFile)
  let b ← readFileStrict (dir / "builtins.json")
  let s ← readFileStrict (dir / "stdlib.json")
  let cov ← if (← (dir / "coverage.json").pathExists) then readFileStrict (dir / "coverage.json") else pure Json.null
  let covP ← if (← (dir / "coverage-program.json").pathExists) then readFileStrict (dir / "coverage-program.json") else pure Json.null
  return { corpus := c, builtins := b, stdlib := s, coverage := cov, coverageProgram := covP }

def FiveFiles.get (d : FiveFiles) (name : String) : Json :=
  match name with
  | "corpus" => d.corpus
  | "builtins" => d.builtins
  | "stdlib" => d.stdlib
  | "coverage" => d.coverage
  | "coverage-program" => d.coverageProgram
  | _ => Json.null

def FiveFiles.set (d : FiveFiles) (name : String) (v : Json) : FiveFiles :=
  match name with
  | "corpus" => { d with corpus := v }
  | "builtins" => { d with builtins := v }
  | "stdlib" => { d with stdlib := v }
  | "coverage" => { d with coverage := v }
  | "coverage-program" => { d with coverageProgram := v }
  | _ => d

def FiveFiles.setVersion (d : FiveFiles) (name : String) (ver : Nat) : FiveFiles :=
  d.set name ((d.get name).setObjVal! "version" (toJson ver))

def containsSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def assertCond (label : String) (ok : Bool) (msg : String := "") : IO Unit := do
  if !ok then
    throw (IO.userError s!"[{label}] assertion failed{if msg.isEmpty then "" else s!": {msg}"}")

def assertEqIO [BEq α] [ToString α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {expected}, got {actual}")

def assertJsonEq (label : String) (actual expected : Json) : IO Unit := do
  if canonical actual != canonical expected then
    throw (IO.userError s!"[{label}] JSON mismatch:\n expected: {canonical expected}\n actual: {canonical actual}")

def assertIn (label : String) (needle haystack : String) : IO Unit := do
  if !containsSub haystack needle then
    throw (IO.userError s!"[{label}] expected '{needle}' in '{haystack}'")

/-- Pure JSON path helpers. -/
partial def getAt (j : Json) (path : List String) : Except String Json :=
  match path with
  | [] => .ok j
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then getAt xs[idx]! rest
        else throw s!"getAt: index {idx} out of bounds (len {xs.size})"
      | _ => throw s!"getAt: expected array at {idx}"
    else
      match j with
      | .obj _ => reqField j seg "getAt" >>= (getAt · rest)
      | _ => throw s!"getAt: expected object at {seg}"

partial def updateAt (j : Json) (path : List String) (f : Json → Except String Json) : Except String Json :=
  match path with
  | [] => f j
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then do
          let child ← updateAt xs[idx]! rest f
          return .arr (xs.set! idx child)
        else throw s!"updateAt: index {idx} out of bounds"
      | _ => throw s!"updateAt: expected array at {idx}"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j seg "updateAt"
        let child ← updateAt cur rest f
        return j.setObjVal! seg child
      | _ => throw s!"updateAt: expected object at {seg}"

partial def setAt (j : Json) (path : List String) (v : Json) : Except String Json :=
  match path with
  | [] => .ok v
  | [lastKey] =>
    if let some idx := lastKey.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then .ok (.arr (xs.set! idx v))
        else throw s!"setAt: index {idx} out of bounds"
      | _ => throw s!"setAt: expected array at {idx}"
    else
      match j with
      | .obj _ => .ok (j.setObjVal! lastKey v)
      | _ => throw s!"setAt: expected object at {lastKey}"
  | seg :: rest =>
    if let some idx := seg.toNat? then
      match j with
      | .arr xs =>
        if idx < xs.size then do
          let child ← setAt xs[idx]! rest v
          return .arr (xs.set! idx child)
        else throw s!"setAt: index {idx} out of bounds"
      | _ => throw s!"setAt: expected array at {idx}"
    else
      match j with
      | .obj _ => do
        let cur ← reqField j seg "setAt"
        let child ← setAt cur rest v
        return j.setObjVal! seg child
      | _ => throw s!"setAt: expected object at {seg}"

def delAt (j : Json) (path : List String) (key : String) : Except String Json :=
  updateAt j path fun obj => do
    let kvs ← obj.getObj?
    return Json.mkObj (kvs.toArray.toList.filter (·.1 != key))

def mergeObj (base patch : Json) : Except String Json := do
  let _ ← base.getObj?
  let pKvs ← patch.getObj?
  let mut out := base
  for (k, v) in pKvs.toArray do
    out := out.setObjVal! k v
  return out

def arrPush (j : Json) (path : List String) (item : Json) : Except String Json :=
  updateAt j path fun arr => do
    let xs ← arr.getArr?
    return .arr (xs.push item)

def arrPop (j : Json) (path : List String) : Except String Json :=
  updateAt j path fun arr => do
    let xs ← arr.getArr?
    if xs.isEmpty then throw "arrPop: empty array"
    return .arr xs.pop

def arrRemoveAt (j : Json) (path : List String) (idx : Nat) : Except String Json :=
  updateAt j path fun arr => do
    let xs ← arr.getArr?
    if idx >= xs.size then throw s!"arrRemoveAt: index {idx} out of bounds"
    return .arr (xs.extract 0 idx ++ xs.extract (idx + 1) xs.size)

def findDefIndexByKey (corpus : Json) (key : String) (inputIdx : Nat := 0) : Except String Nat := do
  let defs ← getAt corpus ["inputs", toString inputIdx, "definitions"] >>= (·.getArr?)
  let suffix := s!"({key})"
  for i in [:defs.size] do
    let nm ← reqStr defs[i]! "name" "def"
    if nm.endsWith suffix then return i
  throw s!"definition with key ({key}) not found"

partial def replaceStrInJson (target replacement : String) : Json → Json
  | .str s => .str (String.intercalate replacement (s.splitOn target))
  | .arr xs => .arr (xs.map (replaceStrInJson target replacement))
  | .obj kvs => Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, replaceStrInJson target replacement v))
  | other => other

/--
Classify the substantive verdict of a single real Lean binary call.
Must match `FormalPlan.Parity`'s Python observer classification identically!
-/
def classifyToolCall (tool : String) (res : ToolResult) : String :=
  if res.exitCode == 0 then
    match tool, res.report with
    | "desugarDiff", some rep =>
      let m := (rep.getObjVal? "golden" >>= (·.getObjVal? "definitions") >>= (·.getObjValAs? Nat "matched")).toOption.getD 0
      let mm := (rep.getObjVal? "golden" >>= (·.getObjVal? "definitions") >>= (·.getObjValAs? Nat "mismatched")).toOption.getD 0
      s!"accept:matched={m},mismatched={mm}"
    | "builtinCheck", some rep =>
      let errs := ((rep.getObjVal? "errors") >>= (·.getArr?)).toOption.map (·.size) |>.getD 0
      let ci := (rep.getObjValAs? Nat "checkedInputs").toOption.getD 0
      s!"accept:checked={ci},errors={errs}"
    | "coverageDiff", some rep =>
      let m := (rep.getObjValAs? Nat "matched").toOption.getD 0
      let mm := (rep.getObjValAs? Nat "mismatched").toOption.getD 0
      s!"accept:matched={m},mismatched={mm}"
    | "coverageProgramDiff", some rep =>
      let m := (rep.getObjValAs? Nat "matched").toOption.getD 0
      let mm := (rep.getObjValAs? Nat "mismatched").toOption.getD 0
      s!"accept:matched={m},mismatched={mm}"
    | "surfaceCheck", some _ => "accept:ok"
    | "surfaceCheckAll", some rep =>
      let m := (rep.getObjVal? "counts" >>= (·.getObjValAs? Nat "matched")).toOption.getD 0
      let mm := (rep.getObjVal? "counts" >>= (·.getObjValAs? Nat "mismatched")).toOption.getD 0
      s!"accept:matched={m},mismatched={mm}"
    | "intervalDiff", some rep =>
      let m := (rep.getObjValAs? Bool "matched").toOption.getD false
      s!"accept:matched={m}"
    | _, _ => "accept"
  else if res.exitCode == 1 then
    match tool, res.report with
    | "surfaceCheck", some rep =>
      let r1 := (rep.getObjVal? "result" >>= (·.getObjVal? "error") >>= (·.getObjValAs? String "reason")).toOption
      let r2 := (rep.getObjVal? "result" >>= (·.getObjVal? "cover") >>= (·.getObjValAs? String "reason")).toOption
      match r1, r2 with
      | some r, _ => s!"reject:{r}"
      | none, some r => s!"reject:cover:{r}"
      | none, none => "reject:surfaceCheck"
    | "surfaceCheckAll", some rep =>
      let mm := (rep.getObjVal? "counts" >>= (·.getObjValAs? Nat "mismatched")).toOption.getD 0
      s!"reject:mismatched={mm}"
    | "desugarDiff", some rep =>
      let mm := ((rep.getObjVal? "mismatches") >>= (·.getArr?)).toOption.map (·.size) |>.getD 0
      s!"reject:mismatched={mm}"
    | "builtinCheck", some rep =>
      let errs := ((rep.getObjVal? "errors") >>= (·.getArr?)).toOption.map (·.size) |>.getD 0
      s!"reject:errors={errs}"
    | "coverageDiff", some rep =>
      let mm := (rep.getObjValAs? Nat "mismatched").toOption.getD 0
      s!"reject:mismatched={mm}"
    | "coverageProgramDiff", some rep =>
      let mm := (rep.getObjValAs? Nat "mismatched").toOption.getD 0
      s!"reject:mismatched={mm}"
    | "intervalDiff", some rep =>
      let m := (rep.getObjValAs? Bool "matched").toOption.getD false
      s!"reject:matched={m}"
    | _, _ => "reject"
  else
    "error:exit2"

structure CallRecorder where
  roots : RepoRoots
  workDir : System.FilePath
  calls : IO.Ref (Array CallRecord)

def newRecorder (roots : RepoRoots) (workDir : System.FilePath) : IO CallRecorder := do
  IO.FS.createDirAll workDir
  return { roots, workDir, calls := ← IO.mkRef #[] }

/-- Normalize the first non-empty stderr line by replacing temporary/formal directory paths. -/
def normalizeStderrSummary (stderr : String) (workDir formalRoot : System.FilePath) : String := Id.run do
  let mut first := ""
  for raw in stderr.splitOn "\n" do
    let t := raw.trimAscii.toString
    if !t.isEmpty then
      first := t
      break
  if first.isEmpty then return ""
  let w := workDir.toString
  let f := formalRoot.toString
  let s1 := if !w.isEmpty then first.replace w "<TMP>" else first
  let s2 := if !f.isEmpty then s1.replace f "<FORMAL>" else s1
  return s2

/--
Run one of the 6 real Lean exchange binaries on `data`, identically to
`tests/test_named_exchange.py::ExchangeTests.run_tool`, recording its verdict,
per-input canonical JSON SHA-256 digests, and normalized stderr summary.
-/
def runEntryTool (rec : CallRecorder) (tool : String) (data : FiveFiles)
    (inputName : String) (selected? : Option String := none) : IO ToolResult := do
  let some reqFiles := (sixTools.find? (·.1 == tool)).map Prod.snd
    | throw (IO.userError s!"unknown entry tool: {tool}")
  let mut fileArgs : Array String := #[]
  let mut inputDigs : Array String := #[]
  for f in reqFiles do
    let p := rec.workDir / s!"{f}.json"
    let doc := data.get f
    IO.FS.writeFile p (doc.compress ++ "\n")
    fileArgs := fileArgs.push p.toString
    inputDigs := inputDigs.push (canonicalSha256 doc)
  let repPath := rec.workDir / "report.json"
  if (← repPath.pathExists) then IO.FS.removeFile repPath
  if tool == "surfaceCheck" then
    fileArgs := fileArgs.push "golden" |>.push inputName
  fileArgs := fileArgs.push repPath.toString
  if let some sel := selected? then
    fileArgs := fileArgs.push sel |>.push "2"
  let exe := rec.roots.formal / ".lake" / "build" / "bin" / tool
  let proc ← runSimple { cmd := exe.toString, args := fileArgs, cwd := some rec.roots.formal }
  let rep? ← if (← repPath.pathExists) then
    let j ← readFileStrict repPath
    pure (some j)
  else pure none
  let tr : ToolResult := { exitCode := proc.exitCode, stdout := proc.stdout, stderr := proc.stderr, report := rep? }
  let errSum := normalizeStderrSummary proc.stderr rec.workDir rec.roots.formal
  rec.calls.modify (·.push {
    tool := tool, exitCode := tr.exitCode, verdict := classifyToolCall tool tr,
    inputDigests := inputDigs, stderrSummary := errSum
  })
  return tr

/-- Run `intervalDiff analyze|eval` on a corpus JSON, recording its verdict, input digest, and stderr. -/
def runIntervalTool (rec : CallRecorder) (mode : String) (corpus : Json) : IO ToolResult := do
  let srcPath := rec.workDir / "interval-corpus.json"
  let repPath := rec.workDir / "interval-report.json"
  IO.FS.writeFile srcPath (corpus.compress ++ "\n")
  if (← repPath.pathExists) then IO.FS.removeFile repPath
  let exe := rec.roots.formal / ".lake" / "build" / "bin" / "intervalDiff"
  let proc ← runSimple { cmd := exe.toString, args := #[mode, srcPath.toString, repPath.toString], cwd := some rec.roots.formal }
  let rep? ← if (← repPath.pathExists) then
    let j ← readFileStrict repPath
    pure (some j)
  else pure none
  let tr : ToolResult := { exitCode := proc.exitCode, stdout := proc.stdout, stderr := proc.stderr, report := rep? }
  let errSum := normalizeStderrSummary proc.stderr rec.workDir rec.roots.formal
  rec.calls.modify (·.push {
    tool := "intervalDiff", exitCode := tr.exitCode, verdict := classifyToolCall "intervalDiff" tr,
    inputDigests := #[canonicalSha256 corpus], stderrSummary := errSum
  })
  return tr

/-- Execute one named test method, capturing its call log and pass/fail outcome. -/
def runMethod (roots : RepoRoots) (stageTmp : System.FilePath) (methodName : String)
    (body : CallRecorder → IO Unit) : IO MethodVerdict := do
  let mDir := stageTmp / methodName
  let rec ← newRecorder roots mDir
  try
    body rec
    let cs ← rec.calls.get
    return { name := methodName, passed := true, calls := cs }
  catch e =>
    let cs ← rec.calls.get
    return { name := methodName, passed := false, calls := cs, detail := some (toString e) }

/-- Finalize a stage report, optionally writing `--output <json>`, and return exit code 0 or 1. -/
def finishStageReport (stage : String) (methods : Array MethodVerdict)
    (outPath? : Option System.FilePath) : IO UInt32 := do
  let ok := methods.all (·.passed)
  let totalCalls := methods.foldl (fun acc m => acc + m.calls.size) 0
  let passedMethods := (methods.filter (·.passed)).size
  let failedMethods := methods.size - passedMethods
  let rep : StageVerdictReport := { stage := stage, passed := ok, methods := methods }
  if let some out := outPath? then
    let outObj := Json.mkObj [
      ("schemaVersion", toJson (1 : Nat)),
      ("stage", toJson stage),
      ("passed", toJson ok),
      ("methods", toJson methods),
      ("counts", Json.mkObj [
        ("matched", toJson passedMethods), ("mismatched", toJson failedMethods),
        ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat)),
        ("notReached", toJson (0 : Nat)), ("p1Violations", toJson (0 : Nat))
      ])
    ]
    writePretty out outObj
  if ok then
    IO.println s!"independent [{stage}]: PASSED ({passedMethods} methods, {totalCalls} binary checks)"
    return 0
  else
    let stderr ← IO.getStderr
    stderr.putStrLn s!"independent [{stage}]: FAILED ({failedMethods}/{methods.size} methods failed):"
    for m in methods do
      if !m.passed then
        stderr.putStrLn s!" - {m.name}: {m.detail.getD "failed"}"
    return 1

/-- Load `standardTable` and `STANDARD_VIEW` from `<fixtureRoot>/Benitoite/Exchange/standard/catalog.json`. -/
def loadStandardMeta (fixtureRoot : System.FilePath) : IO (Json × Array String) := do
  let catPath := fixtureRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json"
  let (_, sha) ← hashFile catPath
  let cat ← readFileStrict catPath
  let rev ← IO.ofExcept (reqNat cat "revision" "catalog")
  let prof ← IO.ofExcept (reqStr cat "profile" "catalog")
  let dataArr ← IO.ofExcept (reqArr cat "data" "catalog")
  let mut view : Array String := #[]
  for row in dataArr do
    if (row.getObjValAs? Bool "extensible").toOption == some true then
      if let .ok nm := row.getObjValAs? String "name" then
        view := view.push nm
  let tbl := Json.mkObj [
    ("revision", toJson rev),
    ("profile", toJson prof),
    ("digest", toJson sha)
  ]
  return (tbl, view)

def withStageTmp (roots : RepoRoots) (tag : String) (f : System.FilePath → IO α) : IO α := do
  let nonce ← IO.monoNanosNow
  let rawBase : System.FilePath := match ← IO.getEnv "BENITOITE_FORMAL_TMP" with
    | some s => if !s.isEmpty then System.FilePath.mk s else roots.formal / ".lake" / "tmp"
    | none => roots.formal / ".lake" / "tmp"
  let absBase ← toAbsPath rawBase
  let dir := absBase / s!"indep-{tag}-{nonce}"
  IO.FS.createDirAll dir
  try f dir
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", dir.toString] }

end FormalSuite.Tests.IndependentCommon
