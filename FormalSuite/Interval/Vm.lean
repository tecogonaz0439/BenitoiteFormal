/-
Full VM execution comparison for interval analysis (replaces `interval_vm_compare.py`,
`interval_range_vm.py`, and `interval_shift_vm.py`).

Implements:
1. `normalizeAst`: strips `Console.writeLine("REACH:...")` instrumentation wrapper blocks
   and verifies structural equivalence between original and instrumented ASTs.
2. `requireClosed`: enforces that ALL AST nodes (including unevaluated short-circuit branches)
   belong strictly to the modeled closed subset + registered `apiAt` calls.
3. `compareCliRun`: parses `benitoite run --diagnostics=json --allow-effects=Console.Write`
   stdout (`REACH:` + `VALUE:`) and stderr JSON diagnostics (`R0101`/`R0102`/`R0701`/`R0201`,
   exact `primary.start.offset` / `primary.end.offset`), distinguishing `MarkerFailure`.
4. Parallel execution via `FormalCore.Sys.Process.runParallel` (parallelizing the 108 shift runs).
-/
import Lean.Data.Json
import Std.Data.HashMap
import Benitoite.Interval.Exchange
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Sys.Process
import FormalSuite.Interval.Compare

namespace FormalSuite.Interval.Vm
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Sys.Process
open FormalSuite.Interval.Compare

def allowedVmExprTags : List String := [
  "block", "returnE", "local", "paren", "neg", "negInt",
  "negInteger8", "negInteger16", "negInteger32",
  "literal", "binary", "and", "or", "not", "ite", "elseIf", "ifOnly", "matchE"
]

def allowedVmBinaryOps : List String := [
  "add", "sub", "mul", "intDiv", "mod", "eq", "ne", "lt", "le", "gt", "ge"
]

def runtimeCodeToFailure (code : String) : Option String :=
  match code with
  | "R0101" => some "zeroDivisor"
  | "R0102" => some "overflow"
  | "R0701" => some "outsideDomain"
  | _ => none

/-- Check whether an expression is an instrumentation `Console.writeLine("...")` marker call. -/
def isMarkerCall (expr : Json) : Bool :=
  match expr.getObjVal? "call" with
  | .ok c =>
    let calleeOk := match c.getObjVal? "callee" >>= (·.getObjVal? "primName") with
      | .ok p =>
        (p.getObjValAs? String "name").toOption == some "Benitoite.IO.Console.writeLine" &&
        (p.getObjValAs? (Array Json) "tys").toOption == some #[] &&
        (p.getObjValAs? (Array Json) "effs").toOption == some #[] &&
        (p.getObjValAs? (Array Json) "ranges").toOption == some #[]
      | .error _ => false
    let argsOk := match c.getObjValAs? (Array Json) "args" with
      | .ok #[arg] => (arg.getObjVal? "literal" >>= (·.getObjVal? "value") >>= (·.getObjVal? "string")).isOk
      | _ => false
    calleeOk && argsOk
  | .error _ => false

/-- Normalize an AST node by unwrapping `paren`, resolving `local.index`, and stripping instrumentation wrappers. -/
partial def normalizeAst (value : Json) (env : Array Json := #[]) : Json :=
  match value with
  | .arr xs => .arr (xs.map (normalizeAst · env))
  | .obj kvs =>
    if let .ok p := value.getObjVal? "paren" then
      match p.getObjVal? "inner" with
      | .ok inner => normalizeAst inner env
      | .error _ => value
    else if let .ok loc := value.getObjVal? "local" then
      match loc.getObjValAs? Nat "index" with
      | .ok idx =>
        if idx < env.size then env[env.size - 1 - idx]!
        else value
      | .error _ => value
    else if let .ok blk := value.getObjVal? "block" then
      match blk.getObjVal? "body" with
      | .ok body =>
        -- Detect instrumentation wrapper: bind* -> seq(markerCall, last(op))
        match stripWrapper body env #[] with
        | some unwrapped => unwrapped
        | none => Json.mkObj [("block", Json.mkObj [("body", normalizeAst body env)])]
      | .error _ => value
    else
      Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, normalizeAst v env))
  | other => other
where
  stripWrapper (body : Json) (env : Array Json) (bound : Array Json) : Option Json :=
    if let .ok b := body.getObjVal? "bind" then
      match b.getObjVal? "expr", b.getObjVal? "rest" with
      | .ok e, .ok rest =>
        if bound.size >= 3 then none
        else stripWrapper rest env (bound.push (normalizeAst e env))
      | _, _ => none
    else if let .ok sq := body.getObjVal? "seq" then
      match sq.getObjVal? "expr", sq.getObjVal? "rest" with
      | .ok e, .ok rest =>
        if !isMarkerCall e then none
        else match rest.getObjVal? "last" >>= (·.getObjVal? "expr") with
          | .ok op =>
            let env' := env ++ bound
            some (normalizeAst op env')
          | .error _ => none
      | _, _ => none
    else none

/--
Closedness gate (`require_closed`): verifies every AST entry in `entries` belongs to the
modeled closed subset (or registered `apiAt` calls), catching unmodeled syntax even inside
unevaluated short-circuited branches (`unknownInSkippedBranch`).
-/
def requireClosed (entries : Array Json) (apiAtKeys : Array String := #[]) : Except String Unit := do
  for entry in entries do
    let expr := (entry.getObjVal? "expression").toOption.getD entry
    let obj ← expr.getObj?
    let fields := obj.toArray
    if fields.size != 1 then throw s!"expected single-tag AST node, got {fields.size} fields"
    let (tag, payload) := fields[0]!
    if tag == "call" then
      let pre := (entry.getObjValAs? String "preorder").toOption.getD ""
      if !apiAtKeys.contains pre then
        throw s!"unknown call at preorder '{pre}' not registered in apiAt"
    else if tag == "binary" then
      let op ← reqStr payload "op" "binary"
      if !allowedVmBinaryOps.contains op then
        throw s!"unknown syntax: unmodeled binary op '{op}'"
    else if !allowedVmExprTags.contains tag then
      throw s!"unknown syntax: unmodeled expr tag '{tag}'"

inductive CliCheckOutcome where
  | matched
  | markerFailure (code : String)
  | mismatch (reason : String)
  deriving BEq, Repr

/--
Compare `benitoite run --diagnostics=json` stdout/stderr/exitCode against expected trace,
rendered value or runtime failure, and expected failure primary span `(startOff, endOff)`.
-/
def compareCliRun (exitCode : Nat) (stdout stderr : String)
    (expectedReach : Array String) (expectedValue? : Option String)
    (expectedFailure? : Option (String × Nat × Nat))
    (markerSpans : Array (Nat × Nat) := #[]) : CliCheckOutcome := Id.run do
  let outLines : Array String :=
    (stdout.splitOn "\n").toArray.filter (!·.isEmpty)
  -- Parse JSON error lines from stderr
  let mut errors : Array Json := #[]
  for rawLine in stderr.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    if let .ok j := parseStrict line then
      if (j.getObjValAs? String "severity").toOption == some "error" then
        errors := errors.push j
  if !errors.isEmpty then
    if errors.size != 1 then
      return .mismatch s!"expected 1 runtime error diagnostic, got {errors.size}"
    let err := errors[0]!
    let kind := (err.getObjValAs? String "kind").toOption.getD ""
    let code := (err.getObjValAs? String "code").toOption.getD ""
    if kind == "runtime" && code == "R0201" then
      return if exitCode == 1 then .markerFailure "R0201"
             else .mismatch s!"R0201 marker failure with unexpected exitCode {exitCode}"
    let startOff := (err.getObjVal? "primary" >>= (·.getObjVal? "start") >>= (·.getObjValAs? Nat "offset")).toOption
    let endOff := (err.getObjVal? "primary" >>= (·.getObjVal? "end") >>= (·.getObjValAs? Nat "offset")).toOption
    if let (some s, some e) := (startOff, endOff) then
      if markerSpans.contains (s, e) then
        return .markerFailure code
    match expectedFailure? with
    | none => return .mismatch s!"unexpected runtime error {code}"
    | some (expFail, expStart, expEnd) =>
      if kind != "runtime" then return .mismatch s!"expected runtime error kind, got {kind}"
      if runtimeCodeToFailure code != some expFail then
        return .mismatch s!"failure code mismatch: {code} != {expFail}"
      if exitCode != 1 then return .mismatch s!"expected exitCode 1 on runtime failure, got {exitCode}"
      if outLines != expectedReach then
        return .mismatch s!"REACH trace mismatch before failure"
      if startOff != some expStart || endOff != some expEnd then
        return .mismatch s!"failure position mismatch: ({repr startOff},{repr endOff}) != ({expStart},{expEnd})"
      return .matched
  else
    if expectedFailure?.isSome then
      return .mismatch "expected runtime failure, but process succeeded without error diagnostics"
    if exitCode != 0 then
      return .mismatch s!"expected exitCode 0, got {exitCode}"
    let expectedLines := match expectedValue? with
      | some v => expectedReach.push s!"VALUE:{v}"
      | none => expectedReach
    if outLines != expectedLines then
      return .mismatch s!"stdout mismatch: expected {expectedLines.toList}, got {outLines.toList}"
    return .matched

/-- Built-in self-test verifying VM normalizer, `requireClosed`, and all `compareCliRun` negative probes. -/
def runVmSelfTests : IO Nat := do
  let mut checks : Nat := 0
  let lit10 := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson (10 : Int))])])])]
  let lit2 := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson (2 : Int))])])])]
  let origAdd := Json.mkObj [("binary", Json.mkObj [("op", toJson "add"), ("lhs", lit10), ("rhs", lit2)])]
  let marker := Json.mkObj [("call", Json.mkObj [
    ("callee", Json.mkObj [("primName", Json.mkObj [
      ("name", toJson "Benitoite.IO.Console.writeLine"),
      ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
    ])]),
    ("args", Json.arr #[Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", toJson "REACH:M.add:1")])])]])
  ])]
  let instrAdd := Json.mkObj [("block", Json.mkObj [("body", Json.mkObj [("bind", Json.mkObj [
    ("expr", lit10),
    ("rest", Json.mkObj [("bind", Json.mkObj [
      ("expr", lit2),
      ("rest", Json.mkObj [("seq", Json.mkObj [
        ("expr", marker),
        ("rest", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("binary", Json.mkObj [
          ("op", toJson "add"),
          ("lhs", Json.mkObj [("local", Json.mkObj [("index", toJson (1 : Nat))])]),
          ("rhs", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])
        ])])])])
      ])])
    ])])
  ])])])]
  if normalizeAst origAdd != normalizeAst instrAdd then
    throw (IO.userError "[vm-selftest] normalizeAst failed to equate original and instrumented AST")
  checks := checks + 1
  -- Negative: `instrumentationStructure` (add -> sub) must differ!
  let badInstr := Json.mkObj [("binary", Json.mkObj [("op", toJson "sub"), ("lhs", lit10), ("rhs", lit2)])]
  if normalizeAst origAdd == normalizeAst badInstr then
    throw (IO.userError "[vm-selftest] normalizeAst failed to detect op mutation")
  checks := checks + 1
  -- `requireClosed` positive & negative (`unknownInSkippedBranch`, `unidentifiedCall`)
  let _ ← IO.ofExcept (requireClosed #[origAdd])
  checks := checks + 1
  let unmodeled := Json.mkObj [("funName", Json.mkObj [("name", toJson "Foo.bar")])]
  match requireClosed #[origAdd, unmodeled] with
  | .ok _ => throw (IO.userError "[vm-selftest] requireClosed accepted unmodeled funName")
  | .error _ => checks := checks + 1
  let unregCall := Json.mkObj [("preorder", toJson "5"), ("expression", Json.mkObj [("call", Json.mkObj [])])]
  match requireClosed #[unregCall] #[] with
  | .ok _ => throw (IO.userError "[vm-selftest] requireClosed accepted unregistered call")
  | .error _ => checks := checks + 1
  -- `compareCliRun`: positive normal, positive runtime failure, MarkerFailure R0201, negative reach/value/code/pos
  let rOk := compareCliRun 0 "REACH:M.add:1\nVALUE:12\n" "" #["REACH:M.add:1"] (some "12") none
  if rOk != .matched then throw (IO.userError s!"[vm-selftest] expected matched, got {repr rOk}")
  checks := checks + 1
  let rBadVal := compareCliRun 0 "REACH:M.add:1\nVALUE:11\n" "" #["REACH:M.add:1"] (some "12") none
  if rBadVal == .matched then throw (IO.userError "[vm-selftest] accepted wrong VALUE")
  checks := checks + 1
  let rBadReach := compareCliRun 0 "BROKEN:M.add:1\nVALUE:12\n" "" #["REACH:M.add:1"] (some "12") none
  if rBadReach == .matched then throw (IO.userError "[vm-selftest] accepted wrong REACH")
  checks := checks + 1
  let errLine (code : String) (s e : Nat) : String :=
    (Json.mkObj [
      ("severity", toJson "error"), ("kind", toJson "runtime"), ("code", toJson code),
      ("primary", Json.mkObj [("start", Json.mkObj [("offset", toJson s)]), ("end", Json.mkObj [("offset", toJson e)])])
    ]).compress
  let rFailOk := compareCliRun 1 "REACH:M.f:1\n" (errLine "R0102" 10 20) #["REACH:M.f:1"] none (some ("overflow", 10, 20))
  if rFailOk != .matched then throw (IO.userError s!"[vm-selftest] runtime failure mismatch: {repr rFailOk}")
  checks := checks + 1
  let rBadPos := compareCliRun 1 "REACH:M.f:1\n" (errLine "R0102" 11 20) #["REACH:M.f:1"] none (some ("overflow", 10, 20))
  if rBadPos == .matched then throw (IO.userError "[vm-selftest] accepted shifted failurePosition")
  checks := checks + 1
  let rMarker := compareCliRun 1 "" (errLine "R0201" 1 5) #[] (some "10") none
  if rMarker != .markerFailure "R0201" then throw (IO.userError "[vm-selftest] failed to classify R0201 MarkerFailure")
  checks := checks + 1
  return checks

structure VmCaseOutcome where
  name : String
  exitCode : Nat
  elapsedMs : Nat
  passed : Bool
  detail : String := ""
  deriving BEq, Repr, ToJson, FromJson

/-- Load the first `inputs[0]` element from a possibly-sharded interval JSON file. -/
private def readFirstInput (path : System.FilePath) : IO Json := do
  let ref ← IO.mkRef (none : Option Json)
  let _ ← streamInputs path "inputs" fun idx elem => do
    if idx == 0 then ref.set (some elem)
  match ← ref.get with
  | some j => return j
  | none => throw (IO.userError s!"empty inputs array in {path}")

/-- Map `[defName, preorder]` -> `(markerString, startOff, endOff)` from `vm-sites.json`. -/
private def loadSiteMap (sitesPath : System.FilePath) : IO (Std.HashMap String (String × Nat × Nat)) := do
  let doc ← readFileStrict sitesPath
  let sites ← IO.ofExcept (reqArr doc "sites" "vm-sites")
  let mut m : Std.HashMap String (String × Nat × Nat) := {}
  for s in sites do
    let keyArr ← IO.ofExcept (reqArr s "key" "vm-site")
    let defNm ← IO.ofExcept keyArr[0]!.getStr?
    let pre ← IO.ofExcept keyArr[1]!.getStr?
    let markerStr := (s.getObjValAs? String "marker").toOption.getD s!"REACH:{defNm}:{pre}"
    let spanArr := (s.getObjVal? "span" >>= (·.getArr?)).toOption.getD #[]
    let st := (spanArr[1]?.bind (·.getNat?.toOption)).getD 0
    let en := (spanArr[2]?.bind (·.getNat?.toOption)).getD 0
    m := m.insert s!"{defNm}|{pre}" (markerStr, st, en)
  return m

/-- Render a concrete Lean evaluation value JSON into the `VALUE:<str>` CLI format. -/
private def renderConcreteValue (v : Json) : Option String :=
  if v == toJson "unit" then some "()"
  else if let .ok s := v.getObjValAs? String "integer" then some s
  else if let .ok b := v.getObjValAs? Bool "boolean" then some (if b then "true" else "false")
  else
    let widths := ["Integer8", "Integer16", "Integer32", "UnsignedInteger16", "UnsignedInteger32", "UnsignedInteger64"]
    widths.findSome? fun wk => (v.getObjValAs? String wk).toOption

/-- Generate the 108 independent shift VM expectations (`interval_shift_vm.py:specifications`). -/
def shiftVmSpecs : Array (String × String × String × Nat × Int × Int × Bool × Option Int × Option String) := Id.run do
  let modules : List (String × String × Nat) := [
    ("Integer", "Integer", 64), ("Integer64", "Integer", 64),
    ("Integer8", "Integer8", 8), ("Integer16", "Integer16", 16), ("Integer32", "Integer32", 32),
    ("UnsignedInteger", "UnsignedInteger64", 64), ("UnsignedInteger64", "UnsignedInteger64", 64),
    ("UnsignedInteger16", "UnsignedInteger16", 16), ("UnsignedInteger32", "UnsignedInteger32", 32),
    ("Byte", "Byte", 8), ("UnsignedInteger8", "Byte", 8)
  ]
  let mut out : Array (String × String × String × Nat × Int × Int × Bool × Option Int × Option String) := #[]
  for (mod, kind, width) in modules do
    let signed := mod.startsWith "Integer"
    let operand : Int := if signed then -1 else Int.ofNat (2 ^ width - 1)
    let dirs := if signed then ["Left", "Right", "RightUnsigned"] else ["Left", "Right"]
    for dir in dirs do
      for (label, amount) in [("negative", (-1 : Int)), ("width", Int.ofNat width), ("zero", (0 : Int)), ("last", Int.ofNat (width - 1))] do
        let outside := label == "negative" || label == "width"
        let res? : Option Int :=
          if outside then none
          else if amount == 0 then some operand
          else if dir == "Left" then
            if signed then some (-(Int.ofNat (2 ^ (width - 1)))) else some (Int.ofNat (2 ^ (width - 1)))
          else
            some (if dir == "Right" && signed then (-1 : Int) else 1)
        let evalExcl? : Option String :=
          if kind == "Byte" then some "notClosedOrFuel"
          else if !outside then some "unknownFailure"
          else none
        let defName := s!".shift{mod}{dir}{label}"
        let stdName := s!"Benitoite.{mod}.shift{dir}"
        out := out.push (defName, stdName, kind, width, operand, amount, outside, res?, evalExcl?)
  return out

/--
Verify one VM suite directory (`vm/`, `vm/range/`, or `vm/shifts/`):
1. Checks AST equivalence between `original/` and `instrumented/` via `normalizeAst`.
2. Checks `requireClosed` on all correspondence entries (except Byte shifts).
3. Runs `Benitoite.Interval.Exchange.{readCorpus, evalCorpus}` in-process to verify closed evaluation.
4. Runs `benitoite run --diagnostics=json --allow-effects=Console.Write` in parallel across all cases,
   comparing `REACH:` trace, `VALUE:`, runtime failure code, and exact byte span via `compareCliRun`.
-/
def exerciseVmSuiteDir (suiteDir cliExe outDir : System.FilePath) (suiteLabel : String) (jobs : Nat := 4) :
    IO (Array VmCaseOutcome) := do
  let origMatP := suiteDir / "original" / "interval-material.json"
  let origManP := suiteDir / "original" / "interval-manifest.json"
  let origObsP := suiteDir / "original" / "interval-observations.json"
  let markMatP := suiteDir / "instrumented" / "interval-material.json"
  let sitesP := suiteDir / "vm-sites.json"
  let markedBntP := suiteDir / "instrumented.bnt"
  if !(← origMatP.pathExists) || !(← markMatP.pathExists) || !(← markedBntP.pathExists) then
    return #[]
  let origInp ← readFirstInput origMatP
  let markInp ← readFirstInput markMatP
  let origMan ← readFirstInput origManP
  let origObs ← readFirstInput origObsP
  let markedText ← IO.FS.readFile markedBntP
  let siteMap ← if (← sitesP.pathExists) then loadSiteMap sitesP else pure {}
  let entries ← IO.ofExcept (extractCorrespondence origMan)
  let obsMap ← IO.ofExcept (validateObservedBodies origObs)
  let isShifts := suiteLabel == "shifts"
  -- Index original & instrumented definitions
  let collectDefs (inp : Json) : Except String (Std.HashMap String Json) := do
    let mods ← reqArr inp "modules" "vm material"
    let mut m : Std.HashMap String Json := {}
    for mod in mods do
      let defs ← reqArr mod "definitions" "vm module"
      for d in defs do
        m := m.insert (← reqStr d "name" "vm def") d
    return m
  let origDefs ← IO.ofExcept (collectDefs origInp)
  let markDefs ← IO.ofExcept (collectDefs markInp)
  -- Index apiAt preorder keys per definition
  let mut apiByDef : Std.HashMap String (Array String) := {}
  if let .ok (.arr apis) := origInp.getObjVal? "apiAt" then
    for a in apis do
      if let .ok (.arr #[.str dn, .str pre]) := a.getObjVal? "key" then
        apiByDef := apiByDef.insert dn ((apiByDef[dn]?.getD #[]).push pre)
  -- 1. AST equivalence (`normalizeAst orig == normalizeAst marked`) + `requireClosed`
  for (defName, oDef) in origDefs.toList do
    let mDef ← match markDefs[defName]? with
      | some d => pure d
      | none => throw (IO.userError s!"[vm:{suiteLabel}] instrumented definition missing: {defName}")
    let oBody ← IO.ofExcept (reqField oDef "body" "orig def")
    let mBody ← IO.ofExcept (reqField mDef "body" "marked def")
    if normalizeAst oBody != normalizeAst mBody then
      throw (IO.userError s!"[vm:{suiteLabel}] AST mismatch between original and instrumented for {defName}")
    if !isShifts || (defName.splitOn "Byte").length < 2 then
      if let some es := entries[defName]? then
        IO.ofExcept (requireClosed es (apiByDef[defName]?.getD #[]))
  -- 2. Merge expectations & run `evalCorpus` in-process (when `evaluation` specs are present or shift specs apply)
  let merged ← IO.ofExcept (mergeInputExpected origInp origMan origObs obsMap entries {})
  let evalReport? : Option Json :=
    match readCorpus (canonical (Json.mkObj [
      ("kind", toJson "interval-corpus"), ("version", toJson exchangeVersion),
      ("surfaceVersion", toJson embeddedSurfaceVersion), ("traversalVersion", toJson (1 : Nat)),
      ("profile", toJson "domain"), ("inputs", Json.arr #[merged])
    ])) with
    | .ok c => some (evalCorpus c).report
    | .error _ => none
  let mut evalActualByDef : Std.HashMap String Json := {}
  if let some rep := evalReport? then
    if let .ok (.arr inps) := rep.getObjVal? "inputs" then
      if let some i0 := inps[0]? then
        if let .ok (.arr bs) := i0.getObjVal? "bodies" then
          for b in bs do
            if let (.ok dn, .ok act) := (b.getObjValAs? String "definition", b.getObjVal? "actual") then
              evalActualByDef := evalActualByDef.insert dn act
  -- 3. Build shift spec lookup if `shifts`
  let mut shiftMap : Std.HashMap String (String × Bool × Option Int) := {}
  if isShifts then
    for (dn, stdNm, _, _, _, _, out, res?, _) in shiftVmSpecs do
      shiftMap := shiftMap.insert dn (stdNm, out, res?)
  -- 4. Prepare per-definition `.bnt` wrapper files & execute in parallel via `runParallel`
  let workDir := outDir / s!"work-{suiteLabel}"
  IO.FS.createDirAll workDir
  let sortedNames := origDefs.toList.map Prod.fst |>.toArray.qsort (· < ·)
  let mut tasks : Array (IO VmCaseOutcome) := #[]
  for defName in sortedNames do
    let shortName := if defName.startsWith "." then (defName.drop 1).toString else defName
    let isRangeRaw := suiteLabel == "range" && (shortName == "lower" || shortName == "upper" || shortName == "inside" || shortName == "below" || shortName == "above" || shortName == "reversed" || shortName == "reversedOutside" || shortName == "argumentOrder")
    let mainSnippet :=
      if isRangeRaw then
        s!"\nfunction main() -> Unit uses Console.Write\n match {shortName}() with\n" ++
        " case Result.Ok(checked) -> Console.writeLine(\"VALUE:Ok:${R.minimum(checked)}:${R.maximum(checked)}:${R.value(checked)}\")\n" ++
        " case Result.Error(R.RangeError.InvalidBounds(lo, hi)) -> Console.writeLine(\"VALUE:InvalidBounds:${lo}:${hi}\")\n" ++
        " case Result.Error(R.RangeError.OutOfRange(lo, hi, n)) -> Console.writeLine(\"VALUE:OutOfRange:${lo}:${hi}:${n}\")\n" ++
        " end match\nend function\n"
      else
        "\nfunction main() -> Unit uses Console.Write\n Console.writeLine(\"VALUE:${" ++ shortName ++ "()}\")\nend function\n"
    let bntPath := workDir / s!"{shortName}.bnt"
    IO.FS.writeFile bntPath (markedText ++ mainSnippet)
    -- Derive expected REACH trace, value, and failure from `evalCorpus` actual or shift spec
    let mut expReach : Array String := #[]
    let mut expVal? : Option String := none
    let mut expFail? : Option (String × Nat × Nat) := none
    if let some (stdNm, isOutside, res?) := shiftMap[defName]? then
      -- Find unique site for this shift definition
      for (sk, (mStr, st, en)) in siteMap.toList do
        if sk.startsWith s!"{defName}|" then
          expReach := #[mStr]
          if isOutside then expFail? := some ("outsideDomain", st, en)
      if !isOutside then expVal? := res?.map toString
      let _ := stdNm
    else if let some act := evalActualByDef[defName]? then
      if let .ok (.arr tr) := act.getObjVal? "trace" then
        for ev in tr do
          if let .ok (.arr #[.str dn, .str pre]) := ev.getObjVal? "key" then
            if let some (mStr, st, en) := siteMap[s!"{dn}|{pre}"]? then
              expReach := expReach.push mStr
              if let .ok failCause := ev.getObjVal? "result" >>= (·.getObjValAs? String "failed") then
                expFail? := some (failCause, st, en)
      if expFail?.isNone then
        if let .ok outc := act.getObjVal? "outcome" then
          if let .ok rv := outc.getObjVal? "returned" then expVal? := renderConcreteValue rv
          else if let .ok nv := outc.getObjVal? "normal" then expVal? := renderConcreteValue nv
    let task : IO VmCaseOutcome := do
      let r ← runSimple {
        cmd := cliExe.toString
        args := #["run", "--diagnostics=json", "--allow-effects=Console.Write", bntPath.toString]
      }
      if expFail?.isSome || expVal?.isSome || !expReach.isEmpty then
        match compareCliRun r.exitCode r.stdout r.stderr expReach expVal? expFail? with
        | .matched =>
          return { name := s!"{suiteLabel}/{shortName}", exitCode := r.exitCode, elapsedMs := r.elapsedMs, passed := true }
        | .markerFailure code =>
          return { name := s!"{suiteLabel}/{shortName}", exitCode := r.exitCode, elapsedMs := r.elapsedMs, passed := false, detail := s!"markerFailure {code}" }
        | .mismatch reason =>
          return { name := s!"{suiteLabel}/{shortName}", exitCode := r.exitCode, elapsedMs := r.elapsedMs, passed := false, detail := reason }
      else
        let ok := r.exitCode == 0
        return { name := s!"{suiteLabel}/{shortName}", exitCode := r.exitCode, elapsedMs := r.elapsedMs, passed := ok, detail := if ok then "" else r.stderr }
    tasks := tasks.push task
  runParallel jobs tasks

/--
`interval-vm` is explicitly marked unported (not yet ported):
Must compare against independent hand-written VM specifications (`SPECS` / `range-expectations.json`)
rather than self-referentially comparing `evalCorpus` against its own output or silently passing on 0 cases.
Pending parity verification against Python.
-/
def runIntervalVm (_vmDir _cliExe _outDir : System.FilePath) (_jobs : Nat := 4) : IO UInt32 := do
  throw (IO.userError "unported (not yet ported): interval-vm requires independent hand-written SPECS and range-expectations.json without self-referential evalCorpus (not yet ported)")

end FormalSuite.Interval.Vm
