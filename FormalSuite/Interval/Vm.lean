/-
Full independent VM execution comparison for interval analysis.

Implements:
1. `normalizeAst`: strips `Console.writeLine("REACH:...")` instrumentation wrapper blocks
   and verifies structural equivalence between original and instrumented ASTs.
2. `requireClosed`: enforces that all AST nodes (including unevaluated short-circuit branches)
   belong strictly to the modeled closed subset and registered `apiAt` calls.
3. `connectSites`: connects original `vm-sites.json` entries to instrumented marker calls and
   operation spans.
4. `compareCliRun`: parses `benitoite run --diagnostics=json --allow-effects=Console.Write`
   stdout (`REACH:` + `VALUE:`) and stderr JSON diagnostics (`R0101`/`R0102`/`R0701`/`R0201`,
   exact `primary.start.offset` / `primary.end.offset`), distinguishing `MarkerFailure`.
5. Independent hand-written specifications for arithmetic/flow (39 cases), range
   (`exchange/desugar_export/interval/range-expectations.json` + 6 cases), and shifts (108 cases),
   with parallel CLI execution and negative probes.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Benitoite.Interval.Exchange
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalCore.Repo.Roots
import FormalSuite.Interval.Compare

namespace FormalSuite.Interval.Vm
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalCore.Repo.Roots
open FormalSuite.Interval.Compare

def allowedVmExprTags : List String := [
  "block", "returnE", "local", "paren", "neg", "negInt",
  "negInteger8", "negInteger16", "negInteger32",
  "literal", "binary", "and", "or", "not", "ite", "elseIf", "ifOnly", "matchE"
]

def allowedVmBinaryOps : List String := [
  "add", "sub", "mul", "intDiv", "mod", "eq", "ne", "lt", "le", "gt", "ge"
]

def allowedVmLeaves : List String := [
  "integer", "integer8", "integer16", "integer32",
  "unsignedInteger16", "unsignedInteger32", "unsignedInteger64", "boolean"
]

def allowedVmKinds : List String := [
  "Integer", "Integer8", "Integer16", "Integer32",
  "UnsignedInteger16", "UnsignedInteger32", "UnsignedInteger64"
]

def allowedVmNegKinds : List String := [
  "Integer", "Integer8", "Integer16", "Integer32"
]

def runtimeCodeToFailure (code : String) : Option String :=
  match code with
  | "R0101" => some "zeroDivisor"
  | "R0102" => some "overflow"
  | "R0701" => some "outsideDomain"
  | _ => none

/-- Slice UTF-8 byte range `[start, stop)` from a `ByteArray` into a `String`. -/
private def sliceBytes (bytes : ByteArray) (start stop : Nat) : String :=
  if start <= stop && stop <= bytes.size then
    String.fromUTF8! (bytes.extract start stop)
  else ""

/-- Extract marker string if `expr` is an instrumentation `Console.writeLine("...")` call. -/
def markerString? (expr : Json) : Option String :=
  match expr.getObjVal? "call" with
  | .ok c =>
    let calleeOk := match c.getObjVal? "callee" >>= (·.getObjVal? "primName") with
      | .ok p =>
        (p.getObjValAs? String "name").toOption == some "Benitoite.IO.Console.writeLine" &&
        (p.getObjValAs? (Array Json) "tys").toOption == some #[] &&
        (p.getObjValAs? (Array Json) "effs").toOption == some #[] &&
        (p.getObjValAs? (Array Json) "ranges").toOption == some #[]
      | .error _ => false
    if !calleeOk then none
    else match c.getObjValAs? (Array Json) "args" with
      | .ok #[arg] =>
        (arg.getObjVal? "literal" >>= (·.getObjVal? "value") >>= (·.getObjVal? "string") >>= (·.getObjValAs? String "value")).toOption
      | _ => none
  | .error _ => none

def isMarkerCall (expr : Json) : Bool :=
  (markerString? expr).isSome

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
        match stripWrapper body env #[] with
        | some unwrapped => unwrapped
        | none => Json.mkObj [("block", Json.mkObj [("body", normalizeAst body env)])]
      | .error _ => value
    else if let .ok b := value.getObjVal? "bind" then
      match b.getObjVal? "expr", b.getObjVal? "rest" with
      | .ok e, .ok rest =>
        let env' := env.push (Json.mkObj [("bound", toJson env.size)])
        let b' := b.setObjVal! "expr" (normalizeAst e env) |>.setObjVal! "rest" (normalizeAst rest env')
        Json.mkObj [("bind", b')]
      | _, _ => Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, normalizeAst v env))
    else if let .ok arm := value.getObjVal? "mk" then
      match arm.getObjVal? "alts" with
      | .ok (.arr alts) =>
        let slotCount :=
          match alts[0]? with
          | some a0 => ((a0.getObjVal? "slots" >>= (·.getArr?)).toOption.getD #[]).size
          | none => 0
        let localEnv : Array Json := env ++ (Array.range slotCount).map fun n =>
          Json.mkObj [("bound", toJson (env.size + n))]
        let g' := match arm.getObjVal? "guard" with | .ok g => normalizeAst g localEnv | .error _ => Json.null
        let bd' := match arm.getObjVal? "body" with | .ok bd => normalizeAst bd localEnv | .error _ => Json.null
        let arm' := arm.setObjVal! "guard" g' |>.setObjVal! "body" bd'
        Json.mkObj [("mk", arm')]
      | _ => Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, normalizeAst v env))
    else
      Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, normalizeAst v env))
  | other => other
where
  stripWrapper (body : Json) (localEnv : Array Json) (bound : Array Json) : Option Json :=
    if let .ok b := body.getObjVal? "bind" then
      match b.getObjVal? "expr", b.getObjVal? "rest" with
      | .ok e, .ok rest =>
        if bound.size >= 3 then none
        else
          let ne := normalizeAst e localEnv
          stripWrapper rest (localEnv.push ne) (bound.push ne)
      | _, _ => none
    else if let .ok sq := body.getObjVal? "seq" then
      match sq.getObjVal? "expr", sq.getObjVal? "rest" with
      | .ok e, .ok rest =>
        if !isMarkerCall e || bound.isEmpty || bound.size > 3 then none
        else
          let restFields := match rest with | .obj rkvs => rkvs.toArray.size | _ => 0
          if restFields != 1 then none
          else match rest.getObjVal? "last" >>= (·.getObjVal? "expr") with
            | .ok op =>
              let operands : Option (Array Json) :=
                if let .ok c := op.getObjVal? "call" then
                  (c.getObjVal? "args" >>= (·.getArr?)).toOption
                else if let .ok bin := op.getObjVal? "binary" then
                  match bin.getObjVal? "lhs", bin.getObjVal? "rhs" with
                  | .ok l, .ok r => some #[l, r]
                  | _, _ => none
                else if let .ok ng := op.getObjVal? "neg" then
                  (ng.getObjVal? "inner").toOption.map fun i => #[i]
                else none
              let expOps : Array Json := (Array.range bound.size).reverse.map fun n =>
                Json.mkObj [("local", Json.mkObj [("index", toJson n)])]
              match operands with
              | some ops =>
                if ops == expOps then some (normalizeAst op localEnv)
                else none
              | none => none
            | .error _ => none
      | _, _ => none
    else none

/--
Closedness gate (`requireClosed`): verifies every AST entry in `entries` belongs strictly
to the modeled closed subset and registered `apiAt` calls, catching unmodeled syntax even
inside unevaluated short-circuited branches.
-/
def requireClosed (entries : Array Json) (standards : Array Json := #[])
    (apiAt : Array Json := #[]) (fixedDomain : Bool := false) : Except String Unit := do
  let allowedRules : List String :=
    if fixedDomain then ["rangeCheck", "rangeValue", "fixedDomain"] else ["rangeCheck", "rangeValue"]
  let mut registered : Std.HashMap String Json := {}
  for s in standards do
    let decl ← reqStr s "declaration" "standard"
    let rule ← reqField s "rule" "standard"
    let ruleObj ← rule.getObj?
    let ok := ruleObj.toArray.all fun (k, _) => allowedRules.contains k
    if ok then
      registered := registered.insert decl s
  let mut calls : Std.HashMap String String := {}
  for a in apiAt do
    if let .ok (.arr #[_, .str pre]) := a.getObjVal? "key" then
      let decl ← reqStr a "declaration" "apiAt"
      calls := calls.insert pre decl
    else if let .ok pre := a.getStr? then
      calls := calls.insert pre pre
  for entry in entries do
    let expr := (entry.getObjVal? "expression").toOption.getD entry
    let obj ← expr.getObj?
    let fields := obj.toArray
    if fields.size != 1 then throw s!"unknown syntax: expected single-tag AST node, got {fields.size} fields"
    let (tag, payload) := fields[0]!
    if tag == "call" then
      let pre := (entry.getObjValAs? String "preorder").toOption.getD ""
      match calls[pre]? with
      | none => throw s!"unknown call at preorder '{pre}'"
      | some decl =>
        if !standards.isEmpty then
          let some std := registered[decl]? | throw s!"unknown call '{decl}' not registered"
          let rule := (std.getObjVal? "rule").toOption.getD Json.null
          let allowedHeads := if (rule.getObjVal? "fixedDomain").isOk then ["funName", "primName"] else ["funName"]
          let head ← reqField payload "callee" "call"
          let headOk := allowedHeads.any fun hTag =>
            head == Json.mkObj [(hTag, Json.mkObj [
              ("name", Json.str decl), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
            ])]
          if !headOk then throw s!"unknown call head for '{decl}'"
    else if tag == "funName" || tag == "primName" then
      let parentPre := (entry.getObjValAs? String "parent").toOption.bind String.toNat?
      match parentPre with
      | some pIdx =>
        if h : pIdx < entries.size then
          let pEnt := entries[pIdx]
          let pExpr := (pEnt.getObjVal? "expression").toOption.getD Json.null
          let pPre := (pEnt.getObjValAs? String "preorder").toOption.getD ""
          if !(pExpr.getObjVal? "call").isOk || !calls.contains pPre then
            throw s!"unknown syntax: {tag} outside registered call"
          if (pExpr.getObjVal? "call" >>= (·.getObjVal? "callee")).toOption != some expr then
            throw s!"unknown syntax: {tag} callee mismatch"
        else throw s!"unknown syntax: parent index {pIdx} out of bounds"
      | none => throw s!"unknown syntax: unmodeled {tag}"
    else if !allowedVmExprTags.contains tag then
      throw s!"unknown syntax: unmodeled expr tag '{tag}'"
    else if tag == "literal" then
      let valObj ← (← reqField payload "value" "literal").getObj?
      for (lk, _) in valObj.toArray do
        if !allowedVmLeaves.contains lk then
          throw s!"unknown literal: '{lk}'"
    else if tag == "binary" then
      let op ← reqStr payload "op" "binary"
      if !allowedVmBinaryOps.contains op then
        throw s!"unknown syntax: unmodeled binary op '{op}'"
      if let .ok opnd := payload.getObjVal? "operand" then
        let bNm ← reqStr (← reqField opnd "base" "binary.operand") "name" "binary.operand.base"
        if !allowedVmKinds.contains bNm then
          throw s!"unknown syntax: unmodeled binary operand '{bNm}'"
    else if tag == "neg" then
      if let .ok opnd := payload.getObjVal? "operand" then
        let bNm ← reqStr (← reqField opnd "base" "neg.operand") "name" "neg.operand.base"
        if !allowedVmNegKinds.contains bNm then
          throw s!"unknown syntax: unmodeled neg operand '{bNm}'"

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
        return .mismatch s!"REACH trace mismatch before failure: got {outLines.toList}, expected {expectedReach.toList}"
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

-- ============================================================================
-- Shared helpers for site connection, concrete values, and unit-root rewrite
-- ============================================================================

private def concreteVal (kind : String) (v : Sum Int Bool) : Json :=
  let key := if kind == "Integer" then "integer" else if kind == "Boolean" then "boolean" else kind
  match v with
  | .inl n => Json.mkObj [(key, Json.str (toString n))]
  | .inr b => Json.mkObj [(key, Json.bool b)]

private def readFirstInput (path : System.FilePath) : IO Json := do
  let cur ← openJsonArrayCursor path "inputs"
  match ← cur.nextJson? with
  | some j => return j
  | none => throw (IO.userError s!"empty inputs array in {path}")

private def collectUniqueDefs (inp : Json) : Except String (Std.HashMap String Json × Array String) := do
  let mods ← reqArr inp "modules" "vm material"
  let mut m : Std.HashMap String Json := {}
  let mut order : Array String := #[]
  for mod in mods do
    let defs ← reqArr mod "definitions" "vm module"
    for d in defs do
      let nm ← reqStr d "name" "vm def"
      if m.contains nm then throw s!"duplicate definition '{nm}'"
      m := m.insert nm d
      order := order.push nm
  return (m, order)

private def parseSpanPair (spanJ : Json) : Option (Nat × Nat) :=
  match spanJ with
  | .arr #[_, s, e] =>
    match s.getNat?.toOption, e.getNat?.toOption with
    | some sv, some ev => some (sv, ev)
    | _, _ => none
  | _ => none

/-- Connect `vm-sites.json` entries to instrumented marker calls and operation spans (`connectSites`). -/
def connectSites (sites : Array Json) (markedManifest : Json) (markedBytes : ByteArray) :
    Except String (Array Json) := do
  let entries ← extractCorrespondence markedManifest
  let mut out : Array Json := #[]
  for site in sites do
    let keyArr ← reqArr site "key" "vm-site"
    if keyArr.size != 2 then throw "vm-site key must have 2 elements"
    let defName ← keyArr[0]!.getStr?
    let origPre ← keyArr[1]!.getStr?
    let mStr ← reqStr site "marker" "vm-site"
    let opText ← reqStr site "operationText" "vm-site"
    let some rows := entries[defName]? | throw s!"connectSites: missing correspondence for {defName}"
    let calls := rows.filter fun r =>
      markerString? ((r.getObjVal? "expression").toOption.getD Json.null) == some mStr
    if calls.size != 1 then
      throw s!"connectSites: expected 1 marker call '{mStr}' in {defName}, got {calls.size}"
    let callRow := calls[0]!
    let ops := rows.filter fun r =>
      match (r.getObjVal? "span").toOption.bind parseSpanPair with
      | some (s, e) => sliceBytes markedBytes s e == opText
      | none => false
    if ops.size != 1 then
      throw s!"connectSites: expected 1 operation '{opText}' in {defName}, got {ops.size}"
    let opRow := ops[0]!
    let callPreStr ← reqStr callRow "preorder" "marker call"
    let opPreStr ← reqStr opRow "preorder" "op row"
    let callPre := callPreStr.toNat?.getD 0
    let opPre := opPreStr.toNat?.getD 0
    if !(callPre < opPre && origPre != opPreStr) then
      throw s!"connectSites: invalid preorder order for {defName}: call={callPre}, op={opPre}, orig={origPre}"
    let opSpan ← reqField opRow "span" "op row"
    let mSpan ← reqField callRow "span" "marker call"
    let enriched := site
      |>.setObjVal! "instrumentedKey" (Json.arr #[Json.str defName, Json.str opPreStr])
      |>.setObjVal! "operationSpan" opSpan
      |>.setObjVal! "markerSpan" mSpan
    out := out.push enriched
  return out

private def siteOpSpanMap (sites : Array Json) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut m : Std.HashMap String (Nat × Nat) := {}
  for s in sites do
    if let .ok (.arr #[.str dn, .str pre]) := s.getObjVal? "key" then
      if let some p := (s.getObjVal? "operationSpan").toOption.bind parseSpanPair then
        m := m.insert s!"{dn}|{pre}" p
  return m

private def siteMarkerSpans (sites : Array Json) : Array (Nat × Nat) :=
  sites.filterMap fun s => (s.getObjVal? "markerSpan").toOption.bind parseSpanPair

private def unitTypeJson : Json :=
  Json.mkObj [("base", Json.mkObj [("name", Json.str "Unit")])]

private def unwrapUnitReturnTail (body : Json) (entries : Array Json) : Except String Unit := do
  let mut tail := body
  for _ in [:256] do
    if let .ok b := tail.getObjVal? "bind" then
      tail ← reqField b "rest" "bind"
    else if let .ok b := tail.getObjVal? "discard" then
      tail ← reqField b "rest" "discard"
    else if let .ok b := tail.getObjVal? "seq" then
      tail ← reqField b "rest" "seq"
    else break
  let lastExpr ← reqField (← reqField tail "last" "tail") "expr" "tail.last"
  let retField ← reqField (← reqField lastExpr "returnE" "tail.last.expr") "ret" "returnE"
  if retField != unitTypeJson then
    throw s!"expected Unit returnE tail, got {retField.compress}"
  let found := entries.any fun e =>
    (e.getObjVal? "expression").toOption == some lastExpr &&
    (e.getObjVal? "type").toOption == some unitTypeJson
  if !found then throw "Unit returnE tail entry not found in correspondence"

private def rewriteRootTypeToUnit (d : Json) : Except String Json := do
  let types ← reqArr d "types" "definition"
  if types.isEmpty then throw "definition has empty types"
  let t0 := types[0]!.setObjVal! "type" unitTypeJson
  return d |>.setObjVal! "type" unitTypeJson |>.setObjVal! "types" (Json.arr (types.set! 0 t0))

private def renderConcreteOutcome (outcome : Json) : Option String :=
  let v? := (outcome.getObjVal? "returned").toOption <|> (outcome.getObjVal? "normal").toOption
  match v? with
  | some (.obj kvs) =>
    match kvs.toArray[0]? with
    | some (_, Json.bool b) => some (if b then "true" else "false")
    | some (_, Json.str s) => some s
    | _ => none
  | _ => none

private def expectedReachFromActual (actual : Json) : Array String := Id.run do
  let mut out : Array String := #[]
  if let .ok (.arr tr) := actual.getObjVal? "trace" then
    for ev in tr do
      if let .ok (.arr #[.str dn, .str pre]) := ev.getObjVal? "key" then
        out := out.push s!"REACH:{dn}:{pre}"
  return out

private def expectedFailureFromActual (actual : Json) (opSpans : Std.HashMap String (Nat × Nat)) :
    Option (String × Nat × Nat) :=
  match actual.getObjVal? "outcome" >>= (·.getObjValAs? String "failed") with
  | .ok failKind =>
    let tr := (actual.getObjVal? "trace" >>= (·.getArr?)).toOption.getD #[]
    match tr.back? with
    | some lastEv =>
      match lastEv.getObjVal? "key" with
      | .ok (.arr #[.str dn, .str pre]) =>
        match opSpans[s!"{dn}|{pre}"]? with
        | some (st, en) => some (failKind, st, en)
        | none => none
      | _ => none
    | none => none
  | .error _ => none

private def extractErrorCodes (stderr : String) : Array String := Id.run do
  let mut codes : Array String := #[]
  for rawLine in stderr.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    if let .ok j := parseStrict line then
      if (j.getObjValAs? String "severity").toOption == some "error" then
        if let .ok c := j.getObjValAs? String "code" then
          codes := codes.push c
  return codes

private def runEvalCorpusSingle (inp : Json) : Except String Json := do
  let doc := Json.mkObj [
    ("kind", Json.str "interval-corpus"),
    ("version", toJson exchangeVersion),
    ("surfaceVersion", toJson embeddedSurfaceVersion),
    ("traversalVersion", toJson (1 : Nat)),
    ("profile", Json.str "domain"),
    ("inputs", Json.arr #[inp])
  ]
  let c ← readCorpus (canonical doc)
  let cmp := evalCorpus c
  if !cmp.matched then
    throw s!"evalCorpus mismatch: {cmp.report.compress}"
  return cmp.report

-- ============================================================================
-- 1. Independent Arithmetic & Flow VM comparison (38 hand-written SPECS)
-- ============================================================================

private inductive SpecVal where
  | int (n : Int)
  | bool (b : Bool)
  | fail (cause : String)
  deriving BEq, Repr

private structure ArithEventSpec where
  fragment : String
  args : List Int
  result : SpecVal

private structure ArithSpec where
  name : String
  answer : SpecVal
  events : List ArithEventSpec

def arithmeticVmSpecs : Array ArithSpec := Id.run do
  let i64Min : Int := -(Int.ofNat (2 ^ 63))
  let i64Max : Int := Int.ofNat (2 ^ 63 - 1)
  let i32Min : Int := -(Int.ofNat (2 ^ 31))
  let u64Max : Int := Int.ofNat (2 ^ 64 - 1)
  let mut specs : Array ArithSpec := #[
    { name := "addition", answer := .int 10, events := [{ fragment := "8 + 2", args := [8, 2], result := .int 10 }] },
    { name := "overflow", answer := .fail "overflow", events := [{ fragment := "9223372036854775807 + 1", args := [i64Max, 1], result := .fail "overflow" }] },
    { name := "division", answer := .fail "zeroDivisor", events := [{ fragment := "8 div 0", args := [8, 0], result := .fail "zeroDivisor" }] },
    { name := "remainder", answer := .fail "zeroDivisor", events := [{ fragment := "8 mod 0", args := [8, 0], result := .fail "zeroDivisor" }] },
    { name := "subtraction", answer := .int (-10), events := [{ fragment := "-7 - 3", args := [-7, 3], result := .int (-10) }] },
    { name := "multiply", answer := .int (-21), events := [{ fragment := "-7 * 3", args := [-7, 3], result := .int (-21) }] },
    { name := "negation", answer := .fail "overflow", events := [{ fragment := "-minimum", args := [i64Min], result := .fail "overflow" }] },
    { name := "divisionOverflow", answer := .fail "overflow", events := [{ fragment := "-9223372036854775808 div -1", args := [i64Min, -1], result := .fail "overflow" }] },
    { name := "moduloMinimum", answer := .int 0, events := [{ fragment := "-9223372036854775808 mod -1", args := [i64Min, -1], result := .int 0 }] },
    { name := "childFailure", answer := .fail "overflow", events := [{ fragment := "9223372036854775807 + 1", args := [i64Max, 1], result := .fail "overflow" }] },
    { name := "rightFailure", answer := .fail "zeroDivisor", events := [
      { fragment := "1 + 1", args := [1, 1], result := .int 2 },
      { fragment := "8 div 0", args := [8, 0], result := .fail "zeroDivisor" }
    ] },
    { name := "shortAnd", answer := .bool false, events := [] },
    { name := "shortOr", answer := .bool true, events := [] },
    { name := "longAnd", answer := .bool true, events := [
      { fragment := "8 div 2", args := [8, 2], result := .int 4 },
      { fragment := "8 div 2 = 4", args := [4, 4], result := .bool true }
    ] },
    { name := "longOr", answer := .bool true, events := [
      { fragment := "8 div 2", args := [8, 2], result := .int 4 },
      { fragment := "8 div 2 = 4", args := [4, 4], result := .bool true }
    ] },
    { name := "branch", answer := .int 10, events := [
      { fragment := "2 < 3", args := [2, 3], result := .bool true },
      { fragment := "9 + 1", args := [9, 1], result := .int 10 }
    ] },
    { name := "shadowed", answer := .int 5, events := [
      { fragment := "value + 4", args := [3, 4], result := .int 7 },
      { fragment := "value - 2", args := [7, 2], result := .int 5 }
    ] },
    { name := "guarded", answer := .int 6, events := [{ fragment := "n * 2", args := [3, 2], result := .int 6 }] },
    { name := "returned", answer := .int 9, events := [{ fragment := "7 + 2", args := [7, 2], result := .int 9 }] },
    { name := "signed8", answer := .fail "overflow", events := [{ fragment := "127s8 + 1s8", args := [127, 1], result := .fail "overflow" }] },
    { name := "signed16", answer := .fail "overflow", events := [{ fragment := "-32768s16 - 1s16", args := [-32768, 1], result := .fail "overflow" }] },
    { name := "signed32", answer := .fail "overflow", events := [{ fragment := "-value", args := [i32Min], result := .fail "overflow" }] },
    { name := "unsigned16", answer := .fail "overflow", events := [{ fragment := "65535u16 * 2u16", args := [65535, 2], result := .fail "overflow" }] },
    { name := "unsigned32", answer := .fail "overflow", events := [{ fragment := "0u32 - 1u32", args := [0, 1], result := .fail "overflow" }] },
    { name := "unsigned64", answer := .fail "overflow", events := [{ fragment := "18446744073709551615u64 * 2u64", args := [u64Max, 2], result := .fail "overflow" }] },
    { name := "widthValue", answer := .int i64Max, events := [{ fragment := "18446744073709551615u64 div 2u64", args := [u64Max, 2], result := .int i64Max }] }
  ]
  for (lbl, suf) in [("integer", ""), ("s8", "s8"), ("s16", "s16"), ("s32", "s32"),
                     ("u16", "u16"), ("u32", "u32"), ("u64", "u64")] do
    let addition := s!"6{suf} + 2{suf}"
    let product := s!"({addition}) * 3{suf}"
    let difference := s!"{product} - 4{suf}"
    let quotient := s!"({difference}) div 2{suf}"
    specs := specs.push {
      name := "matrix" ++ lbl
      answer := .int 1
      events := [
        { fragment := addition, args := [6, 2], result := .int 8 },
        { fragment := product, args := [8, 3], result := .int 24 },
        { fragment := difference, args := [24, 4], result := .int 20 },
        { fragment := quotient, args := [20, 2], result := .int 10 },
        { fragment := quotient ++ s!" mod 3{suf}", args := [10, 3], result := .int 1 }
      ]
    }
  for (lbl, op, res) in [("equal", "=", false), ("unequal", "<>", true), ("less", "<", true),
                         ("lessEqual", "<=", true), ("greater", ">", false), ("greaterEqual", ">=", false)] do
    specs := specs.push {
      name := "compare" ++ lbl
      answer := .bool res
      events := [{ fragment := s!"2 {op} 3", args := [2, 3], result := .bool res }]
    }
  return specs

private def buildArithEvaluation (d : Json) (spec : ArithSpec) (sites : Array Json) (origBytes : ByteArray) :
    Except String Json := do
  let defName ← reqStr d "name" "def"
  let kind ← reqStr (← reqField (← reqField d "type" "def") "base" "def.type") "name" "def.type.base"
  let outcome : Json :=
    match spec.answer with
    | .fail cause => Json.mkObj [("failed", Json.str cause)]
    | .int n => Json.mkObj [("returned", concreteVal kind (.inl n))]
    | .bool b => Json.mkObj [("returned", concreteVal kind (.inr b))]
  let mut trace : Array Json := #[]
  for ev in spec.events do
    let matching := sites.filter fun s =>
      let keyOk := match s.getObjVal? "key" with | .ok (.arr #[.str dn, _]) => dn == defName | _ => false
      let spanOk := match (s.getObjVal? "span").toOption.bind parseSpanPair with
        | some (st, en) => sliceBytes origBytes st en == ev.fragment
        | none => false
      keyOk && spanOk
    if matching.size != 1 then
      throw s!"arith evaluation {defName}: expected 1 site for '{ev.fragment}', got {matching.size}"
    let site := matching[0]!
    let expr ← reqField site "expression" "site"
    let (ty, opJson) ←
      if let .ok bin := expr.getObjVal? "binary" then
        let t ← reqField bin "operand" "binary"
        let op ← reqStr bin "op" "binary"
        pure (t, Json.mkObj [("binary", Json.str op), ("type", t)])
      else
        let ng ← reqField expr "neg" "site.expression"
        let t ← reqField ng "operand" "neg"
        pure (t, Json.mkObj [("neg", t)])
    let own ← reqStr (← reqField ty "base" "operand") "name" "operand.base"
    let argsJson := ev.args.toArray.map fun n => concreteVal own (.inl n)
    let resJson :=
      match ev.result with
      | .fail cause => Json.mkObj [("failed", Json.str cause)]
      | .int n => Json.mkObj [("normal", concreteVal own (.inl n))]
      | .bool b => Json.mkObj [("normal", concreteVal "Boolean" (.inr b))]
    trace := trace.push (Json.mkObj [
      ("key", ← reqField site "key" "site"),
      ("operation", opJson),
      ("arguments", Json.arr argsJson),
      ("result", resJson)
    ])
  return Json.mkObj [("outcome", outcome), ("trace", Json.arr trace)]

private partial def corruptBinOp (v : Json) : Json :=
  match v with
  | .obj kvs =>
    if let .ok bin := v.getObjVal? "binary" then
      Json.mkObj [("binary", bin.setObjVal! "op" (Json.str "sub"))]
    else Json.mkObj (kvs.toArray.toList.map fun (k, c) => (k, corruptBinOp c))
  | .arr xs => Json.arr (xs.map corruptBinOp)
  | other => other

def exerciseArithmeticVm (dir cliExe outDir : System.FilePath) (jobs : Nat := 4) : IO Json := do
  IO.FS.createDirAll outDir
  let origInp ← readFirstInput (dir / "original" / "interval-material.json")
  let origMan ← readFirstInput (dir / "original" / "interval-manifest.json")
  let origObs ← readFirstInput (dir / "original" / "interval-observations.json")
  let markInp ← readFirstInput (dir / "instrumented" / "interval-material.json")
  let markMan ← readFirstInput (dir / "instrumented" / "interval-manifest.json")
  let origBytes ← IO.FS.readBinFile (dir / "original.bnt")
  let markBytes ← IO.FS.readBinFile (dir / "instrumented.bnt")
  let markedText ← IO.FS.readFile (dir / "instrumented.bnt")
  let sitesRaw ← IO.ofExcept (reqArr (← readFileStrict (dir / "vm-sites.json")) "sites" "vm-sites")
  let sites ← IO.ofExcept (connectSites sitesRaw markMan markBytes)
  let (origDefs, origOrder) ← IO.ofExcept (collectUniqueDefs origInp)
  let (markDefs, _) ← IO.ofExcept (collectUniqueDefs markInp)
  let entries ← IO.ofExcept (extractCorrespondence origMan)
  let obsMap ← IO.ofExcept (validateObservedBodies origObs)
  let mut specMap : Std.HashMap String ArithSpec := {}
  for sp in arithmeticVmSpecs do
    specMap := specMap.insert ("." ++ sp.name) sp
  if origDefs.size != arithmeticVmSpecs.size || markDefs.size != arithmeticVmSpecs.size then
    throw (IO.userError s!"arithmetic VM def count mismatch: orig={origDefs.size}, mark={markDefs.size}, specs={arithmeticVmSpecs.size}")
  -- Verify sites against original correspondence
  for s in sites do
    let keyArr ← IO.ofExcept (reqArr s "key" "site")
    let dn ← IO.ofExcept keyArr[0]!.getStr?
    let pre := (keyArr[1]!.getStr?.toOption >>= String.toNat?).getD 0
    let some es := entries[dn]? | throw (IO.userError s!"site def missing: {dn}")
    let row := es[pre]!
    if (row.getObjVal? "span").toOption != (s.getObjVal? "span").toOption ||
       (row.getObjVal? "expression").toOption != (s.getObjVal? "expression").toOption ||
       (row.getObjValAs? Bool "acquired").toOption != some true then
      throw (IO.userError s!"site correspondence mismatch at {dn}:{pre}")
  -- Build enriched material with independent expected + evaluation
  let mut evalByDef : Std.HashMap String Json := {}
  let mods ← IO.ofExcept (reqArr origInp "modules" "origInp")
  let mut outMods : Array Json := #[]
  for mod in mods do
    let defs ← IO.ofExcept (reqArr mod "definitions" "mod")
    let mut outDefs : Array Json := #[]
    for d in defs do
      let dn ← IO.ofExcept (reqStr d "name" "def")
      let some sp := specMap[dn]? | throw (IO.userError s!"unexpected arithmetic VM def: {dn}")
      let some md := markDefs[dn]? | throw (IO.userError s!"missing instrumented def: {dn}")
      let some es := entries[dn]? | throw (IO.userError s!"missing correspondence for {dn}")
      let some ob := obsMap[dn]? | throw (IO.userError s!"missing observation for {dn}")
      IO.ofExcept (requireClosed es)
      let oBody ← IO.ofExcept (reqField d "body" "def")
      let mBody ← IO.ofExcept (reqField md "body" "marked def")
      if normalizeAst oBody != normalizeAst mBody then
        throw (IO.userError s!"instrumentation structure mismatch on {dn}")
      if (ob.getObjValAs? String "coverage").toOption != some "Prepared" ||
         (ob.getObjValAs? Bool "unsupported").toOption == some true then
        throw (IO.userError s!"arithmetic VM def excluded/unsupported: {dn}")
      let expJson ← IO.ofExcept (buildExpectation ob es {})
      let evalJson ← IO.ofExcept (buildArithEvaluation d sp sites origBytes)
      evalByDef := evalByDef.insert dn evalJson
      IO.ofExcept (unwrapUnitReturnTail oBody es)
      let d1 := d |>.setObjVal! "expected" expJson |>.setObjVal! "evaluation" evalJson
      let d2 ← IO.ofExcept (rewriteRootTypeToUnit d1)
      outDefs := outDefs.push d2
    outMods := outMods.push (mod.setObjVal! "definitions" (Json.arr outDefs))
  let evalInp := origInp.setObjVal! "modules" (Json.arr outMods)
  let evalReport ← IO.ofExcept (runEvalCorpusSingle evalInp)
  IO.FS.writeFile (outDir / "vm-closed.report.json") (evalReport.compress ++ "\n")
  if (evalReport.getObjValAs? String "comparedCount").toOption != some (toString arithmeticVmSpecs.size) ||
     (evalReport.getObjValAs? String "excludedCount").toOption != some "0" then
    throw (IO.userError s!"arithmetic VM eval counts mismatch: {evalReport.compress}")
  let repInp0 := ((evalReport.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]).getD 0 Json.null
  let repBodies := (repInp0.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
  let mut actualByDef : Std.HashMap String Json := {}
  for rb in repBodies do
    let dn ← IO.ofExcept (reqStr rb "definition" "rep body")
    if (rb.getObjValAs? Bool "comparisonEligible").toOption != some true ||
       (rb.getObjValAs? Bool "matched").toOption != some true then
      throw (IO.userError s!"arithmetic VM eval body not matched: {dn}")
    actualByDef := actualByDef.insert dn (← IO.ofExcept (reqField rb "actual" "rep body"))
  let opSpans := siteOpSpanMap sites
  let mSpans := siteMarkerSpans sites
  -- Execute all 38 definitions with benitoite CLI in parallel
  let mut tasks : Array (IO (String × Json × String × String)) := #[]
  for dn in origOrder do
    let shortName := (dn.drop 1).toString
    let mainStr := "\nfunction main() -> Unit uses Console.Write\n Console.writeLine(\"VALUE:${" ++ shortName ++ "()}\")\nend function\n"
    let bntPath := outDir / s!"{shortName}.bnt"
    IO.FS.writeFile bntPath (markedText ++ mainStr)
    let some act := actualByDef[dn]? | throw (IO.userError s!"missing eval actual for {dn}")
    let expReach := expectedReachFromActual act
    let expFail? := expectedFailureFromActual act opSpans
    let expVal? := if expFail?.isSome then none else (act.getObjVal? "outcome").toOption.bind renderConcreteOutcome
    let task : IO (String × Json × String × String) := do
      let r ← runSimple {
        cmd := cliExe.toString
        args := #["run", "--diagnostics=json", "--allow-effects=Console.Write", bntPath.toString]
      }
      IO.FS.writeFile (outDir / s!"{shortName}.stdout") r.stdout
      IO.FS.writeFile (outDir / s!"{shortName}.stderr") r.stderr
      match compareCliRun r.exitCode r.stdout r.stderr expReach expVal? expFail? mSpans with
      | .matched =>
        let row := Json.mkObj [
          ("definition", Json.str dn),
          ("reached", toJson expReach),
          ("exit", toJson r.exitCode),
          ("errors", toJson (extractErrorCodes r.stderr))
        ]
        return (dn, row, r.stdout, r.stderr)
      | .markerFailure c => throw (IO.userError s!"arithmetic VM {dn}: unexpected markerFailure {c}")
      | .mismatch msg => throw (IO.userError s!"arithmetic VM {dn}: {msg}")
    tasks := tasks.push task
  let runResults ← runParallel jobs tasks
  let mut runsJson : Array Json := #[]
  let mut savedIO : Std.HashMap String (String × String) := {}
  for (dn, row, outS, errS) in runResults do
    runsJson := runsJson.push row
    savedIO := savedIO.insert dn (outS, errS)
  -- MarkerFailure check: invoking addition.bnt with a closed stdout pipe yields R0201 (EPIPE)
  let mfErrPath := outDir / "marker-failure.stderr"
  let mfRes ← runSimple {
    cmd := "/bin/sh"
    args := #["-c", "rc=$( { { \"$1\" run --diagnostics=json \"$2\" 2>\"$3\"; echo $? >&4; } | : ; } 4>&1 ); exit \"$rc\"",
              "--", cliExe.toString, (outDir / "addition.bnt").toString, mfErrPath.toString]
  }
  let mfStderr ← if (← mfErrPath.pathExists) then IO.FS.readFile mfErrPath else pure mfRes.stderr
  IO.FS.writeFile mfErrPath (mfStderr.replace outDir.toString "<tmp>")
  let markerFailureCode ←
    match compareCliRun mfRes.exitCode "" mfStderr (expectedReachFromActual evalByDef[".addition"]!) (some "10") none mSpans with
    | .markerFailure code => pure code
    | other => throw (IO.userError s!"arithmetic VM: Console.Write failure not classified as MarkerFailure: {repr other} (rc={mfRes.exitCode}, stderr={mfStderr})")
  -- Negative probes
  let mut negatives : Array String := #[]
  let addOrigBody ← IO.ofExcept (reqField origDefs[".addition"]! "body" "addition")
  let addMarkBody ← IO.ofExcept (reqField markDefs[".addition"]! "body" "marked addition")
  if normalizeAst (corruptBinOp addMarkBody) == normalizeAst addOrigBody then
    throw (IO.userError "negative probe instrumentationStructure accepted mutated op")
  negatives := negatives.push "instrumentationStructure"
  let shortEntries := entries[".shortAnd"]!
  let badShort := shortEntries.set! (shortEntries.size - 1)
    (shortEntries[shortEntries.size - 1]!.setObjVal! "expression" (Json.mkObj [("funName", Json.mkObj [
      ("name", Json.str "unmodeled"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
    ])]))
  match requireClosed badShort with
  | .ok _ => throw (IO.userError "negative probe unknownInSkippedBranch accepted unmodeled funName")
  | .error _ => negatives := negatives.push "unknownInSkippedBranch"
  for fld in ["reach", "value", "failurePosition"] do
    let target := if fld != "failurePosition" then ".addition" else ".childFailure"
    let (stdo, stde) := savedIO[target]!
    let ev := evalByDef[target]!
    let expR := expectedReachFromActual ev
    let expF := expectedFailureFromActual ev opSpans
    let expV := if expF.isSome then none else (ev.getObjVal? "outcome").toOption.bind renderConcreteOutcome
    let (ec, outMut, errMut) :=
      if fld == "reach" then (0, stdo.replace "REACH:" "BROKEN:", stde)
      else if fld == "value" then (0, stdo.replace "VALUE:10" "VALUE:11", stde)
      else
        let lines := (stde.splitOn "\n").map fun l =>
          match parseStrict l with
          | .ok j =>
            if (j.getObjValAs? String "severity").toOption == some "error" then
              let p := (j.getObjVal? "primary").toOption.getD Json.null
              let st := (p.getObjVal? "start").toOption.getD Json.null
              let off := (st.getObjValAs? Nat "offset").toOption.getD 0
              (j.setObjVal! "primary" (p.setObjVal! "start" (st.setObjVal! "offset" (toJson (off + 1))))).compress
            else l
          | .error _ => l
        (1, stdo, String.intercalate "\n" lines)
    match compareCliRun ec outMut errMut expR expV expF mSpans with
    | .matched => throw (IO.userError s!"arithmetic VM negative probe '{fld}' unexpectedly matched")
    | _ => negatives := negatives.push fld
  let summary := Json.mkObj [
    ("kind", Json.str "interval-vm-comparison"),
    ("compared", toJson runsJson.size),
    ("excluded", toJson (0 : Nat)),
    ("operations", toJson sites.size),
    ("runs", Json.arr runsJson),
    ("markerFailureExcluded", Json.str markerFailureCode),
    ("negativeCases", toJson negatives),
    ("sites", Json.arr sites)
  ]
  writePretty (outDir / "vm-summary.json") summary
  return summary

-- ============================================================================
-- 2. Independent Range VM comparison (`range-expectations.json` + 6 specs)
-- ============================================================================

private structure RangeSpec where
  name : String
  checks : List (Int × Int × Int)
  raw : Bool
  value? : Option String := none
  failure? : Option String := none
  outer : Bool := false
  arithmetic : List (String × List Int × SpecVal) := []

private def mkConVal (owner name : String) (args : Array Json) (tys : Array Json := #[]) : Json :=
  Json.mkObj [("con", Json.mkObj [
    ("owner", Json.str owner), ("name", Json.str name),
    ("args", Json.arr args), ("types", Json.arr tys)
  ])]

private def mkIntVal (n : Int) : Json :=
  Json.mkObj [("integer", Json.str (toString n))]

private def renderRangeResult (lo hi n : Int) : String :=
  if hi < lo then s!"InvalidBounds:{lo}:{hi}"
  else if n < lo || n > hi then s!"OutOfRange:{lo}:{hi}:{n}"
  else s!"Ok:{lo}:{hi}:{n}"

private def parseTripleInt (j : Json) : Except String (Int × Int × Int) := do
  let arr ← j.getArr?
  if arr.size != 3 then throw "expected 3-element integer triple"
  let p (x : Json) : Except String Int :=
    match x with
    | .str s => match s.toInt? with | some v => .ok v | none => .error s!"bad int string '{s}'"
    | .num n => .ok n.mantissa
    | _ => .error "expected int or string"
  return (← p arr[0]!, ← p arr[1]!, ← p arr[2]!)

private def loadRangeSpecs (formalRoot : System.FilePath) : IO (Array RangeSpec) := do
  let doc ← readFileStrict (formalRoot / "exchange" / "desugar_export" / "interval" / "range-expectations.json")
  let cases ← IO.ofExcept (reqArr doc "cases" "range-expectations")
  let mut specs : Array RangeSpec := #[]
  for c in cases do
    if (c.getObjValAs? String "input").toOption != some "range" ||
       (c.getObjValAs? String "id").toOption == some "unrelated" then
      continue
    let cid := (c.getObjValAs? String "id").toOption.getD ""
    let argOpt : Option (Int × Int × Int) ←
      match c.getObjVal? "arguments" with
      | .ok aj =>
        if aj.isNull then pure none else pure (some (← IO.ofExcept (parseTripleInt aj)))
      | .error _ => pure none
    let valOpt := (c.getObjValAs? String "value").toOption
    let failOpt := (c.getObjValAs? String "failure").toOption
    if (c.getObjValAs? String "raw").isOk then
      let some (lo, hi, n) := argOpt | throw (IO.userError s!"range-expectations {cid}: missing arguments")
      let recRes ← IO.ofExcept (reqField c "result" cid)
      let expRender ←
        if let .ok (.arr okArgs) := recRes.getObjVal? "Ok" then
          let strs ← IO.ofExcept (okArgs.mapM (·.getStr?))
          pure ("Ok:" ++ String.intercalate ":" strs.toList)
        else
          let errObj ← IO.ofExcept (reqField recRes "Error" cid)
          let ctor ← IO.ofExcept (reqStr errObj "constructor" cid)
          let eArgs ← IO.ofExcept (reqArr errObj "arguments" cid)
          let strs ← IO.ofExcept (eArgs.mapM (·.getStr?))
          pure (ctor ++ ":" ++ String.intercalate ":" strs.toList)
      if renderRangeResult lo hi n != expRender then
        throw (IO.userError s!"range-expectations {cid}: independent render mismatch")
      for fld in ["raw", "projection", "onlyOk"] do
        if let .ok nm := c.getObjValAs? String fld then
          specs := specs.push { name := nm, checks := [(lo, hi, n)], raw := fld == "raw", value? := valOpt }
    else
      let checks := match argOpt with
        | some t => [t]
        | none => [(0, 10, 5), (100, 110, 105)]
      for fld in ["projection", "onlyOk"] do
        if let .ok nm := c.getObjValAs? String fld then
          specs := specs.push {
            name := nm, checks := checks, raw := false,
            value? := valOpt, failure? := failOpt, outer := cid == "nested-outer"
          }
  specs := specs ++ #[
    { name := "savedResult", checks := [(0, 10, 5)], raw := false, value? := some "5" },
    { name := "importedAlias", checks := [(0, 10, 5)], raw := false, value? := some "5" },
    { name := "argumentOrder", checks := [(0, 10, 5)], raw := true, arithmetic := [
      ("2 + 3", [2, 3], .int 5), ("9 + 1", [9, 1], .int 10), ("1 - 1", [1, 1], .int 0)
    ] },
    { name := "firstArgumentFailure", checks := [], raw := true, failure? := some "zeroDivisor",
      arithmetic := [("8 div 0", [8, 0], .fail "zeroDivisor")] },
    { name := "secondArgumentFailure", checks := [], raw := true, failure? := some "zeroDivisor",
      arithmetic := [("2 + 3", [2, 3], .int 5), ("8 div 0", [8, 0], .fail "zeroDivisor")] },
    { name := "argumentReturn", checks := [], raw := false, value? := some "42" }
  ]
  return specs

private def buildRangeEvaluation (d : Json) (spec : RangeSpec) (sites : Array Json) (origBytes : ByteArray)
    (names : Json) (checkDecl valueDecl : String) : Except String Json := do
  let defName ← reqStr d "name" "def"
  let ownerNm ← reqStr names "owner" "names"
  let checkedCtor ← reqStr names "checkedConstructor" "names"
  let resultNm ← reqStr names "result" "names"
  let errorNm ← reqStr names "error" "names"
  let okNm ← reqStr names "ok" "names"
  let errNm ← reqStr names "err" "names"
  let invNm ← reqStr names "invalidBounds" "names"
  let oorNm ← reqStr names "outOfRange" "names"
  let ownSites := sites.filter fun s =>
    match s.getObjVal? "key" with | .ok (.arr #[.str dn, _]) => dn == defName | _ => false
  let mut trace : Array Json := #[]
  let mkPayload (lo hi n : Int) : Json :=
    mkConVal ownerNm checkedCtor #[mkIntVal lo, mkIntVal hi, mkIntVal n]
  for (frag, args, res) in spec.arithmetic do
    let matching := ownSites.filter fun s =>
      match (s.getObjVal? "span").toOption.bind parseSpanPair with
      | some (st, en) => sliceBytes origBytes st en == frag
      | none => false
    if matching.size != 1 then throw s!"range eval {defName}: expected 1 arith site for '{frag}'"
    let site := matching[0]!
    let bin ← reqField (← reqField site "expression" "site") "binary" "site.expr"
    let op ← reqStr bin "op" "binary"
    let ty ← reqField bin "operand" "binary"
    let resJ := match res with
      | .fail c => Json.mkObj [("failed", Json.str c)]
      | .int n => Json.mkObj [("normal", mkIntVal n)]
      | .bool b => Json.mkObj [("normal", Json.mkObj [("boolean", Json.bool b)])]
    trace := trace.push (Json.mkObj [
      ("key", ← reqField site "key" "site"),
      ("operation", Json.mkObj [("binary", Json.str op), ("type", ty)]),
      ("arguments", Json.arr (args.toArray.map mkIntVal)),
      ("result", resJ)
    ])
  let checkSites := (ownSites.filter fun s =>
    (s.getObjVal? "expression" >>= (·.getObjVal? "call") >>= (·.getObjVal? "callee") >>=
      (·.getObjVal? "funName") >>= (·.getObjValAs? String "name")).toOption == some checkDecl
  ).qsort fun a b =>
    let pa := (a.getObjVal? "key" >>= (·.getArr?) |>.toOption.bind (·[1]?) |>.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
    let pb := (b.getObjVal? "key" >>= (·.getArr?) |>.toOption.bind (·[1]?) |>.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
    pa < pb
  if spec.checks.length > checkSites.size then
    throw s!"range eval {defName}: more checks ({spec.checks.length}) than sites ({checkSites.size})"
  let resultTypes : Array Json := #[
    Json.mkObj [("data", Json.mkObj [("name", Json.str ownerNm), ("args", Json.arr #[])])],
    Json.mkObj [("data", Json.mkObj [("name", Json.str errorNm), ("args", Json.arr #[])])]
  ]
  let defTypes ← reqArr d "types" "def"
  let mut lastResult? : Option Json := none
  let mut lastWasOk : Bool := false
  for i in [:spec.checks.length] do
    let site := checkSites[i]!
    let (lo, hi, n) := spec.checks[i]!
    let sKey ← reqField site "key" "site"
    let some tRow := defTypes.find? (fun t => (t.getObjVal? "key").toOption == some sKey)
      | throw s!"range eval {defName}: call type missing"
    let callTy ← reqField tRow "type" "type row"
    let dObj ← reqField callTy "data" "callTy"
    if (dObj.getObjValAs? String "name").toOption != some resultNm then
      throw s!"range eval {defName}: call type not Result"
    let dArgs ← reqArr dObj "args" "callTy.data"
    if dArgs.size != 2 || (dArgs[0]!.getObjVal? "refined" >>= (·.getObjVal? "base")).toOption != some resultTypes[0]! ||
       dArgs[1]! != resultTypes[1]! then
      throw s!"range eval {defName}: refined Result type mismatch"
    let (resCon, opRes, isOk) :=
      if hi < lo then
        let err := Json.mkObj [("invalidBounds", Json.arr #[Json.str (toString lo), Json.str (toString hi)])]
        let rErr := Json.mkObj [("rangeError", Json.mkObj [("owner", Json.str errorNm), ("name", Json.str invNm), ("error", err)])]
        (mkConVal resultNm errNm #[rErr] resultTypes, Json.mkObj [("failed", err)], false)
      else if n < lo || n > hi then
        let err := Json.mkObj [("outOfRange", Json.arr #[Json.str (toString lo), Json.str (toString hi), Json.str (toString n)])]
        let rErr := Json.mkObj [("rangeError", Json.mkObj [("owner", Json.str errorNm), ("name", Json.str oorNm), ("error", err)])]
        (mkConVal resultNm errNm #[rErr] resultTypes, Json.mkObj [("failed", err)], false)
      else
        let pay := mkPayload lo hi n
        (mkConVal resultNm okNm #[pay] resultTypes, Json.mkObj [("normal", pay)], true)
    lastResult? := some resCon
    lastWasOk := isOk
    trace := trace.push (Json.mkObj [
      ("key", sKey),
      ("operation", Json.mkObj [("standard", Json.str checkDecl)]),
      ("arguments", Json.arr #[mkIntVal lo, mkIntVal hi, mkIntVal n]),
      ("result", opRes)
    ])
  if !spec.raw && !spec.checks.isEmpty && lastWasOk then
    let projSites := ownSites.filter fun s =>
      (s.getObjVal? "expression" >>= (·.getObjVal? "call") >>= (·.getObjVal? "callee") >>=
        (·.getObjVal? "funName") >>= (·.getObjValAs? String "name")).toOption == some valueDecl
    if projSites.size != 1 then throw s!"range eval {defName}: expected 1 projection site, got {projSites.size}"
    let pSite := projSites[0]!
    let (lo, hi, n) := if spec.outer then spec.checks.head! else spec.checks.getLast!
    trace := trace.push (Json.mkObj [
      ("key", ← reqField pSite "key" "projSite"),
      ("operation", Json.mkObj [("standard", Json.str valueDecl)]),
      ("arguments", Json.arr #[mkPayload lo hi n]),
      ("result", Json.mkObj [("normal", mkIntVal n)])
    ])
    if spec.failure? == some "overflow" || defName.startsWith ".increment" then
      let binSites := ownSites.filter fun s => (s.getObjVal? "expression" >>= (·.getObjVal? "binary")).isOk
      if binSites.size != 1 then throw s!"range eval {defName}: expected 1 binary site, got {binSites.size}"
      let bSite := binSites[0]!
      let bin ← reqField (← reqField bSite "expression" "bSite") "binary" "bSite.expr"
      let op ← reqStr bin "op" "binary"
      let ty ← reqField bin "operand" "binary"
      let bRes := if spec.failure?.isSome then Json.mkObj [("failed", Json.str "overflow")] else Json.mkObj [("normal", mkIntVal 10)]
      trace := trace.push (Json.mkObj [
        ("key", ← reqField bSite "key" "bSite"),
        ("operation", Json.mkObj [("binary", Json.str op), ("type", ty)]),
        ("arguments", Json.arr #[mkIntVal n, mkIntVal 1]),
        ("result", bRes)
      ])
  let outcome : Json ←
    match spec.failure? with
    | some f => pure (Json.mkObj [("failed", Json.str f)])
    | none =>
      if spec.raw then
        match lastResult? with
        | some r => pure (Json.mkObj [("returned", r)])
        | none => throw s!"range eval {defName}: raw spec missing result"
      else
        match spec.value? with
        | some vs => pure (Json.mkObj [("returned", Json.mkObj [("integer", Json.str vs)])])
        | none => throw s!"range eval {defName}: non-raw spec missing value"
  return Json.mkObj [("outcome", outcome), ("trace", Json.arr trace)]

def exerciseRangeVm (formalRoot dir cliExe outDir : System.FilePath) (jobs : Nat := 4) : IO Json := do
  IO.FS.createDirAll outDir
  let origInp ← readFirstInput (dir / "original" / "interval-material.json")
  let origMan ← readFirstInput (dir / "original" / "interval-manifest.json")
  let origObs ← readFirstInput (dir / "original" / "interval-observations.json")
  let markInp ← readFirstInput (dir / "instrumented" / "interval-material.json")
  let markMan ← readFirstInput (dir / "instrumented" / "interval-manifest.json")
  let origBytes ← IO.FS.readBinFile (dir / "original.bnt")
  let markBytes ← IO.FS.readBinFile (dir / "instrumented.bnt")
  let markedText ← IO.FS.readFile (dir / "instrumented.bnt")
  let sitesRaw ← IO.ofExcept (reqArr (← readFileStrict (dir / "vm-sites.json")) "sites" "vm-sites")
  let sites ← IO.ofExcept (connectSites sitesRaw markMan markBytes)
  let entries ← IO.ofExcept (extractCorrespondence origMan)
  let (origDefs, origOrder) ← IO.ofExcept (collectUniqueDefs origInp)
  let (markDefs, _) ← IO.ofExcept (collectUniqueDefs markInp)
  let obsMap ← IO.ofExcept (validateObservedBodies origObs)
  let standards : Array Json ← IO.ofExcept (reqArr origInp "standards" "origInp")
  let apiAt : Array Json ← IO.ofExcept (reqArr origInp "apiAt" "origInp")
  let checkStds := standards.filter fun s => (s.getObjVal? "rule" >>= (·.getObjVal? "rangeCheck")).isOk
  let valueStds := standards.filter fun s => (s.getObjVal? "rule" >>= (·.getObjVal? "rangeValue")).isOk
  if checkStds.size != 1 || valueStds.size != 1 then
    throw (IO.userError s!"range VM: expected 1 rangeCheck and 1 rangeValue standard")
  let checkDecl ← IO.ofExcept (reqStr checkStds[0]! "declaration" "checkStd")
  let valueDecl ← IO.ofExcept (reqStr valueStds[0]! "declaration" "valueStd")
  let names ← IO.ofExcept (reqField (← IO.ofExcept (reqField checkStds[0]! "rule" "checkStd")) "rangeCheck" "rule")
  let specs ← loadRangeSpecs formalRoot
  let mut specMap : Std.HashMap String RangeSpec := {}
  for sp in specs do
    specMap := specMap.insert ("." ++ sp.name) sp
  -- Verify AST equivalence for ALL definitions (including observation-only)
  if origDefs.size != markDefs.size then throw (IO.userError "range VM: orig/mark def count mismatch")
  for dn in origOrder do
    let d := origDefs[dn]!
    let some md := markDefs[dn]? | throw (IO.userError s!"range VM: missing marked def {dn}")
    let nParams := ((d.getObjVal? "params" >>= (·.getArr?)).toOption.getD #[]).size
    let paramEnv : Array Json := (Array.range nParams).map fun i => Json.mkObj [("parameter", toJson i)]
    let oBody ← IO.ofExcept (reqField d "body" "def")
    let mBody ← IO.ofExcept (reqField md "body" "marked def")
    if normalizeAst oBody paramEnv != normalizeAst mBody paramEnv then
      throw (IO.userError s!"range VM: AST mismatch on {dn}")
  -- Verify sites against original correspondence
  for s in sites do
    let keyArr ← IO.ofExcept (reqArr s "key" "site")
    let dn ← IO.ofExcept keyArr[0]!.getStr?
    let pre := (keyArr[1]!.getStr?.toOption >>= String.toNat?).getD 0
    let some es := entries[dn]? | throw (IO.userError s!"range site def missing: {dn}")
    let row := es[pre]!
    if (row.getObjVal? "span").toOption != (s.getObjVal? "span").toOption ||
       (row.getObjVal? "expression").toOption != (s.getObjVal? "expression").toOption ||
       (row.getObjValAs? Bool "acquired").toOption != some true then
      throw (IO.userError s!"range site correspondence mismatch at {dn}:{pre}")
  -- Build selected definitions with independent expected + evaluation
  let mut selected : Array Json := #[]
  for sp in specs do
    let dn := "." ++ sp.name
    let some d := origDefs[dn]? | throw (IO.userError s!"range VM: missing spec def {dn}")
    let some es := entries[dn]? | throw (IO.userError s!"range VM: missing correspondence {dn}")
    let some ob := obsMap[dn]? | throw (IO.userError s!"range VM: missing observation {dn}")
    let defApis := apiAt.filter fun (a : Json) =>
      match a.getObjVal? "key" with | .ok (.arr #[.str k, _]) => k == dn | _ => false
    IO.ofExcept (requireClosed es standards defApis false)
    if (ob.getObjValAs? String "coverage").toOption != some "Prepared" ||
       (ob.getObjValAs? Bool "unsupported").toOption == some true then
      throw (IO.userError s!"range VM: spec def excluded/unsupported: {dn}")
    let expJson ← IO.ofExcept (buildExpectation ob es {})
    let evalJson ← IO.ofExcept (buildRangeEvaluation d sp sites origBytes names checkDecl valueDecl)
    IO.ofExcept (unwrapUnitReturnTail (← IO.ofExcept (reqField d "body" "def")) es)
    let d1 := d |>.setObjVal! "expected" expJson |>.setObjVal! "evaluation" evalJson
    let d2 ← IO.ofExcept (rewriteRootTypeToUnit d1)
    selected := selected.push d2
  let mut selectedOut : Array Json := #[]
  for dn in origOrder do
    if !specMap.contains dn then
      let rsn := if dn.endsWith "Fields" || dn == ".threeFields" then "observationOnly" else "parameterOrGeneralCall"
      selectedOut := selectedOut.push (Json.mkObj [("definition", Json.str dn), ("reason", Json.str rsn)])
  let mods ← IO.ofExcept (reqArr origInp "modules" "origInp")
  if mods.size != 1 then throw (IO.userError "range VM: expected 1 module")
  let selApis := apiAt.filter fun a =>
    match a.getObjVal? "key" with | .ok (.arr #[.str k, _]) => specMap.contains k | _ => false
  let evalInp := origInp
    |>.setObjVal! "modules" (Json.arr #[mods[0]!.setObjVal! "definitions" (Json.arr selected)])
    |>.setObjVal! "apiAt" (Json.arr selApis)
  let evalReport ← IO.ofExcept (runEvalCorpusSingle evalInp)
  IO.FS.writeFile (outDir / "range-closed.report.json") (evalReport.compress ++ "\n")
  if (evalReport.getObjValAs? String "comparedCount").toOption != some (toString specs.size) ||
     (evalReport.getObjValAs? String "excludedCount").toOption != some "0" then
    throw (IO.userError s!"range VM eval counts mismatch: {evalReport.compress}")
  let repInp0 := ((evalReport.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]).getD 0 Json.null
  let repBodies := (repInp0.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
  let mut actualByDef : Std.HashMap String Json := {}
  for rb in repBodies do
    let dn ← IO.ofExcept (reqStr rb "definition" "rep body")
    if (rb.getObjValAs? Bool "comparisonEligible").toOption != some true ||
       (rb.getObjValAs? Bool "matched").toOption != some true then
      throw (IO.userError s!"range VM eval body not matched: {dn}")
    actualByDef := actualByDef.insert dn (← IO.ofExcept (reqField rb "actual" "rep body"))
  let opSpans := siteOpSpanMap sites
  let mSpans := siteMarkerSpans sites
  let mut tasks : Array (IO (String × Json × String)) := #[]
  for sp in specs do
    let dn := "." ++ sp.name
    let some act := actualByDef[dn]? | throw (IO.userError s!"range VM: missing actual for {dn}")
    let mainStr :=
      if sp.raw then
        "\nfunction main() -> Unit uses Console.Write\n  match " ++ sp.name ++ "() with\n" ++
        "    case Result.Ok(checked) -> Console.writeLine(\"VALUE:Ok:${R.minimum(checked)}:${R.maximum(checked)}:${R.value(checked)}\")\n" ++
        "    case Result.Error(R.RangeError.InvalidBounds(lo, hi)) -> Console.writeLine(\"VALUE:InvalidBounds:${lo}:${hi}\")\n" ++
        "    case Result.Error(R.RangeError.OutOfRange(lo, hi, n)) -> Console.writeLine(\"VALUE:OutOfRange:${lo}:${hi}:${n}\")\n" ++
        "  end match\nend function\n"
      else
        "\nfunction main() -> Unit uses Console.Write\n  Console.writeLine(\"VALUE:${" ++ sp.name ++ "()}\")\nend function\n"
    let bntPath := outDir / s!"{sp.name}.bnt"
    IO.FS.writeFile bntPath (markedText ++ mainStr)
    let expReach := expectedReachFromActual act
    let expFail? := expectedFailureFromActual act opSpans
    let expVal? :=
      if expFail?.isSome then none
      else if sp.raw then
        match sp.checks.head? with
        | some (lo, hi, n) => some (renderRangeResult lo hi n)
        | none => sp.value?
      else sp.value?
    let task : IO (String × Json × String) := do
      let r ← runSimple {
        cmd := cliExe.toString
        args := #["run", "--diagnostics=json", "--allow-effects=Console.Write", bntPath.toString]
      }
      IO.FS.writeFile (outDir / s!"{sp.name}.stdout") r.stdout
      IO.FS.writeFile (outDir / s!"{sp.name}.stderr") r.stderr
      match compareCliRun r.exitCode r.stdout r.stderr expReach expVal? expFail? mSpans with
      | .matched =>
        let row := Json.mkObj [
          ("definition", Json.str dn),
          ("reached", toJson expReach),
          ("exit", toJson r.exitCode),
          ("errors", toJson (extractErrorCodes r.stderr))
        ]
        return (dn, row, r.stdout)
      | .markerFailure c => throw (IO.userError s!"range VM {dn}: unexpected markerFailure {c}")
      | .mismatch msg => throw (IO.userError s!"range VM {dn}: {msg}")
    tasks := tasks.push task
  let runResults ← runParallel jobs tasks
  let mut runsJson : Array Json := #[]
  let mut savedStdout : Std.HashMap String String := {}
  for (dn, row, outS) in runResults do
    runsJson := runsJson.push row
    savedStdout := savedStdout.insert dn outS
  -- Independent unrelatedCaller observation (VALUE:105)
  let unrelPath := outDir / "unrelatedCaller.bnt"
  IO.FS.writeFile unrelPath (markedText ++ "\nfunction main() -> Unit uses Console.Write\n Console.writeLine(\"VALUE:${unrelatedCaller()}\")\nend function\n")
  let unrelR ← runSimple {
    cmd := cliExe.toString
    args := #["run", "--diagnostics=json", "--allow-effects=Console.Write", unrelPath.toString]
  }
  let mut unrelMarkers : Array String := #[]
  for (owner, decl) in [(".unrelatedCaller", checkDecl), (".unrelated", checkDecl), (".unrelated", valueDecl)] do
    let ms := sites.filter fun s =>
      let kOk := match s.getObjVal? "key" with | .ok (.arr #[.str dn, _]) => dn == owner | _ => false
      let cOk := (s.getObjVal? "expression" >>= (·.getObjVal? "call") >>= (·.getObjVal? "callee") >>=
        (·.getObjVal? "funName") >>= (·.getObjValAs? String "name")).toOption == some decl
      kOk && cOk
    if ms.size != 1 then throw (IO.userError s!"range VM: unrelatedCaller site missing for {owner}")
    unrelMarkers := unrelMarkers.push (← IO.ofExcept (reqStr ms[0]! "marker" "site"))
  let unrelLines := (unrelR.stdout.splitOn "\n").toArray.filter (!·.isEmpty)
  if unrelR.exitCode != 0 || unrelLines != unrelMarkers.push "VALUE:105" || !(extractErrorCodes unrelR.stderr).isEmpty then
    throw (IO.userError s!"range VM: unrelatedCaller failed: rc={unrelR.exitCode}, out={unrelLines.toList}")
  -- Negative probes
  let mut negatives : Array String := #[]
  match requireClosed entries[".lower"]! standards #[] false with
  | .ok _ => throw (IO.userError "range VM: unidentifiedRangeCall accepted")
  | .error _ => negatives := negatives.push "unidentifiedRangeCall"
  for (fld, target, oldS, newS) in [
    ("resultConstructor", ".lower", "Ok:0:10:0", "Error:0:10:0"),
    ("minimum", ".lower", "Ok:0:10:0", "Ok:1:10:0"),
    ("maximum", ".lower", "Ok:0:10:0", "Ok:0:9:0"),
    ("value", ".lower", "Ok:0:10:0", "Ok:0:10:1"),
    ("reversedPriority", ".reversedOutside", "InvalidBounds:10:0", "OutOfRange:10:0:15")
  ] do
    let act := actualByDef[target]!
    let brokenOut := savedStdout[target]!.replace oldS newS
    match compareCliRun 0 brokenOut "" (expectedReachFromActual act) (some oldS) none mSpans with
    | .matched => throw (IO.userError s!"range VM negative probe '{fld}' accepted")
    | _ => negatives := negatives.push fld
  let selOps := sites.foldl (init := 0) fun acc s =>
    match s.getObjVal? "key" with | .ok (.arr #[.str dn, _]) => if specMap.contains dn then acc + 1 else acc | _ => acc
  let summary := Json.mkObj [
    ("kind", Json.str "interval-range-vm-comparison"),
    ("compared", toJson runsJson.size),
    ("evaluationExcluded", toJson (0 : Nat)),
    ("selectedOut", Json.arr selectedOut),
    ("operations", toJson sites.size),
    ("selectedOperations", toJson selOps),
    ("runs", Json.arr runsJson),
    ("sites", Json.arr sites),
    ("independentObservations", Json.arr #[Json.mkObj [("definition", Json.str ".unrelatedCaller"), ("value", Json.str "105")]]),
    ("negativeCases", toJson negatives)
  ]
  writePretty (outDir / "range-vm-summary.json") summary
  return summary

-- ============================================================================
-- 3. Independent Shifts VM comparison (108 hand-written specs)
-- ============================================================================

/-- Generate the 108 independent shift VM expectations (`specifications`). -/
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

private def shiftExpectedMessage (stdName : String) : String :=
  let trimmed := if stdName.startsWith "Benitoite." then (stdName.drop "Benitoite.".length).toString else stdName
  match trimmed.splitOn "." with
  | [mod, dir] =>
    let target :=
      if mod == "Integer64" then "Integer"
      else if mod == "UnsignedInteger" then "UnsignedInteger64"
      else if mod == "UnsignedInteger8" then "Byte"
      else mod
    s!"argument 2 of `{target}.{dir}` is out of range"
  | _ => ""

private def checkShiftCliRun (exitCode : Nat) (stdout stderr : String)
    (stdName : String) (outside : Bool) (res? : Option Int)
    (site : Json) (bntPath : System.FilePath) (mSpans : Array (Nat × Nat)) :
    Except String Json := do
  let sKey ← reqArr site "key" "site"
  let dn ← sKey[0]!.getStr?
  let pre ← sKey[1]!.getStr?
  let expReach := #[s!"REACH:{dn}:{pre}"]
  let some (opSt, opEn) := (site.getObjVal? "operationSpan").toOption.bind parseSpanPair
    | throw s!"shift {dn}: missing operationSpan"
  let expFail? := if outside then some ("outsideDomain", opSt, opEn) else none
  let expVal? := if outside then none else res?.map toString
  match compareCliRun exitCode stdout stderr expReach expVal? expFail? mSpans with
  | .matched => pure ()
  | .markerFailure c => throw s!"shift {dn}: unexpected markerFailure {c}"
  | .mismatch msg => throw s!"shift {dn}: {msg}"
  let mut fields : List (String × Json) := [
    ("reached", toJson expReach),
    ("exit", toJson exitCode),
    ("errors", toJson (extractErrorCodes stderr))
  ]
  if outside then
    let mut errs : Array Json := #[]
    for rawLine in stderr.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then continue
      if let .ok j := parseStrict line then
        if (j.getObjValAs? String "severity").toOption == some "error" then
          errs := errs.push j
    if errs.size != 1 then throw s!"shift {dn}: expected 1 error diagnostic"
    let err := errs[0]!
    let code ← reqStr err "code" "err"
    let prim ← reqField err "primary" "err"
    let fileStr ← reqStr prim "file" "err.primary"
    let msg ← reqStr err "message" "err"
    let expMsg := shiftExpectedMessage stdName
    if code != "R0701" || fileStr != bntPath.toString || msg != expMsg then
      throw s!"shift {dn}: R0701 check failed: code={code}, file={fileStr}, msg={msg} (exp {expMsg})"
    let stOff := (prim.getObjVal? "start" >>= (·.getObjValAs? Nat "offset")).toOption.getD 0
    let enOff := (prim.getObjVal? "end" >>= (·.getObjValAs? Nat "offset")).toOption.getD 0
    fields := fields ++ [("failureLocation", Json.mkObj [
      ("file", Json.str (bntPath.fileName.getD bntPath.toString)),
      ("start", toJson stOff),
      ("end", toJson enOff),
      ("kind", Json.str "sourceCall"),
      ("message", Json.str msg)
    ])]
  return Json.mkObj fields

def exerciseShiftVm (dir cliExe outDir : System.FilePath) (jobs : Nat := 4) : IO Json := do
  IO.FS.createDirAll outDir
  let origInp ← readFirstInput (dir / "original" / "interval-material.json")
  let origMan ← readFirstInput (dir / "original" / "interval-manifest.json")
  let origObs ← readFirstInput (dir / "original" / "interval-observations.json")
  let markInp ← readFirstInput (dir / "instrumented" / "interval-material.json")
  let markMan ← readFirstInput (dir / "instrumented" / "interval-manifest.json")
  let markBytes ← IO.FS.readBinFile (dir / "instrumented.bnt")
  let markedText ← IO.FS.readFile (dir / "instrumented.bnt")
  let sitesRaw ← IO.ofExcept (reqArr (← readFileStrict (dir / "vm-sites.json")) "sites" "vm-sites")
  let sites ← IO.ofExcept (connectSites sitesRaw markMan markBytes)
  let (origDefs, origOrder) ← IO.ofExcept (collectUniqueDefs origInp)
  let (markDefs, _) ← IO.ofExcept (collectUniqueDefs markInp)
  let entries ← IO.ofExcept (extractCorrespondence origMan)
  let obsMap ← IO.ofExcept (validateObservedBodies origObs)
  let standards ← IO.ofExcept (reqArr origInp "standards" "origInp")
  let apiAt ← IO.ofExcept (reqArr origInp "apiAt" "origInp")
  if origDefs.size != 108 || markDefs.size != 108 || sites.size != 108 then
    throw (IO.userError s!"shift VM: count mismatch orig={origDefs.size}, mark={markDefs.size}, sites={sites.size}")
  let mut stdByName : Std.HashMap String (String × Json) := {}
  let mut stdNameByDecl : Std.HashMap String String := {}
  for s in standards do
    let nm ← IO.ofExcept (reqStr s "name" "std")
    let decl ← IO.ofExcept (reqStr s "declaration" "std")
    stdByName := stdByName.insert nm (decl, s)
    stdNameByDecl := stdNameByDecl.insert decl nm
  let mut siteByDef : Std.HashMap String Json := {}
  for s in sites do
    let keyArr ← IO.ofExcept (reqArr s "key" "site")
    let dn ← IO.ofExcept keyArr[0]!.getStr?
    siteByDef := siteByDef.insert dn s
  let mut specMap : Std.HashMap String (String × String × Nat × Int × Int × Bool × Option Int × Option String) := {}
  for (dn, stdNm, kind, w, opnd, amt, out, res?, excl?) in shiftVmSpecs do
    specMap := specMap.insert dn (stdNm, kind, w, opnd, amt, out, res?, excl?)
  let mods ← IO.ofExcept (reqArr origInp "modules" "origInp")
  if mods.size != 1 then throw (IO.userError "shift VM: expected 1 module")
  let defs ← IO.ofExcept (reqArr mods[0]! "definitions" "mod")
  let mut outDefs : Array Json := #[]
  let mut expEvalByDef : Std.HashMap String Json := {}
  for d in defs do
    let dn ← IO.ofExcept (reqStr d "name" "def")
    let some (stdNm, kind, _, opnd, amt, _, _, excl?) := specMap[dn]? | throw (IO.userError s!"unexpected shift def {dn}")
    let some site := siteByDef[dn]? | throw (IO.userError s!"missing shift site {dn}")
    let some md := markDefs[dn]? | throw (IO.userError s!"missing marked shift def {dn}")
    let some es := entries[dn]? | throw (IO.userError s!"missing shift entries {dn}")
    let some ob := obsMap[dn]? | throw (IO.userError s!"missing shift obs {dn}")
    let sKey ← IO.ofExcept (reqArr site "key" "site")
    let pre := (sKey[1]!.getStr?.toOption >>= String.toNat?).getD 0
    let row := es[pre]!
    if (row.getObjVal? "span").toOption != (site.getObjVal? "span").toOption ||
       (row.getObjVal? "expression").toOption != (site.getObjVal? "expression").toOption ||
       (row.getObjValAs? Bool "acquired").toOption != some true then
      throw (IO.userError s!"shift site correspondence mismatch at {dn}")
    let oBody ← IO.ofExcept (reqField d "body" "def")
    let mBody ← IO.ofExcept (reqField md "body" "marked def")
    if normalizeAst oBody != normalizeAst mBody then
      throw (IO.userError s!"shift AST mismatch on {dn}")
    let some (decl, binding) := stdByName[stdNm]? | throw (IO.userError s!"missing shift standard {stdNm}")
    let opndTy := (binding.getObjVal? "rule" >>= (·.getObjVal? "fixedDomain") >>= (·.getObjVal? "operand")).toOption
    if opndTy != some (Json.mkObj [("base", Json.mkObj [("name", Json.str kind)])]) then
      throw (IO.userError s!"shift standard operand mismatch on {dn}")
    let defApis := apiAt.filter fun (a : Json) =>
      match a.getObjVal? "key" with | .ok (.arr #[.str k, _]) => k == dn | _ => false
    if defApis != #[Json.mkObj [("key", Json.arr sKey), ("declaration", Json.str decl)]] then
      throw (IO.userError s!"shift apiAt mismatch on {dn}")
    if kind != "Byte" then
      IO.ofExcept (requireClosed es standards defApis true)
      if (ob.getObjValAs? String "coverage").toOption != some "Prepared" ||
         (ob.getObjValAs? Bool "unsupported").toOption == some true then
        throw (IO.userError s!"shift def excluded/unsupported: {dn}")
    let expJson ← IO.ofExcept (buildExpectation ob es stdNameByDecl)
    let evalJson : Json :=
      match excl? with
      | some r => Json.mkObj [("excluded", Json.str r)]
      | none =>
        let outc := Json.mkObj [("failed", Json.str "outsideDomain")]
        Json.mkObj [
          ("outcome", outc),
          ("trace", Json.arr #[Json.mkObj [
            ("key", Json.arr sKey),
            ("operation", Json.mkObj [("standard", Json.str decl)]),
            ("arguments", Json.arr #[concreteVal kind (.inl opnd), mkIntVal amt]),
            ("result", outc)
          ]])
        ]
    expEvalByDef := expEvalByDef.insert dn evalJson
    IO.ofExcept (unwrapUnitReturnTail oBody es)
    let d1 := d |>.setObjVal! "expected" expJson |>.setObjVal! "evaluation" evalJson
    let d2 ← IO.ofExcept (rewriteRootTypeToUnit d1)
    outDefs := outDefs.push d2
  let evalInp := origInp.setObjVal! "modules" (Json.arr #[mods[0]!.setObjVal! "definitions" (Json.arr outDefs)])
  let evalReport ← IO.ofExcept (runEvalCorpusSingle evalInp)
  IO.FS.writeFile (outDir / "shifts-closed.report.json") (evalReport.compress ++ "\n")
  if (evalReport.getObjValAs? String "comparedCount").toOption != some "46" ||
     (evalReport.getObjValAs? String "excludedCount").toOption != some "62" then
    throw (IO.userError s!"shift VM eval counts mismatch: {evalReport.compress}")
  let repInp0 := ((evalReport.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]).getD 0 Json.null
  let repBodies := (repInp0.getObjVal? "bodies" >>= (·.getArr?)).toOption.getD #[]
  let mut repByDef : Std.HashMap String Json := {}
  for rb in repBodies do
    repByDef := repByDef.insert (← IO.ofExcept (reqStr rb "definition" "rb")) rb
  let mSpans := siteMarkerSpans sites
  let mut tasks : Array (IO (String × Json × String × String)) := #[]
  for (dn, stdNm, kind, w, _, _, outside, res?, excl?) in shiftVmSpecs do
    let rb := repByDef[dn]!
    if (rb.getObjValAs? Bool "matched").toOption != some true ||
       (rb.getObjValAs? Bool "comparisonEligible").toOption != some excl?.isNone then
      throw (IO.userError s!"shift VM eval eligibility mismatch on {dn}")
    if excl?.isNone then
      if canonical ((rb.getObjVal? "actual").toOption.getD Json.null) != canonical expEvalByDef[dn]! then
        throw (IO.userError s!"shift VM eval actual mismatch on {dn}")
    let shortName := (dn.drop 1).toString
    let bntPath := outDir / s!"{shortName}.bnt"
    IO.FS.writeFile bntPath (markedText ++ "\nfunction main() -> Unit uses Console.Write\n Console.writeLine(\"VALUE:${" ++ shortName ++ "()}\")\nend function\n")
    let site := siteByDef[dn]!
    let task : IO (String × Json × String × String) := do
      let r ← runSimple {
        cmd := cliExe.toString
        args := #["run", "--diagnostics=json", "--allow-effects=Console.Write", bntPath.toString]
      }
      IO.FS.writeFile (outDir / s!"{shortName}.stdout") r.stdout
      IO.FS.writeFile (outDir / s!"{shortName}.stderr") r.stderr
      let runExtra ← IO.ofExcept (checkShiftCliRun r.exitCode r.stdout r.stderr stdNm outside res? site bntPath mSpans)
      let row := Json.mkObj ([
        ("definition", Json.str dn),
        ("standardName", Json.str stdNm),
        ("kind", Json.str kind),
        ("width", toJson w),
        ("outside", Json.bool outside)
      ] ++ match runExtra with | .obj kvs => kvs.toArray.toList | _ => [])
      return (dn, row, r.stdout, r.stderr)
    tasks := tasks.push task
  let runResults ← runParallel jobs tasks
  let mut runsJson : Array Json := #[]
  let mut savedIO : Std.HashMap String (String × String) := {}
  for (dn, row, outS, errS) in runResults do
    runsJson := runsJson.push row
    savedIO := savedIO.insert dn (outS, errS)
  -- Negative probes
  let mut negatives : Array String := #[]
  for fld in ["value", "reach", "failureCode", "failureFile", "failurePosition", "wrapperPosition"] do
    let dn := if fld == "value" then ".shiftIntegerLeftzero"
      else if fld == "wrapperPosition" then ".shiftInteger64Leftwidth"
      else ".shiftIntegerLeftwidth"
    let (stdNm, _, _, _, _, outside, res?, _) := specMap[dn]!
    let shortName := (dn.drop 1).toString
    let bntPath := outDir / s!"{shortName}.bnt"
    let (stdo, stde) := savedIO[dn]!
    let (ec, outMut, errMut) :=
      if fld == "value" then (0, stdo.replace "VALUE:-1" "VALUE:0", stde)
      else if fld == "reach" then (1, stdo.replace "REACH:" "BROKEN:", stde)
      else
        let lines := (stde.splitOn "\n").map fun l =>
          match parseStrict l with
          | .ok j =>
            if (j.getObjValAs? String "severity").toOption == some "error" then
              if fld == "failureCode" then (j.setObjVal! "code" (Json.str "R0102")).compress
              else if fld == "failureFile" then
                let p := (j.getObjVal? "primary").toOption.getD Json.null
                (j.setObjVal! "primary" (p.setObjVal! "file" (Json.str "stdlib/Integer.bnt"))).compress
              else
                let p := (j.getObjVal? "primary").toOption.getD Json.null
                let st := (p.getObjVal? "start").toOption.getD Json.null
                let off := (st.getObjValAs? Nat "offset").toOption.getD 0
                (j.setObjVal! "primary" (p.setObjVal! "start" (st.setObjVal! "offset" (toJson (off + 1))))).compress
            else l
          | .error _ => l
        (1, stdo, String.intercalate "\n" lines)
    match checkShiftCliRun ec outMut errMut stdNm outside res? siteByDef[dn]! bntPath mSpans with
    | .ok _ => throw (IO.userError s!"shift VM negative probe '{fld}' accepted")
    | .error _ => negatives := negatives.push fld
  match requireClosed entries[".shiftIntegerLeftwidth"]! standards #[] true with
  | .ok _ => throw (IO.userError "shift VM: unidentifiedShift accepted")
  | .error _ => negatives := negatives.push "unidentifiedShift"
  let _ := origOrder
  let summary := Json.mkObj [
    ("kind", Json.str "interval-shift-vm-comparison"),
    ("declarations", toJson (27 : Nat)),
    ("vmRuns", toJson runsJson.size),
    ("compared", toJson (46 : Nat)),
    ("independentOnly", toJson (62 : Nat)),
    ("evaluationExcluded", Json.mkObj [("unknownFailure", toJson (46 : Nat)), ("notClosedOrFuel", toJson (16 : Nat))]),
    ("wrapperDeclarations", toJson (7 : Nat)),
    ("wrapperOutsideRuns", toJson (14 : Nat)),
    ("operations", toJson sites.size),
    ("runs", Json.arr runsJson),
    ("sites", Json.arr sites),
    ("negativeCases", toJson negatives)
  ]
  writePretty (outDir / "shift-vm-summary.json") summary
  return summary

-- ============================================================================
-- Self-test (fast unit checks invoked by `formalSuite test-all`)
-- ============================================================================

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
    ("args", Json.arr #[Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson "REACH:M.add:1")])])])]])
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
  let badInstr := Json.mkObj [("binary", Json.mkObj [("op", toJson "sub"), ("lhs", lit10), ("rhs", lit2)])]
  if normalizeAst origAdd == normalizeAst badInstr then
    throw (IO.userError "[vm-selftest] normalizeAst failed to detect op mutation")
  checks := checks + 1
  let _ ← IO.ofExcept (requireClosed #[origAdd])
  checks := checks + 1
  let unmodeled := Json.mkObj [("funName", Json.mkObj [("name", toJson "Foo.bar")])]
  match requireClosed #[origAdd, unmodeled] with
  | .ok _ => throw (IO.userError "[vm-selftest] requireClosed accepted unmodeled funName")
  | .error _ => checks := checks + 1
  let unregCall := Json.mkObj [("preorder", toJson "5"), ("expression", Json.mkObj [("call", Json.mkObj [])])]
  match requireClosed #[unregCall] #[] #[] with
  | .ok _ => throw (IO.userError "[vm-selftest] requireClosed accepted unregistered call")
  | .error _ => checks := checks + 1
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
  if arithmeticVmSpecs.size != 39 || shiftVmSpecs.size != 108 then
    throw (IO.userError s!"[vm-selftest] spec counts mismatch: arith={arithmeticVmSpecs.size}, shifts={shiftVmSpecs.size}")
  checks := checks + 1
  return checks

/-- Entry point for standalone `formalSuite interval-vm`. -/
def runIntervalVm (formalRoot vmDir cliExe outDir : System.FilePath) (jobs : Nat := 4) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let _ ← exerciseArithmeticVm vmDir cliExe outDir jobs
  let _ ← exerciseRangeVm formalRoot (vmDir / "range") cliExe (outDir / "range") jobs
  let _ ← exerciseShiftVm (vmDir / "shifts") cliExe (outDir / "shifts") jobs
  return 0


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

/-- `interval-vm` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let v ← match cliGetOpt args "--vm-dir" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --vm-dir")
  let c ← match cliGetOpt args "--cli" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --cli")
  let o ← match cliGetOpt args "--output" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --output")
  let j ← cliOptNatStrict args "--jobs" 4
  runIntervalVm roots.formal v c o j

end FormalSuite.Interval.Vm
