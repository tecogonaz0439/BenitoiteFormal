/-
Real-binary proof-exchange driver and strict verifier for `surfaceCheck`, `surfaceCheckAll`,
and `answer_proof_queries` (corresponding to `formal_plan.py:_corpus_body_limits`,
`_check_query_limits`, `_validate_response`, `_proof_cycle`, `_verify_proof_run`,
`_proof_assessment`, `_verify_surface_input`, and `_surface_exchange`).

Executes up to `maxRounds` rounds of query collection, external solver answering, and
certificate rechecking, validates corpus body & constant proof step limits, query comparison
limits, solver response documents & stop boundaries, disposition sets, recomputed assessments,
batch counts from outcomes, and `basis.entry`, and writes `proof-report.json`.
-/
import Lean.Data.Json
import Std.Data.HashSet
import Std.Data.HashMap
import FormalCore.Json.Strict
import FormalCore.Crypto.Sha256
import FormalCore.Repo.Roots
import FormalCore.Sys.Process
import FormalSuite.Exchange.P1Scope
import FormalSuite.Exchange.Expectations
import FormalSuite.Proof.SurfaceAll

namespace FormalSuite.Proof.SurfaceExchange
open Lean
open FormalCore.Json.Strict
open FormalCore.Crypto.Sha256
open FormalCore.Repo.Roots
open FormalCore.Sys.Process
open FormalSuite.Exchange.P1Scope
open FormalSuite.Exchange.Expectations
open FormalSuite.Proof.SurfaceAll

def originalEntryJson : Json :=
  Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]

def u32Max : Nat := 4294967295

structure ExchangeConfig where
  proofSteps : Nat := 100000
  proofMultiplier : Nat := 10
  maxRounds : Nat := 2
  perCallTimeoutSec : Nat := 60
  independent : Bool := false
  deriving BEq, Repr

structure BinPaths where
  formalRoot : System.FilePath
  surfaceCheck : System.FilePath
  surfaceCheckAll : System.FilePath
  solver : System.FilePath
  deriving Repr

/-- Compute a relative artifact reference `{path, bytes, sha256}` relative to `baseDir`. -/
def makeArtifactRef (baseDir filePath : System.FilePath) : IO Json := do
  let (sz, sha) ← hashFile filePath
  let baseStr := baseDir.toString
  let fileStr := filePath.toString
  let rel :=
    if fileStr.startsWith (baseStr ++ "/") then
      (fileStr.drop (baseStr.length + 1)).toString
    else
      filePath.fileName.getD fileStr
  return Json.mkObj [
    ("path", Json.str rel),
    ("bytes", toJson sz),
    ("sha256", Json.str sha)
  ]

private def runCmdChecked (exe : System.FilePath) (args : Array String) (logPath : System.FilePath)
    (timeoutSec : Nat := 60) : IO (Nat × String × String) := do
  let res ← runManaged {
    cmd := exe.toString
    args := args
    timeoutSec := some timeoutSec
  }
  if let some p := logPath.parent then IO.FS.createDirAll p
  IO.FS.writeFile logPath (res.stdout ++ res.stderr)
  if res.timedOut then
    throw (IO.userError s!"{exe} timed out after {timeoutSec}s (see {logPath})")
  return (res.exitCode, res.stdout, res.stderr)

/-! ## 1. Constant occurrence path limits and corpus body limits -/

private def constantDirectTags : List String :=
  ["funName", "funDicts", "methName", "primName", "externalName", "opName", "opDicts"]

private def constantValueTags : List String :=
  ["local", "literal", "negFloat", "negDecimal", "negInteger8", "negInteger16",
   "negInteger32", "negFloat32", "unit", "nullCon"]

private def constantInnerTags : List String :=
  ["paren", "neg", "not", "resume", "returnE", "tryResult", "tryOption",
   "tryResultReturn", "tryOptionReturn", "tryResultDie", "tryOptionDie"]

private def constantExprTag (node : Json) : Except String String := do
  match node with
  | .str s => return s
  | .obj kvs =>
    if kvs.size != 1 then throw "invalid tagged surface node"
    match kvs.toList with
    | (k, _) :: _ => return k
    | [] => throw "invalid tagged surface node"
  | _ => throw "invalid tagged surface node"

private partial def constantUnparen (node : Json) : Except String Json := do
  let tag ← constantExprTag node
  if tag == "paren" then
    let inner ← (node.getObjVal? "paren") >>= (·.getObjVal? "inner")
    constantUnparen inner
  else
    return node

private def constantEvaluatedArgument (node : Json) : Except String Bool := do
  let u ← constantUnparen node
  let tag ← constantExprTag u
  if tag == "list" then
    let elems ← match (← u.getObjVal? "list").getObjVal? "elems" with
      | .ok (.arr xs) => pure xs
      | _ => throw "list node missing elems"
    for ch in elems do
      let cu ← constantUnparen ch
      if !(constantValueTags.contains (← constantExprTag cu)) then
        return true
    return false
  else
    return !(constantValueTags.contains tag)

private def isPositionalArg (arg : Json) (index : Nat) : Bool :=
  match arg.getObjVal? "expr" with
  | .ok (.obj ekvs) =>
    match ekvs.get? "label", ekvs.get? "position" with
    | some .null, some (.num n) => n == (index : JsonNumber)
    | _, _ => false
  | _ => false

private def constantChildren (kind : String) (node : Json) : Except String (Array (Array Nat × String × Json)) := do
  if kind != "expr" && kind != "block" then
    let items ← match node with | .arr xs => pure xs | _ => throw s!"expected array for {kind}"
    let mut out : Array (Array Nat × String × Json) := #[]
    let mut suffix : Array Nat := #[]
    for item in items do
      let mut tail : Nat := 1
      if kind == "evaluated" then
        if !(← constantEvaluatedArgument item) then continue
      if kind == "all" || kind == "evaluated" then
        out := out.push (suffix.push 0, "expr", item)
      else if kind == "holes" then
        match item.getObjVal? "expr" with
        | .ok e =>
          let inner ← e.getObjVal? "inner"
          out := out.push (suffix.push 0, "expr", inner)
        | .error _ => tail := 0
      else if kind == "arms" then
        let arm ← item.getObjVal? "mk"
        let guard ← arm.getObjVal? "guard"
        let body ← arm.getObjVal? "body"
        if guard == Json.null then
          out := out.push (suffix.push 0, "block", body)
        else
          out := out.push (suffix.push 0, "expr", guard)
          out := out.push (suffix.push 1, "block", body)
          tail := 2
      else if kind == "clauses" then
        let body ← item.getObjVal? "body"
        out := out.push (suffix.push 0, "block", body)
      suffix := suffix.push tail
    return out
  if let .str _ := node then return #[]
  let tag ← constantExprTag node
  let row ← node.getObjVal? tag
  let mut out : Array (Array Nat × String × Json) := #[]
  if kind == "block" then
    if tag == "builderBind" then
      out := out.push (#[0], "block", ← row.getObjVal? "rest")
    else
      out := out.push (#[0], "expr", ← row.getObjVal? "expr")
      if let .ok rest := row.getObjVal? "rest" then
        out := out.push (#[1], "block", rest)
  else if constantInnerTags.contains tag then
    out := out.push (#[0], "expr", ← row.getObjVal? "inner")
    if let .ok msg := row.getObjVal? "message" then
      if msg != Json.null then out := out.push (#[1], "expr", msg)
  else if tag == "block" || tag == "lazyE" || tag == "lam" then
    out := out.push (#[0], "block", ← row.getObjVal? "body")
  else if ["builderOp", "conCall", "record", "list", "interpolation"].contains tag then
    let fld := if tag == "list" then "elems" else if tag == "interpolation" then "es" else "args"
    out := out.push (#[0], "all", ← row.getObjVal? fld)
  else if tag == "recordUpdate" then
    out := out.push (#[0], "expr", ← row.getObjVal? "base")
    out := out.push (#[1], "all", ← row.getObjVal? "args")
  else if tag == "call" || tag == "partialCall" then
    let callee ← row.getObjVal? "callee"
    let args ← row.getObjVal? "args"
    let ctag ← constantExprTag callee
    let namesEmpty := match row.getObjVal? "names" with | .ok (.arr xs) => xs.isEmpty | _ => false
    let argsArr := match args with | .arr xs => xs | _ => #[]
    let allPos := (List.range argsArr.size).all (fun i => isPositionalArg argsArr[i]! i)
    if tag == "partialCall" && ctag == "primName" && namesEmpty &&
        argsArr.size >= 1 && argsArr.size <= 2 && allPos then
      if argsArr.size == 2 then
        let inner ← (argsArr[1]!.getObjVal? "expr") >>= (·.getObjVal? "inner")
        out := out.push (#[0], "expr", inner)
    else if constantDirectTags.contains ctag then
      out := out.push (#[0], if tag == "call" then "evaluated" else "holes", args)
    else
      out := out.push (#[0], "expr", callee)
      out := out.push (#[1], if tag == "call" then "all" else "holes", args)
  else if tag == "pipe" then
    out := out.push (#[0], "expr", ← row.getObjVal? "lhs")
    let rhs ← row.getObjVal? "rhs"
    let right ← constantExprTag rhs
    if right == "conCall" then
      out := out.push (#[1], "all", ← (← rhs.getObjVal? right).getObjVal? "args")
    else if right == "call" then
      let callObj ← rhs.getObjVal? right
      let callee ← callObj.getObjVal? "callee"
      if constantDirectTags.contains (← constantExprTag callee) then
        out := out.push (#[1], "all", ← callObj.getObjVal? "args")
      else
        out := out.push (#[1], "expr", callee)
        out := out.push (#[2], "all", ← callObj.getObjVal? "args")
    else
      out := out.push (#[1], "expr", rhs)
  else if tag == "partialCon" then
    out := out.push (#[0], "holes", ← row.getObjVal? "args")
  else if tag == "binary" || tag == "and" || tag == "or" then
    out := out.push (#[0], "expr", ← row.getObjVal? "lhs")
    out := out.push (#[1], "expr", ← row.getObjVal? "rhs")
  else if tag == "listSpread" then
    out := out.push (#[0], "all", ← row.getObjVal? "before")
    out := out.push (#[1], "expr", ← row.getObjVal? "spread")
    out := out.push (#[2], "all", ← row.getObjVal? "after")
  else if tag == "ite" || tag == "elseIf" || tag == "ifOnly" then
    out := out.push (#[0], "expr", ← row.getObjVal? "cond")
    out := out.push (#[1], "block", ← row.getObjVal? "yes")
    if tag != "ifOnly" then
      out := out.push (#[2], if tag == "ite" then "block" else "expr", ← row.getObjVal? "no")
  else if tag == "withE" then
    out := out.push (#[0], "expr", ← row.getObjVal? "bound")
    out := out.push (#[1], "block", ← row.getObjVal? "body")
  else if tag == "matchE" then
    out := out.push (#[0], "expr", ← row.getObjVal? "scrutinee")
    out := out.push (#[1], "arms", ← row.getObjVal? "arms")
  else if tag == "handleE" || tag == "handleFail" then
    out := out.push (#[0], "block", ← row.getObjVal? "body")
    if tag == "handleE" then
      out := out.push (#[1], "clauses", ← row.getObjVal? "clauses")
    else
      out := out.push (#[1], "block", ← row.getObjVal? "clause")
  return out

private def readConstants (item : Json) (independent : Bool) :
    Except String (Std.HashMap String (Option Nat × Json)) := do
  let arr ← match item.getObjVal? "constants" with
    | .ok (.arr xs) => pure xs
    | _ => throw "expected constants array"
  let mut out : Std.HashMap String (Option Nat × Json) := {}
  for row in arr do
    exactFields row ["package", "name", "ty", "body", "effectiveProofSteps"] "constant"
    let nm ← reqStr row "name" "constant"
    if nm.isEmpty || out.contains nm then
      throw "invalid or duplicate constant name"
    let pkg ← reqStr row "package" "constant"
    if pkg.isEmpty then throw "invalid constant package"
    let stepsJ ← reqField row "effectiveProofSteps" "constant"
    let steps? : Option Nat ← match stepsJ with
      | .null =>
        if !independent then throw "invalid constant effectiveProofSteps"
        pure none
      | _ =>
        let v ← stepsJ.getNat?
        if v == 0 || v > u64Max then throw "invalid constant effectiveProofSteps"
        pure (some v)
    let body ← reqField row "body" "constant"
    out := out.insert nm (steps?, body)
  return out

private def pathKey (p : Array Nat) : String :=
  String.intercalate "," (p.toList.map toString)

private partial def collectConstantOccurrences (constants : Std.HashMap String (Option Nat × Json))
    (bodies : Array (Array Nat × Json)) : Except String (Std.HashMap String (Option Nat)) := do
  if constants.isEmpty then return {}
  let mut result : Std.HashMap String (Option Nat) := {}
  let mut active : Std.HashSet String := {}
  let mut stack : Array (Array Nat × String × Json) := #[]
  for (path, surf) in bodies do
    let body ← surf.getObjVal? "body"
    stack := stack.push (path, "block", body)
  while !stack.isEmpty do
    let (path, kind, node) := stack.back!
    stack := stack.pop
    if kind == "end-constant" then
      let nm ← node.getStr?
      active := active.erase nm
      continue
    let children ← constantChildren kind node
    for (suffix, ck, ch) in children do
      stack := stack.push (path ++ suffix, ck, ch)
    if kind == "expr" then
      let tag ← constantExprTag node
      if tag == "constName" then
        let nm ← (← node.getObjVal? "constName").getObjValAs? String "name"
        match constants[nm]? with
        | none => throw s!"unknown or cyclic constant {nm}"
        | some (steps?, body) =>
          if active.contains nm then throw s!"unknown or cyclic constant {nm}"
          active := active.insert nm
          result := result.insert (pathKey path) steps?
          stack := stack.push (path, "end-constant", Json.str nm)
          stack := stack.push (path.push 0, "expr", body)
  return result

private def constantLimitAt (index : Std.HashMap String (Option Nat)) (path : Array Nat) (root : Nat) :
    Option Nat := Id.run do
  let mut selected : Option Nat := none
  for i in [root:path.size] do
    if path[i]! != 0 then continue
    let pref := path.extract 0 i
    let k1 := pathKey pref
    let found? :=
      match index[k1]? with
      | some v => v
      | none =>
        let tail := pref.extract root pref.size
        if tail.contains 26 then
          let pref2 := pref.extract 0 root ++ tail.map (fun s => if s == 26 then 1 else s)
          (index[pathKey pref2]?).join
        else none
    if let some s := found? then
      selected := some s
  return selected

structure BodyLimits where
  functions : Array (Option Nat) := #[]
  implCount : Nat := 0
  methods : Std.HashMap (Nat × Nat) (Option Nat) := {}
  constants : Std.HashMap String (Option Nat) := {}
  deriving Inhabited

/-- Verify `effectiveProofSteps` invariants and extract full `BodyLimits` (`_corpus_body_limits`). -/
def extractCorpusBodyLimits (formalRoot : Option System.FilePath) (item : Json)
    (independent : Bool) (stdlibItem? : Option Json := none) : IO BodyLimits := do
  let constants ← IO.ofExcept (readConstants item independent)
  let defs ← match item.getObjVal? "definitions" with
    | .ok (.arr ds) => pure ds
    | _ => throw (IO.userError "corpus item missing 'definitions'")
  let impls ← match item.getObjVal? "impls" with
    | .ok (.arr xs) => pure xs
    | _ => pure #[]
  let mut owners : Std.HashMap String Nat := {}
  for i in [:impls.size] do
    let nm ← IO.ofExcept (impls[i]!.getObjValAs? String "name")
    owners := owners.insert nm i
  let mut methodAliases : Std.HashMap String String := {}
  let mut methodOrder : Array String := #[]
  if let some stdlib := stdlibItem? then
    let mut classes : Array Json := match item.getObjVal? "classes" with | .ok (.arr xs) => xs | _ => #[]
    let refs : Array Json := match stdlib.getObjVal? "standardRefs" with | .ok (.arr xs) => xs | _ => #[]
    let mut referenced : Std.HashSet String := {}
    for r in refs do
      let k := (r.getObjValAs? String "kind").toOption.getD ""
      if let .ok (.arr ks) := r.getObjVal? "keys" then
        if ks.size >= 2 then
          let k0 ← IO.ofExcept ks[0]!.getStr?
          let k1 ← IO.ofExcept ks[1]!.getStr?
          if k == "class" then referenced := referenced.insert k1
          else if k == "method" then methodAliases := methodAliases.insert k0 k1
    let stdImpls : Array Json := match stdlib.getObjVal? "impls" with | .ok (.arr xs) => xs | _ => #[]
    if !referenced.isEmpty || !stdImpls.isEmpty then
      let some fRoot := formalRoot
        | throw (IO.userError "formalRoot required to resolve standard catalog classes/impls")
      let catDoc ← readFileStrict (fRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json")
      if let .ok (.arr catClasses) := catDoc.getObjVal? "classes" then
        for c in catClasses do
          let cn := (c.getObjValAs? String "name").toOption.getD ""
          if referenced.contains cn then classes := classes.push c
      let mut catImpls : Std.HashMap String Json := {}
      if let .ok (.arr cis) := catDoc.getObjVal? "implementations" then
        for ci in cis do
          let ck ← IO.ofExcept (ci.getObjValAs? String "key")
          catImpls := catImpls.insert ck ci
      for si in stdImpls do
        let binding ← IO.ofExcept (si.getObjVal? "bodyKeys")
        let implKey ← IO.ofExcept (binding.getObjValAs? String "implementation")
        let some ci := catImpls[implKey]?
          | throw (IO.userError s!"unknown standard implementation '{implKey}'")
        let catMeths ← match ci.getObjVal? "methods" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "catalog impl missing methods")
        let bindMeths ← match binding.getObjVal? "methods" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "bodyKeys missing methods")
        if bindMeths.size != catMeths.size then
          throw (IO.userError "standard method count differs")
        for j in [:bindMeths.size] do
          let bm := bindMeths[j]!
          let cm := catMeths[j]!
          match bm, cm with
          | .arr bPair, .arr cPair =>
            if bPair.size >= 1 && cPair.size >= 1 then
              let src ← IO.ofExcept bPair[0]!.getStr?
              let nm ← IO.ofExcept cPair[0]!.getStr?
              methodAliases := methodAliases.insert src nm
          | _, _ => pure ()
    let mut seenMeth : Std.HashSet String := {}
    for c in classes do
      if let .ok (.arr ms) := c.getObjVal? "methods" then
        for m in ms do
          let mn ← IO.ofExcept (m.getObjValAs? String "name")
          if !seenMeth.contains mn then
            seenMeth := seenMeth.insert mn
            methodOrder := methodOrder.push mn

  let mut functions : Array (Option Nat) := #[]
  let mut methods : Std.HashMap (Nat × Nat) (Option Nat) := {}
  let mut bodies : Array (Array Nat × Json) := #[]
  for d in defs do
    let scope ← IO.ofExcept (d.getObjVal? "scope")
    match scope with
    | .obj kvs =>
      if kvs.size != 1 || !(kvs.contains "inScope" || kvs.contains "accessor" || kvs.contains "outOfScope") then
        throw (IO.userError "invalid generated definition scope")
      if kvs.contains "inScope" then
        let inSc ← IO.ofExcept (scope.getObjVal? "inScope")
        let surf ← IO.ofExcept (inSc.getObjVal? "surface")
        let sel ← IO.ofExcept (surf.getObjVal? "effectiveProofSteps")
        let hdr ← IO.ofExcept (surf.getObjVal? "header")
        let expl ← IO.ofExcept (hdr.getObjVal? "proofSteps")
        let owner := (surf.getObjVal? "implementation").toOption.getD Json.null
        let meth := (surf.getObjVal? "method").toOption.getD Json.null
        if owner != Json.null && meth == Json.null then
          if sel != Json.null || expl != Json.null then
            throw (IO.userError "superclass unit has a proof step limit")
        else
          if owner == Json.null && meth != Json.null then
            throw (IO.userError "method body lacks implementation")
          let selOpt : Option Nat ← match sel with
            | .null =>
              if !independent then
                throw (IO.userError "generated body requires positive effectiveProofSteps")
              pure none
            | .num _ =>
              let v ← IO.ofExcept sel.getNat?
              if v == 0 || v > u64Max then
                throw (IO.userError "generated body requires positive effectiveProofSteps")
              match expl with
              | .null => pure ()
              | _ =>
                let ev ← IO.ofExcept expl.getNat?
                if ev != v then
                  throw (IO.userError "header.proofSteps differs from effectiveProofSteps")
              pure (some v)
            | _ => throw (IO.userError "invalid effectiveProofSteps type")
          if owner == Json.null then
            bodies := bodies.push (#[0, functions.size, 1], surf)
            functions := functions.push selOpt
          else if stdlibItem?.isSome then
            let ownerStr ← IO.ofExcept owner.getStr?
            let methStr0 ← IO.ofExcept meth.getStr?
            let methStr := methodAliases.getD methStr0 methStr0
            let some ownerIdx := owners[ownerStr]?
              | throw (IO.userError s!"invalid method body path: unknown owner '{ownerStr}'")
            let some methIdx := methodOrder.idxOf? methStr
              | throw (IO.userError s!"invalid method body path: unknown method '{methStr}'")
            let pos := (ownerIdx, methIdx)
            if methods.contains pos then
              throw (IO.userError "duplicate method body path")
            methods := methods.insert pos selOpt
            bodies := bodies.push (#[1, ownerIdx, 1, methIdx], surf)
    | _ => throw (IO.userError "definition scope must be JSON object")
  let constOccs ← if stdlibItem?.isSome then IO.ofExcept (collectConstantOccurrences constants bodies) else pure {}
  return { functions := functions, implCount := impls.size, methods := methods, constants := constOccs }

/-- Backwards-compatible wrapper for checking corpus body limits without stdlib sidecar. -/
def checkCorpusBodyLimits (item : Json) (independent : Bool) : IO Unit := do
  let _ ← extractCorpusBodyLimits none item independent none

/-- Exact Lean port of `formal_plan.py:_check_query_limits`. -/
def checkQueryLimitsStrict (rows : Array Json) (multiplier : Nat) (bodyLimits : BodyLimits)
    (inherited : Nat) : Except String Unit := do
  for row in rows do
    let pathArr ← reqArr row "path" "queryRow"
    let path ← pathArr.mapM fun x => do
      let v ← x.getNat?
      if v > u32Max then throw s!"invalid proof body path element: {v}"
      return v
    let validShape :=
      ((path.size >= 4 && path[0]! == 0) || (path.size >= 5 && path[0]! == 1)) && path[2]! == 1
    if !validShape then
      throw s!"invalid proof body path: {path.toList}"
    let prod ← reqNat row "productionLimit" "queryRow"
    let cmp ← reqNat row "comparisonLimit" "queryRow"
    if prod == 0 || prod > u64Max || cmp > u64Max then
      throw s!"invalid query step limit: prod={prod}, cmp={cmp}"
    let rootSel? : Option (Nat × Option Nat) :=
      if path[0]! == 0 && path[1]! < bodyLimits.functions.size then
        some (3, bodyLimits.functions[path[1]!]!)
      else if path[0]! == 1 then
        match bodyLimits.methods[(path[1]!, path[3]!)]? with
        | some s => some (4, s)
        | none => none
      else none
    if let some (root, selected) := rootSel? then
      let expected :=
        match constantLimitAt bodyLimits.constants path root with
        | some c => c
        | none => selected.getD inherited
      if prod != expected then
        throw s!"query production limit differs from the limit at the proof path: expected {expected}, got {prod}"
    let standard : Bool := decide (path[1]! >= (if path[0]! == 0 then bodyLimits.functions.size else bodyLimits.implCount))
    let fixed := standard && prod == 40960 && cmp == 40960
    let ordinary := cmp == min (prod * multiplier) u64Max
    if !(fixed || (ordinary && (path[0]! == 1 || !standard))) then
      throw s!"query comparison limit differs: prod={prod}, cmp={cmp}, mult={multiplier}, standard={standard}"

/-! ## 2. Proof identities, assessment, dispositions, and batch count verification -/

def queryIdentityKey (row : Json) : Except String String := do
  let p ← reqArr row "path" "queryRow"
  let i ← reqNat row "index" "queryRow"
  let c ← reqField row "candidate" "queryRow"
  return canonical (Json.arr #[.arr p, toJson i, c])

def queryContextKey (row : Json) : Except String String := do
  let pr ← reqField row "premises" "queryRow"
  let g ← reqField row "goal" "queryRow"
  let s ← reqField row "sorts" "queryRow"
  let pl ← reqField row "productionLimit" "queryRow"
  let cl ← reqField row "comparisonLimit" "queryRow"
  return canonical (Json.mkObj [
    ("premises", pr), ("goal", g), ("sorts", s),
    ("productionLimit", pl), ("comparisonLimit", cl)
  ])

def queryPairKey (row : Json) : Except String String := do
  return (← queryIdentityKey row) ++ "\x00" ++ (← queryContextKey row)

def queryObligationKey (row : Json) : Except String String := do
  let p ← reqArr row "path" "queryRow"
  let i ← reqNat row "index" "queryRow"
  return canonical (Json.arr #[.arr p, toJson i])

structure AnsweredOutcome where
  pairKey : String
  status : String -- "proved" | "unproved" | "unsupported" | "stopped" | "comparisonStepsExhausted"
  usedOperations : Option Nat
  productionLimit : Nat
  deriving BEq, Repr

/-- Exact Lean port of `formal_plan.py:_proof_assessment`. -/
def computeProofAssessment (history : Array Json) (answered : Array AnsweredOutcome)
    (exchange : Json) (reason : Option String) (p1 : Bool) : Except String Json := do
  let responses : Array Json := match exchange.getObjVal? "responses" with | .ok (.arr xs) => xs | _ => #[]
  let mut needed : Std.HashSet String := {}
  let mut variants : Std.HashMap String (Std.HashMap String (Std.HashSet String)) := {}
  let addQuery (curNeeded : Std.HashSet String)
      (curVariants : Std.HashMap String (Std.HashMap String (Std.HashSet String)))
      (q : Json) : Except String (Std.HashSet String × Std.HashMap String (Std.HashMap String (Std.HashSet String))) := do
    let pk ← queryPairKey q
    let ok ← queryObligationKey q
    let ck := canonical (← reqField q "candidate" "queryRow")
    let ctx ← queryContextKey q
    let n := curNeeded.insert pk
    let mut cMap := curVariants.getD ok {}
    let ctxSet := (cMap.getD ck {}).insert ctx
    cMap := cMap.insert ck ctxSet
    return (n, curVariants.insert ok cMap)
  for q in history do
    let (n, v) ← addQuery needed variants q
    needed := n; variants := v
  for r in responses do
    if (r.getObjValAs? Nat "round").toOption == some 0 then
      let q ← reqField r "query" "response"
      let (n, v) ← addQuery needed variants q
      needed := n; variants := v

  let rowIdentities (rows : Array Json) : Except String (Std.HashSet String) := do
    let mut s : Std.HashSet String := {}
    for r in rows do
      let q ← reqField r "query" "disposition"
      s := s.insert (← queryPairKey q)
    return s

  let mut usedSet : Std.HashSet String := {}
  let mut unusedSet : Std.HashSet String := {}
  let mut undetSet : Std.HashSet String := {}
  for r in responses do
    let st := (r.getObjValAs? String "status").toOption.getD ""
    let q ← reqField r "query" "response"
    let pk ← queryPairKey q
    if st == "used" then usedSet := usedSet.insert pk
    else if st == "unused" then unusedSet := unusedSet.insert pk
    else if st == "undetermined" then undetSet := undetSet.insert pk

  let rejRows := match exchange.getObjVal? "rejectedCertificates" with | .ok (.arr xs) => xs | _ => #[]
  let aboveRows := match exchange.getObjVal? "aboveProductionLimit" with | .ok (.arr xs) => xs | _ => #[]
  let excRows := match exchange.getObjVal? "comparisonLimitExceeded" with | .ok (.arr xs) => xs | _ => #[]
  let rejSet ← rowIdentities rejRows
  let mut aboveSet ← rowIdentities aboveRows
  let mut excSet ← rowIdentities excRows

  let mut provedSet : Std.HashSet String := {}
  for k in usedSet.toArray do provedSet := provedSet.insert k
  for k in unusedSet.toArray do provedSet := provedSet.insert k
  for k in undetSet.toArray do provedSet := provedSet.insert k
  for a in answered do
    if a.status == "proved" then provedSet := provedSet.insert a.pairKey
    if let some u := a.usedOperations then
      if u > a.productionLimit then aboveSet := aboveSet.insert a.pairKey
    if a.status == "comparisonStepsExhausted" then excSet := excSet.insert a.pairKey

  let obsRows := match exchange.getObjVal? "observations" with | .ok (.arr xs) => xs | _ => #[]
  let mut unresolvedSet : Std.HashSet String := {}
  for obs in obsRows do
    if let .ok q := obs.getObjVal? "query" then
      if (obs.getObjValAs? String "status").toOption == some "required" &&
         (obs.getObjValAs? String "obligation").toOption == some "required" then
        unresolvedSet := unresolvedSet.insert (← queryPairKey q)

  let mut candKeyVars : Nat := 0
  for (_, cMap) in variants.toArray do
    if cMap.size > 1 then
      let mut allCtxs : Std.HashSet String := {}
      for (_, cs) in cMap.toArray do
        for c in cs.toArray do allCtxs := allCtxs.insert c
      if allCtxs.size > 1 then candKeyVars := candKeyVars + 1

  return Json.mkObj [
    ("status", Json.str (if reason.isNone then "complete" else "failed")),
    ("needed", toJson needed.size),
    ("proved", toJson provedSet.size),
    ("used", toJson usedSet.size),
    ("unused", toJson unusedSet.size),
    ("undetermined", toJson undetSet.size),
    ("unresolved", toJson (if reason.isSome then unresolvedSet.size else 0)),
    ("rejectedCertificates", toJson rejSet.size),
    ("candidateKeyVariants", toJson candKeyVars),
    ("aboveProductionLimit", toJson aboveSet.size),
    ("comparisonLimitExceeded", toJson excSet.size),
    ("reason", match reason with | some r => Json.str r | none => Json.null),
    ("p1Candidate", Json.bool (p1 && reason.isSome))
  ]

/--
Validate comparison-limit stop legality for a single round's responses against the issuance
report's observations and unique selected candidate.
Returns the set of exhausted `(round, pairKey)` sources.
-/
def verifyRoundComparisonStops (roundNum : Nat) (issuedExchange queryDoc : Json)
    (outcomes : Array AnsweredOutcome) (selectedCand? : Option String) :
    Except String (Std.HashSet (Nat × String)) := do
  let obsArr ← match issuedExchange.getObjVal? "observations" with
    | .ok (.arr xs) => pure xs
    | _ => throw "issuance report missing observations"
  let mut obligations : Std.HashMap String (Std.HashSet String) := {}
  for obs in obsArr do
    if let .ok q := obs.getObjVal? "query" then
      let qk := canonical q
      let ob := (obs.getObjValAs? String "obligation").toOption.getD ""
      obligations := obligations.insert qk ((obligations.getD qk {}).insert ob)
  let qRows ← reqArr queryDoc "queryRows" "queryDoc"
  let mut qByPair : Std.HashMap String Json := {}
  for qr in qRows do
    let pk ← queryPairKey qr
    qByPair := qByPair.insert pk qr
  let mut exhausted : Std.HashSet (Nat × String) := {}
  for a in outcomes do
    let some qr := qByPair[a.pairKey]?
      | throw s!"response pair key not found in issued queries"
    let cmpLim ← reqNat qr "comparisonLimit" "queryRow"
    let over := match a.usedOperations with | some u => u > cmpLim | none => false
    if over || a.status == "comparisonStepsExhausted" then
      let roles := obligations.getD (canonical qr) {}
      let optional := !roles.isEmpty && roles.toArray.all (fun r => optionalObligations.contains r)
      let candCanon := canonical (← reqField qr "candidate" "queryRow")
      let other := match selectedCand? with | some sc => candCanon != sc | none => false
      if !(a.status == "comparisonStepsExhausted" && (optional || other)) then
        throw "exhausted comparison limit on required selected candidate"
      exhausted := exhausted.insert (roundNum, a.pairKey)
  return exhausted

/--
Exact Lean port of `formal_plan.py:_verify_proof_run` disposition and assessment verification.
Verifies final `responses`, `rejectedCertificates`, `aboveProductionLimit`,
`comparisonLimitExceeded` against recorded `sources` and `exhausted`, checks assessment,
and returns the proved answers eligible for round-0 reuse in batch mode.
-/
def verifyProofDispositions (exchange : Json) (history : Array Json)
    (answered : Array AnsweredOutcome)
    (sources : Std.HashMap (Nat × String) (String × Option Nat))
    (exhausted : Std.HashSet (Nat × String))
    (isOriginal : Bool) (expectedAssessment? : Option Json := none) :
    Except String (Json × Std.HashMap (Nat × String) (String × Option Nat)) := do
  let stage ← reqStr exchange "stage" "proofExchange"
  if stage != "collected" && stage != "rechecked" then
    throw s!"unfinished proof exchange stage: {stage}"
  if (exchange.getObjVal? "reason").toOption != some Json.null then
    throw "unfinished proof exchange: non-null reason"
  if let .ok nr := exchange.getObjVal? "nextRound" then
    if nr != Json.null then throw "unfinished proof exchange: non-null nextRound"
  let dispFields := ["responses", "rejectedCertificates", "aboveProductionLimit", "comparisonLimitExceeded"]
  if stage == "rechecked" then
    for f in dispFields do
      if !(exchange.getObjVal? f).isOk then
        throw s!"missing proof recheck outcomes field: {f}"

  let parseDispSource (row : Json) : Except String (Nat × String) := do
    let q ← reqField row "query" "disposition"
    let qId ← queryIdentityKey q
    let rId ← queryIdentityKey row
    if rId != qId then throw "proof disposition key differs"
    let pk ← queryPairKey q
    let rd ← reqNat row "round" "disposition"
    let used? : Option Nat ← match ← reqField row "usedOperations" "disposition" with
      | .null => pure none
      | v => pure (some (← v.getNat?))
    let src := (rd, pk)
    match sources[src]? with
    | none => throw s!"proof disposition has no recorded answer (round={rd})"
    | some (_, recUsed) =>
      if recUsed != used? then
        throw "proof disposition usedOperations differs from recorded answer"
    return src

  for field in dispFields do
    let rows : Array Json := match exchange.getObjVal? field with | .ok (.arr xs) => xs | _ => #[]
    let mut disps : Std.HashMap (Nat × String) Json := {}
    for row in rows do
      let src ← parseDispSource row
      if disps.contains src then throw s!"duplicate disposition in {field}"
      disps := disps.insert src row
    if field == "responses" then
      let mut gotPos : Std.HashSet (Nat × String) := {}
      for (src, _) in disps.toArray do
        if src.1 > 0 then gotPos := gotPos.insert src
      let mut expPos : Std.HashSet (Nat × String) := {}
      for (src, _) in sources.toArray do
        if src.1 > 0 then expPos := expPos.insert src
      if gotPos.size != expPos.size || gotPos.toArray.any (fun s => !expPos.contains s) then
        throw "proof response history differs"
    for (src, row) in disps.toArray do
      let used? : Option Nat := match row.getObjVal? "usedOperations" with
        | .ok .null => none
        | .ok v => v.getNat?.toOption
        | .error _ => none
      if field == "responses" then
        let supplied := (sources[src]!).1
        let st ← reqStr row "status" "response disposition"
        if st == "rejectedCertificate" then throw "rejected certificate"
        if st == "used" || st == "unused" || st == "undetermined" then
          if supplied != "proved" then throw "invalid disposition of an unproved answer"
        else
          let expected := if supplied == "comparisonStepsExhausted" then "stopped" else supplied
          if st != expected then
            throw s!"proof response status differs: expected {expected}, got {st}"
      else if field == "aboveProductionLimit" then
        let q ← reqField row "query" "aboveProductionLimit"
        let pl ← reqNat q "productionLimit" "aboveProductionLimit"
        match used? with
        | some u => if !(u > pl) then throw "response did not exceed the production limit"
        | none => throw "response did not exceed the production limit"
      else if field == "comparisonLimitExceeded" then
        let st ← reqStr row "status" "comparisonLimitExceeded"
        let rsn ← reqStr row "reason" "comparisonLimitExceeded"
        if st != "stopped" || !comparisonStopReasons.contains rsn then
          throw "invalid comparison stop disposition"
      else
        let rsn ← reqStr row "reason" field
        if rsn.isEmpty then throw s!"missing {field} reason"
    if field == "comparisonLimitExceeded" then
      if disps.size != exhausted.size || disps.toArray.any (fun (s, _) => !exhausted.contains s) then
        throw "comparison limit dispositions differ"

  let assessment ← computeProofAssessment history answered exchange none isOriginal
  if let some expAss := expectedAssessment? then
    if canonical expAss != canonical assessment then
      throw "proof assessment differs from the raw exchange"
  if (assessment.getObjValAs? Nat "rejectedCertificates").toOption != some 0 then
    throw "rejected certificate"
  let mut reusable : Std.HashMap (Nat × String) (String × Option Nat) := {}
  for ((rd, pk), ans) in sources.toArray do
    if rd > 0 && ans.1 == "proved" then
      reusable := reusable.insert (0, pk) ans
  return (assessment, reusable)

/--
Recompute batch `counts` from `batchReport["outcomes"]` and verify `standardBody` invariants
(`formal_plan.py:_verify_surface_input`, lines 4750-4762).
-/
def verifyBatchCountsFromOutcomes (batchRep : Json) : Except String Json := do
  let outcomes ← reqArr batchRep "outcomes" "batchReport"
  let mut matched := 0; let mut mismatched := 0; let mut outOfScope := 0
  let mut lazyRestriction := 0; let mut tailMatchNormalized := 0; let mut preparationFailure := 0
  for row in outcomes do
    let cat ← reqStr row "category" "outcome"
    let isKnown := ["matched", "mismatched", "outOfScope", "lazyRestriction",
                    "tailMatchNormalized", "preparationFailure", "unconverted"].contains cat
    if !isKnown then throw s!"unknown batch category: {cat}"
    let prims ← reqField row "unconvertiblePrims" "outcome"
    let chk ← reqField row "check" "outcome"
    validateBatchField (Json.mkObj [
      ("category", Json.str cat),
      ("unconvertiblePrims", prims),
      ("check", chk)
    ])
    let isStd := (row.getObjValAs? Bool "standardBody").toOption == some true
    if isStd then
      let chkSt := (chk.getObjValAs? String "status").toOption.getD ""
      if cat != "matched" || chkSt != "accepted" then
        throw s!"standard body comparison failed: category={cat}, status={chkSt}"
    else
      match cat with
      | "matched" => matched := matched + 1
      | "mismatched" => mismatched := mismatched + 1
      | "outOfScope" | "unconverted" => outOfScope := outOfScope + 1
      | "lazyRestriction" => lazyRestriction := lazyRestriction + 1
      | "tailMatchNormalized" => tailMatchNormalized := tailMatchNormalized + 1
      | "preparationFailure" => preparationFailure := preparationFailure + 1
      | _ => throw s!"unknown batch category: {cat}"
  let recomputed := Json.mkObj [
    ("matched", toJson matched), ("mismatched", toJson mismatched),
    ("outOfScope", toJson outOfScope), ("lazyRestriction", toJson lazyRestriction),
    ("tailMatchNormalized", toJson tailMatchNormalized), ("preparationFailure", toJson preparationFailure)
  ]
  let reported ← reqField batchRep "counts" "batchReport"
  if canonical reported != canonical recomputed then
    throw s!"batch counts differ from outcomes: reported={canonical reported}, recomputed={canonical recomputed}"
  return recomputed

/-! ## 3. Multi-round proof cycle (`_proof_cycle`) and `_surface_exchange` -/

/-- Exact port of `formal_plan.py:_proof_reports`: validates top-level report fields
    for both strict (`surfaceCheck`) and batch (`surfaceCheckAll`) reports and extracts
    unique `(entryTag, proofExchange)` pairs. -/
def validateProofReportHeader (raw : Json) (group name : String) (batch : Bool) :
    Except String (Array (String × Json)) := do
  if !batch then
    let g ← reqStr raw "group" "surfaceCheck report"
    let i ← reqStr raw "input" "surfaceCheck report"
    if g != group || i != name then
      throw s!"surfaceCheck report input differs: expected ({group}, {name}), got ({g}, {i})"
    let defVal ← reqField raw "definition" "surfaceCheck report"
    if defVal != Json.null then
      throw "surfaceCheck report is for one definition"
    let pe ← raw.getObjVal? "proofExchange"
    let basis ← pe.getObjVal? "basis"
    let entry ← basis.getObjVal? "entry"
    if canonical entry != canonical originalEntryJson then
      throw s!"strict proof basis.entry differs: got {canonical entry}"
    return #[(canonical entry, pe)]
  else
    let ver ← reqNat raw "version" "batch report"
    let expKey := Json.mkObj [("group", Json.str group), ("input", Json.str name)]
    let inputKeys ← reqArr raw "inputKeys" "batch report"
    if ver != 2 || inputKeys.size != 1 || canonical inputKeys[0]! != canonical expKey then
      throw "batch report version or keys differ"
    let inputOutcomes ← reqArr raw "inputOutcomes" "batch report"
    if inputOutcomes.size != 1 || (inputOutcomes[0]!.getObjValAs? String "status").toOption != some "checked" then
      throw "batch did not check the input"
    let prepErrs ← reqArr raw "preparationErrors" "batch report"
    let tailAgrees ← reqBool raw "tailMatchAgrees" "batch report"
    if !prepErrs.isEmpty || !tailAgrees then
      throw "batch preparation or tail-match comparison failed"
    let outcomes ← reqArr raw "outcomes" "batch report"
    if outcomes.isEmpty then
      throw "batch report has zero outcomes"
    let mut map : Std.HashMap String Json := {}
    let mut order : Array String := #[]
    for o in outcomes do
      match o.getObjVal? "proofExchange" with
      | .ok pe =>
        let basis ← pe.getObjVal? "basis"
        let entry ← basis.getObjVal? "entry"
        let tag := canonical entry
        if map.contains tag then
          throw s!"duplicate batch proof entry: {tag}"
        map := map.insert tag pe
        order := order.push tag
      | .error _ => pure ()
    return order.map fun t => (t, map[t]!)

/-- Exact port of `formal_plan.py:_strict_terminal_rejection`. -/
def strictTerminalRejection (result : Json) (reason? : Option String) (roundIdx : Nat) : Bool :=
  let okFalse := (result.getObjValAs? Bool "ok").toOption == some false
  let isUnknown := match result.getObjVal? "error" with
    | .ok errObj => (errObj.getObjValAs? String "kind").toOption == some "unknown"
    | .error _ => false
  let isRejected := okFalse && !isUnknown
  if !isRejected then false
  else
    let hasCover := (result.getObjVal? "cover").isOk
    match reason? with
    | some r =>
      (hasCover && r.startsWith "required check failed at ") ||
      (roundIdx == 0 && r == "strict entry failed and the walk produced no external query") ||
      (roundIdx > 0 && (r == "no progress: no new or changed pending query" ||
                        r == "repeated certificate query state" ||
                        r == "rejectedCertificates"))
    | none => false

/-- Exact port of `formal_plan.py` round-state transition invariants inside `_proof_cycle`. -/
def validateRoundState (pe : Json) (batch : Bool) (roundIdx : Nat) (hasOrigRounds : Bool)
    (prevRoundCount : Nat) (nextRound? : Option Nat) (rowsEmpty : Bool) (strictOk : Bool)
    (terminalRejection : Bool := false) :
    Except String Unit := do
  let nextRoundJson := match nextRound? with | some nr => toJson nr | none => Json.null
  if batch || roundIdx > 0 then
    match pe.getObjVal? "nextRound" with
    | .ok nrVal =>
      if canonical nrVal != canonical nextRoundJson then
        throw s!"proof exchange nextRound differs: expected {canonical nextRoundJson}, got {canonical nrVal}"
    | .error _ =>
      throw "proof exchange missing nextRound"
  else if let .ok nrVal := pe.getObjVal? "nextRound" then
    if canonical nrVal != canonical nextRoundJson then
      throw s!"proof exchange nextRound differs: expected {canonical nextRoundJson}, got {canonical nrVal}"
  let stage ← reqStr pe "stage" "proofExchange"
  match nextRound? with
  | some nr =>
    if nr != prevRoundCount + 1 then
      throw s!"unexpected proof exchange nextRound {nr} (expected {prevRoundCount + 1})"
    if stage != "collected" && !terminalRejection then
      throw s!"pending proof exchange stage differs: expected collected, got {stage}"
    if rowsEmpty then
      if !(!batch && roundIdx == 0 && (strictOk || terminalRejection)) then
        throw "requested empty proof round"
  | none =>
    if !(stage == "rechecked" || (roundIdx == 0 && !hasOrigRounds) || terminalRejection) then
      throw "final proof exchange did not recheck"

private def extractProofReports (raw : Json) (group name : String) (batch : Bool) : IO (Array (String × Json)) :=
  IO.ofExcept (validateProofReportHeader raw group name batch)

/-- Exact port of `formal_plan.py:_selected_candidate`. -/
def uniqueSelectedCandidate (exchange : Json) : Option String :=
  if (exchange.getObjValAs? String "stage").toOption != some "rechecked" then none
  else if (exchange.getObjVal? "reason").toOption != some Json.null then none
  else
    match exchange.getObjVal? "tableTrials" with
    | .ok (.arr trials) =>
      let accepted := trials.filter (fun t =>
        (t.getObjValAs? Bool "accepted").toOption == some true &&
        (t.getObjValAs? Bool "tried").toOption == some true)
      if accepted.size == 1 then
        (accepted[0]!.getObjVal? "candidate").toOption.map canonical
      else none
    | _ => none

structure AnswerRoundRef where
  round : Nat
  queriesPath : System.FilePath
  responsesPath : System.FilePath
  queriesSha256 : String := ""
  responsesSha256 : String := ""
  certificatesPath : Option System.FilePath := none
  certificatesSha256 : String := ""
  recheckPath : Option System.FilePath := none
  recheckSha256 : String := ""
  issuedPath : Option System.FilePath := none
  issuedSha256 : String := ""
  deriving Inhabited

structure AnswerRun where
  tag : String
  basis : Json
  rounds : Array AnswerRoundRef
  finalReportPath : System.FilePath
  assessment : Json := Json.null
  reusableSources : Std.HashMap (Nat × String) (String × Option Nat) := {}
  initialQueryPath? : Option System.FilePath := none
  deriving Inhabited

private def writeAnswerIndex (indexPath : System.FilePath) (runs : Array AnswerRun) : IO Unit := do
  let parent := indexPath.parent.getD (System.FilePath.mk ".")
  let mut runObjs : Array Json := #[]
  for r in runs do
    if !r.rounds.isEmpty then
      let mut roundObjs : Array Json := #[]
      for rd in r.rounds do
        let qRef ← makeArtifactRef parent rd.queriesPath
        let respRef ← makeArtifactRef parent rd.responsesPath
        roundObjs := roundObjs.push (Json.mkObj [
          ("round", toJson rd.round),
          ("queries", qRef),
          ("responses", respRef)
        ])
      runObjs := runObjs.push (Json.mkObj [
        ("basis", r.basis),
        ("rounds", Json.arr roundObjs)
      ])
  writePretty indexPath (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("runs", Json.arr runObjs)
  ])

/-- Validate basis fields against expected key, input file hashes, and proof limits. -/
private def checkBasis (basis : Json) (group name : String)
    (cSha bSha sSha : String) (cfg : ExchangeConfig) (batch : Bool) : IO Unit := do
  let expKey := Json.mkObj [
    ("group", Json.str group),
    ("input", Json.str name),
    ("kind", Json.str "program"),
    ("name", Json.null)
  ]
  let gotKey ← IO.ofExcept (basis.getObjVal? "key")
  if canonical gotKey != canonical expKey then
    throw (IO.userError s!"proof basis key differs: expected {canonical expKey}, got {canonical gotKey}")
  if !batch then
    let gotEntry ← IO.ofExcept (basis.getObjVal? "entry")
    if canonical gotEntry != canonical originalEntryJson then
      throw (IO.userError s!"proof basis entry differs: expected {canonical originalEntryJson}, got {canonical gotEntry}")
  for (field, expSha) in [("corpusSha256", cSha), ("builtinsSha256", bSha), ("stdlibSha256", sSha)] do
    let got ← IO.ofExcept (basis.getObjValAs? String field)
    if got != expSha then
      throw (IO.userError s!"proof basis {field} differs")
  let ps ← IO.ofExcept (basis.getObjVal? "proofSteps")
  let expPs := Json.mkObj [("value", toJson cfg.proofSteps), ("source", Json.str "--proof-steps")]
  if canonical ps != canonical expPs then
    throw (IO.userError "proof basis proofSteps differs")
  let mult ← IO.ofExcept (basis.getObjValAs? Nat "proofMultiplier")
  if mult != cfg.proofMultiplier then
    throw (IO.userError "proof basis proofMultiplier differs")

private def parseIndexEntries (indexPath : System.FilePath) : IO (Array (String × Json × Array Json)) := do
  let doc ← readFileStrict indexPath
  let runs ← match doc.getObjVal? "runs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError s!"{indexPath}: missing 'runs'")
  let mut out : Array (String × Json × Array Json) := #[]
  for r in runs do
    let basis ← IO.ofExcept (r.getObjVal? "basis")
    let entry ← IO.ofExcept (basis.getObjVal? "entry")
    let rounds ← match r.getObjVal? "rounds" with
      | .ok (.arr xs) => pure xs
      | _ => throw (IO.userError s!"{indexPath}: run missing 'rounds'")
    out := out.push (canonical entry, basis, rounds)
  return out

structure ProofCycleResult where
  exitCode : Nat
  finalReport : Json
  finalReportPath : System.FilePath
  runs : Array AnswerRun

/-- Post-hoc disk re-read verifier (`_verify_proof_run`): verifies all five round artifact
    SHA-256 digests on disk (queries, responses, certificates, issuance, and recheck reports),
    checks issuance (`stage == collected`, `reason == null`, `nextRound == round`) and recheck
    (`basis`, `round`, preceding-report chaining), validates comparison stops ONCE against
    `uniqueSelectedCandidate`, recomputes assessment from disk artifacts, and asserts equality
    with `inCycleAssessment`. -/
def verifyProofRunFromDisk (run : AnswerRun) (finalPe : Json)
    (origReusable : Std.HashMap (Nat × String) (String × Option Nat))
    (group name : String) (batch : Bool) (inCycleAssessment : Json) :
    IO (Json × Std.HashMap (Nat × String) (String × Option Nat)) := do
  let selCand? := uniqueSelectedCandidate finalPe
  let mut diskHistory : Array Json := #[]
  let mut diskAnswered : Array AnsweredOutcome := #[]
  let mut diskSources : Std.HashMap (Nat × String) (String × Option Nat) := origReusable
  let mut verifiedExh : Std.HashSet (Nat × String) := {}
  let mut prevRecheckPath? : Option System.FilePath := none
  for rd in run.rounds do
    let (_, curQSha) ← hashFile rd.queriesPath
    if !rd.queriesSha256.isEmpty && curQSha != rd.queriesSha256 then
      throw (IO.userError s!"({group}, {name}): round {rd.round} queries artifact SHA-256 changed on disk")
    let (_, curASha) ← hashFile rd.responsesPath
    if !rd.responsesSha256.isEmpty && curASha != rd.responsesSha256 then
      throw (IO.userError s!"({group}, {name}): round {rd.round} responses artifact SHA-256 changed on disk")
    let qDoc ← readFileStrict rd.queriesPath
    let aDoc ← readFileStrict rd.responsesPath
    let _ ← IO.ofExcept (SurfaceAll.validateResponseDoc qDoc aDoc curQSha rd.round (verifyStops := true))
    let qRows ← IO.ofExcept (reqArr qDoc "queryRows" "queryDoc")
    let aRows ← IO.ofExcept (reqArr aDoc "responses" "responseDoc")
    diskHistory := diskHistory ++ qRows
    let mut qById : Std.HashMap String Json := {}
    for qr in qRows do qById := qById.insert (← IO.ofExcept (queryIdentityKey qr)) qr
    let mut rOuts : Array AnsweredOutcome := Array.mkEmpty aRows.size
    for ar in aRows do
      let idK ← IO.ofExcept (queryIdentityKey ar)
      let some qr := qById[idK]?
        | throw (IO.userError s!"({group}, {name}): disk response unknown query key")
      let pk ← IO.ofExcept (queryPairKey qr)
      let rawSt ← IO.ofExcept (reqStr ar "status" "response")
      let rsn := (ar.getObjValAs? String "reason").toOption.getD ""
      let effSt := if rawSt == "stopped" && comparisonStopReasons.contains rsn then "comparisonStepsExhausted" else rawSt
      let used? : Option Nat := match ar.getObjVal? "usedOperations" with | .ok .null => none | .ok v => v.getNat?.toOption | .error _ => none
      let pl ← IO.ofExcept (reqNat qr "productionLimit" "queryRow")
      rOuts := rOuts.push { pairKey := pk, status := effSt, usedOperations := used?, productionLimit := pl }
      diskSources := diskSources.insert (rd.round, pk) (effSt, used?)
    diskAnswered := diskAnswered ++ rOuts
    -- Verify issuance report artifact on disk (SHA-256, basis, stage=collected, reason=null, nextRound=round)
    let some issP := rd.issuedPath
      | throw (IO.userError s!"({group}, {name}): round {rd.round} missing issuance report path")
    let (_, curIssSha) ← hashFile issP
    if !rd.issuedSha256.isEmpty && curIssSha != rd.issuedSha256 then
      throw (IO.userError s!"({group}, {name}): round {rd.round} issuance report SHA-256 changed on disk")
    let issRaw ← readFileStrict issP
    let issExs ← extractProofReports issRaw group name batch
    let some (_, issPe) := issExs.find? (fun p => p.1 == run.tag)
      | throw (IO.userError s!"({group}, {name}): issuance report missing tag {run.tag}")
    let issBasis ← IO.ofExcept (issPe.getObjVal? "basis")
    let issStage ← IO.ofExcept (reqStr issPe "stage" "issuance proofExchange")
    let issReason ← IO.ofExcept (reqField issPe "reason" "issuance proofExchange")
    let issNextRound := match issPe.getObjVal? "nextRound" with
      | .ok v => v.getNat?.toOption
      | .error _ => some rd.round
    if canonical issBasis != canonical run.basis || issStage != "collected" ||
       issReason != Json.null || issNextRound != some rd.round then
      throw (IO.userError s!"({group}, {name}): invalid issuance report for round {rd.round}")
    -- Verify certificate snapshot artifact on disk (SHA-256 + logicCertificates array)
    let some certP := rd.certificatesPath
      | throw (IO.userError s!"({group}, {name}): round {rd.round} missing certificate snapshot path")
    let (_, curCertSha) ← hashFile certP
    if !rd.certificatesSha256.isEmpty && curCertSha != rd.certificatesSha256 then
      throw (IO.userError s!"({group}, {name}): round {rd.round} certificate snapshot SHA-256 changed on disk")
    let certDoc ← readFileStrict certP
    match certDoc.getObjVal? "logicCertificates" with
    | .ok (.arr _) => pure ()
    | _ => throw (IO.userError s!"({group}, {name}): round {rd.round} missing logicCertificates array on disk")
    -- Verify recheck report artifact on disk (SHA-256, directory/chaining, basis, round)
    let some recP := rd.recheckPath
      | throw (IO.userError s!"({group}, {name}): round {rd.round} missing recheck report path")
    let (_, curRecSha) ← hashFile recP
    if !rd.recheckSha256.isEmpty && curRecSha != rd.recheckSha256 then
      throw (IO.userError s!"({group}, {name}): round {rd.round} recheck report SHA-256 changed on disk")
    if issP.parent != recP.parent || issP == recP then
      throw (IO.userError s!"({group}, {name}): round {rd.round} issuance is not the preceding report")
    if let some prevP := prevRecheckPath? then
      if issP != prevP then
        throw (IO.userError s!"({group}, {name}): round {rd.round} issuance does not match previous recheck report")
    let recRaw ← readFileStrict recP
    let recExs ← extractProofReports recRaw group name batch
    let some (_, recPe) := recExs.find? (fun p => p.1 == run.tag)
      | throw (IO.userError s!"({group}, {name}): recheck report missing tag {run.tag}")
    let recBasis ← IO.ofExcept (recPe.getObjVal? "basis")
    let recRound ← IO.ofExcept (reqNat recPe "round" "recheck proofExchange")
    if canonical recBasis != canonical run.basis || recRound != rd.round then
      throw (IO.userError s!"({group}, {name}): round {rd.round} recheck basis or round differs")
    prevRecheckPath? := some recP
    let e ← IO.ofExcept (verifyRoundComparisonStops rd.round issPe qDoc rOuts selCand?)
    for s in e.toArray do verifiedExh := verifiedExh.insert s
  IO.ofExcept (verifyProofDispositions
    finalPe diskHistory diskAnswered diskSources verifiedExh (!batch) (some inCycleAssessment))

/--
Execute a full multi-round proof cycle (`_proof_cycle`) with full `_check_query_limits`,
`_validate_response`, `_verify_proof_run`, and `_proof_assessment` verification.
-/
def runProofCycle (bins : BinPaths) (workDir : System.FilePath)
    (corpusFile builtinsFile stdlibFile : System.FilePath)
    (group name : String) (cfg : ExchangeConfig)
    (batch : Bool := false) (originalRuns : Array AnswerRun := #[])
    (allowTerminalRejection : Bool := false) : IO ProofCycleResult := do
  IO.FS.createDirAll workDir
  let (_, cSha) ← hashFile corpusFile
  let (_, bSha) ← hashFile builtinsFile
  let (_, sSha) ← hashFile stdlibFile
  let corpusDoc ← readFileStrict corpusFile
  let stdlibDoc ← readFileStrict stdlibFile
  let cInputs ← match corpusDoc.getObjVal? "inputs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError s!"{corpusFile}: missing inputs")
  let sInputs ← match stdlibDoc.getObjVal? "inputs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError s!"{stdlibFile}: missing inputs")
  let some item := cInputs.find? (fun r =>
    (r.getObjValAs? String "group").toOption == some group &&
    (r.getObjValAs? String "name").toOption == some name)
    | throw (IO.userError s!"{corpusFile}: missing input ({group}, {name})")
  let stdItem? := sInputs.find? (fun r =>
    (r.getObjValAs? String "group").toOption == some group &&
    (r.getObjValAs? String "name").toOption == some name)
  let bodyLimits ← extractCorpusBodyLimits (some bins.formalRoot) item cfg.independent stdItem?

  -- Collect original query (identity, context) pairs and reusable round-0 proved sources
  let mut origContexts : Std.HashSet String := {}
  let mut origReusable : Std.HashMap (Nat × String) (String × Option Nat) := {}
  for run in originalRuns do
    for (k, v) in run.reusableSources.toArray do
      origReusable := origReusable.insert k v
    for rd in run.rounds do
      let qDoc ← readFileStrict rd.queriesPath
      match qDoc.getObjVal? "queryRows" with
      | .ok (.arr rows) =>
        for row in rows do
          origContexts := origContexts.insert (← IO.ofExcept (queryPairKey row))
      | _ => pure ()

  let exe := if batch then bins.surfaceCheckAll else bins.surfaceCheck
  let baseArgs : Array String :=
    if batch then #[corpusFile.toString, builtinsFile.toString, stdlibFile.toString]
    else #[corpusFile.toString, builtinsFile.toString, stdlibFile.toString, group, name]
  let flags : Array String := #[
    "--proof-multiplier", toString cfg.proofMultiplier,
    "--proof-steps", toString cfg.proofSteps
  ]

  let mut runMap : Std.HashMap String AnswerRun := {}
  let mut runOrder : Array String := #[]
  let mut seenStates : Std.HashMap String (Std.HashSet String) := {}
  let mut histories : Std.HashMap String (Array Json) := {}
  let mut answeredMap : Std.HashMap String (Array AnsweredOutcome) := {}
  let mut sourcesMap : Std.HashMap String (Std.HashMap (Nat × String) (String × Option Nat)) := {}
  let mut lastExchanges : Std.HashMap String Json := {}
  let mut lastRc : Nat := 0
  let mut lastReport : Json := Json.null
  let mut lastReportPath : System.FilePath := workDir / "report-0.json"

  for n in [:cfg.maxRounds + 1] do
    let qDir := workDir / s!"queries-{n}"
    let cDir := workDir / s!"certificates-{n}"
    let reportPath := workDir / s!"report-{n}.json"
    let mut args := baseArgs.push reportPath.toString
    let hasOrigRounds := originalRuns.any (fun r => !r.rounds.isEmpty)
    let hasPrev := n > 0 || hasOrigRounds
    if hasPrev then
      let parentDir := workDir.parent.getD workDir
      let dirName := workDir.fileName.getD "cycle"
      let idxPath := parentDir / s!"{dirName}-answers-{n}.json"
      let curRuns := (originalRuns ++ runOrder.map (fun t => runMap[t]!)).filter (fun r => !r.rounds.isEmpty)
      writeAnswerIndex idxPath curRuns
      args := args ++ #["--read-answers", idxPath.toString]
    args := args ++ #["--write-queries", qDir.toString]
    if hasPrev then
      args := args ++ #["--write-certificates", cDir.toString]
    args := args ++ flags
    let (rc, _, stderrText) ← runCmdChecked exe args (workDir / s!"run-{n}.log") cfg.perCallTimeoutSec
    if !(← reportPath.pathExists) || (rc != 0 && rc != 1) then
      throw (IO.userError s!"{exe} failed (rc={rc}) for ({group}, {name}): {stderrText}")
    let raw ← readFileStrict reportPath
    lastRc := rc
    lastReport := raw
    lastReportPath := reportPath

    let exchanges ← extractProofReports raw group name batch
    lastExchanges := {}
    for (tag, pe) in exchanges do
      lastExchanges := lastExchanges.insert tag pe
      let basis ← IO.ofExcept (pe.getObjVal? "basis")
      checkBasis basis group name cSha bSha sSha cfg batch
      let stage ← IO.ofExcept (pe.getObjValAs? String "stage")
      if stage != "collected" && stage != "rechecked" then
        let rsn := (pe.getObjVal? "reason").toOption.map Json.compress |>.getD "none"
        throw (IO.userError s!"({group}, {name}): proof exchange stage={stage} reason={rsn}")
      if (pe.getObjVal? "reason").toOption != some Json.null then
        throw (IO.userError s!"({group}, {name}): unexpected proof exchange reason")
      match pe.getObjVal? "rejectedCertificates" with
      | .ok (.arr rej) =>
        if !rej.isEmpty then
          throw (IO.userError s!"({group}, {name}): rejectedCertificates non-empty ({rej.size})")
      | _ => pure ()
      match pe.getObjVal? "responses" with
      | .ok (.arr resps) =>
        for resp in resps do
          if (resp.getObjValAs? Nat "round").toOption == some 0 then
            if !batch then
              throw (IO.userError s!"({group}, {name}): round-0 reused response outside batch mode")
            let q ← IO.ofExcept (resp.getObjVal? "query")
            let pk ← IO.ofExcept (queryPairKey q)
            if !origContexts.contains pk then
              throw (IO.userError s!"({group}, {name}): reused proof response has different original context")
      | _ => pure ()
      if !runMap.contains tag then
        runMap := runMap.insert tag { tag := tag, basis := basis, rounds := #[], finalReportPath := reportPath }
        runOrder := runOrder.push tag
        sourcesMap := sourcesMap.insert tag origReusable
      else
        let prev := runMap[tag]!
        runMap := runMap.insert tag { prev with finalReportPath := reportPath }

    -- Record certificates & recheck on the previous answered round if applicable
    if hasPrev then
      let certEntries ← parseIndexEntries (cDir / "index.json")
      if certEntries.size != exchanges.size then
        throw (IO.userError s!"({group}, {name}): certificate index entries differ")
      for (tag, cBasis, snaps) in certEntries do
        let some pe := lastExchanges[tag]?
          | throw (IO.userError s!"({group}, {name}): certificate index unexpected tag")
        if canonical cBasis != canonical (← IO.ofExcept (pe.getObjVal? "basis")) then
          throw (IO.userError s!"({group}, {name}): certificate index basis differs")
        if snaps.size != 1 then
          throw (IO.userError s!"({group}, {name}): certificate index expected 1 snapshot")
        let cRef ← IO.ofExcept (snaps[0]!.getObjVal? "certificates")
        let cRel ← IO.ofExcept (cRef.getObjValAs? String "path")
        let cExpSha ← IO.ofExcept (cRef.getObjValAs? String "sha256")
        let cPath := cDir / cRel
        let (_, cActualSha) ← hashFile cPath
        if cActualSha != cExpSha then
          throw (IO.userError s!"({group}, {name}): certificate snapshot SHA-256 mismatch")
        let cDoc ← readFileStrict cPath
        if (cDoc.getObjVal? "logicCertificates").toOption.bind (fun j => match j with | .arr _ => some () | _ => none) |>.isNone then
          throw (IO.userError s!"({group}, {name}): missing logicCertificates array in snapshot")
        if let some prevRun := runMap[tag]? then
          if !prevRun.rounds.isEmpty then
            let idxLast := prevRun.rounds.size - 1
            let lastRd := prevRun.rounds[idxLast]!
            let (_, recReportSha) ← hashFile reportPath
            let updatedRd := { lastRd with
              certificatesPath := some cPath
              certificatesSha256 := cActualSha
              recheckPath := some reportPath
              recheckSha256 := recReportSha
            }
            runMap := runMap.insert tag { prevRun with rounds := prevRun.rounds.set! idxLast updatedRd }

    -- Inspect pending queries from queries-{n}/index.json
    let qEntries ← parseIndexEntries (qDir / "index.json")
    if qEntries.size != exchanges.size then
      throw (IO.userError s!"({group}, {name}): proof report and query index entries differ")
    let mut pending : Array (String × Json × Nat × System.FilePath × Json × Json) := #[]
    for (tag, basis, reqs) in qEntries do
      let some pe := lastExchanges[tag]?
        | throw (IO.userError s!"({group}, {name}): query index unexpected tag")
      if canonical basis != canonical (← IO.ofExcept (pe.getObjVal? "basis")) then
        throw (IO.userError s!"({group}, {name}): query index basis differs")
      if reqs.size > 1 then
        throw (IO.userError s!"({group}, {name}): more than one pending round for one entry")
      if reqs.size == 1 then
        let req := reqs[0]!
        let nextRound ← IO.ofExcept (req.getObjValAs? Nat "round")
        let qRefObj ← IO.ofExcept (req.getObjVal? "queries")
        let qRel ← IO.ofExcept (qRefObj.getObjValAs? String "path")
        let qExpSha ← IO.ofExcept (qRefObj.getObjValAs? String "sha256")
        let qPath := qDir / qRel
        let (_, qActualSha) ← hashFile qPath
        if qActualSha != qExpSha then
          throw (IO.userError s!"({group}, {name}): query artifact SHA-256 mismatch")
        let qDoc ← readFileStrict qPath
        let pqVer ← IO.ofExcept (exchangeVersionForRole "proofQueries")
        if (qDoc.getObjValAs? Nat "version").toOption != some pqVer then
          throw (IO.userError s!"({group}, {name}): query document version differs")
        if canonical (← IO.ofExcept (qDoc.getObjVal? "basis")) != canonical basis then
          throw (IO.userError s!"({group}, {name}): query document basis differs")
        let qRound ← IO.ofExcept (qDoc.getObjValAs? Nat "round")
        if qRound != nextRound then
          throw (IO.userError s!"({group}, {name}): query document round mismatch")
        let rows ← match qDoc.getObjVal? "queryRows" with
          | .ok (.arr rs) => pure rs
          | _ => throw (IO.userError s!"({group}, {name}): query document missing queryRows")
        let strictOk := !batch && (raw.getObjVal? "result").toOption.map canonical == some (canonical (Json.mkObj [("ok", Json.bool true)]))
        let peReason? := (pe.getObjValAs? String "reason").toOption
        let termRej := allowTerminalRejection && !batch && rc == 1 &&
          (pe.getObjValAs? String "stage").toOption == some "failed" &&
          strictTerminalRejection ((raw.getObjVal? "result").toOption.getD Json.null) peReason? n
        let prevCnt := (runMap[tag]!).rounds.size
        IO.ofExcept (validateRoundState pe batch n hasOrigRounds prevCnt (some nextRound) rows.isEmpty strictOk termRej)
        -- Full `_check_query_limits` validation (productionLimit against body/constant limits + comparisonLimit saturation)
        IO.ofExcept (checkQueryLimitsStrict rows cfg.proofMultiplier bodyLimits cfg.proofSteps)
        -- Only an initial cover rejection (`round == 0`, `cover` present, no `nextRound`) may terminate with non-empty queries
        let initialCoverRejection := termRej && n == 0 &&
          (raw.getObjVal? "result" >>= (·.getObjVal? "cover")).isOk &&
          (pe.getObjVal? "nextRound").toOption.isNone
        if !rows.isEmpty && !initialCoverRejection then
          if termRej then
            throw (IO.userError s!"({group}, {name}): {peReason?.getD "terminal rejection with pending queries"}")
          let mut seen := seenStates.getD tag {}
          let mut hasNew := false
          for row in rows do
            let stKey ← IO.ofExcept (queryPairKey row)
            if !seen.contains stKey then
              hasNew := true
              seen := seen.insert stKey
          if !hasNew then
            throw (IO.userError s!"({group}, {name}): proof exchange made no progress")
          seenStates := seenStates.insert tag seen
          histories := histories.insert tag ((histories.getD tag #[]) ++ rows)
          pending := pending.push (tag, basis, nextRound, qPath, qDoc, pe)
        else
          if !(!batch && n == 0 && (termRej || strictOk)) then
            throw (IO.userError s!"({group}, {name}): requested empty proof round")
          let prevRun := runMap[tag]!
          runMap := runMap.insert tag { prevRun with initialQueryPath? := some qPath }
      else
        let peReason? := (pe.getObjValAs? String "reason").toOption
        let termRej := allowTerminalRejection && !batch && rc == 1 &&
          (pe.getObjValAs? String "stage").toOption == some "failed" &&
          strictTerminalRejection ((raw.getObjVal? "result").toOption.getD Json.null) peReason? n
        let prevCnt := (runMap[tag]!).rounds.size
        IO.ofExcept (validateRoundState pe batch n hasOrigRounds prevCnt none true false termRej)

    if pending.isEmpty then
      let singleTermRej := allowTerminalRejection && !batch && rc == 1 &&
        exchanges.size == 1 &&
        (exchanges[0]!.2.getObjValAs? String "stage").toOption == some "failed" &&
        strictTerminalRejection ((raw.getObjVal? "result").toOption.getD Json.null)
          (exchanges[0]!.2.getObjValAs? String "reason").toOption n
      if singleTermRej then
        let (tag0, pe0) := exchanges[0]!
        if n == 0 then
          if (runMap[tag0]?.bind (·.initialQueryPath?)).isNone then
            throw (IO.userError s!"({group}, {name}): terminal rejection lacks the initial query document")
        else
          if (pe0.getObjValAs? Nat "round").toOption != some n then
            throw (IO.userError s!"({group}, {name}): terminal recheck round differs")
        break
      if rc != 0 then
        throw (IO.userError s!"({group}, {name}): surface entry exited {rc}")
      if !batch then
        let res ← IO.ofExcept (raw.getObjVal? "result")
        if canonical res != canonical (Json.mkObj [("ok", Json.bool true)]) then
          throw (IO.userError s!"({group}, {name}): strict entry not accepted: {canonical res}")
      else
        let _ ← IO.ofExcept (verifyBatchCountsFromOutcomes raw)
        let mis ← IO.ofExcept ((← IO.ofExcept (raw.getObjVal? "counts")).getObjValAs? Nat "mismatched")
        if mis != 0 then
          throw (IO.userError s!"({group}, {name}): batch mismatches={mis}")
      break
    if rc != 0 then
      throw (IO.userError s!"({group}, {name}): pending proof requests with unsuccessful exit {rc}")
    if n == cfg.maxRounds then
      throw (IO.userError s!"({group}, {name}): proof exchange exceeded maxRounds={cfg.maxRounds}")

    -- Run answer_proof_queries for each pending query document and strictly validate every response
    let mut pIdx : Nat := 0
    for (tag, _basis, nextRound, qPath, qDoc, issuedPe) in pending do
      let curIdx := pIdx
      pIdx := pIdx + 1
      let respPath := workDir / s!"responses-{nextRound}-{curIdx}.json"
      let (sRc, _, sErr) ← runCmdChecked bins.solver
        #[corpusFile.toString, builtinsFile.toString, stdlibFile.toString, qPath.toString, respPath.toString]
        (workDir / s!"solver-{nextRound}-{curIdx}.log") cfg.perCallTimeoutSec
      if sRc != 0 || !(← respPath.pathExists) then
        throw (IO.userError s!"answer_proof_queries failed (rc={sRc}) for ({group}, {name}): {sErr}")
      let aDoc ← readFileStrict respPath
      let (_, qSha) ← hashFile qPath
      let (_, aSha) ← hashFile respPath
      -- Full `validateResponseDoc` (exact fields, key set equality, status, cert/actions, stop bounds)
      let _ ← IO.ofExcept (SurfaceAll.validateResponseDoc qDoc aDoc qSha nextRound (verifyStops := true))
      -- Build exact AnsweredOutcome list with `(identity, context)` keys and verify comparison-limit stop legality
      let qRows ← IO.ofExcept (reqArr qDoc "queryRows" "queryDoc")
      let aRows ← IO.ofExcept (reqArr aDoc "responses" "responseDoc")
      let mut qById : Std.HashMap String Json := {}
      for qr in qRows do
        qById := qById.insert (← IO.ofExcept (queryIdentityKey qr)) qr
      let mut roundOutcomes : Array AnsweredOutcome := Array.mkEmpty aRows.size
      let mut srcs := sourcesMap.getD tag origReusable
      for ar in aRows do
        let idK ← IO.ofExcept (queryIdentityKey ar)
        let some qr := qById[idK]?
          | throw (IO.userError s!"({group}, {name}): response unknown query key")
        let pk ← IO.ofExcept (queryPairKey qr)
        let rawSt ← IO.ofExcept (reqStr ar "status" "response")
        let rsn := (ar.getObjValAs? String "reason").toOption.getD ""
        let effSt := if rawSt == "stopped" && comparisonStopReasons.contains rsn then "comparisonStepsExhausted" else rawSt
        let used? : Option Nat := match ar.getObjVal? "usedOperations" with
          | .ok .null => none
          | .ok v => v.getNat?.toOption
          | .error _ => none
        let prodLim ← IO.ofExcept (reqNat qr "productionLimit" "queryRow")
        roundOutcomes := roundOutcomes.push { pairKey := pk, status := effSt, usedOperations := used?, productionLimit := prodLim }
        srcs := srcs.insert (nextRound, pk) (effSt, used?)
      sourcesMap := sourcesMap.insert tag srcs
      answeredMap := answeredMap.insert tag ((answeredMap.getD tag #[]) ++ roundOutcomes)
      let _ := issuedPe
      let prevRun := runMap[tag]!
      let (_, issReportSha) ← hashFile reportPath
      let newRd : AnswerRoundRef := {
        round := nextRound
        queriesPath := qPath
        responsesPath := respPath
        queriesSha256 := qSha
        responsesSha256 := aSha
        issuedPath := some reportPath
        issuedSha256 := issReportSha
      }
      runMap := runMap.insert tag { prevRun with rounds := prevRun.rounds.push newRd }

  -- Final `_verify_proof_run` disposition + assessment verification across every run entry
  let mut finalRuns : Array AnswerRun := #[]
  for tag in runOrder do
    let run := runMap[tag]!
    let some finalPe := lastExchanges[tag]?
      | throw (IO.userError s!"({group}, {name}): missing final proofExchange for {tag}")
    let inCycleAssessment ← IO.ofExcept (computeProofAssessment
      (histories.getD tag #[]) (answeredMap.getD tag #[]) finalPe none (!batch))
    let (assessment, reusable) ← verifyProofRunFromDisk run finalPe origReusable group name batch inCycleAssessment
    finalRuns := finalRuns.push { run with assessment := assessment, reusableSources := reusable }

  return {
    exitCode := lastRc
    finalReport := lastReport
    finalReportPath := lastReportPath
    runs := finalRuns
  }

/-- Write a single-input exchange triple into `outDir/{corpus,builtins,stdlib}.json`. -/
private def writeSingleInputExchange (corpus builtins stdlib : Json) (group name : String)
    (outDir : System.FilePath) : IO (System.FilePath × System.FilePath × System.FilePath) := do
  IO.FS.createDirAll outDir
  let pickOne (doc : Json) (label : String) : IO Json := do
    match doc with
    | .obj kvs =>
      let inputs ← match doc.getObjVal? "inputs" with
        | .ok (.arr xs) => pure xs
        | _ => throw (IO.userError s!"{label}: missing inputs")
      let some row := inputs.find? (fun r =>
        (r.getObjValAs? String "group").toOption == some group &&
        (r.getObjValAs? String "name").toOption == some name)
        | throw (IO.userError s!"{label}: missing ({group}, {name})")
      let newKvs := kvs.toList.map fun (k, v) => if k == "inputs" then (k, Json.arr #[row]) else (k, v)
      return Json.mkObj newKvs
    | _ => throw (IO.userError s!"{label}: expected JSON object")
  let cPath := outDir / "corpus.json"
  let bPath := outDir / "builtins.json"
  let sPath := outDir / "stdlib.json"
  writePretty cPath (← pickOne corpus "corpus")
  writePretty bPath (← pickOne builtins "builtins")
  writePretty sPath (← pickOne stdlib "stdlib")
  return (cPath, bPath, sPath)

structure SurfaceExchangeResult where
  originals : Std.HashMap String Json
  batchReport : Json
  proofReportPath : System.FilePath
  outsideCount : Nat

/--
Full `_surface_exchange` driver for a corpus/builtins/stdlib triple (such as a batch3 profile
or a named input). Runs strict `surfaceCheck` + `answer_proof_queries` followed by batch
`surfaceCheckAll` reusing strict certificates in round 0, verifies dispositions, assessments,
and batch counts from outcomes, and writes `proof-report.json`.
-/
def runSurfaceExchange (bins : BinPaths) (corpusPath builtinsPath stdlibPath : System.FilePath)
    (proofDir : System.FilePath) (cfg : ExchangeConfig := {}) : IO SurfaceExchangeResult := do
  IO.FS.createDirAll proofDir
  let catalog ← loadCatalogInfo bins.formalRoot
  let corpusDoc ← readFileStrict corpusPath
  let builtinsDoc ← readFileStrict builtinsPath
  let stdlibDoc ← readFileStrict stdlibPath
  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  for (lbl, doc, ver) in [("corpus", corpusDoc, cVer), ("builtins", builtinsDoc, tVer), ("stdlib", stdlibDoc, tVer)] do
    if (doc.getObjValAs? Nat "version").toOption != some ver then
      throw (IO.userError s!"surface exchange: {lbl} version != {ver}")
    let tbl ← IO.ofExcept (doc.getObjVal? "standardTable")
    if canonical tbl != canonical catalog.identityJson then
      throw (IO.userError s!"surface exchange: {lbl} standardTable mismatch")
  let cInputs ← match corpusDoc.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "corpus missing inputs")
  let bInputs ← match builtinsDoc.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "builtins missing inputs")
  let sInputs ← match stdlibDoc.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "stdlib missing inputs")
  if cInputs.size != bInputs.size || cInputs.size != sInputs.size then
    throw (IO.userError "surface exchange: sidecar input counts differ")

  let mut originals : Std.HashMap String Json := {}
  let mut allProofRuns : Array Json := #[]
  let mut batchReports : Array Json := #[]
  let mut outsideCount : Nat := 0

  for i in [:cInputs.size] do
    let cRow := cInputs[i]!
    let bRow := bInputs[i]!
    let sRow := sInputs[i]!
    let g ← IO.ofExcept (cRow.getObjValAs? String "group")
    let n ← IO.ofExcept (cRow.getObjValAs? String "name")
    let excluded := match cRow.getObjVal? "excluded" with | .ok (.arr xs) => !xs.isEmpty | _ => false
    let outs ← IO.ofExcept (outsideReferences catalog.outsideNames bRow sRow)
    if excluded then
      if !outs.isEmpty then throw (IO.userError s!"({g}, {n}): excluded input has outside references")
      continue
    if !outs.isEmpty then
      outsideCount := outsideCount + 1
      continue
    let idxStr :=
      let s := toString i
      if s.length >= 4 then s else String.ofList (List.replicate (4 - s.length) '0') ++ s
    let inputDir := proofDir / s!"input-{idxStr}"
    let (sc, sb, ss) ← writeSingleInputExchange corpusDoc builtinsDoc stdlibDoc g n (inputDir / "exchange")
    let origRes ← runProofCycle bins (inputDir / "program") sc sb ss g n cfg false #[]
    if origRes.exitCode != 0 then
      throw (IO.userError s!"({g}, {n}): strict surfaceCheck exited {origRes.exitCode}")
    originals := originals.insert (g ++ "\x00" ++ n) origRes.finalReport
    let batchRes ← runProofCycle bins (inputDir / "batch") sc sb ss g n cfg true origRes.runs
    if batchRes.exitCode != 0 then
      throw (IO.userError s!"({g}, {n}): batch surfaceCheckAll exited {batchRes.exitCode}")
    let _ ← IO.ofExcept (verifyBatchCountsFromOutcomes batchRes.finalReport)
    batchReports := batchReports.push batchRes.finalReport
    -- Serialize runs into `proofRuns` relative to `proofDir` (including recomputed `assessment`)
    for run in (origRes.runs ++ batchRes.runs) do
      let entry ← IO.ofExcept (run.basis.getObjVal? "entry")
      let finalRef ← makeArtifactRef proofDir run.finalReportPath
      let mut roundObjs : Array Json := #[]
      if run.rounds.isEmpty then
        roundObjs := roundObjs.push (Json.mkObj [
          ("round", toJson (0 : Nat)),
          ("issued", Json.null),
          ("queries", Json.null),
          ("responses", Json.null),
          ("certificates", Json.null),
          ("recheck", finalRef)
        ])
      else
        for rd in run.rounds do
          let qRef ← makeArtifactRef proofDir rd.queriesPath
          let rRef ← makeArtifactRef proofDir rd.responsesPath
          let cRef ← match rd.certificatesPath with
            | some p => makeArtifactRef proofDir p
            | none => pure Json.null
          let recRef ← match rd.recheckPath with
            | some p => makeArtifactRef proofDir p
            | none => pure finalRef
          let issRef ← match rd.issuedPath with
            | some p => makeArtifactRef proofDir p
            | none => pure Json.null
          roundObjs := roundObjs.push (Json.mkObj [
            ("round", toJson rd.round),
            ("issued", issRef),
            ("queries", qRef),
            ("responses", rRef),
            ("certificates", cRef),
            ("recheck", recRef)
          ])
      allProofRuns := allProofRuns.push (Json.mkObj [
        ("key", Json.mkObj [("group", Json.str g), ("input", Json.str n)]),
        ("entry", entry),
        ("rounds", Json.arr roundObjs),
        ("final", finalRef),
        ("assessment", run.assessment)
      ])

  let proofReportPath := proofDir / "proof-report.json"
  writePretty proofReportPath (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("proofRuns", Json.arr allProofRuns)
  ])

  let combinedBatch ← if batchReports.size == 1 then
    pure batchReports[0]!
  else if batchReports.isEmpty then
    throw (IO.userError "surface exchange: no in-scope inputs checked")
  else do
    let mut matched := 0; let mut mismatched := 0; let mut outOfScope := 0
    let mut tailNorm := 0; let mut lazyR := 0; let mut prepFail := 0
    let mut sbChecked := 0; let mut sbTail := 0
    let mut allOutcomes : Array Json := #[]
    let mut allPrepErrs : Array Json := #[]
    let mut tailAgrees := true
    for br in batchReports do
      let cnts ← IO.ofExcept (verifyBatchCountsFromOutcomes br)
      matched := matched + (← IO.ofExcept (reqNat cnts "matched" "counts"))
      mismatched := mismatched + (← IO.ofExcept (reqNat cnts "mismatched" "counts"))
      outOfScope := outOfScope + (← IO.ofExcept (reqNat cnts "outOfScope" "counts"))
      tailNorm := tailNorm + (← IO.ofExcept (reqNat cnts "tailMatchNormalized" "counts"))
      lazyR := lazyR + (← IO.ofExcept (reqNat cnts "lazyRestriction" "counts"))
      prepFail := prepFail + (← IO.ofExcept (reqNat cnts "preparationFailure" "counts"))
      let sb ← IO.ofExcept (br.getObjVal? "standardBodies")
      sbChecked := sbChecked + (← IO.ofExcept (reqNat sb "checked" "standardBodies"))
      sbTail := sbTail + (← IO.ofExcept (reqNat sb "tailNotCompared" "standardBodies"))
      let os ← IO.ofExcept (reqArr br "outcomes" "batchReport")
      allOutcomes := allOutcomes ++ os
      let pe ← IO.ofExcept (reqArr br "preparationErrors" "batchReport")
      allPrepErrs := allPrepErrs ++ pe
      if (br.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
        tailAgrees := false
    let merged := Json.mkObj [
      ("counts", Json.mkObj [
        ("matched", toJson matched), ("mismatched", toJson mismatched),
        ("outOfScope", toJson outOfScope), ("tailMatchNormalized", toJson tailNorm),
        ("lazyRestriction", toJson lazyR), ("preparationFailure", toJson prepFail)
      ]),
      ("outcomes", Json.arr allOutcomes),
      ("preparationErrors", Json.arr allPrepErrs),
      ("standardBodies", Json.mkObj [("checked", toJson sbChecked), ("tailNotCompared", toJson sbTail)]),
      ("tailMatchAgrees", Json.bool tailAgrees)
    ]
    let _ ← IO.ofExcept (verifyBatchCountsFromOutcomes merged)
    pure merged
  return {
    originals := originals
    batchReport := combinedBatch
    proofReportPath := proofReportPath
    outsideCount := outsideCount
  }

end FormalSuite.Proof.SurfaceExchange
