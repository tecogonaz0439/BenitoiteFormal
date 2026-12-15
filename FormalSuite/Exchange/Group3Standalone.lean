/-
Faithful Lean 4 implementations of the standalone verification stages:
- `result-annotations` (all 12 cases via real `surfaceCheck`)
- `named-accessor-range` (ranged-export cases via `surfaceCheck`)
- `refinement-plain` (plain-erasure cases via real `desugarDiff`)
- `at-entry` & `at-runtime` (22-rejection self-test + top-level array schemas + real `desugarDiff` & `surfaceCheck`)
- `entry-acceptance` (15 cases + 2 controls + 4 extra accepted + 9 rejection-surface mutations + a changed-premise tamper check)
- `batch5` (all 8 suites + full Rust-output comparison against bundle)
-/
import Lean.Data.Json
import Std.Data.HashSet
import Std.Data.HashMap
import FormalCore.Json.Strict
import FormalCore.Crypto.Sha256
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec
import FormalSuite.Proof.SurfaceExchange

namespace FormalSuite.Exchange.Group3Standalone
open Lean
open FormalCore.Json.Strict
open FormalCore.Crypto.Sha256
open FormalCore.Repo.Roots
open FormalCore.Sys.Process
open FormalSuite.Proof.SurfaceExchange

/-! ## JSON path navigation & immutable update helpers -/

inductive JStep where
  | key (k : String)
  | idx (i : Nat)
  deriving BEq, Repr

private def jGet (j : Json) : List JStep → Except String Json
  | [] => return j
  | .key k :: rest => do
    let v ← j.getObjVal? k
    jGet v rest
  | .idx i :: rest => do
    match j with
    | .arr xs =>
      if h : i < xs.size then jGet xs[i] rest
      else throw s!"JSON array index {i} out of bounds (size {xs.size})"
    | _ => throw s!"expected JSON array for index {i}"

private def jSet (j : Json) : List JStep → Json → Except String Json
  | [], newVal => return newVal
  | .key k :: rest, newVal => do
    match j with
    | .obj kvs =>
      let cur ← j.getObjVal? k
      let updated ← jSet cur rest newVal
      return Json.mkObj (kvs.toList.map fun (k', v') => if k' == k then (k', updated) else (k', v'))
    | _ => throw s!"expected JSON object for key '{k}'"
  | .idx i :: rest, newVal => do
    match j with
    | .arr xs =>
      if h : i < xs.size then
        let updated ← jSet xs[i] rest newVal
        return Json.arr (xs.set i updated)
      else throw s!"JSON array index {i} out of bounds"
    | _ => throw s!"expected JSON array for index {i}"

private def jObjSet (j : Json) (k : String) (v : Json) : Except String Json :=
  match j with
  | .obj kvs =>
    let has := kvs.contains k
    let base := kvs.toList.map fun (k', v') => if k' == k then (k', v) else (k', v')
    return Json.mkObj (if has then base else base ++ [(k, v)])
  | _ => throw s!"expected JSON object to set key '{k}'"

private def jObjDel (j : Json) (k : String) : Except String Json :=
  match j with
  | .obj kvs =>
    if !kvs.contains k then throw s!"key '{k}' missing from JSON object"
    else return Json.mkObj (kvs.toList.filter fun (k', _) => k' != k)
  | _ => throw s!"expected JSON object to delete key '{k}'"

private def runTool (exe : System.FilePath) (args : Array String) (timeoutSec : Nat := 60) :
    IO (Nat × String × String) := do
  let res ← runTimed {
    cmd := exe.toString
    args := args
    timeoutSec := some timeoutSec
  }
  if res.timedOut then
    throw (IO.userError s!"{exe} timed out after {timeoutSec}s")
  return (res.exitCode, res.stdout, res.stderr)

private def mkInt (v : Int) : Json :=
  Json.mkObj [("integer", Json.mkObj [("value", toJson v)])]

private def mkBaseTy (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", Json.str name)])]

private def mkParen (inner : Json) : Json :=
  Json.mkObj [("paren", Json.mkObj [("inner", inner)])]

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def expectOkResult (report : Json) (label : String) : IO Unit := do
  let res ← IO.ofExcept (report.getObjVal? "result")
  if canonical res != canonical (Json.mkObj [("ok", Json.bool true)]) then
    throw (IO.userError s!"{label}: expected ok=true, got {canonical res}")

private def expectTypeCertError (report : Json) (label : String) : IO Unit := do
  let res ← IO.ofExcept (report.getObjVal? "result")
  let exp := Json.mkObj [
    ("ok", Json.bool false),
    ("error", Json.mkObj [
      ("path", Json.arr #[toJson (0 : Nat), toJson (0 : Nat), toJson (1 : Nat)]),
      ("reason", Json.str "type or certificate check failed")
    ])
  ]
  if canonical res != canonical exp then
    throw (IO.userError s!"{label}: expected {canonical exp}, got {canonical res}")

/-! ## 1. `result-annotations` (all 12 cases) -/

private structure ResultAnnCase where
  name : String
  checkRefinedPath : Option (List JStep)
  mutatePath : List JStep
  expectedOriginal : Json
  mutatedValue : Json

private def fromListBound (sizeOp : String) : Json :=
  let measure (op : String) (idx : Nat) : Json :=
    Json.mkObj [("measure", Json.mkObj [
      ("operation", Json.str op),
      ("argument", Json.mkObj [("var", Json.mkObj [("index", toJson idx)])])
    ])]
  Json.mkObj [("le", Json.mkObj [
    ("left", measure sizeOp 0),
    ("right", measure "listLength" 1)
  ])]

private def resultAnnotationCases : List ResultAnnCase :=
  let returned : List JStep := [.key "last", .key "expr", .key "returnE", .key "inner"]
  let matchP := returned ++ [.key "matchE"]
  let conP := returned ++ [.key "conCall"]
  let genP : List JStep := [.key "lastDiscard", .key "expr", .key "record"]
  let intP : List JStep := [.key "literal", .key "value", .key "integer", .key "value"]
  let eqRightP : List JStep := [.key "refined", .key "predicate", .key "eq", .key "right", .key "integer", .key "value"]
  let withMatchP := [.key "last", .key "expr", .key "withE", .key "body"] ++ matchP
  let lamWithMatchP := returned ++ [.key "call", .key "args", .idx 1, .key "lam", .key "body",
    .key "last", .key "expr", .key "withE", .key "body", .key "last", .key "expr", .key "matchE"]
  let nestedLamMatchP := returned ++ [.key "call", .key "args", .idx 2, .key "lam", .key "body",
    .key "last", .key "expr", .key "withE", .key "body", .key "last", .key "expr", .key "withE",
    .key "body", .key "bind", .key "rest", .key "last", .key "expr", .key "matchE"]
  let strTy := mkBaseTy "String"
  let intTy := mkBaseTy "Integer"
  let unitTy := mkBaseTy "Unit"
  [
    { name := "match-result"
      checkRefinedPath := some (matchP ++ [.key "ret"])
      mutatePath := matchP ++ [.key "arms", .idx 1, .key "mk", .key "body", .key "last", .key "expr"] ++ intP
      expectedOriginal := toJson (1 : Nat), mutatedValue := toJson (2 : Nat) },
    { name := "tail-match-result"
      checkRefinedPath := none
      mutatePath := [.key "last", .key "expr", .key "matchE", .key "ret"]
      expectedOriginal := strTy
      mutatedValue := Json.mkObj [("refined", Json.mkObj [("base", strTy), ("predicate", Json.str "falsity")])] },
    { name := "shadow-binding"
      checkRefinedPath := some [.key "bind", .key "ty"]
      mutatePath := [.key "bind", .key "ty", .key "refined", .key "predicate", .key "eq", .key "right", .key "add", .key "right", .key "integer", .key "value"]
      expectedOriginal := toJson (1 : Nat), mutatedValue := toJson (2 : Nat) },
    { name := "result-constructor"
      checkRefinedPath := some (conP ++ [.key "tys", .idx 0])
      mutatePath := conP ++ [.key "args", .idx 0] ++ intP
      expectedOriginal := toJson (1 : Nat), mutatedValue := toJson (2 : Nat) },
    { name := "pair-constructor"
      checkRefinedPath := some (conP ++ [.key "tys", .idx 0])
      mutatePath := conP ++ [.key "args", .idx 0] ++ intP
      expectedOriginal := toJson (1 : Nat), mutatedValue := toJson (2 : Nat) },
    { name := "generator-record"
      checkRefinedPath := some (genP ++ [.key "tys", .idx 0])
      mutatePath := genP ++ [.key "tys", .idx 0] ++ eqRightP
      expectedOriginal := toJson (1 : Nat), mutatedValue := toJson (2 : Nat) },
    { name := "set-binding"
      checkRefinedPath := some [.key "lastBind", .key "ty"]
      mutatePath := [.key "lastBind", .key "ty", .key "refined", .key "predicate"]
      expectedOriginal := fromListBound "setSize", mutatedValue := Json.str "falsity" },
    { name := "map-binding"
      checkRefinedPath := some [.key "lastBind", .key "ty"]
      mutatePath := [.key "lastBind", .key "ty", .key "refined", .key "predicate"]
      expectedOriginal := fromListBound "mapSize", mutatedValue := Json.str "falsity" },
    { name := "with-result"
      checkRefinedPath := some (withMatchP ++ [.key "ret"])
      mutatePath := withMatchP ++ [.key "ret", .key "refined", .key "predicate", .key "eq", .key "right", .key "var", .key "index"]
      expectedOriginal := toJson (2 : Nat), mutatedValue := toJson (1 : Nat) },
    { name := "with-exiting-match"
      checkRefinedPath := none
      mutatePath := [.key "last", .key "expr", .key "withE", .key "body", .key "last", .key "expr", .key "matchE", .key "ret"]
      expectedOriginal := intTy, mutatedValue := unitTy },
    { name := "lambda-dependent-with"
      checkRefinedPath := some (lamWithMatchP ++ [.key "ret"])
      mutatePath := lamWithMatchP ++ [.key "arms", .idx 0, .key "mk", .key "body", .key "last", .key "expr",
        .key "returnE", .key "ret", .key "refined", .key "predicate", .key "eq", .key "right", .key "var", .key "index"]
      expectedOriginal := toJson (2 : Nat), mutatedValue := toJson (1 : Nat) },
    { name := "lambda-nested-declared"
      checkRefinedPath := some (nestedLamMatchP ++ [.key "ret"])
      mutatePath := nestedLamMatchP ++ [.key "arms", .idx 1, .key "mk", .key "body", .key "last", .key "expr",
        .key "returnE", .key "ret", .key "refined", .key "predicate", .key "eq", .key "right", .key "var", .key "index"]
      expectedOriginal := toJson (4 : Nat), mutatedValue := toJson (3 : Nat) }
  ]

def runResultAnnotations (surfaceCheckBin : System.FilePath) (exportsDir workDir : System.FilePath)
    (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let corpusPath := exportsDir / "annotation-rejections-corpus.json"
  let builtinsPath := exportsDir / "annotation-rejections-builtins.json"
  let stdlibPath := exportsDir / "annotation-rejections-stdlib.json"
  let doc ← readFileStrict corpusPath
  let inputs ← match doc.getObjVal? "inputs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError s!"{corpusPath}: missing inputs")
  let mut caseResults : Array Json := #[]
  for c in resultAnnotationCases do
    -- Locate unique (golden, c.name) input and unique `fixture (` definition
    let matchingInputs := inputs.toList.zipIdx.filter fun (row, _) =>
      (row.getObjValAs? String "group").toOption == some "golden" &&
      (row.getObjValAs? String "name").toOption == some c.name
    let [(item, inpIdx)] := matchingInputs
      | throw (IO.userError s!"result-annotations: expected unique input (golden, {c.name}), found {matchingInputs.length}")
    match item.getObjVal? "excluded" with
    | .ok (.arr xs) =>
      if !xs.isEmpty then throw (IO.userError s!"result-annotations/{c.name}: input is excluded")
    | _ => throw (IO.userError s!"result-annotations/{c.name}: missing excluded array")
    let defs ← match item.getObjVal? "definitions" with
      | .ok (.arr ds) => pure ds
      | _ => throw (IO.userError s!"result-annotations/{c.name}: missing definitions")
    let matchingDefs := defs.toList.zipIdx.filter fun (d, _) =>
      ((d.getObjValAs? String "name").toOption.getD "").startsWith "fixture ("
    let [(_, defIdx)] := matchingDefs
      | throw (IO.userError s!"result-annotations/{c.name}: expected unique 'fixture (' definition, found {matchingDefs.length}")
    let bodyPrefix : List JStep := [
      .key "inputs", .idx inpIdx, .key "definitions", .idx defIdx,
      .key "scope", .key "inScope", .key "surface", .key "body"
    ]
    -- Verify refined annotation presence when required
    if let some refRel := c.checkRefinedPath then
      let typed ← IO.ofExcept (jGet doc (bodyPrefix ++ refRel))
      match typed with
      | .obj kvs =>
        if !kvs.contains "refined" then
          throw (IO.userError s!"result-annotations/{c.name}: expected 'refined' at annotation path, got {canonical typed}")
      | _ => throw (IO.userError s!"result-annotations/{c.name}: annotation path is not an object")
    -- Positive run on original export
    let origRep := workDir / s!"{c.name}-original.json"
    let (rc0, _, err0) ← runTool surfaceCheckBin #[
      corpusPath.toString, builtinsPath.toString, stdlibPath.toString, "golden", c.name, origRep.toString
    ]
    if rc0 != 0 then
      throw (IO.userError s!"result-annotations/{c.name}: original failed (rc={rc0}): {err0}")
    expectOkResult (← readFileStrict origRep) s!"result-annotations/{c.name} original"
    -- Verify pre-mutation equality and write mutated corpus
    let curVal ← IO.ofExcept (jGet doc (bodyPrefix ++ c.mutatePath))
    if canonical curVal != canonical c.expectedOriginal then
      throw (IO.userError s!"result-annotations/{c.name}: pre-mutation value differs: expected {canonical c.expectedOriginal}, got {canonical curVal}")
    let mutatedDoc ← IO.ofExcept (jSet doc (bodyPrefix ++ c.mutatePath) c.mutatedValue)
    let mutPath := workDir / s!"{c.name}-corpus.json"
    writePretty mutPath mutatedDoc
    -- Negative run on mutated export
    let rejRep := workDir / s!"{c.name}-rejected.json"
    let (rc1, _, err1) ← runTool surfaceCheckBin #[
      mutPath.toString, builtinsPath.toString, stdlibPath.toString, "golden", c.name, rejRep.toString
    ]
    if rc1 != 1 then
      throw (IO.userError s!"result-annotations/{c.name}: mutated expected rc=1, got {rc1}: {err1}")
    expectTypeCertError (← readFileStrict rejRep) s!"result-annotations/{c.name} mutated"
    caseResults := caseResults.push (Json.mkObj [
      ("name", Json.str c.name),
      ("originalExit", toJson rc0),
      ("mutatedExit", toJson rc1),
      ("ok", Json.bool true)
    ])
    IO.println s!"{c.name}: original accepted, contradicted annotation rejected"
  if let some out := outReport then
    writePretty out (Json.mkObj [
      ("ok", Json.bool true),
      ("cases", Json.arr caseResults),
      ("passed", toJson caseResults.size)
    ])

/-! ## 2. `named-accessor-range` (`runNamedAccessorRange`, 5 cases) -/

def runNamedAccessorRange (surfaceCheckBin : System.FilePath) (exportsDir workDir : System.FilePath)
    (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let rangedError := Json.mkObj [
    ("ok", Json.bool false),
    ("error", Json.mkObj [
      ("path", Json.arr #[toJson (0 : Nat), toJson (0 : Nat), toJson (1 : Nat)]),
      ("reason", Json.str "declared effect range does not cover the inferred range")
    ])
  ]
  let okRes := Json.mkObj [("ok", Json.bool true)]
  let cases : List (String × String × String × Nat × Json) := [
    ("request-in", "golden", "request-in", 0, okRes),
    ("effects", "effects", "ranged-valid", 0, okRes),
    ("effects", "effects", "ranged-rejected", 1, rangedError),
    ("methods", "golden", "ranged-method-valid", 0, okRes),
    ("methods", "golden", "ranged-method-rejected", 1, rangedError)
  ]
  let mut rows : Array Json := #[]
  for (stem, grp, inp, expCode, expRes) in cases do
    let repPath := workDir / s!"{stem}-{inp}.json"
    let (rc, _, err) ← runTool surfaceCheckBin #[
      (exportsDir / s!"{stem}-corpus.json").toString,
      (exportsDir / s!"{stem}-builtins.json").toString,
      (exportsDir / s!"{stem}-stdlib.json").toString,
      grp, inp, repPath.toString
    ]
    if rc != expCode then
      throw (IO.userError s!"named-accessor-range/{stem}/{inp}: expected exit {expCode}, got {rc}: {err}")
    let rep ← readFileStrict repPath
    let gotRes ← IO.ofExcept (rep.getObjVal? "result")
    if canonical gotRes != canonical expRes then
      throw (IO.userError s!"named-accessor-range/{stem}/{inp}: expected {canonical expRes}, got {canonical gotRes}")
    rows := rows.push (Json.mkObj [
      ("stem", Json.str stem), ("group", Json.str grp), ("input", Json.str inp),
      ("exit", toJson rc), ("result", gotRes)
    ])
  IO.println s!"named-accessor-range: all {rows.size} ranged export cases verified"
  if let some out := outReport then
    writePretty out (Json.mkObj [("ok", Json.bool true), ("cases", Json.arr rows)])

/-! ## 3. `refinement-plain` (`runRefinementPlain`) -/

def runRefinementPlain (desugarDiffBin : System.FilePath) (exportsDir workDir : System.FilePath)
    (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let repPath := workDir / "refinement-plain-report.json"
  let (rc, _, err) ← runTool desugarDiffBin #[
    (exportsDir / "named-programs-corpus.json").toString,
    (exportsDir / "named-programs-builtins.json").toString,
    (exportsDir / "named-programs-stdlib.json").toString,
    repPath.toString
  ] 300
  if rc != 1 then
    throw (IO.userError s!"refinement-plain: expected desugarDiff exit 1, got {rc}: {err}")
  let data ← readFileStrict repPath
  let gDefs ← IO.ofExcept ((← IO.ofExcept (data.getObjVal? "golden")).getObjVal? "definitions")
  let expDefs := Json.mkObj [
    ("matched", toJson (5 : Nat)), ("mismatched", toJson (1 : Nat)),
    ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))
  ]
  if canonical gDefs != canonical expDefs then
    throw (IO.userError s!"refinement-plain: golden.definitions mismatch: got {canonical gDefs}")
  let mismatches ← match data.getObjVal? "mismatches" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "refinement-plain: missing mismatches array")
  if mismatches.size != 1 then
    throw (IO.userError s!"refinement-plain: expected 1 mismatch, got {mismatches.size}")
  let m := mismatches[0]!
  let g ← IO.ofExcept (m.getObjValAs? String "group")
  let inp ← IO.ofExcept (m.getObjValAs? String "input")
  let defn ← IO.ofExcept (m.getObjValAs? String "definition")
  let path ← IO.ofExcept (m.getObjValAs? String "path")
  if g != "golden" || inp != "refinement-check-core.bnt" ||
      defn != "plain (fn:45)" || path != "definition.body.app.callee" then
    throw (IO.userError s!"refinement-plain: unexpected mismatch locus ({g}, {inp}, {defn}, {path})")
  let intTy := mkBaseTy "Integer"
  let errTy := Json.mkObj [("data", Json.mkObj [("name", Json.str "Refinement.CheckError"), ("args", Json.arr #[])])]
  let expCallee := Json.mkObj [("prim", Json.mkObj [
    ("name", Json.str "Refinement.check"),
    ("tys", Json.arr #[intTy, intTy]),
    ("effs", Json.arr #[]),
    ("ranges", Json.arr #[])
  ])]
  let actCallee := Json.mkObj [("lam", Json.mkObj [
    ("names", Json.arr #[Json.str "value"]),
    ("params", Json.arr #[intTy]),
    ("body", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("con", Json.mkObj [
      ("name", Json.str "Result.Ok"),
      ("tys", Json.arr #[intTy, errTy]),
      ("args", Json.arr #[Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]])
    ])])])])
  ])]
  let gotExp ← IO.ofExcept (m.getObjVal? "expected")
  let gotAct ← IO.ofExcept (m.getObjVal? "actual")
  if canonical gotExp != canonical expCallee then
    throw (IO.userError s!"refinement-plain: expected callee differs: {canonical gotExp}")
  if canonical gotAct != canonical actCallee then
    throw (IO.userError s!"refinement-plain: actual callee differs: {canonical gotAct}")
  IO.println "refinement-plain: matched=5, mismatched=1 (plain fn:45 Refinement.check erasure verified)"
  if let some out := outReport then
    writePretty out (Json.mkObj [("ok", Json.bool true), ("report", data)])

/-! ## 4. `at-entry` and `at-runtime` -/

private def atPublicName : String := "Scope.checkPathInAt"

private def atResultJson : Json :=
  Json.mkObj [
    ("owner", Json.str "Result"),
    ("ok", Json.str "Result.Ok"),
    ("error", Json.str "Result.Error"),
    ("errorType", Json.str "Scope.ScopeError")
  ]

private def hasExactKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kvs => kvs.size == keys.length && keys.all (fun k => kvs.contains k)
  | _ => false

/-- Rewrite every exact `app(prim("Scope.checkPathInAt", [], [], [ix]), [bases, pattern, target])` to `checkAt`. -/
private partial def dedicatedAt (j : Json) (occRef : IO.Ref (Array Json)) : IO Json := do
  match j with
  | .arr xs => return Json.arr (← xs.mapM (dedicatedAt · occRef))
  | .obj kvs =>
    let isAtCall := match j.getObjVal? "app" with
      | .ok app =>
        match app.getObjVal? "callee" with
        | .ok callee =>
          match callee.getObjVal? "prim" with
          | .ok prim => (prim.getObjValAs? String "name").toOption == some atPublicName
          | _ => false
        | _ => false
      | _ => false
    if isAtCall then
      let app ← IO.ofExcept (j.getObjVal? "app")
      let callee ← IO.ofExcept (app.getObjVal? "callee")
      let head ← IO.ofExcept (callee.getObjVal? "prim")
      let validShape :=
        hasExactKeys j ["app"] &&
        hasExactKeys app ["callee", "args"] &&
        hasExactKeys callee ["prim"] &&
        hasExactKeys head ["name", "tys", "effs", "ranges"]
      if !validShape then
        throw (IO.userError "At: invalid public call shape")
      let tys ← match head.getObjVal? "tys" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "At: invalid public call shape")
      let effs ← match head.getObjVal? "effs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "At: invalid public call shape")
      let ranges ← match head.getObjVal? "ranges" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "At: invalid public call shape")
      let args ← match app.getObjVal? "args" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "At: invalid public call shape")
      if !tys.isEmpty || !effs.isEmpty || ranges.size != 1 || args.size != 3 then
        throw (IO.userError "At: invalid public call shape")
      let ix := ranges[0]!
      if !(hasExactKeys ix ["fixed"] || hasExactKeys ix ["rvar"]) then
        throw (IO.userError "At: missing static index")
      let res := Json.mkObj [("checkAt", Json.mkObj [
        ("kind", Json.str "path"),
        ("name", Json.str "Scope.PathIn"),
        ("result", atResultJson),
        ("bases", args[0]!),
        ("pattern", args[1]!),
        ("input", args[2]!),
        ("index", ix)
      ])]
      occRef.modify (·.push res)
      return res
    -- Reject bare/unapplied head
    match j.getObjVal? "prim" with
    | .ok prim =>
      if (prim.getObjValAs? String "name").toOption == some atPublicName then
        throw (IO.userError "At: unapplied public head")
    | _ => pure ()
    let newPairs ← kvs.toList.mapM fun (k, v) => return (k, ← dedicatedAt v occRef)
    return Json.mkObj newPairs
  | other => return other

def checkAtPair (delta core : Json) : IO Nat := do
  let occRef ← IO.mkRef (#[] : Array Json)
  let expected ← dedicatedAt delta occRef
  if canonical expected != canonical core then
    throw (IO.userError "At: dedicated core differs (arguments/index/result or surrounding tree)")
  return (← occRef.get).size

/-- Exact 2-index × 11-mutation = 22-rejection self-test. -/
def runAtSelfTest : IO Nat := do
  let indices : List Json := [
    Json.mkObj [("fixed", Json.mkObj [("based", Json.mkObj [
      ("base", Json.str "root"),
      ("pattern", Json.mkObj [("exact", Json.arr #[Json.str "a"])])
    ])])],
    Json.mkObj [("rvar", toJson (1 : Nat))]
  ]
  let mut rows : Nat := 0
  for ix in indices do
    let delta := Json.mkObj [("letIn", Json.mkObj [
      ("bound", Json.mkObj [("app", Json.mkObj [
        ("callee", Json.mkObj [("prim", Json.mkObj [
          ("name", Json.str atPublicName),
          ("tys", Json.arr #[]),
          ("effs", Json.arr #[]),
          ("ranges", Json.arr #[ix])
        ])]),
        ("args", Json.arr #[
          Json.mkObj [("var", Json.mkObj [("index", toJson (2 : Nat))])],
          Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])],
          Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]
        ])
      ])]),
      ("body", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])
    ])]
    let core := Json.mkObj [("letIn", Json.mkObj [
      ("bound", Json.mkObj [("checkAt", Json.mkObj [
        ("kind", Json.str "path"),
        ("name", Json.str "Scope.PathIn"),
        ("result", atResultJson),
        ("bases", Json.mkObj [("var", Json.mkObj [("index", toJson (2 : Nat))])]),
        ("pattern", Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])]),
        ("input", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]),
        ("index", ix)
      ])]),
      ("body", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])
    ])]
    let occ ← checkAtPair delta core
    if occ != 1 then throw (IO.userError s!"At selftest: expected 1 occurrence, got {occ}")
    -- 7 checkAt field mutations
    let checkAtMuts : List (String × Json) := [
      ("index", Json.mkObj [("fixed", Json.str "top")]),
      ("bases", Json.mkObj [("var", Json.mkObj [("index", toJson (9 : Nat))])]),
      ("pattern", Json.mkObj [("var", Json.mkObj [("index", toJson (9 : Nat))])]),
      ("input", Json.mkObj [("var", Json.mkObj [("index", toJson (9 : Nat))])]),
      ("kind", Json.str "other"),
      ("name", Json.str "Scope.Other"),
      ("result", Json.mkObj [("owner", Json.str "Result"), ("ok", Json.str "Result.Ok"),
        ("error", Json.str "Result.Error"), ("errorType", Json.str "Other.Error")])
    ]
    for (field, val) in checkAtMuts do
      let bad ← IO.ofExcept (jSet core [.key "letIn", .key "bound", .key "checkAt", .key field] val)
      let ok ← try let _ ← checkAtPair delta bad; pure true catch _ => pure false
      if ok then throw (IO.userError s!"At selftest: accepted mutated checkAt.{field}")
      rows := rows + 1
    -- 1 surrounding tree mutation
    let badTree ← IO.ofExcept (jSet core [.key "letIn", .key "body"] (Json.mkObj [("var", Json.mkObj [("index", toJson (3 : Nat))])]))
    let okTree ← try let _ ← checkAtPair delta badTree; pure true catch _ => pure false
    if okTree then throw (IO.userError "At selftest: accepted mutated surrounding tree")
    rows := rows + 1
    -- 3 malformed prim mutations (`tys`, `effs`, `ranges`)
    let primMuts : List (String × Json) := [
      ("tys", Json.arr #[mkBaseTy "String"]),
      ("effs", Json.arr #[Json.str "IO"]),
      ("ranges", Json.arr #[])
    ]
    for (field, val) in primMuts do
      let badDelta ← IO.ofExcept (jSet delta [.key "letIn", .key "bound", .key "app", .key "callee", .key "prim", .key field] val)
      let okPrim ← try let _ ← checkAtPair badDelta core; pure true catch _ => pure false
      if okPrim then throw (IO.userError s!"At selftest: accepted malformed prim.{field}")
      rows := rows + 1
  IO.println s!"At selftest: 2 positive indices and {rows} independent rejections verified"
  return rows

private def isNumberedResourceName (s : String) : Bool :=
  if !s.endsWith ":[]" then false
  else
    let numPart := (s.dropEnd 3).toString
    !numPart.isEmpty && numPart.toList.all (fun c => '0' ≤ c && c ≤ '9')

def runAtStage (desugarDiffBin surfaceCheckBin : System.FilePath)
    (exportsDir workDir : System.FilePath) (doSelfTest : Bool)
    (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let mut selfTestRows : Nat := 0
  if doSelfTest then
    selfTestRows ← runAtSelfTest
  let obsJson ← readFileStrict (exportsDir / "rust-observed.json")
  let rows ← match obsJson with
    | .arr xs => pure xs
    | _ => throw (IO.userError s!"{exportsDir}/rust-observed.json must be a top-level JSON array")
  let mut seen : Std.HashSet String := {}
  let mut results : Array Json := #[]
  let mut totalAtOcc : Nat := 0
  for row in rows do
    let name ← IO.ofExcept (row.getObjValAs? String "name")
    let accepted ← IO.ofExcept (row.getObjValAs? Bool "accepted")
    if seen.contains name then
      throw (IO.userError s!"At: duplicate observed case '{name}'")
    seen := seen.insert name
    let folder := exportsDir / name
    let cPath := folder / "named-programs-corpus.json"
    let bPath := folder / "named-programs-builtins.json"
    let sPath := folder / "named-programs-stdlib.json"
    let corpus ← readFileStrict cPath
    if (corpus.getObjValAs? Nat "version").toOption != some 21 then
      throw (IO.userError s!"At/{name}: corpus version != 21")
    let inputs ← match corpus.getObjVal? "inputs" with
      | .ok (.arr xs) => pure xs
      | _ => throw (IO.userError s!"At/{name}: missing inputs")
    if inputs.size != 1 then
      throw (IO.userError s!"At/{name}: expected 1 input, got {inputs.size}")
    let item := inputs[0]!
    if (item.getObjValAs? String "group").toOption != some "golden" ||
        (item.getObjValAs? String "name").toOption != some name then
      throw (IO.userError s!"At/{name}: input identity differs")
    match item.getObjVal? "excluded" with
    | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"At/{name}: excluded non-empty")
    | _ => throw (IO.userError s!"At/{name}: missing excluded")
    let defs ← match item.getObjVal? "definitions" with
      | .ok (.arr ds) => pure ds
      | _ => throw (IO.userError s!"At/{name}: missing definitions")
    if defs.isEmpty then throw (IO.userError s!"At/{name}: empty definitions")
    -- Run real desugarDiff
    let caseWork := workDir / name
    IO.FS.createDirAll caseWork
    let desRepPath := caseWork / "at-desugar-report.json"
    let (dRc, _, dErr) ← runTool desugarDiffBin #[
      cPath.toString, bPath.toString, sPath.toString, desRepPath.toString
    ] 300
    if dRc != 0 then
      throw (IO.userError s!"At/{name}: desugarDiff failed (rc={dRc}): {dErr}")
    let desRep ← readFileStrict desRepPath
    match desRep.getObjVal? "mismatches" with
    | .ok (.arr ms) => if !ms.isEmpty then throw (IO.userError s!"At/{name}: desugarDiff mismatches non-empty")
    | _ => throw (IO.userError s!"At/{name}: desugarDiff report missing mismatches")
    let gDefs ← IO.ofExcept ((← IO.ofExcept (desRep.getObjVal? "golden")).getObjVal? "definitions")
    let expDefs := Json.mkObj [
      ("matched", toJson defs.size), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))
    ]
    if canonical gDefs != canonical expDefs then
      throw (IO.userError s!"At/{name}: desugarDiff golden.definitions mismatch")
    -- Compare at-core.json (top-level JSON array of {name, core})
    let coresJson ← readFileStrict (folder / "at-core.json")
    let cores ← match coresJson with
      | .arr xs => pure xs
      | _ => throw (IO.userError s!"At/{name}: at-core.json must be a top-level JSON array")
    if cores.size != defs.size then
      throw (IO.userError s!"At/{name}: at-core.json length ({cores.size}) != definitions length ({defs.size})")
    let mut caseOcc : Nat := 0
    for i in [:defs.size] do
      let d := defs[i]!
      let act := cores[i]!
      let dName ← IO.ofExcept (d.getObjValAs? String "name")
      let aName ← IO.ofExcept (act.getObjValAs? String "name")
      if dName != aName then
        throw (IO.userError s!"At/{name}: at-core definition name mismatch at {i}: '{dName}' vs '{aName}'")
      let scope ← IO.ofExcept (d.getObjVal? "scope")
      let deltaCore ← match scope with
        | .obj kvs =>
          if kvs.size != 1 then
            throw (IO.userError s!"At/{name}/{dName}: scope must have exactly one key, got {kvs.size}")
          match kvs.get? "inScope" with
          | some sc => IO.ofExcept (sc.getObjVal? "core")
          | none =>
            match kvs.get? "accessor" with
            | some sc => IO.ofExcept (sc.getObjVal? "core")
            | none => throw (IO.userError s!"At/{name}/{dName}: definition not inScope or accessor")
        | _ => throw (IO.userError s!"At/{name}/{dName}: definition scope must be JSON object")
      let actCore ← IO.ofExcept (act.getObjVal? "core")
      let occ ← checkAtPair deltaCore actCore
      caseOcc := caseOcc + occ
    totalAtOcc := totalAtOcc + caseOcc
    -- Special `with-at-value` resource name check (reader accepted, File.Writer rejected)
    if name == "with-at-value" then
      let withOPath : List JStep := [
        .key "inputs", .idx 0, .key "definitions", .idx 0,
        .key "scope", .key "inScope", .key "surface", .key "body",
        .key "bind", .key "rest", .key "last", .key "expr", .key "withE", .key "o"
      ]
      let origO ← IO.ofExcept ((← IO.ofExcept (jGet corpus withOPath)).getStr?)
      if !isNumberedResourceName origO then
        throw (IO.userError s!"At/with-at-value: withE.o '{origO}' does not match ^[0-9]+:\\[\\]$")
      let mutCorpus ← IO.ofExcept (jSet corpus withOPath (Json.str "File.Writer"))
      let negPath := caseWork / "writer.json"
      writePretty negPath mutCorpus
      let rdrRep := caseWork / "reader-report.json"
      let (rRc, _, rErr) ← runTool surfaceCheckBin #[
        cPath.toString, bPath.toString, sPath.toString, "golden", name, rdrRep.toString
      ]
      if rRc != 0 then throw (IO.userError s!"At/with-at-value/reader failed (rc={rRc}): {rErr}")
      expectOkResult (← readFileStrict rdrRep) "At/with-at-value/reader"
      let wrRep := caseWork / "writer-report.json"
      let (wRc, _, wErr) ← runTool surfaceCheckBin #[
        negPath.toString, bPath.toString, sPath.toString, "golden", name, wrRep.toString
      ]
      if wRc != 1 then throw (IO.userError s!"At/with-at-value/writer expected rc=1, got {wRc}: {wErr}")
      expectTypeCertError (← readFileStrict wrRep) "At/with-at-value/writer"
      IO.println "with-at-value: reader accepted, File.Writer rejected"
    results := results.push (Json.mkObj [
      ("name", Json.str name),
      ("accepted", Json.bool accepted),
      ("definitions", toJson defs.size),
      ("atOccurrences", toJson caseOcc)
    ])
  if results.isEmpty || totalAtOcc == 0 then
    throw (IO.userError s!"At: empty results ({results.size}) or zero At occurrences ({totalAtOcc})")
  let reportObj := Json.mkObj [
    ("ok", Json.bool true),
    ("selfTestRejections", toJson selfTestRows),
    ("totalAtOccurrences", toJson totalAtOcc),
    ("cases", Json.arr results)
  ]
  writePretty (workDir / "at-correspondence-report.json") reportObj
  if let some out := outReport then writePretty out reportObj
  IO.println s!"At check passed: {results.size} cases, {totalAtOcc} At occurrences (selfTest={selfTestRows})"

/-! ## 5. `entry-acceptance` -/

/-- Apply the rejection-surface mutations to all 9 rejected entry-acceptance cases (`applyRejectionSurface`). -/
private def applyRejectionSurface (item : Json) (name : String) : Except String Json := do
  match item.getObjVal? "logicCertificates", item.getObjVal? "excluded" with
  | .ok (.arr lcs), .ok (.arr exs) =>
    if !lcs.isEmpty || !exs.isEmpty then
      throw s!"{name}: rejection material must be in scope and start without proofs"
  | _, _ => throw s!"{name}: missing logicCertificates or excluded"
  let defs ← match item.getObjVal? "definitions" with
    | .ok (.arr ds) => pure ds
    | _ => throw s!"{name}: missing definitions"
  let mut byLabel : Std.HashMap String Nat := {}
  for i in [:defs.size] do
    let dName ← defs[i]!.getObjValAs? String "name"
    match dName.splitOn " (fn:" with
    | label :: _ :: _ =>
      if byLabel.contains label then throw s!"{name}: duplicate definition label '{label}'"
      byLabel := byLabel.insert label i
    | _ => throw s!"{name}: invalid definition name '{dName}'"
  let defInScope (idx : Nat) : List JStep := [.key "definitions", .idx idx, .key "scope", .key "inScope"]

  if name == "list-at-paren-head" || name == "list-at-nested" ||
      name == "list-at-outside" || name == "list-at-indirect" then
    if defs.size != 1 then throw s!"{name}: expected 1 definition"
    let base := defInScope 0 ++ [.key "surface", .key "body"]
    let callP := base ++ [.key "bind", .key "expr", .key "call"]
    let labels ← jGet item (callP ++ [.key "labels"])
    let arg1 ← jGet item (callP ++ [.key "args", .idx 1])
    let expLabels := Json.arr #[Json.str "xs", Json.str "i"]
    let expArg1 := Json.mkObj [("literal", Json.mkObj [("value", mkInt 1)])]
    if canonical labels != canonical expLabels || canonical arg1 != canonical expArg1 then
      throw s!"{name}: altered List.at control"
    if name == "list-at-paren-head" then
      let callee ← jGet item (callP ++ [.key "callee"])
      jSet item (callP ++ [.key "callee"]) (mkParen callee)
    else if name == "list-at-nested" then
      let callee ← jGet item (callP ++ [.key "callee"])
      let arg0 ← jGet item (callP ++ [.key "args", .idx 0])
      let it1 ← jSet item (callP ++ [.key "callee"]) (mkParen (mkParen (mkParen callee)))
      jSet it1 (callP ++ [.key "args", .idx 0]) (mkParen arg0)
    else if name == "list-at-outside" then
      jSet item (callP ++ [.key "args", .idx 1]) (Json.mkObj [("literal", Json.mkObj [("value", mkInt 2)])])
    else
      -- list-at-indirect
      let head ← jGet item (callP ++ [.key "callee"])
      let intTy := mkBaseTy "Integer"
      let idxVar := Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]
      let lenM := Json.mkObj [("measure", Json.mkObj [
        ("operation", Json.str "listLength"),
        ("argument", Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])])
      ])]
      let posTy := Json.mkObj [("refined", Json.mkObj [
        ("base", intTy),
        ("predicate", Json.mkObj [("and", Json.mkObj [
          ("left", Json.mkObj [("le", Json.mkObj [("left", mkInt 0), ("right", idxVar)])]),
          ("right", Json.mkObj [("lt", Json.mkObj [("left", idxVar), ("right", lenM)])])
        ])])
      ])]
      let depTy := Json.mkObj [("dependentFn", Json.mkObj [
        ("names", Json.arr #[Json.str "xs", Json.str "i"]),
        ("params", Json.arr #[Json.mkObj [("list", Json.mkObj [("elem", intTy)])], posTy]),
        ("ret", intTy),
        ("eff", Json.arr #[])
      ])]
      let it1 ← jSet item (callP ++ [.key "callee"]) (Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])
      let body1 ← jGet it1 base
      let wrapped := Json.mkObj [("bind", Json.mkObj [
        ("expr", head), ("ty", depTy), ("shadow", Json.bool false), ("rest", body1)
      ])]
      jSet it1 base wrapped
  else if name == "length-paren-head" || name == "contravariant-paren-head" then
    let some idx := byLabel["main"]? | throw s!"{name}: missing 'main'"
    let p := defInScope idx ++ [.key "surface", .key "body", .key "last", .key "expr", .key "call", .key "callee"]
    let callee ← jGet item p
    jSet item p (mkParen callee)
  else if name == "argument-paren-bad" then
    let some idx := byLabel["use"]? | throw s!"{name}: missing 'use'"
    let argsP := defInScope idx ++ [.key "surface", .key "body", .key "last", .key "expr", .key "call", .key "args"]
    let local0 := Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]
    let a0 ← jGet item (argsP ++ [.idx 0])
    let a1Lhs ← jGet item (argsP ++ [.idx 1, .key "binary", .key "lhs"])
    let a1Op ← (← jGet item (argsP ++ [.idx 1, .key "binary", .key "op"])).getStr?
    if canonical a0 != canonical (mkParen local0) || canonical a1Lhs != canonical local0 || a1Op != "sub" then
      throw s!"{name}: altered scalar control"
    jSet item (argsP ++ [.idx 1]) local0
  else if name == "contravariant-value-bad" then
    let some idx := byLabel["probe"]? | throw s!"{name}: missing 'probe'"
    let rightP := defInScope idx ++ [.key "surface", .key "header", .key "params", .idx 2,
      .key "fn", .key "params", .idx 0, .key "refined", .key "predicate", .key "lt", .key "right"]
    let limit := Json.mkObj [("var", Json.mkObj [("index", toJson (2 : Nat))])]
    let cur ← jGet item rightP
    if canonical cur != canonical limit then throw s!"{name}: altered callback control"
    jSet item rightP (Json.mkObj [("add", Json.mkObj [("left", limit), ("right", mkInt (-1))])])
  else if name == "mixed-lambda-plain" then
    let some zIdx := byLabel["zero"]? | throw s!"{name}: missing 'zero'"
    let some mIdx := byLabel["main"]? | throw s!"{name}: missing 'main'"
    let intTy := mkBaseTy "Integer"
    let it1 ← jSet item (defInScope zIdx ++ [.key "surface", .key "header", .key "ret"]) intTy
    let it2 ← jSet it1 (defInScope zIdx ++ [.key "core", .key "header", .key "ret"]) intTy
    jSet it2 (defInScope mIdx ++ [.key "surface", .key "body", .key "last", .key "expr", .key "call",
      .key "args", .idx 1, .key "lam", .key "params"]) (Json.arr #[intTy])
  else
    throw s!"{name}: no independent rejection surface"

/-- Verify changed-premise tamper rejection on `argument-bare` (`runChangedPremiseCheck`). -/
private def runChangedPremiseCheck (surfaceCheckBin : System.FilePath)
    (cPath bPath sPath : System.FilePath) (capturedDir outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let qDoc ← readFileStrict (capturedDir / "queries-0" / "queries.json")
  let respDoc ← readFileStrict (capturedDir / "responses-1-0.json")
  let resps ← match respDoc.getObjVal? "responses" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "changed_premise: missing responses")
  let provedList := resps.filter fun r => (r.getObjValAs? String "status").toOption == some "proved"
  if provedList.size != 1 then
    throw (IO.userError s!"changed_premise: expected 1 proved response, got {provedList.size}")
  let proved := provedList[0]!
  let idKey (r : Json) : Except String String := do
    return canonical (Json.arr #[← r.getObjVal? "path", ← r.getObjVal? "index", ← r.getObjVal? "candidate"])
  let targetId ← IO.ofExcept (idKey proved)
  let qRows ← match qDoc.getObjVal? "queryRows" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "changed_premise: missing queryRows")
  let matching := qRows.toList.zipIdx.filter fun (row, _) => (idKey row).toOption == some targetId
  let [(obRow, obIdx)] := matching
    | throw (IO.userError s!"changed_premise: expected 1 matching obligation, got {matching.length}")
  let prems ← match obRow.getObjVal? "premises" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError "changed_premise: missing premises")
  let eqMatching := prems.toList.zipIdx.filter fun (p, _) => match p with | .obj kvs => kvs.contains "eq" | _ => false
  let [(_, eqIdx)] := eqMatching
    | throw (IO.userError s!"changed_premise: expected 1 eq premise, got {eqMatching.length}")
  let argPath : List JStep := [
    .key "queryRows", .idx obIdx, .key "premises", .idx eqIdx,
    .key "eq", .key "right", .key "add", .key "right", .key "neg", .key "argument"
  ]
  let curArg ← IO.ofExcept (jGet qDoc argPath)
  if canonical curArg != canonical (mkInt 1) then
    throw (IO.userError s!"changed_premise: unexpected premise argument {canonical curArg}")
  let tamperedQ ← IO.ofExcept (jSet qDoc (argPath ++ [.key "integer", .key "value"]) (toJson (2 : Nat)))
  let qOut := outDir / "query.json"
  let rOut := outDir / "response.json"
  let idxOut := outDir / "index.json"
  writePretty qOut tamperedQ
  let qRef ← makeArtifactRef outDir qOut
  let qSha ← IO.ofExcept (qRef.getObjValAs? String "sha256")
  let tamperedResp ← IO.ofExcept (jObjSet respDoc "queriesSha256" (Json.str qSha))
  writePretty rOut tamperedResp
  let rRef ← makeArtifactRef outDir rOut
  let basis ← IO.ofExcept (qDoc.getObjVal? "basis")
  writePretty idxOut (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("runs", Json.arr #[Json.mkObj [
      ("basis", basis),
      ("rounds", Json.arr #[Json.mkObj [
        ("round", toJson (1 : Nat)), ("queries", qRef), ("responses", rRef)
      ]])
    ]])
  ])
  let repOut := outDir / "report.json"
  let (rc, _, err) ← runTool surfaceCheckBin #[
    cPath.toString, bPath.toString, sPath.toString, "entry-acceptance", "argument-bare",
    repOut.toString, "--read-answers", idxOut.toString,
    "--write-queries", (outDir / "queries").toString,
    "--write-certificates", (outDir / "certificates").toString,
    "--proof-multiplier", "10", "--proof-steps", "100000"
  ]
  let rep ← readFileStrict repOut
  let pe ← IO.ofExcept (rep.getObjVal? "proofExchange")
  let stage ← IO.ofExcept (pe.getObjValAs? String "stage")
  let reason ← IO.ofExcept (pe.getObjValAs? String "reason")
  if rc != 1 || stage != "failed" || reason != "round 1: recorded queries differ from the recalculated query document" then
    throw (IO.userError s!"changed_premise failed: rc={rc}, stage={stage}, reason={reason}, stderr={err}")
  IO.println "entry-acceptance: changed_premise tamper check rejected as expected"

/-- Full `entry-acceptance` stage: 15 required + 2 controls + 4 extra accepted + the changed-premise check. -/
def runEntryAcceptance (bins : BinPaths) (exportsDir : System.FilePath)
    (casesJsonPath controlsJsonPath : System.FilePath) (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let reqDoc ← readFileStrict casesJsonPath
  let ctlDoc ← readFileStrict controlsJsonPath
  let reqArr ← match reqDoc with | .arr xs => pure xs | _ => throw (IO.userError "cases.json must be array")
  let ctlArr ← match ctlDoc with | .arr xs => pure xs | _ => throw (IO.userError "controls.json must be array")
  if reqArr.size != 15 || ctlArr.size != 2 then
    throw (IO.userError s!"entry-acceptance: expected 15 cases + 2 controls, got {reqArr.size} + {ctlArr.size}")
  let expectedRows := reqArr ++ ctlArr
  let obsDoc ← readFileStrict (exportsDir / "rust-observed.json")
  let obsArr ← match obsDoc with | .arr xs => pure xs | _ => throw (IO.userError "rust-observed.json must be array")
  if obsArr.size != expectedRows.size then
    throw (IO.userError s!"entry-acceptance: observed count ({obsArr.size}) != expected ({expectedRows.size})")

  let mut results : List (String × Json) := []
  let mut assessments : List (String × Json) := []
  let mut matchedCnt : Nat := 0
  let mut expRejCnt : Nat := 0
  for i in [:expectedRows.size] do
    let want := expectedRows[i]!
    let got := obsArr[i]!
    let key ← IO.ofExcept (want.getObjVal? "key")
    let gKey ← IO.ofExcept (got.getObjVal? "key")
    if canonical key != canonical gKey then
      throw (IO.userError s!"entry-acceptance: key order mismatch at index {i}")
    let grp ← IO.ofExcept (key.getObjValAs? String "group")
    let name ← IO.ofExcept (key.getObjValAs? String "input")
    let wantRust ← IO.ofExcept (want.getObjVal? "rust")
    let wantLean ← IO.ofExcept (want.getObjVal? "lean")
    let wantComp ← IO.ofExcept (want.getObjValAs? String "comparison")
    let rustStatus ← IO.ofExcept (wantRust.getObjValAs? String "status")
    let leanStatus ← IO.ofExcept (wantLean.getObjValAs? String "status")
    let expectedComp := if rustStatus == "accepted" then "matched" else "expectedRejection"
    if leanStatus != rustStatus || wantComp != expectedComp then
      throw (IO.userError s!"entry-acceptance/{name}: inconsistent expectation")
    let rejected := rustStatus == "rejected"
    let expOrigin := if rejected then "counterpart" else "original"
    if canonical (← IO.ofExcept (got.getObjVal? "rust")) != canonical wantRust ||
        (got.getObjValAs? String "origin").toOption != some expOrigin then
      throw (IO.userError s!"entry-acceptance/{name}: Rust result or material origin differs")
    if (got.getObjVal? "exportFailure").toOption != some Json.null then
      throw (IO.userError s!"entry-acceptance/{name}: exportFailure is non-null")
    let origC := exportsDir / name / "named-programs-corpus.json"
    let bPath := exportsDir / name / "named-programs-builtins.json"
    let sPath := exportsDir / name / "named-programs-stdlib.json"
    -- Validate versions and single input identity
    let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
    let tVer ← IO.ofExcept (exchangeVersionForRole "table")
    for (p, ver) in [(origC, cVer), (bPath, tVer), (sPath, tVer)] do
      let d ← readFileStrict p
      if (d.getObjValAs? Nat "version").toOption != some ver then
        throw (IO.userError s!"entry-acceptance/{name}: {p} version != {ver}")
      let inps ← match d.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"entry-acceptance/{name}: missing inputs")
      if inps.size != 1 || (inps[0]!.getObjValAs? String "group").toOption != some grp ||
          (inps[0]!.getObjValAs? String "name").toOption != some name then
        throw (IO.userError s!"entry-acceptance/{name}: identity mismatch in {p}")
    let mut cPath := origC
    if rejected then
      let cDoc ← readFileStrict origC
      let item0 ← IO.ofExcept (jGet cDoc [.key "inputs", .idx 0])
      let mutItem ← IO.ofExcept (applyRejectionSurface item0 name)
      let mutDoc ← IO.ofExcept (jSet cDoc [.key "inputs", .idx 0] mutItem)
      let matDir := outDir / "materials" / name
      IO.FS.createDirAll matDir
      cPath := matDir / "named-programs-corpus.json"
      writePretty cPath mutDoc
    let caseDir := outDir / name
    IO.FS.createDirAll caseDir
    let checkEntryReport (rep : Json) (expGrp expName : String) : IO Unit := do
      if (rep.getObjValAs? String "group").toOption != some expGrp ||
          (rep.getObjValAs? String "input").toOption != some expName ||
          (rep.getObjVal? "definition").toOption != some Json.null then
        throw (IO.userError s!"entry-acceptance/{expName}: wrong surfaceCheck row")
      match rep.getObjVal? "unknownBuiltins" with
      | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"entry-acceptance/{expName}: unknownBuiltins non-empty")
      | _ => throw (IO.userError s!"entry-acceptance/{expName}: missing unknownBuiltins")
      if (rep.getObjValAs? Nat "definitions").toOption.getD 0 == 0 then
        throw (IO.userError s!"entry-acceptance/{expName}: definitions == 0")
    let checkAcceptedEntryExchange (rep : Json) (expGrp expName : String) : IO Unit := do
      checkEntryReport rep expGrp expName
      expectOkResult rep s!"entry-acceptance/{expName}"
      let pe ← IO.ofExcept (rep.getObjVal? "proofExchange")
      let basis ← IO.ofExcept (pe.getObjVal? "basis")
      let entry ← IO.ofExcept (basis.getObjVal? "entry")
      if canonical entry != canonical originalEntryJson then
        throw (IO.userError s!"entry-acceptance/{expName}: basis.entry differs: {canonical entry}")
      match pe.getObjVal? "observations" with
      | .ok (.arr obs) =>
        for o in obs do
          if (o.getObjValAs? String "status").toOption == some "rejectedCertificate" then
            throw (IO.userError s!"entry-acceptance/{expName}: rejectedCertificate found in observations")
      | _ => throw (IO.userError s!"entry-acceptance/{expName}: proofExchange missing observations")
    if rejected then
      let repPath := caseDir / "original.json"
      let (rc, _, err) ← runTool bins.surfaceCheck #[
        cPath.toString, bPath.toString, sPath.toString, grp, name, repPath.toString
      ]
      let rep ← readFileStrict repPath
      checkEntryReport rep grp name
      let res ← IO.ofExcept (rep.getObjVal? "result")
      let expReason ← IO.ofExcept (wantLean.getObjVal? "reason")
      let expPath ← IO.ofExcept (wantLean.getObjVal? "path")
      let expErr := Json.mkObj [
        ("ok", Json.bool false),
        ("error", Json.mkObj [("path", expPath), ("reason", expReason)])
      ]
      if rc != 1 || canonical res != canonical expErr then
        throw (IO.userError s!"entry-acceptance/{name}: expected rejection rc=1 {canonical expErr}, got rc={rc} {canonical res} ({err})")
      expRejCnt := expRejCnt + 1
      results := results ++ [(name, Json.arr #[Json.str "expectedRejection", Json.null])]
    else
      let cyc ← runProofCycle bins caseDir cPath bPath sPath grp name { independent := false } false #[]
      if cyc.exitCode != 0 then
        throw (IO.userError s!"entry-acceptance/{name}: accepted case failed with rc={cyc.exitCode}")
      checkAcceptedEntryExchange cyc.finalReport grp name
      if name == "argument-bare" then
        runChangedPremiseCheck bins.surfaceCheck cPath bPath sPath caseDir (outDir / "changed-premise")
      matchedCnt := matchedCnt + 1
      results := results ++ [(name, Json.arr #[Json.str "matched", Json.null])]
      assessments := assessments ++ [(name, Json.arr (cyc.runs.map (·.assessment)))]

  -- 4 extra-accepted variants
  let extraAccepted : List String := [
    "mixed-lambda-bounds", "mixed-lambda-nonconstant",
    "mixed-lambda-list-parameter", "contravariant-open-range-forward"
  ]
  for name in extraAccepted do
    let cPath := exportsDir / name / "named-programs-corpus.json"
    let bPath := exportsDir / name / "named-programs-builtins.json"
    let sPath := exportsDir / name / "named-programs-stdlib.json"
    let cyc ← runProofCycle bins (outDir / name) cPath bPath sPath "entry-acceptance" name { independent := false } false #[]
    if cyc.exitCode != 0 then
      throw (IO.userError s!"entry-acceptance/{name}: extra accepted case failed with rc={cyc.exitCode}")
    if (cyc.finalReport.getObjValAs? String "group").toOption != some "entry-acceptance" ||
        (cyc.finalReport.getObjValAs? String "input").toOption != some name ||
        (cyc.finalReport.getObjVal? "definition").toOption != some Json.null then
      throw (IO.userError s!"entry-acceptance/{name}: wrong surfaceCheck row")
    match cyc.finalReport.getObjVal? "unknownBuiltins" with
    | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"entry-acceptance/{name}: unknownBuiltins non-empty")
    | _ => throw (IO.userError s!"entry-acceptance/{name}: missing unknownBuiltins")
    if (cyc.finalReport.getObjValAs? Nat "definitions").toOption.getD 0 == 0 then
      throw (IO.userError s!"entry-acceptance/{name}: definitions == 0")
    expectOkResult cyc.finalReport s!"entry-acceptance/{name}"
    let pe ← IO.ofExcept (cyc.finalReport.getObjVal? "proofExchange")
    let basis ← IO.ofExcept (pe.getObjVal? "basis")
    let entry ← IO.ofExcept (basis.getObjVal? "entry")
    if canonical entry != canonical originalEntryJson then
      throw (IO.userError s!"entry-acceptance/{name}: basis.entry differs: {canonical entry}")
    match pe.getObjVal? "observations" with
    | .ok (.arr obs) =>
      for o in obs do
        if (o.getObjValAs? String "status").toOption == some "rejectedCertificate" then
          throw (IO.userError s!"entry-acceptance/{name}: rejectedCertificate found in observations")
    | _ => throw (IO.userError s!"entry-acceptance/{name}: proofExchange missing observations")
    matchedCnt := matchedCnt + 1
    results := results ++ [(name, Json.arr #[Json.str "matched", Json.null])]
    assessments := assessments ++ [(name, Json.arr (cyc.runs.map (·.assessment)))]

  writePretty (outDir / "result.json") (Json.mkObj results)
  writePretty (outDir / "assessments.json") (Json.mkObj assessments)
  IO.println s!"entry-acceptance: {matchedCnt} matched, {expRejCnt} expectedRejection (21/21 cases + changed_premise verified)"

/-! ## 6. `batch5` (8 suites + full Rust-output comparison) -/

structure SixToolBins where
  desugarDiff : System.FilePath
  builtinCheck : System.FilePath
  coverageDiff : System.FilePath
  coverageProgramDiff : System.FilePath
  surfaceCheck : System.FilePath
  surfaceCheckAll : System.FilePath

private def runSixTool (bins : SixToolBins) (tool : String) (dir : System.FilePath)
    (outPath : System.FilePath) (selGroup : Option String := none) (selInput : Option String := none)
    (selDef : Option String := none) : IO (Nat × String × String × Option Json) := do
  let (exe, args) : (System.FilePath × Array String) := match tool with
    | "desugarDiff" => (bins.desugarDiff, #[
        (dir / "corpus.json").toString, (dir / "builtins.json").toString, (dir / "stdlib.json").toString, outPath.toString])
    | "builtinCheck" => (bins.builtinCheck, #[
        (dir / "corpus.json").toString, (dir / "builtins.json").toString, (dir / "stdlib.json").toString, outPath.toString])
    | "coverageDiff" => (bins.coverageDiff, #[
        (dir / "coverage.json").toString, outPath.toString])
    | "coverageProgramDiff" => (bins.coverageProgramDiff, #[
        (dir / "coverage-program.json").toString, (dir / "builtins.json").toString, outPath.toString])
    | "surfaceCheck" =>
      let g := selGroup.getD "golden"
      let inp := selInput.getD "independent-batch5"
      let base := #[
        (dir / "corpus.json").toString, (dir / "builtins.json").toString, (dir / "stdlib.json").toString,
        g, inp, outPath.toString
      ]
      let args' := match selDef with | some d => base ++ #[d, "2"] | none => base
      (bins.surfaceCheck, args')
    | _ => (bins.surfaceCheckAll, #[
        (dir / "corpus.json").toString, (dir / "builtins.json").toString, (dir / "stdlib.json").toString, outPath.toString])
  let (rc, out, err) ← runTool exe args 120
  let rep? ← if (← outPath.pathExists) then pure (some (← readFileStrict outPath)) else pure none
  return (rc, out, err, rep?)

private def writeFixtureBundle (dir : System.FilePath) (files : Std.HashMap String Json) : IO Unit := do
  IO.FS.createDirAll dir
  for (k, v) in files.toArray do
    writePretty (dir / s!"{k}.json") v

private partial def countBatch5Interpolations (j : Json) : (Nat × Nat × Nat) :=
  match j with
  | .arr xs => xs.foldl (fun (f, fs, s) x =>
      let (f', fs', s') := countBatch5Interpolations x
      (f + f', fs + fs', s + s')) (0, 0, 0)
  | .obj kvs =>
    let own := match j.getObjVal? "interpolation" with
      | .ok node =>
        match node.getObjVal? "parts" with
        | .ok (.arr parts) =>
          parts.foldl (fun (f, fs, s) p =>
            if p == Json.str "stringExpr" then (f, fs, s + 1)
            else match p.getObjVal? "formatted" with
              | .ok fmt =>
                let isStr := match fmt.getObjVal? "ty" with
                  | .ok ty => canonical ty == canonical (mkBaseTy "String")
                  | _ => false
                (f + 1, fs + (if isStr then 1 else 0), s)
              | _ => (f, fs, s)) (0, 0, 0)
        | _ => (0, 0, 0)
      | _ => (0, 0, 0)
    kvs.toArray.foldl (fun (f, fs, s) (_, v) =>
      let (f', fs', s') := countBatch5Interpolations v
      (f + f', fs + fs', s + s')) own
  | _ => (0, 0, 0)

def runBatch5 (formalRoot : System.FilePath) (bins : SixToolBins)
    (rustDir workDir : System.FilePath) (outReport : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll workDir
  let fixDir := formalRoot / "tests" / "batch5-exchange"
  let roleNames := ["corpus", "builtins", "stdlib", "coverage", "coverage-program"]
  let mut baseData : Std.HashMap String Json := {}
  for r in roleNames do
    baseData := baseData.insert r (← readFileStrict (fixDir / s!"{r}.json"))

  let runMut (tag : String) (tool : String) (mutMap : Std.HashMap String Json)
      (selDef : Option String := none) : IO (Nat × String × String × Option Json) := do
    let sub := workDir / "unit" / tag
    writeFixtureBundle sub mutMap
    runSixTool bins tool sub (sub / s!"{tool}-report.json") (some "golden") (some "independent-batch5") selDef

  let interpPath (idx : Nat) : List JStep := [
    .key "inputs", .idx 0, .key "definitions", .idx idx, .key "scope", .key "inScope",
    .key "surface", .key "body", .key "last", .key "expr", .key "returnE", .key "inner", .key "interpolation"
  ]
  let specPath (idx : Nat) : List JStep := interpPath idx ++ [.key "parts", .idx 1, .key "formatted", .key "spec"]

  -- Part 1: All 8 suites
  let mut unitChecks : Nat := 0

  -- 1. Six entries (one per tool)
  for tool in ["desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"] do
    let (rc, out, err, rep?) ← runMut s!"six-{tool}" tool baseData
    if rc != 0 then throw (IO.userError s!"batch5/test_six_entries/{tool}: rc={rc} {err} {out}")
    let some rep := rep? | throw (IO.userError s!"batch5/test_six_entries/{tool}: missing report")
    if tool == "desugarDiff" then
      let gDefs ← IO.ofExcept ((← IO.ofExcept (rep.getObjVal? "golden")).getObjVal? "definitions")
      let exp := Json.mkObj [("matched", toJson (29 : Nat)), ("mismatched", toJson (0 : Nat)),
        ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
      if canonical gDefs != canonical exp || (rep.getObjVal? "mismatches").toOption != some (Json.arr #[]) then
        throw (IO.userError "batch5/test_six_entries/desugarDiff mismatch")
    else if tool == "builtinCheck" then
      if (rep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
          (rep.getObjValAs? Nat "summaryMismatchCount").toOption != some 0 then
        throw (IO.userError "batch5/test_six_entries/builtinCheck mismatch")
    else if tool == "coverageDiff" || tool == "coverageProgramDiff" then
      if (rep.getObjValAs? Nat "matched").toOption != some 1 ||
          (rep.getObjValAs? Nat "mismatched").toOption != some 0 ||
          (rep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
        throw (IO.userError s!"batch5/test_six_entries/{tool} mismatch")
    else if tool == "surfaceCheck" then
      expectOkResult rep "batch5/test_six_entries/surfaceCheck"
    else
      let expC := Json.mkObj [("matched", toJson (29 : Nat)), ("mismatched", toJson (0 : Nat)),
        ("outOfScope", toJson (0 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)),
        ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]
      if canonical (← IO.ofExcept (rep.getObjVal? "counts")) != canonical expC ||
          (rep.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
        throw (IO.userError "batch5/test_six_entries/surfaceCheckAll mismatch")
    unitChecks := unitChecks + 1

  -- 2. Invalid specs and types (16 spec mutations + 6 formatted interpolation mutations)
  let invalidSpecs : List (List (String × Json) × String) := [
    ([("width", toJson (0 : Nat))], "invalid format"),
    ([("width", toJson (65536 : Nat))], "invalid format"),
    ([("precision", toJson (29 : Nat)), ("kind", Json.str "f")], "invalid format"),
    ([("precision", toJson (0 : Nat))], "invalid format"),
    ([("width", Json.null)], "invalid format"),
    ([("align", Json.str "left"), ("width", Json.null)], "invalid format"),
    ([("align", Json.str "right"), ("zero", Json.bool true)], "invalid format"),
    ([("alternate", Json.bool true)], "invalid format"),
    ([("kind", Json.str "f")], "invalid format"),
    ([("kind", Json.str "s")], "invalid format"),
    ([("kind", Json.str "c")], "invalid format"),
    ([("kind", Json.str "unknown")], "invalid format"),
    ([("align", Json.str "unknown")], "invalid format"),
    ([("sign", Json.str "unknown")], "invalid format"),
    ([("width", toJson (-1 : Int))], "Nat"),
    ([("precision", toJson (-1 : Int)), ("kind", Json.str "f")], "Nat")
  ]
  let mut idxN : Nat := 0
  for (updates, expSub) in invalidSpecs do
    let mut c := baseData["corpus"]!
    let mut sp ← IO.ofExcept (jGet c (specPath 0))
    for (k, v) in updates do sp ← IO.ofExcept (jObjSet sp k v)
    c ← IO.ofExcept (jSet c (specPath 0) sp)
    let (rc, _, err, _) ← runMut s!"inv-spec-{idxN}" "surfaceCheck" (baseData.insert "corpus" c)
    if rc != 2 || !hasSubstr err expSub then
      throw (IO.userError s!"batch5/inv-spec-{idxN}: expected rc=2 '{expSub}', got rc={rc} stderr='{err}'")
    idxN := idxN + 1; unitChecks := unitChecks + 1

  let invalidFmtCases : List (Nat × List (String × Json) × Option Json) := [
    (0, [("width", Json.null)], none),
    (11, [("sign", Json.str "plus")], none),
    (13, [("zero", Json.bool true)], none),
    (0, [], some (mkBaseTy "Unit")),
    (0, [], some (Json.mkObj [("tvar", Json.mkObj [("index", toJson (0 : Nat))])])),
    (0, [], some (Json.mkObj [("list", Json.mkObj [("elem", mkBaseTy "Integer")])]))
  ]
  idxN := 0
  for (defIdx, updates, tyOpt) in invalidFmtCases do
    let mut c := baseData["corpus"]!
    let mut sp ← IO.ofExcept (jGet c (specPath defIdx))
    for (k, v) in updates do sp ← IO.ofExcept (jObjSet sp k v)
    c ← IO.ofExcept (jSet c (specPath defIdx) sp)
    if let some ty := tyOpt then
      c ← IO.ofExcept (jSet c (interpPath defIdx ++ [.key "parts", .idx 1, .key "formatted", .key "ty"]) ty)
    let (rc, _, err, _) ← runMut s!"inv-fmt-{idxN}" "surfaceCheck" (baseData.insert "corpus" c)
    if rc != 2 || !hasSubstr err "invalid formatted interpolation" then
      throw (IO.userError s!"batch5/inv-fmt-{idxN}: expected rc=2 'invalid formatted interpolation', got rc={rc} stderr='{err}'")
    idxN := idxN + 1; unitChecks := unitChecks + 1

  -- 3. Required fields (8 spec keys + 4 part keys)
  for k in ["kind", "align", "sign", "alternate", "zero", "width", "precision", "extra"] do
    let mut c := baseData["corpus"]!
    let sp ← IO.ofExcept (jGet c (specPath 0))
    let sp' ← IO.ofExcept (if k == "extra" then jObjSet sp "extra" Json.null else jObjDel sp k)
    c ← IO.ofExcept (jSet c (specPath 0) sp')
    let (rc, _, err, _) ← runMut s!"req-spec-{k}" "surfaceCheck" (baseData.insert "corpus" c)
    if rc != 2 || !hasSubstr err "format spec field" then
      throw (IO.userError s!"batch5/req-spec-{k}: expected rc=2 'format spec field', got rc={rc} stderr='{err}'")
    unitChecks := unitChecks + 1

  for k in ["ty", "spec", "extra", "ambiguous"] do
    let mut c := baseData["corpus"]!
    let partP := interpPath 0 ++ [.key "parts", .idx 1]
    let part ← IO.ofExcept (jGet c partP)
    let part' ← IO.ofExcept (
      if k == "ambiguous" then jObjSet part "stringExpr" Json.null
      else do
        let fmt ← part.getObjVal? "formatted"
        let fmt' ← if k == "extra" then jObjSet fmt "extra" Json.null else jObjDel fmt k
        jObjSet part "formatted" fmt'
    )
    c ← IO.ofExcept (jSet c partP part')
    let (rc, _, _, _) ← runMut s!"req-part-{k}" "surfaceCheck" (baseData.insert "corpus" c)
    if rc != 2 then
      throw (IO.userError s!"batch5/req-part-{k}: expected rc=2, got {rc}")
    unitChecks := unitChecks + 1

  -- 4. Counts and direct head (3 mutations)
  for tag in ["expression", "converter", "indirect"] do
    let mut c := baseData["corpus"]!
    let (p, val, expSub) :=
      if tag == "expression" then (interpPath 0 ++ [.key "es"], Json.arr #[], "count mismatch")
      else if tag == "converter" then (interpPath 0 ++ [.key "converters"], Json.arr #[], "count mismatch")
      else (interpPath 0 ++ [.key "converters"], Json.arr #[Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]], "indirect interpolation converter")
    c ← IO.ofExcept (jSet c p val)
    let (rc, _, err, _) ← runMut s!"head-{tag}" "surfaceCheck" (baseData.insert "corpus" c)
    if rc != 2 || !hasSubstr err expSub then
      throw (IO.userError s!"batch5/head-{tag}: expected rc=2 '{expSub}', got rc={rc} stderr='{err}'")
    unitChecks := unitChecks + 1

  -- 5. Formatted head identity and membership (5 mutations on fn:500)
  for tag in ["wrong-type", "alias", "function", "type-argument", "missing"] do
    let mut m := baseData
    if tag == "missing" then
      let b := m["builtins"]!
      let ps ← match IO.ofExcept (jGet b [.key "inputs", .idx 0, .key "primitives"]) with
        | act => match (← act) with | .arr xs => pure xs | _ => throw (IO.userError "bad primitives")
      let filtered := ps.filter fun p => (p.getObjValAs? String "name").toOption != some "%Format.Integer"
      m := m.insert "builtins" (← IO.ofExcept (jSet b [.key "inputs", .idx 0, .key "primitives"] (Json.arr filtered)))
    else
      let mut c := m["corpus"]!
      let conv0 := interpPath 0 ++ [.key "converters", .idx 0]
      if tag == "function" then
        c ← IO.ofExcept (jSet c conv0 (Json.mkObj [("funName", Json.mkObj [
          ("name", Json.str "%Format.Integer"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
        ])]))
      else if tag == "type-argument" then
        c ← IO.ofExcept (jSet c (conv0 ++ [.key "primName", .key "tys"]) (Json.arr #[mkBaseTy "Integer"]))
      else
        let nm := if tag == "wrong-type" then "%Format.String" else "alias"
        c ← IO.ofExcept (jSet c (conv0 ++ [.key "primName", .key "name"]) (Json.str nm))
      m := m.insert "corpus" c
    let expSub := if tag == "missing" then "missing format builtin" else "formatted interpolation"
    let (rc, _, err, _) ← runMut s!"fmt-id-{tag}" "surfaceCheck" m (some "fn:500")
    if rc != 2 || !hasSubstr err expSub then
      throw (IO.userError s!"batch5/fmt-id-{tag}: expected rc=2 '{expSub}', got rc={rc} stderr='{err}'")
    unitChecks := unitChecks + 1

  -- 6. Format builtin references (8 mutations)
  let builtinRefCases : List (String × Json × String) := [
    ("name", Json.str "%Format.Unit", "unknown builtin catalog key: %Format.Unit"),
    ("kind", Json.str "operation", "builtin reference kind mismatch: %Format.Integer"),
    ("owner", Json.str "State", "builtin reference owner mismatch: %Format.Integer"),
    ("names", Json.arr #[Json.str "value"], "unexpected exchange field: names"),
    ("params", Json.arr #[], "unexpected exchange field: params"),
    ("eff", Json.arr #[], "unexpected exchange field: eff"),
    ("neffs", toJson (1 : Nat), "unexpected exchange field: neffs"),
    ("ret", mkBaseTy "Integer", "unexpected exchange field: ret")
  ]
  for (field, val, reason) in builtinRefCases do
    let b := baseData["builtins"]!
    let p0 ← IO.ofExcept (jGet b [.key "inputs", .idx 0, .key "primitives", .idx 0])
    let p0' ← IO.ofExcept (jObjSet p0 field val)
    let b' ← IO.ofExcept (jSet b [.key "inputs", .idx 0, .key "primitives", .idx 0] p0')
    let (rc, _, err, _) ← runMut s!"bref-{field}" "surfaceCheck" (baseData.insert "builtins" b')
    if rc != 2 || !hasSubstr err reason then
      throw (IO.userError s!"batch5/bref-{field}: expected rc=2 '{reason}', got rc={rc} stderr='{err}'")
    unitChecks := unitChecks + 1

  -- 7. Old versions are rejected (every tool × every role × all old versions)
  let toolRoles : List (String × List String) := [
    ("desugarDiff", ["corpus", "builtins", "stdlib"]),
    ("builtinCheck", ["corpus", "builtins", "stdlib"]),
    ("coverageDiff", ["coverage"]),
    ("coverageProgramDiff", ["coverage-program", "builtins"]),
    ("surfaceCheck", ["corpus", "builtins", "stdlib"]),
    ("surfaceCheckAll", ["corpus", "builtins", "stdlib"])
  ]
  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covVer ← IO.ofExcept (exchangeVersionForRole "coverage")
  let covPVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")
  let curVers : Std.HashMap String Nat :=
    ({} : Std.HashMap String Nat)
      |>.insert "corpus" cVer |>.insert "builtins" tVer |>.insert "stdlib" tVer
      |>.insert "coverage" covVer |>.insert "coverage-program" covPVer
  for (tool, roles) in toolRoles do
    for role in roles do
      let lo := if role == "corpus" then 8 else 2
      let hi := curVers[role]!
      for ver in [lo:hi] do
        let d := baseData[role]!
        let d' ← IO.ofExcept (jObjSet d "version" (toJson ver))
        let (rc, _, err, _) ← runMut s!"oldver-{tool}-{role}-{ver}" tool (baseData.insert role d')
        if rc != 2 || !hasSubstr err "version" then
          throw (IO.userError s!"batch5/oldver-{tool}-{role}-{ver}: expected rc=2 'version', got rc={rc} stderr='{err}'")
        unitChecks := unitChecks + 1

  -- 8. Catalog identity and required fields (6 + 3 = 9 mutations)
  for role in ["corpus", "builtins", "stdlib"] do
    let d := baseData[role]!
    let dBad ← IO.ofExcept (jSet d [.key "standardTable", .key "digest"] (Json.str (String.ofList (List.replicate 64 '0'))))
    let (rc1, _, err1, _) ← runMut s!"cat-dig-{role}" "surfaceCheck" (baseData.insert role dBad)
    if rc1 != 2 || !hasSubstr err1 s!"{role} standard table identity mismatch" then
      throw (IO.userError s!"batch5/cat-dig-{role}: expected rc=2 identity mismatch, got rc={rc1} stderr='{err1}'")
    let dDel ← IO.ofExcept (jObjDel d "standardTable")
    let (rc2, _, err2, _) ← runMut s!"cat-del-{role}" "surfaceCheck" (baseData.insert role dDel)
    if rc2 != 2 || !hasSubstr err2 "standardTable" then
      throw (IO.userError s!"batch5/cat-del-{role}: expected rc=2 standardTable, got rc={rc2} stderr='{err2}'")
    unitChecks := unitChecks + 2

  for (role, field) in [("corpus", "handlerObservations"), ("builtins", "primitives"), ("stdlib", "standardRefs")] do
    let d := baseData[role]!
    let i0 ← IO.ofExcept (jGet d [.key "inputs", .idx 0])
    let i0' ← IO.ofExcept (jObjDel i0 field)
    let d' ← IO.ofExcept (jSet d [.key "inputs", .idx 0] i0')
    let (rc, _, err, _) ← runMut s!"req-in-{role}-{field}" "surfaceCheck" (baseData.insert role d')
    if rc != 2 || !hasSubstr err s!"missing exchange field: {field}" then
      throw (IO.userError s!"batch5/req-in-{role}-{field}: expected rc=2 missing field, got rc={rc} stderr='{err}'")
    unitChecks := unitChecks + 1

  IO.println s!"batch5 unit tests: {unitChecks} real-binary assertions passed"

  -- Part 2: Rust-output comparison against `rustDir`
  let mut rustData : Std.HashMap String Json := {}
  for r in roleNames do
    let doc ← readFileStrict (rustDir / s!"{r}.json")
    if (doc.getObjValAs? Nat "version").toOption != some curVers[r]! then
      throw (IO.userError s!"batch5/check_rust: {r} version mismatch")
    rustData := rustData.insert r doc
  let manifest ← readFileStrict (fixDir / "rust-manifest.json")
  let manInputs ← match manifest.getObjVal? "inputs" with
    | .ok (.obj kvs) => pure kvs
    | _ => throw (IO.userError "batch5/rust-manifest.json missing inputs")
  let cInputs ← match rustData["corpus"]!.getObjVal? "inputs" with
    | .ok (.arr xs) => pure xs
    | _ => throw (IO.userError "batch5/check_rust: corpus missing inputs")
  let mut rustCounts : List (String × Nat) := []
  for item in cInputs do
    let nm ← IO.ofExcept (item.getObjValAs? String "name")
    match item.getObjVal? "excluded" with
    | .ok (.arr xs) => if !xs.isEmpty then throw (IO.userError s!"batch5/check_rust: {nm} excluded")
    | _ => throw (IO.userError s!"batch5/check_rust: {nm} missing excluded")
    let defs ← match item.getObjVal? "definitions" with
      | .ok (.arr ds) => pure ds
      | _ => throw (IO.userError s!"batch5/check_rust: {nm} missing definitions")
    for d in defs do
      if !hasExactKeys (← IO.ofExcept (d.getObjVal? "scope")) ["inScope"] then
        throw (IO.userError s!"batch5/check_rust: {nm} definition outside inScope")
    rustCounts := rustCounts ++ [(nm, defs.size)]
  let gotCountsJson := Json.mkObj (rustCounts.map fun (k, v) => (k, toJson v))
  if canonical gotCountsJson != canonical (.obj manInputs) then
    throw (IO.userError s!"batch5/check_rust: input counts differ: got {canonical gotCountsJson}")
  let expIdentities := rustCounts.map fun (nm, _) => ("golden", nm)
  for r in ["builtins", "stdlib", "coverage-program"] do
    let rows ← match rustData[r]!.getObjVal? "inputs" with | .ok (.arr xs) => pure xs | _ => throw (IO.userError s!"batch5: {r} missing inputs")
    let gotIds ← rows.toList.mapM fun row => do
      return (← IO.ofExcept (row.getObjValAs? String "group"), ← IO.ofExcept (row.getObjValAs? String "name"))
    if gotIds != expIdentities then
      throw (IO.userError s!"batch5/check_rust: {r} input identity differs")

  -- Structural equality of format0..format24 against `tests/batch5-exchange/corpus.json`
  let actualDefs0 ← match cInputs[0]!.getObjVal? "definitions" with
    | .ok (.arr ds) => pure ds
    | _ => throw (IO.userError "batch5: missing formats definitions")
  let indepDefs0 ← match IO.ofExcept (jGet baseData["corpus"]! [.key "inputs", .idx 0, .key "definitions"]) with
    | act => match (← act) with | .arr ds => pure ds | _ => throw (IO.userError "batch5: missing indep definitions")
  for i in [:25] do
    let pref := s!"format{i} ("
    let some gotDef := actualDefs0.find? (fun d => ((d.getObjValAs? String "name").toOption.getD "").startsWith pref)
      | throw (IO.userError s!"batch5: missing {pref}")
    let gotIn ← IO.ofExcept ((← IO.ofExcept (gotDef.getObjVal? "scope")).getObjVal? "inScope")
    let expIn ← IO.ofExcept ((← IO.ofExcept (indepDefs0[i]!.getObjVal? "scope")).getObjVal? "inScope")
    let gotSurf ← IO.ofExcept (gotIn.getObjVal? "surface")
    let expSurf ← IO.ofExcept (expIn.getObjVal? "surface")
    if (gotSurf.getObjValAs? Nat "effectiveProofSteps").toOption != some 100000 then
      throw (IO.userError s!"batch5/format{i}: effectiveProofSteps != 100000")
    if (expSurf.getObjVal? "effectiveProofSteps").toOption != some Json.null then
      throw (IO.userError s!"batch5/format{i}: independent effectiveProofSteps != null")
    let gotIn' ← IO.ofExcept (jSet gotIn [.key "surface"] (← IO.ofExcept (jObjDel gotSurf "effectiveProofSteps")))
    let mut expSurf' ← IO.ofExcept (jObjDel expSurf "effectiveProofSteps")
    for k in ["package", "coverageView"] do
      expSurf' ← IO.ofExcept (jObjSet expSurf' k (← IO.ofExcept (gotSurf.getObjVal? k)))
    expSurf' ← IO.ofExcept (jSet expSurf' [.key "body", .key "last", .key "expr", .key "returnE", .key "ret"] (mkBaseTy "Unit"))
    let expIn' ← IO.ofExcept (jSet expIn [.key "surface"] expSurf')
    if canonical gotIn' != canonical expIn' then
      throw (IO.userError s!"batch5/format{i}: independent surface/core differ")

  -- Interpolation counts
  let (fmtCnt, fmtStrCnt, strCnt) := countBatch5Interpolations rustData["corpus"]!
  let manFmt ← IO.ofExcept (manifest.getObjValAs? Nat "formatted")
  let manFmtStr ← IO.ofExcept (manifest.getObjValAs? Nat "formattedString")
  let manPlainStr ← IO.ofExcept (manifest.getObjValAs? Nat "plainString")
  if fmtCnt != manFmt || fmtStrCnt != manFmtStr || strCnt != manPlainStr then
    throw (IO.userError s!"batch5: interpolation counts differ (got fmt={fmtCnt}, fmtStr={fmtStrCnt}, plainStr={strCnt})")

  -- 14 exported %Format.* primitive heads
  let collectFmtHeads (bDoc : Json) : IO (Array String) := do
    let ps ← match (← IO.ofExcept (jGet bDoc [.key "inputs", .idx 0, .key "primitives"])) with
      | .arr xs => pure xs
      | _ => throw (IO.userError "batch5: missing primitives")
    let mut set : Std.HashSet String := {}
    for p in ps do
      let nm ← IO.ofExcept (p.getObjValAs? String "name")
      if nm.startsWith "%Format." then set := set.insert nm
    return set.toArray.qsort (· < ·)
  let rustHeads ← collectFmtHeads rustData["builtins"]!
  let expHeads ← collectFmtHeads baseData["builtins"]!
  if rustHeads != expHeads || rustHeads.size != 14 then
    throw (IO.userError s!"batch5: expected 14 matching %Format.* heads, got {rustHeads.size}")

  -- file-uses == individual-uses on definitions, effects, ops, primOps, constants
  if cInputs.size < 3 then throw (IO.userError "batch5: expected 3 corpus inputs")
  for k in ["definitions", "effects", "ops", "primOps", "constants"] do
    let v1 ← IO.ofExcept (cInputs[1]!.getObjVal? k)
    let v2 ← IO.ofExcept (cInputs[2]!.getObjVal? k)
    if canonical v1 != canonical v2 then
      throw (IO.userError s!"batch5: file-uses vs individual-uses differ on '{k}'")

  -- Run all 6 Lean binaries on `rustDir`
  let manDefs ← IO.ofExcept (manifest.getObjValAs? Nat "definitions")
  let manCov ← IO.ofExcept (manifest.getObjValAs? Nat "coverageDiff")
  let manProgCov ← IO.ofExcept (manifest.getObjValAs? Nat "coverageProgramDiff")
  let rustOutDir := workDir / "rust-reports"
  IO.FS.createDirAll rustOutDir
  let mut scReports : Array Json := #[]
  for ((nm, _), i) in rustCounts.zipIdx do
    let (rc, _, err, rep?) ← runSixTool bins "surfaceCheck" rustDir (rustOutDir / s!"surfaceCheck-{i}.json") (some "golden") (some nm)
    if rc != 0 then throw (IO.userError s!"batch5/rust/surfaceCheck/{nm}: rc={rc} {err}")
    let some rep := rep? | throw (IO.userError s!"batch5/rust/surfaceCheck/{nm}: missing report")
    expectOkResult rep s!"batch5/rust/surfaceCheck/{nm}"
    scReports := scReports.push rep
  if scReports.size >= 3 then
    match scReports[1]!.getObjVal? "atoms", scReports[2]!.getObjVal? "atoms" with
    | .ok a1, .ok a2 =>
      if canonical a1 != canonical a2 then throw (IO.userError "batch5: file-uses E2 atoms differ")
    | _, _ => pure ()
  let mut toolRepMap : Std.HashMap String Json := {}
  for tool in ["desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheckAll"] do
    let (rc, _, err, rep?) ← runSixTool bins tool rustDir (rustOutDir / s!"{tool}-0.json")
    if rc != 0 then throw (IO.userError s!"batch5/rust/{tool}: rc={rc} {err}")
    let some rep := rep? | throw (IO.userError s!"batch5/rust/{tool}: missing report")
    toolRepMap := toolRepMap.insert tool rep
    if tool == "desugarDiff" then
      let gDefs ← IO.ofExcept ((← IO.ofExcept (rep.getObjVal? "golden")).getObjVal? "definitions")
      let exp := Json.mkObj [("matched", toJson manDefs), ("mismatched", toJson (0 : Nat)),
        ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
      if canonical gDefs != canonical exp || (rep.getObjVal? "mismatches").toOption != some (Json.arr #[]) then
        throw (IO.userError "batch5/rust/desugarDiff mismatch")
    else if tool == "builtinCheck" then
      if (rep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
          (rep.getObjValAs? Nat "summaryMismatchCount").toOption != some 0 then
        throw (IO.userError "batch5/rust/builtinCheck mismatch")
    else if tool == "coverageDiff" || tool == "coverageProgramDiff" then
      let expM := if tool == "coverageDiff" then manCov else manProgCov
      if (rep.getObjValAs? Nat "matched").toOption != some expM ||
          (rep.getObjValAs? Nat "mismatched").toOption != some 0 ||
          (rep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
        throw (IO.userError s!"batch5/rust/{tool} counts mismatch")
    else
      let expC := Json.mkObj [("matched", toJson manDefs), ("mismatched", toJson (0 : Nat)),
        ("outOfScope", toJson (0 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)),
        ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]
      if canonical (← IO.ofExcept (rep.getObjVal? "counts")) != canonical expC then
        throw (IO.userError "batch5/rust/surfaceCheckAll counts mismatch")
  let finalRep := Json.mkObj [
    ("ok", Json.bool true),
    ("unitChecks", toJson unitChecks),
    ("inputs", gotCountsJson),
    ("formatted", toJson fmtCnt),
    ("formattedString", toJson fmtStrCnt),
    ("formattedStringFallback", toJson (strCnt - manPlainStr)),
    ("formatHeads", Json.arr (rustHeads.map Json.str)),
    ("results", Json.mkObj [
      ("coverageDiff", Json.arr #[toolRepMap["coverageDiff"]!]),
      ("coverageProgramDiff", Json.arr #[toolRepMap["coverageProgramDiff"]!]),
      ("desugarDiff", Json.arr #[toolRepMap["desugarDiff"]!]),
      ("builtinCheck", Json.arr #[toolRepMap["builtinCheck"]!]),
      ("surfaceCheck", Json.arr scReports),
      ("surfaceCheckAll", Json.arr #[toolRepMap["surfaceCheckAll"]!])
    ])
  ]
  writePretty (rustOutDir / "exchange-results.json") finalRep
  if let some out := outReport then writePretty out finalRep
  IO.println s!"batch5: {unitChecks} unit checks + {manDefs} Rust definitions across 6 entries verified"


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

/-- The six checker binaries under the formal root's build directory. -/
def mkSixToolBins (roots : RepoRoots) : SixToolBins :=
  let bin := roots.formal / ".lake" / "build" / "bin"
  {
    desugarDiff := bin / "desugarDiff"
    builtinCheck := bin / "builtinCheck"
    coverageDiff := bin / "coverageDiff"
    coverageProgramDiff := bin / "coverageProgramDiff"
    surfaceCheck := bin / "surfaceCheck"
    surfaceCheckAll := bin / "surfaceCheckAll"
  }

/-- `result-annotations` command entry point. -/
def cliMainResultAnnotations (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let e ← match cliGetOpt args "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let w := match cliGetOpt args "--work" with
    | some p => System.FilePath.mk p
    | none => (outOpt.bind (·.parent)).getD e / "result-annotations-work"
  let bins := mkSixToolBins roots
  runResultAnnotations bins.surfaceCheck e w outOpt
  return 0

/-- `named-accessor-range` command entry point. -/
def cliMainNamedAccessorRange (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let e ← match cliGetOpt args "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let w := match cliGetOpt args "--work" with
    | some p => System.FilePath.mk p
    | none => (outOpt.bind (·.parent)).getD e / "named-accessor-range-work"
  let bins := mkSixToolBins roots
  runNamedAccessorRange bins.surfaceCheck e w outOpt
  return 0

/-- `refinement-plain` command entry point. -/
def cliMainRefinementPlain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let e ← match cliGetOpt args "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let w := match cliGetOpt args "--work" with
    | some p => System.FilePath.mk p
    | none => (outOpt.bind (·.parent)).getD e / "refinement-plain-work"
  let bins := mkSixToolBins roots
  runRefinementPlain bins.desugarDiff e w outOpt
  return 0

/-- `at-check` command entry point. -/
def cliMainAtCheck (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let e ← match cliGetOpt args "--exports" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --exports")
  let w ← match cliGetOpt args "--work" with | some p => pure (System.FilePath.mk p) | none => throw (IO.userError "missing --work")
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let bins := mkSixToolBins roots
  runAtStage bins.desugarDiff bins.surfaceCheck e w (cliHasFlag args "--self-test") outOpt
  return 0

/-- `entry-acceptance` command entry point. -/
def cliMainEntryAcceptance (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let e ← cliReqPathOpt args "--exports"
  let s ← cliReqPathOpt args "--solver"
  let o ← cliReqPathOpt args "--output"
  let casesP ← cliReqPathOpt args "--cases"
  let controlsP ← cliReqPathOpt args "--controls"
  let bins := mkSixToolBins roots
  let exBins : FormalSuite.Proof.SurfaceExchange.BinPaths := {
    formalRoot := fRoot
    surfaceCheck := bins.surfaceCheck
    surfaceCheckAll := bins.surfaceCheckAll
    solver := s
  }
  runEntryAcceptance exBins e casesP controlsP o
  return 0

/-- `batch5` command entry point. -/
def cliMainBatch5 (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot := (cliGetOpt args "--formal-root").map System.FilePath.mk |>.getD roots.formal
  let r ← cliReqPathOpt args "--rust-dir"
  let w ← cliReqPathOpt args "--work"
  let outOpt := (cliGetOpt args "--output").map System.FilePath.mk
  let bins := mkSixToolBins roots
  runBatch5 fRoot bins r w outOpt
  return 0

end FormalSuite.Exchange.Group3Standalone
