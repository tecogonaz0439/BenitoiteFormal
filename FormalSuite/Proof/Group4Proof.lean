/-
Proof stages:
- Complete Lean corpus (all 18 corpus-29/table-11 fixtures)
- `record-projection`
  (query collection + Rust-answer recheck + handwritten conjunction-proof recheck & strict +
   missing-field check + fixed measure answers across all 7 measure ops)
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalSuite.Proof.SurfaceExchange
import FormalCore.CliArgs

namespace FormalSuite.Proof.Group4Proof
open FormalCore.CliArgs
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalSuite.Proof.SurfaceExchange

/-! ## 1. Certificate-scan inputs -/

def scanGroup : String := "certificate-scan"

private def jTag (k : String) (fs : List (String × Json)) : Json :=
  Json.mkObj [(k, Json.mkObj fs)]

private def jBase (nm : String) : Json := jTag "base" [("name", Json.str nm)]
private def jInt (v : Int) : Json := jTag "integer" [("value", toJson v)]
private def jVar (i : Nat) : Json := jTag "var" [("index", toJson i)]
private def jLocal (i : Nat) : Json := jTag "local" [("index", toJson i)]
private def jRef (t p : Json) : Json := jTag "refined" [("base", t), ("predicate", p)]
private def jLst (t : Json) : Json := jTag "list" [("elem", t)]
private def jRel (op : String) (a b : Json) : Json := jTag op [("left", a), ("right", b)]
private def jLast (e : Json) : Json := jTag "last" [("expr", e)]
private def jRet (v : Json) : Json := jTag "ret" [("value", v)]
private def jEscape (v : Json) : Json := jTag "escape" [("value", v)]
private def jFinish (t e : Json) : Json := jLast (jTag "returnE" [("ret", t), ("inner", e)])
private def jFname (nm : String) : Json :=
  jTag "funName" [("name", Json.str nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])]
private def jFnref (nm : String) : Json :=
  jTag "fnRef" [("name", Json.str nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])]

private def jHeader (names : List String) (params : List Json) (result : Json)
    (ranges : List String := []) (steps : Option Nat := none) : Json :=
  Json.mkObj [
    ("names", toJson names),
    ("params", Json.arr params.toArray),
    ("ret", result),
    ("eff", Json.arr #[]),
    ("rangeParams", toJson ranges),
    ("proofSteps", match steps with | some n => toJson n | none => Json.null),
    ("tparams", Json.arr #[]),
    ("tparamKinds", Json.arr #[]),
    ("neffs", toJson (0 : Nat)),
    ("effParams", Json.arr #[])
  ]

private def defaultCovView : Array String := #[
  "Benitoite.String.PatternErrorReason",
  "Benitoite.String.PatternError",
  "Benitoite.IOErrorKind.IOErrorKind",
  "Benitoite.NetworkErrorKind.NetworkErrorKind",
  "Benitoite.Json.ParseError",
  "Benitoite.Csv.ParseError",
  "Benitoite.Json.Codec.ConversionError"
]

private def jFn (nm : String) (h body core : Json)
    (impl : Option String := none) (method : Option String := none) : Json :=
  let effSteps := (h.getObjVal? "proofSteps").toOption.getD Json.null
  Json.mkObj [
    ("name", Json.str nm),
    ("annotations", Json.mkObj []),
    ("scope", jTag "inScope" [
      ("surface", Json.mkObj [
        ("package", Json.str "root"),
        ("coverageView", toJson defaultCovView),
        ("header", h),
        ("body", body),
        ("dictParams", Json.arr #[]),
        ("implementation", match impl with | some s => Json.str s | none => Json.null),
        ("method", match method with | some s => Json.str s | none => Json.null),
        ("supers", Json.arr #[]),
        ("effectiveProofSteps", effSteps)
      ]),
      ("core", Json.mkObj [
        ("header", h),
        ("body", core),
        ("lambdaEffects", Json.arr #[]),
        ("supers", Json.arr #[])
      ])
    ])
  ]

private def intTy : Json := jBase "Integer"
private def unitTy : Json := jBase "Unit"
private def posTy : Json := jRef intTy (jRel "lt" (jInt 0) (jVar 0))
private def goalPred : Json := jRel "le" (jInt 0) (jVar 0)
private def nonnegTy : Json := jRef intTy goalPred
private def unitExpr : Json := jTag "literal" [("value", Json.str "unit")]
private def unitVal : Json := jTag "const" [("value", Json.str "unit")]

private def jRow (nm : String) (defs : List Json) (types : List Json := [])
    (records : List Json := []) (certs : List Json := [])
    (classes : List Json := []) (impls : List Json := []) : Json :=
  Json.mkObj [
    ("group", Json.str scanGroup),
    ("name", Json.str nm),
    ("excluded", Json.arr #[]),
    ("dataTypes", Json.arr types.toArray),
    ("definitions", Json.arr defs.toArray),
    ("constants", Json.arr #[]),
    ("candidates", Json.arr #[]),
    ("ops", Json.arr #[]),
    ("effects", Json.arr #[]),
    ("primOps", Json.arr #[]),
    ("classes", Json.arr classes.toArray),
    ("impls", Json.arr impls.toArray),
    ("aliases", Json.arr #[]),
    ("records", Json.arr records.toArray),
    ("testers", Json.arr #[]),
    ("externals", Json.arr #[]),
    ("issuerEffects", Json.arr #[]),
    ("logicCertificates", Json.arr certs.toArray),
    ("patternConstants", Json.arr #[]),
    ("handlerObservations", Json.arr #[]),
    ("scopeAcceptance", Json.mkObj [
      ("patterns", Json.arr #[]),
      ("hosts", Json.arr #[]),
      ("limits", Json.mkObj [
        ("body", Json.mkObj [("operations", toJson (1000000 : Nat)), ("items", toJson (1000000 : Nat))]),
        ("whole", Json.mkObj [("operations", toJson (10000000 : Nat)), ("items", toJson (10000000 : Nat))])
      ])
    ])
  ]

private def returnCase (nm : String) (param : Json := posTy) (ranges : List String := [])
    (certs : List Json := []) (steps : Option Nat := none) : Json :=
  let h := jHeader ["x"] [param] nonnegTy ranges steps
  jRow nm [jFn "probe (fn:0)" h (jFinish nonnegTy (jLocal 0)) (jEscape (jVar 0))] (certs := certs)

private def recordFieldPred (idx : Nat) (receiver : Json) : Json :=
  let f := jTag "field" [
    ("ref", Json.mkObj [
      ("owner", Json.str "R"), ("constructor", Json.str "R"),
      ("position", toJson idx), ("result", Json.str "integer")
    ]),
    ("receiver", receiver)
  ]
  jRel "lt" (jInt 0) f

private def recordGoal (receiver : Json) : Json :=
  jRel "and" (recordFieldPred 0 receiver) (jRel "and" (recordFieldPred 1 receiver) (Json.str "truth"))

private def recordDataDecl : Json :=
  let ctor := Json.mkObj [
    ("name", Json.str "R"), ("constructorName", Json.str "R"),
    ("fields", toJson #["a", "b"]), ("args", Json.arr #[intTy, intTy])
  ]
  Json.mkObj [
    ("builtin", Json.str "ordinary"), ("package", Json.str "root"),
    ("name", Json.str "R"), ("typeName", Json.str "R"),
    ("isRecord", Json.bool true), ("extensible", Json.bool false),
    ("ntys", toJson (0 : Nat)), ("ctors", Json.arr #[ctor]),
    ("variances", Json.arr #[]), ("requirements", Json.arr #[]), ("publicBoundary", Json.arr #[])
  ]

private def recordRow : Json :=
  let recDef := Json.mkObj [
    ("constructor", Json.str "R"), ("data", Json.str "R"), ("ntys", toJson (0 : Nat)),
    ("fields", Json.arr #[Json.arr #[Json.str "a", posTy], Json.arr #[Json.str "b", posTy]])
  ]
  let recType := Json.mkObj [
    ("builtin", Json.str "ordinary"), ("package", Json.str "root"),
    ("name", Json.str "R"), ("typeName", Json.str "R"),
    ("isRecord", Json.bool true), ("extensible", Json.bool false),
    ("constructors", Json.arr #[Json.arr #[Json.str "R", Json.str "R"]])
  ]
  let recRet := jRef (jTag "data" [("name", Json.str "R"), ("args", Json.arr #[])]) (recordGoal (jVar 0))
  let recH := jHeader ["x", "y"] [posTy, posTy] recRet
  let recFn := jFn "probe (fn:0)" recH
    (jFinish recRet (jTag "record" [
      ("name", Json.str "R"), ("tys", Json.arr #[]),
      ("positions", toJson #[0, 1]), ("args", Json.arr #[jLocal 1, jLocal 0])
    ]))
    (jEscape (jTag "con" [("name", Json.str "R"), ("tys", Json.arr #[]), ("args", Json.arr #[jVar 1, jVar 0])]))
  jRow "record" [recFn] (types := [recType]) (records := [recDef])

private def scalarProof : Json := Id.run do
  let rule := jTag "combine" [
    ("terms", Json.arr #[Json.arr #[toJson (2 : Nat), toJson (1 : Nat)], Json.arr #[toJson (3 : Nat), toJson (1 : Nat)]]),
    ("expected", Json.mkObj [("coefficients", toJson #[0, 0, 0, 0]), ("bound", toJson (-2 : Int))])
  ]
  let mut node := jTag "derive" [("step", rule), ("next", jTag "closeLinear" [("index", toJson (4 : Nat))])]
  for _ in [:7] do
    node := jTag "consume" [("next", node)]
  return jTag "refute" [("proof", node)]

private def certEntry (path : List Nat) (idx : Nat) : Json :=
  Json.mkObj [("path", toJson path), ("index", toJson idx), ("certificate", scalarProof), ("actions", Json.arr #[])]

private def joinCase (nm : String) (leftTy rightTy expTy : Json) (ranges : List String := []) : Json :=
  let needVal := jFn "need (fn:0)" (jHeader ["value"] [expTy] unitTy) (jFinish unitTy unitExpr) (jEscape unitVal)
  let branch := jTag "ite" [("cond", jLocal 2), ("yes", jLast (jLocal 1)), ("no", jLast (jLocal 0))]
  let call := jTag "call" [
    ("callee", jFname "fn:0"), ("labels", toJson #["value"]),
    ("positions", toJson #[0]), ("args", Json.arr #[branch])
  ]
  let core := jTag "letIn" [
    ("bound", jTag "ite" [("cond", jVar 2), ("yes", jRet (jVar 1)), ("no", jRet (jVar 0))]),
    ("body", jTag "app" [("callee", jFnref "fn:0"), ("args", Json.arr #[jVar 0])])
  ]
  let probe := jFn "probe (fn:1)" (jHeader ["b", "x", "y"] [jBase "Boolean", leftTy, rightTy] unitTy ranges) (jLast call) core
  jRow nm [needVal, probe]

private def allScanCases : Array Json := Id.run do
  let need := jFn "need (fn:0)" (jHeader ["xs"] [jLst nonnegTy] unitTy) (jFinish unitTy unitExpr) (jEscape unitVal)
  let listArg := jTag "list" [("elem", posTy), ("elems", Json.arr #[jLocal 0])]
  let listProbe := jFn "probe (fn:1)" (jHeader ["x"] [posTy] unitTy)
    (jFinish unitTy (jTag "call" [("callee", jFname "fn:0"), ("labels", toJson #["xs"]), ("positions", toJson #[0]), ("args", Json.arr #[listArg])]))
    (jTag "letIn" [("bound", jTag "app" [("callee", jFnref "fn:0"), ("args", Json.arr #[jTag "list" [("elems", Json.arr #[jVar 0])]])]), ("body", jEscape (jVar 0))])
  let oneTy := jRef (jLst intTy) (jRel "eq" (jTag "measure" [("operation", Json.str "listLength"), ("argument", jVar 0)]) (jInt 1))
  let joinFn := jFn "join (fn:0)" (jHeader ["xs", "ys"] [oneTy, jLst intTy] oneTy) (jFinish oneTy (jLocal 1)) (jEscape (jVar 1))
  let spreadProbe := jFn "probe (fn:1)" (jHeader ["xs", "x"] [jLst intTy, intTy] (jLst intTy))
    (jLast (jTag "listSpread" [("elem", intTy), ("concat", jFname "fn:0"), ("before", Json.arr #[jLocal 0]), ("spread", jLocal 1), ("after", Json.arr #[jLocal 0])]))
    (jTag "letIn" [
      ("bound", jTag "app" [("callee", jFnref "fn:0"), ("args", Json.arr #[jTag "list" [("elems", Json.arr #[jVar 0])], jVar 1])]),
      ("body", jTag "app" [("callee", jFnref "fn:0"), ("args", Json.arr #[jVar 0, jTag "list" [("elems", Json.arr #[jVar 1])]])])
    ])
  let jBind (ty expr rest : Json) : Json := jTag "bind" [("shadow", Json.bool false), ("ty", ty), ("expr", expr), ("rest", rest)]
  let jLetin (v rest : Json) : Json := jTag "letIn" [("bound", jRet v), ("body", rest)]
  let chainH := jHeader ["x"] [posTy] nonnegTy (steps := some 17)
  let chainBody := jBind nonnegTy (jLocal 0) (jBind nonnegTy (jLocal 1) (jFinish nonnegTy (jLocal 2)))
  let chainCore := jLetin (jVar 0) (jLetin (jVar 1) (jEscape (jVar 2)))
  let h := jHeader ["x"] [posTy] nonnegTy
  let hOpen := jHeader ["x"] [posTy] nonnegTy (ranges := ["host"])
  let methodFn := jFn "impl (fn:3)" h (jFinish nonnegTy (jLocal 0)) (jEscape (jVar 0)) (some "ProbeInt") (some "value")
  let classDef := Json.mkObj [
    ("name", Json.str "Probe"), ("argumentKind", Json.str "value"), ("supers", Json.arr #[]),
    ("methods", Json.arr #[Json.mkObj [("name", Json.str "value"), ("header", h)]])
  ]
  let implDef := Json.mkObj [
    ("name", Json.str "ProbeInt"), ("tparams", Json.arr #[]), ("dictParams", Json.arr #[]),
    ("cls", Json.str "Probe"), ("target", intTy)
  ]
  let multi := jRow "multi" [
    jFn "chain (fn:0)" chainH chainBody chainCore,
    jFn "second (fn:1)" h (jFinish nonnegTy (jLocal 0)) (jEscape (jVar 0)),
    jFn "opened (fn:2)" hOpen (jFinish nonnegTy (jLocal 0)) (jEscape (jVar 0)),
    methodFn
  ] (classes := [classDef]) (impls := [implDef])
  let formedNeg := returnCase "formation" (param := jBase "Boolean")
  let closedH := jHeader [] [] nonnegTy
  let autoRow := jRow "auto" [jFn "closed (fn:0)" closedH
    (jFinish nonnegTy (jTag "literal" [("value", jInt 7)]))
    (jEscape (jTag "const" [("value", jInt 7)]))]
  let k : List Nat := [0, 0, 1, 0, 0]
  return #[
    returnCase "return",
    returnCase "return-open" (ranges := ["host"]) (steps := some 73),
    recordRow,
    jRow "list" [need, listProbe],
    jRow "spread" [joinFn, spreadProbe],
    multi,
    formedNeg,
    autoRow,
    returnCase "saturation",
    returnCase "lean-default",
    returnCase "return-proof" (certs := [certEntry k 0]),
    returnCase "return-proof-open" (ranges := ["host"]) (steps := some 73) (certs := [certEntry k 0]),
    returnCase "return-wrong-index" (certs := [certEntry k 1]),
    returnCase "return-wrong-path" (certs := [certEntry [0, 0, 1, 0] 0]),
    returnCase "return-wrong-index-open" (ranges := ["host"]) (steps := some 73) (certs := [certEntry k 1]),
    joinCase "join-reverse" intTy posTy intTy,
    joinCase "join-reverse-negative" intTy posTy nonnegTy (ranges := ["host"]),
    joinCase "join-pending" posTy nonnegTy (jRef intTy (jRel "le" (jInt (-1)) (jVar 0)))
  ]

/-- The 5 additional inputs appended by `fixtures`
    (`sparse`, `sparse-two`, `mixed`, `optional-branch`, `optional-join`). The expected type of
    `optional-join` has no refinement, so the input is accepted even when the join query (obligation
    `join`) is not shown. -/
private def extraRecheckCases : Array Json := Id.run do
  let reference : Json := jTag "reference" [("elem", intTy)]
  let sparseH := jHeader ["x", "opaque"] [posTy, reference] nonnegTy
  let sparseRow := jRow "sparse" [jFn "probe (fn:0)" sparseH (jFinish nonnegTy (jLocal 1)) (jEscape (jVar 1))]
  let ordered := jRef intTy (jRel "lt" (jVar 2) (jVar 0))
  let weakOrder := jRef intTy (jRel "le" (jVar 3) (jVar 0))
  let sparseTwoH := jHeader ["x", "opaque", "y"] [intTy, reference, ordered] weakOrder
  let sparseTwoRow := jRow "sparse-two" [jFn "probe (fn:0)" sparseTwoH (jFinish weakOrder (jLocal 0)) (jEscape (jVar 0))]
  let mixedNeed := jFn "need (fn:0)" (jHeader ["n", "z"] [nonnegTy, intTy] unitTy) (jFinish unitTy unitExpr) (jEscape unitVal)
  let mixedDirect := jFn "direct (fn:1)" (jHeader ["x"] [posTy] nonnegTy) (jFinish nonnegTy (jLocal 0)) (jEscape (jVar 0))
  let pipedSurf := jLast (jTag "pipe" [
    ("lhs", jLocal 0),
    ("rhs", jTag "call" [
      ("callee", jFname "fn:0"),
      ("labels", toJson #["z"]),
      ("positions", toJson #[1]),
      ("args", Json.arr #[jTag "literal" [("value", jInt 0)]])
    ])
  ])
  let pipedCore := jTag "letIn" [
    ("bound", jTag "app" [("callee", jFnref "fn:0"), ("args", Json.arr #[jVar 0, jTag "const" [("value", jInt 0)]])]),
    ("body", jEscape (jVar 0))
  ]
  let mixedPiped := jFn "piped (fn:2)" (jHeader ["x"] [posTy] unitTy) pipedSurf pipedCore
  let mixedRow := jRow "mixed" [mixedNeed, mixedDirect, mixedPiped]
  let boolTy := jBase "Boolean"
  let flagEq (i : Nat) (v : Bool) : Json :=
    jTag "compare" [("sort", Json.str "boolean"), ("operation", Json.str "eq"), ("left", jVar i), ("right", jTag "boolean" [("value", Json.bool v)])]
  let condTy := jRef boolTy (jRel "or" (flagEq 0 false) (flagEq 1 true))
  let optH := jHeader ["x", "c"] [boolTy, condTy] unitTy (steps := some 1)
  let optSurf := jLast (jTag "ite" [("cond", jLocal 0), ("yes", jLast unitExpr), ("no", jLast unitExpr)])
  let optCore := jTag "ite" [("cond", jVar 0), ("yes", jRet unitVal), ("no", jRet unitVal)]
  let optRow := jRow "optional-branch" [jFn "probe (fn:0)" optH optSurf optCore]
  let optJoinRow := joinCase "optional-join" posTy nonnegTy intTy
  return #[sparseRow, sparseTwoRow, mixedRow, optRow, optJoinRow]

def writeScanCorpusWith (formalRoot outDir : System.FilePath) (cases : Array Json) : IO Unit := do
  IO.FS.createDirAll outDir
  let catPath := formalRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json"
  let (_, catSha) ← hashFile catPath
  let stdTbl := Json.mkObj [
    ("revision", toJson (1 : Nat)),
    ("profile", Json.str "default"),
    ("digest", Json.str catSha)
  ]
  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  let mut builtinsInputs : Array Json := #[]
  let mut stdlibInputs : Array Json := #[]
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "scan case")
    let dataDecls := if nm == "record" then #[recordDataDecl] else #[]
    builtinsInputs := builtinsInputs.push (Json.mkObj [
      ("group", Json.str scanGroup), ("name", Json.str nm),
      ("primitives", Json.arr #[]), ("effects", Json.arr #[]),
      ("dataDecls", Json.arr dataDecls)
    ])
    stdlibInputs := stdlibInputs.push (Json.mkObj [
      ("group", Json.str scanGroup), ("name", Json.str nm),
      ("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])
    ])
  writePretty (outDir / "corpus.json") (Json.mkObj [("version", toJson cVer), ("standardTable", stdTbl), ("inputs", Json.arr cases)])
  writePretty (outDir / "builtins.json") (Json.mkObj [("version", toJson tVer), ("standardTable", stdTbl), ("inputs", Json.arr builtinsInputs)])
  writePretty (outDir / "stdlib.json") (Json.mkObj [("version", toJson tVer), ("standardTable", stdTbl), ("inputs", Json.arr stdlibInputs)])

def writeCertificateScanInputs (formalRoot outDir : System.FilePath) : IO Unit :=
  writeScanCorpusWith formalRoot outDir allScanCases

/-- Exact port of `fixtures` (18 base + 4 extra = 22 inputs). -/
def writeRecheckFixtures (formalRoot outDir : System.FilePath) : IO Unit :=
  writeScanCorpusWith formalRoot outDir (allScanCases ++ extraRecheckCases)

/-! ## 2. `record-projection` -/

private def makeArtifactRef (baseDir path : System.FilePath) : IO Json := do
  let (sz, sha) ← hashFile path
  let rel :=
    let b := baseDir.toString
    let p := path.toString
    if p.startsWith (b ++ "/") then (p.drop (b.length + 1)).toString else p
  return Json.mkObj [("path", Json.str rel), ("bytes", toJson sz), ("sha256", Json.str sha)]

private def recordWorkAction : Json :=
  jTag "work" [("phase", Json.str "input"), ("op", Json.str "node")]

private def conjunctionProof (related : Bool) : Json := Id.run do
  let (n, width, posX) : (Nat × Nat × Nat) := if related then (16, 18, 7) else (12, 14, 5)
  let zeros : Array Int := Array.replicate width 0
  let contradict (idx : Nat) : Json :=
    jTag "consume" [("next",
      jTag "derive" [
        ("step", jTag "combine" [
          ("terms", Json.arr #[Json.arr #[toJson idx, toJson (1 : Nat)], Json.arr #[toJson n, toJson (1 : Nat)]]),
          ("expected", Json.mkObj [("coefficients", toJson zeros), ("bound", toJson (-1 : Int))])
        ]),
        ("next", jTag "closeLinear" [("index", toJson (n + 1))])
      ])]
  let mut proof := jTag "cases" [
    ("left", contradict posX),
    ("right", jTag "cases" [
      ("left", contradict 2),
      ("right", jTag "consume" [("next", jTag "closeLinear" [("index", toJson (0 : Nat))])])
    ])
  ]
  for _ in [:2 * n] do
    proof := jTag "consume" [("next", proof)]
  return jTag "refute" [("proof", proof)]

private def mkProvedRow (q cert : Json) (actions : Array Json) : Except String Json := do
  return Json.mkObj [
    ("path", ← reqField q "path" "q"),
    ("index", ← reqField q "index" "q"),
    ("candidate", ← reqField q "candidate" "q"),
    ("status", Json.str "proved"),
    ("reason", Json.null),
    ("usedOperations", toJson actions.size),
    ("certificate", cert),
    ("actions", Json.arr actions)
  ]

private def invokeSurfaceCheck (scExe root : System.FilePath) (caseName label : String)
    (expectedRc : Nat) (mode : String := "collect")
    (answerIndex? : Option System.FilePath := none) :
    IO (Json × Json × System.FilePath × System.FilePath) := do
  let repPath := root / s!"{label}-report.json"
  let qDir := root / s!"{label}-queries"
  let cDir := root / s!"{label}-certs"
  let mut args : Array String := #[
    (root / "corpus.json").toString,
    (root / "builtins.json").toString,
    (root / "stdlib.json").toString,
    scanGroup, caseName, repPath.toString
  ]
  if mode == "collect" then
    args := args ++ #["--write-queries", qDir.toString, "--proof-multiplier", "10", "--proof-steps", "100000"]
  else if mode == "recheck" then
    let some idxP := answerIndex? | throw (IO.userError "recheck requires answerIndex")
    args := args ++ #["--read-answers", idxP.toString, "--write-queries", qDir.toString,
                      "--write-certificates", cDir.toString, "--proof-multiplier", "10", "--proof-steps", "100000"]
  let res ← runTimed { cmd := scExe.toString, args := args, timeoutSec := some 60 }
  let rc : Nat := res.exitCode
  if rc != expectedRc || !(← repPath.pathExists) then
    throw (IO.userError s!"record-projection [{label}]: surfaceCheck exit={rc} (expected {expectedRc}): {res.stderr}")
  let rep ← readFileStrict repPath
  let result ← IO.ofExcept (reqField rep "result" label)
  let exchange := (rep.getObjVal? "proofExchange").toOption.getD Json.null
  return (exchange, result, qDir, cDir)

private def queryShapeJson (q : Json) : Except String Json := do
  let path ← reqField q "path" "query"
  let idx ← reqField q "index" "query"
  let mode ← (← reqField q "candidate" "query").getObjValAs? String "bindingMode"
  let prems ← reqArr q "premises" "query"
  let sorts ← reqField q "sorts" "query"
  let goal ← reqField q "goal" "query"
  return Json.arr #[path, idx, Json.str mode, toJson prems.size, sorts, goal]

private def writeAnswerBundle (baseDir : System.FilePath) (queriesDoc : Json) (answers : Array Json) : IO System.FilePath := do
  IO.FS.createDirAll baseDir
  let qPath := baseDir / "queries-0.json"
  let rPath := baseDir / "responses-0.json"
  let idxPath := baseDir / "index.json"
  writePretty qPath queriesDoc
  let qRef ← makeArtifactRef baseDir qPath
  let qSha ← IO.ofExcept (reqStr qRef "sha256" "qRef")
  let basis ← IO.ofExcept (reqField queriesDoc "basis" "queriesDoc")
  let rnd ← IO.ofExcept (reqNat queriesDoc "round" "queriesDoc")
  let respDoc := Json.mkObj [
    ("version", toJson (5 : Nat)),
    ("basis", basis),
    ("round", toJson rnd),
    ("queriesSha256", Json.str qSha),
    ("responses", Json.arr answers)
  ]
  writePretty rPath respDoc
  let rRef ← makeArtifactRef baseDir rPath
  let idxDoc := Json.mkObj [
    ("version", toJson FormalCore.Repo.Roots.proofIndexVersion),
    ("runs", Json.arr #[Json.mkObj [
      ("basis", basis),
      ("rounds", Json.arr #[Json.mkObj [
        ("round", toJson rnd), ("queries", qRef), ("responses", rRef)
      ]])
    ]])
  ]
  writePretty idxPath idxDoc
  return idxPath

private def updateRecordInputInCorpus (corpus : Json) (f : Json → Except String Json) : Except String Json := do
  let inps ← reqArr corpus "inputs" "corpus"
  let mut out : Array Json := #[]
  let mut found := false
  for inp in inps do
    if (inp.getObjValAs? String "group").toOption == some scanGroup &&
       (inp.getObjValAs? String "name").toOption == some "record" then
      found := true
      out := out.push (← f inp)
    else
      out := out.push inp
  if !found then throw "record input not found in corpus"
  return corpus.setObjVal! "inputs" (.arr out)

private def checkFixedMeasureAnswers (formalRoot solverExe root : System.FilePath) : IO Nat := do
  writeCertificateScanInputs formalRoot root
  let cRef ← makeArtifactRef root (root / "corpus.json")
  let bRef ← makeArtifactRef root (root / "builtins.json")
  let sRef ← makeArtifactRef root (root / "stdlib.json")
  let basis := Json.mkObj [
    ("key", Json.mkObj [("group", Json.str scanGroup), ("input", Json.str "record"), ("kind", Json.str "program"), ("name", Json.null)]),
    ("entry", Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]),
    ("proofSteps", Json.mkObj [("value", toJson (1000 : Nat)), ("source", Json.str "--proof-steps")]),
    ("proofMultiplier", toJson (10 : Nat)),
    ("corpusSha256", (cRef.getObjVal? "sha256").toOption.getD Json.null),
    ("builtinsSha256", (bRef.getObjVal? "sha256").toOption.getD Json.null),
    ("stdlibSha256", (sRef.getObjVal? "sha256").toOption.getD Json.null)
  ]
  let measures : Array (String × String) := #[
    ("stringCharacters", "string"), ("stringBytes", "string"), ("bytesLength", "bytes"),
    ("mapSize", "map"), ("setSize", "set"), ("characterCode", "character"), ("listLength", "list")
  ]
  let mut rows : Array Json := #[]
  for i in [:measures.size] do
    let (op, srt) := measures[i]!
    let g := jRel "lt" (jInt 0) (jTag "measure" [("operation", Json.str op), ("argument", jVar 0)])
    rows := rows.push (Json.mkObj [
      ("path", toJson #[0, 0, 1, 0, 0]),
      ("index", toJson i),
      ("premises", Json.arr #[g]),
      ("goal", g),
      ("sorts", toJson #[srt]),
      ("candidate", Json.mkObj [("bindingMode", Json.str "related"), ("closeValues", Json.bool true), ("operatorRelations", Json.bool true)]),
      ("priority", toJson (0 : Nat)),
      ("dependsOn", Json.arr #[]),
      ("productionLimit", toJson (1000 : Nat)),
      ("comparisonLimit", toJson (10000 : Nat))
    ])
  let reqP := root / "queries.json"
  let respP := root / "responses.json"
  writePretty reqP (Json.mkObj [("version", toJson (5 : Nat)), ("basis", basis), ("round", toJson (1 : Nat)), ("queryRows", Json.arr rows)])
  let res ← runTimed {
    cmd := solverExe.toString
    args := #[(root / "corpus.json").toString, (root / "builtins.json").toString, (root / "stdlib.json").toString, reqP.toString, respP.toString]
    timeoutSec := some 60
  }
  if res.exitCode != 0 || !(← respP.pathExists) then
    throw (IO.userError s!"record-projection measure solver failed (exit={res.exitCode}): {res.stderr}")
  let answered ← readFileStrict respP
  if (answered.getObjValAs? Nat "version").toOption != some 5 || (answered.getObjValAs? Nat "round").toOption != some 1 then
    throw (IO.userError "record-projection measure response version/round mismatch")
  if canonical ((answered.getObjVal? "basis").toOption.getD Json.null) != canonical basis then
    throw (IO.userError "record-projection measure response basis mismatch")
  let reqRef ← makeArtifactRef root reqP
  if (answered.getObjVal? "queriesSha256").toOption != (reqRef.getObjVal? "sha256").toOption then
    throw (IO.userError "record-projection measure response queriesSha256 mismatch")
  let respRows ← IO.ofExcept (reqArr answered "responses" "measure responses")
  if respRows.size != rows.size then
    throw (IO.userError s!"record-projection measure response count {respRows.size} != {rows.size}")
  for i in [:rows.size] do
    let q := rows[i]!
    let a := respRows[i]!
    for f in ["path", "index", "candidate"] do
      if canonical ((a.getObjVal? f).toOption.getD Json.null) != canonical ((q.getObjVal? f).toOption.getD Json.null) then
        throw (IO.userError s!"record-projection measure[{i}].{f} mismatch")
    if (a.getObjValAs? String "status").toOption != some "proved" || (a.getObjVal? "certificate").toOption == some Json.null then
      throw (IO.userError s!"record-projection measure[{i}] not proved")
    let used ← IO.ofExcept (reqNat a "usedOperations" "measure answer")
    let acts ← IO.ofExcept (reqArr a "actions" "measure answer")
    let lim ← IO.ofExcept (reqNat q "comparisonLimit" "measure query")
    if used == 0 || used != acts.size || used > lim then
      throw (IO.userError s!"record-projection measure[{i}] invalid usedOperations={used}")
  return rows.size

/--
Record-projection verification:
1. Initial query collection on `record` fixture + exact 6-row query shape check
2. Rust `answer_proof_queries` recheck (ok=true, stage=rechecked, rejectedCertificates=[], 5 unused + 1 used)
3. Handwritten conjunction-proof recheck, certificate emission check, and strict replay check
4. Missing-field mutation -> 12 queries, rejectedCertificates on all 6 missing-field rows, strict rejection
5. All 7 fixed field measure ops proved by `answer_proof_queries`.
-/
def runRecordProjection (roots : RepoRoots) (formalRoot solverExe outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  let mainDir := outDir / "main"
  writeRecheckFixtures formalRoot mainDir
  let candidates : Array (String × Nat) := #[
    ("related", 14), ("related", 14), ("ordinary", 12),
    ("related", 14), ("related", 14), ("ordinary", 12)
  ]
  let keyPath : Json := toJson #[0, 0, 1, 0, 0]
  let recRecv : Json := jTag "dataValue" [("constructor", Json.str "R"), ("fields", Json.arr #[jVar 1, jVar 0])]
  let expGoal : Json := recordGoal recRecv
  -- 1. Initial collection + 6-row query shape check
  let (_, initial, qDir, _) ← invokeSurfaceCheck scExe mainDir "record" "record-initial" 0 "collect"
  if (initial.getObjValAs? Bool "ok").toOption != some false then
    throw (IO.userError "record-projection: expected initial ok=false")
  let qPath := qDir / "queries.json"
  let queries ← readFileStrict qPath
  let qRows ← IO.ofExcept (reqArr queries "queryRows" "record queries")
  let expShapes := candidates.map fun (mode, cnt) =>
    Json.arr #[keyPath, toJson (0 : Nat), Json.str mode, toJson cnt, toJson #["integer", "integer", "integer", "integer"], expGoal]
  let gotShapes ← IO.ofExcept (qRows.mapM queryShapeJson)
  if canonical (.arr gotShapes) != canonical (.arr expShapes) then
    throw (IO.userError "record-projection: initial query shapes differ")
  -- 2. Rust solver answers -> recheck
  let rustRespP := mainDir / "rust-responses.json"
  let sRes ← runTimed {
    cmd := solverExe.toString
    args := #[(mainDir / "corpus.json").toString, (mainDir / "builtins.json").toString, (mainDir / "stdlib.json").toString, qPath.toString, rustRespP.toString]
    timeoutSec := some 60
  }
  if sRes.exitCode != 0 || !(← rustRespP.pathExists) then
    throw (IO.userError s!"record-projection: Rust solver failed (exit={sRes.exitCode}): {sRes.stderr}")
  let rustIdxP := mainDir / "rust-index.json"
  let qRef ← makeArtifactRef mainDir qPath
  let rRef ← makeArtifactRef mainDir rustRespP
  let basis ← IO.ofExcept (reqField queries "basis" "record queries")
  let rnd ← IO.ofExcept (reqNat queries "round" "record queries")
  writePretty rustIdxP (Json.mkObj [
    ("version", toJson FormalCore.Repo.Roots.proofIndexVersion),
    ("runs", Json.arr #[Json.mkObj [
      ("basis", basis),
      ("rounds", Json.arr #[Json.mkObj [("round", toJson rnd), ("queries", qRef), ("responses", rRef)]])
    ]])
  ])
  let (rustEx, rustRes, _, _) ← invokeSurfaceCheck scExe mainDir "record" "record-rust-recheck" 0 "recheck" (some rustIdxP)
  if canonical rustRes != canonical (Json.mkObj [("ok", Json.bool true)]) ||
     (rustEx.getObjValAs? String "stage").toOption != some "rechecked" ||
     (rustEx.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) then
    throw (IO.userError "record-projection: Rust recheck failed")
  let rustRespRows ← IO.ofExcept (reqArr rustEx "responses" "rust recheck")
  let rustStatuses := (← rustRespRows.mapM (fun r => IO.ofExcept (reqStr r "status" "resp"))).qsort (· < ·)
  let expStatuses : Array String := #["unused", "unused", "unused", "unused", "unused", "used"]
  if rustStatuses != expStatuses then
    throw (IO.userError s!"record-projection: Rust recheck statuses {rustStatuses.toList} != {expStatuses.toList}")
  -- 3. Handwritten conjunction-proof recheck + certificate verification + strict replay
  let mut handAnswers : Array Json := #[]
  for i in [:qRows.size] do
    let (mode, _) := candidates[i]!
    handAnswers := handAnswers.push (← IO.ofExcept (mkProvedRow qRows[i]! (conjunctionProof (mode == "related")) #[recordWorkAction]))
  let handIdx ← writeAnswerBundle (mainDir / "record-answer") queries handAnswers
  let (handEx, handRes, _, certsDir) ← invokeSurfaceCheck scExe mainDir "record" "record-recheck" 0 "recheck" (some handIdx)
  if canonical handRes != canonical (Json.mkObj [("ok", Json.bool true)]) ||
     (handEx.getObjValAs? String "stage").toOption != some "rechecked" ||
     (handEx.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) then
    throw (IO.userError "record-projection: handwritten recheck failed")
  let handRespRows ← IO.ofExcept (reqArr handEx "responses" "hand recheck")
  let usedCnt := (handRespRows.filter fun r => (r.getObjValAs? String "status").toOption == some "used").size
  if usedCnt != 1 then throw (IO.userError s!"record-projection: handwritten used count {usedCnt} != 1")
  let certDoc ← readFileStrict (certsDir / "certificates.json")
  let logicCerts ← IO.ofExcept (reqArr certDoc "logicCertificates" "certificates.json")
  if logicCerts.size != 1 then throw (IO.userError s!"record-projection: expected 1 logicCertificate, got {logicCerts.size}")
  let entry := logicCerts[0]!
  if canonical ((entry.getObjVal? "path").toOption.getD Json.null) != canonical keyPath ||
     (entry.getObjValAs? Nat "index").toOption != some 0 ||
     canonical ((entry.getObjVal? "actions").toOption.getD Json.null) != canonical (Json.arr #[recordWorkAction]) ||
     canonical ((entry.getObjVal? "certificate").toOption.getD Json.null) != canonical (conjunctionProof true) then
    throw (IO.userError "record-projection: emitted logicCertificate differs from handwritten proof")
  let origCorpus ← readFileStrict (mainDir / "corpus.json")
  let strictCorpus ← IO.ofExcept (updateRecordInputInCorpus origCorpus fun r => pure (r.setObjVal! "logicCertificates" (Json.arr #[entry])))
  writePretty (mainDir / "corpus.json") strictCorpus
  let (_, strictRes, _, _) ← invokeSurfaceCheck scExe mainDir "record" "record-strict" 0 "strict"
  if canonical strictRes != canonical (Json.mkObj [("ok", Json.bool true)]) then
    throw (IO.userError "record-projection: strict replay failed")
  -- 4. Missing-field negative check
  let mfDir := outDir / "missing-field"
  writeRecheckFixtures formalRoot mfDir
  let mfGoal := recordFieldPred 0 (jTag "dataValue" [("constructor", Json.str "R"), ("fields", Json.arr #[Json.null, jInt 1])])
  let mfCorpus0 ← readFileStrict (mfDir / "corpus.json")
  let mfCorpus ← IO.ofExcept (updateRecordInputInCorpus mfCorpus0 fun rec => do
    let defs ← reqArr rec "definitions" "record"
    if defs.size != 1 then throw "expected 1 definition"
    let d0 := defs[0]!
    let sc ← reqField d0 "scope" "def"
    let inSc ← reqField sc "inScope" "scope"
    let patchRefPred (ty : Json) : Except String Json := do
      let refObj ← reqField ty "refined" "ty"
      return ty.setObjVal! "refined" (refObj.setObjVal! "predicate" mfGoal)
    let surf ← reqField inSc "surface" "inScope"
    let sHdr ← reqField surf "header" "surf"
    let sHdr' := sHdr.setObjVal! "ret" (← patchRefPred (← reqField sHdr "ret" "sHdr"))
    let sBody ← reqField surf "body" "surf"
    let sLast ← reqField sBody "last" "sBody"
    let sExpr ← reqField sLast "expr" "sLast"
    let sRetE ← reqField sExpr "returnE" "sExpr"
    let sRetE' := sRetE.setObjVal! "ret" (← patchRefPred (← reqField sRetE "ret" "sRetE"))
    let surf' := (surf.setObjVal! "header" sHdr').setObjVal! "body" (sBody.setObjVal! "last" (sLast.setObjVal! "expr" (sExpr.setObjVal! "returnE" sRetE')))
    let core ← reqField inSc "core" "inScope"
    let cHdr ← reqField core "header" "core"
    let cHdr' := cHdr.setObjVal! "ret" (← patchRefPred (← reqField cHdr "ret" "cHdr"))
    let core' := core.setObjVal! "header" cHdr'
    let d0' := d0.setObjVal! "scope" (sc.setObjVal! "inScope" ((inSc.setObjVal! "surface" surf').setObjVal! "core" core'))
    return rec.setObjVal! "definitions" (Json.arr #[d0']))
  writePretty (mfDir / "corpus.json") mfCorpus
  let expFailure := Json.mkObj [("ok", Json.bool false), ("error", Json.mkObj [("path", toJson #[0, 0, 1]), ("reason", Json.str "type or certificate check failed")])]
  let (mfEx0, mfRes0, mfQDir, _) ← invokeSurfaceCheck scExe mfDir "record" "missing-field-initial" 0 "collect"
  if canonical mfRes0 != canonical expFailure || (mfEx0.getObjValAs? String "stage").toOption != some "collected" then
    throw (IO.userError "record-projection: missing-field initial check mismatch")
  let mfQueries ← readFileStrict (mfQDir / "queries.json")
  let mfRows ← IO.ofExcept (reqArr mfQueries "queryRows" "missing-field queries")
  -- A record construction whose fields are all values is returned by the desugaring directly as a
  -- value and is not bound to a slot (07-04 "Scope of the formalization with refinements",
  -- `Expr.valueOf?`). The proof that substitutes the value term into the return type predicate is put
  -- at index 1 of the same clause so its key does not collide with the record's own refinement proof
  -- (index 0, `substitutedIndex`). The context of the missing-field query therefore has only the two
  -- arguments and no assumption about the returned record.
  let mfPath : Json := keyPath
  let mfIndex : Nat := 1
  let mut expMfShapes : Array Json := #[]
  for (mode, cnt) in candidates do
    expMfShapes := expMfShapes.push (Json.arr #[keyPath, toJson (0 : Nat), Json.str mode, toJson cnt, toJson #["integer", "integer", "integer", "integer"], expGoal])
    expMfShapes := expMfShapes.push (Json.arr #[mfPath, toJson mfIndex, Json.str mode, toJson (6 : Nat), toJson #["integer", "integer"], mfGoal])
  let gotMfShapes ← IO.ofExcept (mfRows.mapM queryShapeJson)
  if canonical (.arr gotMfShapes) != canonical (.arr expMfShapes) then
    throw (IO.userError "record-projection: missing-field query shapes differ")
  let boundsAndPositive (slot : Nat) : Array Json := #[
    jRel "le" (jInt (-9223372036854775808)) (jVar slot),
    jRel "le" (jVar slot) (jInt 9223372036854775807),
    jRel "lt" (jInt 0) (jVar slot)
  ]
  let expPrems : Json := Json.arr (boundsAndPositive 0 ++ boundsAndPositive 1)
  for i in [:candidates.size] do
    let prems ← IO.ofExcept (reqArr mfRows[2 * i + 1]! "premises" "mf query")
    if canonical (.arr prems) != canonical expPrems then
      throw (IO.userError s!"record-projection: missing-field premises differ at {i}")
  -- The leading refutation is the same as in the positive case. The next certificate reuses the
  -- assumption 0 < x about the actual argument value (premise 2) for the missing field: with the
  -- field present the projection reduces to the field term and closes, and with the field missing
  -- it is rejected.
  let wrongProof := jTag "use" [("index", toJson (2 : Nat))]
  let mut mfAnswers : Array Json := #[]
  for i in [:candidates.size] do
    let (mode, _) := candidates[i]!
    mfAnswers := mfAnswers.push (← IO.ofExcept (mkProvedRow mfRows[2 * i]! (conjunctionProof (mode == "related")) #[recordWorkAction]))
    mfAnswers := mfAnswers.push (← IO.ofExcept (mkProvedRow mfRows[2 * i + 1]! wrongProof #[recordWorkAction]))
  let mfIdx ← writeAnswerBundle (mfDir / "missing-answer") mfQueries mfAnswers
  let (mfEx1, mfRes1, _, _) ← invokeSurfaceCheck scExe mfDir "record" "missing-field-recheck" 1 "recheck" (some mfIdx)
  if canonical mfRes1 != canonical expFailure ||
     (mfEx1.getObjValAs? String "stage").toOption != some "failed" ||
     (mfEx1.getObjValAs? String "reason").toOption != some "rejectedCertificates" then
    throw (IO.userError "record-projection: missing-field recheck did not fail with rejectedCertificates")
  let rejCerts ← IO.ofExcept (reqArr mfEx1 "rejectedCertificates" "mf rejectedCertificates")
  let gotRej := ← rejCerts.mapM fun r => do
    return Json.arr #[
      (r.getObjVal? "path").toOption.getD Json.null,
      (r.getObjVal? "index").toOption.getD Json.null,
      (r.getObjVal? "candidate" >>= (·.getObjVal? "bindingMode")).toOption.getD Json.null,
      (r.getObjVal? "status").toOption.getD Json.null,
      (r.getObjVal? "reason").toOption.getD Json.null
    ]
  let expRej := candidates.map fun (mode, _) =>
    Json.arr #[mfPath, toJson mfIndex, Json.str mode, Json.str "rejectedCertificate", Json.str "malformed certificate or actions"]
  if canonical (.arr gotRej) != canonical (.arr expRej) then
    throw (IO.userError "record-projection: missing-field rejectedCertificates list differs")
  let mfStrictCorpus ← IO.ofExcept (updateRecordInputInCorpus mfCorpus fun r =>
    pure (r.setObjVal! "logicCertificates" (Json.arr #[
      Json.mkObj [("path", keyPath), ("index", toJson (0 : Nat)), ("certificate", conjunctionProof true), ("actions", Json.arr #[recordWorkAction])],
      Json.mkObj [("path", mfPath), ("index", toJson mfIndex), ("certificate", wrongProof), ("actions", Json.arr #[recordWorkAction])]
    ])))
  writePretty (mfDir / "corpus.json") mfStrictCorpus
  let (_, mfStrictRes, _, _) ← invokeSurfaceCheck scExe mfDir "record" "missing-field-strict" 1 "strict"
  if canonical mfStrictRes != canonical expFailure then
    throw (IO.userError "record-projection: missing-field strict check mismatch")
  -- 5. Fixed 7 measure ops check
  let measureCnt ← checkFixedMeasureAnswers formalRoot solverExe (outDir / "measure-fixture")
  -- Count fixtures from the written initial corpus (`origCorpus`) rather than a compile-time constant
  let writtenInputs ← IO.ofExcept (reqArr origCorpus "inputs" "record-projection corpus.json")
  let fixtureCount := writtenInputs.size
  let summary := Json.mkObj [
    ("passed", Json.bool true),
    ("fixtureCount", toJson fixtureCount),
    ("corpusInputs", Json.arr writtenInputs),
    ("recordQueries", toJson qRows.size),
    ("initialQueryShapes", Json.arr gotShapes),
    ("rustRecheckStatuses", toJson rustStatuses),
    ("handwrittenUsed", toJson usedCnt),
    ("handwrittenCertificate", entry),
    ("strictReplayOk", Json.bool true),
    ("missingFieldQueries", toJson mfRows.size),
    ("missingFieldQueryShapes", Json.arr gotMfShapes),
    ("missingFieldRejectedCertificates", toJson rejCerts.size),
    ("missingFieldRejections", Json.arr gotRej),
    ("missingFieldStrictRejected", Json.bool true),
    ("fixedMeasureProved", toJson measureCnt)
  ]
  writePretty (outDir / "record-projection.json") summary
  IO.println s!"record-projection: all checks passed (fixtures={fixtureCount}, queries={qRows.size}, missingFieldRejected={rejCerts.size}, measures={measureCnt})"

/-! ## 3. `certificate-scan` -/

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def countSubstr (hay needle : String) : Nat :=
  if needle.isEmpty then 0 else (hay.splitOn needle).length - 1

private def hasExactKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kvs => kvs.size == keys.length && keys.all (fun k => (kvs.get? k).isSome)
  | _ => false

private def u64MaxNat : Nat := 18446744073709551615

private def scanCandidateOrder : Array (String × Bool × Bool) := #[
  ("related", true, true), ("related", false, true), ("ordinary", true, true),
  ("related", true, false), ("related", false, false), ("ordinary", true, false)
]

private def scanReturnGoal : Json :=
  jRel "le" (jInt 0) (jVar 0)

private def scanReturnPremises : Array Json := #[
  jRel "le" (jInt (-9223372036854775808)) (jVar 0),
  jRel "le" (jVar 0) (jInt 9223372036854775807),
  jRel "lt" (jInt 0) (jVar 0)
]

/--
Certificate-scan verification:
1. Generation check: verifies byte-for-byte generator agreement and confirms that modifying
   the join rule in `CheckInfer.lean` is rejected by replacement count (`exit 1`).
2. Fixture check: exercises all 18 fixtures through `surfaceCheck` (query collection, strict replay,
   saturation, lean-default, join reversal/pending, record projections, list/spread obligations,
   auto, formation) plus 4 invalid CLI forms (`exit 2`, no report emitted).
-/
def runCertificateScan (roots : RepoRoots) (formalRoot planExe outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  let realSurfaceDir := formalRoot / "Benitoite" / "Release" / "Refinement" / "Surface"
  -- 1. Generation check + mutated CheckInfer.lean negative check
  let genOk ← runTimed {
    cmd := planExe.toString
    args := #["gen-cert-scan", "--check", "--surface-dir", realSurfaceDir.toString]
    timeoutSec := some 60
  }
  if genOk.exitCode != 0 then
    throw (IO.userError s!"certificate-scan: gen-cert-scan --check failed (exit={genOk.exitCode}): {genOk.stderr}")
  let scratch := outDir / "generation"
  IO.FS.createDirAll scratch
  let genStems : List String := [
    "CheckSubtyping", "CheckNoRangeClauses", "CheckOpen", "CheckInfer",
    "CheckOpenInfer", "CheckInferCertificates", "CheckArguments", "CheckOpenArguments",
    "CheckInterpolation", "CheckOpenInterpolation",
    "CertificateDraftCheck", "CertificateDraftInfer"
  ]
  for stem in genStems do
    let content ← IO.FS.readFile (realSurfaceDir / s!"{stem}.lean")
    IO.FS.writeFile (scratch / s!"{stem}.lean") content
  let inferPath := scratch / "CheckInfer.lean"
  let inferSrc ← IO.FS.readFile inferPath
  let anchor := "if LeCertificate.checkAs (r := q.reading) q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab then .ok (b, [])"
  if countSubstr inferSrc anchor != 1 then
    throw (IO.userError "certificate-scan: CheckInfer.lean join anchor count != 1")
  IO.FS.writeFile inferPath (inferSrc.replace anchor (anchor.replace "then .ok" "then  .ok"))
  let stale ← runTimed {
    cmd := planExe.toString
    args := #["gen-cert-scan", "--check", "--surface-dir", scratch.toString]
    timeoutSec := some 60
  }
  if stale.exitCode != 1 || !hasSubstr stale.stderr "expected 1 matches, found 0" || !hasSubstr stale.stderr "a b ab then .ok" then
    throw (IO.userError s!"certificate-scan: mutated CheckInfer.lean not rejected as expected (exit={stale.exitCode}): {stale.stderr}")

  -- 2. Write 18 inputs and hash exchange documents
  let work := outDir / "inputs"
  writeCertificateScanInputs formalRoot work
  let corpusP := work / "corpus.json"
  let builtinsP := work / "builtins.json"
  let stdlibP := work / "stdlib.json"
  let (_, cSha) ← hashFile corpusP
  let (_, bSha) ← hashFile builtinsP
  let (_, sSha) ← hashFile stdlibP

  let caseRecsRef ← IO.mkRef (#[] : Array Json)
  let runCase (name : String) (comparison : Bool := true) (expectedExit : Nat := 0)
      (steps? : Option Nat := some 100000) (mult : Nat := 10) :
      IO (Json × Array Json × Array Json) := do
    let repP := work / s!"final-{name}.json"
    let qDir := work / s!"final-{name}"
    let mut args : Array String := #[
      corpusP.toString, builtinsP.toString, stdlibP.toString, scanGroup, name, repP.toString
    ]
    if comparison then
      args := args ++ #["--write-queries", qDir.toString, "--proof-multiplier", toString mult]
      if let some st := steps? then
        args := args ++ #["--proof-steps", toString st]
    let res ← runTimed { cmd := scExe.toString, args := args, timeoutSec := some 60 }
    if res.exitCode != expectedExit || !(← repP.pathExists) then
      throw (IO.userError s!"certificate-scan [{name}]: exit={res.exitCode} (expected {expectedExit}): {res.stderr}")
    let rep ← readFileStrict repP
    let verdict ← IO.ofExcept (reqField rep "result" name)
    if !comparison then
      caseRecsRef.modify fun arr => arr.push (Json.mkObj [
        ("name", Json.str name), ("exitCode", toJson res.exitCode),
        ("result", verdict), ("queryRowCount", Json.null), ("observationCount", Json.null)
      ])
      return (verdict, #[], #[])
    let exchange ← IO.ofExcept (reqField rep "proofExchange" name)
    let expStage := if expectedExit != 0 then "failed" else "collected"
    if (exchange.getObjValAs? String "stage").toOption != some expStage then
      throw (IO.userError s!"certificate-scan [{name}]: stage != {expStage}")
    let qFile := qDir / "queries.json"
    let (qBytes, qSha) ← hashFile qFile
    let qDoc ← readFileStrict qFile
    if !hasExactKeys qDoc ["version", "basis", "round", "queryRows"] then
      throw (IO.userError s!"certificate-scan [{name}]: queries.json keys differ")
    if (qDoc.getObjValAs? Nat "version").toOption != some 5 || (qDoc.getObjValAs? Nat "round").toOption != some 1 then
      throw (IO.userError s!"certificate-scan [{name}]: queries.json version/round != (5, 1)")
    let basis ← IO.ofExcept (reqField qDoc "basis" name)
    let exBasis ← IO.ofExcept (reqField exchange "basis" name)
    if canonical basis != canonical exBasis then
      throw (IO.userError s!"certificate-scan [{name}]: queries basis != exchange basis")
    let expKey := Json.mkObj [("group", Json.str scanGroup), ("input", Json.str name), ("kind", Json.str "program"), ("name", Json.null)]
    let expEntry := Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]
    if canonical (← IO.ofExcept (reqField basis "key" name)) != canonical expKey ||
       canonical (← IO.ofExcept (reqField basis "entry" name)) != canonical expEntry then
      throw (IO.userError s!"certificate-scan [{name}]: basis key/entry mismatch")
    if (basis.getObjValAs? String "corpusSha256").toOption != some cSha ||
       (basis.getObjValAs? String "builtinsSha256").toOption != some bSha ||
       (basis.getObjValAs? String "stdlibSha256").toOption != some sSha then
      throw (IO.userError s!"certificate-scan [{name}]: basis document hashes mismatch")
    let expBudget := match steps? with
      | none => Json.mkObj [("value", toJson (4096 : Nat)), ("source", Json.str "leanDefault")]
      | some st => Json.mkObj [("value", toJson st), ("source", Json.str "--proof-steps")]
    if canonical (← IO.ofExcept (reqField basis "proofSteps" name)) != canonical expBudget ||
       (basis.getObjValAs? Nat "proofMultiplier").toOption != some mult then
      throw (IO.userError s!"certificate-scan [{name}]: basis proofSteps/proofMultiplier mismatch")
    let idxDoc ← readFileStrict (qDir / "index.json")
    let expIdx := Json.mkObj [
      ("version", toJson FormalCore.Repo.Roots.proofIndexVersion),
      ("runs", Json.arr #[Json.mkObj [
        ("basis", basis),
        ("rounds", Json.arr #[Json.mkObj [
          ("round", toJson (1 : Nat)),
          ("queries", Json.mkObj [("path", Json.str "queries.json"), ("bytes", toJson qBytes), ("sha256", Json.str qSha)])
        ]])
      ]])
    ]
    if canonical idxDoc != canonical expIdx then
      throw (IO.userError s!"certificate-scan [{name}]: index.json mismatch")
    let rows ← IO.ofExcept (reqArr qDoc "queryRows" name)
    for q in rows do
      if !hasExactKeys q ["path", "index", "premises", "goal", "sorts", "candidate", "priority", "dependsOn", "productionLimit", "comparisonLimit"] then
        throw (IO.userError s!"certificate-scan [{name}]: queryRow keys differ")
      let prio ← IO.ofExcept (reqNat q "priority" name)
      if prio >= scanCandidateOrder.size then
        throw (IO.userError s!"certificate-scan [{name}]: priority out of bounds")
      let (expMode, expClose, expOp) := scanCandidateOrder[prio]!
      let cand ← IO.ofExcept (reqField q "candidate" name)
      if (cand.getObjValAs? String "bindingMode").toOption != some expMode ||
         (cand.getObjValAs? Bool "closeValues").toOption != some expClose ||
         (cand.getObjValAs? Bool "operatorRelations").toOption != some expOp then
        throw (IO.userError s!"certificate-scan [{name}]: candidate order mismatch for priority {prio}")
      let prodLim ← IO.ofExcept (reqNat q "productionLimit" name)
      let cmpLim ← IO.ofExcept (reqNat q "comparisonLimit" name)
      if cmpLim != min (prodLim * mult) u64MaxNat then
        throw (IO.userError s!"certificate-scan [{name}]: comparisonLimit saturation mismatch")
    let obs ← IO.ofExcept (reqArr exchange "observations" name)
    caseRecsRef.modify fun arr => arr.push (Json.mkObj [
      ("name", Json.str name), ("exitCode", toJson res.exitCode),
      ("result", verdict), ("queryRowCount", toJson rows.size), ("observationCount", toJson obs.size)
    ])
    return (verdict, rows, obs)

  -- Case 1: multi
  let multiKeys : Array (Array Nat) := #[
    #[0,0,1,0], #[0,0,1,1,0], #[0,0,1,1,1,0,0],
    #[0,1,1,0,0], #[0,2,1,0,0], #[1,0,1,0,0,0]
  ]
  let (vMulti, rMulti, oMulti) ← runCase "multi"
  if (vMulti.getObjValAs? Bool "ok").toOption != some false || rMulti.size != 36 || oMulti.size != 36 then
    throw (IO.userError "certificate-scan [multi]: verdict/counts mismatch")
  for prio in [:6] do
    let cs := rMulti.filter fun q => (q.getObjValAs? Nat "priority").toOption == some prio
    let paths ← cs.mapM fun q => IO.ofExcept (reqField q "path" "multi")
    if canonical (.arr paths) != canonical (toJson multiKeys) then
      throw (IO.userError s!"certificate-scan [multi]: paths mismatch at priority {prio}")
    let lims ← cs.mapM fun q => IO.ofExcept (reqNat q "productionLimit" "multi")
    if lims != #[17, 17, 17, 100000, 100000, 100000] then
      throw (IO.userError s!"certificate-scan [multi]: productionLimits mismatch at priority {prio}")
    let depLens ← cs.mapM fun q => do return (← IO.ofExcept (reqArr q "dependsOn" "multi")).size
    if depLens != #[0, 1, 2, 0, 0, 0] then
      throw (IO.userError s!"certificate-scan [multi]: dependsOn lengths mismatch at priority {prio}")
    for i in [1:3] do
      let deps ← IO.ofExcept (reqArr cs[i]! "dependsOn" "multi")
      let depPaths ← deps.mapM fun k => IO.ofExcept (reqField k "path" "multi dep")
      if canonical (.arr depPaths) != canonical (toJson (multiKeys.extract 0 i)) then
        throw (IO.userError s!"certificate-scan [multi]: dependsOn paths mismatch at i={i}")
      let curCand ← IO.ofExcept (reqField cs[i]! "candidate" "multi")
      for d in deps do
        if (d.getObjValAs? Nat "index").toOption != some 0 ||
           canonical (← IO.ofExcept (reqField d "candidate" "multi dep")) != canonical curCand then
          throw (IO.userError s!"certificate-scan [multi]: dependsOn index/candidate mismatch")

  -- Cases 2 & 3: return, return-open
  let retKeyPath : Json := toJson #[0,0,1,0,0]
  for (nm, lim) in [("return", (100000 : Nat)), ("return-open", (73 : Nat))] do
    let (v, rs, os) ← runCase nm
    if (v.getObjValAs? Bool "ok").toOption != some false || rs.size != 6 || os.size != 6 then
      throw (IO.userError s!"certificate-scan [{nm}]: verdict/counts mismatch")
    for q in rs do
      if canonical (← IO.ofExcept (reqField q "path" nm)) != canonical retKeyPath ||
         (q.getObjValAs? Nat "index").toOption != some 0 ||
         canonical (← IO.ofExcept (reqField q "premises" nm)) != canonical (.arr scanReturnPremises) ||
         canonical (← IO.ofExcept (reqField q "goal" nm)) != canonical scanReturnGoal ||
         canonical (← IO.ofExcept (reqField q "sorts" nm)) != canonical (toJson #["integer"]) ||
         (q.getObjValAs? Nat "productionLimit").toOption != some lim then
        throw (IO.userError s!"certificate-scan [{nm}]: query row mismatch")

  -- Case 4: record
  let (vRec, rRec, _) ← runCase "record"
  if (vRec.getObjValAs? Bool "ok").toOption != some false || rRec.size != 6 then
    throw (IO.userError "certificate-scan [record]: verdict/count mismatch")
  let expRecGoal := recordGoal (jTag "dataValue" [("constructor", Json.str "R"), ("fields", Json.arr #[jVar 1, jVar 0])])
  for q in rRec do
    let mode ← IO.ofExcept ((← IO.ofExcept (reqField q "candidate" "record")).getObjValAs? String "bindingMode")
    let mut expPrems : Array Json := #[]
    for i in [:4] do
      expPrems := expPrems.push (jRel "le" (jInt (-9223372036854775808)) (jVar i))
      expPrems := expPrems.push (jRel "le" (jVar i) (jInt 9223372036854775807))
      expPrems := expPrems.push (jRel "lt" (jInt 0) (jVar i))
      if i < 2 && mode == "related" then
        expPrems := expPrems.push (jRel "eq" (jVar i) (jVar (i + 2)))
    if canonical (← IO.ofExcept (reqField q "path" "record")) != canonical retKeyPath ||
       (q.getObjValAs? Nat "index").toOption != some 0 ||
       canonical (← IO.ofExcept (reqField q "sorts" "record")) != canonical (toJson #["integer", "integer", "integer", "integer"]) ||
       canonical (← IO.ofExcept (reqField q "premises" "record")) != canonical (.arr expPrems) ||
       canonical (← IO.ofExcept (reqField q "goal" "record")) != canonical expRecGoal then
      throw (IO.userError "certificate-scan [record]: row mismatch")

  -- Case 5: list
  let (vList, rList, oList) ← runCase "list"
  if (vList.getObjValAs? Bool "ok").toOption != some false || rList.size != 6 then
    throw (IO.userError "certificate-scan [list]: verdict/count mismatch")
  let mut listStatuses : Std.HashSet String := {}
  let mut listKeys : Std.HashSet String := {}
  for o in oList do
    listStatuses := listStatuses.insert (← IO.ofExcept (reqStr o "status" "list obs"))
    let oq ← IO.ofExcept (reqField o "query" "list obs")
    listKeys := listKeys.insert s!"{canonical (← IO.ofExcept (reqField oq "path" "list"))}#{← IO.ofExcept (reqNat oq "index" "list")}"
  if listStatuses.size != 2 || !listStatuses.contains "required" || !listStatuses.contains "internal" then
    throw (IO.userError "certificate-scan [list]: observation statuses mismatch")
  let expListK0 := s!"{canonical (toJson #[0,1,1,0,0,1,0,0])}#0"
  let expListK1 := s!"{canonical (toJson #[0,1,1,0,0,1,0,2])}#1"
  if listKeys.size != 2 || !listKeys.contains expListK0 || !listKeys.contains expListK1 then
    throw (IO.userError "certificate-scan [list]: observation keys mismatch")
  for q in rList do
    if canonical (← IO.ofExcept (reqField q "goal" "list")) != canonical scanReturnGoal ||
       canonical (← IO.ofExcept (reqField q "premises" "list")) != canonical (.arr scanReturnPremises) then
      throw (IO.userError "certificate-scan [list]: query goal/premises mismatch")

  -- Case 6: spread
  let (vSpr, rSpr, oSpr) ← runCase "spread"
  if (vSpr.getObjValAs? Bool "ok").toOption != some false || rSpr.size != 6 || oSpr.size != 18 then
    throw (IO.userError "certificate-scan [spread]: verdict/counts mismatch")
  let lengthOne (slot : Nat) : Json :=
    jRel "eq" (jTag "measure" [("operation", Json.str "listLength"), ("argument", jVar slot)]) (jInt 1)
  for o in oSpr do
    let q ← IO.ofExcept (reqField o "query" "spread")
    let pathArr ← IO.ofExcept ((← IO.ofExcept (reqArr q "path" "spread")).mapM Json.getNat?)
    if pathArr.size < 2 then throw (IO.userError "certificate-scan [spread]: short path")
    let t0 := pathArr[pathArr.size - 2]!
    let t1 := pathArr[pathArr.size - 1]!
    let slots : Array Nat ← match (t0, t1) with
      | (22, 1) => pure #[0, 2, 3]
      | (23, 1) => pure #[1, 3, 4]
      | (23, 3) => pure #[2, 4, 5]
      | _ => throw (IO.userError s!"certificate-scan [spread]: unexpected path tail ({t0}, {t1})")
    let mut facts : Array Json := #[]
    for i in slots do
      facts := facts.push (jRel "le" (jInt (-9223372036854775808)) (jVar i))
      facts := facts.push (jRel "le" (jVar i) (jInt 9223372036854775807))
    if pathArr == #[0,1,1,0,22,1] then
      let expG := jRel "eq" (jTag "measure" [("operation", Json.str "listLength"),
        ("argument", jTag "listValue" [("elements", Json.arr #[jVar 2])])]) (jInt 1)
      if (o.getObjValAs? String "status").toOption != some "required" ||
         canonical (← IO.ofExcept (reqField q "dependsOn" "spread")) != canonical (Json.arr #[]) ||
         canonical (← IO.ofExcept (reqField q "goal" "spread")) != canonical expG ||
         canonical (← IO.ofExcept (reqField q "premises" "spread")) != canonical (.arr facts) then
        throw (IO.userError "certificate-scan [spread]: prefix mismatch")
    else
      let cand ← IO.ofExcept (reqField q "candidate" "spread")
      let expDep := Json.arr #[Json.mkObj [("path", toJson #[0,1,1,0,22,1]), ("index", toJson (0 : Nat)), ("candidate", cand)]]
      let assump : Array Json := if t1 == 1 then #[lengthOne 0] else #[lengthOne 0, lengthOne 0, lengthOne 1]
      if !(pathArr == #[0,1,1,0,23,1] || pathArr == #[0,1,1,0,23,3]) ||
         (o.getObjValAs? String "status").toOption != some "internal" ||
         canonical (← IO.ofExcept (reqField q "dependsOn" "spread")) != canonical expDep ||
         canonical (← IO.ofExcept (reqField q "goal" "spread")) != canonical (lengthOne 0) ||
         canonical (← IO.ofExcept (reqField q "premises" "spread")) != canonical (.arr (assump ++ facts)) then
        throw (IO.userError "certificate-scan [spread]: suffix mismatch")

  -- Case 7: auto
  let (vAuto, rAuto, oAuto) ← runCase "auto"
  if (vAuto.getObjValAs? Bool "ok").toOption != some true || !rAuto.isEmpty || oAuto.size != 6 then
    throw (IO.userError "certificate-scan [auto]: verdict/counts mismatch")
  for o in oAuto do
    let oq ← IO.ofExcept (reqField o "query" "auto")
    if (o.getObjValAs? String "status").toOption != some "internal" ||
       canonical (← IO.ofExcept (reqField oq "sorts" "auto")) != canonical (Json.arr #[]) then
      throw (IO.userError "certificate-scan [auto]: observation mismatch")

  -- Case 8: formation
  let (vForm, rForm, oForm) ← runCase "formation" true 1
  if (vForm.getObjValAs? Bool "ok").toOption != some false || !rForm.isEmpty || oForm.size != 6 then
    throw (IO.userError "certificate-scan [formation]: verdict/counts mismatch")
  for o in oForm do
    if (o.getObjValAs? String "stage").toOption != some "formation" then
      throw (IO.userError "certificate-scan [formation]: stage != formation")

  -- Cases 9..13: strict certificate replay (5 cases)
  let expCertErr := Json.mkObj [("path", toJson #[0, 0, 1]), ("reason", Json.str "type or certificate check failed")]
  for (nm, accepted) in [
    ("return-proof", true), ("return-proof-open", true),
    ("return-wrong-index", false), ("return-wrong-path", false), ("return-wrong-index-open", false)
  ] do
    let (v, _, _) ← runCase nm false (if accepted then 0 else 1)
    if (v.getObjValAs? Bool "ok").toOption != some accepted then
      throw (IO.userError s!"certificate-scan [{nm}]: strict ok != {accepted}")
    if !accepted then
      if canonical (← IO.ofExcept (reqField v "error" nm)) != canonical expCertErr then
        throw (IO.userError s!"certificate-scan [{nm}]: strict error mismatch")

  -- Case 14: saturation
  let (vSat, rSat, oSat) ← runCase "saturation" true 0 (some u64MaxNat)
  if (vSat.getObjValAs? Bool "ok").toOption != some false || rSat.size != 6 || oSat.size != 6 then
    throw (IO.userError "certificate-scan [saturation]: verdict/counts mismatch")
  for row in rSat do
    if (row.getObjValAs? Nat "productionLimit").toOption != some u64MaxNat ||
       (row.getObjValAs? Nat "comparisonLimit").toOption != some u64MaxNat then
      throw (IO.userError "certificate-scan [saturation]: row limits != u64Max")
  for o in oSat do
    if (o.getObjValAs? Nat "comparisonLimitUnclamped").toOption != some 184467440737095516150 ||
       (o.getObjValAs? Nat "comparisonLimit").toOption != some u64MaxNat then
      throw (IO.userError "certificate-scan [saturation]: observation unclamped/clamped limit mismatch")

  -- Case 15: lean-default
  let (vDef, rDef, oDef) ← runCase "lean-default" true 0 none
  if (vDef.getObjValAs? Bool "ok").toOption != some false || rDef.size != 6 then
    throw (IO.userError "certificate-scan [lean-default]: verdict/count mismatch")
  for row in rDef do
    if (row.getObjValAs? Nat "productionLimit").toOption != some 4096 ||
       (row.getObjValAs? Nat "comparisonLimit").toOption != some 40960 then
      throw (IO.userError "certificate-scan [lean-default]: limits != (4096, 40960)")
  for o in oDef do
    if (o.getObjVal? "comparisonLimitUnclamped").isOk then
      throw (IO.userError "certificate-scan [lean-default]: unexpected comparisonLimitUnclamped")

  -- Cases 16..18: join-reverse, join-reverse-negative, join-pending
  let joinKey : Json := toJson #[0, 1, 1, 0, 0, 0, 3]
  let branchKey : Json := toJson #[0, 1, 1, 0, 0, 0, 1, 0]
  let argKey : Json := toJson #[0, 1, 1, 0, 1]
  let (vJr, rJr, oJr) ← runCase "join-reverse"
  if (vJr.getObjValAs? Bool "ok").toOption != some true || !rJr.isEmpty || !oJr.isEmpty then
    throw (IO.userError "certificate-scan [join-reverse]: mismatch")
  let (vJrn, rJrn, oJrn) ← runCase "join-reverse-negative"
  if (vJrn.getObjValAs? Bool "ok").toOption != some false || rJrn.size != 6 || oJrn.size != 6 then
    throw (IO.userError "certificate-scan [join-reverse-negative]: mismatch")
  for q in rJrn do
    let prems ← IO.ofExcept (reqArr q "premises" "join-reverse-negative")
    if canonical (← IO.ofExcept (reqField q "path" "jrn")) != canonical argKey ||
       (q.getObjValAs? Nat "index").toOption != some 0 ||
       canonical (← IO.ofExcept (reqField q "goal" "jrn")) != canonical scanReturnGoal ||
       canonical (← IO.ofExcept (reqField q "dependsOn" "jrn")) != canonical (Json.arr #[]) ||
       prems.size < 2 ||
       canonical (.arr (prems.extract 0 2)) != canonical (.arr (scanReturnPremises.extract 0 2)) ||
       prems.any (fun p => canonical p == canonical scanReturnPremises[2]!) then
      throw (IO.userError "certificate-scan [join-reverse-negative]: row mismatch")
  let (vJp, rJp, oJp) ← runCase "join-pending"
  if (vJp.getObjValAs? Bool "ok").toOption != some false || rJp.size != 18 || oJp.size != 24 then
    throw (IO.userError "certificate-scan [join-pending]: verdict/counts mismatch")
  for prio in [:6] do
    let cs := rJp.filter fun q => (q.getObjValAs? Nat "priority").toOption == some prio
    if cs.size != 3 then throw (IO.userError s!"certificate-scan [join-pending]: expected 3 rows at priority {prio}")
    let jRow := cs[0]!; let bRow := cs[1]!; let aRow := cs[2]!
    let cand ← IO.ofExcept (reqField aRow "candidate" "join-pending")
    let dep := Json.arr #[Json.mkObj [("path", joinKey), ("index", toJson (0 : Nat)), ("candidate", cand)]]
    if canonical (← IO.ofExcept (reqField jRow "path" "jp")) != canonical joinKey ||
       canonical (← IO.ofExcept (reqField bRow "path" "jp")) != canonical branchKey ||
       canonical (← IO.ofExcept (reqField aRow "path" "jp")) != canonical argKey ||
       (jRow.getObjValAs? Nat "index").toOption != some 0 ||
       canonical (← IO.ofExcept (reqField jRow "goal" "jp")) != canonical scanReturnGoal ||
       canonical (← IO.ofExcept (reqField jRow "dependsOn" "jp")) != canonical (Json.arr #[]) ||
       canonical (← IO.ofExcept (reqField bRow "goal" "jp")) != canonical (jRel "le" (jInt 0) (jVar 1)) ||
       canonical (← IO.ofExcept (reqField aRow "goal" "jp")) != canonical (jRel "le" (jInt (-1)) (jVar 0)) ||
       canonical (← IO.ofExcept (reqField bRow "dependsOn" "jp")) != canonical dep ||
       canonical (← IO.ofExcept (reqField aRow "dependsOn" "jp")) != canonical dep then
      throw (IO.userError s!"certificate-scan [join-pending]: row mismatch at priority {prio}")

  -- 3. Four invalid CLI forms (exit=2, bad-cli.json not written)
  let badRep := work / "bad-cli.json"
  let badQDir := work / "bad-cli"
  let prefixArgs : Array String := #[corpusP.toString, builtinsP.toString, stdlibP.toString, scanGroup, "return", badRep.toString]
  let qArgs : Array String := #["--write-queries", badQDir.toString, "--proof-multiplier"]
  let invalidSuffixes : Array (Array String) := #[
    #["--write-queries"],
    qArgs ++ #["0"],
    qArgs ++ #["10", "--proof-steps", "18446744073709551616"],
    #["fn:0"] ++ qArgs ++ #["10"]
  ]
  for suf in invalidSuffixes do
    let r ← runTimed { cmd := scExe.toString, args := prefixArgs ++ suf, timeoutSec := some 60 }
    if r.exitCode != 2 || (← badRep.pathExists) then
      throw (IO.userError s!"certificate-scan: invalid CLI form {suf.toList} not rejected with exit 2")

  let caseRecs ← caseRecsRef.get
  let summary := Json.mkObj [
    ("passed", Json.bool true),
    ("generationChecked", Json.bool true),
    ("staleJoinRejected", Json.bool true),
    ("invalidCliRejected", toJson invalidSuffixes.size),
    ("caseCount", toJson caseRecs.size),
    ("cases", Json.arr caseRecs)
  ]
  writePretty (outDir / "certificate-scan.json") summary
  IO.println s!"certificate-scan: generation + {caseRecs.size} cases + {invalidSuffixes.size} invalid CLI checks passed"

/-! ## 4. `proof-recheck` -/

private def prKeyPath : Json := toJson #[0, 0, 1, 0, 0]
private def prJoinPath : Json := toJson #[0, 1, 1, 0, 0, 0, 3]
private def prReversePath : Json := toJson #[0, 1, 1, 0, 0, 0, 3, 19]
private def prArgumentPath : Json := toJson #[0, 1, 1, 0, 1]
private def prDirectPath : Json := toJson #[0, 1, 1, 0, 0]
private def prPipedPath : Json := toJson #[0, 2, 1, 0, 22, 1]

private def prStopBoundaries : Array (Option Nat × Bool) := #[
  (some 0, false), (none, false), (some 71, false),
  (some 72, true), (some 73, true), (some 74, false)
]

private def mkUnprovedRow (q : Json) : Except String Json := do
  return Json.mkObj [
    ("path", ← reqField q "path" "q"),
    ("index", ← reqField q "index" "q"),
    ("candidate", ← reqField q "candidate" "q"),
    ("status", Json.str "unproved"),
    ("reason", Json.str "handwritten unproved"),
    ("usedOperations", toJson (0 : Nat)),
    ("certificate", Json.null),
    ("actions", Json.arr #[])
  ]

private def mkStoppedRow (q : Json) (reason : String) (used? : Option Nat) : Except String Json := do
  return Json.mkObj [
    ("path", ← reqField q "path" "q"),
    ("index", ← reqField q "index" "q"),
    ("candidate", ← reqField q "candidate" "q"),
    ("status", Json.str "stopped"),
    ("reason", Json.str reason),
    ("usedOperations", match used? with | some n => toJson n | none => Json.null),
    ("certificate", Json.null),
    ("actions", Json.arr #[])
  ]

private def mkUnsupportedRow (q : Json) (reason : String) : Except String Json := do
  return Json.mkObj [
    ("path", ← reqField q "path" "q"),
    ("index", ← reqField q "index" "q"),
    ("candidate", ← reqField q "candidate" "q"),
    ("status", Json.str "unsupported"),
    ("reason", Json.str reason),
    ("usedOperations", Json.null),
    ("certificate", Json.null),
    ("actions", Json.arr #[])
  ]

private def writeMultiRoundAnswerBundle (baseDir : System.FilePath)
    (snapshots : Array (Json × Array Json)) : IO System.FilePath := do
  IO.FS.createDirAll baseDir
  let mut rounds : Array Json := #[]
  for (qDoc, answers) in snapshots do
    let n ← IO.ofExcept (reqNat qDoc "round" "snapshot queries")
    let basis ← IO.ofExcept (reqField qDoc "basis" "snapshot queries")
    let qPath := baseDir / s!"queries-{n}.json"
    let aPath := baseDir / s!"answers-{n}.json"
    writePretty qPath qDoc
    let qRef ← makeArtifactRef baseDir qPath
    let qSha ← IO.ofExcept (reqStr qRef "sha256" "qRef")
    writePretty aPath (Json.mkObj [
      ("version", toJson (5 : Nat)), ("basis", basis), ("round", toJson n),
      ("queriesSha256", Json.str qSha), ("responses", Json.arr answers)
    ])
    let aRef ← makeArtifactRef baseDir aPath
    rounds := rounds.push (Json.mkObj [("round", toJson n), ("queries", qRef), ("responses", aRef)])
  let basis0 ← IO.ofExcept (reqField snapshots[0]!.1 "basis" "snapshot0")
  let idxPath := baseDir / "answer-index.json"
  writePretty idxPath (Json.mkObj [
    ("version", toJson FormalCore.Repo.Roots.proofIndexVersion),
    ("runs", Json.arr #[Json.mkObj [("basis", basis0), ("rounds", Json.arr rounds)]])
  ])
  return idxPath

private def linearRefutation (premisesCount : Nat) (terms : Array (Nat × Nat))
    (coeffCount : Nat) (splitKey? : Option Nat := none) : Json := Id.run do
  let derive (ts : Array (Nat × Nat)) (coeffs : Array Int) (bound : Int) (nxt : Json) : Json :=
    let tsJ := ts.map fun (a, b) => Json.arr #[toJson a, toJson b]
    jTag "derive" [
      ("step", jTag "combine" [
        ("terms", Json.arr tsJ),
        ("expected", Json.mkObj [("coefficients", toJson coeffs), ("bound", toJson bound)])
      ]),
      ("next", nxt)
    ]
  let close (added : Nat) : Json :=
    derive terms (Array.replicate coeffCount (0 : Int)) (-2)
      (jTag "closeLinear" [("index", toJson (premisesCount + 1 + added))])
  let mut node : Json := match splitKey? with
    | none => close 0
    | some sk =>
      let pos := (Array.replicate coeffCount (0 : Int)).set! sk 1
      let neg := pos.map fun v => -v
      let sf := #[(premisesCount + 1, 1)]
      jTag "split" [
        ("key", toJson sk), ("cut", toJson (0 : Int)),
        ("left", derive sf pos 0 (close 2)),
        ("right", derive sf neg (-1) (close 2))
      ]
  for _ in [:2 * premisesCount + 1] do
    node := jTag "consume" [("next", node)]
  return jTag "refute" [("proof", node)]

private def invokeRecheckTool (scExe root : System.FilePath) (name caseLabel : String)
    (expectedRc : Nat) (mode : String := "queries")
    (answerIndex? : Option System.FilePath := none) (multiplier : Nat := 10)
    (expectedStderr? : Option String := none)
    (recRef : IO.Ref (Array Json)) : IO (Json × Option Json × System.FilePath × System.FilePath) := do
  let runDir := root / caseLabel
  IO.FS.createDirAll runDir
  let repP := runDir / "report.json"
  let qDir := runDir / "queries"
  let cDir := runDir / "certificates"
  let mut args : Array String := #[
    (root / "corpus.json").toString, (root / "builtins.json").toString,
    (root / "stdlib.json").toString, scanGroup, name, repP.toString
  ]
  if mode == "recheck" then
    let some idx := answerIndex? | throw (IO.userError s!"proof-recheck [{caseLabel}]: missing answerIndex")
    args := args ++ #["--read-answers", idx.toString]
  if mode != "strict" then
    args := args ++ #["--write-queries", qDir.toString]
    if mode == "recheck" then
      args := args ++ #["--write-certificates", cDir.toString]
    args := args ++ #["--proof-multiplier", toString multiplier, "--proof-steps", "100000"]
  let res ← runTimed { cmd := scExe.toString, args := args, timeoutSec := some 60 }
  if res.exitCode != expectedRc then
    throw (IO.userError s!"proof-recheck [{caseLabel}]: exit={res.exitCode} (expected {expectedRc}): {res.stderr}")
  if let some expErr := expectedStderr? then
    if res.stderr.trimAscii.toString != expErr then
      throw (IO.userError s!"proof-recheck [{caseLabel}]: stderr '{res.stderr.trimAscii.toString}' != '{expErr}'")
  let detail? ← if (← repP.pathExists) then some <$> readFileStrict repP else pure none
  let ex := (detail?.bind (fun d => (d.getObjVal? "proofExchange").toOption)).getD (Json.mkObj [])
  let result? := detail?.bind (fun d => (d.getObjVal? "result").toOption)
  recRef.modify fun arr => arr.push (Json.mkObj [
    ("case", Json.str caseLabel),
    ("exitCode", toJson res.exitCode),
    ("result", result?.getD Json.null),
    ("stage", (ex.getObjVal? "stage").toOption.getD Json.null),
    ("reason", (ex.getObjVal? "reason").toOption.getD Json.null)
  ])
  return (ex, result?, qDir, cDir)

private def updateNamedInputInDoc (doc : Json) (targetName : String) (f : Json → Except String Json) : Except String Json := do
  let inps ← reqArr doc "inputs" "doc"
  let mut out : Array Json := #[]
  let mut found := false
  for inp in inps do
    if (inp.getObjValAs? String "group").toOption == some scanGroup &&
       (inp.getObjValAs? String "name").toOption == some targetName then
      found := true
      out := out.push (← f inp)
    else
      out := out.push inp
  if !found then throw s!"input '{targetName}' not found"
  return doc.setObjVal! "inputs" (.arr out)

private def checkProjectionDeclarations (formalRoot scExe root : System.FilePath)
    (recordQueries : Json) (recRef : IO.Ref (Array Json)) : IO Unit := do
  let changed := root / "record-declared-sort"
  IO.FS.createDirAll changed
  writeRecheckFixtures formalRoot changed
  let bPath := changed / "builtins.json"
  let bDoc ← readFileStrict bPath
  let bDoc' ← IO.ofExcept (updateNamedInputInDoc bDoc "record" fun rec => do
    let decls ← reqArr rec "dataDecls" "record builtins"
    let d0 := decls[0]!
    let ctors ← reqArr d0 "ctors" "dataDecl"
    let c0 := ctors[0]!
    let args ← reqArr c0 "args" "ctor"
    let args' := args.set! 1 (jBase "String")
    let c0' := c0.setObjVal! "args" (.arr args')
    let d0' := d0.setObjVal! "ctors" (.arr (ctors.set! 0 c0'))
    return rec.setObjVal! "dataDecls" (.arr (decls.set! 0 d0')))
  writePretty bPath bDoc'
  let (_, newBSha) ← hashFile bPath
  let basis0 ← IO.ofExcept (reqField recordQueries "basis" "recordQueries")
  let qMod := recordQueries.setObjVal! "basis" (basis0.setObjVal! "builtinsSha256" (Json.str newBSha))
  let qRows ← IO.ofExcept (reqArr qMod "queryRows" "recordQueries")
  let cands : Array Bool := #[true, true, false, true, true, false]
  if qRows.size != 6 then throw (IO.userError "proof-recheck: recordQueries size != 6")
  let mut ans : Array Json := #[]
  for i in [:6] do
    ans := ans.push (← IO.ofExcept (mkProvedRow qRows[i]! (conjunctionProof cands[i]!) #[recordWorkAction]))
  let idx ← writeMultiRoundAnswerBundle (changed / "answers") #[(qMod, ans)]
  let declErr := "surfaceCheck: invalid function declaration scope"
  let (ex1, res1?, _, _) ← invokeRecheckTool scExe changed "record" "changed-sort-recheck" 2 "recheck" (some idx) 10 (some declErr) recRef
  if canonical ex1 != canonical (Json.mkObj []) || res1?.isSome then
    throw (IO.userError "proof-recheck [changed-sort-recheck]: expected empty report")
  let cDoc ← readFileStrict (changed / "corpus.json")
  let cert0 := Json.mkObj [
    ("path", (ans[0]!.getObjVal? "path").toOption.getD Json.null),
    ("index", (ans[0]!.getObjVal? "index").toOption.getD Json.null),
    ("certificate", (ans[0]!.getObjVal? "certificate").toOption.getD Json.null),
    ("actions", (ans[0]!.getObjVal? "actions").toOption.getD Json.null)
  ]
  let cDoc' ← IO.ofExcept (updateNamedInputInDoc cDoc "record" fun r => pure (r.setObjVal! "logicCertificates" (Json.arr #[cert0])))
  writePretty (changed / "corpus.json") cDoc'
  let (ex2, res2?, _, _) ← invokeRecheckTool scExe changed "record" "changed-sort-strict" 2 "strict" none 10 (some declErr) recRef
  if canonical ex2 != canonical (Json.mkObj []) || res2?.isSome then
    throw (IO.userError "proof-recheck [changed-sort-strict]: expected empty report")

  -- Same data type with different constructor receiver ("A" accepts, "B" rejects)
  let useProof := jTag "use" [("index", toJson (2 : Nat))]
  for (recv, expExit) in [("A", (0 : Nat)), ("B", (1 : Nat))] do
    let folder := root / s!"projection-{recv}"
    IO.FS.createDirAll folder
    writeRecheckFixtures formalRoot folder
    let mkProjected (fieldVar : Nat) : Json :=
      jTag "field" [
        ("ref", Json.mkObj [("owner", Json.str "D"), ("constructor", Json.str "A"), ("position", toJson (0 : Nat)), ("result", Json.str "integer")]),
        ("receiver", jTag "dataValue" [("constructor", Json.str recv), ("fields", Json.arr #[jVar fieldVar])])
      ]
    let retTy := jRef intTy (jRel "lt" (jInt 0) (mkProjected 1))
    let probe := jFn "probe (fn:0)" (jHeader ["x"] [posTy] retTy) (jFinish retTy (jLocal 0)) (jEscape (jVar 0))
    let dataType := Json.mkObj [
      ("builtin", Json.str "ordinary"), ("package", Json.str "root"),
      ("name", Json.str "D"), ("typeName", Json.str "D"),
      ("isRecord", Json.bool false), ("extensible", Json.bool false),
      ("constructors", Json.arr #[Json.arr #[Json.str "A", Json.str "A"], Json.arr #[Json.str "B", Json.str "B"]])
    ]
    let ctors := Json.arr #[
      Json.mkObj [("name", Json.str "A"), ("constructorName", Json.str "A"), ("args", Json.arr #[intTy]), ("fields", Json.null)],
      Json.mkObj [("name", Json.str "B"), ("constructorName", Json.str "B"), ("args", Json.arr #[intTy]), ("fields", Json.null)]
    ]
    let dataDecl := Json.mkObj [
      ("builtin", Json.str "ordinary"), ("package", Json.str "root"),
      ("name", Json.str "D"), ("typeName", Json.str "D"),
      ("isRecord", Json.bool false), ("extensible", Json.bool false),
      ("ntys", toJson (0 : Nat)), ("ctors", ctors),
      ("variances", Json.arr #[]), ("requirements", Json.arr #[]), ("publicBoundary", Json.arr #[])
    ]
    let progRow := jRow "projection" [probe] (types := [dataType])
    let buiRow := Json.mkObj [("group", Json.str scanGroup), ("name", Json.str "projection"),
      ("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("dataDecls", Json.arr #[dataDecl])]
    let stdRow := Json.mkObj [("group", Json.str scanGroup), ("name", Json.str "projection"),
      ("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])]
    for (fStem, entry) in [("corpus", progRow), ("builtins", buiRow), ("stdlib", stdRow)] do
      let p := folder / s!"{fStem}.json"
      let d ← readFileStrict p
      let inps ← IO.ofExcept (reqArr d "inputs" fStem)
      writePretty p (d.setObjVal! "inputs" (.arr (inps.push entry)))
    let (_, initRes?, qDir, _) ← invokeRecheckTool scExe folder "projection" s!"projection-{recv}-initial" 0 "queries" none 10 none recRef
    if (initRes?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false then
      throw (IO.userError s!"proof-recheck [projection-{recv}]: expected initial ok=false")
    let qDoc ← readFileStrict (qDir / "queries.json")
    let rows ← IO.ofExcept (reqArr qDoc "queryRows" "projection queries")
    let expGoal := jRel "lt" (jInt 0) (mkProjected 0)
    if rows.size != 6 then throw (IO.userError s!"proof-recheck [projection-{recv}]: expected 6 rows")
    for q in rows do
      if canonical (← IO.ofExcept (reqField q "path" "proj")) != canonical prKeyPath ||
         (q.getObjValAs? Nat "index").toOption != some 0 ||
         canonical (← IO.ofExcept (reqField q "sorts" "proj")) != canonical (toJson #["integer"]) ||
         canonical (← IO.ofExcept (reqField q "goal" "proj")) != canonical expGoal then
        throw (IO.userError s!"proof-recheck [projection-{recv}]: query shape mismatch")
    let answers ← rows.mapM fun q => IO.ofExcept (mkProvedRow q useProof #[recordWorkAction])
    let idx ← writeMultiRoundAnswerBundle (folder / "answers") #[(qDoc, answers)]
    let (exR, resR?, _, _) ← invokeRecheckTool scExe folder "projection" s!"projection-{recv}-recheck" expExit "recheck" (some idx) 10 none recRef
    let some resR := resR? | throw (IO.userError "missing projection recheck result")
    if (resR.getObjValAs? Bool "ok").toOption != some (expExit == 0) then
      throw (IO.userError s!"proof-recheck [projection-{recv}]: recheck ok mismatch")
    if expExit == 0 then
      if (exR.getObjValAs? String "stage").toOption != some "rechecked" ||
         (exR.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) then
        throw (IO.userError "proof-recheck [projection-A]: expected clean rechecked")
    else
      if (exR.getObjValAs? String "reason").toOption != some "rejectedCertificates" then
        throw (IO.userError "proof-recheck [projection-B]: expected rejectedCertificates")
      let rejs ← IO.ofExcept (reqArr exR "rejectedCertificates" "proj-B")
      if rejs.size != 6 then throw (IO.userError "proof-recheck [projection-B]: expected 6 rejectedCertificates")
      for r in rejs do
        if canonical (← IO.ofExcept (reqField r "path" "rej")) != canonical prKeyPath ||
           (r.getObjValAs? Nat "index").toOption != some 0 ||
           (r.getObjValAs? String "reason").toOption != some "malformed certificate or actions" then
          throw (IO.userError "proof-recheck [projection-B]: rejectedCertificate row mismatch")
    let fc ← readFileStrict (folder / "corpus.json")
    let fc' ← IO.ofExcept (updateNamedInputInDoc fc "projection" fun r =>
      pure (r.setObjVal! "logicCertificates" (Json.arr #[Json.mkObj [
        ("path", prKeyPath), ("index", toJson (0 : Nat)),
        ("certificate", useProof), ("actions", Json.arr #[recordWorkAction])
      ]])))
    writePretty (folder / "corpus.json") fc'
    let (_, strictR?, _, _) ← invokeRecheckTool scExe folder "projection" s!"projection-{recv}-strict" expExit "strict" none 10 none recRef
    if strictR?.map canonical != some (canonical resR) then
      throw (IO.userError s!"proof-recheck [projection-{recv}]: strict result != recheck result")

private def checkBatchStopBoundaries (formalRoot scaExe root : System.FilePath)
    (batchRecsRef : IO.Ref (Array Json)) : IO Unit := do
  IO.FS.createDirAll root
  writeCertificateScanInputs formalRoot root
  for role in ["corpus", "builtins", "stdlib"] do
    let p := root / s!"{role}.json"
    let d ← readFileStrict p
    let inps ← IO.ofExcept (reqArr d "inputs" role)
    let sel := inps.filter fun item => (item.getObjValAs? String "name").toOption == some "return-open"
    if sel.size != 1 then throw (IO.userError s!"proof-recheck batch-stop: expected 1 return-open in {role}")
    let d1 := d.setObjVal! "inputs" (.arr sel)
    let d2 := if role == "corpus" then d1.setObjVal! "annotations" (Json.mkObj [("tailMatch", toJson #[0, 0])]) else d1
    writePretty p d2
  let runBatch (label : String) (expectedRc : Nat) (ansIdx? : Option System.FilePath := none) : IO (Json × System.FilePath) := do
    let dir := root / label
    IO.FS.createDirAll dir
    let repP := dir / "report.json"
    let qDir := dir / "queries"
    let mut args : Array String := #[(root / "corpus.json").toString, (root / "builtins.json").toString, (root / "stdlib.json").toString, repP.toString]
    if let some a := ansIdx? then args := args ++ #["--read-answers", a.toString]
    args := args ++ #["--write-queries", qDir.toString]
    if ansIdx?.isSome then args := args ++ #["--write-certificates", (dir / "certificates").toString]
    args := args ++ #["--proof-multiplier", "1", "--proof-steps", "100000"]
    let res ← runTimed { cmd := scaExe.toString, args := args, timeoutSec := some 60 }
    if res.exitCode != expectedRc || !(← repP.pathExists) then
      throw (IO.userError s!"proof-recheck batch-stop [{label}]: exit={res.exitCode} (expected {expectedRc}): {res.stderr}")
    return (← readFileStrict repP, qDir)
  let (initRep, qDir) ← runBatch "initial" 0 none
  if (initRep.getObjVal? "preparationErrors").toOption != some (Json.arr #[]) ||
     (initRep.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
    throw (IO.userError "proof-recheck batch-stop [initial]: preparationErrors or tailMatchAgrees mismatch")
  let idx ← readFileStrict (qDir / "index.json")
  let runs ← IO.ofExcept (reqArr idx "runs" "batch index")
  if runs.size != 1 then throw (IO.userError "proof-recheck batch-stop: expected 1 run")
  let rds ← IO.ofExcept (reqArr runs[0]! "rounds" "batch run")
  if rds.size != 1 then throw (IO.userError "proof-recheck batch-stop: expected 1 round")
  let qRel ← IO.ofExcept ((← IO.ofExcept (reqField rds[0]! "queries" "round")).getObjValAs? String "path")
  let qDoc ← readFileStrict (qDir / qRel)
  let rows0 ← IO.ofExcept (reqArr qDoc "queryRows" "batch queries")
  let rows := rows0.qsort fun a b =>
    (a.getObjValAs? Nat "priority").toOption.getD 0 < (b.getObjValAs? Nat "priority").toOption.getD 0
  if rows.size != 6 then throw (IO.userError "proof-recheck batch-stop: expected 6 rows")
  for i in [:6] do
    if (rows[i]!.getObjValAs? Nat "priority").toOption != some i ||
       (rows[i]!.getObjValAs? Nat "comparisonLimit").toOption != some 73 then
      throw (IO.userError "proof-recheck batch-stop: row priority or comparisonLimit mismatch")
  let baseAns ← rows.mapM fun q => IO.ofExcept (mkProvedRow q scalarProof #[])
  for (used?, valid) in prStopBoundaries do
    let lbl := match used? with | some n => s!"stop-{n}" | none => "stop-None"
    let ans := baseAns.set! 1 (← IO.ofExcept (mkStoppedRow rows[1]! "comparisonStepsExhausted" used?))
    let aIdx ← writeMultiRoundAnswerBundle (root / s!"answers-{lbl}") #[(qDoc, ans)]
    let (rep, _) ← runBatch lbl (if valid then 0 else 1) (some aIdx)
    if (rep.getObjVal? "preparationErrors").toOption != some (Json.arr #[]) ||
       (rep.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
      throw (IO.userError s!"proof-recheck batch-stop [{lbl}]: prep/tail mismatch")
    let outcomes ← IO.ofExcept (reqArr rep "outcomes" lbl)
    let bodies := outcomes.filter fun r => (r.getObjValAs? String "definition").toOption == some "fn:0"
    if bodies.size != 1 then throw (IO.userError s!"proof-recheck batch-stop [{lbl}]: expected 1 fn:0 outcome")
    let body := bodies[0]!
    let ex ← IO.ofExcept (reqField body "proofExchange" lbl)
    let chk ← IO.ofExcept (reqField body "check" lbl)
    let trials ← IO.ofExcept (reqArr ex "tableTrials" lbl)
    let exceeded ← IO.ofExcept (reqArr ex "comparisonLimitExceeded" lbl)
    let expStage := if valid then "rechecked" else "failed"
    let expReason : Json := if valid then Json.null else Json.str "comparisonStepsExhausted"
    let expUsedJ : Json := match used? with | some n => toJson n | none => Json.null
    if (chk.getObjValAs? String "status").toOption != some "accepted" ||
       (trials[0]!.getObjValAs? Bool "accepted").toOption != some true ||
       (ex.getObjValAs? String "stage").toOption != some expStage ||
       canonical ((ex.getObjVal? "reason").toOption.getD Json.null) != canonical expReason ||
       exceeded.size != 1 ||
       canonical ((exceeded[0]!.getObjVal? "candidate").toOption.getD Json.null) != canonical ((rows[1]!.getObjVal? "candidate").toOption.getD Json.null) ||
       canonical ((exceeded[0]!.getObjVal? "usedOperations").toOption.getD Json.null) != canonical expUsedJ then
      throw (IO.userError s!"proof-recheck batch-stop [{lbl}]: verdict/exchange mismatch")
    batchRecsRef.modify fun arr => arr.push (Json.mkObj [
      ("usedOperations", expUsedJ), ("valid", Json.bool valid),
      ("stage", Json.str expStage), ("reason", expReason)
    ])

private def checkBatchCandidates (roots : RepoRoots) (formalRoot solverExe root : System.FilePath) : IO Json := do
  IO.FS.createDirAll root
  writeRecheckFixtures formalRoot root
  for role in ["corpus", "builtins", "stdlib"] do
    let p := root / s!"{role}.json"
    let d ← readFileStrict p
    let inps ← IO.ofExcept (reqArr d "inputs" role)
    let sel := inps.filter fun item => (item.getObjValAs? String "name").toOption == some "mixed"
    if sel.size != 1 then throw (IO.userError s!"proof-recheck batch-candidates: expected 1 mixed in {role}")
    let d1 := d.setObjVal! "inputs" (.arr sel)
    let d2 := if role == "corpus" then d1.setObjVal! "annotations" (Json.mkObj [("tailMatch", toJson #[0, 0])]) else d1
    writePretty p d2
  let bins : BinPaths := {
    formalRoot := formalRoot
    surfaceCheck := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
    surfaceCheckAll := roots.formal / ".lake" / "build" / "bin" / "surfaceCheckAll"
    solver := solverExe
  }
  let work := root / "candidate-exchange"
  let cfg : ExchangeConfig := { proofSteps := 100000, proofMultiplier := 10, maxRounds := 2, independent := true }
  let cP := root / "corpus.json"; let bP := root / "builtins.json"; let sP := root / "stdlib.json"
  let origRes ← runProofCycle bins (work / "program") cP bP sP scanGroup "mixed" cfg false #[]
  if origRes.exitCode != 0 || canonical ((origRes.finalReport.getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
    throw (IO.userError "proof-recheck batch-candidates: strict mixed not accepted")
  let batchRes ← runProofCycle bins (work / "batch") cP bP sP scanGroup "mixed" cfg true origRes.runs
  if batchRes.exitCode != 0 then
    throw (IO.userError "proof-recheck batch-candidates: batch mixed failed")
  let expCounts := Json.mkObj [
    ("matched", toJson (3 : Nat)), ("mismatched", toJson (0 : Nat)),
    ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)),
    ("tailMatchNormalized", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
  ]
  if canonical ((batchRes.finalReport.getObjVal? "counts").toOption.getD Json.null) != canonical expCounts then
    throw (IO.userError "proof-recheck batch-candidates: batch counts mismatch")
  let outcomes ← IO.ofExcept (reqArr batchRes.finalReport "outcomes" "batch-candidates")
  let pipedOuts := outcomes.filter fun r => (r.getObjValAs? String "definition").toOption == some "fn:2"
  if pipedOuts.size != 1 then throw (IO.userError "proof-recheck batch-candidates: missing fn:2 outcome")
  let pipedEx ← IO.ofExcept (reqField pipedOuts[0]! "proofExchange" "fn:2")
  let resps ← IO.ofExcept (reqArr pipedEx "responses" "fn:2")
  if resps.size != 6 then throw (IO.userError s!"proof-recheck batch-candidates: expected 6 responses, got {resps.size}")
  let mut usedCount : Nat := 0
  let mut unusedCount : Nat := 0
  let mut premLens : Std.HashSet Nat := {}
  for r in resps do
    if (r.getObjValAs? Nat "round").toOption != some 0 ||
       canonical ((r.getObjVal? "path").toOption.getD Json.null) != canonical prPipedPath ||
       (r.getObjValAs? Nat "index").toOption != some 0 then
      throw (IO.userError "proof-recheck batch-candidates: response round/path/index mismatch")
    let st ← IO.ofExcept (reqStr r "status" "fn:2 resp")
    if st == "used" then
      usedCount := usedCount + 1
      let expCand := Json.mkObj [("bindingMode", Json.str "related"), ("closeValues", Json.bool true), ("operatorRelations", Json.bool true)]
      if canonical ((r.getObjVal? "candidate").toOption.getD Json.null) != canonical expCand then
        throw (IO.userError "proof-recheck batch-candidates: used candidate != related/true/true")
    else if st == "unused" then
      unusedCount := unusedCount + 1
    let rq ← IO.ofExcept (reqField r "query" "fn:2 resp")
    let rps ← IO.ofExcept (reqArr rq "premises" "fn:2 resp query")
    premLens := premLens.insert rps.size
  if usedCount != 1 || unusedCount != 5 ||
     (pipedEx.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) ||
     premLens.size != 2 || !premLens.contains 8 || !premLens.contains 10 then
    throw (IO.userError "proof-recheck batch-candidates: used/unused/premises/rejected mismatch")
  if origRes.runs.size != 1 then throw (IO.userError "proof-recheck batch-candidates: expected 1 strict run")
  let strictRun := origRes.runs[0]!
  let obsCandVariants ← IO.ofExcept (reqNat strictRun.assessment "candidateKeyVariants" "strictRun.assessment")
  if obsCandVariants != 1 then
    throw (IO.userError s!"proof-recheck batch-candidates: candidateKeyVariants={obsCandVariants} != 1")
  -- Write tampered assessment to disk, read both assessment and final report back from disk, and verify rejection
  let tamperedPath := root / "tampered-assessment.json"
  writePretty tamperedPath (strictRun.assessment.setObjVal! "candidateKeyVariants" (toJson (0 : Nat)))
  let tamperedAssFromDisk ← readFileStrict tamperedPath
  let strictFinalFromDisk ← readFileStrict origRes.finalReportPath
  let strictPeFromDisk ← IO.ofExcept (reqField strictFinalFromDisk "proofExchange" "strict final from disk")
  let mut caughtTamper := false
  try
    let _ ← verifyProofRunFromDisk strictRun strictPeFromDisk {} scanGroup "mixed" false tamperedAssFromDisk
  catch e =>
    if hasSubstr (toString e) "proof assessment differs from the raw exchange" then
      caughtTamper := true
  if !caughtTamper then
    throw (IO.userError "proof-recheck batch-candidates: disk read-back did not reject tampered candidateKeyVariants")
  return Json.mkObj [
    ("counts", (batchRes.finalReport.getObjVal? "counts").toOption.getD Json.null),
    ("used", toJson usedCount),
    ("unused", toJson unusedCount),
    ("candidateKeyVariants", toJson obsCandVariants),
    ("tamperedVariantRejected", Json.bool caughtTamper)
  ]

/-! ### The type argument field in proof response documents

A version 5 proof response document must not carry the `typeArgs` field of a symbol signature
anywhere, including an empty list: the reader rejects the whole document before the response rows
are decoded, after the version, basis, round and query digest are checked. Only nonempty type
argument lists stay inside Lean (`Benitoite.Exchange.Version`). These cases run the rejection
through the `surfaceCheck` recheck on the `sparse` input. -/

/-- The reason of the whole-document rejection of the type argument field. -/
private def typeArgsError : String := "unsupported exchange field: typeArgs"

/-- An integer division application whose signature has the `typeArgs` field when `typeArgs?`
    is given. `receiver?` replaces the first argument (`var 0`). -/
private def intDivApp (typeArgs? : Option (Array Json)) (receiver? : Option Json) : Json :=
  let fixedInt := Json.mkObj [("fixed", Json.mkObj [("s", Json.str "integer")])]
  let fields : List (String × Json) :=
    [("arguments", Json.arr #[fixedInt, fixedInt]), ("result", fixedInt), ("resultData", Json.null)]
  let sig := Json.mkObj (match typeArgs? with
    | some ts => fields ++ [("typeArgs", Json.arr ts)]
    | none => fields)
  jTag "app" [("symbol", Json.mkObj [("builtin", Json.mkObj [("b", Json.str "intDiv")])]),
    ("sig", sig), ("arguments", Json.arr #[receiver?.getD (jVar 0), jInt 2])]

/-- A structural substitution whose predicate does not use the bound variable 0, so the left and
    right terms do not appear in the conclusion. -/
private def typeArgsSubstitute (left right : Json) (eq : Json := Json.str "refl") : Json :=
  jTag "substitute" [("predicate", jRel "le" (jInt 0) (jVar 1)), ("left", left), ("right", right),
    ("eq", eq), ("proof", scalarProof), ("mode", Json.str "structural")]

/-- A closed lemma leaf about `argument`. -/
private def typeArgsLeaf (argument : Json) : Json :=
  Json.mkObj [("predicate", jRel "le" (jInt 0) argument), ("lemma", Json.str "closed"),
    ("arguments", Json.arr #[argument]), ("references", Json.arr #[])]

set_option maxRecDepth 2048 in
/-- The type argument field is rejected in the whole proof response document: in the left and
    right terms of `substitute` (empty and nonempty lists), the middle term of `EqProof.trans`,
    `Certificate.leaf` and `Refutation.builtin` leaves, a nested application, one of the six
    response rows, an unread row field and an unread document field. A header mismatch (round,
    version, basis, query digest) is reported before the field, and the field is reported before
    the response rows are decoded. Each rejection keeps no certificate with the field. The controls
    without the field are accepted, or rejected per row as before. -/
private def checkTypeArgsRejection (formalRoot scExe root : System.FilePath)
    (recRef : IO.Ref (Array Json)) : IO Unit := do
  writeRecheckFixtures formalRoot root
  let (_, initial?, qDir, _) ← invokeRecheckTool scExe root "sparse" "type-args-initial" 0 "queries" none 10 none recRef
  if (initial?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false then
    throw (IO.userError "proof-recheck [type-args-initial]: expected ok=false")
  let queries ← readFileStrict (qDir / "queries.json")
  let rows ← IO.ofExcept (reqArr queries "queryRows" "type-args")
  if rows.size != 6 then throw (IO.userError "proof-recheck [type-args]: queryRows != 6")
  let okTrue := Json.mkObj [("ok", Json.bool true)]
  let emptyArr := canonical (Json.arr #[])
  -- Writes the answers (with `extra` fields on the first row), rewrites the response document's
  -- `header` fields and its reference in the index when given, and runs the recheck.
  let run (caseLbl : String) (certs : Array Json) (expExit : Nat)
      (header : List (String × Json)) (extra : List (String × Json)) :
      IO (Json × Option Json × System.FilePath) := do
    let mut answers ← (rows.zip certs).mapM fun (q, c) => IO.ofExcept (mkProvedRow q c #[])
    if !extra.isEmpty then
      answers := answers.set! 0 (extra.foldl (fun a (k, v) => a.setObjVal! k v) answers[0]!)
    let exDir := root / (caseLbl ++ "-exchange")
    let idx ← writeMultiRoundAnswerBundle exDir #[(queries, answers)]
    if !header.isEmpty then
      let idxDoc ← readFileStrict idx
      let runs ← IO.ofExcept (reqArr idxDoc "runs" caseLbl)
      let rounds ← IO.ofExcept (reqArr runs[0]! "rounds" caseLbl)
      let respRef ← IO.ofExcept (reqField rounds[0]! "responses" caseLbl)
      let file := exDir / (← IO.ofExcept (reqStr respRef "path" caseLbl))
      let doc ← readFileStrict file
      writePretty file (header.foldl (fun d (k, v) => d.setObjVal! k v) doc)
      let round0 := rounds[0]!.setObjVal! "responses" (← makeArtifactRef exDir file)
      let run0 := runs[0]!.setObjVal! "rounds" (Json.arr (rounds.set! 0 round0))
      writePretty idx (idxDoc.setObjVal! "runs" (Json.arr #[run0]))
    let (ex, res?, _, cDir) ← invokeRecheckTool scExe root "sparse" caseLbl expExit "recheck" (some idx) 10 none recRef
    return (ex, res?, cDir)
  let field (ex : Json) (k caseLbl : String) : IO Json :=
    IO.ofExcept (reqField ex k s!"proof-recheck [{caseLbl}]")
  let rejected (caseLbl : String) (certs : Array Json) (header : List (String × Json) := [])
      (extra : List (String × Json) := []) (reason : String := typeArgsError) : IO Unit := do
    let (ex, res?, cDir) ← run caseLbl certs 1 header extra
    if (res?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
       (ex.getObjValAs? String "stage").toOption != some "failed" ||
       (ex.getObjValAs? String "reason").toOption != some reason then
      throw (IO.userError s!"proof-recheck [{caseLbl}]: expected ok=false, stage failed and reason '{reason}': {ex.compress}")
    if canonical (← field ex "nextRound" caseLbl) != canonical Json.null ||
       canonical (← field ex "rejectedCertificates" caseLbl) != emptyArr then
      throw (IO.userError s!"proof-recheck [{caseLbl}]: expected nextRound null and no rejected certificates: {ex.compress}")
    let certP := cDir / "certificates.json"
    if (← certP.pathExists) then
      if hasSubstr (← IO.FS.readFile certP) "typeArgs" then
        throw (IO.userError s!"proof-recheck [{caseLbl}]: certificates keep typeArgs")
  let kept (caseLbl : String) (certs : Array Json) (accepted : Bool)
      (header : List (String × Json) := []) (extra : List (String × Json) := [])
      (rowsRejected : Bool := false) : IO Json := do
    let (ex, res?, cDir) ← run caseLbl certs (if accepted then 0 else 1) header extra
    if canonical (← field ex "reason" caseLbl) == canonical (Json.str typeArgsError) then
      throw (IO.userError s!"proof-recheck [{caseLbl}]: control rejected for the type argument field")
    if accepted then
      if res?.map canonical != some (canonical okTrue) ||
         (ex.getObjValAs? String "stage").toOption != some "rechecked" then
        throw (IO.userError s!"proof-recheck [{caseLbl}]: expected ok=true, rechecked: {ex.compress}")
      if hasSubstr (← IO.FS.readFile (cDir / "certificates.json")) "typeArgs" then
        throw (IO.userError s!"proof-recheck [{caseLbl}]: certificates keep typeArgs")
    if rowsRejected then
      -- The control without the field is rejected per row as before (not the whole document).
      if canonical (← field ex "rejectedCertificates" caseLbl) == emptyArr then
        throw (IO.userError s!"proof-recheck [{caseLbl}]: expected rejected certificates")
    return ex
  let six (c : Json) : Array Json := Array.replicate 6 c
  let nonempty : Array Json := #[Json.mkObj [("fixed", Json.mkObj [("s", Json.str "integer")])]]
  let plainApp := intDivApp none none
  -- Control: the same certificate without the field passes the recheck, even with applications
  -- at positions unrelated to the conclusion.
  let plain := typeArgsSubstitute plainApp plainApp
  let _ ← kept "type-args-plain" (six plain) true
  -- 1: an empty list in the signature of the left or the right application of `substitute`
  -- rejects the whole document (not one row).
  rejected "type-args-empty-left" (six (typeArgsSubstitute (intDivApp (some #[]) none) plainApp))
  rejected "type-args-empty-right" (six (typeArgsSubstitute plainApp (intDivApp (some #[]) none)))
  -- 2: a nonempty list; without the rejection, an application with a type argument list would
  -- stay in the adopted certificate.
  rejected "type-args-nonempty"
    (six (typeArgsSubstitute (intDivApp (some nonempty) none) (intDivApp (some nonempty) none)))
  -- 3: positions other than `substitute`: the middle term of `EqProof.trans`, and the leaves of
  -- `Certificate.leaf` and `Refutation.builtin`.
  let trans (middle : Json) : Json :=
    jTag "trans" [("middle", middle), ("left", Json.str "refl"), ("right", Json.str "refl")]
  rejected "type-args-trans" (six (typeArgsSubstitute plainApp plainApp (trans (intDivApp (some nonempty) none))))
  let _ ← kept "type-args-trans-plain" (six (typeArgsSubstitute plainApp plainApp (trans plainApp))) true
  let scalarNext ← IO.ofExcept (scalarProof.getObjVal? "refute" >>= (·.getObjVal? "proof"))
  let makers : List (String × (Json → Json)) := [
    ("leaf", fun a => jTag "leaf" [("value", typeArgsLeaf a)]),
    ("builtin", fun a => jTag "refute" [("proof", jTag "builtin" [("leaf", typeArgsLeaf a), ("next", scalarNext)])])
  ]
  for (name, make) in makers do
    rejected s!"type-args-{name}" (six (make (intDivApp (some #[]) none)))
    rejected s!"type-args-{name}-nonempty" (six (make (intDivApp (some nonempty) none)))
    let _ ← kept s!"type-args-{name}-plain" (six (make plainApp)) false (rowsRejected := true)
  -- Nested: only the signature of the application inside an argument of an application has the field.
  rejected "type-args-nested" (six (typeArgsSubstitute (intDivApp none (some (intDivApp (some nonempty) none))) plainApp))
  -- 4: the field in one of the six rows (a candidate row that is not adopted) rejects the whole document.
  let mixed := (six plain).set! 3 (typeArgsSubstitute (intDivApp (some nonempty) none) (intDivApp (some nonempty) none))
  rejected "type-args-one-row" mixed
  -- The field inside an unread field outside the rows is rejected too. A mismatch of the checked
  -- header fields is reported before the field.
  let unreadField := Json.mkObj [("typeArgs", Json.arr #[])]
  rejected "type-args-unread" (six plain) (extra := [("note", unreadField)])
  let _ ← kept "type-args-unread-plain" (six plain) true (extra := [("note", Json.mkObj [])])
  rejected "type-args-header" (six plain) (header := [("note", unreadField)])
  let _ ← kept "type-args-header-plain" (six plain) true (header := [("note", Json.mkObj [])])
  let headerError := "response version, basis, round or query SHA-256 does not match"
  let zeros := "".pushn (Char.ofNat 48) 64
  let basis ← IO.ofExcept (reqField queries "basis" "type-args")
  rejected "type-args-round" mixed (header := [("round", toJson (2 : Nat))]) (reason := headerError)
  rejected "type-args-version" mixed (header := [("version", toJson (4 : Nat))]) (reason := headerError)
  rejected "type-args-basis" mixed (header := [("basis", basis.setObjVal! "builtinsSha256" (Json.str zeros))])
    (reason := headerError)
  rejected "type-args-digest" mixed (header := [("queriesSha256", Json.str zeros)]) (reason := headerError)
  -- A document with a correct header whose responses cannot be read still reports the field
  -- before decoding the responses.
  rejected "type-args-bad-responses" (six plain) (header := [("responses", Json.str "bad"), ("note", unreadField)])
  let bad ← kept "type-args-bad-responses-plain" (six plain) false (header := [("responses", Json.str "bad")])
  if (bad.getObjValAs? String "stage").toOption != some "failed" ||
     canonical (← field bad "rejectedCertificates" "type-args-bad-responses-plain") != emptyArr then
    throw (IO.userError s!"proof-recheck [type-args-bad-responses-plain]: expected stage failed and no rejected certificates: {bad.compress}")
  IO.println ("proof-recheck type arguments: whole proof response rejected in substitute, trans, leaf, builtin, " ++
    "nested, one of six rows and unread fields; header mismatch reported first and the field before the response rows")

-- The one do-block of every case exceeds the default elaboration depth.
set_option maxRecDepth 2048 in
/--
Proof-recheck verification:
1. `check`: handwritten proof, bad path/index/premises/sorts/comparisonLimit/dependsOn,
   extra-response, bad-ticket, missing-work, budget-reservation, required-stop boundaries (6),
   selected-stop, unaccepted-stops, optional-branch without queries, optional-join stops & bad proof,
   above-production,
   sparse/restored-slot, sparse-two/restored-split, mixed/mixed-recheck, join-pending 2 rounds,
   record distinct contexts, projection declarations (`changed-sort`, `projection-A/B`),
   no-progress, bad-hash, strict replays (4),
   the type argument field in proof response documents (`checkTypeArgsRejection`).
2. `checkBatchStopBoundaries`: 6 stop boundaries via `surfaceCheckAll`.
3. `checkBatchCandidates`: full `SurfaceExchange` cycle on `mixed` + read-back tamper rejection.
-/
def runProofRecheck (roots : RepoRoots) (formalRoot solverExe outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let scExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheck"
  let scaExe := roots.formal / ".lake" / "build" / "bin" / "surfaceCheckAll"
  let mainDir := outDir / "main"
  writeRecheckFixtures formalRoot mainDir
  let recRef ← IO.mkRef (#[] : Array Json)
  let queryCase (name : String) (caseLbl? : Option String := none) (mult : Nat := 10) : IO (Json × Json) := do
    let lbl := caseLbl?.getD (name ++ "-initial")
    let (ex, res?, qDir, _) ← invokeRecheckTool scExe mainDir name lbl 0 "queries" none mult none recRef
    if (res?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false then
      throw (IO.userError s!"proof-recheck [{lbl}]: expected initial ok=false")
    return (← readFileStrict (qDir / "queries.json"), ex)
  let recheckCase (name caseLbl : String) (expExit : Nat) (qDoc : Json) (answers : Array Json)
      (prior : Array (Json × Array Json) := #[]) (mult : Nat := 10) :
      IO (Json × Option Json × System.FilePath × System.FilePath) := do
    let idx ← writeMultiRoundAnswerBundle (mainDir / (caseLbl ++ "-exchange")) (prior.push (qDoc, answers))
    invokeRecheckTool scExe mainDir name caseLbl expExit "recheck" (some idx) mult none recRef

  let okTrue := Json.mkObj [("ok", Json.bool true)]
  -- 1. handwritten
  let (queries, _) ← queryCase "return"
  let qrows ← IO.ofExcept (reqArr queries "queryRows" "return")
  if qrows.size != 6 then throw (IO.userError "proof-recheck: return queryRows != 6")
  let answers ← qrows.mapM fun q => IO.ofExcept (mkProvedRow q scalarProof #[recordWorkAction])
  let (exH, resH?, _, certsH) ← recheckCase "return" "handwritten" 0 queries answers.reverse
  if resH?.map canonical != some (canonical okTrue) || (exH.getObjValAs? String "stage").toOption != some "rechecked" then
    throw (IO.userError "proof-recheck [handwritten]: expected ok=true, rechecked")
  let hResps ← IO.ofExcept (reqArr exH "responses" "handwritten")
  let hObs ← IO.ofExcept (reqArr exH "observations" "handwritten")
  if (hResps.filter fun r => (r.getObjValAs? String "status").toOption == some "used").size != 1 ||
     (hResps.filter fun r => (r.getObjValAs? String "status").toOption == some "unused").size != 5 ||
     (hObs.filter fun r => (r.getObjValAs? String "status").toOption == some "used").size != 1 then
    throw (IO.userError "proof-recheck [handwritten]: used/unused counts mismatch")
  let restoredCerts ← IO.ofExcept (reqArr (← readFileStrict (certsH / "certificates.json")) "logicCertificates" "handwritten")
  let expCert := Json.arr #[Json.mkObj [("path", prKeyPath), ("index", toJson (0 : Nat)), ("certificate", scalarProof), ("actions", Json.arr #[recordWorkAction])]]
  if canonical (.arr restoredCerts) != canonical expCert then
    throw (IO.userError "proof-recheck [handwritten]: restored logicCertificates mismatch")

  -- 2. bad-path, bad-index
  for (field, repVal) in [("path", toJson #[0,0,1,0,1]), ("index", toJson (1 : Nat))] do
    let bad := answers.set! 0 (answers[0]!.setObjVal! field repVal)
    let (ex, res?, _, _) ← recheckCase "return" ("bad-" ++ field) 1 queries bad
    if (res?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
       !hasSubstr ((ex.getObjValAs? String "reason").toOption.getD "") "missing or duplicate response" then
      throw (IO.userError s!"proof-recheck [bad-{field}]: mismatch")

  -- 3. bad-premises, bad-sorts, bad-comparisonLimit, bad-dependsOn
  let q0Prems ← IO.ofExcept (reqArr qrows[0]! "premises" "q0")
  let q0Cand ← IO.ofExcept (reqField qrows[0]! "candidate" "q0")
  for (field, chg) in [
    ("premises", Json.arr q0Prems.reverse),
    ("sorts", toJson #["boolean"]),
    ("comparisonLimit", toJson (999999 : Nat)),
    ("dependsOn", Json.arr #[Json.mkObj [("path", toJson #[0, 99]), ("index", toJson (0 : Nat)), ("candidate", q0Cand)]])
  ] do
    let tRows := qrows.set! 0 (qrows[0]!.setObjVal! field chg)
    let tamp := queries.setObjVal! "queryRows" (.arr tRows)
    let (ex, res?, _, _) ← recheckCase "return" ("bad-" ++ field) 1 tamp answers
    if (res?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
       !hasSubstr ((ex.getObjValAs? String "reason").toOption.getD "") "recorded queries differ" then
      throw (IO.userError s!"proof-recheck [bad-{field}]: mismatch")

  -- 4. extra-response
  let extraQ := queries.setObjVal! "round" (toJson (2 : Nat))
  let (exE, resE?, _, _) ← recheckCase "return" "extra-response" 1 extraQ answers #[(queries, answers)]
  if resE?.map canonical != some (canonical okTrue) ||
     (exE.getObjValAs? String "reason").toOption != some "response supplied after the exchange ended" then
    throw (IO.userError "proof-recheck [extra-response]: mismatch")

  -- 5. bad-ticket, missing-work
  let expTrials := Json.arr #[
    Json.arr #[Json.bool true, Json.bool true],
    Json.arr #[Json.null, Json.bool false], Json.arr #[Json.null, Json.bool false],
    Json.arr #[Json.null, Json.bool false], Json.arr #[Json.null, Json.bool false],
    Json.arr #[Json.null, Json.bool false]
  ]
  for (nm, acts, cnt, rsn) in [
    ("bad-ticket", #[jTag "destroy" [("ticket", Json.arr #[toJson (0 : Nat), Json.str "body"])]], (1 : Nat), "malformed certificate or actions"),
    ("missing-work", #[], (1 : Nat), "usedOperations does not match the action count")
  ] do
    let bad0 := (answers[0]!.setObjVal! "actions" (Json.arr acts)).setObjVal! "usedOperations" (toJson cnt)
    let (ex, res?, _, _) ← recheckCase "return" nm 1 queries (answers.set! 0 bad0)
    let rejs ← IO.ofExcept (reqArr ex "rejectedCertificates" nm)
    let trials ← IO.ofExcept (reqArr ex "tableTrials" nm)
    let gotTrials := trials.map fun t => Json.arr #[(t.getObjVal? "accepted").toOption.getD Json.null, (t.getObjVal? "tried").toOption.getD Json.null]
    if (res?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some true ||
       (ex.getObjValAs? String "reason").toOption != some "rejectedCertificates" ||
       rejs.size != 1 || (rejs[0]!.getObjValAs? String "reason").toOption != some rsn ||
       canonical (.arr gotTrials) != canonical expTrials then
      throw (IO.userError s!"proof-recheck [{nm}]: mismatch")

  -- 6. return-open (multiplier=1): budget-reservation, required-stop-*, selected-stop, unaccepted-stops
  let (opened, _) ← queryCase "return-open" none 1
  let openRows ← IO.ofExcept (reqArr opened "queryRows" "return-open")
  for q in openRows do
    if (q.getObjValAs? Nat "comparisonLimit").toOption != some 73 then
      throw (IO.userError "proof-recheck [return-open]: comparisonLimit != 73")
  let baseOpen ← openRows.mapM fun q => IO.ofExcept (mkProvedRow q scalarProof #[])
  let mut badOpen := baseOpen
  let acts73 := (Array.replicate 72 recordWorkAction).push (jTag "create" [("cleanup", Json.str "body")])
  badOpen := badOpen.set! 0 (← IO.ofExcept (mkProvedRow openRows[0]! scalarProof acts73))
  let stop1 ← IO.ofExcept (mkStoppedRow openRows[1]! "comparisonStepsExhausted" (some 73))
  badOpen := badOpen.set! 1 stop1
  let (exBr, resBr?, _, _) ← recheckCase "return-open" "budget-reservation" 1 opened badOpen #[] 1
  let brExh ← IO.ofExcept (reqArr exBr "comparisonLimitExceeded" "budget-reservation")
  if (resBr?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some true ||
     (exBr.getObjValAs? String "reason").toOption != some "comparisonStepsExhausted" ||
     brExh.size != 2 then
    throw (IO.userError "proof-recheck [budget-reservation]: mismatch")
  for (used?, valid) in prStopBoundaries do
    let lbl := match used? with | some n => s!"required-stop-{n}" | none => "required-stop-None"
    let reqAns := baseOpen.set! 1 (← IO.ofExcept (mkStoppedRow openRows[1]! "comparisonStepsExhausted" used?))
    let (exS, resS?, _, _) ← recheckCase "return-open" lbl (if valid then 0 else 1) opened reqAns #[] 1
    let expStage := if valid then "rechecked" else "failed"
    let expReason : Json := if valid then Json.null else Json.str "comparisonStepsExhausted"
    let expUsedJ : Json := match used? with | some n => toJson n | none => Json.null
    let trials ← IO.ofExcept (reqArr exS "tableTrials" lbl)
    let exh ← IO.ofExcept (reqArr exS "comparisonLimitExceeded" lbl)
    if resS?.map canonical != some (canonical okTrue) ||
       (exS.getObjValAs? String "stage").toOption != some expStage ||
       canonical ((exS.getObjVal? "reason").toOption.getD Json.null) != canonical expReason ||
       (trials[0]!.getObjValAs? Bool "accepted").toOption != some true ||
       (valid && (exS.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[])) ||
       exh.size != 1 ||
       canonical ((exh[0]!.getObjVal? "candidate").toOption.getD Json.null) != canonical ((openRows[1]!.getObjVal? "candidate").toOption.getD Json.null) ||
       canonical ((exh[0]!.getObjVal? "usedOperations").toOption.getD Json.null) != canonical expUsedJ then
      throw (IO.userError s!"proof-recheck [{lbl}]: mismatch")
  let ownAns := baseOpen.set! 0 (← IO.ofExcept (mkStoppedRow openRows[0]! "comparisonStepsExhausted" (some 73)))
  let (exOwn, resOwn?, _, _) ← recheckCase "return-open" "selected-stop" 1 opened ownAns #[] 1
  let ownExh ← IO.ofExcept (reqArr exOwn "comparisonLimitExceeded" "selected-stop")
  if resOwn?.map canonical != some (canonical okTrue) ||
     (exOwn.getObjValAs? String "stage").toOption != some "failed" ||
     (exOwn.getObjValAs? String "reason").toOption != some "comparisonStepsExhausted" ||
     (exOwn.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) ||
     ownExh.size != 1 ||
     canonical ((ownExh[0]!.getObjVal? "candidate").toOption.getD Json.null) != canonical ((openRows[0]!.getObjVal? "candidate").toOption.getD Json.null) then
    throw (IO.userError "proof-recheck [selected-stop]: mismatch")
  let everyAns ← openRows.mapM fun q => IO.ofExcept (mkStoppedRow q "comparisonStepsExhausted" (some 73))
  let (exEv, resEv?, _, _) ← recheckCase "return-open" "unaccepted-stops" 1 opened everyAns #[] 1
  let evExh ← IO.ofExcept (reqArr exEv "comparisonLimitExceeded" "unaccepted-stops")
  let evTrials ← IO.ofExcept (reqArr exEv "tableTrials" "unaccepted-stops")
  if (resEv?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
     (exEv.getObjValAs? String "stage").toOption != some "failed" ||
     (exEv.getObjValAs? String "reason").toOption != some "comparisonStepsExhausted" ||
     evExh.size != 6 || !evTrials.all (fun t => (t.getObjValAs? Bool "tried").toOption == some true) then
    throw (IO.userError "proof-recheck [unaccepted-stops]: mismatch")

  -- 7. optional-branch: branch facts are proved by the structural certificate that keeps only the
  -- condition's own fact and `v = value`, so they produce no query (01-12 "Observation relations of
  -- value bindings and value-term substitution"). A disjunctive condition refinement is still accepted.
  let (exOpt0, resOpt0?, optQDir, _) ← invokeRecheckTool scExe mainDir "optional-branch" "optional-initial" 0 "queries" none 1 none recRef
  if resOpt0?.map canonical != some (canonical okTrue) then
    throw (IO.userError "proof-recheck [optional-initial]: expected ok=true")
  let optInitQ := optQDir / "queries.json"
  if ← optInitQ.pathExists then
    let rows0 ← IO.ofExcept (reqArr (← readFileStrict optInitQ) "queryRows" "optional-initial")
    if !rows0.isEmpty then
      throw (IO.userError "proof-recheck [optional-initial]: branch facts must not produce query rows")
  let optObs0 := match exOpt0.getObjVal? "observations" with
    | .ok (.arr xs) => xs
    | _ => #[]
  if optObs0.any (fun o => (o.getObjValAs? String "obligation").toOption == some "branchFact") then
    throw (IO.userError "proof-recheck [optional-initial]: unexpected branchFact observations")
  IO.println "optional branch: branch facts proved structurally without queries"

  -- optional-join: stops at the comparison limit of non-required queries are kept and an invalid
  -- certificate is rejected, on the queries of obligation `join` (07-04 "Properties proved"). The
  -- queries of the branch after the join (obligation `required`) get unproved answers.
  let joinPath : Json := toJson #[0, 1, 1, 0, 0, 0, 3]
  let (exOptJ, resOptJ?, optJQDir, _) ← invokeRecheckTool scExe mainDir "optional-join" "optional-join-initial" 0 "queries" none 1 none recRef
  if resOptJ?.map canonical != some (canonical okTrue) then
    throw (IO.userError "proof-recheck [optional-join-initial]: expected ok=true")
  let optQ ← readFileStrict (optJQDir / "queries.json")
  let optRows ← IO.ofExcept (reqArr optQ "queryRows" "optional-join-initial")
  let optObs ← IO.ofExcept (reqArr exOptJ "observations" "optional-join-initial")
  let reqObl := (optObs.filter fun o => (o.getObjValAs? String "status").toOption == some "required").map
    fun o => (o.getObjValAs? String "obligation").toOption.getD ""
  let expObl : Array String := (Array.replicate 6 #["join", "required"]).flatten
  if optRows.size != 12 || canonical ((optRows[0]!.getObjVal? "path").toOption.getD Json.null) != canonical joinPath ||
     reqObl != expObl then
    throw (IO.userError s!"proof-recheck [optional-join-initial]: expected 12 rows starting at the join path and join/required obligations, got {optRows.size} rows and {reqObl.toList}")
  let isJoin (q : Json) : Bool := canonical ((q.getObjVal? "path").toOption.getD Json.null) == canonical joinPath
  let optAnswers ← optRows.mapM fun q => do
    if isJoin q then
      IO.ofExcept (mkStoppedRow q "comparisonStepsExhausted" (some (← IO.ofExcept (reqNat q "comparisonLimit" "optional-join"))))
    else
      IO.ofExcept (mkUnprovedRow q)
  let optStops := optAnswers.filter fun a => (a.getObjValAs? String "status").toOption == some "stopped"
  if optStops.size != 6 then
    throw (IO.userError s!"proof-recheck [optional-join-initial]: expected 6 join stops, got {optStops.size}")
  let (exOpt1, resOpt1?, _, optCerts) ← recheckCase "optional-join" "optional-join-stops" 0 optQ optAnswers #[] 1
  let optExh ← IO.ofExcept (reqArr exOpt1 "comparisonLimitExceeded" "optional-join-stops")
  let projStop (r : Json) : Json := Json.mkObj [
    ("path", (r.getObjVal? "path").toOption.getD Json.null), ("index", (r.getObjVal? "index").toOption.getD Json.null),
    ("candidate", (r.getObjVal? "candidate").toOption.getD Json.null), ("status", (r.getObjVal? "status").toOption.getD Json.null),
    ("reason", (r.getObjVal? "reason").toOption.getD Json.null), ("usedOperations", (r.getObjVal? "usedOperations").toOption.getD Json.null)
  ]
  -- The selected bodies are the two of `need` and `probe`.
  if resOpt1?.map canonical != some (canonical okTrue) ||
     (exOpt1.getObjValAs? String "stage").toOption != some "rechecked" ||
     (exOpt1.getObjVal? "nextRound").toOption != some Json.null ||
     (← IO.ofExcept (reqArr exOpt1 "selectedBodies" "optional-join-stops")).size != 2 ||
     (exOpt1.getObjVal? "rejectedCertificates").toOption != some (Json.arr #[]) ||
     canonical (← readFileStrict (optCerts / "certificates.json")) != canonical (Json.mkObj [("logicCertificates", Json.arr #[])]) ||
     canonical (.arr (optExh.map projStop)) != canonical (.arr (optStops.map projStop)) then
    throw (IO.userError "proof-recheck [optional-join-stops]: mismatch")
  let optBad := optAnswers.set! 0 (← IO.ofExcept (mkProvedRow optRows[0]! (jTag "use" [("index", toJson (999 : Nat))]) #[]))
  let (exOpt2, resOpt2?, _, _) ← recheckCase "optional-join" "optional-join-bad-proof" 1 optQ optBad #[] 1
  let optRejs ← IO.ofExcept (reqArr exOpt2 "rejectedCertificates" "optional-join-bad-proof")
  if resOpt2?.map canonical != some (canonical okTrue) ||
     (exOpt2.getObjValAs? String "stage").toOption != some "failed" ||
     (exOpt2.getObjValAs? String "reason").toOption != some "rejectedCertificates" ||
     optRejs.size != 1 ||
     canonical ((optRejs[0]!.getObjVal? "query").toOption.getD Json.null) != canonical optRows[0]! ||
     (optRejs[0]!.getObjValAs? String "reason").toOption != some "malformed certificate or actions" then
    throw (IO.userError "proof-recheck [optional-join-bad-proof]: mismatch")
  IO.println "optional join: 6 stops retained, invalid optional proof rejected"

  -- 8. above-production
  let (openProd, _) ← queryCase "return-open" (some "return-open-production-initial") 10
  let opRows ← IO.ofExcept (reqArr openProd "queryRows" "return-open-prod")
  let mut opAns ← opRows.mapM fun q => IO.ofExcept (mkProvedRow q scalarProof #[])
  opAns := opAns.set! 0 (← IO.ofExcept (mkProvedRow opRows[0]! scalarProof (Array.replicate 74 recordWorkAction)))
  opAns := opAns.set! 1 (← IO.ofExcept (mkUnsupportedRow opRows[1]! "unsupported term"))
  opAns := opAns.set! 2 (← IO.ofExcept (mkStoppedRow opRows[2]! "coefficientRepresentation" (some 5)))
  let (exAp, resAp?, _, _) ← recheckCase "return-open" "above-production" 0 openProd opAns
  let aboveArr ← IO.ofExcept (reqArr exAp "aboveProductionLimit" "above-production")
  let apResps ← IO.ofExcept (reqArr exAp "responses" "above-production")
  if resAp?.map canonical != some (canonical okTrue) ||
     (exAp.getObjVal? "comparisonLimitExceeded").toOption != some (Json.arr #[]) ||
     aboveArr.size != 1 ||
     (aboveArr[0]!.getObjValAs? Nat "usedOperations").toOption != some 74 ||
     ((aboveArr[0]!.getObjVal? "query").toOption.bind (fun q => (q.getObjValAs? Nat "productionLimit").toOption)) != some 73 ||
     (apResps[1]!.getObjValAs? String "status").toOption != some "unsupported" ||
     (apResps[1]!.getObjValAs? String "reason").toOption != some "unsupported term" ||
     (apResps[1]!.getObjVal? "usedOperations").toOption != some Json.null ||
     (apResps[2]!.getObjValAs? String "status").toOption != some "stopped" ||
     (apResps[2]!.getObjValAs? String "reason").toOption != some "coefficientRepresentation" ||
     (apResps[2]!.getObjValAs? Nat "usedOperations").toOption != some 5 then
    throw (IO.userError "proof-recheck [above-production]: mismatch")

  -- 9. sparse (restored-slot)
  let (sparseQ, sparseEx) ← queryCase "sparse"
  let spObs ← IO.ofExcept (reqArr sparseEx "observations" "sparse")
  let expOmit0 := Json.mkObj [("count", toJson (1 : Nat)), ("indices", toJson #[0])]
  for o in spObs do
    if canonical ((o.getObjVal? "omittedSortSlots").toOption.getD Json.null) != canonical expOmit0 then
      throw (IO.userError "proof-recheck [sparse]: omittedSortSlots != [0]")
  let sproof := jTag "substitute" [
    ("predicate", scanReturnGoal), ("left", jVar 0), ("right", jVar 0),
    ("eq", Json.str "refl"), ("proof", scalarProof), ("mode", Json.str "structural")
  ]
  let spRows ← IO.ofExcept (reqArr sparseQ "queryRows" "sparse")
  let spAns ← spRows.mapM fun q => IO.ofExcept (mkProvedRow q sproof #[])
  let (exSp, resSp?, _, certsSp) ← recheckCase "sparse" "restored-slot" 0 sparseQ spAns
  let spCerts ← IO.ofExcept (reqArr (← readFileStrict (certsSp / "certificates.json")) "logicCertificates" "sparse")
  if (resSp?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some true ||
     (exSp.getObjValAs? String "stage").toOption != some "rechecked" || spCerts.size != 1 then
    throw (IO.userError "proof-recheck [restored-slot]: recheck mismatch")
  let encSub ← IO.ofExcept ((← IO.ofExcept (reqField spCerts[0]! "certificate" "sp")).getObjVal? "substitute")
  if canonical ((encSub.getObjVal? "left").toOption.getD Json.null) != canonical (jVar 1) ||
     canonical ((encSub.getObjVal? "right").toOption.getD Json.null) != canonical (jVar 1) ||
     canonical ((encSub.getObjVal? "predicate").toOption.getD Json.null) != canonical scanReturnGoal then
    throw (IO.userError "proof-recheck [restored-slot]: encoded substitute slot mismatch")

  -- 10. sparse-two (restored-split)
  let (sp2Q, sp2Ex) ← queryCase "sparse-two"
  let sp2Rows ← IO.ofExcept (reqArr sp2Q "queryRows" "sparse-two")
  let sp2Obs ← IO.ofExcept (reqArr sp2Ex "observations" "sparse-two")
  let expOmit1 := Json.mkObj [("count", toJson (1 : Nat)), ("indices", toJson #[1])]
  if sp2Rows.size != 6 || sp2Obs.size != 6 then throw (IO.userError "proof-recheck [sparse-two]: count != 6")
  for i in [:6] do
    let q := sp2Rows[i]!; let o := sp2Obs[i]!
    let prems ← IO.ofExcept (reqArr q "premises" "sp2")
    if canonical ((o.getObjVal? "omittedSortSlots").toOption.getD Json.null) != canonical expOmit1 ||
       canonical ((q.getObjVal? "sorts").toOption.getD Json.null) != canonical (toJson #["integer", "integer"]) ||
       prems.size < 3 ||
       canonical prems[2]! != canonical (jRel "lt" (jVar 1) (jVar 0)) ||
       canonical ((q.getObjVal? "goal").toOption.getD Json.null) != canonical (jRel "le" (jVar 1) (jVar 0)) then
      throw (IO.userError "proof-recheck [sparse-two]: query/obs shape mismatch")
  let splitProof := linearRefutation 5 #[(2, 1), (5, 1)] 8 (some 2)
  let sp2Ans ← sp2Rows.mapM fun q => IO.ofExcept (mkProvedRow q splitProof #[])
  let (exSp2, resSp2?, _, certsSp2) ← recheckCase "sparse-two" "restored-split" 0 sp2Q sp2Ans
  let sp2Certs ← IO.ofExcept (reqArr (← readFileStrict (certsSp2 / "certificates.json")) "logicCertificates" "sp2")
  if resSp2?.map canonical != some (canonical okTrue) ||
     (exSp2.getObjValAs? String "stage").toOption != some "rechecked" ||
     sp2Certs.size != 1 ||
     canonical ((sp2Certs[0]!.getObjVal? "certificate").toOption.getD Json.null) != canonical splitProof then
    throw (IO.userError "proof-recheck [restored-split]: mismatch")

  -- 11. mixed (mixed-recheck)
  let (mixedQ, _) ← queryCase "mixed"
  let mRows ← IO.ofExcept (reqArr mixedQ "queryRows" "mixed")
  if mRows.size != 12 then throw (IO.userError "proof-recheck [mixed]: expected 12 queryRows")
  let pipeProof := linearRefutation 8 #[(4, 1), (8, 1)] 9 none
  let mut mixedAns : Array Json := #[]
  for q in mRows do
    let qp ← IO.ofExcept (reqField q "path" "mixed")
    let prio ← IO.ofExcept (reqNat q "priority" "mixed")
    if canonical qp == canonical prPipedPath && prio == 2 then
      mixedAns := mixedAns.push (← IO.ofExcept (mkProvedRow q pipeProof #[]))
    else if canonical qp == canonical prDirectPath && prio == 0 then
      mixedAns := mixedAns.push (← IO.ofExcept (mkProvedRow q scalarProof #[]))
    else
      mixedAns := mixedAns.push (← IO.ofExcept (mkUnprovedRow q))
  let (exMix, resMix?, _, certsMix) ← recheckCase "mixed" "mixed-recheck" 0 mixedQ mixedAns
  let mTrials ← IO.ofExcept (reqArr exMix "tableTrials" "mixed")
  let mCerts := mTrials.map fun t => (t.getObjValAs? Nat "certificates").toOption.getD 99
  let mAcc := mTrials.map fun t => (t.getObjVal? "accepted").toOption.getD (Json.str "?")
  let mTried := mTrials.map fun t => (t.getObjValAs? Bool "tried").toOption.getD false
  let mSel ← IO.ofExcept (reqArr exMix "selectedBodies" "mixed")
  let mSelProj := mSel.map fun r => Json.arr #[(r.getObjVal? "path").toOption.getD Json.null, (r.getObjVal? "candidate" >>= (·.getObjVal? "bindingMode")).toOption.getD Json.null]
  let expMSel := Json.arr #[
    Json.arr #[toJson #[0,0,1], Json.str "related"],
    Json.arr #[toJson #[0,1,1], Json.str "related"],
    Json.arr #[toJson #[0,2,1], Json.str "ordinary"]
  ]
  let mixedTable ← IO.ofExcept (reqArr (← readFileStrict (certsMix / "certificates.json")) "logicCertificates" "mixed")
  let mixedPaths := mixedTable.map fun r => (r.getObjVal? "path").toOption.getD Json.null
  if resMix?.map canonical != some (canonical okTrue) ||
     (exMix.getObjValAs? String "stage").toOption != some "rechecked" ||
     mCerts != #[1, 1, 2, 1, 1, 1] ||
     canonical (.arr mAcc) != canonical (Json.arr #[Json.bool false, Json.bool false, Json.bool true, Json.null, Json.null, Json.null]) ||
     mTried != #[true, true, true, false, false, false] ||
     canonical (.arr mSelProj) != canonical expMSel ||
     canonical (.arr mixedPaths) != canonical (Json.arr #[prDirectPath, prPipedPath]) then
    throw (IO.userError "proof-recheck [mixed-recheck]: mismatch")

  -- 12. join-pending (round 1 & round 2)
  let (joinQ, joinEx0) ← queryCase "join-pending"
  let jObs ← IO.ofExcept (reqArr joinEx0 "observations" "join-pending")
  let jOnJoin := jObs.filter fun o => (o.getObjVal? "query" >>= (·.getObjVal? "path")).toOption.map canonical == some (canonical prJoinPath)
  if jOnJoin.isEmpty || !jOnJoin.all (fun o => (o.getObjValAs? String "obligation").toOption == some "join") then
    throw (IO.userError "proof-recheck [join-pending]: join obligation mismatch")
  let jRows ← IO.ofExcept (reqArr joinQ "queryRows" "join-pending")
  let declines ← jRows.mapM fun q => IO.ofExcept (mkUnprovedRow q)
  let (exJ1, resJ1?, j1Out, _) ← recheckCase "join-pending" "join-round-1" 0 joinQ declines
  if (resJ1?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
     (exJ1.getObjValAs? Nat "nextRound").toOption != some 2 then
    throw (IO.userError "proof-recheck [join-round-1]: mismatch")
  let secondQ ← readFileStrict (j1Out / "queries.json")
  let secondRows ← IO.ofExcept (reqArr secondQ "queryRows" "join-round-1")
  let j1Changes ← IO.ofExcept (reqArr exJ1 "changes" "join-round-1")
  let hasReverse := secondRows.any fun q => (q.getObjVal? "path").toOption.map canonical == some (canonical prReversePath)
  let hasArgChange := j1Changes.any fun c =>
    (c.getObjVal? "path").toOption.map canonical == some (canonical prArgumentPath) &&
    (c.getObjVal? "before" >>= (·.getObjVal? "premises")).toOption.map canonical != (c.getObjVal? "after" >>= (·.getObjVal? "premises")).toOption.map canonical
  if !hasReverse || !hasArgChange then
    throw (IO.userError "proof-recheck [join-round-1]: reverse query or argument context change missing")
  let declines2 ← secondRows.mapM fun q => IO.ofExcept (mkUnprovedRow q)
  let (exJ2, resJ2?, _, _) ← recheckCase "join-pending" "join-round-2" 1 secondQ declines2 #[(joinQ, declines)]
  if (resJ2?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
     (exJ2.getObjValAs? String "reason").toOption != some "proof response round limit exceeded" ||
     (exJ2.getObjVal? "nextRound").toOption != some Json.null then
    throw (IO.userError "proof-recheck [join-round-2]: mismatch")

  -- 13. record (distinct-contexts-no-proof) + checkProjectionDeclarations
  let (recQ, _) ← queryCase "record"
  let recRows ← IO.ofExcept (reqArr recQ "queryRows" "record")
  let recCounts ← recRows.mapM fun q => do return (← IO.ofExcept (reqArr q "premises" "record")).size
  if recCounts != #[14, 14, 12, 14, 14, 12] then
    throw (IO.userError "proof-recheck [record]: premise counts mismatch")
  let recDeclines ← recRows.mapM fun q => IO.ofExcept (mkUnprovedRow q)
  let (exRec, resRec?, _, _) ← recheckCase "record" "distinct-contexts-no-proof" 1 recQ recDeclines
  let recResps ← IO.ofExcept (reqArr exRec "responses" "record")
  let recTrials ← IO.ofExcept (reqArr exRec "tableTrials" "record")
  if (resRec?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
     recResps.size != 6 || recTrials.any (fun t => (t.getObjValAs? Bool "accepted").toOption == some true) then
    throw (IO.userError "proof-recheck [distinct-contexts-no-proof]: mismatch")
  checkProjectionDeclarations formalRoot scExe mainDir recQ recRef

  -- 14. no-progress & bad-hash
  let retDeclines ← qrows.mapM fun q => IO.ofExcept (mkUnprovedRow q)
  let (exNp, resNp?, _, _) ← recheckCase "return" "no-progress" 1 queries retDeclines
  let npObs := (← IO.ofExcept (reqArr exNp "observations" "no-progress")).filter fun o =>
    (o.getObjValAs? String "reason").toOption == some "required query was not proved"
  if (resNp?.bind (fun r => (r.getObjValAs? Bool "ok").toOption)) != some false ||
     !((exNp.getObjValAs? String "reason").toOption.getD "").startsWith "no progress:" ||
     npObs.size != 6 then
    throw (IO.userError "proof-recheck [no-progress]: mismatch")
  let badHashIdx ← writeMultiRoundAnswerBundle (mainDir / "bad-hash-exchange") #[(queries, answers)]
  let q1Path := badHashIdx.parent.getD mainDir / "queries-1.json"
  let q1Txt ← IO.FS.readFile q1Path
  IO.FS.writeFile q1Path (q1Txt.replace "\"version\"" "\"Version\"")
  let (exBh, resBh?, _, _) ← invokeRecheckTool scExe mainDir "return" "bad-hash" 2 "recheck" (some badHashIdx) 10 none recRef
  if canonical exBh != canonical (Json.mkObj []) || resBh?.isSome then
    throw (IO.userError "proof-recheck [bad-hash]: expected empty report on hash mismatch")

  -- 15. strict replays (4 cases)
  let corpusP := mainDir / "corpus.json"
  let cDoc0 ← readFileStrict corpusP
  writePretty corpusP (← IO.ofExcept (updateNamedInputInDoc cDoc0 "mixed" fun r => pure (r.setObjVal! "logicCertificates" (.arr mixedTable))))
  let (_, resSt1?, _, _) ← invokeRecheckTool scExe mainDir "mixed" "strict-same-table" 0 "strict" none 10 none recRef
  if resSt1?.map canonical != some (canonical okTrue) then
    throw (IO.userError "proof-recheck [strict-same-table]: mismatch")
  let filteredTable := mixedTable.filter fun r => (r.getObjVal? "path").toOption.map canonical != some (canonical prPipedPath)
  writePretty corpusP (← IO.ofExcept (updateNamedInputInDoc cDoc0 "mixed" fun r => pure (r.setObjVal! "logicCertificates" (.arr filteredTable))))
  let (_, resSt2?, _, _) ← invokeRecheckTool scExe mainDir "mixed" "strict-missing-row" 1 "strict" none 10 none recRef
  let expSt2 := Json.mkObj [("ok", Json.bool false), ("error", Json.mkObj [("path", toJson #[0,2,1]), ("reason", Json.str "type or certificate check failed")])]
  if resSt2?.map canonical != some (canonical expSt2) then
    throw (IO.userError "proof-recheck [strict-missing-row]: mismatch")
  let (_, resSt3?, _, _) ← invokeRecheckTool scExe mainDir "return-proof" "strict-positive" 0 "strict" none 10 none recRef
  if resSt3?.map canonical != some (canonical okTrue) then
    throw (IO.userError "proof-recheck [strict-positive]: mismatch")
  let (_, resSt4?, _, _) ← invokeRecheckTool scExe mainDir "return-wrong-index" "strict-negative" 1 "strict" none 10 none recRef
  if (resSt4?.bind (fun r => (r.getObjVal? "error" >>= (·.getObjValAs? String "reason")).toOption)) != some "type or certificate check failed" then
    throw (IO.userError "proof-recheck [strict-negative]: mismatch")

  -- 15b. the type argument field in proof response documents (fresh fixtures)
  checkTypeArgsRejection formalRoot scExe (outDir / "type-args") recRef

  -- 16. checkBatchStopBoundaries
  let batchRecsRef ← IO.mkRef (#[] : Array Json)
  checkBatchStopBoundaries formalRoot scaExe (outDir / "batch-stop-boundaries") batchRecsRef

  -- 17. checkBatchCandidates
  let candSummary ← checkBatchCandidates roots formalRoot solverExe (outDir / "batch-candidates")

  let caseRecs ← recRef.get
  let batchRecs ← batchRecsRef.get
  let summary := Json.mkObj [
    ("passed", Json.bool true),
    ("caseCount", toJson caseRecs.size),
    ("cases", Json.arr caseRecs),
    ("batchStopBoundaries", Json.arr batchRecs),
    ("batchCandidates", candSummary)
  ]
  writePretty (outDir / "proof-recheck.json") summary
  IO.println s!"proof-recheck: all {caseRecs.size} cases + {batchRecs.size} batch stops + batch candidates passed"


/-- `record-projection` command entry point. -/
def cliMainRecordProjection (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let s ← cliReqPathOpt args "--solver"
  let o ← cliReqPathOpt args "--output"
  runRecordProjection roots fRoot s o
  return 0

/-- `certificate-scan` command entry point. -/
def cliMainCertificateScan (args : List String) : IO UInt32 := do
  let roots ← resolveFormalOnlyRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let pExe := (cliGetOpt args "--plan").map System.FilePath.mk |>.getD (roots.formal / ".lake" / "build" / "bin" / "formalPlan")
  let o ← cliReqPathOpt args "--output"
  runCertificateScan roots fRoot pExe o
  return 0

/-- `proof-recheck` command entry point. -/
def cliMainProofRecheck (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let s ← cliReqPathOpt args "--solver"
  let o ← cliReqPathOpt args "--output"
  runProofRecheck roots fRoot s o
  return 0

end FormalSuite.Proof.Group4Proof
