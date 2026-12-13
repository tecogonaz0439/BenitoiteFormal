/-
Group 4 proof stages:
- Complete Lean port of `tests/certificate_scan_inputs.py` (all 18 corpus-21/table-10 fixtures)
- `record-projection`: exact port of `tests/test_record_projection.py`
  (`check` + `check_rust_answers` + handwritten `conjunction_proof` recheck & strict +
   `check_missing_field` + `check_fixed_measure_answers` across all 7 measure ops)
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.Process

namespace FormalSuite.Proof.Group4Proof
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process

/-! ## 1. Exact port of `tests/certificate_scan_inputs.py` -/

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

/-- The 4 additional inputs appended by `tests/test_proof_recheck.py:fixtures`
    (`sparse`, `sparse-two`, `mixed`, `optional-branch`). -/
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
  return #[sparseRow, sparseTwoRow, mixedRow, optRow]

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

/-- Exact port of `tests/test_proof_recheck.py:fixtures` (18 base + 4 extra = 22 inputs). -/
def writeRecheckFixtures (formalRoot outDir : System.FilePath) : IO Unit :=
  writeScanCorpusWith formalRoot outDir (allScanCases ++ extraRecheckCases)

/-! ## 2. `record-projection` (exact port of `tests/test_record_projection.py`) -/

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
  let res ← runManaged { cmd := scExe.toString, args := args, timeoutSec := some 60 }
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
    ("version", toJson (1 : Nat)),
    ("basis", basis),
    ("round", toJson rnd),
    ("queriesSha256", Json.str qSha),
    ("responses", Json.arr answers)
  ]
  writePretty rPath respDoc
  let rRef ← makeArtifactRef baseDir rPath
  let idxDoc := Json.mkObj [
    ("version", toJson (1 : Nat)),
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
  writePretty reqP (Json.mkObj [("version", toJson (1 : Nat)), ("basis", basis), ("round", toJson (1 : Nat)), ("queryRows", Json.arr rows)])
  let res ← runManaged {
    cmd := solverExe.toString
    args := #[(root / "corpus.json").toString, (root / "builtins.json").toString, (root / "stdlib.json").toString, reqP.toString, respP.toString]
    timeoutSec := some 60
  }
  if res.exitCode != 0 || !(← respP.pathExists) then
    throw (IO.userError s!"record-projection measure solver failed (exit={res.exitCode}): {res.stderr}")
  let answered ← readFileStrict respP
  if (answered.getObjValAs? Nat "version").toOption != some 1 || (answered.getObjValAs? Nat "round").toOption != some 1 then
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
Exact port of `tests/test_record_projection.py`:
1. Initial query collection on `record` fixture + exact 6-row query shape check
2. Rust `answer_proof_queries` recheck (ok=true, stage=rechecked, rejectedCertificates=[], 5 unused + 1 used)
3. Handwritten `conjunction_proof` recheck, certificate emission check, and strict replay check
4. `check_missing_field`: missing-field mutation -> 12 queries, rejectedCertificates on all 6 missing-field rows, strict rejection
5. `check_fixed_measure_answers`: all 7 fixed field measure ops proved by `answer_proof_queries`.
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
  let sRes ← runManaged {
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
    ("version", toJson (1 : Nat)),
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
  -- 3. Handwritten conjunction_proof recheck + certificate verification + strict replay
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
  let mfPath : Json := toJson #[0, 0, 1, 0, 0, 20]
  let mut expMfShapes : Array Json := #[]
  for (mode, cnt) in candidates do
    expMfShapes := expMfShapes.push (Json.arr #[keyPath, toJson (0 : Nat), Json.str mode, toJson cnt, toJson #["integer", "integer", "integer", "integer"], expGoal])
    expMfShapes := expMfShapes.push (Json.arr #[mfPath, toJson (0 : Nat), Json.str mode, toJson (7 : Nat), toJson #["data", "integer", "integer"], mfGoal])
  let gotMfShapes ← IO.ofExcept (mfRows.mapM queryShapeJson)
  if canonical (.arr gotMfShapes) != canonical (.arr expMfShapes) then
    throw (IO.userError "record-projection: missing-field query shapes differ")
  let expPrem0 := recordGoal (jVar 0)
  for i in [:candidates.size] do
    let prems ← IO.ofExcept (reqArr mfRows[2 * i + 1]! "premises" "mf query")
    if prems.isEmpty || canonical prems[0]! != canonical expPrem0 then
      throw (IO.userError s!"record-projection: missing-field premise[0] differs at {i}")
  let wrongProof := jTag "use" [("index", toJson (0 : Nat))]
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
    Json.arr #[mfPath, toJson (0 : Nat), Json.str mode, Json.str "rejectedCertificate", Json.str "malformed certificate or actions"]
  if canonical (.arr gotRej) != canonical (.arr expRej) then
    throw (IO.userError "record-projection: missing-field rejectedCertificates list differs")
  let mfStrictCorpus ← IO.ofExcept (updateRecordInputInCorpus mfCorpus fun r =>
    pure (r.setObjVal! "logicCertificates" (Json.arr #[
      Json.mkObj [("path", keyPath), ("index", toJson (0 : Nat)), ("certificate", conjunctionProof true), ("actions", Json.arr #[recordWorkAction])],
      Json.mkObj [("path", mfPath), ("index", toJson (0 : Nat)), ("certificate", wrongProof), ("actions", Json.arr #[recordWorkAction])]
    ])))
  writePretty (mfDir / "corpus.json") mfStrictCorpus
  let (_, mfStrictRes, _, _) ← invokeSurfaceCheck scExe mfDir "record" "missing-field-strict" 1 "strict"
  if canonical mfStrictRes != canonical expFailure then
    throw (IO.userError "record-projection: missing-field strict check mismatch")
  -- 5. Fixed 7 measure ops check
  let measureCnt ← checkFixedMeasureAnswers formalRoot solverExe (outDir / "measure-fixture")
  let summary := Json.mkObj [
    ("passed", Json.bool true),
    ("fixtureCount", toJson (allScanCases.size + extraRecheckCases.size)),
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
  IO.println s!"record-projection: all checks passed (fixtures={allScanCases.size + extraRecheckCases.size}, queries={qRows.size}, missingFieldRejected={rejCerts.size}, measures={measureCnt})"

end FormalSuite.Proof.Group4Proof
