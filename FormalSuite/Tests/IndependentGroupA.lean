/-
Ported independent exchange stages (Group A: 4 stages):
1. `width-independent` (all 4 methods)
2. `batch3-independent` (all 6 methods)
3. `batch2-independent` (all 8 methods)
4. `try-independent` (all 9 methods)

Every method runs the exact compiled Lean executables and verifies every positive count
and negative diagnostic/reason/path checked by the independent exchange suites.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalSuite.Tests.IndependentCommon

namespace FormalSuite.Tests.IndependentGroupA
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalSuite.Tests.IndependentCommon

/-! ### 1. `width-independent` -/

private def widthBase (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", toJson name)])]

private def widthHeader (ret : Json) (params : List Json := []) : Json :=
  let names : List String :=
    if params.length == 1 then ["x"]
    else if params.length == 2 then ["left", "right"]
    else []
  Json.mkObj [
    ("tparams", Json.arr #[]), ("neffs", toJson (0 : Nat)),
    ("names", toJson names), ("params", Json.arr params.toArray),
    ("ret", ret), ("eff", Json.arr #[]),
    ("tparamKinds", Json.arr #[]), ("effParams", Json.arr #[]),
    ("rangeParams", Json.arr #[]), ("proofSteps", Json.null)
  ]

private def widthPrimitive (name : String) : Json :=
  Json.mkObj [("name", toJson name), ("kind", toJson "primitive"), ("owner", Json.null)]

private def widthDef (idx : Nat) (name : String) (ret expr core : Json)
    (view : Array String) (params : List Json := []) : Json :=
  let h := widthHeader ret params
  Json.mkObj [
    ("name", toJson s!"{name} (fn:{idx})"),
    ("scope", Json.mkObj [("inScope", Json.mkObj [
      ("surface", Json.mkObj [
        ("package", toJson "author"), ("coverageView", toJson view), ("header", h),
        ("body", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", ret), ("inner", expr)])])])]),
        ("dictParams", Json.arr #[]), ("implementation", Json.null), ("method", Json.null),
        ("supers", Json.arr #[]), ("effectiveProofSteps", Json.null)
      ]),
      ("core", Json.mkObj [("header", h), ("body", core), ("lambdaEffects", Json.arr #[]), ("supers", Json.arr #[])])
    ])]),
    ("annotations", Json.mkObj [])
  ]

private def buildWidthInputs (fixtureRoot : System.FilePath) (fixturePath : System.FilePath) : IO (Json × Json × Json × Array String) := do
  let fixture ← readFileStrict fixturePath
  let (table, view) ← loadStandardMeta fixtureRoot
  let lits ← IO.ofExcept (reqArr fixture "literals" "width fixture")
  let negs ← IO.ofExcept (reqArr fixture "directNegations" "width fixture")
  let ops ← IO.ofExcept (reqArr fixture "operators" "width fixture")
  let negCore ← IO.ofExcept (reqField fixture "negCore" "width fixture")
  let binCore ← IO.ofExcept (reqField fixture "binaryCore" "width fixture")
  let interpCore ← IO.ofExcept (reqField fixture "interpolationCore" "width fixture")
  let typesVer ← IO.ofExcept (getAt fixture ["exchangeVersions", "types"] >>= (·.getNat?))
  let mut defs : Array Json := #[]
  let mut prims : Array Json := #[]
  for row in lits ++ negs do
    let nm ← IO.ofExcept (reqStr row "name" "width row")
    let ty ← IO.ofExcept (reqStr row "type" "width row")
    let val ← IO.ofExcept (reqField row "value" "width row")
    let expr := match row.getObjVal? "surface" with
      | .ok s => s
      | .error _ => Json.mkObj [("literal", Json.mkObj [("value", val)])]
    let core := Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", val)])])])]
    defs := defs.push (widthDef defs.size nm (widthBase ty) expr core view)
  for op in ops do
    let opName ← IO.ofExcept (reqStr op "name" "width op")
    let opKind ← IO.ofExcept (reqStr op "op" "width op")
    let ty ← IO.ofExcept (reqField op "operand" "width op")
    let unary := opKind == "neg"
    let params := if unary then [ty] else [ty, ty]
    let expr := if unary then
      Json.mkObj [("neg", Json.mkObj [("operand", ty), ("inner", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])])]
    else
      Json.mkObj [("binary", Json.mkObj [
        ("op", toJson opKind), ("operand", ty),
        ("lhs", Json.mkObj [("local", Json.mkObj [("index", toJson (1 : Nat))])]),
        ("rhs", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])
      ])]
    let core := replaceStrInJson "$primitive" opName (if unary then negCore else binCore)
    defs := defs.push (widthDef defs.size opName ty expr core view params)
    prims := prims.push (widthPrimitive opName)
  for ty in ["Integer8", "Integer16", "Integer32", "UnsignedInteger16",
             "UnsignedInteger32", "UnsignedInteger64", "Float32", "UnsignedInteger8"] do
    let nm := s!"{if ty == "UnsignedInteger8" then "Byte" else ty}.toString"
    let expr := Json.mkObj [("interpolation", Json.mkObj [
      ("parts", Json.arr #[Json.mkObj [("converted", Json.mkObj [("ty", widthBase ty)])]]),
      ("es", Json.arr #[Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]]),
      ("converters", Json.arr #[Json.mkObj [("primName", Json.mkObj [
        ("name", toJson nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
      ])]])
    ])]
    let core := replaceStrInJson "$primitive" nm interpCore
    defs := defs.push (widthDef defs.size nm (widthBase "String") expr core view [widthBase ty])
    prims := prims.push (widthPrimitive nm)
  let scopeAcc := Json.mkObj [
    ("patterns", Json.arr #[]), ("hosts", Json.arr #[]),
    ("limits", Json.mkObj [
      ("body", Json.mkObj [("operations", toJson (1000000 : Nat)), ("items", toJson (1000000 : Nat))]),
      ("whole", Json.mkObj [("operations", toJson (10000000 : Nat)), ("items", toJson (10000000 : Nat))])
    ])
  ]
  let corpus := Json.mkObj [
    ("version", toJson (versionOf "corpus")),
    ("standardTable", table),
    ("annotations", Json.mkObj [("tailMatch", Json.arr #[toJson (0 : Nat), toJson (0 : Nat)])]),
    ("inputs", Json.arr #[Json.mkObj [
      ("group", toJson "golden"), ("name", toJson "width-exchange"),
      ("dataTypes", Json.arr #[]), ("excluded", Json.arr #[]),
      ("definitions", Json.arr defs), ("constants", Json.arr #[]),
      ("ops", Json.arr #[]), ("effects", Json.arr #[]), ("primOps", Json.arr #[]),
      ("issuerEffects", Json.arr #[]), ("handlerObservations", Json.arr #[]),
      ("classes", Json.arr #[]), ("impls", Json.arr #[]),
      ("candidates", Json.arr #[]), ("aliases", Json.arr #[]),
      ("records", Json.arr #[]), ("testers", Json.arr #[]),
      ("externals", Json.arr #[]), ("logicCertificates", Json.arr #[]),
      ("scopeAcceptance", scopeAcc)
    ]])
  ]
  let builtins := Json.mkObj [
    ("version", toJson typesVer), ("standardTable", table),
    ("inputs", Json.arr #[Json.mkObj [
      ("group", toJson "golden"), ("name", toJson "width-exchange"),
      ("primitives", Json.arr prims), ("effects", Json.arr #[toJson "State"]), ("dataDecls", Json.arr #[])
    ]])
  ]
  let stdlib := Json.mkObj [
    ("version", toJson typesVer), ("standardTable", table),
    ("inputs", Json.arr #[Json.mkObj [
      ("group", toJson "golden"), ("name", toJson "width-exchange"),
      ("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])
    ]])
  ]
  return (corpus, builtins, stdlib, view)

private def runWidthBundle (rec : CallRecorder) (corpus builtins stdlib : Json) :
    IO (List (String × ToolResult)) := do
  let data : FiveFiles := { corpus, builtins, stdlib }
  let mut out : List (String × ToolResult) := []
  for tool in ["surfaceCheck", "desugarDiff", "builtinCheck", "surfaceCheckAll"] do
    let r ← runEntryTool rec tool data "width-exchange"
    out := out ++ [(tool, r)]
  return out

def runWidthIndependent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixturePath := fixtureOverride?.getD (fRoot / "tests" / "width-exchange.json")
  withStageTmp roots "width" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_literals_negation_operators_and_interpolation" fun rec => do
      let (corpus, builtins, stdlib, _) ← buildWidthInputs fRoot fixturePath
      let defs ← IO.ofExcept (getAt corpus ["inputs", "0", "definitions"] >>= (·.getArr?))
      let prims ← IO.ofExcept (getAt builtins ["inputs", "0", "primitives"] >>= (·.getArr?))
      let count := defs.size
      let results ← runWidthBundle rec corpus builtins stdlib
      for (tool, tr) in results do
        assertEqIO s!"width valid {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck.result" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
          assertEqIO "surfaceCheck.definitions" (← IO.ofExcept (reqNat rep "definitions" tool)) count
        else if tool == "desugarDiff" then
          assertJsonEq "desugarDiff.defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson count), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        else if tool == "builtinCheck" then
          assertEqIO "builtinCheck.errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "builtinCheck.converted" (← IO.ofExcept (getAt rep ["inputs", "0", "converted"] >>= (·.getNat?))) prims.size
        else
          assertEqIO "surfaceCheckAll.matched" (← IO.ofExcept (getAt rep ["counts", "matched"] >>= (·.getNat?))) count
          assertEqIO "surfaceCheckAll.fullyChecked" (← IO.ofExcept (reqNat rep "fullyCheckedInputs" tool)) 1
          assertEqIO "surfaceCheckAll.excluded" (← IO.ofExcept (reqNat rep "excludedInputs" tool)) 0)
    methods := methods.push (← runMethod roots tmp "test_invalid_width_and_unsigned_values" fun rec => do
      let cases : List (String × String × Json × String) := [
        ("unknown-type", "Integer128", Json.mkObj [("integer", Json.mkObj [("value", toJson (1 : Int))])], "unknown base type"),
        ("unknown-constant", "Integer8", Json.mkObj [("integer128", Json.mkObj [("value", toJson (1 : Int))])], "no inductive constructor matched"),
        ("negative-byte", "Byte", Json.mkObj [("byte", Json.mkObj [("value", toJson (-1 : Int))])], "Nat"),
        ("negative-u16", "UnsignedInteger16", Json.mkObj [("unsignedInteger16", Json.mkObj [("value", toJson (-1 : Int))])], "negative unsigned"),
        ("negative-u32", "UnsignedInteger32", Json.mkObj [("unsignedInteger32", Json.mkObj [("value", toJson (-1 : Int))])], "negative unsigned"),
        ("negative-u64", "UnsignedInteger64", Json.mkObj [("unsignedInteger64", Json.mkObj [("value", toJson (-1 : Int))])], "negative unsigned"),
        ("wide-float-bits", "Float32", Json.mkObj [("float32", Json.mkObj [("bits", toJson (4294967296 : Nat))])], "outside 32-bit"),
        ("negative-float-bits", "Float32", Json.mkObj [("float32", Json.mkObj [("bits", toJson (-1 : Int))])], "Nat")
      ]
      for (nm, ty, val, reason) in cases do
        let (corpus0, builtins, stdlib, view) ← buildWidthInputs fRoot fixturePath
        let d := widthDef 0 nm (widthBase ty)
          (Json.mkObj [("literal", Json.mkObj [("value", val)])])
          (Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", val)])])])])
          view
        let corpus ← IO.ofExcept (setAt corpus0 ["inputs", "0", "definitions"] (Json.arr #[d]))
        let results ← runWidthBundle rec corpus builtins stdlib
        for tool in ["surfaceCheck", "desugarDiff", "surfaceCheckAll"] do
          let some (_, tr) := results.find? (·.1 == tool) | throw (IO.userError s!"missing {tool}")
          assertEqIO s!"width invalid {nm} {tool} exit" tr.exitCode 2
          let combined := tr.stderr ++ (tr.report.map Json.compress |>.getD "null")
          assertIn s!"width invalid {nm} {tool}" reason combined)
    methods := methods.push (← runMethod roots tmp "test_unsigned_zero_negation_is_rejected" fun rec => do
      let (corpus0, builtins, stdlib, view) ← buildWidthInputs fRoot fixturePath
      let expr := Json.mkObj [("neg", Json.mkObj [
        ("operand", widthBase "UnsignedInteger16"),
        ("inner", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("unsignedInteger16", Json.mkObj [("value", toJson (0 : Nat))])])])])
      ])]
      let d := widthDef 0 "unsigned-negation" (widthBase "UnsignedInteger16") expr
        (Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", toJson "unit")])])])]) view
      let corpus ← IO.ofExcept (setAt corpus0 ["inputs", "0", "definitions"] (Json.arr #[d]))
      let results ← runWidthBundle rec corpus builtins stdlib
      for tool in ["surfaceCheck", "surfaceCheckAll"] do
        let some (_, tr) := results.find? (·.1 == tool) | throw (IO.userError s!"missing {tool}")
        assertEqIO s!"width neg0 {tool} exit" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "surfaceCheck" then
          assertJsonEq "width neg0 surfaceCheck" (← IO.ofExcept (reqField rep "result" tool))
            (Json.mkObj [("ok", toJson false), ("error", Json.mkObj [
              ("path", toJson (#[0, 0, 1, 0, 0] : Array Nat)),
              ("reason", toJson "operator has no primitive")
            ])])
        else
          assertEqIO "width neg0 surfaceCheckAll mismatched" (← IO.ofExcept (getAt rep ["counts", "mismatched"] >>= (·.getNat?))) 1
          assertIn "width neg0 surfaceCheckAll" "operator has no primitive" rep.compress)
    methods := methods.push (← runMethod roots tmp "test_numeric_constant_patterns_are_rejected" fun rec => do
      let fixture ← readFileStrict fixturePath
      let lits ← IO.ofExcept (reqArr fixture "literals" "width fixture")
      let kinds : List String := ["byte", "integer8", "integer16", "integer32", "unsigned16", "unsigned32", "unsigned64", "float32"]
      for row in lits do
        let nm ← IO.ofExcept (reqStr row "name" "lit")
        if kinds.contains nm then
          let ty ← IO.ofExcept (reqStr row "type" "lit")
          let val ← IO.ofExcept (reqField row "value" "lit")
          let (corpus0, builtins, stdlib, view) ← buildWidthInputs fRoot fixturePath
          let d0 := widthDef 0 "pattern" (widthBase "Unit") (toJson "unit")
            (Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", toJson "unit")])])])]) view
          let patBody := Json.mkObj [("lastPat", Json.mkObj [
            ("shadow", toJson false),
            ("pattern", Json.mkObj [("const", Json.mkObj [("value", val)])]),
            ("ty", widthBase ty),
            ("expr", Json.mkObj [("literal", Json.mkObj [("value", val)])])
          ])]
          let d ← IO.ofExcept (setAt d0 ["scope", "inScope", "surface", "body"] patBody)
          let corpus ← IO.ofExcept (setAt corpus0 ["inputs", "0", "definitions"] (Json.arr #[d]))
          let results ← runWidthBundle rec corpus builtins stdlib
          for tool in ["surfaceCheck", "desugarDiff", "surfaceCheckAll"] do
            let some (_, tr) := results.find? (·.1 == tool) | throw (IO.userError s!"missing {tool}")
            assertEqIO s!"width pattern {nm} {tool} exit" tr.exitCode 2
            let combined := tr.stderr ++ (tr.report.map Json.compress |>.getD "null")
            assertIn s!"width pattern {nm} {tool}" "constant pattern is not supported" combined)
    finishStageReport "width-independent" methods outPath?

/-! ### 2. `batch3-independent` -/

private def checkBatch3RustInputs (fixtureRoot : System.FilePath) (dir : System.FilePath) (profile? : Option String := none) :
    IO (FiveFiles × Json) := do
  let data ← loadFiveFiles dir
  for f in ["corpus", "builtins", "stdlib", "coverage", "coverage-program"] do
    let v ← IO.ofExcept (reqNat (data.get f) "version" f)
    if v != versionOf f then
      throw (IO.userError s!"{f}: corpus/sidecar version mismatch")
  let inputs ← IO.ofExcept (reqArr data.corpus "inputs" "corpus")
  if inputs.isEmpty || !(inputs.any fun i => ((i.getObjVal? "definitions" >>= (·.getArr?)).toOption.map (·.size) |>.getD 0) > 0) then
    throw (IO.userError "Rust batch3 corpus must contain definitions")
  for i in inputs do
    let excl ← IO.ofExcept (reqArr i "excluded" "input")
    let grp ← IO.ofExcept (reqStr i "group" "input")
    let defs ← IO.ofExcept (reqArr i "definitions" "input")
    if !excl.isEmpty || grp != "golden" || defs.isEmpty then
      throw (IO.userError "local batch3 inputs must be nonempty golden inputs without exclusions")
    for d in defs do
      let sc ← IO.ofExcept (reqField d "scope" "def")
      let kvs ← IO.ofExcept sc.getObj?
      if kvs.size != 1 || !(kvs.contains "inScope") then
        throw (IO.userError "Rust definitions outside scope")
  let manifest ← readFileStrict (fixtureRoot / "exchange" / "desugar_export" / "batch3" / "manifest.json")
  let mut counts : Std.HashMap String Nat := {}
  for i in inputs do
    let nm ← IO.ofExcept (reqStr i "name" "input")
    let defs ← IO.ofExcept (reqArr i "definitions" "input")
    if counts.contains nm then throw (IO.userError "duplicate Rust input names")
    counts := counts.insert nm defs.size
  let profiles ← IO.ofExcept (reqField manifest "profiles" "manifest")
  let dirNm := dir.fileName.getD ""
  let prof := profile?.getD (if (profiles.getObjVal? dirNm).isOk then dirNm else "b3")
  let expected ← IO.ofExcept (reqField profiles prof "manifest.profiles")
  let expInputs ← IO.ofExcept (reqField expected "inputs" "expected" >>= (·.getObj?))
  if expInputs.size != counts.size then
    throw (IO.userError s!"Rust input definitions differ from manifest")
  for (k, v) in expInputs.toArray do
    let expN ← IO.ofExcept v.getNat?
    if counts[k]? != some expN then
      throw (IO.userError s!"Rust input definitions differ from manifest: {k}")
  for f in ["builtins", "stdlib", "coverage-program"] do
    let fInputs ← IO.ofExcept (reqArr (data.get f) "inputs" f)
    if fInputs.size != counts.size then throw (IO.userError s!"{f}: Rust input coverage differs")
    let mut seen : Std.HashMap String Unit := {}
    for item in fInputs do
      let grp ← IO.ofExcept (reqStr item "group" f)
      let nm ← IO.ofExcept (reqStr item "name" f)
      if grp != "golden" || !counts.contains nm || seen.contains nm then
        throw (IO.userError s!"{f}: Rust input coverage differs")
      seen := seen.insert nm ()
  let mut totalDefs : Nat := 0
  let mut surfaceTotal : Nat := 0
  for i in inputs do
    let defs ← IO.ofExcept (reqArr i "definitions" "input")
    totalDefs := totalDefs + defs.size
    let mut implNames : Std.HashMap String Unit := {}
    for d in defs do
      let imp := (getAt d ["scope", "inScope", "surface", "implementation"]).toOption.getD Json.null
      if imp == Json.null then
        surfaceTotal := surfaceTotal + 1
      else
        implNames := implNames.insert imp.compress ()
    surfaceTotal := surfaceTotal + implNames.size
  let covCases := (← IO.ofExcept (reqArr data.coverage "cases" "coverage")).size
  let mut progTotal : Nat := 0
  for i in (← IO.ofExcept (reqArr data.coverageProgram "inputs" "coverage-program")) do
    progTotal := progTotal + (← IO.ofExcept (reqArr i "matches" "cp")).size + (← IO.ofExcept (reqArr i "bindings" "cp")).size
  let expDefs ← IO.ofExcept (reqNat expected "definitions" "expected")
  let expSurf ← IO.ofExcept (reqNat expected "surfaceChecks" "expected")
  let expCov ← IO.ofExcept (reqNat expected "coverageCases" "expected")
  let expProg ← IO.ofExcept (reqNat expected "programCoverageCases" "expected")
  if totalDefs != expDefs || surfaceTotal != expSurf || covCases != expCov || progTotal != expProg then
    throw (IO.userError "Rust aggregate counts differ from manifest")
  return (data, expected)

def runBatch3Independent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "batch3-exchange")
  let baseData ← loadFiveFiles fixDir
  withStageTmp roots "batch3" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-batch3"
        assertEqIO s!"batch3 {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (11 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          assertEqIO "mismatches" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
        else if tool == "builtinCheck" then
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "summaryMismatchCount" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
        else if tool.startsWith "coverage" then
          let expM := if tool == "coverageDiff" then 3 else 2
          assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) expM
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "surfaceCheckAll" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (11 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]))
    methods := methods.push (← runMethod roots tmp "test_legacy_builder_fields_are_rejected" fun rec => do
      let idx8 ← IO.ofExcept (findDefIndexByKey baseData.corpus "fn:8")
      let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", toString idx8, "scope", "inScope", "surface", "refs"] (Json.arr #[]))
      let data := { baseData with corpus := badC }
      for tool in corpusTools do
        let tr ← runEntryTool rec tool data "independent-batch3"
        assertEqIO s!"batch3 legacy refs {tool}" tr.exitCode 2
        assertIn s!"batch3 legacy refs {tool}" "unsupported exchange field: refs" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_old_versions_are_rejected" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let vers : List Nat := if f == "corpus" then List.range' 8 9 else List.range' 2 6
          for v in vers do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-batch3"
            assertEqIO s!"batch3 old ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"batch3 old ver {tool}/{f}/v{v}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_monad2_wrong_super_and_error_type" fun rec => do
      for (key, mutKind) in [("fn:220", "super"), ("fn:223", "error")] do
        let idx ← IO.ofExcept (findDefIndexByKey baseData.corpus key)
        let callP := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "call"]
        let badC ← if mutKind == "super" then
          IO.ofExcept (setAt baseData.corpus (callP ++ ["callee", "methName", "dict", "super", "cls"]) (toJson "Missing"))
        else
          IO.ofExcept (setAt baseData.corpus (callP ++ ["callee", "methName", "tys", "1"]) (widthBase "Integer"))
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch3" (some key)
        assertEqIO s!"batch3 monad2 {mutKind}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"batch3 monad2 {mutKind} ok=false" (← IO.ofExcept (getAt rep ["result", "ok"] >>= (·.getBool?))) false)
    methods := methods.push (← runMethod roots tmp "test_missing_or_empty_rust_output_is_not_success" fun rec => do
      let mut missingMsg := ""
      try let _ ← checkBatch3RustInputs fRoot (rec.workDir / "missing") catch e => missingMsg := toString e
      assertIn "batch3 missing dir error kind" "missing exchange file" missingMsg
      for f in ["corpus", "builtins", "stdlib", "coverage", "coverage-program"] do
        writePretty (rec.workDir / s!"{f}.json") ((baseData.get f).setObjVal! "version" (toJson (versionOf f)))
      writePretty (rec.workDir / "corpus.json") ((baseData.corpus.setObjVal! "version" (toJson (versionOf "corpus"))).setObjVal! "inputs" (Json.arr #[]))
      let mut emptyMsg := ""
      try let _ ← checkBatch3RustInputs fRoot rec.workDir catch e => emptyMsg := toString e
      assertIn "batch3 empty inputs" "definitions" emptyMsg)
    methods := methods.push (← runMethod roots tmp "test_rust_manifest_rejects_partial_exports" fun rec => do
      let orig ← IO.ofExcept (getAt baseData.corpus ["inputs", "0"])
      let origDefs ← IO.ofExcept (reqArr orig "definitions" "orig")
      let names := ["higher-order", "super-paths", "failure"]
      let cInputs := names.toArray.map fun nm =>
        (orig.setObjVal! "name" (toJson nm)).setObjVal! "definitions" (Json.arr (origDefs.extract 0 3))
      let mkSide (doc : Json) : IO Json := do
        let row0 ← IO.ofExcept (getAt doc ["inputs", "0"])
        return doc.setObjVal! "inputs" (Json.arr (names.toArray.map fun nm => row0.setObjVal! "name" (toJson nm)))
      let bDoc ← mkSide baseData.builtins
      let sDoc ← mkSide baseData.stdlib
      let cpRow0 ← IO.ofExcept (getAt baseData.coverageProgram ["inputs", "0"])
      let cpMatch0 ← IO.ofExcept (getAt cpRow0 ["matches", "0"])
      let cpInputs := names.toArray.zipIdx.map fun (nm, idx) =>
        ((cpRow0.setObjVal! "name" (toJson nm)).setObjVal! "bindings" (Json.arr #[])).setObjVal! "matches"
          (if idx == 0 then Json.arr #[cpMatch0] else Json.arr #[])
      let covCase0 ← IO.ofExcept (getAt baseData.coverage ["cases", "0"])
      let synth : FiveFiles := {
        corpus := baseData.corpus.setObjVal! "inputs" (Json.arr cInputs)
        builtins := bDoc
        stdlib := sDoc
        coverage := baseData.coverage.setObjVal! "cases" (Json.arr #[covCase0])
        coverageProgram := baseData.coverageProgram.setObjVal! "inputs" (Json.arr cpInputs)
      }
      for mutKind in ["none", "missing-definition", "duplicate-input", "outside", "excluded", "missing-table", "coverage"] do
        let mut ch := synth
        if mutKind == "missing-definition" then
          ch := { ch with corpus := ← IO.ofExcept (arrPop ch.corpus ["inputs", "0", "definitions"]) }
        else if mutKind == "duplicate-input" then
          let first ← IO.ofExcept (getAt ch.corpus ["inputs", "0"])
          ch := { ch with corpus := ← IO.ofExcept (arrPush ch.corpus ["inputs"] first) }
        else if mutKind == "outside" then
          ch := { ch with corpus := ← IO.ofExcept (setAt ch.corpus ["inputs", "0", "definitions", "0", "scope"] (Json.mkObj [("outOfScope", Json.mkObj [("elements", Json.arr #[toJson "bad"])])])) }
        else if mutKind == "excluded" then
          ch := { ch with corpus := ← IO.ofExcept (setAt ch.corpus ["inputs", "0", "excluded"] (Json.arr #[toJson "bad"])) }
        else if mutKind == "missing-table" then
          ch := { ch with builtins := ← IO.ofExcept (arrPop ch.builtins ["inputs"]) }
        else if mutKind == "coverage" then
          ch := { ch with coverage := ch.coverage.setObjVal! "cases" (Json.arr #[]) }
        let dDir := rec.workDir / s!"mut-{mutKind}"
        IO.FS.createDirAll dDir
        for f in ["corpus", "builtins", "stdlib", "coverage", "coverage-program"] do
          writePretty (dDir / s!"{f}.json") ((ch.get f).setObjVal! "version" (toJson (versionOf f)))
        if mutKind == "none" then
          let (_, exp) ← checkBatch3RustInputs fRoot dDir (some "t3")
          assertEqIO "batch3 manifest t3 defs" (← IO.ofExcept (reqNat exp "definitions" "exp")) 9
          writePretty (dDir / "stdlib.json") (ch.stdlib.setObjVal! "version" (toJson (9 : Nat)))
          let mut staleErr := ""
          try let _ ← checkBatch3RustInputs fRoot dDir (some "t3") catch e => staleErr := toString e
          assertIn "batch3 stale stdlib" "corpus/sidecar version mismatch" staleErr
          writePretty (dDir / "stdlib.json") (ch.stdlib.setObjVal! "version" (toJson (versionOf "stdlib")))
          let mut wrongProfErr := ""
          try let _ ← checkBatch3RustInputs fRoot dDir (some "b3") catch e => wrongProfErr := toString e
          assertIn "batch3 wrong profile" "manifest" wrongProfErr
        else
          let expectedNeedle := match mutKind with
            | "missing-definition" => "Rust input definitions differ from manifest"
            | "duplicate-input" => "duplicate Rust input names"
            | "outside" => "Rust definitions outside scope"
            | "excluded" => "without exclusions"
            | "missing-table" => "builtins: Rust input coverage differs"
            | "coverage" => "Rust aggregate counts differ from manifest"
            | _ => "manifest"
          let mut errMsg := ""
          try let _ ← checkBatch3RustInputs fRoot dDir (some "t3") catch e => errMsg := toString e
          assertIn s!"batch3 manifest mutation {mutKind} error kind" expectedNeedle errMsg)
    finishStageReport "batch3-independent" methods outPath?

/-! ### 3. `batch2-independent` -/

private def checkBatch2RustDir (dir : System.FilePath) : IO Unit := do
  let data ← loadFiveFiles dir
  for f in ["corpus", "builtins", "stdlib", "coverage", "coverage-program"] do
    let v ← IO.ofExcept (reqNat (data.get f) "version" f)
    if v != versionOf f then
      throw (IO.userError s!"{f}: expected batch2 version")

def runBatch2Independent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "batch2-exchange")
  let baseData ← loadFiveFiles fixDir
  let surfP (idx : Nat) := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface"]
  let exprP (idx : Nat) := surfP idx ++ ["body", "last", "expr", "returnE", "inner"]
  withStageTmp roots "batch2" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-batch2"
        assertEqIO s!"batch2 {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (7 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          assertEqIO "mismatches" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
        else if tool == "builtinCheck" then
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "summaryMismatchCount" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
        else if tool.startsWith "coverage" then
          let expM := if tool == "coverageDiff" then 3 else 2
          assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) expM
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "surfaceCheckAll" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (7 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]))
    methods := methods.push (← runMethod roots tmp "test_required_fields_and_old_versions" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let vers : List Nat := if f == "corpus" then [8, 9, 10] else [2, 3]
          for v in vers do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-batch2"
            assertEqIO s!"batch2 old ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"batch2 old ver {tool}/{f}/v{v}" "version" tr.stderr
      let badC ← IO.ofExcept (delAt baseData.corpus (surfP 0 ++ ["header"]) "effParams")
      for tool in corpusTools do
        let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-batch2"
        assertEqIO s!"batch2 missing effParams {tool}" tr.exitCode 2
        assertIn s!"batch2 missing effParams {tool}" "effParams" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_dictionary_and_nofail_rejections" fun rec => do
      let opsLen := (← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "ops"] >>= (·.getArr?))).size
      let lastOp := toString (opsLen - 1)
      let eff3Len := (← IO.ofExcept (getAt baseData.corpus (surfP 3 ++ ["header", "eff"]) >>= (·.getArr?))).size
      let lastEff3 := toString (eff3Len - 1)
      for kind in ["dict-index", "missing-dicts", "row-count", "row-type", "row-contract", "row-index", "fail-arity"] do
        let badC ← match kind with
          | "dict-index" => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "ops", lastOp, "dictParams", "0", "1"] (toJson (1 : Nat)))
          | "missing-dicts" => IO.ofExcept (delAt baseData.corpus ["inputs", "0", "ops", lastOp] "dictParams")
          | "row-count" => IO.ofExcept (setAt baseData.corpus (surfP 3 ++ ["header", "effParams"]) (Json.arr #[]))
          | "row-type" => IO.ofExcept (setAt baseData.corpus (surfP 3 ++ ["header", "effParams"]) (Json.arr #[Json.mkObj [("noFail", toJson (0 : Nat))]]))
          | "row-contract" => IO.ofExcept (setAt baseData.corpus (surfP 3 ++ ["header", "effParams"]) (Json.arr #[Json.mkObj [("noFail", toJson false)]]))
          | "row-index" => IO.ofExcept (setAt baseData.corpus (surfP 3 ++ ["header", "eff", lastEff3, "rho", "index"]) (toJson (1 : Nat)))
          | _ => IO.ofExcept (setAt baseData.corpus (surfP 1 ++ ["header", "eff", "0", "args"]) (Json.arr #[]))
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch2"
        assertEqIO s!"batch2 dict/nofail {kind}" tr.exitCode 2
        assertCond s!"batch2 dict/nofail {kind} stderr non-empty" (!tr.stderr.isEmpty))
    methods := methods.push (← runMethod roots tmp "test_checker_rejects_wrong_error_and_dictionary" fun rec => do
      for (kind, msg) in [("error", "type or certificate check failed"), ("dict", "dependent argument signature mismatch")] do
        let badC ← if kind == "error" then
          IO.ofExcept (setAt baseData.corpus (exprP 1 ++ ["call", "callee", "raise", "error"]) (widthBase "Integer"))
        else
          IO.ofExcept (setAt baseData.corpus (exprP 4 ++ ["call", "callee", "opDicts", "dicts"]) (Json.arr #[]))
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch2"
        assertEqIO s!"batch2 checker {kind}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO "ok=false" (← IO.ofExcept (getAt rep ["result", "ok"] >>= (·.getBool?))) false
        assertIn s!"batch2 checker {kind}" msg (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))))
    methods := methods.push (← runMethod roots tmp "test_clause_metadata_and_scope" fun rec => do
      let clauseP := exprP 6 ++ ["handleE", "clauses", "0"]
      for fld in ["dictCount", "failureType"] do
        let badC ← IO.ofExcept (delAt baseData.corpus clauseP fld)
        for tool in ["desugarDiff", "surfaceCheck", "surfaceCheckAll", "builtinCheck"] do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-batch2"
          assertEqIO s!"batch2 clause del {fld} {tool}" tr.exitCode 2
          assertIn s!"batch2 clause del {fld} {tool}" fld tr.stderr
      for (fld, val) in [("dictCount", toJson (0 : Nat)), ("ntys", toJson (2 : Nat)), ("arity", toJson (2 : Nat))] do
        let badC ← IO.ofExcept (setAt baseData.corpus (clauseP ++ [fld]) val)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch2"
        assertEqIO s!"batch2 clause sig {fld}" tr.exitCode 2
        assertIn s!"batch2 clause sig {fld}" "clause signature mismatch" tr.stderr
      let badScope ← IO.ofExcept (setAt baseData.corpus (clauseP ++ ["body", "discard", "expr", "opDicts", "dicts", "0", "clause", "constraint"]) (toJson (1 : Nat)))
      let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badScope } "independent-batch2"
      assertEqIO "batch2 clause scope" tr.exitCode 1
      let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "batch2 clause scope reason" (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))) "clause dictionary scope mismatch")
    methods := methods.push (← runMethod roots tmp "test_failure_normalization_keeps_distinct_types" fun rec => do
      let scopeP := ["inputs", "0", "definitions", "3", "scope", "inScope"]
      let intFail := Json.mkObj [("kind", toJson "fail"), ("error", widthBase "Integer")]
      let c1 ← IO.ofExcept (arrPush baseData.corpus (scopeP ++ ["surface", "header", "eff"]) intFail)
      let effs ← IO.ofExcept (getAt c1 (scopeP ++ ["surface", "header", "eff"]) >>= (·.getArr?))
      let revCoreEffs := effs.reverse.push intFail
      let c2 ← IO.ofExcept (setAt c1 (scopeP ++ ["core", "header", "eff"]) (Json.arr revCoreEffs))
      let tr1 ← runEntryTool rec "desugarDiff" { baseData with corpus := c2 } "independent-batch2"
      assertEqIO "batch2 fail norm desugar" tr1.exitCode 0
      let rep1 ← match tr1.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertJsonEq "batch2 fail norm desugar defs" (← IO.ofExcept (getAt rep1 ["golden", "definitions"]))
        (Json.mkObj [("matched", toJson (7 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
      let tr2 ← runEntryTool rec "surfaceCheck" { baseData with corpus := c2 } "independent-batch2"
      assertEqIO "batch2 fail norm surfaceCheck" tr2.exitCode 1
      let rep2 ← match tr2.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "batch2 fail norm surfaceCheck reason" (← IO.ofExcept (getAt rep2 ["result", "error", "reason"] >>= (·.getStr?))) "type or certificate check failed"
      let c3 ← IO.ofExcept (setAt c2 (scopeP ++ ["core", "header", "eff"]) (Json.arr effs.pop))
      let tr3 ← runEntryTool rec "desugarDiff" { baseData with corpus := c3 } "independent-batch2"
      assertEqIO "batch2 fail norm mismatch" tr3.exitCode 1
      let rep3 ← match tr3.report with | some r => pure r | none => throw (IO.userError "missing report")
      let mms ← IO.ofExcept (reqArr rep3 "mismatches" "desugarDiff")
      assertEqIO "batch2 fail norm mm len" mms.size 1
      assertEqIO "batch2 fail norm mm def" (← IO.ofExcept (reqStr mms[0]! "definition" "mm")) "batch2 (fn:103)")
    methods := methods.push (← runMethod roots tmp "test_missing_rust_output_is_not_success" fun rec => do
      let mut msg := ""
      try checkBatch2RustDir (rec.workDir / "missing") catch e => msg := toString e
      assertIn "batch2 missing dir error kind" "missing exchange file" msg)
    methods := methods.push (← runMethod roots tmp "test_rust_output_rejects_old_and_mismatched_versions" fun rec => do
      let allFiles := ["corpus", "builtins", "stdlib", "coverage", "coverage-program"]
      let staleSets : List (List String) := allFiles :: (allFiles.map fun f => [f])
      for stale in staleSets do
        let dDir := rec.workDir / s!"stale-{stale.head!}-{stale.length}"
        IO.FS.createDirAll dDir
        for f in allFiles do
          let ver := if stale.contains f then (if f == "corpus" then 12 else 4) else versionOf f
          writePretty (dDir / s!"{f}.json") ((baseData.get f).setObjVal! "version" (toJson ver))
        let mut msg := ""
        try checkBatch2RustDir dDir catch e => msg := toString e
        assertIn s!"batch2 stale {stale.head!}" s!"{stale.head!}: expected batch2 version" msg)
    finishStageReport "batch2-independent" methods outPath?

/-! ### 4. `try-independent` -/

private def tryPayloadPath (corpus : Json) (idx : Nat := 0) : Except String (List String) := do
  let baseP := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner"]
  let expr ← getAt corpus baseP
  let (innerP, node) ← match expr.getObjVal? "conCall" with
    | .ok _ => pure (baseP ++ ["conCall", "args", "0"], ← getAt corpus (baseP ++ ["conCall", "args", "0"]))
    | .error _ => pure (baseP, expr)
  let kvs ← node.getObj?
  match kvs.toArray[0]? with
  | some (k, _) => return innerP ++ [k]
  | none => throw "tryPayloadPath: empty expr object"

private def assertBatchDocRejected (rep : Json) (reason : String) : IO Unit := do
  let key := Json.mkObj [("group", toJson "golden"), ("input", toJson "independent-try")]
  assertEqIO "batch version" (← IO.ofExcept (reqNat rep "version" "rep")) 2
  assertJsonEq "batch counts" (← IO.ofExcept (reqField rep "counts" "rep"))
    (Json.mkObj [("matched", toJson (0 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                 ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (1 : Nat))])
  assertJsonEq "batch preparationErrors" (← IO.ofExcept (reqField rep "preparationErrors" "rep")) (Json.arr #[toJson reason])
  assertJsonEq "batch inputKeys" (← IO.ofExcept (reqField rep "inputKeys" "rep")) (Json.arr #[key])
  assertJsonEq "batch inputOutcomes" (← IO.ofExcept (reqField rep "inputOutcomes" "rep"))
    (Json.arr #[Json.mkObj [("group", toJson "golden"), ("input", toJson "independent-try"),
                            ("status", toJson "notReached"), ("reasons", Json.arr #[toJson reason])]])

def runTryIndependent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "try-exchange")
  let baseData ← loadFiveFiles fixDir "corpus20.json"
  withStageTmp roots "try" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries_accept_new_try_information" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-try"
        assertEqIO s!"try {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (11 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          assertEqIO "mismatches" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
        else if tool == "builtinCheck" then
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "checkedInputs" (← IO.ofExcept (reqNat rep "checkedInputs" tool)) 1
          assertEqIO "nonconvergedCount" (← IO.ofExcept (reqNat rep "nonconvergedCount" tool)) 0
          assertEqIO "summaryMismatchCount" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
        else if tool.startsWith "coverage" then
          assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) 2
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "surfaceCheckAll.counts" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (11 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))])
          assertJsonEq "surfaceCheckAll.standardBodies" (← IO.ofExcept (reqField rep "standardBodies" tool))
            (Json.mkObj [("checked", toJson (1 : Nat)), ("tailNotCompared", toJson (1 : Nat))])
          let outcomes ← IO.ofExcept (reqArr rep "outcomes" tool)
          let stdRows := outcomes.filter fun r => (r.getObjValAs? Bool "standardBody").toOption == some true
          assertEqIO "stdRows len" stdRows.size 1
          assertEqIO "stdRows kind" (← IO.ofExcept (reqStr stdRows[0]! "kind" "row")) "implementation"
          assertEqIO "stdRows def" (← IO.ofExcept (reqStr stdRows[0]! "definition" "row")) "Trait.Show.Integer")
    methods := methods.push (← runMethod roots tmp "test_missing_try_fields_are_not_defaulted" fun rec => do
      for (idx, flds) in [(0, ["ty", "ok", "err", "dict", "showMethod", "exit", "inner", "message"]),
                          (2, ["ty", "someCon", "noneCon", "exit", "inner", "message"])] do
        let p ← IO.ofExcept (tryPayloadPath baseData.corpus idx)
        for fld in flds do
          let badC ← IO.ofExcept (delAt baseData.corpus p fld)
          for tool in corpusTools do
            let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-try"
            assertEqIO s!"try missing {idx}.{fld} {tool}" tr.exitCode 2
            assertIn s!"try missing {idx}.{fld} {tool}" fld (tr.stderr ++ (tr.report.map Json.compress |>.getD "null"))
      for idx in [5, 7] do
        let argP := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner", "conCall", "args", "0"]
        let orig ← IO.ofExcept (getAt baseData.corpus argP)
        let kvs ← IO.ofExcept orig.getObj?
        let val := (kvs.toArray[0]!).2
        let badC ← IO.ofExcept (setAt baseData.corpus argP (Json.mkObj [("unknownTryAction", val)]))
        for tool in corpusTools do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-try"
          assertEqIO s!"try unknownTryAction {idx} {tool}" tr.exitCode 2
          assertIn s!"try unknownTryAction {idx} {tool}" "unknown Expr constructor" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_old_versions_are_rejected" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let vers : List Nat := if f == "corpus" then List.range' 8 9 else List.range' 2 6
          for v in vers do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-try"
            assertEqIO s!"try old ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"try old ver {tool}/{f}/v{v}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_current_input_and_old_version_refusal" fun rec => do
      let versFor (f : String) : List Nat :=
        match f with
        | "corpus" => [17, 18, 20]
        | "builtins" | "stdlib" => [8, 9]
        | "coverage" => [7]
        | "coverage-program" => [7, 8]
        | _ => []
      for (tool, files) in sixTools do
        for f in files do
          for v in versFor f do
            let mut data := baseData.setVersion f v
            if f == "coverage-program" && v == 8 then
              let cpInps ← IO.ofExcept (reqArr data.coverageProgram "inputs" "cp")
              let cpInps' ← IO.ofExcept (cpInps.mapM fun item => do
                let ms ← reqArr item "matches" "cp" >>= (·.mapM fun r => delAt r [] "rangeParams")
                let bs ← reqArr item "bindings" "cp" >>= (·.mapM fun r => delAt r [] "rangeParams")
                return (item.setObjVal! "matches" (Json.arr ms)).setObjVal! "bindings" (Json.arr bs))
              data := { data with coverageProgram := data.coverageProgram.setObjVal! "inputs" (Json.arr cpInps') }
            let tr ← runEntryTool rec tool data "independent-try"
            assertEqIO s!"try refusal {tool}/{f}/v{v}" tr.exitCode 2
            let reason := s!"unsupported {f} exchange version: {v}; regenerate with version {versionOf f}"
            if tool == "surfaceCheckAll" then
              let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
              assertBatchDocRejected rep reason
            else
              assertCond "report is none" tr.report.isNone
              assertIn s!"try refusal {tool}/{f}/v{v}" reason tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_old_document_shape_is_refused_by_version" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          if f == "corpus" || f == "builtins" || f == "stdlib" then
            let vers : List Nat := if f == "corpus" then [17, 18] else [8, 9]
            for v in vers do
              let doc0 := (baseData.get f).setObjVal! "version" (toJson v)
              let doc1 ← IO.ofExcept (delAt doc0 [] "standardTable")
              let doc2 := if f == "corpus" then doc1.setObjVal! "operators" (Json.arr #[]) else doc1
              let tr ← runEntryTool rec tool (baseData.set f doc2) "independent-try"
              assertEqIO s!"try old shape {tool}/{f}/v{v}" tr.exitCode 2
              let reason := s!"unsupported {f} exchange version: {v}; regenerate with version {versionOf f}"
              if tool == "surfaceCheckAll" then
                let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
                assertBatchDocRejected rep reason
              else
                assertCond "report is none" tr.report.isNone
                assertIn s!"try old shape {tool}/{f}/v{v}" reason tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_try_cannot_silently_drop_other_action_fields" fun rec => do
      let cases : List (Nat × String × Json) := [
        (0, "action", toJson "return"), (0, "messageExtra", Json.null),
        (2, "dict", Json.mkObj [("local", Json.mkObj [("index", toJson (2 : Nat))])]),
        (4, "message", Json.null), (5, "exit", toJson "Process.exit")
      ]
      for (idx, fld, val) in cases do
        let p ← IO.ofExcept (tryPayloadPath baseData.corpus idx)
        let badC ← IO.ofExcept (setAt baseData.corpus (p ++ [fld]) val)
        for tool in corpusTools do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-try"
          assertEqIO s!"try extra {idx}.{fld} {tool}" tr.exitCode 2
          assertIn s!"try extra {idx}.{fld} {tool}" "unexpected try" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null"))
      let innerP := ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "body", "last", "expr", "returnE", "inner"]
      let amb := Json.mkObj [("retArgs", Json.arr #[]), ("someCon", toJson "Option.Some"), ("noneCon", toJson "Option.None"), ("inner", toJson "unit")]
      let badAmb ← IO.ofExcept (setAt baseData.corpus (innerP ++ ["tryOption"]) amb)
      for tool in corpusTools do
        let tr ← runEntryTool rec tool { baseData with corpus := badAmb } "independent-try"
        assertEqIO s!"try ambiguous {tool}" tr.exitCode 2
        assertIn s!"try ambiguous {tool}" "ambiguous try action" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_checker_checks_exchanged_die_contracts" fun rec => do
      let impure := Json.mkObj [("call", Json.mkObj [
        ("callee", Json.mkObj [("primName", Json.mkObj [
          ("name", toJson "Process.exit"), ("tys", Json.arr #[widthBase "String"]),
          ("effs", Json.arr #[]), ("ranges", Json.arr #[])
        ])]),
        ("labels", Json.arr #[Json.null]), ("positions", Json.arr #[toJson (0 : Nat)]),
        ("args", Json.arr #[Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson (1 : Nat))])])])]])
      ])]
      let cases : List (String × Json × String) := [
        ("dict", Json.mkObj [("local", Json.mkObj [("index", toJson (1 : Nat))])], "call head cannot be resolved"),
        ("showMethod", toJson "show", "call signature is invalid"),
        ("exit", toJson "exit", "missing builtin signature: exit"),
        ("message", Json.mkObj [("local", Json.mkObj [("index", toJson (1 : Nat))])], "type or certificate check failed"),
        ("message", impure, "type or certificate check failed")
      ]
      let p0 ← IO.ofExcept (tryPayloadPath baseData.corpus 0)
      for (fld, val, reason) in cases do
        let badC ← IO.ofExcept (setAt baseData.corpus (p0 ++ [fld]) val)
        for tool in ["surfaceCheck", "surfaceCheckAll"] do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-try"
          if fld == "exit" then
            assertEqIO s!"try die exit {tool}" tr.exitCode 2
            assertIn s!"try die exit {tool}" reason (tr.stderr ++ (tr.report.map Json.compress |>.getD "null"))
          else
            assertEqIO s!"try die {fld} {tool}" tr.exitCode 1
            let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
            let err ← if tool == "surfaceCheck" then IO.ofExcept (getAt rep ["result", "error"])
                      else IO.ofExcept (getAt rep ["mismatchExamples", "0", "error"])
            assertEqIO s!"try die {fld} {tool} reason" (← IO.ofExcept (reqStr err "reason" "err")) reason
            let expPath : Array Nat := if fld == "message" then #[0, 0, 1] else #[0, 0, 1, 0, 0]
            assertJsonEq s!"try die {fld} {tool} path" (← IO.ofExcept (reqField err "path" "err")) (toJson expPath)
            if tool == "surfaceCheckAll" then
              assertEqIO "try die surfaceCheckAll mismatched" (← IO.ofExcept (getAt rep ["counts", "mismatched"] >>= (·.getNat?))) 1)
    methods := methods.push (← runMethod roots tmp "test_comparison_preserves_dictionary_references_and_message_lambdas" fun rec => do
      let stateAtom := Json.mkObj [("name", Json.mkObj [("value", toJson "State"), ("ix", Json.mkObj [("fixed", toJson "top")])])]
      for (idx, mode) in [(0, "local"), (9, "implementation"), (8, "effects"), (8, "message"), (10, "effects"), (2, "empty-message")] do
        let coreP := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "core"]
        let badC ← match mode with
          | "effects" =>
            let lamEffs ← IO.ofExcept (getAt baseData.corpus (coreP ++ ["lambdaEffects"]) >>= (·.getArr?))
            let patched := lamEffs.map fun _ => Json.arr #[stateAtom]
            IO.ofExcept (setAt baseData.corpus (coreP ++ ["lambdaEffects"]) (Json.arr patched))
          | "empty-message" =>
            let p ← IO.ofExcept (tryPayloadPath baseData.corpus idx)
            IO.ofExcept (setAt baseData.corpus (p ++ ["message"]) (Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson "")])])])]))
          | "message" =>
            let c1 ← IO.ofExcept (setAt baseData.corpus (coreP ++ ["body", "letIn", "body", "matchC", "arms", "1", "mk", "body", "letIn", "bound"])
              (Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])])]))
            IO.ofExcept (arrRemoveAt c1 (coreP ++ ["lambdaEffects"]) 0)
          | "local" =>
            IO.ofExcept (setAt baseData.corpus (coreP ++ ["body", "letIn", "body", "matchC", "arms", "1", "mk", "body", "letIn", "bound", "meth", "dict", "var", "index"]) (toJson (2 : Nat)))
          | _ =>
            IO.ofExcept (setAt baseData.corpus (coreP ++ ["body", "letIn", "body", "matchC", "arms", "1", "mk", "body", "letIn", "bound", "meth", "dict", "dict", "name"]) (toJson "renamed-Show"))
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-try"
        assertEqIO s!"try cmp {idx}/{mode}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        let mms ← IO.ofExcept (reqArr rep "mismatches" "desugarDiff")
        assertEqIO "try cmp mm len" mms.size 1
        assertCond "try cmp expected != actual"
          (canonical (← IO.ofExcept (reqField mms[0]! "expected" "mm")) != canonical (← IO.ofExcept (reqField mms[0]! "actual" "mm"))))
    methods := methods.push (← runMethod roots tmp "test_remaining_entries_report_independent_mismatches" fun rec => do
      for tool in ["builtinCheck", "coverageDiff", "coverageProgramDiff"] do
        let data ← if tool == "builtinCheck" then
          pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "primOps", "0", "names"] (Json.arr #[toJson "wrong"])) }
        else if tool == "coverageDiff" then
          pure { baseData with coverage := ← IO.ofExcept (setAt baseData.coverage ["cases", "0", "expected", "exhaustive"] (toJson false)) }
        else
          pure { baseData with coverageProgram := ← IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "matches", "0", "arms"] (Json.arr #[])) }
        let tr ← runEntryTool rec tool data "independent-try"
        assertEqIO s!"try remaining {tool}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        if tool == "builtinCheck" then
          assertJsonEq "try remaining builtinCheck" (← IO.ofExcept (reqField rep "errors" tool))
            (Json.arr #[toJson "golden/independent-try: Process.exit: operation signature mismatch"])
        else
          assertEqIO s!"try remaining {tool}" (← IO.ofExcept (reqNat rep "mismatched" tool)) 1)
    finishStageReport "try-independent" methods outPath?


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

private def cliIndependentCommon (args : List String) :
    IO (RepoRoots × Option System.FilePath × Option System.FilePath × Option System.FilePath × String) := do
  let roots ← resolveRoots
  let st ← match cliGetOpt args "--stage" with | some s => pure s | none => throw (IO.userError "missing --stage")
  let o := (cliGetOpt args "--output").map System.FilePath.mk
  let fix := (cliGetOpt args "--fixture").map System.FilePath.mk
  let fRoot := (cliGetOpt args "--fixture-root").map System.FilePath.mk
  return (roots, o, fix, fRoot, st)

/-- `independent` command entry point for this group's stages
    (width-independent, batch3-independent, batch2-independent, try-independent). -/
def cliMain (args : List String) : IO UInt32 := do
  let (roots, o, fix, fRoot, st) ← cliIndependentCommon args
  match st with
  | "width-independent" => runWidthIndependent roots o fix fRoot
  | "batch3-independent" => runBatch3Independent roots o fix fRoot
  | "batch2-independent" => runBatch2Independent roots o fix fRoot
  | "try-independent" => runTryIndependent roots o fix fRoot
  | other => throw (IO.userError s!"unknown independent stage for group A: {other}")

end FormalSuite.Tests.IndependentGroupA
