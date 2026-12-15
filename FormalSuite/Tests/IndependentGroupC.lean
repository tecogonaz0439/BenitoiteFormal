/-
Ported independent exchange stages (Group C: 2 stages):
7. `named-independent` (all 14 methods)
8. `range-independent` (all 10 methods across
   `RangeExchangeTests` [8] + `IntervalSurfaceVersionTests` [2])

Every method invokes the compiled Lean executables and checks every positive count
and negative diagnostic/reason/path checked by the independent exchange suites.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalSuite.Tests.IndependentCommon

namespace FormalSuite.Tests.IndependentGroupC
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalSuite.Tests.IndependentCommon

private def baseTy (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", toJson name)])]

/-! ### 7. `named-independent` -/

private def patchNamedPairLeft (corpus : Json) : Except String Json := do
  let refinedRet := Json.mkObj [("refined", Json.mkObj [
    ("base", baseTy "Integer"),
    ("predicate", Json.mkObj [("eq", Json.mkObj [
      ("left", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]),
      ("right", Json.mkObj [("field", Json.mkObj [
        ("ref", Json.mkObj [
          ("owner", toJson "Fixture.Pair"), ("constructor", toJson "Fixture.Pair"),
          ("position", toJson (0 : Nat)), ("result", toJson "integer")
        ]),
        ("receiver", Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])])
      ])])
    ])])
  ])]
  updateAt corpus ["inputs", "0", "definitions"] fun arr => do
    let defs ← arr.getArr?
    let defs' ← defs.mapM fun d => do
      if (d.getObjValAs? String "name").toOption == some "Pair.left (fn:12)" then
        setAt d ["scope", "accessor", "core", "header", "ret"] refinedRet
      else pure d
    return .arr defs'

private def effectOrderInput (base : FiveFiles) (effects : Array Json) : Except String FiveFiles := do
  let ty := Json.mkObj [("list", Json.mkObj [("elem", Json.mkObj [("fn", Json.mkObj [
    ("names", toJson #["value"]), ("params", Json.arr #[baseTy "Integer"]),
    ("ret", baseTy "Integer"), ("eff", Json.arr effects)
  ])])])]
  let h := Json.mkObj [
    ("tparams", Json.arr #[]), ("neffs", toJson (2 : Nat)), ("names", toJson #["value"]),
    ("params", Json.arr #[ty]), ("ret", ty), ("eff", Json.arr #[]),
    ("tparamKinds", Json.arr #[]),
    ("effParams", Json.arr #[Json.mkObj [("noFail", toJson false)], Json.mkObj [("noFail", toJson false)]]),
    ("rangeParams", Json.arr #[]), ("proofSteps", Json.null)
  ]
  let cv ← getAt base.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "coverageView"]
  let defObj := Json.mkObj [
    ("name", toJson "effectOrder (fn:100)"),
    ("scope", Json.mkObj [("inScope", Json.mkObj [
      ("surface", Json.mkObj [
        ("header", h), ("dictParams", Json.arr #[]), ("implementation", Json.null), ("method", Json.null),
        ("supers", Json.arr #[]), ("effectiveProofSteps", Json.null), ("coverageView", cv), ("package", toJson "author"),
        ("body", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [
          ("ret", ty), ("inner", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])])
        ])])])])
      ]),
      ("core", Json.mkObj [
        ("header", h), ("lambdaEffects", Json.arr #[]), ("supers", Json.arr #[]),
        ("body", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])])])
      ])
    ])]),
    ("annotations", Json.mkObj [])
  ]
  let c1 ← arrPush base.corpus ["inputs", "0", "definitions"] defObj
  let cov1 ← setAt base.coverage ["cases", "0", "ty", "eff"] (Json.arr effects)
  let cp1 ← setAt base.coverageProgram ["inputs", "0", "matches", "0", "scrutineeTy", "fn", "eff"] (Json.arr effects)
  return { base with corpus := c1, coverage := cov1, coverageProgram := cp1 }

private def rejectedInput (base : FiveFiles) (diagnostic : Json) : Except String FiveFiles := do
  let inp0 ← getAt base.corpus ["inputs", "0"]
  let kvs ← inp0.getObj?
  let mut rowPairs : List (String × Json) := []
  for (k, v) in kvs.toArray do
    if v matches .arr _ then
      rowPairs := rowPairs ++ [(k, Json.arr #[])]
  let scopeAcc ← reqField inp0 "scopeAcceptance" "inp0"
  let row := (Json.mkObj rowPairs)
    |>.setObjVal! "group" (toJson "golden")
    |>.setObjVal! "name" (toJson "testdata/lexical/unterminated_string.bnt")
    |>.setObjVal! "excluded" (Json.arr #[toJson "Some(E0108)"])
    |>.setObjVal! "rustDiagnostic" diagnostic
    |>.setObjVal! "scopeAcceptance" scopeAcc
  let keyPairs : List (String × Json) := [("group", toJson "golden"), ("name", toJson "testdata/lexical/unterminated_string.bnt")]
  let c1 ← arrPush base.corpus ["inputs"] row
  let b1 ← arrPush base.builtins ["inputs"] (Json.mkObj (keyPairs ++ [("primitives", Json.arr #[]), ("effects", Json.arr #[]), ("dataDecls", Json.arr #[])]))
  let s1 ← arrPush base.stdlib ["inputs"] (Json.mkObj (keyPairs ++ [("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])]))
  let cp1 ← arrPush base.coverageProgram ["inputs"] (Json.mkObj (keyPairs ++ [("matches", Json.arr #[]), ("bindings", Json.arr #[])]))
  return { base with corpus := c1, builtins := b1, stdlib := s1, coverageProgram := cp1 }

def runNamedIndependent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "named-exchange")
  let rawData ← loadFiveFiles fixDir
  let baseData : FiveFiles := { rawData with corpus := ← IO.ofExcept (patchNamedPairLeft rawData.corpus) }
  let surfP (idx : Nat) := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface"]
  let exprP (idx : Nat) := surfP idx ++ ["body", "last", "expr", "returnE", "inner"]
  withStageTmp roots "named" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries_accept_independent_input" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-named"
        assertEqIO s!"named {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (18 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          assertEqIO "mismatches" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
        else if tool == "builtinCheck" then
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "summaryMismatchCount" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
        else if tool.startsWith "coverage" then
          assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) 2
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "surfaceCheckAll.counts" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (17 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("lazyRestriction", toJson (0 : Nat)), ("mismatched", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))])
          assertEqIO "tailMatchAgrees" (← IO.ofExcept (reqBool rep "tailMatchAgrees" tool)) true
          let outcomes ← IO.ofExcept (reqArr rep "outcomes" tool)
          assertCond "outcomes non-empty" (!outcomes.isEmpty)
          let expCheck := Json.mkObj [("status", toJson "accepted"), ("phase", toJson "requiredCheck"),
            ("code", Json.null), ("location", Json.null), ("reason", Json.null)]
          for row in outcomes do
            assertJsonEq "outcome.check" (← IO.ofExcept (reqField row "check" "row")) expCheck)
    methods := methods.push (← runMethod roots tmp "test_whole_corpus_readers_keep_rust_rejections" fun rec => do
      let loc := Json.mkObj [
        ("source", toJson "testdata/lexical/unterminated_string.bnt"),
        ("start", toJson (67 : Nat)), ("end", toJson (78 : Nat)), ("path", Json.null), ("index", Json.null)
      ]
      let diag := Json.mkObj [("code", toJson "E0108"), ("location", loc)]
      let data ← IO.ofExcept (rejectedInput baseData diag)
      let checkedInputs := (← IO.ofExcept (reqArr baseData.corpus "inputs" "c")).size
      for tool in ["desugarDiff", "builtinCheck", "coverageProgramDiff", "surfaceCheckAll"] do
        let tr ← runEntryTool rec tool data "independent-named"
        assertEqIO s!"named rej {tool}" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        if tool == "desugarDiff" then
          assertEqIO "excl prog" (← IO.ofExcept (getAt rep ["golden", "programs", "excluded"] >>= (·.getNat?))) 1
          assertJsonEq "defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (18 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        else if tool == "builtinCheck" then
          assertEqIO "checkedInputs" (← IO.ofExcept (reqNat rep "checkedInputs" tool)) checkedInputs
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
        else if tool == "coverageProgramDiff" then
          assertEqIO "inputs" (← IO.ofExcept (reqNat rep "inputs" tool)) (checkedInputs + 1)
          assertEqIO "matched" (← IO.ofExcept (reqNat rep "matched" tool)) 2
          assertEqIO "mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
        else
          assertEqIO "excludedInputs" (← IO.ofExcept (reqNat rep "excludedInputs" tool)) 1
          assertEqIO "matched" (← IO.ofExcept (getAt rep ["counts", "matched"] >>= (·.getNat?))) 17
      let noLocData ← IO.ofExcept (rejectedInput baseData (Json.mkObj [("code", toJson "E0922"), ("location", Json.null)]))
      let trNoLoc ← runEntryTool rec "desugarDiff" noLocData "independent-named"
      assertEqIO "named rej noLoc" trNoLoc.exitCode 0
      let bad1 ← IO.ofExcept (rejectedInput baseData (Json.mkObj [("code", toJson "E0108"), ("location", loc.setObjVal! "path" (Json.arr #[toJson (0 : Nat)]))]))
      let bad2 ← IO.ofExcept (rejectedInput baseData (Json.mkObj [("code", toJson "E0108"), ("location", loc), ("detail", Json.null)]))
      let bad3 : FiveFiles := { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "rustDiagnostic"] diag) }
      for (badD, msg) in [(bad1, "rustDiagnostic location must not carry a Lean key"),
                          (bad2, "unexpected exchange field: detail"),
                          (bad3, "rustDiagnostic on a checked input")] do
        for tool in ["desugarDiff", "builtinCheck", "surfaceCheckAll"] do
          let tr ← runEntryTool rec tool badD "independent-named"
          assertEqIO s!"named bad diag {tool}" tr.exitCode 2
          assertIn s!"named bad diag {tool}" msg tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_selected_definition" fun rec => do
      let tr ← runEntryTool rec "surfaceCheck" baseData "independent-named" (some "fn:2")
      assertEqIO "named selected exit" tr.exitCode 0
      let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertJsonEq "result" (← IO.ofExcept (reqField rep "result" "rep")) (Json.mkObj [("ok", toJson true)])
      assertEqIO "definition" (← IO.ofExcept (reqStr rep "definition" "rep")) "fn:2"
      assertEqIO "checkNanos" (← IO.ofExcept (reqArr rep "checkNanos" "rep")).size 2)
    methods := methods.push (← runMethod roots tmp "test_effect_order_and_membership" fun rec => do
      let effects : Array Json := #[
        Json.mkObj [("rho", Json.mkObj [("index", toJson (0 : Nat))])],
        Json.mkObj [("rho", Json.mkObj [("index", toJson (1 : Nat))])],
        Json.mkObj [("name", Json.mkObj [("value", toJson "Ask"), ("ix", Json.mkObj [("fixed", toJson "top")])])],
        Json.mkObj [("name", Json.mkObj [("value", toJson "Console.Write"), ("ix", Json.mkObj [("fixed", toJson "top")])])]
      ]
      let orders : List (Array Json) := [effects, effects.reverse.push effects[0]!]
      for order in orders do
        let d0 ← IO.ofExcept (effectOrderInput baseData order)
        let lastIdx := (← IO.ofExcept (getAt d0.corpus ["inputs", "0", "definitions"] >>= (·.getArr?))).size - 1
        let coreParamEffP := ["inputs", "0", "definitions", toString lastIdx, "scope", "inScope", "core", "header", "params", "0", "list", "elem", "fn", "eff"]
        let coreRetEffP := ["inputs", "0", "definitions", toString lastIdx, "scope", "inScope", "core", "header", "ret", "list", "elem", "fn", "eff"]
        let c1a ← IO.ofExcept (setAt d0.corpus coreParamEffP (Json.arr effects.reverse))
        let c1b ← IO.ofExcept (setAt c1a coreRetEffP (Json.arr effects.reverse))
        let d1 : FiveFiles := { d0 with corpus := c1b.setObjVal! "version" (toJson (versionOf "corpus")) }
        for (tool, _) in sixTools do
          let tr ← runEntryTool rec tool d1 "independent-named" (if tool == "surfaceCheck" then some "fn:100" else none)
          assertEqIO s!"named effOrder {tool}" tr.exitCode 0
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          if tool == "desugarDiff" then
            assertJsonEq "effOrder defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
              (Json.mkObj [("matched", toJson (19 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
            assertEqIO "effOrder mm" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
          else if tool == "builtinCheck" then
            assertEqIO "effOrder errs" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
            assertEqIO "effOrder smc" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
          else if tool.startsWith "coverage" then
            assertEqIO "effOrder cov m" (← IO.ofExcept (reqNat rep "matched" tool)) 2
            assertEqIO "effOrder cov mm" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
            assertEqIO "effOrder cov fe" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
          else if tool == "surfaceCheck" then
            assertJsonEq "effOrder sc" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
          else
            assertJsonEq "effOrder sca" (← IO.ofExcept (reqField rep "counts" tool))
              (Json.mkObj [("matched", toJson (18 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                           ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))])
        let cMissA ← IO.ofExcept (setAt d1.corpus coreParamEffP (Json.arr effects.pop))
        let cMissB ← IO.ofExcept (setAt cMissA coreRetEffP (Json.arr effects.pop))
        let dMiss : FiveFiles := { d1 with corpus := cMissB }
        let trM ← runEntryTool rec "desugarDiff" dMiss "independent-named"
        assertEqIO "effOrder missing exit" trM.exitCode 1
        let repM ← match trM.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertJsonEq "effOrder missing defs" (← IO.ofExcept (getAt repM ["golden", "definitions"]))
          (Json.mkObj [("matched", toJson (18 : Nat)), ("mismatched", toJson (1 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        let mms ← IO.ofExcept (reqArr repM "mismatches" "desugarDiff")
        assertEqIO "effOrder missing mm len" mms.size 1
        assertEqIO "effOrder missing def" (← IO.ofExcept (reqStr mms[0]! "definition" "mm")) "effectOrder (fn:100)"
        assertIn "effOrder missing path" "header.params[0].list.elem.fn.eff" (← IO.ofExcept (reqStr mms[0]! "path" "mm"))
        assertCond "effOrder missing exp!=act"
          (canonical (← IO.ofExcept (reqField mms[0]! "expected" "mm")) != canonical (← IO.ofExcept (reqField mms[0]! "actual" "mm")))
        assertJsonEq "effOrder explicit top" (← IO.ofExcept (getAt mms[0]! ["expectedDefinition", "header", "params", "0", "list", "elem", "fn", "eff"])) (Json.arr effects))
    methods := methods.push (← runMethod roots tmp "test_implementation_and_method_dictionaries" fun rec => do
      let tr0 ← runEntryTool rec "surfaceCheck" baseData "implementation-dictionaries"
      assertEqIO "named impl dict ok" tr0.exitCode 0
      let rep0 ← match tr0.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertJsonEq "impl dict result" (← IO.ofExcept (reqField rep0 "result" "rep")) (Json.mkObj [("ok", toJson true)])
      let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "1", "definitions", "0", "scope", "inScope", "surface", "header", "names"] (toJson #["other"]))
      for tool in ["surfaceCheck", "surfaceCheckAll"] do
        let tr ← runEntryTool rec tool { baseData with corpus := badC } "implementation-dictionaries"
        assertEqIO s!"named impl dict bad {tool}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        if tool == "surfaceCheck" then
          assertJsonEq "impl dict bad sc" (← IO.ofExcept (reqField rep "result" tool))
            (Json.mkObj [("ok", toJson false), ("error", Json.mkObj [("path", toJson (#[1, 0] : Array Nat)), ("reason", toJson "implementation declaration or body is invalid")])])
        else
          assertEqIO "impl dict bad sca mm" (← IO.ofExcept (getAt rep ["counts", "mismatched"] >>= (·.getNat?))) 1
          assertJsonEq "impl dict bad sca err" (← IO.ofExcept (getAt rep ["mismatchExamples", "0", "error"]))
            (Json.mkObj [("path", toJson (#[1, 0] : Array Nat)), ("ancestors", Json.arr #[]), ("reason", toJson "implementation declaration or body is invalid")]))
    methods := methods.push (← runMethod roots tmp "test_old_versions_are_rejected" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let vers : List Nat := if f == "corpus" then List.range (versionOf "corpus") else List.range 8
          for v in vers do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-named"
            assertEqIO s!"named old ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"named old ver {tool}/{f}/v{v}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_required_names_are_not_filled" fun rec => do
      let badC ← IO.ofExcept (delAt baseData.corpus (surfP 0 ++ ["header"]) "names")
      for tool in corpusTools do
        let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-named"
        assertEqIO s!"named del header.names {tool}" tr.exitCode 2
        assertIn s!"named del header.names {tool}" "Header.names" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null"))
      for (tool, key) in [("builtinCheck", "builtins"), ("surfaceCheck", "builtins"), ("coverageDiff", "coverage"), ("coverageProgramDiff", "coverage-program")] do
        let data ← match key with
          | "builtins" => pure { baseData with builtins := ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "primitives", "0", "names"] (Json.arr #[])) }
          | "coverage" => pure { baseData with coverage := ← IO.ofExcept (delAt baseData.coverage ["cases", "0", "ty"] "names") }
          | _ => pure { baseData with coverageProgram := ← IO.ofExcept (delAt baseData.coverageProgram ["inputs", "0", "matches", "0", "scrutineeTy", "fn"] "names") }
        let tr ← runEntryTool rec tool data "independent-named"
        assertEqIO s!"named nested names {tool}/{key}" tr.exitCode 2
        assertIn s!"named nested names {tool}/{key}" "names" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_stdlib_contract_and_sidecar_identity_are_required" fun rec => do
      for mode in ["body-key", "identity", "record-fields"] do
        let (data, reason, tools) ← match mode with
          | "body-key" =>
            pure ({ baseData with stdlib := ← IO.ofExcept (delAt baseData.stdlib ["inputs", "0", "functions", "0"] "bodyKey") },
                  "missing exchange field: bodyKey", ["surfaceCheck", "desugarDiff", "builtinCheck"])
          | "identity" =>
            pure ({ baseData with stdlib := ← IO.ofExcept (setAt baseData.stdlib ["inputs", "0", "name"] (toJson "another-program")) },
                  "exchange input identities or order disagree", ["surfaceCheck", "desugarDiff", "builtinCheck"])
          | _ =>
            pure ({ baseData with builtins := ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls", "1", "ctors", "0", "fields"] (toJson #["right", "left"])) },
                  "record fields mismatch", ["surfaceCheck"])
        for tool in tools do
          let tr ← runEntryTool rec tool data "independent-named"
          assertEqIO s!"named stdlib/id {mode}/{tool}" tr.exitCode 2
          assertIn s!"named stdlib/id {mode}/{tool}" reason tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_checker_rejects_false_contracts" fun rec => do
      let cases : List (String × Nat × Option (Array Nat) × String) := [
        ("label", 1, some #[0, 1, 1], "type or certificate check failed"),
        ("position", 1, some #[0, 1, 1], "type or certificate check failed"),
        ("partial", 3, some #[0, 3, 1], "type or certificate check failed"),
        ("hole", 3, some #[0, 3, 1], "type or certificate check failed"),
        ("pipe", 4, some #[0, 4, 1], "type or certificate check failed"),
        ("callback", 5, some #[0, 5, 1], "type or certificate check failed"),
        ("method", 7, some #[1, 0], "implementation declaration or body is invalid"),
        ("operator", 12, none, "unexpected exchange field: names")
      ]
      for (mode, idx, path?, reason) in cases do
        let data ← match mode with
          | "label" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["call", "labels", "0"]) (toJson "fake")) }
          | "position" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["call", "positions"]) (toJson (#[0, 0] : Array Nat))) }
          | "partial" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["partialCall", "names"]) (toJson #["right", "left"])) }
          | "hole" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["partialCall", "args", "0", "hole", "label"]) (toJson "fake")) }
          | "pipe" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["pipe", "rhs", "call", "positions"]) (toJson (#[0] : Array Nat))) }
          | "callback" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (exprP idx ++ ["call", "args", "0", "lam", "names"]) (toJson #["n"])) }
          | "method" => pure { baseData with corpus := ← IO.ofExcept (setAt baseData.corpus (surfP idx ++ ["header", "names"]) (toJson #["y"])) }
          | _ => pure { baseData with builtins := ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "primitives", "0", "names"] (toJson #["a", "b"])) }
        let tr ← runEntryTool rec "surfaceCheck" data "independent-named"
        match path? with
        | none =>
          assertEqIO s!"named false {mode}" tr.exitCode 2
          assertIn s!"named false {mode}" reason tr.stderr
        | some path =>
          assertEqIO s!"named false {mode}" tr.exitCode 1
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          assertJsonEq s!"named false {mode}" (← IO.ofExcept (reqField rep "result" "rep"))
            (Json.mkObj [("ok", toJson false), ("error", Json.mkObj [("path", toJson path), ("reason", toJson reason)])]))
    methods := methods.push (← runMethod roots tmp "test_batch_retains_method_names" fun rec => do
      let badC ← IO.ofExcept (setAt baseData.corpus (surfP 7 ++ ["header", "names"]) (toJson #["y"]))
      let tr ← runEntryTool rec "surfaceCheckAll" { baseData with corpus := badC } "independent-named"
      assertEqIO "named batch method" tr.exitCode 1
      let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "mismatched" (← IO.ofExcept (getAt rep ["counts", "mismatched"] >>= (·.getNat?))) 1
      let failure ← IO.ofExcept (getAt rep ["mismatchExamples", "0"])
      assertEqIO "kind" (← IO.ofExcept (reqStr failure "kind" "f")) "implementation"
      assertEqIO "reason" (← IO.ofExcept (getAt failure ["error", "reason"] >>= (·.getStr?))) "implementation declaration or body is invalid"
      assertJsonEq "path" (← IO.ofExcept (getAt failure ["error", "path"])) (toJson (#[1, 0] : Array Nat))
      assertJsonEq "check" (← IO.ofExcept (reqField failure "check" "f"))
        (Json.mkObj [
          ("status", toJson "rejected"), ("phase", toJson "typing"), ("code", Json.null),
          ("location", Json.mkObj [("source", Json.null), ("start", Json.null), ("end", Json.null), ("path", toJson (#[1, 0] : Array Nat)), ("index", Json.null)]),
          ("reason", toJson "implementation declaration or body is invalid")
        ]))
    methods := methods.push (← runMethod roots tmp "test_implementation_dictionary_names_preserve_the_user_contract" fun rec => do
      let prog0 ← IO.ofExcept (getAt baseData.corpus ["inputs", "0"])
      let meth0 ← IO.ofExcept (getAt prog0 ["definitions", "7"])
      let hdr0 ← IO.ofExcept (getAt prog0 ["classes", "0", "methods", "0", "header"])
      let params0 ← IO.ofExcept (reqArr hdr0 "params" "hdr")
      let dictParam := Json.mkObj [("dict", Json.mkObj [("cls", toJson "Show"), ("arg", Json.mkObj [("tvar", Json.mkObj [("index", toJson (0 : Nat))])])])]
      let hdr1 := hdr0
        |>.setObjVal! "tparams" (Json.arr #[Json.arr #[toJson false, toJson false]])
        |>.setObjVal! "tparamKinds" (toJson #["value"])
        |>.setObjVal! "names" (toJson #["%dict1", "x"])
        |>.setObjVal! "params" (Json.arr (#[dictParam] ++ params0))
      let m1 ← IO.ofExcept (setAt meth0 ["scope", "inScope", "surface", "header", "tparams"] (Json.arr #[Json.arr #[toJson false, toJson false]]))
      let m2 ← IO.ofExcept (setAt m1 ["scope", "inScope", "surface", "header", "tparamKinds"] (toJson #["value"]))
      let m3 ← IO.ofExcept (setAt m2 ["scope", "inScope", "surface", "dictParams"] (Json.arr #[Json.arr #[toJson "Show", toJson (0 : Nat)]]))
      let m4 ← IO.ofExcept (setAt m3 ["scope", "inScope", "core", "header"] hdr1)
      let prog1 ← IO.ofExcept (setAt prog0 ["classes", "0", "methods", "0", "header"] hdr1)
      let prog2 := prog1.setObjVal! "definitions" (Json.arr #[m4])
      let b0 ← IO.ofExcept (getAt baseData.builtins ["inputs", "0"])
      let s0 ← IO.ofExcept (getAt baseData.stdlib ["inputs", "0"])
      let dOk : FiveFiles := {
        baseData with
        corpus := baseData.corpus.setObjVal! "inputs" (Json.arr #[prog2])
        builtins := baseData.builtins.setObjVal! "inputs" (Json.arr #[b0])
        stdlib := baseData.stdlib.setObjVal! "inputs" (Json.arr #[s0])
      }
      for tool in ["desugarDiff", "surfaceCheck", "surfaceCheckAll"] do
        let tr ← runEntryTool rec tool dOk "independent-named"
        assertEqIO s!"named dict contract ok {tool}" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        if tool == "desugarDiff" then
          assertJsonEq "defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        else if tool == "surfaceCheck" then
          assertJsonEq "sc" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "sca" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (1 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("lazyRestriction", toJson (0 : Nat)), ("mismatched", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))])
      let dBad : FiveFiles := { dOk with corpus := ← IO.ofExcept (setAt dOk.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "header", "names"] (toJson #["other"])) }
      for tool in ["surfaceCheck", "surfaceCheckAll"] do
        let tr ← runEntryTool rec tool dBad "independent-named"
        assertEqIO s!"named dict contract bad {tool}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        if tool == "surfaceCheck" then
          assertJsonEq "sc" (← IO.ofExcept (reqField rep "result" tool))
            (Json.mkObj [("ok", toJson false), ("error", Json.mkObj [("path", toJson (#[1, 0] : Array Nat)), ("reason", toJson "implementation declaration or body is invalid")])])
        else
          assertEqIO "mm" (← IO.ofExcept (getAt rep ["counts", "mismatched"] >>= (·.getNat?))) 1
          assertJsonEq "err" (← IO.ofExcept (getAt rep ["mismatchExamples", "0", "error"]))
            (Json.mkObj [("path", toJson (#[1, 0] : Array Nat)), ("ancestors", Json.arr #[]), ("reason", toJson "implementation declaration or body is invalid")]))
    methods := methods.push (← runMethod roots tmp "test_comparison_preserves_names_and_source_positions" fun rec => do
      for mode in ["header", "lambda", "positions", "source-order", "dictionary-name"] do
        let badC ← match mode with
          | "header" => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "core", "header", "names"] (toJson #["right", "left"]))
          | "lambda" => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "2", "scope", "inScope", "core", "body", "ret", "value", "lam", "names"] (toJson #["other"]))
          | "positions" => IO.ofExcept (setAt baseData.corpus (exprP 1 ++ ["call", "positions"]) (toJson (#[0, 1] : Array Nat)))
          | "source-order" =>
            IO.ofExcept (updateAt baseData.corpus (exprP 1 ++ ["call", "args"]) fun a => do
              let xs ← a.getArr?
              return .arr xs.reverse)
          | _ => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "13", "scope", "inScope", "core", "header", "names"] (toJson #["dictionary", "value"]))
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-named"
        assertEqIO s!"named cmp {mode}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        let mms ← IO.ofExcept (reqArr rep "mismatches" "desugarDiff")
        assertEqIO "mm len" mms.size 1
        assertCond "exp != act"
          (canonical (← IO.ofExcept (reqField mms[0]! "expected" "mm")) != canonical (← IO.ofExcept (reqField mms[0]! "actual" "mm")))
        if mode == "header" || mode == "lambda" || mode == "dictionary-name" then
          assertIn s!"named cmp {mode} path" "names" (← IO.ofExcept (reqStr mms[0]! "path" "mm")))
    methods := methods.push (← runMethod roots tmp "test_builtin_operation_contract_matches_the_table" fun rec => do
      let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "primOps", "0", "names"] (toJson #["other"]))
      let tr ← runEntryTool rec "builtinCheck" { baseData with corpus := badC } "independent-named"
      assertEqIO "named builtin op exit" tr.exitCode 1
      let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertJsonEq "named builtin op errs" (← IO.ofExcept (reqField rep "errors" "rep"))
        (Json.arr #[toJson "golden/independent-named: Console.writeLine: operation signature mismatch"]))
    methods := methods.push (← runMethod roots tmp "test_coverage_rejects_malformed_contract_instead_of_excluding_it" fun rec => do
      let badCP ← IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "matches", "0", "scrutineeTy", "fn", "names"] (Json.arr #[]))
      let tr1 ← runEntryTool rec "coverageProgramDiff" { baseData with coverageProgram := badCP } "independent-named"
      assertEqIO "named cov malformed exit" tr1.exitCode 2
      assertIn "named cov malformed stderr" "invalid parameter names" tr1.stderr
      let badCov ← IO.ofExcept (setAt baseData.coverage ["cases", "0", "expected", "exhaustive"] (toJson false))
      let tr2 ← runEntryTool rec "coverageDiff" { baseData with coverage := badCov } "independent-named"
      assertEqIO "named cov mismatch exit" tr2.exitCode 1
      let rep2 ← match tr2.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "named cov mismatch count" (← IO.ofExcept (reqNat rep2 "mismatched" "rep")) 1)
    finishStageReport "named-independent" methods outPath?

/-! ### 8. `range-independent` -/

private def rTop : Json := toJson "top"
private def rTree : Json := Json.mkObj [("path", Json.mkObj [("tree", toJson #["data"])])]
private def rATree : Json := Json.mkObj [("path", Json.mkObj [("tree", toJson #["data", "a"])])]
private def rApi : Json := Json.mkObj [("name", Json.mkObj [("exact", toJson #["api", "example", "com"])])]
private def rEp (lo hi : Nat) : Json := Json.mkObj [("endpoint", Json.mkObj [("host", rApi), ("ports", Json.mkObj [("lo", toJson lo), ("hi", toJson hi)])])]
private def rLanHost : Json := Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [("family", toJson "v4"), ("network", toJson (3232235776 : Nat)), ("prefixLen", toJson (24 : Nat))])])]
private def rEpLan : Json := Json.mkObj [("endpoint", Json.mkObj [("host", rLanHost), ("ports", Json.mkObj [("lo", toJson (443 : Nat)), ("hi", toJson (443 : Nat))])])]
private def rOpaque (nm : String) (r : Json := rTop) : Json :=
  Json.mkObj [("opaqueApp", Json.mkObj [("name", toJson nm), ("args", Json.arr #[]), ("ix", Json.mkObj [("fixed", r)])])]
private def rOpaqueVar (nm : String) (i : Nat := 0) : Json :=
  Json.mkObj [("opaqueApp", Json.mkObj [("name", toJson nm), ("args", Json.arr #[]), ("ix", Json.mkObj [("rvar", toJson i)])])]
private def rAtom (nm : String) (r : Json := rTop) : Json :=
  Json.mkObj [("name", Json.mkObj [("value", toJson nm), ("ix", Json.mkObj [("fixed", r)])])]
private def rResult (a e : Json) : Json :=
  Json.mkObj [("data", Json.mkObj [("name", toJson "Result"), ("args", Json.arr #[a, e])])]
private def rScopeErr : Json := Json.mkObj [("data", Json.mkObj [("name", toJson "Scope.ScopeError"), ("args", Json.arr #[])])]
private def rClientReq : Json := Json.mkObj [("data", Json.mkObj [("name", toJson "Http.ClientRequest"), ("args", Json.arr #[])])]
private def rCheckErr : Json := Json.mkObj [("data", Json.mkObj [("name", toJson "Http.RequestCheckError"), ("args", Json.arr #[])])]

private def rHdr (names : List String) (params : List Json) (ret : Json) (eff : List Json := []) : Json :=
  Json.mkObj [
    ("tparams", Json.arr #[]), ("neffs", toJson (0 : Nat)), ("effParams", Json.arr #[]),
    ("names", toJson names), ("params", Json.arr params.toArray), ("ret", ret), ("eff", Json.arr eff.toArray),
    ("tparamKinds", Json.arr #[]), ("rangeParams", Json.arr #[]), ("proofSteps", Json.null)
  ]

private def rLit (s : String) : Json := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson s)])])])]
private def rILit (n : Int) : Json := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson n)])])])]
private def rLocal (i : Nat) : Json := Json.mkObj [("local", Json.mkObj [("index", toJson i)])]
private def rCoreStr (s : String) : Json := Json.mkObj [("const", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson s)])])])]
private def rCoreInt (n : Int) : Json := Json.mkObj [("const", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson n)])])])]
private def rCoreVar (i : Nat) : Json := Json.mkObj [("var", Json.mkObj [("index", toJson i)])]

private def rPrimCall (nm : String) (ranges : List Json) (labels : List String) (args : List Json) : Json :=
  let rs := ranges.toArray.map fun r => Json.mkObj [("fixed", r)]
  let pos := (List.range args.length).toArray.map toJson
  Json.mkObj [("call", Json.mkObj [
    ("callee", Json.mkObj [("primName", Json.mkObj [("name", toJson nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr rs)])]),
    ("labels", toJson labels), ("positions", Json.arr pos), ("args", Json.arr args.toArray)
  ])]

private def rCoreApp (nm : String) (ranges : List Json) (args : List Json) : Json :=
  let rs := ranges.toArray.map fun r => Json.mkObj [("fixed", r)]
  Json.mkObj [("app", Json.mkObj [
    ("callee", Json.mkObj [("prim", Json.mkObj [("name", toJson nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr rs)])]),
    ("args", Json.arr args.toArray)
  ])]

private def rDef (view : Array String) (key : String) (h body coreBody : Json) : Json :=
  let short := (key.drop 3).toString
  Json.mkObj [
    ("name", toJson s!"{short}Def ({key})"),
    ("scope", Json.mkObj [("inScope", Json.mkObj [
      ("surface", Json.mkObj [
        ("header", h), ("body", body), ("dictParams", Json.arr #[]), ("implementation", Json.null), ("method", Json.null),
        ("supers", Json.arr #[]), ("effectiveProofSteps", Json.null), ("coverageView", toJson view), ("package", toJson "author")
      ]),
      ("core", Json.mkObj [("header", h), ("body", coreBody), ("lambdaEffects", Json.arr #[]), ("supers", Json.arr #[])])
    ])]),
    ("annotations", Json.mkObj [])
  ]

private def rCheckPathDef (view : Array String) (key : String) (patStr? : Option String) (patLocal? : Option Nat)
    (ranges : List Json) (params : List String := ["raw"]) (paramTys : List Json := [baseTy "String"]) : Json :=
  let pat := match patStr?, patLocal? with
    | some s, _ => rLit s
    | none, some idx => rLocal idx
    | none, none => rLit ""
  let ty := rResult (rOpaque "Scope.PathIn" ranges.head!) rScopeErr
  let call := rPrimCall "Scope.checkPathIn" ranges ["pattern", "path"] [pat, rLocal 0]
  let body := Json.mkObj [("bind", Json.mkObj [("shadow", toJson false), ("ty", ty), ("expr", call), ("rest", Json.mkObj [("last", Json.mkObj [("expr", toJson "unit")])])])]
  let first := match patStr?, patLocal? with
    | some s, _ => rCoreStr s
    | none, some idx => rCoreVar idx
    | none, none => rCoreStr ""
  let bound := rCoreApp "Scope.checkPathIn" ranges [first, rCoreVar 0]
  let core := Json.mkObj [("letIn", Json.mkObj [("bound", bound), ("body", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", toJson "unit")])])])])])]
  rDef view key (rHdr params paramTys (baseTy "Unit")) body core

private def rWriteDef (view : Array String) (key : String) (boundR callR : Json) : Json :=
  let ret := rResult (baseTy "Unit") (rOpaque "IOError")
  let call := rPrimCall "File.writeTextIn" [callR] ["path", "text"] [rLocal 0, rLit "x"]
  let body := Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", ret), ("inner", call)])])])]
  let core := rCoreApp "File.writeTextIn" [callR] [rCoreVar 0, rCoreStr "x"]
  rDef view key (rHdr ["p"] [rOpaque "Scope.PathIn" callR] ret [rAtom "File.Write" boundR]) body core

private def rCheckReqDef (view : Array String) (key host : String) (lo hi : Int) (ranges : List Json) : Json :=
  let ty := rResult (rOpaque "Http.RequestIn" ranges.head!) rCheckErr
  let call := rPrimCall "Http.checkRequestIn" ranges ["hostPattern", "minimumPort", "maximumPort", "request"] [rLit host, rILit lo, rILit hi, rLocal 0]
  let body := Json.mkObj [("bind", Json.mkObj [("shadow", toJson false), ("ty", ty), ("expr", call), ("rest", Json.mkObj [("last", Json.mkObj [("expr", toJson "unit")])])])]
  let bound := rCoreApp "Http.checkRequestIn" ranges [rCoreStr host, rCoreInt lo, rCoreInt hi, rCoreVar 0]
  let core := Json.mkObj [("letIn", Json.mkObj [("bound", bound), ("body", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", toJson "unit")])])])])])]
  rDef view key (rHdr ["req"] [rClientReq] (baseTy "Unit")) body core

private partial def countNonTopRanges : Json → Nat
  | .arr xs => xs.foldl (fun acc v => acc + countNonTopRanges v) 0
  | .obj kvs =>
    kvs.toArray.foldl (fun acc (k, v) =>
      let c1 := if k == "ix" then
        match v.getObjVal? "fixed" with
        | .ok fv => if fv != rTop then 1 else 0
        | .error _ => 0
      else 0
      let c2 := if k == "ranges" then
        match v with
        | .arr rs => (rs.filter (fun r => canonical r != canonical (Json.mkObj [("fixed", rTop)]))).size
        | _ => 0
      else 0
      acc + c1 + c2 + countNonTopRanges v) 0
  | _ => 0

private partial def allToTop : Json → Json
  | .arr xs => .arr (xs.map allToTop)
  | .obj kvs =>
    Json.mkObj (kvs.toArray.toList.map fun (k, v) =>
      let v' := allToTop v
      if k == "ix" then
        match v'.getObjVal? "fixed" with
        | .ok _ => (k, Json.mkObj [("fixed", rTop)])
        | .error _ => (k, v')
      else if k == "ranges" then
        match v' with
        | .arr rs => (k, .arr (rs.map fun _ => Json.mkObj [("fixed", rTop)]))
        | _ => (k, v')
      else (k, v'))
  | other => other

private def buildRangeFixtures (fixtureRoot : System.FilePath) :
    IO (FiveFiles × List (String × Option String) × List (String × Option String)) := do
  let (table, view) ← loadStandardMeta fixtureRoot
  let cat ← readFileStrict (fixtureRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json")
  let catEffs ← IO.ofExcept (reqArr cat "effects" "catalog")
  let wide := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (1000 : Nat)), ("items", toJson (1000 : Nat))]),
    ("whole", Json.mkObj [("operations", toJson (10000 : Nat)), ("items", toJson (10000 : Nat))])
  ]
  let zero := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (0 : Nat)), ("items", toJson (0 : Nat))]),
    ("whole", Json.mkObj [("operations", toJson (0 : Nat)), ("items", toJson (0 : Nat))])
  ]
  let mkScope (lim : Json) := Json.mkObj [
    ("patterns", Json.arr #[Json.mkObj [("text", toJson "/data/**"), ("range", rTree)]]),
    ("hosts", Json.arr #[
      Json.mkObj [("text", toJson "api.example.com"), ("pattern", rApi)],
      Json.mkObj [("text", toJson "192.168.1.0/24"), ("pattern", rLanHost)]
    ]),
    ("limits", lim)
  ]
  let pathDefs : List (String × Json × Option String) := [
    ("fn:1", rCheckPathDef view "fn:1" (some "/data/**") none [rTree], none),
    ("fn:2", rCheckPathDef view "fn:2" (some "/data/**") none [rATree], some "notCovered"),
    ("fn:3", rCheckPathDef view "fn:3" none (some 1) [rTree] ["pattern", "raw"] [baseTy "String", baseTy "String"], some "unknownSource"),
    ("fn:4", rCheckPathDef view "fn:4" none (some 1) [rTop] ["pattern", "raw"] [baseTy "String", baseTy "String"], none),
    ("fn:5", rWriteDef view "fn:5" rTree rATree, none),
    ("fn:6", rCheckReqDef view "fn:6" "api.example.com" 443 443 [rEp 443 443], none),
    ("fn:7", rCheckReqDef view "fn:7" "api.example.com" 443 444 [rEp 443 443], some "notCovered"),
    ("fn:8", rCheckReqDef view "fn:8" "192.168.1.0/24" 443 443 [rEpLan], none),
    ("fn:9", rCheckReqDef view "fn:9" "api.example.com" 443 80 [rEp 80 443], some "unknownSource"),
    ("fn:10", rCheckReqDef view "fn:10" "api.example.com" 443 80 [rTop], none),
    ("fn:11", rCheckReqDef view "fn:11" "api.example.com" 80 443 [rEp 80 443], none)
  ]
  let budgetDefs : List (String × Json × Option String) := [
    ("fn:21", rCheckPathDef view "fn:21" none (some 1) [rTree] ["pattern", "raw"] [baseTy "String", baseTy "String"], some "budgetExceeded"),
    ("fn:22", rCheckPathDef view "fn:22" none (some 1) [rTop] ["pattern", "raw"] [baseTy "String", baseTy "String"], none),
    ("fn:23", rCheckPathDef view "fn:23" (some "/data/**") none [rTree], none)
  ]
  let mkCorpusInp (nm : String) (ds : List (String × Json × Option String)) (lim : Json) : Json :=
    Json.mkObj [
      ("group", toJson "golden"), ("name", toJson nm), ("excluded", Json.arr #[]), ("dataTypes", Json.arr #[]),
      ("definitions", Json.arr (ds.toArray.map fun x => x.2.1)),
      ("constants", Json.arr #[]), ("ops", Json.arr #[]), ("effects", Json.arr #[]), ("primOps", Json.arr #[]),
      ("classes", Json.arr #[]), ("impls", Json.arr #[]), ("issuerEffects", Json.arr #[]), ("handlerObservations", Json.arr #[]),
      ("scopeAcceptance", mkScope lim),
      ("candidates", Json.arr #[]), ("aliases", Json.arr #[]), ("records", Json.arr #[]),
      ("testers", Json.arr #[]), ("externals", Json.arr #[]), ("logicCertificates", Json.arr #[])
    ]
  let mkBuiltinInp (nm : String) : IO Json := do
    let effs := ["State", "File.Write"]
    let mut prims : Array Json := #[
      Json.mkObj [("name", toJson "Scope.checkPathIn"), ("kind", toJson "primitive"), ("owner", Json.null)],
      Json.mkObj [("name", toJson "Http.checkRequestIn"), ("kind", toJson "primitive"), ("owner", Json.null)]
    ]
    for eff in effs do
      let some row := catEffs.find? (fun r => (r.getObjValAs? String "name").toOption == some eff)
        | throw (IO.userError s!"missing catalog effect {eff}")
      for (kind, field) in [("operation", "ops"), ("issuer", "issuers")] do
        let keys ← IO.ofExcept (reqArr row field "eff")
        for k in keys do
          prims := prims.push (Json.mkObj [("name", k), ("kind", toJson kind), ("owner", toJson eff)])
    return Json.mkObj [("group", toJson "golden"), ("name", toJson nm), ("primitives", Json.arr prims), ("effects", toJson effs), ("dataDecls", Json.arr #[])]
  let mkStdlibInp (nm : String) : Json :=
    Json.mkObj [("group", toJson "golden"), ("name", toJson nm), ("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])]
  let corpus := Json.mkObj [
    ("version", toJson (21 : Nat)), ("standardTable", table),
    ("annotations", Json.mkObj [("tailMatch", Json.arr #[toJson (0 : Nat), toJson (0 : Nat)])]),
    ("inputs", Json.arr #[mkCorpusInp "range-paths" pathDefs wide, mkCorpusInp "range-budget" budgetDefs zero])
  ]
  let builtins := Json.mkObj [
    ("version", toJson (10 : Nat)), ("standardTable", table),
    ("inputs", Json.arr #[← mkBuiltinInp "range-paths", ← mkBuiltinInp "range-budget"])
  ]
  let stdlib := Json.mkObj [
    ("version", toJson (10 : Nat)), ("standardTable", table),
    ("inputs", Json.arr #[mkStdlibInp "range-paths", mkStdlibInp "range-budget"])
  ]
  let coverage := Json.mkObj [
    ("version", toJson (8 : Nat)), ("seedXor", toJson (0 : Nat)), ("randomCases", toJson (0 : Nat)),
    ("boundaryCases", toJson (1 : Nat)), ("kinds", Json.mkObj []),
    ("cases", Json.arr #[Json.mkObj [
      ("name", toJson "ranged-function"), ("decls", Json.arr #[]),
      ("ty", Json.mkObj [
        ("kind", toJson "function"), ("names", toJson #["value"]),
        ("params", Json.arr #[Json.mkObj [("kind", toJson "integer"), ("args", Json.arr #[])]]),
        ("ret", Json.mkObj [("kind", toJson "integer"), ("args", Json.arr #[])]),
        ("eff", Json.arr #[rAtom "File.Write" rTree])
      ]),
      ("arms", Json.arr #[Json.mkObj [("guarded", toJson false), ("alts", Json.arr #[Json.mkObj [("kind", toJson "wild")]])]]),
      ("pattern", Json.mkObj [("kind", toJson "wild")]),
      ("expected", Json.mkObj [("exhaustive", toJson true), ("uncovered", Json.null), ("unreachable", Json.arr #[])]),
      ("irrefutable", toJson true), ("irrefutableWitness", Json.null),
      ("coverageView", Json.arr #[]), ("package", toJson "author")
    ]])
  ]
  let coverageProgram := Json.mkObj [
    ("version", toJson (9 : Nat)),
    ("inputs", Json.arr #[
      Json.mkObj [
        ("group", toJson "golden"), ("name", toJson "range-paths"),
        ("matches", Json.arr #[Json.mkObj [
          ("node", toJson (1 : Nat)), ("rangeParams", Json.arr #[]),
          ("scrutineeTy", rResult (rOpaque "Scope.PathIn" rTree) rScopeErr),
          ("arms", Json.arr #[
            Json.mkObj [("alts", Json.arr #[Json.mkObj [("con", Json.mkObj [("name", toJson "Result.Ok"), ("args", Json.arr #[toJson "wild"])])]]), ("guarded", toJson false)],
            Json.mkObj [("alts", Json.arr #[Json.mkObj [("con", Json.mkObj [("name", toJson "Result.Error"), ("args", Json.arr #[toJson "wild"])])]]), ("guarded", toJson false)]
          ]),
          ("coverageView", toJson view), ("package", toJson "author")
        ]]),
        ("bindings", Json.arr #[])
      ],
      Json.mkObj [("group", toJson "golden"), ("name", toJson "range-budget"), ("matches", Json.arr #[]), ("bindings", Json.arr #[])]
    ])
  ]
  return ({ corpus, builtins, stdlib, coverage, coverageProgram },
          pathDefs.map fun x => (x.1, x.2.2),
          budgetDefs.map fun x => (x.1, x.2.2))

/-- Build the exact `domain` interval corpus used by `IntervalSurfaceVersionTests`. -/
private def buildDomainIntervalCorpus : Json := Id.run do
  let intTy := baseTy "Integer"
  let zeroBody := Json.mkObj [("operations", toJson "0"), ("temporary", toJson "0"), ("saved", toJson "0"), ("peak", toJson "0")]
  let zeroWhole := Json.mkObj [("operations", toJson "0"), ("saved", toJson "0"), ("peak", toJson "0")]
  let zeroState := Json.mkObj [("body", zeroBody), ("whole", zeroWhole)]
  let limits := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson "100000"), ("items", toJson "100000")]),
    ("whole", Json.mkObj [("operations", toJson "1000000"), ("items", toJson "1000000")])
  ]
  let widthNames := ["Integer8", "Integer16", "Integer32", "UnsignedInteger16", "UnsignedInteger32", "UnsignedInteger64"]
  let shiftTypes : List (String × Json × Nat × Bool) := [
    ("Integer", intTy, 64, true),
    ("Integer64", intTy, 64, false),
    ("UnsignedInteger", baseTy "UnsignedInteger64", 64, false),
    ("UnsignedInteger8", baseTy "Byte", 8, false),
    ("Integer8", baseTy "Integer8", 8, true),
    ("Integer16", baseTy "Integer16", 16, true),
    ("Integer32", baseTy "Integer32", 32, true),
    ("UnsignedInteger16", baseTy "UnsignedInteger16", 16, true),
    ("UnsignedInteger32", baseTy "UnsignedInteger32", 32, true),
    ("UnsignedInteger64", baseTy "UnsignedInteger64", 64, true),
    ("Byte", baseTy "Byte", 8, true)
  ]
  let lowerFirst (s : String) : String :=
    match s.toList with
    | [] => ""
    | c :: cs => String.ofList (c.toLower :: cs)
  let mut inputs : Array Json := #[]
  let mut totalTypes : Nat := 0
  for (modName, ty, bits, isPrim) in shiftTypes do
    let dirs := if modName.startsWith "Integer" then ["left", "right", "rightUnsigned"] else ["left", "right"]
    for dir in dirs do
      let sfxName := match dir with | "left" => "shiftLeft" | "right" => "shiftRight" | _ => "shiftRightUnsigned"
      let decl := s!"resolved:{modName}.{sfxName}"
      let binding := Json.mkObj [
        ("declaration", toJson decl), ("name", toJson s!"Benitoite.{modName}.{sfxName}"),
        ("argumentTypes", Json.arr #[ty, intTy]),
        ("rule", Json.mkObj [("fixedDomain", Json.mkObj [("operand", ty), ("direction", toJson dir)])])
      ]
      for (sfx, amt, rev) in [("negative", (-1 : Int), false), ("width", (bits : Int), true), ("inside0", (0 : Int), false), ("insideLast", (bits - 1 : Int), false)] do
        let label := s!"{modName}{sfxName}{sfx}"
        let fullName := s!"M.{label}"
        let outside := amt < 0 || amt >= bits
        let tyName := (ty.getObjVal? "base" >>= (·.getObjValAs? String "name")).toOption.getD "Integer"
        let isByte := tyName == "Byte"
        let ops : Nat := if rev then 45 else 43
        let saved : Nat := 6 + (if outside then 1 else 0)
        let peak : Nat := if rev then 14 else 13
        let cov := if isByte then "unsupported" else "complete"
        let defR := if cov == "complete" then toJson "bottom" else toJson "top"
        let unk := !outside
        let wMap := Json.mkObj (widthNames.map fun wn => (wn, if unk then toJson "top" else toJson "bottom"))
        let warns := if outside then
          Json.arr #[Json.mkObj [("key", Json.arr #[toJson fullName, toJson "1"]), ("operation", Json.mkObj [("standard", toJson decl)]), ("cause", toJson "outsideDomain")]]
        else Json.arr #[]
        let fnTy := Json.mkObj [("fn", Json.mkObj [("names", toJson #["a", "n"]), ("params", Json.arr #[ty, intTy]), ("ret", ty), ("eff", Json.arr #[])])]
        let typesArr : Array Json := if rev then #[ty, ty, fnTy, intTy, ty] else #[ty, ty, fnTy, ty, intTy]
        totalTypes := totalTypes + typesArr.size
        let ctx := Json.mkObj [
          ("budget", Json.mkObj [
            ("body", Json.mkObj [("operations", toJson (toString (ops - 1))), ("temporary", toJson "0"), ("saved", toJson (toString saved)), ("peak", toJson (toString peak))]),
            ("whole", Json.mkObj [("operations", toJson (toString ops)), ("saved", toJson "0"), ("peak", toJson (toString peak))])
          ]),
          ("next", Json.arr #[toJson fullName, toJson (toString typesArr.size)]),
          ("identities", Json.arr ((List.range typesArr.size).toArray.map fun i => Json.arr #[toJson fullName, toJson (toString i)])),
          ("unsupported", toJson isByte)
        ]
        let exp := Json.mkObj [
          ("integer", toJson (if outside then "bottom" else "top")),
          ("boolean", Json.arr #[toJson (!outside), toJson (!outside)]),
          ("other", toJson (!outside)), ("mayFail", toJson true),
          ("widths", wMap), ("nonIntegerOther", toJson (unk || !outside)),
          ("returnedInteger", defR), ("returnedWidths", Json.mkObj (widthNames.map fun wn => (wn, defR))),
          ("warnings", warns), ("coverage", toJson cov),
          ("after", Json.mkObj [("body", zeroBody), ("whole", Json.mkObj [("operations", toJson (toString ops)), ("saved", toJson (toString saved)), ("peak", toJson (toString peak))])]),
          ("context", ctx)
        ]
        let operand :=
          if tyName == "Integer" then rILit 1
          else if isByte then Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("byte", Json.mkObj [("value", toJson (1 : Nat))])])])]
          else Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [(lowerFirst tyName, Json.mkObj [("value", toJson (1 : Nat))])])])]
        let args := if rev then #[rILit amt, operand] else #[operand, rILit amt]
        let labels := if rev then #[toJson "n", toJson "a"] else #[Json.null, Json.null]
        let positions := if rev then #[toJson (1 : Nat), toJson (0 : Nat)] else #[toJson (0 : Nat), toJson (1 : Nat)]
        let calleeKey := if isPrim then "primName" else "funName"
        let source := Json.mkObj [("call", Json.mkObj [
          ("callee", Json.mkObj [(calleeKey, Json.mkObj [("name", toJson decl), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]),
          ("labels", Json.arr labels), ("positions", Json.arr positions), ("args", Json.arr args)
        ])]
        let cv :=
          if tyName == "Integer" then Json.mkObj [("integer", toJson "1")]
          else if isByte then Json.mkObj [("other", ty)]
          else Json.mkObj [(tyName, toJson "1")]
        let outcome := Json.mkObj [("failed", toJson "outsideDomain")]
        let ev :=
          if isByte then Json.mkObj [("excluded", toJson "notClosedOrFuel")]
          else if outside then
            Json.mkObj [
              ("outcome", outcome),
              ("trace", Json.arr #[Json.mkObj [
                ("key", Json.arr #[toJson fullName, toJson "1"]),
                ("operation", Json.mkObj [("standard", toJson decl)]),
                ("arguments", Json.arr #[cv, Json.mkObj [("integer", toJson (toString amt))]]),
                ("result", outcome)
              ]])
            ]
          else Json.mkObj [("excluded", toJson "unknownFailure")]
        let defObj := Json.mkObj [
          ("name", toJson fullName), ("kind", toJson "function"), ("params", Json.arr #[]), ("rangeParams", Json.arr #[]),
          ("type", ty), ("body", Json.mkObj [("last", Json.mkObj [("expr", source)])]),
          ("types", Json.arr (typesArr.zipIdx.map fun (t, i) => Json.mkObj [("key", Json.arr #[toJson fullName, toJson (toString i)]), ("type", t)])),
          ("sourceKeys", Json.arr #[Json.arr #[toJson fullName, toJson "1"]]),
          ("expected", exp), ("evaluation", ev)
        ]
        inputs := inputs.push (Json.mkObj [
          ("name", toJson fullName), ("fuel", toJson "0"), ("limits", limits), ("initial", zeroState),
          ("constants", Json.arr #[]), ("standards", Json.arr #[binding]),
          ("apiAt", Json.arr #[Json.mkObj [("key", Json.arr #[toJson fullName, toJson "1"]), ("declaration", toJson decl)]]),
          ("modules", Json.arr #[Json.mkObj [("name", toJson "M"), ("definitions", Json.arr #[defObj])]])
        ])
  let fuelStr := toString (4 * totalTypes + 32)
  let inputsWithFuel := inputs.map fun i => i.setObjVal! "fuel" (toJson fuelStr)
  Json.mkObj [
    ("kind", toJson "interval-corpus"), ("version", toJson (3 : Nat)), ("surfaceVersion", toJson (18 : Nat)),
    ("traversalVersion", toJson (1 : Nat)), ("profile", toJson "domain"), ("inputs", Json.arr inputsWithFuel)
  ]

def runRangeIndependent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let (baseData, pathCases, budgetCases) ← buildRangeFixtures fRoot
  let allCases := pathCases ++ budgetCases
  withStageTmp roots "range" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_fixture_is_not_all_top" fun _ => do
      assertCond "non_top_ranges >= 20" (countNonTopRanges baseData.corpus >= 20)
      let txt := baseData.corpus.compress
      for k in ["\"path\"", "\"endpoint\"", "\"ip\""] do
        assertIn s!"range kind {k}" k txt)
    methods := methods.push (← runMethod roots tmp "test_six_entries" fun rec => do
      for (tool, _) in sixTools do
        if tool == "surfaceCheck" then continue
        let tr ← runEntryTool rec tool baseData "range-paths"
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "surfaceCheckAll" then
          assertEqIO "range surfaceCheckAll exit" tr.exitCode 1
          let inps ← IO.ofExcept (reqField baseData.corpus "inputs" "c")
          assertEqIO "range surfaceCheckAll nonTopRanges" (← IO.ofExcept (reqNat rep "nonTopRanges" tool)) (countNonTopRanges inps)
          let outcomes ← IO.ofExcept (reqArr rep "outcomes" tool)
          for (key, reason?) in allCases do
            let some row := outcomes.find? (fun o =>
              let dn := (o.getObjValAs? String "definition").toOption.getD ""
              dn.endsWith s!"({key})" || dn == key)
              | throw (IO.userError s!"missing outcome for {key}")
            match reason? with
            | none => assertEqIO s!"range {key} matched" (← IO.ofExcept (reqStr row "category" "o")) "matched"
            | some r =>
              assertEqIO s!"range {key} mismatched" (← IO.ofExcept (reqStr row "category" "o")) "mismatched"
              assertIn s!"range {key} cover" "required check is not covered:" row.compress
              assertIn s!"range {key} reason" r row.compress
        else
          assertEqIO s!"range {tool} exit" tr.exitCode 0
          if tool == "desugarDiff" then
            assertJsonEq "desugarDiff defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
              (Json.mkObj [("matched", toJson allCases.length), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
            let ntr ← IO.ofExcept (reqNat rep "nonTopRanges" tool)
            assertEqIO "desugarDiff nonTopRanges" ntr (countNonTopRanges baseData.corpus)
            assertCond "desugarDiff nonTopRanges > 0" (ntr > 0)
          else if tool == "builtinCheck" then
            assertEqIO "builtinCheck errs" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
            assertEqIO "builtinCheck checkedInputs" (← IO.ofExcept (reqNat rep "checkedInputs" tool)) 2
          else
            assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) 1
            assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0)
    methods := methods.push (← runMethod roots tmp "test_program_coverage_reads_open_range_at_match" fun rec => do
      let cp1 ← IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "matches", "0", "scrutineeTy"] (rResult (rOpaqueVar "Scope.PathIn") rScopeErr))
      let cp2 ← IO.ofExcept (setAt cp1 ["inputs", "0", "matches", "0", "rangeParams"] (toJson #["path"]))
      let tr1 ← runEntryTool rec "coverageProgramDiff" { baseData with coverageProgram := cp2 } "range-paths"
      assertEqIO "range open match exit" tr1.exitCode 0
      let rep1 ← match tr1.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertJsonEq "range open match" (← IO.ofExcept (reqField rep1 "matches" "rep"))
        (Json.mkObj [("cases", toJson (1 : Nat)), ("matched", toJson (1 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)), ("fuelExhausted", toJson (0 : Nat))])
      let cpBadVar ← IO.ofExcept (setAt cp2 ["inputs", "0", "matches", "0", "scrutineeTy"] (rResult (rOpaqueVar "Scope.PathIn" 1) rScopeErr))
      let tr2 ← runEntryTool rec "coverageProgramDiff" { baseData with coverageProgram := cpBadVar } "range-paths"
      assertEqIO "range oob var exit" tr2.exitCode 2
      assertCond "range oob var report none" tr2.report.isNone
      assertIn "range oob var stderr" "range variable outside declaration" tr2.stderr
      let cp3 ← IO.ofExcept (setAt cp2 ["inputs", "0", "matches", "0", "scrutineeTy"] (rResult (rOpaque "Scope.PathIn" rTree) rScopeErr))
      let cpNoRp ← IO.ofExcept (delAt cp3 ["inputs", "0", "matches", "0"] "rangeParams")
      let tr3 ← runEntryTool rec "coverageProgramDiff" { baseData with coverageProgram := cpNoRp } "range-paths"
      assertEqIO "range del rangeParams exit" tr3.exitCode 2
      assertCond "range del rangeParams report none" tr3.report.isNone
      assertIn "range del rangeParams stderr" "missing exchange field: rangeParams" tr3.stderr)
    methods := methods.push (← runMethod roots tmp "test_groups_are_non_top_at_both_entries" fun rec => do
      for (nm, cases) in [("range-paths", pathCases), ("range-budget", budgetCases)] do
        let filt (doc : Json) : IO Json := do
          let arr ← IO.ofExcept (reqArr doc "inputs" "doc")
          return doc.setObjVal! "inputs" (Json.arr (arr.filter fun i => (i.getObjValAs? String "name").toOption == some nm))
        let sub : FiveFiles := {
          baseData with
          corpus := ← filt baseData.corpus
          builtins := ← filt baseData.builtins
          stdlib := ← filt baseData.stdlib
          coverageProgram := ← filt baseData.coverageProgram
        }
        let cnt := countNonTopRanges sub.corpus
        assertCond s!"range group {nm} nonTop > 0" (cnt > 0)
        let rej := (cases.filter fun x => x.2.isSome).length
        for tool in ["desugarDiff", "surfaceCheckAll"] do
          let tr ← runEntryTool rec tool sub nm
          assertEqIO s!"range group {nm}/{tool}" tr.exitCode (if tool == "desugarDiff" then 0 else 1)
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          assertEqIO s!"range group {nm}/{tool} ntr" (← IO.ofExcept (reqNat rep "nonTopRanges" tool)) cnt
          if tool == "desugarDiff" then
            assertJsonEq "defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
              (Json.mkObj [("matched", toJson cases.length), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          else
            assertJsonEq "counts" (← IO.ofExcept (reqField rep "counts" tool))
              (Json.mkObj [("matched", toJson (cases.length - rej)), ("mismatched", toJson rej), ("tailMatchNormalized", toJson (0 : Nat)),
                           ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]))
    methods := methods.push (← runMethod roots tmp "test_surface_check_reasons" fun rec => do
      for (inpName, cases) in [("range-paths", pathCases), ("range-budget", budgetCases)] do
        for (key, reason?) in cases do
          let tr ← runEntryTool rec "surfaceCheck" baseData inpName (some key)
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          match reason? with
          | none =>
            assertEqIO s!"range sc {inpName}/{key}" tr.exitCode 0
            assertJsonEq "ok" (← IO.ofExcept (reqField rep "result" "rep")) (Json.mkObj [("ok", toJson true)])
          | some r =>
            assertEqIO s!"range sc {inpName}/{key}" tr.exitCode 1
            assertEqIO "cover reason" (← IO.ofExcept (getAt rep ["result", "cover", "reason"] >>= (·.getStr?))) r
            assertEqIO "preorder 0" (← IO.ofExcept (getAt rep ["result", "cover", "key", "surfacePreorder"] >>= (·.getNat?))) 0
      let trAll ← runEntryTool rec "surfaceCheck" baseData "range-paths"
      assertEqIO "range sc whole" trAll.exitCode 1
      let repAll ← match trAll.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "range sc whole reason" (← IO.ofExcept (getAt repAll ["result", "cover", "reason"] >>= (·.getStr?))) "notCovered")
    methods := methods.push (← runMethod roots tmp "test_cover_only_effect_bound" fun rec => do
      let d4P := ["inputs", "0", "definitions", "4", "scope", "inScope"]
      let c1 ← IO.ofExcept (setAt baseData.corpus (d4P ++ ["surface", "header", "eff"]) (Json.arr #[rAtom "File.Write" rATree]))
      let c2 ← IO.ofExcept (setAt c1 (d4P ++ ["core", "header", "eff"]) (Json.arr #[rAtom "File.Write" rATree]))
      let c3 ← IO.ofExcept (setAt c2 (d4P ++ ["surface", "body", "last", "expr", "returnE", "inner", "call", "callee", "primName", "ranges"]) (Json.arr #[Json.mkObj [("fixed", rTree)]]))
      let c4 ← IO.ofExcept (setAt c3 (d4P ++ ["surface", "header", "params"]) (Json.arr #[rOpaque "Scope.PathIn" rTree]))
      let tr1 ← runEntryTool rec "surfaceCheck" { baseData with corpus := c4 } "range-paths" (some "fn:5")
      assertEqIO "range cover bound 1" tr1.exitCode 1
      let rep1 ← match tr1.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "range cover bound 1 reason" (← IO.ofExcept (getAt rep1 ["result", "error", "reason"] >>= (·.getStr?))) "declared effect range does not cover the inferred range"
      let t1 ← IO.ofExcept (setAt baseData.corpus (d4P ++ ["surface", "header", "eff"]) (Json.arr #[rAtom "File.Write" rTree]))
      let t2 ← IO.ofExcept (setAt t1 (d4P ++ ["core", "header", "eff"]) (Json.arr #[rAtom "File.Write" rTree]))
      let t3 ← IO.ofExcept (setAt t2 (d4P ++ ["surface", "body", "last", "expr", "returnE", "inner", "call", "callee", "primName", "ranges"]) (Json.arr #[Json.mkObj [("fixed", rTop)]]))
      let t4 ← IO.ofExcept (setAt t3 (d4P ++ ["surface", "header", "params"]) (Json.arr #[rOpaque "Scope.PathIn" rTop]))
      let tr2 ← runEntryTool rec "surfaceCheck" { baseData with corpus := t4 } "range-paths" (some "fn:5")
      assertEqIO "range cover bound 2" tr2.exitCode 1)
    methods := methods.push (← runMethod roots tmp "test_all_top_input_reports_no_ranges" fun rec => do
      let inps ← IO.ofExcept (reqField baseData.corpus "inputs" "c")
      let cTop := baseData.corpus.setObjVal! "inputs" (allToTop inps)
      let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := cTop } "range-paths"
      assertEqIO "range all top exit" tr.exitCode 0
      let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "range all top ntr" (← IO.ofExcept (reqNat rep "nonTopRanges" "rep")) 0)
    methods := methods.push (← runMethod roots tmp "test_input_validation" fun rec => do
      let nonCanonHost := Json.arr #[Json.mkObj [("text", toJson "h"), ("pattern", Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [("family", toJson "v4"), ("network", toJson (3232235777 : Nat)), ("prefixLen", toJson (32 : Nat))])])])]]
      let hostBitsHost := Json.arr #[Json.mkObj [("text", toJson "h"), ("pattern", Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [("family", toJson "v4"), ("network", toJson (3232235777 : Nat)), ("prefixLen", toJson (24 : Nat))])])])]]
      for (lbl, patch?) in [("noncanonical cidr", some nonCanonHost), ("host bits", some hostBitsHost), ("missing scope", none)] do
        let badC ← match patch? with
          | none => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "scopeAcceptance"] Json.null)
          | some h => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "scopeAcceptance", "hosts"] h)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "range-paths"
        assertEqIO s!"range val {lbl}" tr.exitCode 2
      let badRvar ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "header", "params"] (Json.arr #[rOpaqueVar "Scope.PathIn"]))
      let trRv ← runEntryTool rec "desugarDiff" { baseData with corpus := badRvar } "range-paths"
      assertEqIO "range rvar" trRv.exitCode 2
      assertIn "range rvar" "range variable" trRv.stderr
      for (fld, val) in [("ret", rResult (rOpaqueVar "Scope.PathIn" 1) rScopeErr), ("admitsR", Json.mkObj [("covers", Json.mkObj [("inner", toJson (0 : Nat)), ("outer", toJson (1 : Nat))])])] do
        let badB ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "primitives", "0", fld] val)
        let tr ← runEntryTool rec "surfaceCheck" { baseData with builtins := badB } "range-paths"
        assertEqIO s!"range prim {fld}" tr.exitCode 2
        assertIn s!"range prim {fld}" s!"unexpected exchange field: {fld}" tr.stderr
      let inverted := rEp 443 80
      let badInv ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "5", "scope", "inScope", "surface", "body", "bind", "expr", "call", "callee", "primName", "ranges"] (Json.arr #[Json.mkObj [("fixed", inverted)]]))
      let trInv ← runEntryTool rec "desugarDiff" { baseData with corpus := badInv } "range-paths"
      assertEqIO "range inverted" trInv.exitCode 2
      assertIn "range inverted" "range is not well-formed and canonical" trInv.stderr
      let badValC ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "valContents"] (Json.arr #[Json.mkObj [("name", toJson "Http.RequestIn"), ("content", toJson "104:[]")]]))
      let trVc ← runEntryTool rec "surfaceCheck" { baseData with builtins := badValC } "range-paths"
      assertEqIO "range valContents" trVc.exitCode 2
      assertIn "range valContents" "unexpected exchange field: valContents" trVc.stderr
      let trOld ← runEntryTool rec "desugarDiff" (baseData.setVersion "corpus" 14) "range-paths"
      assertEqIO "range old v14" trOld.exitCode 2)
    -- IntervalSurfaceVersionTests (2 methods)
    let domainCorpus := buildDomainIntervalCorpus
    methods := methods.push (← runMethod roots tmp "test_current_surface_keeps_independent_analysis_and_evaluation" fun rec => do
      assertEqIO "domain surfaceVersion" (← IO.ofExcept (reqNat domainCorpus "surfaceVersion" "domain")) 18
      for mode in ["analyze", "eval"] do
        let tr ← runIntervalTool rec mode domainCorpus
        assertCond s!"interval domain {mode} exit 0|1" (tr.exitCode == 0 || tr.exitCode == 1)
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertCond s!"interval domain {mode} no invalidInput" (!containsSub rep.compress "invalidInput")
        let matched ← IO.ofExcept (reqBool rep "matched" "rep")
        assertCond s!"interval domain {mode} matched=true" matched)
    methods := methods.push (← runMethod roots tmp "test_surface_version_boundaries" fun rec => do
      for sv in [14, 15, 16, 17] do
        let bad := domainCorpus.setObjVal! "surfaceVersion" (toJson sv)
        let tr ← runIntervalTool rec "analyze" bad
        assertEqIO s!"interval sv {sv}" tr.exitCode 2
      let badRvar ← IO.ofExcept (setAt domainCorpus ["inputs", "0", "modules", "0", "definitions", "0", "params"]
        (Json.arr #[Json.mkObj [("opaque", Json.mkObj [("name", toJson "101:[]"), ("ix", Json.mkObj [("rvar", toJson (0 : Nat))])])]]))
      let trRv ← runIntervalTool rec "analyze" badRvar
      assertEqIO "interval rvar exit" trRv.exitCode 2
      let repRv ← match trRv.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "interval rvar msg" (← IO.ofExcept (reqStr repRv "invalidInput" "rep")) "range variable outside declaration")
    finishStageReport "range-independent" methods outPath?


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
    (named-independent, range-independent). -/
def cliMain (args : List String) : IO UInt32 := do
  let (roots, o, _fix, fRoot, st) ← cliIndependentCommon args
  match st with
  | "named-independent" => runNamedIndependent roots o _fix fRoot
  | "range-independent" => runRangeIndependent roots o fRoot
  | other => throw (IO.userError s!"unknown independent stage for group C: {other}")

end FormalSuite.Tests.IndependentGroupC
