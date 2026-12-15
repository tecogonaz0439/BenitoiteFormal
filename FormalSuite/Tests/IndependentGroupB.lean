/-
Ported independent exchange stages (Group B: 2 stages):
5. `batch4-independent` (all 15 methods)
6. `extensible-independent` (all 22 methods)

Every method invokes the compiled Lean executables and checks every positive count
and negative diagnostic/reason/path checked by the independent exchange suites.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalSuite.Tests.IndependentCommon

namespace FormalSuite.Tests.IndependentGroupB
open Lean
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalSuite.Tests.IndependentCommon

private def baseTy (name : String) : Json :=
  Json.mkObj [("base", Json.mkObj [("name", toJson name)])]

private partial def aliasInteger64 : Json → Json
  | .arr xs => .arr (xs.map aliasInteger64)
  | .obj kvs => Json.mkObj (kvs.toArray.toList.map fun (k, v) =>
      if k == "name" && v == toJson "Integer" then (k, toJson "Integer64")
      else (k, aliasInteger64 v))
  | other => other

private partial def dropViewNames (names : List String) : Json → Json
  | .arr xs => .arr (xs.map (dropViewNames names))
  | .obj kvs =>
    Json.mkObj (kvs.toArray.toList.map fun (k, v) =>
      if k == "coverageView" then
        match v with
        | .arr vs => (k, .arr (vs.filter fun x => match x with | .str s => !names.contains s | _ => true))
        | _ => (k, dropViewNames names v)
      else (k, dropViewNames names v))
  | other => other

/-! ### 5. `batch4-independent` -/

def runBatch4Independent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "batch4-exchange")
  let baseData ← loadFiveFiles fixDir
  let batch2Data ← loadFiveFiles (fRoot / "tests" / "batch2-exchange")
  let defP (corpus : Json) (key : String) : IO (List String) := do
    let idx ← IO.ofExcept (findDefIndexByKey corpus key)
    return ["inputs", "0", "definitions", toString idx, "scope", "inScope"]
  withStageTmp roots "batch4" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-batch4"
        assertEqIO s!"batch4 {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (48 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
          assertEqIO "mismatches" (← IO.ofExcept (reqArr rep "mismatches" tool)).size 0
        else if tool == "builtinCheck" then
          assertEqIO "errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0
          assertEqIO "summaryMismatchCount" (← IO.ofExcept (reqNat rep "summaryMismatchCount" tool)) 0
        else if tool.startsWith "coverage" then
          let expM := if tool == "coverageDiff" then 6 else 3
          assertEqIO s!"{tool}.matched" (← IO.ofExcept (reqNat rep "matched" tool)) expM
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else
          assertJsonEq "surfaceCheckAll" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (48 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))]))
    methods := methods.push (← runMethod roots tmp "test_required_builder_fields" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let bindP := p201 ++ ["surface", "body", "builderBind"]
      for key in ["kind", "rest"] do
        let badC ← IO.ofExcept (delAt baseData.corpus bindP key)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 del builderBind.{key}" tr.exitCode 2
      let opP := bindP ++ ["rest", "last", "expr", "returnE", "inner", "builderOp"]
      for key in ["op", "index", "args", "kind"] do
        let badC ← IO.ofExcept (delAt baseData.corpus opP key)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 del builderOp.{key}" tr.exitCode 2)
    methods := methods.push (← runMethod roots tmp "test_core_builder_fields_are_required_and_unambiguous" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let rootP := p201 ++ ["core", "body"]
      for (tag, keys) in [("builderLet", ["kind", "body"]), ("builderOp", ["kind", "op", "ref", "args"])] do
        let nodeP := if tag == "builderLet" then rootP else rootP ++ ["builderLet", "body"]
        for key in keys ++ ["extra", "ambiguous", "reference"] do
          let badC ← match key with
            | "extra" => IO.ofExcept (setAt baseData.corpus (nodeP ++ [tag, "unexpected"]) Json.null)
            | "ambiguous" => IO.ofExcept (setAt baseData.corpus (nodeP ++ ["unsupported"]) (Json.mkObj [("name", toJson "ignored")]))
            | "reference" =>
              if tag == "builderLet" then
                IO.ofExcept (setAt baseData.corpus (nodeP ++ [tag, "kind"])
                  (Json.mkObj [("list", Json.mkObj [("element", baseTy "Integer"), ("extra", Json.null)])]))
              else
                IO.ofExcept (setAt baseData.corpus (nodeP ++ [tag, "ref", "bound", "extra"]) Json.null)
            | _ => IO.ofExcept (delAt baseData.corpus (nodeP ++ [tag]) key)
          let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
          assertEqIO s!"batch4 core builder {tag}/{key}" tr.exitCode 2)
    methods := methods.push (← runMethod roots tmp "test_unknown_fields_are_not_discarded" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let surfP := p201 ++ ["surface"]
      for mutKind in ["outer", "payload", "reference", "kind", "batch2"] do
        let badC ← match mutKind with
          | "outer" => IO.ofExcept (setAt baseData.corpus (surfP ++ ["body", "empty"]) Json.null)
          | "payload" => IO.ofExcept (setAt baseData.corpus (surfP ++ ["body", "builderBind", "newField"]) Json.null)
          | "reference" => IO.ofExcept (setAt baseData.corpus (surfP ++ ["body", "builderBind", "refs"]) (Json.mkObj []))
          | "kind" => IO.ofExcept (setAt baseData.corpus (surfP ++ ["body", "builderBind", "kind"])
              (Json.mkObj [("list", Json.mkObj [("element", baseTy "Integer"), ("extra", Json.null)])]))
          | _ => IO.ofExcept (delAt baseData.corpus (surfP ++ ["header"]) "effParams")
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 unknown field {mutKind}" tr.exitCode 2)
    methods := methods.push (← runMethod roots tmp "test_builder_semantic_rejections" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let surfP := p201 ++ ["surface"]
      let innerP := surfP ++ ["body", "builderBind", "rest", "last", "expr", "returnE", "inner"]
      let cases : List (String × String) := [
        ("kind", "type or certificate check failed"),
        ("annotation", "type or certificate check failed"),
        ("ordinary", "local is missing or hidden"),
        ("index", "type or certificate check failed"),
        ("effect", "type or certificate check failed")
      ]
      for (mutKind, reason) in cases do
        let badC ← match mutKind with
          | "kind" => IO.ofExcept (setAt baseData.corpus (surfP ++ ["body", "builderBind", "kind"]) (toJson "bytes"))
          | "annotation" => IO.ofExcept (setAt baseData.corpus (innerP ++ ["builderOp", "kind"]) (toJson "bytes"))
          | "ordinary" => IO.ofExcept (setAt baseData.corpus innerP (Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]))
          | "index" => IO.ofExcept (setAt baseData.corpus (innerP ++ ["builderOp", "index"]) (toJson (1 : Nat)))
          | _ =>
            let ask := Json.mkObj [("call", Json.mkObj [
              ("callee", Json.mkObj [("opName", Json.mkObj [("name", toJson "ask"), ("tys", Json.arr #[]), ("ranges", Json.arr #[])])]),
              ("labels", Json.arr #[Json.null]), ("positions", Json.arr #[toJson (0 : Nat)]),
              ("args", Json.arr #[Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson (3 : Nat))])])])]])
            ])]
            let copied := Json.mkObj [("builderOp", Json.mkObj [
              ("op", toJson "copy"), ("index", toJson (0 : Nat)), ("args", Json.arr #[]), ("kind", toJson "string")
            ])]
            let blk := Json.mkObj [("block", Json.mkObj [("body", Json.mkObj [("discard", Json.mkObj [
              ("expr", ask), ("rest", Json.mkObj [("last", Json.mkObj [("expr", copied)])])
            ])])])]
            IO.ofExcept (setAt baseData.corpus innerP blk)
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch4" (some "fn:201")
        if mutKind == "index" then
          assertEqIO "batch4 builder index exit" tr.exitCode 2
          assertEqIO "batch4 builder index stderr" tr.stderr.trimAscii.toString "surfaceCheck: invalid function body scope"
          assertCond "batch4 builder index report none" tr.report.isNone
        else
          assertEqIO s!"batch4 builder sem {mutKind}" tr.exitCode 1
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          assertEqIO s!"batch4 builder sem {mutKind} reason" (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))) reason)
    methods := methods.push (← runMethod roots tmp "test_capture_boundaries" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let innerP := p201 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner"]
      let copied ← IO.ofExcept (getAt baseData.corpus innerP)
      let strTy := baseTy "String"
      let intTy := baseTy "Integer"
      let stateEff := Json.arr #[Json.mkObj [("name", Json.mkObj [("value", toJson "State"), ("ix", Json.mkObj [("fixed", toJson "top")])])]]
      let lam := Json.mkObj [("lam", Json.mkObj [
        ("names", Json.arr #[]), ("params", Json.arr #[]), ("ret", strTy), ("eff", stateEff),
        ("body", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", strTy), ("inner", copied)])])])])
      ])]
      let fixed := Json.mkObj [("expr", Json.mkObj [("label", toJson "left"), ("position", toJson (0 : Nat)), ("inner", copied)])]
      let hole := Json.mkObj [("hole", Json.mkObj [("label", toJson "right"), ("position", toJson (1 : Nat)), ("ty", strTy)])]
      let add := Json.mkObj [("primName", Json.mkObj [("name", toJson "%String.add"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]
      let partialCall := Json.mkObj [("partialCall", Json.mkObj [
        ("callee", add), ("names", toJson #["left", "right"]), ("args", Json.arr #[fixed, hole]), ("ret", strTy), ("eff", stateEff)
      ])]
      let calleeMut := Json.mkObj [("partialCall", Json.mkObj [
        ("callee", Json.mkObj [("ite", Json.mkObj [
          ("cond", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("boolean", Json.mkObj [("value", toJson true)])])])]),
          ("yes", Json.mkObj [("seq", Json.mkObj [("expr", copied), ("rest", Json.mkObj [("last", Json.mkObj [("expr", add)])])])]),
          ("no", Json.mkObj [("last", Json.mkObj [("expr", add)])])
        ])]),
        ("names", toJson #["left", "right"]),
        ("args", Json.arr #[Json.mkObj [("hole", Json.mkObj [("label", toJson "left"), ("position", toJson (0 : Nat)), ("ty", strTy)])], hole]),
        ("ret", strTy), ("eff", stateEff)
      ])]
      let copiedOp ← IO.ofExcept (getAt copied ["builderOp"])
      let variants : List Json := [
        lam,
        Json.mkObj [("lazyE", Json.mkObj [("body", Json.mkObj [("last", Json.mkObj [("expr", copied)])])])],
        partialCall,
        calleeMut,
        Json.mkObj [("partialCon", Json.mkObj [
          ("name", toJson "PosPair"), ("tys", Json.arr #[]),
          ("args", Json.arr #[
            Json.mkObj [("expr", Json.mkObj [("label", Json.null), ("position", toJson (0 : Nat)), ("inner", copied)])],
            Json.mkObj [("hole", Json.mkObj [("label", Json.null), ("position", toJson (1 : Nat)), ("ty", intTy)])]
          ])
        ])],
        Json.mkObj [("call", Json.mkObj [
          ("callee", Json.mkObj [("funName", Json.mkObj [("name", toJson "fn:318"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]),
          ("labels", Json.arr #[toJson "f"]), ("positions", Json.arr #[toJson (0 : Nat)]), ("args", Json.arr #[lam])
        ])],
        Json.mkObj [("handleFail", Json.mkObj [
          ("error", strTy), ("result", strTy),
          ("body", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson "ok")])])])])])]),
          ("clause", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("builderOp", copiedOp.setObjVal! "index" (toJson (2 : Nat)))])])])
        ])]
      ]
      for (expr, n) in variants.zipIdx do
        let badC ← IO.ofExcept (setAt baseData.corpus innerP expr)
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch4" (some "fn:201")
        assertEqIO s!"batch4 capture {n}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"batch4 capture {n} reason" (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))) "type or certificate check failed")
    methods := methods.push (← runMethod roots tmp "test_shared_numbering" fun rec => do
      let p210 ← defP baseData.corpus "fn:210"
      let p209 ← defP baseData.corpus "fn:209"
      let p214 ← defP baseData.corpus "fn:214"
      let p201 ← defP baseData.corpus "fn:201"
      let copiedOp ← IO.ofExcept (getAt baseData.corpus (p201 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner", "builderOp"]))
      let rest210 := p210 ++ ["surface", "body", "last", "expr", "returnE", "inner", "handleE", "clauses", "0", "body", "builderBind", "rest", "bind", "rest", "discard"]
      let cases : List (String × String × String) := [
        ("depth", "fn:210", "type or certificate check failed"),
        ("resume", "fn:210", "continuation is missing or hidden"),
        ("value", "fn:210", "type or certificate check failed"),
        ("received-dict", "fn:209", "call head cannot be resolved"),
        ("outer-cell", "fn:214", "type or certificate check failed")
      ]
      for (variant, key, expReason) in cases do
        let badC ← match variant with
          | "depth" => IO.ofExcept (setAt baseData.corpus (rest210 ++ ["expr", "opDicts", "dicts", "0", "clause", "depth"]) (toJson (1 : Nat)))
          | "resume" => IO.ofExcept (setAt baseData.corpus (rest210 ++ ["rest", "last", "expr", "resume", "index"]) (toJson (1 : Nat)))
          | "value" => IO.ofExcept (setAt baseData.corpus (rest210 ++ ["rest", "last", "expr", "resume", "inner", "local", "index"]) (toJson (2 : Nat)))
          | "outer-cell" =>
            let body := Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("builderOp", copiedOp.setObjVal! "index" (toJson (2 : Nat)))])])]
            IO.ofExcept (setAt baseData.corpus (p214 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner", "handleE", "clauses", "0", "body"]) body)
          | _ =>
            IO.ofExcept (setAt baseData.corpus (p209 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner", "methName", "dict", "local", "index"]) (toJson (1 : Nat)))
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch4" (some key)
        assertEqIO s!"batch4 shared {variant}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"batch4 shared {variant} ok" (← IO.ofExcept (getAt rep ["result", "ok"] >>= (·.getBool?))) false
        assertEqIO s!"batch4 shared {variant} reason" (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))) expReason)
    methods := methods.push (← runMethod roots tmp "test_constants_reject_builders" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let bBody ← IO.ofExcept (getAt baseData.corpus (p201 ++ ["surface", "body"]))
      let bInner ← IO.ofExcept (getAt baseData.corpus (p201 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner"]))
      let iteBody := Json.mkObj [("ite", Json.mkObj [
        ("cond", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("boolean", Json.mkObj [("value", toJson true)])])])]),
        ("yes", bBody), ("no", toJson "empty")
      ])]
      for body in [bInner, iteBody] do
        let cObj := Json.mkObj [("name", toJson "bad"), ("package", toJson "author"), ("ty", baseTy "String"), ("body", body), ("effectiveProofSteps", Json.null)]
        let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "constants"] (Json.arr #[cObj]))
        for tool in corpusTools do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-batch4"
          assertEqIO s!"batch4 const builder {tool}" tr.exitCode 2
          assertIn s!"batch4 const builder {tool}" "source match/binding in constant" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_expected_core_integer_is_bounded" fun rec => do
      let p304 ← defP baseData.corpus "fn:304"
      let valP := p304 ++ ["core", "body", "ret", "value", "const", "value", "integer", "value"]
      for val in [(-9223372036854775809 : Int), (9223372036854775808 : Int)] do
        let badC ← IO.ofExcept (setAt baseData.corpus valP (toJson val))
        for tool in corpusTools do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-batch4"
          assertEqIO s!"batch4 i64 {val} {tool}" tr.exitCode 2
          assertIn s!"batch4 i64 {val} {tool}" "integer outside i64" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_version_boundaries_and_pairs" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let vers : List Nat := if f == "corpus" then List.range' 8 9 else List.range' 2 6
          for v in vers do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-batch4"
            assertEqIO s!"batch4 ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"batch4 ver {tool}/{f}/v{v}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_new_corpus_rejects_all_legacy_reference_fields" fun rec => do
      for fld in ["refs", "newRef", "getRef", "setRef"] do
        let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "deep"] (Json.arr #[Json.mkObj [("unknown", Json.mkObj [(fld, Json.mkObj [])])]]))
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 legacy {fld}" tr.exitCode 2
        assertIn s!"batch4 legacy {fld}" s!"unsupported exchange field: {fld}" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_integer_readers_and_aliases" fun rec => do
      for val in [(-9223372036854775809 : Int), (9223372036854775808 : Int)] do
        let cObj := Json.mkObj [
          ("name", toJson "oversized"), ("package", toJson "author"), ("ty", baseTy "Integer64"),
          ("body", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson val)])])])]),
          ("effectiveProofSteps", Json.null)
        ]
        let badC ← IO.ofExcept (setAt batch2Data.corpus ["inputs", "0", "constants"] (Json.arr #[cObj]))
        let tr ← runEntryTool rec "desugarDiff" { batch2Data with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 alias oversized {val}" tr.exitCode 2
        assertIn s!"batch4 alias oversized {val}" "integer outside i64" tr.stderr
      let aliased : FiveFiles := {
        corpus := aliasInteger64 baseData.corpus
        builtins := aliasInteger64 baseData.builtins
        stdlib := aliasInteger64 baseData.stdlib
        coverage := aliasInteger64 baseData.coverage
        coverageProgram := aliasInteger64 baseData.coverageProgram
      }
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool aliased "independent-batch4"
        assertEqIO s!"batch4 alias {tool}" tr.exitCode 0
      for (f, tool) in [("coverage", "coverageDiff"), ("coverage-program", "coverageProgramDiff")] do
        for val in [(-9223372036854775809 : Int), (9223372036854775808 : Int)] do
          let data ← if f == "coverage" then do
            let c1 ← IO.ofExcept (getAt baseData.coverage ["cases", "1"])
            let c1' := c1.setObjVal! "pattern" (Json.mkObj [("kind", toJson "integer"), ("value", toJson val)])
            let cov' := ((baseData.coverage.setObjVal! "version" (toJson (versionOf "coverage"))).setObjVal! "cases" (Json.arr #[c1'])).setObjVal! "boundaryCases" (toJson (1 : Nat))
            pure { baseData with coverage := cov' }
          else do
            let cp1 ← IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "bindings", "0", "ty"] (baseTy "Integer64"))
            let cp2 ← IO.ofExcept (setAt cp1 ["inputs", "0", "bindings", "0", "pattern"] (Json.mkObj [("const", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson val)])])])]))
            pure { baseData with coverageProgram := cp2.setObjVal! "version" (toJson (versionOf "coverage-program")) }
          let tr ← runEntryTool rec tool data "independent-batch4"
          assertEqIO s!"batch4 sidecar i64 {f}/{val}" tr.exitCode 2
          assertIn s!"batch4 sidecar i64 {f}/{val}" "integer outside i64" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_block_preserves_capture_and_return_boundaries" fun rec => do
      let p201 ← defP baseData.corpus "fn:201"
      let copied ← IO.ofExcept (getAt baseData.corpus (p201 ++ ["surface", "body", "builderBind", "rest", "last", "expr", "returnE", "inner"]))
      let strTy := baseTy "String"
      let lam := Json.mkObj [("lam", Json.mkObj [
        ("names", Json.arr #[]), ("params", Json.arr #[]), ("ret", strTy), ("eff", Json.arr #[]),
        ("body", Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", strTy), ("inner", copied)])])])])
      ])]
      let blk := Json.mkObj [("block", Json.mkObj [("body", Json.mkObj [("last", Json.mkObj [("expr", lam)])])])]
      let rest1 := Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", strTy), ("inner", blk)])])])]
      let bad1 ← IO.ofExcept (setAt baseData.corpus (p201 ++ ["surface", "body", "builderBind", "rest"]) rest1)
      let tr1 ← runEntryTool rec "surfaceCheck" { baseData with corpus := bad1 } "independent-batch4" (some "fn:201")
      assertEqIO "batch4 block capture exit" tr1.exitCode 1
      let rep1 ← match tr1.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "batch4 block capture reason" (← IO.ofExcept (getAt rep1 ["result", "error", "reason"] >>= (·.getStr?))) "type or certificate check failed"
      let p301 ← defP baseData.corpus "fn:301"
      let retE := Json.mkObj [("returnE", Json.mkObj [("ret", strTy), ("inner", Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson "x")])])])])])]
      let blk2 := Json.mkObj [("block", Json.mkObj [("body", Json.mkObj [("last", Json.mkObj [("expr", retE)])])])]
      let lazy := Json.mkObj [("lazyE", Json.mkObj [("body", Json.mkObj [("last", Json.mkObj [("expr", blk2)])])])]
      let body301 := Json.mkObj [("last", Json.mkObj [("expr", Json.mkObj [("returnE", Json.mkObj [("ret", baseTy "Integer"), ("inner", lazy)])])])]
      let bad2 ← IO.ofExcept (setAt baseData.corpus (p301 ++ ["surface", "body"]) body301)
      let tr2 ← runEntryTool rec "surfaceCheck" { baseData with corpus := bad2 } "independent-batch4" (some "fn:301")
      assertEqIO "batch4 lazy block return exit" tr2.exitCode 1
      let rep2 ← match tr2.report with | some r => pure r | none => throw (IO.userError "missing report")
      assertEqIO "batch4 lazy block return reason" (← IO.ofExcept (getAt rep2 ["result", "error", "reason"] >>= (·.getStr?))) "return outside a function")
    methods := methods.push (← runMethod roots tmp "test_comparison_keeps_lets_order_and_local_references" fun rec => do
      for (key, mutKind) in [("fn:204", "ref"), ("fn:314", "order"), ("fn:306", "let")] do
        let p ← defP baseData.corpus key
        let bodyP := p ++ ["core", "body"]
        let badC ← match mutKind with
          | "ref" => IO.ofExcept (setAt baseData.corpus (bodyP ++ ["builderLet", "body", "letIn", "body", "builderOp", "ref", "bound", "index"]) (toJson (0 : Nat)))
          | "order" =>
            IO.ofExcept (updateAt baseData.corpus (bodyP ++ ["ret", "value", "lam", "body", "letIn", "body", "letIn", "body", "app", "args"]) fun a => do
              let xs ← a.getArr?
              return .arr xs.reverse)
          | _ =>
            let lamBodyP := bodyP ++ ["ret", "value", "lam", "body"]
            let origB ← IO.ofExcept (getAt baseData.corpus lamBodyP)
            let wrapped := Json.mkObj [("letIn", Json.mkObj [
              ("bound", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])])])]),
              ("body", origB)
            ])]
            IO.ofExcept (setAt baseData.corpus lamBodyP wrapped)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-batch4"
        assertEqIO s!"batch4 cmp {key}/{mutKind}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertJsonEq s!"batch4 cmp {key} defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
          (Json.mkObj [("matched", toJson (47 : Nat)), ("mismatched", toJson (1 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        let mms ← IO.ofExcept (reqArr rep "mismatches" "desugarDiff")
        assertEqIO "mm len" mms.size 1
        assertCond "expected != actual"
          (canonical (← IO.ofExcept (reqField mms[0]! "expected" "mm")) != canonical (← IO.ofExcept (reqField mms[0]! "actual" "mm"))))
    methods := methods.push (← runMethod roots tmp "test_log_effects_cannot_be_hidden" fun rec => do
      for key in ["fn:309", "fn:312", "fn:313"] do
        let p ← defP baseData.corpus key
        let badC ← IO.ofExcept (setAt baseData.corpus (p ++ ["surface", "header", "eff"]) (Json.arr #[]))
        let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-batch4" (some key)
        assertEqIO s!"batch4 log {key}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"batch4 log {key} reason" (← IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))) "type or certificate check failed")
    finishStageReport "batch4-independent" methods outPath?

/-! ### 6. `extensible-independent` -/

def runExtensibleIndependent (roots : RepoRoots) (outPath? : Option System.FilePath := none)
    (fixtureOverride? : Option System.FilePath := none)
    (fixtureRoot? : Option System.FilePath := none) : IO UInt32 := do
  let fRoot := fixtureRoot?.getD roots.formal
  let fixDir := fixtureOverride?.getD (fRoot / "tests" / "extensible-exchange")
  let baseData ← loadFiveFiles fixDir
  withStageTmp roots "extensible" fun tmp => do
    let mut methods : Array MethodVerdict := #[]
    methods := methods.push (← runMethod roots tmp "test_six_entries_share_author_external_and_record_views" fun rec => do
      for (tool, _) in sixTools do
        let tr ← runEntryTool rec tool baseData "independent-extensible"
        assertEqIO s!"ext {tool} exit" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError s!"{tool}: missing report")
        if tool == "desugarDiff" then
          assertJsonEq "desugarDiff" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (6 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))])
        else if tool == "surfaceCheck" then
          assertJsonEq "surfaceCheck" (← IO.ofExcept (reqField rep "result" tool)) (Json.mkObj [("ok", toJson true)])
        else if tool == "surfaceCheckAll" then
          assertJsonEq "surfaceCheckAll" (← IO.ofExcept (reqField rep "counts" tool))
            (Json.mkObj [("matched", toJson (6 : Nat)), ("mismatched", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
                         ("tailMatchNormalized", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))])
        else if tool.startsWith "coverage" then
          assertEqIO s!"{tool}.mismatched" (← IO.ofExcept (reqNat rep "mismatched" tool)) 0
          assertEqIO s!"{tool}.fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" tool)) 0
        else
          assertEqIO "builtinCheck.errors" (← IO.ofExcept (reqArr rep "errors" tool)).size 0)
    methods := methods.push (← runMethod roots tmp "test_old_versions_are_rejected" fun rec => do
      for (tool, files) in sixTools do
        for f in files do
          let lower := if f == "corpus" then 8 else 2
          let count := versionOf f - lower
          for v in List.range' lower count do
            let tr ← runEntryTool rec tool (baseData.setVersion f v) "independent-extensible"
            assertEqIO s!"ext old ver {tool}/{f}/v{v}" tr.exitCode 2
            assertIn s!"ext old ver {tool}/{f}/v{v}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_required_new_fields_are_not_defaulted" fun rec => do
      for (tool, _) in sixTools do
        for fld in ["coverageView", "extensible", "typeName", "isRecord", "package", "builtin"] do
          let data ←
            if tool == "desugarDiff" || tool.startsWith "surface" then
              let p := if fld == "coverageView" then ["inputs", "0", "definitions", "1", "scope", "inScope", "surface"] else ["inputs", "0", "dataTypes", "0"]
              pure { baseData with corpus := ← IO.ofExcept (delAt baseData.corpus p fld) }
            else if tool == "builtinCheck" then
              if fld == "coverageView" then
                pure { baseData with corpus := ← IO.ofExcept (delAt baseData.corpus ["inputs", "0", "definitions", "1", "scope", "inScope", "surface"] fld) }
              else
                pure { baseData with builtins := ← IO.ofExcept (delAt baseData.builtins ["inputs", "0", "dataDecls", "0"] fld) }
            else if tool == "coverageProgramDiff" then
              if fld == "coverageView" then
                pure { baseData with coverageProgram := ← IO.ofExcept (delAt baseData.coverageProgram ["inputs", "0", "matches", "1"] fld) }
              else
                pure { baseData with builtins := ← IO.ofExcept (delAt baseData.builtins ["inputs", "0", "dataDecls", "0"] fld) }
            else
              let p := if fld == "coverageView" then ["cases", "1"] else ["cases", "1", "decls", "0"]
              pure { baseData with coverage := ← IO.ofExcept (delAt baseData.coverage p fld) }
          let tr ← runEntryTool rec tool data "independent-extensible"
          assertEqIO s!"ext req {tool}/{fld}" tr.exitCode 2
          assertIn s!"ext req {tool}/{fld}" fld (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_invalid_views_are_rejected_instead_of_becoming_closed" fun rec => do
      for (tool, _) in sixTools do
        for (mode, reason) in [("unknown", "unknown coverage view type"), ("closed", "not extensible"), ("duplicate", "duplicate coverage view type")] do
          let viewVal : Json := match mode with
            | "unknown" => toJson #["Missing"]
            | "duplicate" => toJson #["Kind", "Kind"]
            | _ => toJson #["Kind"]
          let data ←
            if tool == "coverageDiff" then do
              let c1 ← IO.ofExcept (setAt baseData.coverage ["cases", "1", "coverageView"] viewVal)
              let c2 ← if mode == "closed" then IO.ofExcept (setAt c1 ["cases", "1", "decls", "0", "extensible"] (toJson false)) else pure c1
              pure { baseData with coverage := c2 }
            else if tool == "coverageProgramDiff" then do
              let cp1 ← IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "matches", "1", "coverageView"] viewVal)
              let b1 ← if mode == "closed" then IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls", "0", "extensible"] (toJson false)) else pure baseData.builtins
              pure { baseData with coverageProgram := cp1, builtins := b1 }
            else do
              let c1 ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "definitions", "1", "scope", "inScope", "surface", "coverageView"] viewVal)
              let c2 ← if mode == "closed" then IO.ofExcept (setAt c1 ["inputs", "0", "dataTypes", "0", "extensible"] (toJson false)) else pure c1
              let b1 ← if mode == "closed" then IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls", "0", "extensible"] (toJson false)) else pure baseData.builtins
              pure { baseData with corpus := c2, builtins := b1 }
          let tr ← runEntryTool rec tool data "independent-extensible"
          assertEqIO s!"ext invalid view {tool}/{mode}" tr.exitCode 2
          assertIn s!"ext invalid view {tool}/{mode}" reason (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_external_match_and_bind_use_their_own_view" fun rec => do
      let extView ← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "definitions", "1", "scope", "inScope", "surface", "coverageView"])
      for (idx, mode) in [(0, "author-to-external"), (1, "missing-fallback"), (2, "record-author-to-external"), (4, "bind"), (5, "method")] do
        let sP := ["inputs", "0", "definitions", toString idx, "scope", "inScope", "surface"]
        let badC ←
          if mode == "missing-fallback" || mode == "method" then
            IO.ofExcept (arrPop baseData.corpus (sP ++ ["body", "last", "expr", "matchE", "arms"]))
          else if mode == "bind" then
            let pat := Json.mkObj [("con", Json.mkObj [("name", toJson "Wrap"), ("args", Json.arr #[Json.mkObj [("con", Json.mkObj [("name", toJson "Only"), ("args", Json.arr #[])])]])])]
            IO.ofExcept (setAt baseData.corpus (sP ++ ["body", "bindPat", "pattern"]) pat)
          else do
            let c1 ← IO.ofExcept (setAt baseData.corpus (sP ++ ["coverageView"]) extView)
            IO.ofExcept (setAt c1 (sP ++ ["package"]) (toJson "external"))
        for tool in ["surfaceCheck", "surfaceCheckAll"] do
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-extensible"
          assertEqIO s!"ext view {mode} {tool}" tr.exitCode 1
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          let reason ← if tool == "surfaceCheck" then IO.ofExcept (getAt rep ["result", "error", "reason"] >>= (·.getStr?))
                       else IO.ofExcept (getAt rep ["mismatchExamples", "0", "error", "reason"] >>= (·.getStr?))
          assertEqIO s!"ext view {mode} {tool} reason" reason "type or certificate check failed"
        if mode != "bind" && mode != "method" then
          let tr ← runEntryTool rec "surfaceCheck" { baseData with corpus := badC } "independent-extensible" (some s!"fn:{idx}")
          assertEqIO s!"ext view {mode} selected" tr.exitCode 1)
    methods := methods.push (← runMethod roots tmp "test_future_display_preserves_type_and_record" fun rec => do
      for (d, witness) in [("Kind", "<future constructor of ErrorKind>"), ("Rec", "<future shape of ParseError>")] do
        let idx := if d == "Kind" then 1 else 2
        let cP := ["cases", toString idx]
        let c1 ← IO.ofExcept (arrPop baseData.coverage (cP ++ ["arms"]))
        let alt0 ← IO.ofExcept (getAt c1 (cP ++ ["arms", "0", "alts", "0"]))
        let c2 ← IO.ofExcept (setAt c1 (cP ++ ["expected"]) (Json.mkObj [("exhaustive", toJson false), ("uncovered", toJson witness), ("unreachable", Json.arr #[])]))
        let c3 ← IO.ofExcept (setAt c2 (cP ++ ["pattern"]) alt0)
        let c4 ← IO.ofExcept (setAt c3 (cP ++ ["irrefutable"]) (toJson false))
        let c5 ← IO.ofExcept (setAt c4 (cP ++ ["irrefutableWitness"]) (toJson witness))
        let tr ← runEntryTool rec "coverageDiff" { baseData with coverage := c5 } "independent-extensible"
        assertEqIO s!"ext future display {d}" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"ext future display {d} uncovered" (← IO.ofExcept (getAt rep ["boundaryResults", toString idx, "lean", "uncovered"] >>= (·.getStr?))) witness)
    methods := methods.push (← runMethod roots tmp "test_nested_future_values_keep_their_type_display" fun rec => do
      let only := Json.mkObj [("kind", toJson "con"), ("name", toJson "Only"), ("args", Json.arr #[])]
      let rawKind := Json.mkObj [("kind", toJson "data"), ("name", toJson "Kind"), ("args", Json.arr #[])]
      for (mode, witness) in [("constructor", "Wrap(<future constructor of ErrorKind>)"),
                              ("record", "ParseError(detail: <future constructor of ErrorKind>)"),
                              ("list", "[<future constructor of ErrorKind>, ..]")] do
        let cP := ["cases", "1"]
        let (c1, pats) ← match mode with
          | "constructor" =>
            let wrapDecl := Json.mkObj [
              ("builtin", toJson "ordinary"), ("package", toJson "author"), ("name", toJson "Wrap"), ("typeName", toJson "Wrap"),
              ("isRecord", toJson false), ("extensible", toJson false), ("ntys", toJson (0 : Nat)), ("fields", Json.null),
              ("ctors", Json.arr #[Json.mkObj [("name", toJson "Wrap"), ("constructorName", toJson "Wrap"), ("tag", toJson (0 : Nat)), ("args", Json.arr #[rawKind])]]),
              ("variances", Json.arr #[]), ("requirements", Json.arr #[]), ("publicBoundary", Json.arr #[])
            ]
            let a ← IO.ofExcept (arrPush baseData.coverage (cP ++ ["decls"]) wrapDecl)
            let b ← IO.ofExcept (setAt a (cP ++ ["ty"]) (Json.mkObj [("kind", toJson "data"), ("name", toJson "Wrap"), ("args", Json.arr #[])]))
            pure (b, #[Json.mkObj [("kind", toJson "con"), ("name", toJson "Wrap"), ("args", Json.arr #[only])]])
          | "record" =>
            let a ← IO.ofExcept (setAt baseData.coverage (cP ++ ["decls", "1", "ctors", "0", "args"]) (Json.arr #[rawKind]))
            let b ← IO.ofExcept (setAt a (cP ++ ["ty"]) (Json.mkObj [("kind", toJson "data"), ("name", toJson "Rec"), ("args", Json.arr #[])]))
            pure (b, #[Json.mkObj [("kind", toJson "con"), ("name", toJson "Rec"), ("args", Json.arr #[only])]])
          | _ =>
            let a ← IO.ofExcept (setAt baseData.coverage (cP ++ ["ty"]) (Json.mkObj [("kind", toJson "list"), ("args", Json.arr #[rawKind])]))
            let nilP := Json.mkObj [("kind", toJson "list"), ("before", Json.arr #[]), ("rest", toJson false), ("after", Json.arr #[])]
            let consP := Json.mkObj [("kind", toJson "list"), ("before", Json.arr #[only]), ("rest", toJson true), ("after", Json.arr #[])]
            pure (a, #[nilP, consP])
        let arms := pats.map fun p => Json.mkObj [("guarded", toJson false), ("alts", Json.arr #[p])]
        let c2 ← IO.ofExcept (setAt c1 (cP ++ ["arms"]) (Json.arr arms))
        let c3 ← IO.ofExcept (setAt c2 (cP ++ ["expected"]) (Json.mkObj [("exhaustive", toJson false), ("uncovered", toJson witness), ("unreachable", Json.arr #[])]))
        let tr ← runEntryTool rec "coverageDiff" { baseData with coverage := c3 } "independent-extensible"
        assertEqIO s!"ext nested future {mode}" tr.exitCode 0
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO s!"ext nested future {mode} uncovered" (← IO.ofExcept (getAt rep ["boundaryResults", "1", "lean", "uncovered"] >>= (·.getStr?))) witness)
    methods := methods.push (← runMethod roots tmp "test_metadata_disagreement_and_empty_new_table_are_rejected" fun rec => do
      for tool in ["builtinCheck", "surfaceCheck", "surfaceCheckAll"] do
        for mode in ["attribute", "record", "display", "empty", "missing"] do
          let badC ← match mode with
            | "attribute" =>
              let a ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes", "2", "extensible"] (toJson false))
              pure (dropViewNames ["Unused"] a)
            | "record" => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes", "2", "isRecord"] (toJson true))
            | "display" => IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes", "2", "typeName"] (toJson "ForgedError"))
            | "missing" =>
              let a ← IO.ofExcept (arrRemoveAt baseData.corpus ["inputs", "0", "dataTypes"] 0)
              pure (dropViewNames ["Kind"] a)
            | _ =>
              let a ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes"] (Json.arr #[]))
              pure (dropViewNames ["Kind", "Rec", "Unused"] a)
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-extensible"
          assertEqIO s!"ext meta {tool}/{mode}" tr.exitCode 2
          assertIn s!"ext meta {tool}/{mode}" "data type metadata mismatch" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_record_flag_must_agree_with_constructor_fields" fun rec => do
      let badCov ← IO.ofExcept (setAt baseData.coverage ["cases", "1", "decls", "1", "isRecord"] (toJson false))
      let tr ← runEntryTool rec "coverageDiff" { baseData with coverage := badCov } "independent-extensible"
      assertEqIO "ext isRecord cov" tr.exitCode 2
      assertIn "ext isRecord cov" "isRecord/fields mismatch" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_record_flags_in_both_documents_must_agree_with_constructor_fields" fun rec => do
      let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes", "1", "isRecord"] (toJson false))
      let badB ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls", "1", "isRecord"] (toJson false))
      for tool in ["desugarDiff", "builtinCheck", "surfaceCheck", "surfaceCheckAll", "coverageProgramDiff"] do
        let tr ← runEntryTool rec tool { baseData with corpus := badC, builtins := badB } "independent-extensible"
        assertEqIO s!"ext isRecord both {tool}" tr.exitCode 2
        assertIn s!"ext isRecord both {tool}" "data isRecord/fields mismatch" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_program_coverage_uses_view_for_match_and_binding" fun rec => do
      for mode in ["match", "binding"] do
        let badCP ← if mode == "match" then
          IO.ofExcept (arrPop baseData.coverageProgram ["inputs", "0", "matches", "1", "arms"])
        else
          IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "bindings", "0", "pattern"] (Json.mkObj [("con", Json.mkObj [("name", toJson "Only"), ("args", Json.arr #[])])]))
        let tr ← runEntryTool rec "coverageProgramDiff" { baseData with coverageProgram := badCP } "independent-extensible"
        assertEqIO s!"ext prog cov {mode}" tr.exitCode 1
        let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
        assertEqIO "matched" (← IO.ofExcept (reqNat rep "matched" "cp")) 3
        assertEqIO "mismatched" (← IO.ofExcept (reqNat rep "mismatched" "cp")) 1
        assertEqIO "outOfScope" (← IO.ofExcept (reqNat rep "outOfScope" "cp")) 0
        assertEqIO "fuelExhausted" (← IO.ofExcept (reqNat rep "fuelExhausted" "cp")) 0
        assertEqIO "uncovered" (← IO.ofExcept (getAt rep ["mismatches", "0", "outcome", "detail", "uncovered"] >>= (·.getStr?))) "<future constructor of ErrorKind>")
    methods := methods.push (← runMethod roots tmp "test_synthetic_superclass_unit_is_not_a_function_body" fun rec => do
      let h := Json.mkObj [
        ("tparams", Json.arr #[]), ("neffs", toJson (0 : Nat)), ("names", Json.arr #[]), ("params", Json.arr #[]),
        ("ret", baseTy "Unit"), ("eff", Json.arr #[]), ("tparamKinds", Json.arr #[]),
        ("effParams", Json.arr #[]), ("rangeParams", Json.arr #[]), ("proofSteps", Json.null)
      ]
      let cv ← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "coverageView"])
      let synth := Json.mkObj [
        ("name", toJson "I supers (impl:0)"),
        ("scope", Json.mkObj [("inScope", Json.mkObj [
          ("surface", Json.mkObj [
            ("header", h), ("body", toJson "empty"), ("dictParams", Json.arr #[]),
            ("implementation", toJson "I"), ("method", Json.null), ("supers", Json.arr #[]),
            ("effectiveProofSteps", Json.null), ("coverageView", cv), ("package", toJson "author")
          ]),
          ("core", Json.mkObj [
            ("header", h), ("body", Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", toJson "unit")])])])]),
            ("lambdaEffects", Json.arr #[]), ("supers", Json.arr #[])
          ])
        ])]),
        ("annotations", Json.mkObj [])
      ]
      let badC ← IO.ofExcept (arrPush baseData.corpus ["inputs", "0", "definitions"] synth)
      for tool in ["desugarDiff", "surfaceCheck", "surfaceCheckAll"] do
        let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-extensible"
        assertEqIO s!"ext synth super {tool}" tr.exitCode 0
        if tool == "desugarDiff" then
          let rep ← match tr.report with | some r => pure r | none => throw (IO.userError "missing report")
          assertJsonEq "ext synth super defs" (← IO.ofExcept (getAt rep ["golden", "definitions"]))
            (Json.mkObj [("matched", toJson (7 : Nat)), ("mismatched", toJson (0 : Nat)), ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]))
    methods := methods.push (← runMethod roots tmp "test_body_and_constant_packages_are_required" fun rec => do
      for tool in corpusTools do
        for kind in ["function", "constant"] do
          let badC ← if kind == "function" then
            IO.ofExcept (delAt baseData.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface"] "package")
          else
            IO.ofExcept (setAt baseData.corpus ["inputs", "0", "constants"] (Json.arr #[Json.mkObj [
              ("name", toJson "unused"), ("ty", baseTy "Unit"), ("body", toJson "unit"), ("effectiveProofSteps", Json.null)
            ]]))
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-extensible"
          assertEqIO s!"ext pkg req {tool}/{kind}" tr.exitCode 2
          assertIn s!"ext pkg req {tool}/{kind}" "package" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_package_rule_rejects_missing_or_spurious_view_types" fun rec => do
      for (tool, _) in sixTools do
        for mode in ["missing", "author"] do
          let data ←
            if tool == "coverageDiff" then
              let c ← if mode == "missing" then
                pure (dropViewNames ["Kind"] baseData.coverage)
              else IO.ofExcept (setAt baseData.coverage ["cases", "1", "package"] (toJson "author"))
              -- Note: for mode="missing", only cases[1] should lose Kind
              let cFixed ← if mode == "missing" then
                IO.ofExcept (updateAt baseData.coverage ["cases", "1", "coverageView"] fun v => pure (dropViewNames ["Kind"] (Json.mkObj [("coverageView", v)])) >>= (reqField · "coverageView" "v"))
              else pure c
              pure { baseData with coverage := cFixed }
            else if tool == "coverageProgramDiff" then
              let cp ← if mode == "missing" then
                IO.ofExcept (updateAt baseData.coverageProgram ["inputs", "0", "matches", "1", "coverageView"] fun v => pure (dropViewNames ["Kind"] (Json.mkObj [("coverageView", v)])) >>= (reqField · "coverageView" "v"))
              else IO.ofExcept (setAt baseData.coverageProgram ["inputs", "0", "matches", "1", "package"] (toJson "author"))
              pure { baseData with coverageProgram := cp }
            else
              let p := ["inputs", "0", "definitions", "1", "scope", "inScope", "surface"]
              let c ← if mode == "missing" then
                IO.ofExcept (updateAt baseData.corpus (p ++ ["coverageView"]) fun v => pure (dropViewNames ["Kind"] (Json.mkObj [("coverageView", v)])) >>= (reqField · "coverageView" "v"))
              else IO.ofExcept (setAt baseData.corpus (p ++ ["package"]) (toJson "author"))
              pure { baseData with corpus := c }
          let tr ← runEntryTool rec tool data "independent-extensible"
          assertEqIO s!"ext pkg rule {tool}/{mode}" tr.exitCode 2
          assertIn s!"ext pkg rule {tool}/{mode}" "coverage view/package mismatch" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_result_and_option_cannot_be_opened" fun rec => do
      for (tool, _) in sixTools do
        for bKind in ["result", "option"] do
          let data ← if tool == "coverageDiff" then do
            let cs ← IO.ofExcept (reqArr baseData.coverage "cases" "cov")
            let cs' ← IO.ofExcept (cs.mapM fun c => setAt c ["decls", "0", "builtin"] (toJson bKind))
            pure { baseData with coverage := baseData.coverage.setObjVal! "cases" (Json.arr cs') }
          else do
            let c1 ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes", "0", "builtin"] (toJson bKind))
            let b1 ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls", "0", "builtin"] (toJson bKind))
            pure { baseData with corpus := c1, builtins := b1 }
          let tr ← runEntryTool rec tool data "independent-extensible"
          assertEqIO s!"ext result/opt closed {tool}/{bKind}" tr.exitCode 2
          assertIn s!"ext result/opt closed {tool}/{bKind}" "Result/Option must be closed" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_desugar_rejects_missing_data_metadata_in_both_documents" fun rec => do
      let c1 ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "dataTypes"] (Json.arr #[]))
      let c2 := dropViewNames ["Kind", "Rec", "Unused"] c1
      let b1 ← IO.ofExcept (setAt baseData.builtins ["inputs", "0", "dataDecls"] (Json.arr #[]))
      let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := c2, builtins := b1 } "independent-extensible"
      assertEqIO "ext missing both meta" tr.exitCode 2
      assertIn "ext missing both meta" "missing data type metadata: Kind" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_duplicate_function_and_method_views_are_rejected" fun rec => do
      for idx in [0, 5] do
        let d0 ← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "definitions", toString idx])
        let donorIdx := if idx == 0 then 1 else 0
        let donorCv ← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "definitions", toString donorIdx, "scope", "inScope", "surface", "coverageView"])
        let d1 ← IO.ofExcept (setAt d0 ["scope", "inScope", "surface", "package"] (toJson (if idx == 0 then "external" else "author")))
        let d2 ← IO.ofExcept (setAt d1 ["scope", "inScope", "surface", "coverageView"] donorCv)
        let badC ← IO.ofExcept (arrPush baseData.corpus ["inputs", "0", "definitions"] d2)
        let tr ← runEntryTool rec "desugarDiff" { baseData with corpus := badC } "independent-extensible"
        assertEqIO s!"ext dup view {idx}" tr.exitCode 2
        let reason := if idx == 0 then "duplicate input declaration key" else "duplicate body coverage view"
        assertIn s!"ext dup view {idx}" reason (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_old_sidecars_are_rejected" fun rec => do
      for tool in ["builtinCheck", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"] do
        let files := ((sixTools.find? (·.1 == tool)).map Prod.snd |>.getD []).drop 1
        for key in files do
          let tr ← runEntryTool rec tool (baseData.setVersion key 7) "independent-extensible"
          assertEqIO s!"ext old sidecar {tool}/{key}" tr.exitCode 2
          assertIn s!"ext old sidecar {tool}/{key}" "version" tr.stderr)
    methods := methods.push (← runMethod roots tmp "test_builtin_identity_is_unique_and_standard" fun rec => do
      let patchRow (row : Json) (pkg : String) : Json :=
        ((row.setObjVal! "builtin" (toJson "option")).setObjVal! "extensible" (toJson false)).setObjVal! "package" (toJson pkg)
      for (tool, _) in sixTools do
        for mode in ["duplicate", "package"] do
          let idxs : List Nat := if mode == "duplicate" then [0, 1] else [0]
          let drops : List String := if mode == "duplicate" then ["Kind", "Rec"] else ["Kind"]
          let data ← if tool == "coverageDiff" then do
            let mut cov := baseData.coverage
            for n in idxs do
              let pkg := if mode == "package" && n == 0 then "author" else "stdlib"
              cov ← IO.ofExcept (updateAt cov ["cases", "0", "decls", toString n] fun r => pure (patchRow r pkg))
            pure { baseData with coverage := dropViewNames drops cov }
          else do
            let mut c := baseData.corpus
            let mut b := baseData.builtins
            for n in idxs do
              let pkg := if mode == "package" && n == 0 then "author" else "stdlib"
              c ← IO.ofExcept (updateAt c ["inputs", "0", "dataTypes", toString n] fun r => pure (patchRow r pkg))
              b ← IO.ofExcept (updateAt b ["inputs", "0", "dataDecls", toString n] fun r => pure (patchRow r pkg))
            pure { baseData with
              corpus := dropViewNames drops c
              builtins := dropViewNames drops b
              stdlib := dropViewNames drops baseData.stdlib
              coverage := dropViewNames drops baseData.coverage
              coverageProgram := dropViewNames drops baseData.coverageProgram }
          let tr ← runEntryTool rec tool data "independent-extensible"
          assertEqIO s!"ext builtin id {tool}/{mode}" tr.exitCode 2
          let reason :=
            if tool == "coverageProgramDiff" && mode == "duplicate" then "input data overlaps the standard table: Kind"
            else if mode == "duplicate" then "duplicate builtin data type"
            else "builtin data type must belong to stdlib"
          assertIn s!"ext builtin id {tool}/{mode}" reason (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_builtin_constructor_shape_is_checked" fun rec => do
      for tool in ["builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"] do
        let raw := tool == "coverageDiff"
        for bKind in ["result", "option"] do
          for mode in ["name", "args", "params", "record", "count", "missing-name"] do
            let names := if bKind == "result" then ["Ok", "Error"] else ["Some", "None"]
            let params : List (List Nat) := if bKind == "result" then [[0], [1]] else [[0], []]
            let mkCtor (n : Nat) (nm : String) (ps : List Nat) : Json :=
              let args := ps.toArray.map fun i =>
                if raw then Json.mkObj [("kind", toJson "param"), ("index", toJson i)]
                else Json.mkObj [("tvar", Json.mkObj [("index", toJson i)])]
              let base := [("name", toJson s!"Builtin{n}"), ("constructorName", toJson nm), ("args", Json.arr args)]
              Json.mkObj (if raw then base ++ [("tag", toJson n)] else base ++ [("fields", Json.null)])
            let mut ctors : Array Json := #[]
            for ((nm, ps), n) in (names.zip params).zipIdx do
              ctors := ctors.push (mkCtor n nm ps)
            let mut ntys : Nat := if bKind == "result" then 2 else 1
            let mut isRec := false
            if mode == "name" then ctors := ctors.set! 0 (ctors[0]!.setObjVal! "constructorName" (toJson "Wrong"))
            else if mode == "args" then ctors := ctors.set! 0 (ctors[0]!.setObjVal! "args" (Json.arr #[]))
            else if mode == "params" then ntys := ntys + 1
            else if mode == "record" then isRec := true
            else if mode == "count" then ctors := ctors.pop
            else ctors := ctors.set! 0 (← IO.ofExcept (delAt ctors[0]! [] "constructorName"))
            let variances := (List.replicate (if bKind == "result" then 2 else 1) (toJson "invariant")).toArray
            let mut decl := Json.mkObj [
              ("name", toJson "Builtin"), ("typeName", toJson "UnrelatedDisplay"), ("package", toJson "stdlib"),
              ("builtin", toJson bKind), ("isRecord", toJson isRec), ("extensible", toJson false),
              ("ntys", toJson ntys), ("ctors", Json.arr ctors), ("variances", Json.arr variances),
              ("requirements", Json.arr #[]), ("publicBoundary", Json.arr #[])
            ]
            if raw then decl := decl.setObjVal! "fields" Json.null
            let data ← if raw then
              pure { baseData with coverage := ← IO.ofExcept (arrPush baseData.coverage ["cases", "0", "decls"] decl) }
            else do
              let ctorPairs := ctors.map fun c =>
                let cn := (c.getObjValAs? String "name").toOption.getD ""
                let cnm := (c.getObjValAs? String "constructorName").toOption.getD ""
                Json.arr #[toJson cn, toJson cnm]
              let corpusDecl := Json.mkObj [
                ("name", toJson "Builtin"), ("typeName", toJson "UnrelatedDisplay"), ("package", toJson "stdlib"),
                ("builtin", toJson bKind), ("isRecord", toJson isRec), ("extensible", toJson false),
                ("constructors", Json.arr ctorPairs)
              ]
              let b1 ← IO.ofExcept (arrPush baseData.builtins ["inputs", "0", "dataDecls"] decl)
              let c1 ← IO.ofExcept (arrPush baseData.corpus ["inputs", "0", "dataTypes"] corpusDecl)
              pure { baseData with corpus := c1, builtins := b1 }
            let tr ← runEntryTool rec tool data "independent-extensible"
            assertEqIO s!"ext ctor shape {tool}/{bKind}/{mode}" tr.exitCode 2
            let reason :=
              if raw then (if mode == "missing-name" then "constructorName" else "invalid builtin constructor shape")
              else (if mode == "missing-name" then "unexpected input data declaration fields" else "input data overlaps the standard table: Builtin")
            assertIn s!"ext ctor shape {tool}/{bKind}/{mode}" reason (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_constants_cannot_hide_source_matches_or_bindings" fun rec => do
      let matchExpr ← IO.ofExcept (getAt baseData.corpus ["inputs", "0", "definitions", "0", "scope", "inScope", "surface", "body", "last", "expr"])
      let bindExpr := Json.mkObj [("lam", Json.mkObj [
        ("names", Json.arr #[]), ("params", Json.arr #[]), ("ret", baseTy "Unit"), ("eff", Json.arr #[]),
        ("body", Json.mkObj [("lastPat", Json.mkObj [
          ("shadow", toJson false), ("pattern", toJson "wild"), ("ty", baseTy "Unit"), ("expr", toJson "unit")
        ])])
      ])]
      for tool in corpusTools do
        for (mode, body) in [("match", matchExpr), ("binding", bindExpr)] do
          let cObj := Json.mkObj [
            ("name", toJson "unused"), ("package", toJson "author"), ("ty", baseTy "Unit"),
            ("body", Json.mkObj [("paren", Json.mkObj [("inner", body)])]),
            ("effectiveProofSteps", Json.null)
          ]
          let badC ← IO.ofExcept (setAt baseData.corpus ["inputs", "0", "constants"] (Json.arr #[cObj]))
          let tr ← runEntryTool rec tool { baseData with corpus := badC } "independent-extensible"
          assertEqIO s!"ext const hide {tool}/{mode}" tr.exitCode 2
          assertIn s!"ext const hide {tool}/{mode}" "source match/binding in constant" (tr.stderr ++ (tr.report.map Json.compress |>.getD "null")))
    methods := methods.push (← runMethod roots tmp "test_version_pairs_must_agree" fun rec => do
      for tool in ["builtinCheck", "coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"] do
        let files := ((sixTools.find? (·.1 == tool)).map Prod.snd |>.getD []).drop 1
        for key in files do
          let tr ← runEntryTool rec tool (baseData.setVersion key 9) "independent-extensible"
          assertEqIO s!"ext ver pair {tool}/{key}" tr.exitCode 2
          assertIn s!"ext ver pair {tool}/{key}" "version" tr.stderr)
    finishStageReport "extensible-independent" methods outPath?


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
    (batch4-independent, extensible-independent). -/
def cliMain (args : List String) : IO UInt32 := do
  let (roots, o, fix, fRoot, st) ← cliIndependentCommon args
  match st with
  | "batch4-independent" => runBatch4Independent roots o fix fRoot
  | "extensible-independent" => runExtensibleIndependent roots o fix fRoot
  | other => throw (IO.userError s!"unknown independent stage for group B: {other}")

end FormalSuite.Tests.IndependentGroupB
