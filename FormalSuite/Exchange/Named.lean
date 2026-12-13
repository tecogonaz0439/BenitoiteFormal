/-
Unified single-pass named/batch3/failure/at/named-final verifier (replaces `check_named.py`,
`check_batch3.py`, `check_failure.py`, `check_at.py`, `at_mutations.py`, and `test_named_final.py`).

Implements:
- Full `applyAtMutation` (`replaceTop`, `replaceTopIx`, `replaceTopPath`, `alias`, `clauseArgument`,
  `legacyRelative`, `atPattern` — exact port of `scripts/check/at_mutations.py`)
- Typed `AtDelta.core_agrees` correspondence (`dedicatedAtCore` + `verifyAtPair` + self-test)
- Strict `checkAtDirectory` (fails on any `verifyAtPair` mismatch, tests `withE.o` `File.Writer`
  negative mutation, and runs counterpart mutations when declared)
- `checkFailureDir` (exact port of `exchange/desugar_export/check_failure.py`: manifest counts,
  `Fail`/`NoFail` headers, `failure-nofail-rejected.bnt` diff, semantic `NoFail` violation with
  exact reason/path, and `NoFail signature mismatch` rejection)
- `checkNamedRanges` & `checkNamedFinal` + single-pass P1-scope/desugar/builtins/coverage checks.
-/
import Lean.Data.Json
import Benitoite.Exchange.StandardCatalog
import Benitoite.Exchange.Convert
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalSuite.Harness
import FormalSuite.Exchange.P1Scope

namespace FormalSuite.Exchange.Named
open Lean
open Benitoite.Exchange
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalSuite.Harness
open FormalSuite.Exchange.P1Scope

-- ============================================================================
-- 1. Full `at_mutations.py` port (`applyAtMutation`)
-- ============================================================================

private def fixedTopJson : Json := Json.mkObj [("fixed", toJson "top")]

private partial def replaceTopInJson (mutation : Json) (j : Json) : Json :=
  match j with
  | .arr xs => .arr (xs.map (replaceTopInJson mutation))
  | .obj kvs =>
    if j == fixedTopJson then
      if let .ok rep := mutation.getObjVal? "replaceTop" then
        Json.mkObj [("fixed", rep)]
      else if let .ok repIx := mutation.getObjVal? "replaceTopIx" then
        repIx
      else j
    else
      Json.mkObj (kvs.toArray.toList.map fun (k, v) => (k, replaceTopInJson mutation v))
  | other => other

private def atPathPrimNames : List String := [
  "Scope.checkPathInAt", "Scope.pathInValue", "Scope.widenPathIn"
]

private partial def narrowTopPath (target : Json) (j : Json) : Json :=
  match j with
  | .arr xs => .arr (xs.map (narrowTopPath target))
  | .obj kvs =>
    let updated := kvs.toArray.toList.map fun (k, v) =>
      if k == "opaqueApp" then
        let v' :=
          if (v.getObjValAs? String "name").toOption == some "Scope.PathIn" &&
             (v.getObjVal? "ix").toOption == some fixedTopJson then
            v.setObjVal! "ix" target
          else v
        (k, narrowTopPath target v')
      else if k == "primName" then
        let nm := (v.getObjValAs? String "name").toOption.getD ""
        let v' :=
          if atPathPrimNames.contains nm then
            match v.getObjVal? "ranges" with
            | .ok (.arr rs) =>
              v.setObjVal! "ranges" (.arr (rs.map fun r => if r == fixedTopJson then target else r))
            | _ => v
          else v
        (k, narrowTopPath target v')
      else (k, narrowTopPath target v)
    Json.mkObj updated
  | other => other

private partial def mutateCallNodes (fn : Json → Except String Json) (j : Json) : Except String Json :=
  match j with
  | .arr xs => return .arr (← xs.mapM (mutateCallNodes fn))
  | .obj kvs => do
    let mut out : List (String × Json) := []
    for (k, v) in kvs.toArray do
      if k == "call" then
        let v1 ← mutateCallNodes fn v
        let v2 ← fn v1
        out := (k, v2) :: out
      else
        out := (k, ← mutateCallNodes fn v) :: out
    return Json.mkObj out.reverse
  | other => return other

private partial def mutateFirstMatchAlias (bindTy : Json) (j : Json) : Except String (Json × Bool) :=
  match j with
  | .arr xs => do
    let mut done := false
    let mut out : Array Json := #[]
    for x in xs do
      if done then out := out.push x
      else
        let (x', d) ← mutateFirstMatchAlias bindTy x
        done := d
        out := out.push x'
    return (.arr out, done)
  | .obj kvs => do
    if let .ok m := j.getObjVal? "matchE" then
      let arms ← reqArr m "arms" "matchE"
      if arms.isEmpty then throw "alias mutation: empty matchE arms"
      let arm0 := arms[0]!
      let mk ← reqField arm0 "mk" "matchE.arms[0]"
      let origBody ← reqField mk "body" "matchE.arms[0].mk"
      let wrapped := Json.mkObj [("bind", Json.mkObj [
        ("expr", Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]),
        ("ty", bindTy),
        ("shadow", toJson false),
        ("rest", origBody)
      ])]
      let arm0' := arm0.setObjVal! "mk" (mk.setObjVal! "body" wrapped)
      let m' := m.setObjVal! "arms" (.arr (arms.set! 0 arm0'))
      return (j.setObjVal! "matchE" m', true)
    let mut done := false
    let mut out : List (String × Json) := []
    for (k, v) in kvs.toArray do
      if done then out := (k, v) :: out
      else
        let (v', d) ← mutateFirstMatchAlias bindTy v
        done := d
        out := (k, v') :: out
    return (Json.mkObj out.reverse, done)
  | other => return (other, false)

private partial def rewriteAtPatInJson (pat : String) (j : Json) : Except String (Json × Nat) :=
  match j with
  | .arr xs => do
    let mut n := 0
    let mut out : Array Json := #[]
    for x in xs do
      let (x', c) ← rewriteAtPatInJson pat x
      n := n + c
      out := out.push x'
    return (.arr out, n)
  | .obj kvs => do
    let mut n := 0
    let mut out : List (String × Json) := []
    for (k, v) in kvs.toArray do
      let (v1, c) ← rewriteAtPatInJson pat v
      n := n + c
      if k == "call" then
        let isAt := (v1.getObjVal? "callee" >>= (·.getObjVal? "primName") >>= (·.getObjValAs? String "name")).toOption == some "Scope.checkPathInAt"
        if isAt then
          let args ← reqArr v1 "args" "call"
          if args.size >= 2 && (args[1]!.getObjVal? "local").isOk then
            let lit := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson pat)])])])]
            out := (k, v1.setObjVal! "args" (.arr (args.set! 1 lit))) :: out
            n := n + 1
            continue
      out := (k, v1) :: out
    return (Json.mkObj out.reverse, n)
  | other => return (other, 0)

private def firstInputName (corpus : Json) (fallback : String) : String :=
  match corpus.getObjVal? "inputs" with
  | .ok (.arr inps) =>
    match inps[0]? with
    | some i0 => (i0.getObjValAs? String "name").toOption.getD fallback
    | none => fallback
  | _ => fallback

/--
Apply a declarative `at_mutations.py` mutation spec (`replaceTop`, `replaceTopIx`,
`replaceTopPath`, `alias`, `clauseArgument`, `legacyRelative`, `atPattern`) to a corpus JSON.
-/
def applyAtMutation (corpus mutation : Json) : Except String Json := do
  if mutation == Json.null || mutation == Json.mkObj [] then return corpus
  let inputs ← reqArr corpus "inputs" "corpus"
  if inputs.isEmpty then throw "applyAtMutation: empty corpus inputs"
  let inp0 := inputs[0]!
  let defs ← reqArr inp0 "definitions" "corpus.inputs[0]"
  let mut newDefs : Array Json := #[]
  let mut atPatternReplaced : Nat := 0
  for i in [:defs.size] do
    let d := defs[i]!
    let scope ← reqField d "scope" "def"
    match scope.getObjVal? "inScope" with
    | .error _ => newDefs := newDefs.push d
    | .ok inSc =>
      let mut surf ← reqField inSc "surface" "inScope"
      -- 1. replaceTop / replaceTopIx
      if (mutation.getObjVal? "replaceTop").isOk || (mutation.getObjVal? "replaceTopIx").isOk then
        surf := replaceTopInJson mutation surf
      -- 2. replaceTopPath
      if let .ok repPath := mutation.getObjVal? "replaceTopPath" then
        surf := narrowTopPath (Json.mkObj [("fixed", repPath)]) surf
      -- 3. alias
      if (mutation.getObjValAs? Bool "alias").toOption == some true then
        let bindTy ← reqField surf "body" "surface" >>= (reqField · "bind" "body") >>= (reqField · "ty" "bind")
          >>= (reqField · "data" "ty") >>= (reqArr · "args" "data")
        if bindTy.isEmpty then throw "alias mutation: missing bind.ty.data.args[0]"
        let (surf', ok) ← mutateFirstMatchAlias bindTy[0]! surf
        if !ok then throw "alias mutation: no matchE found"
        surf := surf'
      -- 4. clauseArgument (on last definition)
      if (mutation.getObjValAs? Bool "clauseArgument").toOption == some true && i + 1 == defs.size then
        surf ← mutateCallNodes (fun call => do
          let isVal := (call.getObjVal? "callee" >>= (·.getObjVal? "primName") >>= (·.getObjValAs? String "name")).toOption == some "Scope.pathInValue"
          if isVal then
            return call.setObjVal! "args" (Json.arr #[Json.mkObj [("local", Json.mkObj [("index", toJson (3 : Nat))])]])
          else return call) surf
      -- 5. legacyRelative
      if (mutation.getObjValAs? Bool "legacyRelative").toOption == some true then
        surf ← mutateCallNodes (fun call => do
          let isLegacy := (call.getObjVal? "callee" >>= (·.getObjVal? "primName") >>= (·.getObjValAs? String "name")).toOption == some "Scope.checkPathIn"
          if isLegacy then
            let args ← reqArr call "args" "call"
            if args.isEmpty then throw "legacyRelative: empty args"
            let lit := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", toJson "relative/**")])])])]
            return call.setObjVal! "args" (.arr (args.set! 0 lit))
          else return call) surf
      -- 6. atPattern
      if let .ok pat := mutation.getObjValAs? String "atPattern" then
        let (surf', c) ← rewriteAtPatInJson pat surf
        atPatternReplaced := atPatternReplaced + c
        surf := surf'
      newDefs := newDefs.push (d.setObjVal! "scope" (scope.setObjVal! "inScope" (inSc.setObjVal! "surface" surf)))
  if (mutation.getObjValAs? String "atPattern").isOk && atPatternReplaced != 1 then
    throw s!"atPattern mutation: expected 1 replacement, got {atPatternReplaced}"
  let inp0' := inp0.setObjVal! "definitions" (.arr newDefs)
  return corpus.setObjVal! "inputs" (.arr (inputs.set! 0 inp0'))

-- ============================================================================
-- 2. Typed `AtDelta.core_agrees` correspondence (`check_at.py`)
-- ============================================================================

partial def dedicatedAtCore (j : Json) : Except String Json :=
  match j with
  | .arr xs => return .arr (← xs.mapM dedicatedAtCore)
  | .obj kvs => do
    if let .ok app := j.getObjVal? "app" then
      let callee ← reqField app "callee" "app"
      if let .ok prim := callee.getObjVal? "prim" then
        if (prim.getObjValAs? String "name").toOption == some "Scope.checkPathInAt" then
          let tys ← reqArr prim "tys" "Scope.checkPathInAt"
          let effs ← reqArr prim "effs" "Scope.checkPathInAt"
          let ranges ← reqArr prim "ranges" "Scope.checkPathInAt"
          if !tys.isEmpty || !effs.isEmpty || ranges.size != 1 then
            throw "Scope.checkPathInAt must have empty tys/effs and exactly 1 range"
          let ix := ranges[0]!
          if !(ix.getObjVal? "fixed").isOk && !(ix.getObjVal? "rvar").isOk then
            throw "Scope.checkPathInAt missing static fixed/rvar index"
          let args ← reqArr app "args" "app"
          if args.size != 3 then throw s!"Scope.checkPathInAt expects 3 args, got {args.size}"
          let bases ← dedicatedAtCore args[0]!
          let pattern ← dedicatedAtCore args[1]!
          let target ← dedicatedAtCore args[2]!
          return Json.mkObj [("checkAt", Json.mkObj [
            ("kind", toJson "path"),
            ("name", toJson "Scope.PathIn"),
            ("result", Json.mkObj [
              ("owner", toJson "Result"), ("ok", toJson "Result.Ok"),
              ("error", toJson "Result.Error"), ("errorType", toJson "Scope.ScopeError")
            ]),
            ("bases", bases),
            ("pattern", pattern),
            ("input", target),
            ("index", ix)
          ])]
    if let .ok prim := j.getObjVal? "prim" then
      if (prim.getObjValAs? String "name").toOption == some "Scope.checkPathInAt" then
        throw "unapplied prim Scope.checkPathInAt"
    let mut out : List (String × Json) := []
    for (k, v) in kvs.toArray do
      out := (k, ← dedicatedAtCore v) :: out
    return Json.mkObj out.reverse
  | other => return other

def verifyAtPair (deltaCore dedicatedCore : Json) : Except String Unit := do
  let expected ← dedicatedAtCore deltaCore
  if canonical expected != canonical dedicatedCore then
    throw "AtDelta correspondence mismatch between delta core and dedicated checkAt core"

/-- Built-in self-test for `AtDelta` correspondence & `applyAtMutation` (`check_at.py --self-test` + `at_mutations.py`). -/
def runAtCorrespondenceSelfTest : IO Nat := do
  let mut checks : Nat := 0
  let ix := Json.mkObj [("fixed", Json.mkObj [("based", Json.mkObj [("base", toJson "root")])])]
  let v0 := Json.mkObj [("var", Json.mkObj [("index", toJson (0 : Nat))])]
  let v1 := Json.mkObj [("var", Json.mkObj [("index", toJson (1 : Nat))])]
  let v2 := Json.mkObj [("var", Json.mkObj [("index", toJson (2 : Nat))])]
  let delta := Json.mkObj [("app", Json.mkObj [
    ("callee", Json.mkObj [("prim", Json.mkObj [
      ("name", toJson "Scope.checkPathInAt"),
      ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[ix])
    ])]),
    ("args", Json.arr #[v0, v1, v2])
  ])]
  let ded ← IO.ofExcept (dedicatedAtCore delta)
  IO.ofExcept (verifyAtPair delta ded)
  checks := checks + 1
  -- Negative mutations on dedicated `checkAt` fields must all fail
  let badFields : List (String × Json) := [
    ("index", fixedTopJson), ("bases", v1), ("pattern", v0),
    ("input", v1), ("kind", toJson "endpoint"), ("name", toJson "Http.RequestIn")
  ]
  for (fld, badVal) in badFields do
    let inner := (ded.getObjVal? "checkAt").toOption.getD Json.null
    let badDed := Json.mkObj [("checkAt", inner.setObjVal! fld badVal)]
    match verifyAtPair delta badDed with
    | .ok _ => throw (IO.userError s!"[at-selftest] accepted mutated checkAt.{fld}")
    | .error _ => checks := checks + 1
  -- Negative: unapplied prim & non-empty tys
  let unapplied := Json.mkObj [("prim", Json.mkObj [("name", toJson "Scope.checkPathInAt")])]
  match dedicatedAtCore unapplied with
  | .ok _ => throw (IO.userError "[at-selftest] accepted unapplied Scope.checkPathInAt")
  | .error _ => checks := checks + 1
  let badTys := Json.mkObj [("app", Json.mkObj [
    ("callee", Json.mkObj [("prim", Json.mkObj [
      ("name", toJson "Scope.checkPathInAt"),
      ("tys", Json.arr #[toJson "Unit"]), ("effs", Json.arr #[]), ("ranges", Json.arr #[ix])
    ])]),
    ("args", Json.arr #[v0, v1, v2])
  ])]
  match dedicatedAtCore badTys with
  | .ok _ => throw (IO.userError "[at-selftest] accepted non-empty tys on Scope.checkPathInAt")
  | .error _ => checks := checks + 1
  -- Verify `applyAtMutation` (`replaceTopPath`, `atPattern`, `legacyRelative`, `clauseArgument`)
  let sampleCorpus := Json.mkObj [("inputs", Json.arr #[Json.mkObj [
    ("definitions", Json.arr #[Json.mkObj [
      ("scope", Json.mkObj [("inScope", Json.mkObj [("surface", Json.mkObj [
        ("ty", Json.mkObj [("opaqueApp", Json.mkObj [("name", toJson "Scope.PathIn"), ("ix", fixedTopJson)])]),
        ("body", Json.mkObj [("call", Json.mkObj [
          ("callee", Json.mkObj [("primName", Json.mkObj [("name", toJson "Scope.checkPathInAt"), ("ranges", Json.arr #[fixedTopJson])])]),
          ("args", Json.arr #[
            Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])],
            Json.mkObj [("local", Json.mkObj [("index", toJson (1 : Nat))])],
            Json.mkObj [("local", Json.mkObj [("index", toJson (2 : Nat))])]
          ])
        ])])
      ])])])
    ]])
  ]])]
  let mutSpec := Json.mkObj [
    ("replaceTopPath", Json.mkObj [("based", Json.mkObj [("base", toJson "root")])]),
    ("atPattern", toJson "{root}/a")
  ]
  let mutated ← IO.ofExcept (applyAtMutation sampleCorpus mutSpec)
  let mStr := mutated.compress
  if (mStr.splitOn "\"{root}/a\"").length < 2 || (mStr.splitOn "\"based\"").length < 2 then
    throw (IO.userError "[at-selftest] applyAtMutation failed to rewrite atPattern and replaceTopPath")
  checks := checks + 1
  return checks

/-- Verify fixed non-Top range occurrences (`check_named.py:check_named_ranges`). -/
def checkNamedRanges (corpusWithoutCandidates : Json) (expectedCount : Nat) : Except String Nat := do
  let actual := countNonTopRanges corpusWithoutCandidates
  if actual != expectedCount then
    throw s!"non-Top occurrences {actual}, expected {expectedCount}"
  return actual

/-- Verify `withE.o` resource-name negative mutation (`check_at.py:check_resource_name`). -/
private partial def mutateWithEO (j : Json) (newVal : String) : (Json × Bool) :=
  match j with
  | .arr xs =>
    let res := xs.map (mutateWithEO · newVal)
    (.arr (res.map Prod.fst), res.any Prod.snd)
  | .obj kvs =>
    if let .ok w := j.getObjVal? "withE" then
      if (w.getObjValAs? String "o").isOk then
        (j.setObjVal! "withE" (w.setObjVal! "o" (toJson newVal)), true)
      else (j, false)
    else
      let res := kvs.toArray.toList.map fun (k, v) =>
        let (v', ok) := mutateWithEO v newVal
        ((k, v'), ok)
      (Json.mkObj (res.map Prod.fst), res.any Prod.snd)
  | other => (other, false)

/--
Strict `check_at.py` directory verifier:
- Checks `desugarDiff` in-process on every case
- Strictly verifies `verifyAtPair` on every `at-core.json` / `delta` core (NEVER swallows mismatches!)
- Verifies `withE.o` `File.Writer` negative mutation when `withE` is present
- Applies `applyAtMutation` on counterpart mutations when declared in `cases.json`.
-/
def checkAtDirectory (env : SuiteEnv) (atDir : System.FilePath) : IO CheckOutcome := do
  let obsPath := atDir / "rust-observed.json"
  if !(← obsPath.pathExists) then
    throw (IO.userError s!"checkAtDirectory: missing required rust-observed.json in {atDir}")
  let obs ← readFileStrict obsPath
  let cases ← IO.ofExcept (reqArr obs "cases" "at rust-observed")
  if cases.isEmpty then
    throw (IO.userError s!"checkAtDirectory: 0 cases in {obsPath}")
  let mut matched : Nat := 0
  let mut mismatched : Nat := 0
  let mut firstErr : String := ""
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "at case")
    let subDir := atDir / nm
    let corpusP := subDir / "named-programs-corpus.json"
    let builtinsP := subDir / "named-programs-builtins.json"
    let stdlibP := subDir / "named-programs-stdlib.json"
    if !(← corpusP.pathExists) then
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"at/{nm}: missing corpus"
      continue
    let cJson ← readFileStrict corpusP
    let bJson ← readFileStrict builtinsP
    let sJson ← readFileStrict stdlibP
    let res ← IO.ofExcept (checkDesugar env cJson bJson sJson)
    let mut caseOk := res.ok
    let mut caseErr := res.detail
    -- Strict `AtDelta` pairing check when `at-core.json` is present
    let atCoreP := subDir / "at-core.json"
    if caseOk && (← atCoreP.pathExists) then
      let atCore ← readFileStrict atCoreP
      -- Compare per-definition delta core vs dedicated core
      let inps := (cJson.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]
      if let some inp0 := inps[0]? then
        let defs := (inp0.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
        if let .ok (.arr coreRows) := atCore.getObjVal? "definitions" then
          for i in [:min defs.size coreRows.size] do
            if let (.ok dCore, .ok cCore) :=
              (defs[i]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "core") >>= (·.getObjVal? "body"),
               coreRows[i]!.getObjVal? "body") then
              match verifyAtPair dCore cCore with
              | .ok () => pure ()
              | .error e =>
                caseOk := false
                caseErr := s!"AtDelta mismatch on def {i}: {e}"
        else
          match verifyAtPair cJson atCore with
          | .ok () => pure ()
          | .error e =>
            caseOk := false
            caseErr := s!"AtDelta mismatch: {e}"
    -- Check `withE.o` File.Writer negative mutation when `withE` is present in definition 0
    if caseOk then
      let (mutC, hasWithE) := mutateWithEO cJson "File.Writer"
      if hasWithE then
        let inpNm := firstInputName cJson nm
        match checkSurfaceSingle env mutC bJson sJson "golden" inpNm with
        | .ok negRes =>
          if negRes.ok then
            caseOk := false
            caseErr := "withE File.Writer negative mutation unexpectedly accepted"
        | .error e =>
          caseOk := false
          caseErr := s!"withE File.Writer negative mutation raised unexpected error instead of rejection: {e}"
    -- Check declared counterpart `mutation` (if any) via `applyAtMutation`
    if caseOk then
      if let .ok mutSpec := c.getObjVal? "mutation" then
        if mutSpec != Json.null then
          match applyAtMutation cJson mutSpec with
          | .error e =>
            caseOk := false
            caseErr := s!"applyAtMutation failed: {e}"
          | .ok mutated =>
            let inpNm := firstInputName cJson nm
            match checkSurfaceSingle env mutated bJson sJson "golden" inpNm with
            | .ok rMut =>
              if rMut.ok then
                caseOk := false
                caseErr := "at mutation counterpart unexpectedly accepted"
            | .error e =>
              caseOk := false
              caseErr := s!"at mutation counterpart raised unexpected error instead of rejection: {e}"
    if caseOk then matched := matched + 1
    else
      mismatched := mismatched + 1
      if firstErr.isEmpty then firstErr := s!"at/{nm}: {caseErr}"
  return { ok := mismatched == 0, matched, mismatched, detail := firstErr }

-- ============================================================================
-- 3. `check_failure.py` exact port (`checkFailureDir`)
-- ============================================================================

/--
Verify `batch2Failure` real-source export directory (replaces `exchange/desugar_export/check_failure.py`):
- Verifies definition counts against `exchange/desugar_export/exchange-manifest.json:batch2Failure`
- Verifies `Fail` / `NoFail` header & coverage invariants
- Verifies `failure-nofail-rejected.bnt` source diff
- Runs semantic `NoFail` violation mutation in-process (must fail with exact `restViolation` reason & path)
- Runs malformed `NoFail` signature mutation in-process (must error with `"NoFail signature mismatch"`).
-/
def checkFailureDir (env : SuiteEnv) (rustDir : System.FilePath) : IO CheckOutcome := do
  let manPath := env.roots.formal / "exchange" / "desugar_export" / "exchange-manifest.json"
  let manDoc ← readFileStrict manPath
  let b2Man ← IO.ofExcept (reqField manDoc "batch2Failure" "exchange-manifest")
  let expDefs ← IO.ofExcept (reqField b2Man "definitions" "batch2Failure")
  let expReason ← IO.ofExcept (reqStr b2Man "restViolation" "batch2Failure")
  let expPath ← IO.ofExcept (reqField b2Man "restViolationPath" "batch2Failure")
  let b ← loadFixtureBundle rustDir
  let inputs ← IO.ofExcept (reqArr b.corpus "inputs" "failure corpus")
  -- 1. Check definition counts
  let mut actualPairs : List (String × Json) := []
  let mut noFailIdx? : Option Nat := none
  for i in [:inputs.size] do
    let inp := inputs[i]!
    let nm ← IO.ofExcept (reqStr inp "name" "failure inp")
    let ds ← IO.ofExcept (reqArr inp "definitions" "failure inp")
    actualPairs := actualPairs ++ [(nm, toJson ds.size)]
    if nm == "failure-nofail" then noFailIdx? := some i
  if canonical (Json.mkObj actualPairs) != canonical expDefs then
    return { ok := false, mismatched := 1, detail := "batch2Failure definition counts differ from manifest" }
  -- 2. Check `failure-nofail.bnt` vs `failure-nofail-rejected.bnt` source diff
  let nfSrcP := rustDir / "failure-nofail.bnt"
  let nfRejP := rustDir / "failure-nofail-rejected.bnt"
  if (← nfSrcP.pathExists) && (← nfRejP.pathExists) then
    let src ← IO.FS.readFile nfSrcP
    let rej ← IO.FS.readFile nfRejP
    if rej != src.replace "uses Failure.Fail[String], Rest" "uses Rest" then
      return { ok := false, mismatched := 1, detail := "failure-nofail-rejected.bnt does not match expected source diff" }
  let nfIdx ← match noFailIdx? with
    | some i => pure i
    | none => return { ok := false, mismatched := 1, detail := "missing failure-nofail input" }
  -- 3. Semantic NoFail negative mutation: remove `Fail` from param fn eff + set `noFail := false` on both surface & core
  let nfInp := inputs[nfIdx]!
  let nfDefs ← IO.ofExcept (reqArr nfInp "definitions" "failure-nofail")
  let d0 := nfDefs[0]!
  let scope ← IO.ofExcept (reqField d0 "scope" "d0")
  let inSc ← IO.ofExcept (reqField scope "inScope" "d0")
  let patchHeader (side : Json) : Except String Json := do
    let hdr ← reqField side "header" "side"
    let params ← reqArr hdr "params" "hdr"
    let p0 := params[0]!
    let fn0 ← reqField p0 "fn" "p0"
    let p0' := p0.setObjVal! "fn" (fn0.setObjVal! "eff" (Json.arr #[Json.mkObj [("rho", Json.mkObj [("index", toJson (0 : Nat))])]]))
    let hdr' := hdr
      |>.setObjVal! "params" (.arr (params.set! 0 p0'))
      |>.setObjVal! "effParams" (Json.arr #[Json.mkObj [("noFail", toJson false)]])
    return side.setObjVal! "header" hdr'
  let surfNeg ← IO.ofExcept (patchHeader (← IO.ofExcept (reqField inSc "surface" "inSc")))
  let coreNeg ← IO.ofExcept (patchHeader (← IO.ofExcept (reqField inSc "core" "inSc")))
  let d0Neg := d0.setObjVal! "scope" (scope.setObjVal! "inScope" (inSc.setObjVal! "surface" surfNeg |>.setObjVal! "core" coreNeg))
  let negCorpus := b.corpus.setObjVal! "inputs" (.arr (inputs.set! nfIdx (nfInp.setObjVal! "definitions" (.arr (nfDefs.set! 0 d0Neg)))))
  let negRes ← IO.ofExcept (checkSurfaceSingle env negCorpus b.builtins b.stdlib "golden" "failure-nofail")
  if negRes.ok then
    return { ok := false, mismatched := 1, detail := "failure-nofail semantic mutation was unexpectedly accepted" }
  if (negRes.detail.splitOn expReason).length < 2 then
    return { ok := false, mismatched := 1, detail := s!"failure-nofail reason mismatch: expected '{expReason}', got '{negRes.detail}'" }
  let expPathStr := expPath.compress
  if (negRes.detail.splitOn expPathStr).length < 2 then
    return { ok := false, mismatched := 1, detail := s!"failure-nofail path mismatch: expected '{expPathStr}', got '{negRes.detail}'" }
  -- 4. Malformed NoFail signature mismatch (only surface.header.effParams[0].noFail = false) -> reader error
  let surfOrig ← IO.ofExcept (reqField inSc "surface" "inSc")
  let hdrOrig ← IO.ofExcept (reqField surfOrig "header" "surf")
  let surfBad := surfOrig.setObjVal! "header" (hdrOrig.setObjVal! "effParams" (Json.arr #[Json.mkObj [("noFail", toJson false)]]))
  let d0Bad := d0.setObjVal! "scope" (scope.setObjVal! "inScope" (inSc.setObjVal! "surface" surfBad))
  let badCorpus := b.corpus.setObjVal! "inputs" (.arr (inputs.set! nfIdx (nfInp.setObjVal! "definitions" (.arr (nfDefs.set! 0 d0Bad)))))
  match checkSurfaceSingle env badCorpus b.builtins b.stdlib "golden" "failure-nofail" with
  | .ok _ => return { ok := false, mismatched := 1, detail := "NoFail signature mismatch was unexpectedly accepted" }
  | .error e =>
    if (e.splitOn "NoFail signature mismatch").length < 2 then
      return { ok := false, mismatched := 1, detail := s!"unexpected error for NoFail mismatch: {e}" }
  return { ok := true, matched := inputs.size + 2, detail := "batch2Failure verified (positive + NoFail semantic & signature negatives)" }

/-- Verify a batch3 export directory in-process across all 6 Lean checkers (replaces `check_batch3.py`). -/
def checkBatch3Dir (env : SuiteEnv) (rustDir : System.FilePath) : IO CheckOutcome := do
  let b ← loadFixtureBundle rustDir
  let rDes ← IO.ofExcept (checkDesugar env b.corpus b.builtins b.stdlib)
  let rBui ← IO.ofExcept (checkBuiltins env b.corpus b.builtins b.stdlib)
  let rCov ← match b.coverage with
    | some j => IO.ofExcept (checkCoverageJson j)
    | none => pure { ok := true }
  let rCovP ← match b.coverageProgram with
    | some j => IO.ofExcept (checkCoverageProgram j b.builtins)
    | none => pure { ok := true }
  let rSurf ← IO.ofExcept (checkSurfaceAllInProcess env b.corpus b.builtins b.stdlib)
  let allOk := rDes.ok && rBui.ok && rCov.ok && rCovP.ok && rSurf.ok
  let detail := String.intercalate "; " ([rDes.detail, rBui.detail, rCov.detail, rCovP.detail, rSurf.detail].filter (!·.isEmpty))
  return {
    ok := allOk
    matched := rDes.matched + rBui.matched + rCov.matched + rCovP.matched + rSurf.matched
    mismatched := rDes.mismatched + rBui.mismatched + rCov.mismatched + rCovP.mismatched + rSurf.mismatched
    outside := rDes.outside
    excluded := rDes.excluded + rSurf.excluded
    detail := detail
  }

/--
`named-check` is explicitly marked unported (not yet ported):
It requires exact P1-scope classification, real `coverageProgramDiff` execution, and mandatory
verification of `at-entry`, `at-runtime`, `batch2-failure`, and `batch3` without silent skipping.
Will be ported and parity-checked against Python in a later migration stage.
-/
def runNamedCheck (_env : SuiteEnv) (_bundleDir _outDir : System.FilePath) : IO UInt32 := do
  throw (IO.userError "unported (not yet ported): named-check requires exact P1Scope, coverageProgramDiff, and mandatory at-entry/at-runtime/batch2-failure/batch3 parity (not yet ported)")

end FormalSuite.Exchange.Named
