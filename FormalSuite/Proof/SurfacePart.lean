/-
Full sharded `surface-all` proof-exchange and comparison driver in Lean 4
(prepared surface keys, surface rows, production-result bucketing, and comparison exits).

Streams `named-programs-{corpus,builtins,stdlib}.json` in constant memory, selects either
a `[first, last)` shard or a `--filter-keys` subset, runs strict `surfaceCheck` and batch
`surfaceCheckAll` 2-round proof cycles with `answer_proof_queries` via `SurfaceExchange`
(including full disk re-hash and assessment re-derivation, non-reuse verification on
`testdata/warnings/width-arithmetic.bnt`, and production multiplier=1 bucketing), constructs
comparison rows, and enforces `formal-surface-expectations.json` via
`Expectations.verifyComparisonRows`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Json.Stream
import FormalCore.Repo.Roots
import FormalCore.Sys.ProcessExec
import FormalSuite.Exchange.P1Scope
import FormalSuite.Exchange.Expectations
import FormalSuite.Proof.SurfaceAll
import FormalSuite.Proof.SurfaceExchange
import FormalSuite.Exchange.Group3Standalone

namespace FormalSuite.Proof.SurfacePart
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Sys.Process
open FormalSuite.Exchange.P1Scope
open FormalSuite.Exchange.Expectations
open FormalSuite.Proof.SurfaceAll
open FormalSuite.Proof.SurfaceExchange

private def pad4 (n : Nat) : String :=
  let s := toString n
  if s.length >= 4 then s else String.ofList (List.replicate (4 - s.length) '0') ++ s

private def singleItemAnnotations (item : Json) : Json := Id.run do
  let mut totals : Std.HashMap String (Nat × Nat) := ({} : Std.HashMap String (Nat × Nat)).insert "tailMatch" (0, 0)
  if let .ok (.arr defs) := item.getObjVal? "definitions" then
    for d in defs do
      if let .ok (.obj anns) := d.getObjVal? "annotations" then
        for (k, v) in anns.toList do
          if let .arr #[a, b] := v then
            let (curA, curB) := totals[k]?.getD (0, 0)
            totals := totals.insert k (curA + a.getNat?.toOption.getD 0, curB + b.getNat?.toOption.getD 0)
  return Json.mkObj (totals.toList.map fun (k, (a, b)) => (k, Json.arr #[toJson a, toJson b]))

private def writeSingleStreamInput (dst : System.FilePath) (hdr : StreamHeader)
    (rawElem : ByteArray) (overrideAnnotations? : Option Json := none) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  let h ← IO.FS.Handle.mk dst .write
  h.putStr "{"
  for (k, v) in hdr.fields do
    let v' := if k == "annotations" then overrideAnnotations?.getD v else v
    h.putStr (Json.compress (.str k) ++ ":" ++ Json.compress v' ++ ",")
  h.putStr "\"inputs\":["
  h.write rawElem
  h.putStr "]}\n"
  h.flush

private def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Extract the trailing `fn:<N>` binding from a definition display name `"foo (fn:42)"`. -/
private def extractFnBinding (defName : String) : Option String :=
  let parts := defName.splitOn " ("
  if parts.length < 2 then none
  else
    let tail := parts.getLast!
    if !tail.endsWith ")" || !tail.startsWith "fn:" then none
    else
      let inner := (tail.dropEnd 1).toString
      let digits := (inner.drop 3).toString
      if digits.isEmpty || !digits.toList.all isAsciiDigit then none
      else if digits.length > 1 && digits.startsWith "0" then none
      else some inner

private def isNoMainFileMsg (s : String) : Bool :=
  s.startsWith "entry: NoMainFile { dir: \"" && s.endsWith "\" }"

/-- Extract `E####` from `"Some(E0402)"` or `"Some(E0402): ..."`. -/
private def extractSomeDiagCode (s : String) : Option String :=
  if !s.startsWith "Some(E" then none
  else
    let rest := (s.drop 5).toString
    if rest.length < 6 then none
    else
      let code := (rest.take 5).toString
      let after := (rest.drop 5).toString
      if !after.startsWith ")" then none
      else
        let post := (after.drop 1).toString
        if !(post.isEmpty || post.startsWith ":") then none
        else
          let cs := code.toList
          if cs.length == 5 && cs[0]! == 'E' && (cs.drop 1).all isAsciiDigit then
            some code
          else none

private def mkJudgment (status : String) (detail : Json := Json.null)
    (code : Json := Json.null) (location : Json := Json.null) : Json :=
  Json.mkObj [
    ("status", Json.str status),
    ("code", code),
    ("location", location),
    ("detail", detail)
  ]

private def strictResultStatus (orig : Json) : String :=
  if (orig.getObjValAs? Bool "ok").toOption == some true then "accepted"
  else if (orig.getObjVal? "cover").isOk then "rejected"
  else
    let rsn := (orig.getObjVal? "error" >>= (·.getObjValAs? String "reason")).toOption.getD ""
    if rsn == "proof search budget exhausted" || rsn == "proof step limit exceeded" ||
       (rsn.splitOn "budget").length > 1 || (rsn.splitOn "step limit").length > 1 then
      "unknown"
    else "rejected"

private def relPathFrom (baseDir p : System.FilePath) : String :=
  let b := baseDir.toString
  let s := p.toString
  if s.startsWith (b ++ "/") then (s.drop (b.length + 1)).toString
  else p.fileName.getD s

/-- Index proof runs by (mode, target). A second run for the same entry is an
    error instead of silently replacing the first assessment. -/
def indexProofRuns (outDir : System.FilePath) (g n : String) (runs : Array AnswerRun) :
    IO (Std.HashMap (String × Option String) (Json × String)) := do
  let mut proofByTarget : Std.HashMap (String × Option String) (Json × String) := {}
  for run in runs do
    let entry ← IO.ofExcept (run.basis.getObjVal? "entry")
    let mode ← IO.ofExcept (reqStr entry "mode" "entry")
    let tgt? : Option String := match entry.getObjVal? "target" with
      | .ok (.str s) => some s
      | _ => none
    if proofByTarget.contains (mode, tgt?) then
      throw (IO.userError s!"({g}, {n}): duplicate proof run for entry {canonical entry}")
    proofByTarget := proofByTarget.insert (mode, tgt?) (run.assessment, relPathFrom outDir run.finalReportPath)
  return proofByTarget

private def serializeProofRuns (outDir : System.FilePath) (group name : String)
    (runs : Array AnswerRun) : IO (Array Json) := do
  let mut out : Array Json := #[]
  for run in runs do
    let entry ← IO.ofExcept (run.basis.getObjVal? "entry")
    let finalRef ← makeArtifactRef outDir run.finalReportPath
    let mut roundObjs : Array Json := #[]
    if run.rounds.isEmpty then
      let initQRef ← match run.initialQueryPath? with
        | some qp => makeArtifactRef outDir qp
        | none => pure Json.null
      roundObjs := roundObjs.push (Json.mkObj [
        ("round", toJson (0 : Nat)),
        ("issued", Json.null),
        ("queries", initQRef),
        ("responses", Json.null),
        ("certificates", Json.null),
        ("recheck", finalRef)
      ])
    else
      for rd in run.rounds do
        let qRef ← makeArtifactRef outDir rd.queriesPath
        let rRef ← makeArtifactRef outDir rd.responsesPath
        let cRef ← match rd.certificatesPath with
          | some p => makeArtifactRef outDir p
          | none => pure Json.null
        let recRef ← match rd.recheckPath with
          | some p => makeArtifactRef outDir p
          | none => pure finalRef
        let issRef ← match rd.issuedPath with
          | some p => makeArtifactRef outDir p
          | none => pure Json.null
        roundObjs := roundObjs.push (Json.mkObj [
          ("round", toJson rd.round),
          ("issued", issRef),
          ("queries", qRef),
          ("responses", rRef),
          ("certificates", cRef),
          ("recheck", recRef)
        ])
    out := out.push (Json.mkObj [
      ("key", Json.mkObj [("group", Json.str group), ("input", Json.str name)]),
      ("entry", entry),
      ("rounds", Json.arr roundObjs),
      ("final", finalRef),
      ("assessment", run.assessment)
    ])
  return out

private def runProductionEntry (surfaceCheckExe : System.FilePath)
    (sc sb ss : System.FilePath) (group name : String) (inputDir : System.FilePath)
    (proofSteps timeoutSec : Nat) : IO Bool := do
  let prodPath := inputDir / "production.json"
  let res ← runTimed {
    cmd := surfaceCheckExe.toString
    args := #[sc.toString, sb.toString, ss.toString, group, name, prodPath.toString,
              "--proof-steps", toString proofSteps]
    timeoutSec := some timeoutSec
  }
  IO.FS.writeFile (inputDir / "production.log") (res.stdout ++ res.stderr)
  if res.timedOut || (res.exitCode != 0 && res.exitCode != 1) then
    throw (IO.userError s!"({group}, {name}): production surfaceCheck exited {res.exitCode}")
  if !(← prodPath.pathExists) then
    throw (IO.userError s!"({group}, {name}): missing production verdict")
  let raw ← readFileStrict prodPath
  if (raw.getObjValAs? String "group").toOption != some group ||
     (raw.getObjValAs? String "input").toOption != some name ||
     (raw.getObjVal? "definition").toOption != some Json.null ||
     (raw.getObjVal? "proofExchange").isOk ||
     (raw.getObjValAs? Nat "effectiveDefaultProofSteps").toOption != some proofSteps then
    throw (IO.userError s!"({group}, {name}): production verdict input or limit differs")
  let verdict ← IO.ofExcept (reqField raw "result" "production.json")
  if canonical verdict == canonical (Json.mkObj [("ok", Json.bool true)]) then
    if res.exitCode != 0 then
      throw (IO.userError s!"({group}, {name}): accepted production verdict exited {res.exitCode}")
    return true
  else
    if (verdict.getObjValAs? Bool "ok").toOption != some false ||
       (!(verdict.getObjVal? "error").isOk && !(verdict.getObjVal? "cover").isOk) then
      throw (IO.userError s!"({group}, {name}): invalid production verdict")
    if res.exitCode != 1 then
      throw (IO.userError s!"({group}, {name}): rejected production verdict exited {res.exitCode}")
    return false

private partial def collectInventoryPaths (baseDir curDir : System.FilePath) : IO (Std.HashSet String) := do
  let mut acc : Std.HashSet String := {}
  if !(← curDir.pathExists) then return acc
  for entry in ← curDir.readDir do
    let p := entry.path
    if (← p.isDir) then
      let sub ← collectInventoryPaths baseDir p
      for k in sub.toArray do acc := acc.insert k
    else
      acc := acc.insert (relPathFrom baseDir p)
  return acc

private def dedupStrings (xs : Array String) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

private def emptyAssessment (reason : String) (isP1 : Bool) : Json :=
  Json.mkObj [
    ("status", Json.str "incomplete"),
    ("needed", toJson (0 : Nat)),
    ("proved", toJson (0 : Nat)),
    ("used", toJson (0 : Nat)),
    ("unused", toJson (0 : Nat)),
    ("undetermined", toJson (0 : Nat)),
    ("unresolved", toJson (0 : Nat)),
    ("rejectedCertificates", toJson (0 : Nat)),
    ("aboveProductionLimit", toJson (0 : Nat)),
    ("comparisonLimitExceeded", toJson (0 : Nat)),
    ("reason", Json.str reason),
    ("p1Candidate", Json.bool isP1)
  ]

private def addCounts (acc : Std.HashMap String Nat) (cnts : Json) : Std.HashMap String Nat := Id.run do
  let mut m := acc
  match cnts with
  | .obj kvs =>
    for (k, v) in kvs.toList do
      if let .ok n := v.getNat? then
        m := m.insert k ((m[k]?.getD 0) + n)
  | _ => pure ()
  return m

/--
Run a shard (or `--filter-keys` subset) of `surface-all` over `desugar/named-programs-{corpus,builtins,stdlib}.json`,
writing `surface-report.json` and enforcing `formal-surface-expectations.json`.
-/
def runSurfaceAllPart (bins : BinPaths) (desugarDir expectationsPath outDir : System.FilePath)
    (firstIdx : Nat := 0) (lastIdx? : Option Nat := none)
    (filterKeys? : Option (Std.HashSet String) := none)
    (proofSteps : Nat := 100000) (multiplier : Nat := 10) (maxRounds : Nat := 2)
    (perCallTimeoutSec : Nat := 60) (runProduction : Bool := true) : IO Unit := do
  IO.FS.createDirAll outDir
  let catalog ← loadCatalogInfo bins.formalRoot
  let allExpectations ← loadExpectations expectationsPath none
  let corpusVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tableVer ← IO.ofExcept (exchangeVersionForRole "table")

  let cPath := desugarDir / "named-programs-corpus.json"
  let bPath := desugarDir / "named-programs-builtins.json"
  let sPath := desugarDir / "named-programs-stdlib.json"

  let loadSidecar (p : System.FilePath) (lbl : String) :
      IO (StreamHeader × Array (String × String) × Std.HashMap String (ByteArray × Json)) := do
    let orderRef ← IO.mkRef (#[] : Array (String × String))
    let mapRef ← IO.mkRef ({} : Std.HashMap String (ByteArray × Json))
    let hdr ← streamArrayFile p "inputs" fun _ _ raw => do
      let txt ← match String.fromUTF8? raw with
        | some s => pure s
        | none => throw (IO.userError s!"surface-all: {lbl} invalid UTF-8")
      let elem ← IO.ofExcept (parseStrict txt)
      let g ← IO.ofExcept (reqStr elem "group" lbl)
      let n ← IO.ofExcept (reqStr elem "name" lbl)
      let pk := g ++ "\x00" ++ n
      if (← mapRef.get).contains pk then
        throw (IO.userError s!"surface-all: {lbl} duplicate input ({g}, {n})")
      orderRef.modify (·.push (g, n))
      mapRef.modify (·.insert pk (raw, elem))
    match hdr.get? "version" with
    | some (.num v) => if v != (tableVer : JsonNumber) then throw (IO.userError s!"surface-all: {lbl} version mismatch")
    | _ => throw (IO.userError s!"surface-all: {lbl} missing version")
    let some stbl := hdr.get? "standardTable" | throw (IO.userError s!"surface-all: {lbl} missing standardTable")
    if canonical stbl != canonical catalog.identityJson then
      throw (IO.userError s!"surface-all: {lbl} standardTable identity mismatch")
    return (hdr, ← orderRef.get, ← mapRef.get)

  let (bHdr, bOrder, bMap) ← loadSidecar bPath "builtins"
  let (sHdr, sOrder, sMap) ← loadSidecar sPath "stdlib"
  if bOrder != sOrder then
    throw (IO.userError "surface-all: builtins and stdlib input order differ")
  if bOrder.isEmpty then
    throw (IO.userError "surface-all: zero inputs in sidecars")

  let lastIdx := match lastIdx? with | some l => min l bOrder.size | none => bOrder.size
  let selectedRef ← IO.mkRef (#[] : Array (String × String × ByteArray × Json))
  let seenCorpusRef ← IO.mkRef (0 : Nat)
  let cHdr ← streamArrayFile cPath "inputs" fun idx _ raw => do
    if idx >= bOrder.size then
      throw (IO.userError "surface-all: corpus has more inputs than sidecars")
    seenCorpusRef.set (idx + 1)
    let want := match filterKeys? with
      | some fset =>
        let (eg, en) := bOrder[idx]!
        fset.contains s!"{eg}/{en}" || fset.contains en
      | none => firstIdx ≤ idx && idx < lastIdx
    if want then
      let txt ← match String.fromUTF8? raw with
        | some s => pure s
        | none => throw (IO.userError s!"surface-all: corpus[{idx}] invalid UTF-8")
      let elem ← IO.ofExcept (parseStrict txt)
      let g ← IO.ofExcept (reqStr elem "group" "corpus")
      let n ← IO.ofExcept (reqStr elem "name" "corpus")
      if (g, n) != bOrder[idx]! then
        throw (IO.userError s!"surface-all: corpus[{idx}] key ({g}, {n}) != sidecar {bOrder[idx]!}")
      IO.ofExcept (validateCorpusBodyLimits elem false)
      selectedRef.modify (·.push (g, n, raw, elem))
  match cHdr.get? "version" with
  | some (.num v) => if v != (corpusVer : JsonNumber) then throw (IO.userError "surface-all: corpus version mismatch")
  | _ => throw (IO.userError "surface-all: corpus missing version")
  let some cStbl := cHdr.get? "standardTable" | throw (IO.userError "surface-all: corpus missing standardTable")
  if canonical cStbl != canonical catalog.identityJson then
    throw (IO.userError "surface-all: corpus standardTable identity mismatch")
  if (← seenCorpusRef.get) != bOrder.size then
    throw (IO.userError "surface-all: corpus input count differs from sidecars")

  let selected ← selectedRef.get
  if selected.isEmpty then
    throw (IO.userError "surface-all: selected zero inputs")

  let cfg : ExchangeConfig := {
    proofSteps := proofSteps
    proofMultiplier := multiplier
    maxRounds := maxRounds
    perCallTimeoutSec := perCallTimeoutSec
    independent := false
  }

  let mut inputOutcomes : Array Json := #[]
  let mut allProofRuns : Array Json := #[]
  let mut allRowKeys : Array Json := #[]
  let mut allRows : Array Json := #[]
  let mut batchCountsAcc : Std.HashMap String Nat := {}
  let mut prodInitial : ProductionBuckets := {}
  let mut prodRechecked : ProductionBuckets := {}

  -- Index expectations by canonical row key once, before the per-input loop.
  let subExpMap : Std.HashMap String Json ← do
    let mut m : Std.HashMap String Json := {}
    for er in allExpectations do
      let kCanon ← IO.ofExcept (rowKeyCanon (← IO.ofExcept (reqField er "key" "expectation")))
      m := m.insert kCanon er
    pure m

  for pos in [:selected.size] do
    let (g, n, rawCorpus, itemJson) := selected[pos]!
    let pk := g ++ "\x00" ++ n
    let (rawBuiltins, bRow) := bMap[pk]!
    let (rawStdlib, sRow) := sMap[pk]!
    let keyObj := Json.mkObj [("group", Json.str g), ("input", Json.str n)]
    let progRowKey := Json.mkObj [
      ("group", Json.str g), ("input", Json.str n),
      ("kind", Json.str "program"), ("name", Json.null)
    ]
    allRowKeys := allRowKeys.push progRowKey

    let rustExclArr ← IO.ofExcept (reqArr itemJson "excluded" s!"({g}, {n})")
    let rustDiagVal := (itemJson.getObjVal? "rustDiagnostic").toOption.getD Json.null
    let outsideNames ← IO.ofExcept (outsideReferences catalog.outsideNames bRow sRow)

    let inputDir := outDir / s!"input-{pad4 pos}"
    IO.FS.createDirAll inputDir
    let scopeRel := s!"input-{pad4 pos}/scope.json"

    if !rustExclArr.isEmpty then
      if !outsideNames.isEmpty then
        throw (IO.userError s!"({g}, {n}): Rust-excluded input has out-of-scope references")
      let exclStrs ← rustExclArr.mapM fun x => IO.ofExcept x.getStr?
      let outcome := Json.mkObj [
        ("key", keyObj),
        ("outsideNames", toJson outsideNames),
        ("rustExcluded", Json.arr rustExclArr),
        ("rustDiagnostic", rustDiagVal),
        ("original", Json.null),
        ("batch", Json.null)
      ]
      writePretty (inputDir / "scope.json") outcome
      inputOutcomes := inputOutcomes.push outcome

      let leanJ := mkJudgment "notRun" (Json.str "Rust exchange rejected input")
      let (rustJ, cmpStr, reasonStr) ←
        if exclStrs.size == 1 && isNoMainFileMsg exclStrs[0]! then do
          if rustDiagVal != Json.null then
            throw (IO.userError s!"({g}, {n}): unexpected diagnostic for NoMainFile")
          pure (mkJudgment "rejected" (Json.arr rustExclArr), "excluded", "noMainFile")
        else if exclStrs.all (fun s => (extractSomeDiagCode s).isSome) then do
          let codeStr := (extractSomeDiagCode exclStrs[0]!).getD ""
          let dCode ← IO.ofExcept (reqField rustDiagVal "code" s!"({g}, {n}).rustDiagnostic")
          let dLoc ← IO.ofExcept (reqField rustDiagVal "location" s!"({g}, {n}).rustDiagnostic")
          if dCode != Json.str codeStr then
            throw (IO.userError s!"({g}, {n}): Rust rejection diagnostic code differs")
          IO.ofExcept (validateRustRejection dCode dLoc "rustDiagnostic")
          pure (mkJudgment "rejected" (Json.arr rustExclArr) dCode dLoc, "excluded", "rustDiagnostic")
        else
          pure (mkJudgment "unknown" (Json.arr rustExclArr), "mismatched", "unrecognized Rust exclusion")
      allRows := allRows.push (Json.mkObj [
        ("key", progRowKey), ("rust", rustJ), ("lean", leanJ), ("batch", Json.null),
        ("proof", Json.null), ("comparison", Json.str cmpStr), ("reason", Json.str reasonStr),
        ("witnesses", toJson #[scopeRel])
      ])
    else if !outsideNames.isEmpty then
      let outcome := Json.mkObj [
        ("key", keyObj),
        ("outsideNames", toJson outsideNames),
        ("rustExcluded", Json.arr #[]),
        ("rustDiagnostic", rustDiagVal),
        ("original", Json.null),
        ("batch", Json.null)
      ]
      writePretty (inputDir / "scope.json") outcome
      inputOutcomes := inputOutcomes.push outcome
      allRows := allRows.push (Json.mkObj [
        ("key", progRowKey),
        ("rust", mkJudgment "accepted"),
        ("lean", mkJudgment "outOfScope" (toJson outsideNames)),
        ("batch", Json.null),
        ("proof", Json.null),
        ("comparison", Json.str "notComparable"),
        ("reason", Json.str "outOfScope"),
        ("witnesses", toJson #[scopeRel])
      ])
    else
      -- Collect planned rowKeys for definitions, unconverted, and implementations
      let mut itemSubRowKeys : Array Json := #[]
      let defs ← IO.ofExcept (reqArr itemJson "definitions" s!"({g}, {n})")
      for d in defs do
        let dName ← IO.ofExcept (reqStr d "name" s!"({g}, {n}).def")
        let sc ← IO.ofExcept (reqField d "scope" s!"({g}, {n}).def")
        if let .ok inSc := sc.getObjVal? "inScope" then
          let surf ← IO.ofExcept (reqField inSc "surface" s!"({g}, {n}).inScope")
          if (surf.getObjVal? "implementation").toOption == some Json.null then
            let some fnKey := extractFnBinding dName
              | throw (IO.userError s!"({g}, {n}): invalid function key '{dName}'")
            itemSubRowKeys := itemSubRowKeys.push (Json.mkObj [
              ("group", Json.str g), ("input", Json.str n),
              ("kind", Json.str "definition"), ("name", Json.str fnKey)
            ])
        else if (sc.getObjVal? "outOfScope").isOk then
          itemSubRowKeys := itemSubRowKeys.push (Json.mkObj [
            ("group", Json.str g), ("input", Json.str n),
            ("kind", Json.str "unconverted"), ("name", Json.str dName)
          ])
        else if !(sc.getObjVal? "accessor").isOk then
          throw (IO.userError s!"({g}, {n}): unrecognized definition scope")
      let impls ← IO.ofExcept (reqArr itemJson "impls" s!"({g}, {n})")
      for imp in impls do
        let iName ← IO.ofExcept (reqStr imp "name" s!"({g}, {n}).impl")
        itemSubRowKeys := itemSubRowKeys.push (Json.mkObj [
          ("group", Json.str g), ("input", Json.str n),
          ("kind", Json.str "implementation"), ("name", Json.str iName)
        ])
      allRowKeys := allRowKeys ++ itemSubRowKeys

      -- Write single-input exchange triple
      let exDir := inputDir / "exchange"
      let sc := exDir / "corpus.json"
      let sb := exDir / "builtins.json"
      let ss := exDir / "stdlib.json"
      writeSingleStreamInput sc cHdr rawCorpus (some (singleItemAnnotations itemJson))
      writeSingleStreamInput sb bHdr rawBuiltins
      writeSingleStreamInput ss sHdr rawStdlib

      -- 1. Strict surfaceCheck proof cycle (preserving terminal rejection evidence for P1 detection)
      let origRes? ←
        try
          let r ← runProofCycle bins (inputDir / "program") sc sb ss g n cfg false #[] (allowTerminalRejection := true)
          pure (Except.ok r)
        catch e =>
          pure (Except.error e.toString)
      let (origResultVal, origReason?, origRuns, origFinalPath?) := match origRes? with
        | .ok r =>
          ((r.finalReport.getObjVal? "result").toOption.getD Json.null, none, r.runs, some r.finalReportPath)
        | .error msg => (Json.null, some msg, #[], none)
      let origOk := origReason?.isNone && canonical origResultVal == canonical (Json.mkObj [("ok", Json.bool true)])
      let independentBatch := runProduction && (g, n) == batchWithoutReuseKey
      let reuse := origOk && !independentBatch

      -- 2. Batch surfaceCheckAll proof cycle (reusing strict runs unless independentBatch)
      let batchRes? ←
        try
          let r ← runProofCycle bins (inputDir / "batch") sc sb ss g n cfg true (if reuse then origRuns else #[])
          pure (Except.ok r)
        catch e =>
          pure (Except.error e.toString)
      let (batchReport?, batchReason?, batchRuns, batchFinalPath?) := match batchRes? with
        | .ok r => (some r.finalReport, none, r.runs, some r.finalReportPath)
        | .error msg => (none, some msg, #[], none)

      -- Count round-0 reused responses and round>0 additional queries
      let mut reusedCount : Nat := 0
      let mut addlQueries : Nat := 0
      if let some br := batchReport? then
        if let .ok cnts := br.getObjVal? "counts" then
          batchCountsAcc := addCounts batchCountsAcc cnts
        if let .ok (.arr outs) := br.getObjVal? "outcomes" then
          for row in outs do
            if let .ok (.arr resps) := row.getObjVal? "proofExchange" >>= (·.getObjVal? "responses") then
              for resp in resps do
                if (resp.getObjValAs? Nat "round").toOption == some 0 then
                  reusedCount := reusedCount + 1
      for run in batchRuns do
        for rd in run.rounds do
          if rd.round > 0 then
            let qDoc ← readFileStrict rd.queriesPath
            if let .ok (.arr qRows) := qDoc.getObjVal? "queryRows" then
              addlQueries := addlQueries + qRows.size
      if independentBatch then
        if reusedCount != 0 then
          throw (IO.userError s!"({g}, {n}): independent batch proof input reused {reusedCount} round-0 certificates")
        let hasAnsweredExt (runs : Array AnswerRun) : Bool :=
          runs.any fun run => run.rounds.any fun rd =>
            rd.round > 0 && !rd.responsesPath.toString.isEmpty && !rd.responsesSha256.isEmpty
        let origHasExt := hasAnsweredExt origRuns
        let batchHasExt := hasAnsweredExt batchRuns
        if !(origHasExt && batchHasExt) then
          throw (IO.userError s!"({g}, {n}): nonempty proof exchange is required in both entries (original={origHasExt}, batch={batchHasExt})")

      -- 3. Production multiplier=1 entry check
      if runProduction then
        let prodOk ← runProductionEntry bins.surfaceCheck sc sb ss g n inputDir proofSteps perCallTimeoutSec
        let initRepP := inputDir / "program" / "report-0.json"
        if !(← initRepP.pathExists) then
          throw (IO.userError s!"({g}, {n}): missing initial strict report {initRepP}")
        let initDoc ← readFileStrict initRepP
        let initOk := (initDoc.getObjVal? "result").toOption.map canonical == some (canonical (Json.mkObj [("ok", Json.bool true)]))
        prodInitial := prodInitial.record initOk prodOk
        prodRechecked := prodRechecked.record origOk prodOk

      -- Serialize proof runs and index by (mode, target)
      let serRuns ← serializeProofRuns outDir g n (origRuns ++ batchRuns)
      allProofRuns := allProofRuns ++ serRuns
      let proofByTarget ← indexProofRuns outDir g n (origRuns ++ batchRuns)

      let batchRefJson ← match batchFinalPath? with
        | some p => makeArtifactRef outDir p
        | none => pure Json.null
      let batchCountsVal := match batchReport? with
        | some br => (br.getObjVal? "counts").toOption.getD Json.null
        | none => Json.null
      let outcome := Json.mkObj [
        ("key", keyObj),
        ("outsideNames", Json.arr #[]),
        ("rustExcluded", Json.arr #[]),
        ("rustDiagnostic", rustDiagVal),
        ("original", Json.mkObj [
          ("result", origResultVal),
          ("reason", match origReason? with | some r => Json.str r | none => Json.null)
        ]),
        ("batch", Json.mkObj [
          ("reason", match batchReason? with | some r => Json.str r | none => Json.null),
          ("counts", batchCountsVal),
          ("reused", toJson reusedCount),
          ("additionalQueries", toJson addlQueries),
          ("report", batchRefJson)
        ])
      ]
      writePretty (inputDir / "scope.json") outcome
      inputOutcomes := inputOutcomes.push outcome

      -- Build `program` comparison row
      let progProofPair? : Option (Json × String) := proofByTarget[("program", (none : Option String))]?
      let progProofVal := match progProofPair? with | some (a, _) => a | none => emptyAssessment (origReason?.getD "missing proof run") true
      let progProofComplete := (progProofVal.getObjValAs? String "status").toOption == some "complete"
      let mut progWits : Array String := #[scopeRel]
      if let some (_, fRel) := progProofPair? then progWits := progWits.push fRel
      else if let some fp := origFinalPath? then progWits := progWits.push (relPathFrom outDir fp)
      let (progLeanJ, progReason?, progCmp) :=
        if origReason?.isSome || origResultVal == Json.null || !progProofComplete then
          let r := origReason?.getD ((progProofVal.getObjValAs? String "reason").toOption.getD "missing strict program verdict")
          (mkJudgment "unknown" (Json.str r), some r, "mismatched")
        else if strictResultStatus origResultVal == "accepted" then
          (mkJudgment "accepted", none, "matched")
        else if let .ok cov := origResultVal.getObjVal? "cover" then
          let pre := (cov.getObjVal? "key" >>= (·.getObjVal? "surfacePreorder")).toOption.getD Json.null
          let loc := Json.mkObj [("source", Json.null), ("start", Json.null), ("end", Json.null), ("path", Json.null), ("index", pre)]
          (mkJudgment "rejected" cov (Json.str "E0519") loc, none, "mismatched")
        else
          let err := (origResultVal.getObjVal? "error").toOption.getD Json.null
          let pth := (err.getObjVal? "path").toOption.getD Json.null
          let loc := Json.mkObj [("source", Json.null), ("start", Json.null), ("end", Json.null), ("path", pth), ("index", Json.null)]
          let st := strictResultStatus origResultVal
          let r? := if st == "unknown" then (err.getObjValAs? String "reason").toOption else none
          (mkJudgment st err Json.null loc, r?, "mismatched")
      allRows := allRows.push (Json.mkObj [
        ("key", progRowKey),
        ("rust", mkJudgment "accepted"),
        ("lean", progLeanJ),
        ("batch", Json.null),
        ("proof", progProofVal),
        ("comparison", Json.str progCmp),
        ("reason", match progReason? with | some r => Json.str r | none => Json.null),
        ("witnesses", toJson (dedupStrings progWits))
      ])

      -- Index batch outcomes by (kind, definition)
      let mut batchChecks : Std.HashMap (String × String) Json := {}
      let batchRel? := batchFinalPath?.map (relPathFrom outDir)
      if let some br := batchReport? then
        if let .ok (.arr outs) := br.getObjVal? "outcomes" then
          for row in outs do
            if (row.getObjValAs? Bool "standardBody").toOption == some true then continue
            let rg ← IO.ofExcept (reqStr row "group" "batchOutcome")
            let ri ← IO.ofExcept (reqStr row "input" "batchOutcome")
            let rk ← IO.ofExcept (reqStr row "kind" "batchOutcome")
            let rd ← IO.ofExcept (reqStr row "definition" "batchOutcome")
            if rg != g || ri != n then
              throw (IO.userError s!"({g}, {n}): batch outcome for another input ({rg}, {ri})")
            if batchChecks.contains (rk, rd) then
              throw (IO.userError s!"({g}, {n}): duplicate batch outcome ({rk}, {rd})")
            batchChecks := batchChecks.insert (rk, rd) row

      -- Build comparison rows for each definition / implementation / unconverted sub-row
      let mut consumedBatch : Std.HashSet (String × String) := {}
      for srk in itemSubRowKeys do
        let rkKind ← IO.ofExcept (reqStr srk "kind" "subRowKey")
        let rkName ← IO.ofExcept (reqStr srk "name" "subRowKey")
        let rkCanon ← IO.ofExcept (rowKeyCanon srk)
        let mut wits : Array String := #[scopeRel]
        let proofPair? : Option (Json × String) := proofByTarget[(rkKind, some rkName)]?
        let mut proofVal : Json := match proofPair? with | some (a, _) => a | none => Json.null
        if let some (_, fRel) := proofPair? then wits := wits.push fRel
        match batchChecks[(rkKind, rkName)]? with
        | some rawOut =>
          consumedBatch := consumedBatch.insert (rkKind, rkName)
          if let some bRel := batchRel? then wits := wits.push bRel
          let batchObj := Json.mkObj [
            ("category", (rawOut.getObjVal? "category").toOption.getD Json.null),
            ("unconvertiblePrims", (rawOut.getObjVal? "unconvertiblePrims").toOption.getD Json.null),
            ("check", (rawOut.getObjVal? "check").toOption.getD Json.null)
          ]
          let (finalBatch, leanJ0, cmp0, rsn0?) :=
            match validateBatchField batchObj with
            | .error errMsg =>
              (Json.null, mkJudgment "unknown" (Json.str errMsg), "mismatched", some "invalid or missing batch verdict")
            | .ok () =>
              let cat := (batchObj.getObjValAs? String "category").toOption.getD ""
              let chk := (batchObj.getObjVal? "check").toOption.getD Json.null
              let leanFromChk :=
                if chk == Json.null then
                  mkJudgment "outOfScope" ((rawOut.getObjVal? "reasons").toOption.getD (Json.arr #[]))
                else
                  mkJudgment
                    ((chk.getObjValAs? String "status").toOption.getD "unknown")
                    ((chk.getObjVal? "reason").toOption.getD Json.null)
                    ((chk.getObjVal? "code").toOption.getD Json.null)
                    ((chk.getObjVal? "location").toOption.getD Json.null)
              let leanSt := (leanFromChk.getObjValAs? String "status").toOption.getD "unknown"
              let fixed? := subExpMap[rkCanon]?
              let proofIncomp := proofVal != Json.null && (proofVal.getObjValAs? String "status").toOption != some "complete"
              let (cStr, r?) :=
                if proofIncomp then
                  ("mismatched", (proofVal.getObjValAs? String "reason").toOption)
                else if batchReason?.isSome then
                  ("mismatched", batchReason?)
                else if (cat == "matched" || cat == "tailMatchNormalized") && leanSt == "accepted" && fixed?.isNone then
                  ("matched", none)
                else if (cat == "lazyRestriction" || cat == "outOfScope" || cat == "unconverted") &&
                        fixed?.isSome &&
                        (fixed?.get!.getObjValAs? String "comparison").toOption == some "notComparable" &&
                        (fixed?.get!.getObjVal? "batch").toOption.map canonical == some (canonical batchObj) &&
                        leanSt != "unknown" then
                  ("notComparable", some cat)
                else
                  ("mismatched", some s!"unexpected batch verdict for {cat}")
              let lj := if batchReason?.isSome || proofIncomp then
                mkJudgment "unknown" (match r? with | some s => Json.str s | none => Json.null)
              else leanFromChk
              (batchObj, lj, cStr, r?)
          let (finalProof, finalLean, finalCmp, finalRsn?) :=
            if proofVal == Json.null && (rkKind == "definition" || rkKind == "implementation") then
              let r := rsn0?.getD "missing proof run"
              let st := (leanJ0.getObjValAs? String "status").toOption.getD ""
              let lj := if st == "accepted" || st == "rejected" then mkJudgment "unknown" (Json.str r) else leanJ0
              (emptyAssessment r false, lj, "mismatched", some r)
            else (proofVal, leanJ0, cmp0, rsn0?)
          allRows := allRows.push (Json.mkObj [
            ("key", srk), ("rust", mkJudgment "accepted"), ("lean", finalLean),
            ("batch", finalBatch), ("proof", finalProof),
            ("comparison", Json.str finalCmp),
            ("reason", match finalRsn? with | some r => Json.str r | none => Json.null),
            ("witnesses", toJson (dedupStrings wits))
          ])
        | none =>
          if let some bRel := batchRel? then wits := wits.push bRel
          let r := batchReason?.getD "batch outcome missing"
          let pVal := if proofVal == Json.null && (rkKind == "definition" || rkKind == "implementation")
            then emptyAssessment r false else proofVal
          allRows := allRows.push (Json.mkObj [
            ("key", srk), ("rust", mkJudgment "accepted"), ("lean", mkJudgment "unknown" (Json.str r)),
            ("batch", Json.null), ("proof", pVal), ("comparison", Json.str "mismatched"),
            ("reason", Json.str r), ("witnesses", toJson (dedupStrings wits))
          ])

      -- Emit any unexpected leftover batch outcomes not in planned rowKeys so key verification fails
      for ((bk, bn), rawOut) in batchChecks.toArray do
        if !consumedBatch.contains (bk, bn) then
          let unexpKey := Json.mkObj [
            ("group", Json.str g), ("input", Json.str n),
            ("kind", Json.str bk), ("name", Json.str bn)
          ]
          let mut uwits : Array String := #[scopeRel]
          if let some bRel := batchRel? then uwits := uwits.push bRel
          allRows := allRows.push (Json.mkObj [
            ("key", unexpKey),
            ("rust", mkJudgment "accepted"),
            ("lean", mkJudgment "unknown" rawOut),
            ("batch", Json.null),
            ("proof", Json.null),
            ("comparison", Json.str "mismatched"),
            ("reason", Json.str s!"unexpected batch outcome ({bk}, {bn}) not in planned rowKeys"),
            ("witnesses", toJson (dedupStrings uwits))
          ])

  -- Verify all rows against `formal-surface-expectations.json`
  let invPaths ← collectInventoryPaths outDir outDir
  let unitExp ← IO.ofExcept (filterExpectationsForRowKeys allExpectations allRowKeys)
  let verifyRes := verifyComparisonRows "surface-all" allRowKeys unitExp allRows invPaths
  let (passed, gateErr, cmpCountsJson) := match verifyRes with
    | .ok cnts => (true, "", toJson cnts)
    | .error msg => (false, msg, Json.null)

  let batchCountsObj := Json.mkObj (batchCountsAcc.toList.map fun (k, v) => (k, toJson v))
  let reportJson := Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("passed", Json.bool passed),
    ("gateError", Json.str gateErr),
    ("inputCount", toJson inputOutcomes.size),
    ("rowCount", toJson allRows.size),
    ("inputs", Json.arr inputOutcomes),
    ("counts", batchCountsObj),
    ("comparisonCounts", cmpCountsJson),
    ("productionCounts", Json.mkObj [
      ("initial", toJson prodInitial),
      ("rechecked", toJson prodRechecked)
    ]),
    ("proofRuns", Json.arr allProofRuns),
    ("rows", Json.arr allRows)
  ]
  writePretty (outDir / "surface-report.json") reportJson
  if !passed then
    throw (IO.userError s!"surface-all: comparison verification failed: {gateErr}")
  IO.println s!"surface-all: passed (inputs={inputOutcomes.size}, rows={allRows.size})"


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

/-- `surface-all` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot := (cliGetOpt args "--formal-root").map System.FilePath.mk |>.getD roots.formal
  let b ← cliReqPathOpt args "--bundle"
  let expP := (cliGetOpt args "--expectations").map System.FilePath.mk |>.getD (fRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
  let s ← cliReqPathOpt args "--solver"
  let o ← cliReqPathOpt args "--output"
  let firstIdx ← cliOptNatNonNegStrict args "--first" 0
  let lastIdx? ← cliOptNatMaybeStrict args "--last"
  let steps ← cliOptNatStrict args "--proof-steps" 100000
  let mult ← cliOptNatStrict args "--proof-multiplier" 10
  let maxR ← cliOptNatStrict args "--max-rounds" 2
  let perCall ← cliOptNatStrict args "--per-case-timeout" 60
  let fk? ← match cliGetOpt args "--filter-keys" with
    | none => pure none
    | some p => do
      let txt ← IO.FS.readFile (System.FilePath.mk p)
      let mut set : Std.HashSet String := {}
      for line in txt.splitOn "\n" do
        let tr := line.trimAscii.toString
        if !tr.isEmpty then set := set.insert tr
      pure (some set)
  let bins := FormalSuite.Exchange.Group3Standalone.mkSixToolBins roots
  let exBins : FormalSuite.Proof.SurfaceExchange.BinPaths := {
    formalRoot := fRoot
    surfaceCheck := bins.surfaceCheck
    surfaceCheckAll := bins.surfaceCheckAll
    solver := s
  }
  runSurfaceAllPart exBins b expP o firstIdx lastIdx? fk? steps mult maxR perCall (!cliHasFlag args "--no-production")
  return 0

end FormalSuite.Proof.SurfacePart
