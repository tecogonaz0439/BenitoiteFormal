/-
Full Lean 4 implementation of the `named-final` aggregation stage.

Verifies:
1. `batch2/{op, failure, character}` against all six Lean tools (`checkBatch2Feature`) plus
   the failure-directory check (`checkBatch2Failure`, including the two `NoFail` negative
   mutations) and `batch2Character` definition counts.
2. Staged `batch3/{k3, k4, m1, t3}-exchange-results.json` (when staged reports are enabled).
3. Routing (`checkRepoRelativeRouting`) across all `named-programs` inputs against
   `routing-manifest.json`, `discoverGolden` on `processor/crates/benitoite-cli/testdata`,
   and `random-0..999.bnt`.
4. `checkCoverageExports` on `named-`, `named-all-`, and `future-` corpora (each manifest entry
   at the current coverage version, with distinct boundary names as many as its boundary cases).
5. `checkWidth` on `desugar/width-smoke` (the manifest's inputs and definition counts, the
   current exchange versions, all six tools).
6. The full program inventory check against `exchange-manifest.json`, P1 outside
   classification, staged `p1-scope` (including `scoped-hashes.json`), staged program reports
   (`program-desugar`, `program-builtins`, `program-coverage`, `surface-all` counts via
   `checkProgramSurfaceCounts` & standard body checks), `checkSpecialRejections`
   (3 mutations), and `checkProgramRejections` (6 hole/pipe mutations).
7. Independent `named-corpus.json` `coverageDiff` (as many cases as the manifest's `named-`
   coverage export, which `namedCoverageCases` must equal), `checkExtensiblePackage` (the
   catalog's extensible standard types by qualified name, and 5 `coverageView` omission
   mutations), `checkNamedRejections` (6 named call mutations),
   and staged `allCoverageReport` / `futureCoverageReport`.
8. Full `formal-surface-expectations.json` validation against every `named-programs`
   excluded and P1-outside input plus canonical `expectedDiffSha256`.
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
import FormalSuite.Exchange.Group3Programs
import FormalCore.CliArgs
import FormalCore.Surface.ExpectationScope

namespace FormalSuite.Exchange.NamedFinal
open FormalCore.CliArgs
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Json.Stream
open FormalCore.Repo.Roots
open FormalCore.Sys.Process
open FormalSuite.Exchange.P1Scope
open FormalSuite.Exchange.Expectations

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def runTool (exe : System.FilePath) (args : Array String) (reportPath : System.FilePath)
    (expectedExits : List Nat := [0]) (timeoutSec : Nat := 120) : IO (Nat × Option Json × String) := do
  if let some p := reportPath.parent then IO.FS.createDirAll p
  let res ← runTimed {
    cmd := exe.toString
    args := args.push reportPath.toString
    timeoutSec := some timeoutSec
  }
  let logText := res.stdout ++ res.stderr
  IO.FS.writeFile (System.FilePath.mk (reportPath.toString ++ ".log")) logText
  if res.timedOut || !expectedExits.contains res.exitCode then
    throw (IO.userError s!"{exe.fileName.getD exe.toString}: expected exit in {expectedExits}, got {res.exitCode}: {logText}")
  let rep? ← if (← reportPath.pathExists) then some <$> readFileStrict reportPath else pure none
  return (res.exitCode, rep?, logText)

private def writeSingleStream (dst : System.FilePath) (hdr : StreamHeader) (rawElem : ByteArray) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  let h ← IO.FS.Handle.mk dst .write
  h.putStr "{"
  for (k, v) in hdr.fields do
    h.putStr (Json.compress (.str k) ++ ":" ++ Json.compress v ++ ",")
  h.putStr "\"inputs\":["
  h.write rawElem
  h.putStr "]}\n"
  h.flush

/-! ## 1. `batch2` checks (Rust-output comparison, failure-directory check, `batch2Character`) -/

private def checkBatch2Feature (binDir featDir workDir : System.FilePath) (feat : String) : IO Json := do
  IO.FS.createDirAll workDir
  let cP := featDir / "corpus.json"
  let bP := featDir / "builtins.json"
  let sP := featDir / "stdlib.json"
  let covP := featDir / "coverage.json"
  let cpP := featDir / "coverage-program.json"
  let cDoc ← readFileStrict cP
  let bDoc ← readFileStrict bP
  let sDoc ← readFileStrict sP
  let covDoc ← readFileStrict covP
  let cpDoc ← readFileStrict cpP
  let cVer ← IO.ofExcept (exchangeVersionForRole "corpus")
  let tVer ← IO.ofExcept (exchangeVersionForRole "table")
  let covVer ← IO.ofExcept (exchangeVersionForRole "coverage")
  let cpVer ← IO.ofExcept (exchangeVersionForRole "coverage-program")
  for (lbl, doc, expV) in [("corpus", cDoc, cVer), ("builtins", bDoc, tVer), ("stdlib", sDoc, tVer),
                           ("coverage", covDoc, covVer), ("coverage-program", cpDoc, cpVer)] do
    if (doc.getObjValAs? Nat "version").toOption != some expV then
      throw (IO.userError s!"batch2/{feat}/{lbl}: expected version {expV}")
  let cInps ← IO.ofExcept (reqArr cDoc "inputs" s!"batch2/{feat}")
  let activeInps := cInps.filter fun i =>
    match i.getObjVal? "excluded" with | .ok (.arr xs) => xs.isEmpty | _ => true
  let hasDefs := activeInps.any fun i =>
    match i.getObjVal? "definitions" with | .ok (.arr xs) => !xs.isEmpty | _ => false
  if activeInps.isEmpty || !hasDefs then
    throw (IO.userError s!"batch2/{feat}: corpus must contain active definitions")

  -- desugarDiff
  let (_, ddRep?, _) ← runTool (binDir / "desugarDiff") #[cP.toString, bP.toString, sP.toString] (workDir / "desugar.json")
  let ddRep := ddRep?.getD Json.null
  if (ddRep.getObjVal? "mismatches").toOption != some (Json.arr #[]) then
    throw (IO.userError s!"batch2/{feat}: desugarDiff mismatches")
  -- builtinCheck
  let (_, biRep?, _) ← runTool (binDir / "builtinCheck") #[cP.toString, bP.toString, sP.toString] (workDir / "builtins.json")
  let biRep := biRep?.getD Json.null
  if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) then
    throw (IO.userError s!"batch2/{feat}: builtinCheck errors")
  -- coverageDiff
  let (_, cdRep?, _) ← runTool (binDir / "coverageDiff") #[covP.toString] (workDir / "coverage.json")
  let cdRep := cdRep?.getD Json.null
  if (cdRep.getObjValAs? Nat "matched").toOption.getD 0 == 0 ||
     (cdRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
     (cdRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError s!"batch2/{feat}: coverageDiff failed")
  -- coverageProgramDiff
  let (_, cpRep?, _) ← runTool (binDir / "coverageProgramDiff") #[cpP.toString, bP.toString] (workDir / "coverage-program.json")
  let cpRep := cpRep?.getD Json.null
  if (cpRep.getObjValAs? Nat "matched").toOption.getD 0 == 0 ||
     (cpRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
     (cpRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError s!"batch2/{feat}: coverageProgramDiff failed")
  -- surfaceCheck per active input
  for inp in activeInps do
    let g ← IO.ofExcept (reqStr inp "group" s!"batch2/{feat}")
    let n ← IO.ofExcept (reqStr inp "name" s!"batch2/{feat}")
    if g != "golden" then throw (IO.userError s!"batch2/{feat}: expected group golden, got {g}")
    let (_, scRep?, _) ← runTool (binDir / "surfaceCheck") #[cP.toString, bP.toString, sP.toString, g, n] (workDir / s!"surface-{n}.json")
    let scRep := scRep?.getD Json.null
    if canonical ((scRep.getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
      throw (IO.userError s!"batch2/{feat}/{n}: surfaceCheck not ok")
  -- surfaceCheckAll
  let (_, saRep?, _) ← runTool (binDir / "surfaceCheckAll") #[cP.toString, bP.toString, sP.toString] (workDir / "surface-all.json")
  let saRep := saRep?.getD Json.null
  let cnts ← IO.ofExcept (reqField saRep "counts" s!"batch2/{feat}.sa")
  let saMatched ← IO.ofExcept (reqNat cnts "matched" s!"batch2/{feat}.sa")
  if saMatched == 0 then throw (IO.userError s!"batch2/{feat}: surfaceCheckAll matched=0")
  for k in ["mismatched", "preparationFailure", "outOfScope", "lazyRestriction", "tailMatchNormalized"] do
    if (cnts.getObjValAs? Nat k).toOption != some 0 then
      throw (IO.userError s!"batch2/{feat}: surfaceCheckAll {k} != 0")
  return Json.mkObj [
    ("feature", Json.str feat),
    ("inputs", toJson activeInps.size),
    ("surfaceMatched", toJson saMatched),
    ("coverageMatched", (cdRep.getObjVal? "matched").toOption.getD Json.null),
    ("coverageProgramMatched", (cpRep.getObjVal? "matched").toOption.getD Json.null)
  ]

private def checkBatch2Failure (binDir failDir workDir : System.FilePath) (manifest : Json) : IO Json := do
  IO.FS.createDirAll workDir
  let mf ← IO.ofExcept (reqField manifest "batch2Failure" "manifest")
  let expDefs ← IO.ofExcept (reqField mf "definitions" "batch2Failure")
  let expRestRsn ← IO.ofExcept (reqStr mf "restViolation" "batch2Failure")
  let expRestPath ← IO.ofExcept (reqField mf "restViolationPath" "batch2Failure")
  let cDoc ← readFileStrict (failDir / "corpus.json")
  let covDoc ← readFileStrict (failDir / "coverage.json")
  let cpDoc ← readFileStrict (failDir / "coverage-program.json")
  let cInps ← IO.ofExcept (reqArr cDoc "inputs" "batch2/failure")
  let mut defPairs : List (String × Json) := []
  let mut totalDefs : Nat := 0
  for inp in cInps do
    let nm ← IO.ofExcept (reqStr inp "name" "batch2/failure")
    let ds ← IO.ofExcept (reqArr inp "definitions" "batch2/failure")
    defPairs := defPairs ++ [(nm, toJson ds.size)]
    totalDefs := totalDefs + ds.size
  if canonical (Json.mkObj defPairs) != canonical expDefs then
    throw (IO.userError "batch2/failure: definition counts differ from manifest")
  -- Check generic Fail[E] and String failure effects
  let genEff ← IO.ofExcept ((← IO.ofExcept (reqArr cInps[0]! "definitions" "f0"))[0]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") >>= (·.getObjVal? "header") >>= (·.getObjVal? "eff"))
  let expGenEff := Json.arr #[Json.mkObj [("kind", Json.str "fail"), ("error", Json.mkObj [("tvar", Json.mkObj [("index", toJson (1 : Nat))])])]]
  if canonical genEff != canonical expGenEff then
    throw (IO.userError "batch2/failure: generic Fail[E] effect mismatch")
  let expFailEff := Json.arr #[Json.mkObj [("kind", Json.str "fail"), ("error", Json.mkObj [("base", Json.mkObj [("name", Json.str "String")])])]]
  let covEff ← IO.ofExcept ((← IO.ofExcept (reqArr covDoc "cases" "cov"))[0]!.getObjVal? "ty" >>= (·.getObjVal? "eff"))
  if canonical covEff != canonical expFailEff then
    throw (IO.userError "batch2/failure: coverage Fail[String] mismatch")
  let cpEff ← IO.ofExcept ((← IO.ofExcept (reqArr (← IO.ofExcept (reqArr cpDoc "inputs" "cp"))[0]! "matches" "cp"))[0]!.getObjVal? "scrutineeTy" >>= (·.getObjVal? "fn") >>= (·.getObjVal? "eff"))
  if canonical cpEff != canonical expFailEff then
    throw (IO.userError "batch2/failure: coverage-program Fail[String] mismatch")
  -- Check failure-nofail & source correspondence
  let some nfIdx := cInps.findIdx? (fun i => (i.getObjValAs? String "name").toOption == some "failure-nofail")
    | throw (IO.userError "batch2/failure: missing failure-nofail")
  let nfHdr ← IO.ofExcept ((← IO.ofExcept (reqArr cInps[nfIdx]! "definitions" "nf"))[0]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") >>= (·.getObjVal? "header"))
  if canonical ((nfHdr.getObjVal? "effParams").toOption.getD Json.null) != canonical (Json.arr #[Json.mkObj [("noFail", Json.bool true)]]) then
    throw (IO.userError "batch2/failure: failure-nofail effParams != [{noFail: true}]")
  let nfSrc ← IO.FS.readFile (failDir / "failure-nofail.bnt")
  let nfRejSrc ← IO.FS.readFile (failDir / "failure-nofail-rejected.bnt")
  if nfRejSrc != nfSrc.replace "uses Failure.Fail[String], Rest" "uses Rest" then
    throw (IO.userError "batch2/failure: failure-nofail-rejected.bnt mismatch")

  -- Mutation 1: drop Fail from param eff & set noFail=false on both surface and core -> exit 1
  let mutInps1 := cInps.map fun inp =>
    if (inp.getObjValAs? String "name").toOption != some "failure-nofail" then inp
    else
      let defs := (inp.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
      let d0 := defs[0]!
      let sc := (d0.getObjVal? "scope").toOption.getD Json.null
      let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
      let patchSide (side : Json) : Json :=
        let h := (side.getObjVal? "header").toOption.getD Json.null
        let ps := (h.getObjVal? "params" >>= (·.getArr?)).toOption.getD #[]
        let p0 := ps[0]!
        let fn0 := (p0.getObjVal? "fn").toOption.getD Json.null
        let p0' := p0.setObjVal! "fn" (fn0.setObjVal! "eff" (Json.arr #[Json.mkObj [("rho", Json.mkObj [("index", toJson (0 : Nat))])]]))
        let h' := (h.setObjVal! "params" (Json.arr (ps.set! 0 p0'))).setObjVal! "effParams" (Json.arr #[Json.mkObj [("noFail", Json.bool false)]])
        side.setObjVal! "header" h'
      let inSc' := (inSc.setObjVal! "surface" (patchSide ((inSc.getObjVal? "surface").toOption.getD Json.null)))
                    |>.setObjVal! "core" (patchSide ((inSc.getObjVal? "core").toOption.getD Json.null))
      let d0' := d0.setObjVal! "scope" (sc.setObjVal! "inScope" inSc')
      inp.setObjVal! "definitions" (Json.arr (defs.set! 0 d0'))
  let negP1 := workDir / "neg-nofail-corpus.json"
  writePretty negP1 (cDoc.setObjVal! "inputs" (Json.arr mutInps1))
  let (_, negRep1?, _) ← runTool (binDir / "surfaceCheck")
    #[negP1.toString, (failDir / "builtins.json").toString, (failDir / "stdlib.json").toString, "golden", "failure-nofail"]
    (workDir / "neg-nofail-report.json") [1]
  let negRep1 := negRep1?.getD Json.null
  let gotRsn ← IO.ofExcept (negRep1.getObjVal? "result" >>= (·.getObjVal? "error") >>= (·.getObjValAs? String "reason"))
  let gotPath ← IO.ofExcept (negRep1.getObjVal? "result" >>= (·.getObjVal? "error") >>= (·.getObjVal? "path"))
  if gotRsn != expRestRsn || canonical gotPath != canonical expRestPath then
    throw (IO.userError s!"batch2/failure: NoFail mutation error mismatch: reason={gotRsn}, path={canonical gotPath}")

  -- Mutation 2: surface noFail=false only -> exit 2 + "NoFail signature mismatch"
  let mutInps2 := cInps.map fun inp =>
    if (inp.getObjValAs? String "name").toOption != some "failure-nofail" then inp
    else
      let defs := (inp.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]
      let d0 := defs[0]!
      let sc := (d0.getObjVal? "scope").toOption.getD Json.null
      let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
      let surf := (inSc.getObjVal? "surface").toOption.getD Json.null
      let h := (surf.getObjVal? "header").toOption.getD Json.null
      let h' := h.setObjVal! "effParams" (Json.arr #[Json.mkObj [("noFail", Json.bool false)]])
      let d0' := d0.setObjVal! "scope" (sc.setObjVal! "inScope" (inSc.setObjVal! "surface" (surf.setObjVal! "header" h')))
      inp.setObjVal! "definitions" (Json.arr (defs.set! 0 d0'))
  let negP2 := workDir / "malformed-nofail-corpus.json"
  writePretty negP2 (cDoc.setObjVal! "inputs" (Json.arr mutInps2))
  let (_, _, negLog2) ← runTool (binDir / "surfaceCheck")
    #[negP2.toString, (failDir / "builtins.json").toString, (failDir / "stdlib.json").toString, "golden", "failure-nofail"]
    (workDir / "malformed-nofail-report.json") [2]
  if !hasSubstr negLog2 "NoFail signature mismatch" then
    throw (IO.userError "batch2/failure: expected 'NoFail signature mismatch' on exit 2")

  return Json.mkObj [
    ("definitions", Json.mkObj defPairs),
    ("totalDefinitions", toJson totalDefs),
    ("restViolation", Json.str gotRsn),
    ("restViolationPath", gotPath),
    ("signatureMismatchExit", toJson (2 : Nat))
  ]

/-! ## 2. Golden discovery & routing verification (`checkRepoRelativeRouting`) -/

private partial def discoverGoldenRec (cliRoot cur : System.FilePath) : IO (Std.HashSet String) := do
  let mut acc : Std.HashSet String := {}
  let rootPrefix := cliRoot.toString ++ "/"
  for entry in ← cur.readDir do
    let p := entry.path
    let nm := entry.fileName
    if (← p.isDir) then
      if nm.endsWith ".files" || nm.endsWith ".formatted" then continue
      let modeP := System.FilePath.mk (p.toString ++ ".mode")
      if (← modeP.pathExists) then
        let rel := if p.toString.startsWith rootPrefix then (p.toString.drop rootPrefix.length).toString else nm
        acc := acc.insert rel
      else
        let sub ← discoverGoldenRec cliRoot p
        for k in sub.toArray do acc := acc.insert k
    else if nm.endsWith ".bnt" then
      let rel := if p.toString.startsWith rootPrefix then (p.toString.drop rootPrefix.length).toString else nm
      acc := acc.insert rel
  return acc

private def checkRepoRelativeRouting (name : String) (excl : Array Json) : Except String Unit := do
  for r in excl do
    let s ← r.getStr?
    if s.startsWith "entry: NoMainFile { dir: \"" && s.endsWith "\" }" then
      let inner := (s.drop 25).toString
      let quoted := (inner.dropEnd 2).toString
      let dirVal ← parseStrict quoted
      let dirStr ← dirVal.getStr?
      let expected := "crates/benitoite-cli/" ++ name
      if dirStr != expected then
        throw s!"{name}: NoMainFile dir '{dirStr}' != repository-relative '{expected}'"

/-! ## Manifest and catalog consistency (pure, checked by the `#guard`s below) -/

/-- Whether the names are pairwise distinct. -/
def distinctNames (names : Array String) : Bool :=
  (names.foldl (init := ({} : Std.HashSet String)) (·.insert ·)).size == names.size

/-- One `coverageExports` entry of the manifest on its own: its version is the
    current version of the independent coverage document, and its boundary
    names are distinct and as many as its `boundaryCases`. Returns
    `(boundaryCases, randomCases, boundaryNames)`. -/
def coverageExportEntry (stem : String) (entry : Json) : Except String (Nat × Nat × Array String) := do
  let ctx := s!"coverageExports.{stem}"
  let ver ← reqNat entry "version" ctx
  let covVer ← exchangeVersionForRole "coverage"
  if ver != covVer then
    throw s!"{ctx}: version {ver} != exchange coverage version {covVer}"
  let bCases ← reqNat entry "boundaryCases" ctx
  let rCases ← reqNat entry "randomCases" ctx
  let bNames ← (← reqArr entry "boundaryNames" ctx).mapM (·.getStr?)
  if !distinctNames bNames then
    throw s!"{ctx}: duplicate boundary name"
  if bNames.size != bCases then
    throw s!"{ctx}: {bNames.size} boundary names != boundaryCases {bCases}"
  return (bCases, rCases, bNames)

/-- The manifest's `namedCoverageCases` is the case count of its `named-`
    coverage export (boundary and random cases); the two must agree. -/
def namedCoverageCaseCount (manifest : Json) : Except String Nat := do
  let n ← reqNat manifest "namedCoverageCases" "manifest"
  let entry ← reqField (← reqField manifest "coverageExports" "manifest") "named-" "manifest.coverageExports"
  let (b, r, _) ← coverageExportEntry "named-" entry
  if n != b + r then
    throw s!"manifest namedCoverageCases {n} != coverageExports.named- boundaryCases + randomCases {b + r}"
  return n

/-- The versions the manifest's named corpus was made from
    (`namedVersions`) are the current ones: corpus, table, and the
    coverage document with program bindings (`coverage-program`).
    Returns the coverage version. -/
def namedVersionsCurrent (nv : Json) : Except String Nat := do
  let cVer ← reqNat nv "corpus" "namedVersions"
  let tVer ← reqNat nv "table" "namedVersions"
  let covVer ← reqNat nv "coverage" "namedVersions"
  if cVer != Benitoite.Exchange.Refined.corpusVersion then
    throw s!"named-final: manifest namedVersions.corpus {cVer} != exchange corpus version {Benitoite.Exchange.Refined.corpusVersion}"
  if tVer != Benitoite.Exchange.Refined.tableVersion then
    throw s!"named-final: manifest namedVersions.table {tVer} != exchange table version {Benitoite.Exchange.Refined.tableVersion}"
  let cpVer ← exchangeVersionForRole "coverage-program"
  if covVer != cpVer then
    throw s!"named-final: manifest namedVersions.coverage {covVer} != exchange coverage-program version {cpVer}"
  return covVer

/-- The documents of `width-smoke` are at the current versions: the corpus,
    the two tables, and the coverage document with program bindings (it is
    read by `coverageProgramDiff`). -/
def widthVersionsCurrent (cDoc bDoc sDoc covDoc : Json) : Except String Unit := do
  let ver (doc : Json) := (doc.getObjValAs? Nat "version").toOption
  if ver cDoc != some Benitoite.Exchange.Refined.corpusVersion then
    throw s!"width-smoke: corpus version != {Benitoite.Exchange.Refined.corpusVersion}"
  for (lbl, doc) in [("builtins", bDoc), ("stdlib", sDoc)] do
    if ver doc != some Benitoite.Exchange.Refined.tableVersion then
      throw s!"width-smoke/{lbl}: version != {Benitoite.Exchange.Refined.tableVersion}"
  let cpVer ← exchangeVersionForRole "coverage-program"
  if ver covDoc != some cpVer then
    throw s!"width-smoke/coverage: version != {cpVer}"

/-- The extensible standard data types a dependency's `match` must cover
    with `case _ ->`, by qualified catalog name and whether each is a record. -/
def expectedExtensibleStd : Array (String × Bool) := #[
  ("Benitoite.IOErrorKind.IOErrorKind", false), ("Benitoite.NetworkErrorKind.NetworkErrorKind", false),
  ("Benitoite.Json.ParseError", true), ("Benitoite.String.PatternErrorReason", false),
  ("Benitoite.String.PatternError", true), ("Benitoite.Csv.ParseError", true),
  ("Benitoite.Json.Codec.ConversionError", true)
]

/-- The extensible data types of the standard catalog (`data` entries with
    `extensible: true`): every one in the package `stdlib`, their qualified
    names distinct, and as a set exactly `expectedExtensibleStd` (qualified
    name and record kind; the catalog's order does not matter). Returns
    their qualified names in catalog order. -/
def extensibleStdNames (catData : Array Json) : Except String (Array String) := do
  let extStd := catData.filter fun d => (d.getObjValAs? Bool "extensible").toOption == some true
  let mut got : Array (String × Bool) := #[]
  for d in extStd do
    let nm ← reqStr d "name" "catalog extensible data"
    if (d.getObjValAs? String "package").toOption != some "stdlib" then
      throw s!"extensible-package: {nm} package != stdlib"
    got := got.push (nm, (d.getObjValAs? Bool "isRecord").toOption.getD false)
  let names := got.map (·.1)
  if !distinctNames names then
    throw "extensible-package: duplicate extensible standard data name in catalog"
  let lt (a b : String × Bool) : Bool := a.1 < b.1 || (a.1 == b.1 && !a.2 && b.2)
  if got.qsort lt != expectedExtensibleStd.qsort lt then
    throw "extensible-package: seven extensible standard failure types differ"
  return names

/-- A coverage view (a set of data names on both sides: the processor keeps
    it ordered by binding number, the checker reads it as a predicate on
    data names) holds exactly the distinct `expected` names, in any order
    and without repeats. -/
def coverageViewIs (what : String) (got expected : Array String) : Except String Unit := do
  if !distinctNames expected then
    throw s!"extensible-package: {what}: duplicate expected name"
  if got.qsort (· < ·) != expected.qsort (· < ·) then
    throw s!"extensible-package: {what} coverageView mismatch"

private def isOk (r : Except String α) : Bool := match r with | .ok _ => true | .error _ => false
private def errorIs (r : Except String α) (m : String) : Bool :=
  match r with | .ok _ => false | .error e => e == m

private def coverageEntryJson (ver bCases rCases : Nat) (names : List String) : Json :=
  Json.mkObj [("version", toJson ver), ("boundaryCases", toJson bCases),
    ("randomCases", toJson rCases), ("seedXor", toJson (0 : Nat)),
    ("boundaryNames", toJson names)]

-- The current shapes are accepted.
#guard isOk (coverageExportEntry "named-" (coverageEntryJson 8 2 0 ["a", "b"]))
#guard isOk (namedCoverageCaseCount (Json.mkObj [("namedCoverageCases", toJson (2 : Nat)),
  ("coverageExports", Json.mkObj [("named-", coverageEntryJson 8 2 0 ["a", "b"])])]))
#guard isOk (namedVersionsCurrent (Json.mkObj [("corpus", toJson (29 : Nat)), ("table", toJson (10 : Nat)), ("coverage", toJson (9 : Nat))]))
#guard isOk (widthVersionsCurrent (Json.mkObj [("version", toJson (29 : Nat))]) (Json.mkObj [("version", toJson (10 : Nat))])
  (Json.mkObj [("version", toJson (10 : Nat))]) (Json.mkObj [("version", toJson (9 : Nat))]))
-- A coverage export at another version, with a repeated or a missing boundary name.
#guard !isOk (coverageExportEntry "named-" (coverageEntryJson 9 2 0 ["a", "b"]))
#guard !isOk (coverageExportEntry "named-" (coverageEntryJson 8 2 0 ["a", "a"]))
#guard !isOk (coverageExportEntry "named-" (coverageEntryJson 8 3 0 ["a", "b"]))
-- `namedCoverageCases` that differs from the `named-` export's cases.
#guard !isOk (namedCoverageCaseCount (Json.mkObj [("namedCoverageCases", toJson (3 : Nat)),
  ("coverageExports", Json.mkObj [("named-", coverageEntryJson 8 2 0 ["a", "b"])])]))
-- Versions that are not the current ones.
#guard !isOk (namedVersionsCurrent (Json.mkObj [("corpus", toJson (29 : Nat)), ("table", toJson (10 : Nat)), ("coverage", toJson (8 : Nat))]))
#guard !isOk (namedVersionsCurrent (Json.mkObj [("corpus", toJson (29 : Nat)), ("table", toJson (9 : Nat)), ("coverage", toJson (9 : Nat))]))
#guard !isOk (widthVersionsCurrent (Json.mkObj [("version", toJson (29 : Nat))]) (Json.mkObj [("version", toJson (9 : Nat))])
  (Json.mkObj [("version", toJson (10 : Nat))]) (Json.mkObj [("version", toJson (9 : Nat))]))
#guard !isOk (widthVersionsCurrent (Json.mkObj [("version", toJson (29 : Nat))]) (Json.mkObj [("version", toJson (10 : Nat))])
  (Json.mkObj [("version", toJson (10 : Nat))]) (Json.mkObj [("version", toJson (8 : Nat))]))

private def catalogEntry (name : String) (isRecord : Bool) (package : String := "stdlib") : Json :=
  Json.mkObj [("name", toJson name), ("isRecord", toJson isRecord),
    ("package", toJson package), ("extensible", toJson true)]

private def currentCatalog : Array Json :=
  (expectedExtensibleStd.map fun (n, r) => catalogEntry n r).push
    (Json.mkObj [("name", toJson "Benitoite.Option.Option"), ("extensible", toJson false)])

-- The seven types in another order, and a view in another order, are accepted.
#guard isOk (extensibleStdNames currentCatalog.reverse)
#guard isOk (coverageViewIs "view" (expectedExtensibleStd.map (·.1)).reverse (expectedExtensibleStd.map (·.1)))
-- A type outside `stdlib`, a repeated name, a record kind changed, a type
-- missing; a view with a repeat or a missing name.
#guard !isOk (extensibleStdNames (currentCatalog.set! 2 (catalogEntry "Benitoite.Json.ParseError" true "package:Dep")))
#guard !isOk (extensibleStdNames (currentCatalog.set! 5 (catalogEntry "Benitoite.Json.ParseError" true)))
-- The repeated name is refused by its own check, before the set comparison.
#guard errorIs (extensibleStdNames (currentCatalog.set! 5 (catalogEntry "Benitoite.Json.ParseError" true)))
  "extensible-package: duplicate extensible standard data name in catalog"
#guard !isOk (extensibleStdNames (currentCatalog.set! 4 (catalogEntry "Benitoite.String.PatternError" false)))
#guard !isOk (extensibleStdNames (currentCatalog.eraseIdx! 3))
#guard !isOk (coverageViewIs "view" ((expectedExtensibleStd.map (·.1)).set! 0 "Benitoite.Json.ParseError") (expectedExtensibleStd.map (·.1)))
#guard !isOk (coverageViewIs "view" ((expectedExtensibleStd.map (·.1)).pop) (expectedExtensibleStd.map (·.1)))
#guard !isOk (coverageViewIs "view" #["a", "a"] #["a", "a"])

/-! ## 3. Independent coverage exports verification (`checkCoverageExports`) -/

private def checkCoverageExports (coverageDir : System.FilePath) (manifest : Json) : IO Json := do
  let expObj ← IO.ofExcept (reqField manifest "coverageExports" "manifest")
  let entries ← match expObj with | .obj kvs => pure kvs.toList | _ => throw (IO.userError "coverageExports must be object")
  let mut summaryPairs : List (String × Json) := []
  for (stem, entry) in entries do
    let path := coverageDir / s!"{stem}corpus.json"
    let namesRef ← IO.mkRef (#[] : Array String)
    let seenRef ← IO.mkRef ({} : Std.HashSet String)
    let hdr ← streamArrayFile path "cases" fun _ _ raw => do
      let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"{stem}: invalid UTF-8")
      let row ← IO.ofExcept (parseStrict txt)
      let nm ← IO.ofExcept (reqStr row "name" s!"{stem}case")
      if (← seenRef.get).contains nm then
        throw (IO.userError s!"{stem}coverage export: duplicate case {nm}")
      seenRef.modify (·.insert nm)
      namesRef.modify (·.push nm)
    for k in ["version", "boundaryCases", "randomCases", "seedXor"] do
      let expV ← IO.ofExcept (reqField entry k s!"coverageExports.{stem}")
      let gotV := hdr.get? k |>.getD Json.null
      if canonical gotV != canonical expV then
        throw (IO.userError s!"{stem}coverage export: header {k} mismatch ({canonical gotV} != {canonical expV})")
    let prefixStr := (entry.getObjValAs? String "randomPrefix").toOption.getD "random/"
    let (_, randCases, bNames) ← IO.ofExcept ((coverageExportEntry stem entry).mapError IO.userError)
    let mut expectedSet : Std.HashSet String := {}
    for bn in bNames do expectedSet := expectedSet.insert bn
    for seed in [:randCases] do expectedSet := expectedSet.insert s!"{prefixStr}{seed}"
    let actualSet ← seenRef.get
    if actualSet.size != expectedSet.size || actualSet.toArray.any (fun k => !expectedSet.contains k) then
      throw (IO.userError s!"{stem}coverage export: missing or unexpected cases (got {actualSet.size}, expected {expectedSet.size})")
    summaryPairs := summaryPairs ++ [(stem, toJson actualSet.size)]
  return Json.mkObj summaryPairs

/-! ## 4. `width-smoke` verification (`checkWidth`) -/

private def checkWidth (binDir desugarDir workDir : System.FilePath) (manifest : Json) : IO Json := do
  IO.FS.createDirAll workDir
  let expW ← IO.ofExcept (reqField manifest "width" "manifest")
  let wDir := desugarDir / "width-smoke"
  let cP := wDir / "corpus.json"
  let bP := wDir / "builtins.json"
  let sP := wDir / "stdlib-decls.json"
  let covP := wDir / "coverage.json"
  let cDoc ← readFileStrict cP
  let bDoc ← readFileStrict bP
  let sDoc ← readFileStrict sP
  IO.ofExcept ((widthVersionsCurrent cDoc bDoc sDoc (← readFileStrict covP)).mapError IO.userError)
  let cTbl ← IO.ofExcept (reqField cDoc "standardTable" "width corpus")
  for (lbl, doc) in [("builtins", bDoc), ("stdlib", sDoc)] do
    if canonical ((doc.getObjVal? "standardTable").toOption.getD Json.null) != canonical cTbl then
      throw (IO.userError s!"width-smoke/{lbl}: standardTable mismatch")
  let cInps ← IO.ofExcept (reqArr cDoc "inputs" "width corpus")
  let gotPairs := cInps.map fun i =>
    Json.arr #[Json.str ((i.getObjValAs? String "name").toOption.getD ""),
               toJson ((i.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[]).size]
  let expInps ← IO.ofExcept (reqArr expW "inputs" "manifest.width")
  if canonical (Json.arr gotPairs) != canonical (Json.arr expInps) then
    throw (IO.userError "width-smoke: inputs and definition counts differ from manifest")
  let mut totalDefs : Nat := 0
  for i in cInps do
    let nm ← IO.ofExcept (reqStr i "name" "width")
    if (i.getObjVal? "excluded").toOption != some (Json.arr #[]) then
      throw (IO.userError s!"width-smoke/{nm}: unexpected excluded")
    totalDefs := totalDefs + (← IO.ofExcept (reqArr i "definitions" "width")).size
    let (_, scRep?, _) ← runTool (binDir / "surfaceCheck") #[cP.toString, bP.toString, sP.toString, "golden", nm] (workDir / s!"{nm}-surface.json")
    if canonical (((scRep?.getD Json.null).getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
      throw (IO.userError s!"width-smoke/{nm}: surfaceCheck not ok")
  let (_, ddRep?, _) ← runTool (binDir / "desugarDiff") #[cP.toString, bP.toString, sP.toString] (workDir / "desugar.json")
  let gotDesugarDefs ← IO.ofExcept ((ddRep?.getD Json.null).getObjVal? "golden" >>= (·.getObjVal? "definitions"))
  if canonical gotDesugarDefs != canonical (← IO.ofExcept (reqField expW "desugarDefinitions" "manifest.width")) then
    throw (IO.userError "width-smoke: desugar definitions mismatch")
  let (_, biRep?, _) ← runTool (binDir / "builtinCheck") #[cP.toString, bP.toString, sP.toString] (workDir / "builtin.json")
  let biRep := biRep?.getD Json.null
  if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
     (biRep.getObjValAs? Nat "checkedInputs").toOption != some cInps.size then
    throw (IO.userError "width-smoke: builtinCheck mismatch")
  let (_, saRep?, _) ← runTool (binDir / "surfaceCheckAll") #[cP.toString, bP.toString, sP.toString] (workDir / "surface-all.json")
  let saRep := saRep?.getD Json.null
  let expSaCnts := Json.mkObj [
    ("matched", toJson totalDefs), ("tailMatchNormalized", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
    ("lazyRestriction", toJson (0 : Nat)), ("mismatched", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
  ]
  if canonical ((saRep.getObjVal? "counts").toOption.getD Json.null) != canonical expSaCnts ||
     (saRep.getObjVal? "preparationErrors").toOption != some (Json.arr #[]) then
    throw (IO.userError "width-smoke: surfaceCheckAll mismatch")
  let (_, cpRep?, _) ← runTool (binDir / "coverageProgramDiff") #[covP.toString, bP.toString] (workDir / "coverage.json") [1]
  let cpRep := cpRep?.getD Json.null
  for k in ["matched", "mismatched", "outOfScope", "fuelExhausted"] do
    if (cpRep.getObjValAs? Nat k).toOption != some 0 then
      throw (IO.userError s!"width-smoke: coverageProgramDiff {k} != 0")
  return Json.mkObj [("inputs", toJson cInps.size), ("definitions", toJson totalDefs), ("passed", Json.bool true)]

/-! ## 5. Contract mutation helpers (`checkSpecialRejections`, `checkProgramRejections`, `checkNamedRejections`) -/

private def mutationExpected (mode : String) : (String × Array Nat) :=
  match mode with
  | "hole-label" | "hole-position" | "hole-contract" => ("type or certificate check failed", #[0, 4, 1])
  | "pipe-label" | "pipe-position" => ("type or certificate check failed", #[0, 8, 1])
  | "method-user" => ("implementation declaration or body is invalid", #[1, 0])
  | "method-dictionary" => ("implementation declaration or body is invalid", #[1, 1])
  | "operation" => ("type or certificate check failed", #[0, 1, 1])
  | "label" | "position" => ("type or certificate check failed", #[0, 3, 1])
  | "hole" | "partial" => ("type or certificate check failed", #[0, 0, 1])
  | "inserted" => ("type or certificate check failed", #[0, 1, 1])
  | _ => ("", #[])

private def verifyMutationReport (mode : String) (rep : Json) : Except String Unit := do
  let (expRsn, expPath) := mutationExpected mode
  let expRes := Json.mkObj [
    ("ok", Json.bool false),
    ("error", Json.mkObj [("reason", Json.str expRsn), ("path", toJson expPath)])
  ]
  let gotRes ← reqField rep "result" s!"mutation/{mode}"
  if canonical gotRes != canonical expRes then
    throw s!"mutation/{mode}: expected {canonical expRes}, got {canonical gotRes}"

/-- First-match recursive JSON transform: transforms the first node where `f` returns `some newJ`. -/
private partial def mapFirstJson (f : Json → Option Json) (j : Json) : (Bool × Json) :=
  match f j with
  | some j' => (true, j')
  | none =>
    match j with
    | .arr xs =>
      let rec goArr (i : Nat) (acc : Array Json) : (Bool × Array Json) :=
        if h : i < xs.size then
          let (hit, v') := mapFirstJson f xs[i]
          if hit then (true, acc.push v' ++ xs.extract (i + 1) xs.size)
          else goArr (i + 1) (acc.push v')
        else (false, acc)
      let (hit, xs') := goArr 0 #[]
      (hit, .arr xs')
    | .obj kvs =>
      let pairs := kvs.toList
      let rec goObj : List (String × Json) → (Bool × List (String × Json))
        | [] => (false, [])
        | (k, v) :: rest =>
          let (hit, v') := mapFirstJson f v
          if hit then (true, (k, v') :: rest)
          else
            let (hitR, rest') := goObj rest
            (hitR, (k, v') :: rest')
      let (hit, pairs') := goObj pairs
      (hit, Json.mkObj pairs')
    | other => (false, other)

private def checkSpecialRejections (binDir workDir : System.FilePath) (cHdr bHdr sHdr : StreamHeader)
    (methodsItem opsItem : Json × ByteArray × ByteArray) : IO Json := do
  IO.FS.createDirAll workDir
  let mut checked : Array String := #[]
  for mode in ["method-user", "method-dictionary", "operation"] do
    let (origItem, bRaw, sRaw) := if mode == "operation" then opsItem else methodsItem
    let g ← IO.ofExcept (reqStr origItem "group" mode)
    let n ← IO.ofExcept (reqStr origItem "name" mode)
    let mDir := workDir / mode
    IO.FS.createDirAll mDir
    let bP := mDir / "builtins.json"
    let sP := mDir / "stdlib.json"
    writeSingleStream bP bHdr bRaw
    writeSingleStream sP sHdr sRaw
    let mutated ←
      if mode == "method-user" then do
        let defs ← IO.ofExcept (reqArr origItem "definitions" mode)
        let mut hit := false
        let mut outDefs : Array Json := #[]
        for d in defs do
          if !hit then
            if let .ok surf := d.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") then
              if (surf.getObjVal? "method").toOption.getD Json.null != Json.null then
                let hdr := (surf.getObjVal? "header").toOption.getD Json.null
                let nms := (hdr.getObjVal? "names" >>= (·.getArr?)).toOption.getD #[]
                let hdr' := hdr.setObjVal! "names" (Json.arr (nms.set! 0 (Json.str "wrong")))
                let sc := (d.getObjVal? "scope").toOption.getD Json.null
                let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
                outDefs := outDefs.push (d.setObjVal! "scope" (sc.setObjVal! "inScope" (inSc.setObjVal! "surface" (surf.setObjVal! "header" hdr'))))
                hit := true
                continue
          outDefs := outDefs.push d
        if !hit then throw (IO.userError "special/method-user: target method definition not found")
        pure (origItem.setObjVal! "definitions" (Json.arr outDefs))
      else if mode == "method-dictionary" then do
        let clss ← IO.ofExcept (reqArr origItem "classes" mode)
        let mut hit := false
        let mut outClss : Array Json := #[]
        for c in clss do
          if !hit then
            let ms := (c.getObjVal? "methods" >>= (·.getArr?)).toOption.getD #[]
            let mut outMs : Array Json := #[]
            for m in ms do
              if !hit then
                let hdr := (m.getObjVal? "header").toOption.getD Json.null
                let nms := (hdr.getObjVal? "names" >>= (·.getArr?)).toOption.getD #[]
                if nms[0]? == some (Json.str "%dict1") then
                  outMs := outMs.push (m.setObjVal! "header" (hdr.setObjVal! "names" (Json.arr (nms.set! 0 (Json.str "wrong")))))
                  hit := true
                  continue
              outMs := outMs.push m
            outClss := outClss.push (c.setObjVal! "methods" (Json.arr outMs))
          else outClss := outClss.push c
        if !hit then throw (IO.userError "special/method-dictionary: target %dict1 method not found")
        pure (origItem.setObjVal! "classes" (Json.arr outClss))
      else do
        let ops ← IO.ofExcept (reqArr origItem "ops" mode)
        let o0 := ops[0]!
        let hdr := (o0.getObjVal? "header").toOption.getD Json.null
        let nms := (hdr.getObjVal? "names" >>= (·.getArr?)).toOption.getD #[]
        let o0' := o0.setObjVal! "header" (hdr.setObjVal! "names" (Json.arr (nms.set! 0 (Json.str "wrong"))))
        pure (origItem.setObjVal! "ops" (Json.arr (ops.set! 0 o0')))
    let cP := mDir / "corpus.json"
    writeSingleStream cP cHdr mutated.compress.toUTF8
    let (_, rep?, _) ← runTool (binDir / "surfaceCheck") #[cP.toString, bP.toString, sP.toString, g, n] (mDir / "report.json") [1]
    IO.ofExcept (verifyMutationReport mode (rep?.getD Json.null))
    checked := checked.push mode
  return toJson checked

private def checkProgramRejections (binDir workDir : System.FilePath) (cHdr bHdr sHdr : StreamHeader)
    (partialsItem : Json) (partialsB partialsS : ByteArray) : IO Json := do
  IO.FS.createDirAll workDir
  let g ← IO.ofExcept (reqStr partialsItem "group" "program-rejections")
  let n ← IO.ofExcept (reqStr partialsItem "name" "program-rejections")
  let bP := workDir / "builtins.json"
  let sP := workDir / "stdlib.json"
  writeSingleStream bP bHdr partialsB
  writeSingleStream sP sHdr partialsS
  let mut results : Array Json := #[]
  for mode in ["hole-label", "hole-position", "hole-contract", "hole-order", "pipe-label", "pipe-position"] do
    let transform : Json → Option Json := fun node =>
      if mode.startsWith "hole-" then
        match node.getObjVal? "partialCall" with
        | .ok pc =>
          let nms := (pc.getObjVal? "names" >>= (·.getArr?)).toOption.getD #[]
          let args := (pc.getObjVal? "args" >>= (·.getArr?)).toOption.getD #[]
          let namesOk := canonical (Json.arr nms) == canonical (toJson #["a", "b"])
          let allHoles := args.all (fun a => (a.getObjVal? "hole").isOk)
          if namesOk && (mode != "hole-order" || allHoles) then
            let pc' :=
              if mode == "hole-contract" then pc.setObjVal! "names" (Json.arr nms.reverse)
              else if mode == "hole-order" then pc.setObjVal! "args" (Json.arr args.reverse)
              else
                match args.findIdx? (fun a => (a.getObjVal? "hole").isOk) with
                | some hi =>
                  let a := args[hi]!
                  let h := (a.getObjVal? "hole").toOption.getD Json.null
                  let h' := if mode == "hole-label" then h.setObjVal! "label" (Json.str "fake")
                            else h.setObjVal! "position" (toJson (0 : Nat))
                  pc.setObjVal! "args" (Json.arr (args.set! hi (a.setObjVal! "hole" h')))
                | none => pc
            some (node.setObjVal! "partialCall" pc')
          else none
        | _ => none
      else
        match node.getObjVal? "pipe" with
        | .ok pipeObj =>
          match pipeObj.getObjVal? "rhs" >>= (·.getObjVal? "call") with
          | .ok callObj =>
            if canonical ((callObj.getObjVal? "positions").toOption.getD Json.null) == canonical (toJson #[1]) then
              let call' :=
                if mode == "pipe-label" then
                  let ls := (callObj.getObjVal? "labels" >>= (·.getArr?)).toOption.getD #[]
                  callObj.setObjVal! "labels" (Json.arr (ls.set! 0 (Json.str "a")))
                else
                  let ps := (callObj.getObjVal? "positions" >>= (·.getArr?)).toOption.getD #[]
                  callObj.setObjVal! "positions" (Json.arr (ps.set! 0 (toJson (0 : Nat))))
              let rhs := (pipeObj.getObjVal? "rhs").toOption.getD Json.null
              some (node.setObjVal! "pipe" (pipeObj.setObjVal! "rhs" (rhs.setObjVal! "call" call')))
            else none
          | _ => none
        | _ => none
    let defs ← IO.ofExcept (reqArr partialsItem "definitions" mode)
    let mut hit := false
    let mut outDefs : Array Json := #[]
    for d in defs do
      if !hit then
        if let .ok body := d.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") >>= (·.getObjVal? "body") then
          let (h, body') := mapFirstJson transform body
          if h then
            let sc := (d.getObjVal? "scope").toOption.getD Json.null
            let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
            let surf := (inSc.getObjVal? "surface").toOption.getD Json.null
            outDefs := outDefs.push (d.setObjVal! "scope" (sc.setObjVal! "inScope" (inSc.setObjVal! "surface" (surf.setObjVal! "body" body'))))
            hit := true
            continue
      outDefs := outDefs.push d
    if !hit then throw (IO.userError s!"program-rejections/{mode}: target expression not found")
    let mutItem := partialsItem.setObjVal! "definitions" (Json.arr outDefs)
    let cP := workDir / s!"{mode}-corpus.json"
    writeSingleStream cP cHdr mutItem.compress.toUTF8
    if mode == "hole-order" then
      let (_, rep?, _) ← runTool (binDir / "desugarDiff") #[cP.toString, bP.toString, sP.toString] (workDir / s!"{mode}-report.json") [1]
      let rep := rep?.getD Json.null
      let mms ← IO.ofExcept (reqArr rep "mismatches" mode)
      if mms.size != 1 ||
         (mms[0]!.getObjValAs? String "group").toOption != some g ||
         (mms[0]!.getObjValAs? String "input").toOption != some n ||
         (rep.getObjVal? g >>= (·.getObjVal? "definitions") >>= (·.getObjValAs? Nat "mismatched")).toOption != some 1 ||
         (rep.getObjVal? g >>= (·.getObjVal? "programs") >>= (·.getObjValAs? Nat "mismatched")).toOption != some 1 then
        throw (IO.userError s!"program-rejections/{mode}: desugarDiff mismatch check failed")
      results := results.push (Json.mkObj [("mutation", Json.str mode), ("tool", Json.str "desugarDiff"), ("mismatches", toJson (1 : Nat))])
    else
      let (_, rep?, _) ← runTool (binDir / "surfaceCheck") #[cP.toString, bP.toString, sP.toString, g, n] (workDir / s!"{mode}-report.json") [1]
      let rep := rep?.getD Json.null
      IO.ofExcept (verifyMutationReport mode rep)
      results := results.push (Json.mkObj [
        ("mutation", Json.str mode), ("tool", Json.str "surfaceCheck"),
        ("error", (rep.getObjVal? "result" >>= (·.getObjVal? "error")).toOption.getD Json.null)
      ])
  return Json.arr results

private def checkNamedRejections (binDir desugarDir workDir : System.FilePath) : IO Json := do
  IO.FS.createDirAll workDir
  let ordC ← readFileStrict (desugarDir / "named-calls-corpus.json")
  let ordB := desugarDir / "named-calls-builtins.json"
  let ordS := desugarDir / "named-calls-stdlib.json"
  let stC ← readFileStrict (desugarDir / "named-static-calls-corpus.json")
  let stB := desugarDir / "named-static-calls-builtins.json"
  let stS := desugarDir / "named-static-calls-stdlib.json"
  let mut checked : Array String := #[]
  for mode in ["label", "position", "source-order", "hole", "partial", "inserted"] do
    let isStatic := ["hole", "partial", "inserted"].contains mode
    let origDoc := if isStatic then stC else ordC
    let bP := if isStatic then stB else ordB
    let sP := if isStatic then stS else ordS
    let inps ← IO.ofExcept (reqArr origDoc "inputs" mode)
    let inp0 := inps[0]!
    let stem ← IO.ofExcept (reqStr inp0 "name" mode)
    let defs ← IO.ofExcept (reqArr inp0 "definitions" mode)
    let patchInner (defIdx : Nat) (f : Json → Json) : Json :=
      let d := defs[defIdx]!
      let sc := (d.getObjVal? "scope").toOption.getD Json.null
      let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
      let surf := (inSc.getObjVal? "surface").toOption.getD Json.null
      let body := (surf.getObjVal? "body").toOption.getD Json.null
      let last := (body.getObjVal? "last").toOption.getD Json.null
      let expr := (last.getObjVal? "expr").toOption.getD Json.null
      let retE := (expr.getObjVal? "returnE").toOption.getD Json.null
      let inner := (retE.getObjVal? "inner").toOption.getD Json.null
      let inner' := f inner
      let d' := d.setObjVal! "scope" (sc.setObjVal! "inScope" (inSc.setObjVal! "surface"
        (surf.setObjVal! "body" (body.setObjVal! "last" (last.setObjVal! "expr"
          (expr.setObjVal! "returnE" (retE.setObjVal! "inner" inner')))))))
      origDoc.setObjVal! "inputs" (Json.arr #[inp0.setObjVal! "definitions" (Json.arr (defs.set! defIdx d'))])
    let mutDoc ←
      if mode == "hole" || mode == "partial" then
        pure (patchInner 0 fun inner =>
          let pc := (inner.getObjVal? "partialCall").toOption.getD Json.null
          let pc' :=
            if mode == "hole" then
              let args := (pc.getObjVal? "args" >>= (·.getArr?)).toOption.getD #[]
              let a0 := args[0]!
              let h := (a0.getObjVal? "hole").toOption.getD Json.null
              pc.setObjVal! "args" (Json.arr (args.set! 0 (a0.setObjVal! "hole" (h.setObjVal! "label" (Json.str "fake")))))
            else pc.setObjVal! "names" (toJson #["b", "a"])
          inner.setObjVal! "partialCall" pc')
      else if mode == "inserted" then
        pure (patchInner 1 fun inner =>
          let pipe := (inner.getObjVal? "pipe").toOption.getD Json.null
          let rhs := (pipe.getObjVal? "rhs").toOption.getD Json.null
          let c := (rhs.getObjVal? "call").toOption.getD Json.null
          inner.setObjVal! "pipe" (pipe.setObjVal! "rhs" (rhs.setObjVal! "call" (c.setObjVal! "positions" (toJson #[0])))))
      else do
        let some di := defs.findIdx? (fun d => ((d.getObjValAs? String "name").toOption.getD "").startsWith "sample (")
          | throw (IO.userError s!"named-rejections/{mode}: sample definition not found")
        pure (patchInner di fun inner =>
          let c := (inner.getObjVal? "call").toOption.getD Json.null
          let c' :=
            if mode == "label" then
              let ls := (c.getObjVal? "labels" >>= (·.getArr?)).toOption.getD #[]
              c.setObjVal! "labels" (Json.arr (ls.set! 0 (Json.str "fake")))
            else if mode == "position" then
              c.setObjVal! "positions" (toJson #[0, 0])
            else
              let args := (c.getObjVal? "args" >>= (·.getArr?)).toOption.getD #[]
              c.setObjVal! "args" (Json.arr args.reverse)
          inner.setObjVal! "call" c')
    let cP := workDir / s!"{mode}-corpus.json"
    writePretty cP mutDoc
    if mode == "source-order" then
      let (_, rep?, _) ← runTool (binDir / "desugarDiff") #[cP.toString, bP.toString, sP.toString] (workDir / s!"{mode}-report.json") [1]
      let mms ← IO.ofExcept (reqArr (rep?.getD Json.null) "mismatches" mode)
      if mms.size != 1 then throw (IO.userError s!"named-rejections/{mode}: expected 1 mismatch")
    else
      let (_, rep?, _) ← runTool (binDir / "surfaceCheck") #[cP.toString, bP.toString, sP.toString, "golden", stem] (workDir / s!"{mode}-report.json") [1]
      IO.ofExcept (verifyMutationReport mode (rep?.getD Json.null))
    checked := checked.push mode
  return toJson checked

/-! ## 6. `checkExtensiblePackage` -/

private def checkExtensiblePackage (binDir formalRoot desugarDir workDir : System.FilePath) : IO Json := do
  IO.FS.createDirAll workDir
  let stem := "extensible-package"
  let cDoc ← readFileStrict (desugarDir / s!"{stem}-corpus.json")
  let sDoc ← readFileStrict (desugarDir / s!"{stem}-stdlib.json")
  let item := (← IO.ofExcept (reqArr cDoc "inputs" stem))[0]!
  let refs := (← IO.ofExcept (reqArr sDoc "inputs" stem))[0]!
  if (refs.getObjValAs? String "group").toOption != (item.getObjValAs? String "group").toOption ||
     (refs.getObjValAs? String "name").toOption != (item.getObjValAs? String "name").toOption then
    throw (IO.userError "extensible-package: stdlib input key differs")
  let mut dataNames : Std.HashMap String String := {}
  for ref in ← IO.ofExcept (reqArr refs "standardRefs" stem) do
    if (ref.getObjValAs? String "kind").toOption == some "data" then
      let ks ← IO.ofExcept (reqArr ref "keys" stem)
      let k0 ← IO.ofExcept ks[0]!.getStr?
      let k1 ← IO.ofExcept ks[1]!.getStr?
      if dataNames.contains k0 then throw (IO.userError s!"extensible-package: duplicate data binding {k0}")
      dataNames := dataNames.insert k0 k1
  let catalog ← readFileStrict (formalRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json")
  let catData ← IO.ofExcept (reqArr catalog "data" "catalog")
  -- The catalog's extensible standard types, by qualified name (two are
  -- named `ParseError`), all in `stdlib` and distinct.
  let expStdNames ← IO.ofExcept ((extensibleStdNames catData).mapError IO.userError)
  let extStdCount := expStdNames.size
  let ioCanonical := "Benitoite.IOErrorKind.IOErrorKind"
  let defs ← IO.ofExcept (reqArr item "definitions" stem)
  let some inspIdx := defs.findIdx? (fun d => hasSubstr ((d.getObjValAs? String "name").toOption.getD "") "inspect (")
    | throw (IO.userError "extensible-package: inspect definition not found")
  let body ← IO.ofExcept (defs[inspIdx]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface"))
  if (body.getObjValAs? String "package").toOption != some "package:Dep" then
    throw (IO.userError "extensible-package: inspect package != package:Dep")
  let view ← IO.ofExcept (reqArr body "coverageView" stem)
  let viewMapped ← view.mapM fun v => do
    let s ← IO.ofExcept v.getStr?
    match dataNames[s]? with | some t => pure t | none => throw (IO.userError s!"extensible-package: unknown view key {s}")
  IO.ofExcept ((coverageViewIs "dependency body" viewMapped expStdNames).mapError IO.userError)
  let some ioKey := view.find? (fun v => dataNames[(v.getStr?.toOption.getD "")]? == some ioCanonical)
    | throw (IO.userError "extensible-package: ioKey missing in view")
  let consts ← IO.ofExcept (reqArr item "constants" stem)
  if (consts[0]!.getObjValAs? String "package").toOption != some "package:Dep" then
    throw (IO.userError "extensible-package: constant declaration package != package:Dep")

  -- 4 corpus-tool coverageView omission mutations
  let viewMinus := view.filter (· != ioKey)
  let d0 := defs[inspIdx]!
  let sc := (d0.getObjVal? "scope").toOption.getD Json.null
  let inSc := (sc.getObjVal? "inScope").toOption.getD Json.null
  let d0' := d0.setObjVal! "scope" (sc.setObjVal! "inScope" (inSc.setObjVal! "surface" (body.setObjVal! "coverageView" (Json.arr viewMinus))))
  let brokenC := cDoc.setObjVal! "inputs" (Json.arr #[item.setObjVal! "definitions" (Json.arr (defs.set! inspIdx d0'))])
  let brokenCP := workDir / "broken-corpus.json"
  writePretty brokenCP brokenC
  let mut rejTools : Array String := #[]
  for tool in ["desugarDiff", "builtinCheck", "surfaceCheck", "surfaceCheckAll"] do
    let mut args := #[brokenCP.toString, (desugarDir / s!"{stem}-builtins.json").toString, (desugarDir / s!"{stem}-stdlib.json").toString]
    if tool == "surfaceCheck" then args := args ++ #["golden", stem]
    let (_, rep?, logTxt) ← runTool (binDir / tool) args (workDir / s!"{tool}.json") [2]
    let msg := if tool == "surfaceCheckAll" then ((rep?.getD Json.null).getObjVal? "preparationErrors").toOption.map Json.compress |>.getD "" else logTxt
    if !hasSubstr msg "coverage view/package mismatch" then
      throw (IO.userError s!"extensible-package/{tool}: missing 'coverage view/package mismatch'")
    rejTools := rejTools.push tool

  -- 5th mutation: coverageProgramDiff with IOErrorKind removed from matches[0].coverageView
  let covDoc ← readFileStrict (desugarDir / s!"{stem}-coverage.json")
  let covInps ← IO.ofExcept (reqArr covDoc "inputs" stem)
  let ci0 := covInps[0]!
  let ms := (ci0.getObjVal? "matches" >>= (·.getArr?)).toOption.getD #[]
  let m0 := ms[0]!
  let mView := (m0.getObjVal? "coverageView" >>= (·.getArr?)).toOption.getD #[]
  -- The coverage document's view of the same match is the same set.
  let mViewNames ← IO.ofExcept ((mView.mapM fun (v : Json) => v.getStr?).mapError IO.userError)
  IO.ofExcept ((coverageViewIs "coverage document match" mViewNames expStdNames).mapError IO.userError)
  let m0' := m0.setObjVal! "coverageView" (Json.arr (mView.filter (· != Json.str ioCanonical)))
  let brokenCovP := workDir / "broken-coverage.json"
  writePretty brokenCovP (covDoc.setObjVal! "inputs" (Json.arr #[ci0.setObjVal! "matches" (Json.arr (ms.set! 0 m0'))]))
  let (_, _, cpLog) ← runTool (binDir / "coverageProgramDiff")
    #[brokenCovP.toString, (desugarDir / s!"{stem}-builtins.json").toString]
    (workDir / "coverageProgramDiff.json") [2]
  if !hasSubstr cpLog "coverage view/package mismatch" then
    throw (IO.userError "extensible-package/coverageProgramDiff: missing 'coverage view/package mismatch'")
  rejTools := rejTools.push "coverageProgramDiff"
  return Json.mkObj [("rejectedTools", toJson rejTools), ("extensibleCount", toJson extStdCount), ("passed", Json.bool true)]

/-! ## 7. Main `named-final` entrypoint -/

/--
Run the full `named-final` verification stage.
When `verifyStagedReports` is true (full-plan mode), also checks staged upstream outputs:
`batch3/{k3,k4,m1,t3}-exchange-results.json`, `p1-scope/outside-inputs.json` + `scoped-hashes.json`,
`report.json` (`program-desugar`), `builtin-report.json` (`program-builtins`),
`named-programs-coverage-report.json` (`program-coverage`), `surface-check/proof-report.json`
(`surface-all` + `programReports.surfaceCounts`), 10 `{stem}-surfaceCheck-report.json`, and
`coverage/{report.json, future-report.json}`.
-/
private def surfaceCategories : List String :=
  ["matched", "tailMatchNormalized", "outOfScope", "lazyRestriction", "mismatched", "preparationFailure"]

/--
    Groups non-standard batch outcomes by `(group, category)` (mapping `unconverted` -> `outOfScope`),
    verifies totals match `batch.counts`, and asserts exact equality with `manifest.programReports.surfaceCounts`. -/
private def checkProgramSurfaceCounts (batch : Json) (fixedCounts : Json) : IO Json := do
  let fixedObj ← IO.ofExcept fixedCounts.getObj?
  let mut observed : Std.HashMap String (Std.HashMap String Nat) := {}
  for (grp, _) in fixedObj.toArray do
    let mut cm : Std.HashMap String Nat := {}
    for c in surfaceCategories do cm := cm.insert c 0
    observed := observed.insert grp cm
  let outs ← IO.ofExcept (reqArr batch "outcomes" "surfaceCheckAll")
  for row in outs do
    if (row.getObjValAs? Bool "standardBody").toOption == some true then continue
    let grp ← IO.ofExcept (reqStr row "group" "batchOutcome")
    let rawCat ← IO.ofExcept (reqStr row "category" "batchOutcome")
    let cat := if rawCat == "unconverted" then "outOfScope" else rawCat
    if !surfaceCategories.contains cat then
      throw (IO.userError s!"general batch: unknown category '{rawCat}'")
    let some grpMap := observed[grp]?
      | throw (IO.userError s!"general batch: unexpected group '{grp}'")
    observed := observed.insert grp (grpMap.insert cat (grpMap.getD cat 0 + 1))
  let batchCnts ← IO.ofExcept (reqField batch "counts" "surfaceCheckAll")
  for cat in surfaceCategories do
    let tot := observed.toArray.foldl (init := 0) fun acc (_, gm) => acc + gm.getD cat 0
    let bVal := (batchCnts.getObjValAs? Nat cat).toOption.getD 0
    if tot != bVal then
      throw (IO.userError s!"general batch: grouped surface count for '{cat}' ({tot}) != aggregate ({bVal})")
  let obsJson := Json.mkObj (observed.toList.map fun (grp, gm) =>
    (grp, Json.mkObj (surfaceCategories.map fun c => (c, toJson (gm.getD c 0)))))
  if canonical obsJson != canonical fixedCounts then
    throw (IO.userError s!"program surface counts differ from fixed counts: {canonical obsJson} != {canonical fixedCounts}")
  return obsJson

private def addAnnotCounts (acc : Std.HashMap String (Nat × Nat)) (item : Json) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut m := acc
  if let .ok (.arr defs) := item.getObjVal? "definitions" then
    for d in defs do
      if let .ok (.obj akvs) := d.getObjVal? "annotations" then
        for (k, v) in akvs.toArray do
          if let .arr xs := v then
            if xs.size == 2 then
              let a := xs[0]!.getNat?.toOption.getD 0
              let b := xs[1]!.getNat?.toOption.getD 0
              let (pa, pb) := m.getD k (0, 0)
              m := m.insert k (pa + a, pb + b)
  return m

private def annotsToJson (m : Std.HashMap String (Nat × Nat)) : Json :=
  Json.mkObj (m.toList.map fun (k, (a, b)) => (k, Json.arr #[toJson a, toJson b]))

private def headerWithOptionalAnnots (hdr : StreamHeader) (newAnnots? : Option Json) : Json :=
  let fields := hdr.fields.map fun (k, v) =>
    if k == "annotations" then
      match newAnnots? with | some a => (k, a) | none => (k, v)
    else (k, v)
  Json.mkObj fields

private def verifyStagedScopedDocs (scopedDir : System.FilePath) (desugarDir : System.FilePath)
    (bOrder : Array (String × String)) (removedMap : Std.HashMap String (Array String))
    (defCountsMap : Std.HashMap String Nat)
    (cHdr bHdr sHdr covHdr : StreamHeader)
    (bMap sMap covMap : Std.HashMap String (ByteArray × Json))
    (keptCorpusHashes : Array (String × String)) (keptAnnots : Std.HashMap String (Nat × Nat)) : IO Unit := do
  let outInps ← readFileStrict (scopedDir / "outside-inputs.json")
  let mut expOutRows : Array Json := #[]
  for (g, n) in bOrder do
    let pk := g ++ "\x00" ++ n
    if let some nms := removedMap[pk]? then
      expOutRows := expOutRows.push (Json.mkObj [
        ("group", Json.str g), ("input", Json.str n),
        ("names", toJson nms), ("definitions", toJson (defCountsMap.getD pk 0))
      ])
  let expOutDoc := Json.mkObj [("version", toJson (1 : Nat)), ("inputs", Json.arr expOutRows)]
  if canonical outInps != canonical expOutDoc then
    throw (IO.userError "named-final: staged p1-scope/outside-inputs.json differs from corpus")

  let keptOrder := bOrder.filter fun (g, n) => !removedMap.contains (g ++ "\x00" ++ n)
  let expCorpusAnnots? := if (cHdr.get? "annotations").isSome then some (annotsToJson keptAnnots) else none
  let expCorpusHdr := headerWithOptionalAnnots cHdr expCorpusAnnots?
  let expBuiltinsHdr := headerWithOptionalAnnots bHdr none
  let expStdlibHdr := headerWithOptionalAnnots sHdr none
  let expCovHdr := headerWithOptionalAnnots covHdr none

  let stagedCorpusP := scopedDir / "named-programs-corpus.json"
  if (← stagedCorpusP.pathExists) then
    let verifyStreamedDoc (p : System.FilePath) (expHdr : Json) (expHashes : Array String) (lbl : String) : IO Unit := do
      let idxRef ← IO.mkRef (0 : Nat)
      let hdr ← streamArrayFile p "inputs" fun i _ raw => do
        if i >= expHashes.size then
          throw (IO.userError s!"named-final: staged p1-scope/{lbl} has extra rows")
        let rowSha := hashBytes raw
        if rowSha != expHashes[i]! then
          let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"{lbl}[{i}]: invalid UTF-8")
          let j ← IO.ofExcept (parseStrict txt)
          if hashString (canonical j) != expHashes[i]! then
            throw (IO.userError s!"named-final: staged p1-scope/{lbl} row {i} content differs from source")
        idxRef.set (i + 1)
      let actHdr := Json.mkObj hdr.fields
      if canonical actHdr != canonical expHdr then
        throw (IO.userError s!"named-final: staged p1-scope/{lbl} header differs from source")
      if (← idxRef.get) != expHashes.size then
        throw (IO.userError s!"named-final: staged p1-scope/{lbl} row count {(← idxRef.get)} != {expHashes.size}")
    let keptBHashes := keptOrder.map fun (g, n) => hashString (canonical bMap[g ++ "\x00" ++ n]!.2)
    let keptSHashes := keptOrder.map fun (g, n) => hashString (canonical sMap[g ++ "\x00" ++ n]!.2)
    let keptCovHashes := keptOrder.map fun (g, n) => hashString (canonical covMap[g ++ "\x00" ++ n]!.2)
    verifyStreamedDoc stagedCorpusP expCorpusHdr (keptCorpusHashes.map Prod.fst) "named-programs-corpus.json"
    verifyStreamedDoc (scopedDir / "named-programs-builtins.json") expBuiltinsHdr keptBHashes "named-programs-builtins.json"
    verifyStreamedDoc (scopedDir / "named-programs-stdlib.json") expStdlibHdr keptSHashes "named-programs-stdlib.json"
    verifyStreamedDoc (scopedDir / "named-programs-coverage.json") expCovHdr keptCovHashes "named-programs-coverage.json"
  else
    let hashesP := scopedDir / "scoped-hashes.json"
    if !(← hashesP.pathExists) then
      throw (IO.userError "named-final: missing staged p1-scope documents and scoped-hashes.json")
    let hDoc ← readFileStrict hashesP
    let docsObj ← IO.ofExcept (reqField hDoc "documents" "scoped-hashes.json")
    let checkEntry (fn : String) (expHdr : Json) (expRawHashes : Array String) : IO Unit := do
      let ent ← IO.ofExcept (reqField docsObj fn "scoped-hashes.documents")
      let actHdr ← IO.ofExcept (reqField ent "header" fn)
      if canonical actHdr != canonical expHdr then
        throw (IO.userError s!"named-final: scoped-hashes.json header mismatch for {fn}")
      let actRows ← IO.ofExcept (reqArr ent "rows" fn)
      if actRows.size != expRawHashes.size || actRows.size != keptOrder.size then
        throw (IO.userError s!"named-final: scoped-hashes.json row count {actRows.size} != {expRawHashes.size} for {fn}")
      for i in [:actRows.size] do
        let r := actRows[i]!
        let (eg, en) := keptOrder[i]!
        let ag ← IO.ofExcept (reqStr r "group" fn)
        let an ← IO.ofExcept (reqStr r "input" fn)
        let asha ← IO.ofExcept (reqStr r "sha256" fn)
        if ag != eg || an != en || asha != expRawHashes[i]! then
          throw (IO.userError s!"named-final: scoped-hashes.json row {i} mismatch for {fn}")
    let keptBRaw := keptOrder.map fun (g, n) => hashBytes bMap[g ++ "\x00" ++ n]!.1
    let keptSRaw := keptOrder.map fun (g, n) => hashBytes sMap[g ++ "\x00" ++ n]!.1
    let keptCovRaw := keptOrder.map fun (g, n) => hashBytes covMap[g ++ "\x00" ++ n]!.1
    checkEntry "named-programs-corpus.json" expCorpusHdr (keptCorpusHashes.map Prod.snd)
    checkEntry "named-programs-builtins.json" expBuiltinsHdr keptBRaw
    checkEntry "named-programs-stdlib.json" expStdlibHdr keptSRaw
    checkEntry "named-programs-coverage.json" expCovHdr keptCovRaw
  let _ := desugarDir

/-- Index the strict (`original`) run of each input in one shard report.
    A repeated (input, entry) pair is an error instead of letting a later run
    silently replace an earlier one. -/
def indexStrictShardRuns (sRuns : Array Json) : IO (Std.HashMap String Json) := do
  let strictEntry := Json.mkObj [("mode", Json.str "program"), ("target", Json.null), ("variant", Json.str "original")]
  let mut seenRunKeys : Std.HashSet String := {}
  let mut strictRunByKey : Std.HashMap String Json := {}
  for run in sRuns do
    let rk ← IO.ofExcept (reqField run "key" "shard proofRun")
    let rg ← IO.ofExcept (reqStr rk "group" "shard proofRun.key")
    let ri ← IO.ofExcept (reqStr rk "input" "shard proofRun.key")
    let ent ← IO.ofExcept (reqField run "entry" "shard proofRun")
    let _ ← IO.ofExcept (reqStr ent "mode" "shard proofRun.entry")
    let runKey := rg ++ "\x00" ++ ri ++ "\x00" ++ canonical ent
    if seenRunKeys.contains runKey then
      throw (IO.userError s!"named-final: duplicate shard proofRun for ({rg}, {ri}) entry {canonical ent}")
    seenRunKeys := seenRunKeys.insert runKey
    if canonical ent == canonical strictEntry then
      strictRunByKey := strictRunByKey.insert (rg ++ "\x00" ++ ri) run
  return strictRunByKey

/-- Verify staged `surface-check` reports (`proof-report.json` or sharded `shards/*/surface-report.json`):
    every strict original `result == {"ok": true}`, `outside == removed`, batch counts & `surfaceCounts`,
    and `checkStandardBodyRowsIndexed`. Returns `(originalsOkCount, standardBodiesChecked, surfaceCountsJson)`. -/
private def verifyStagedSurfaceCheck (formalRoot desugarDir : System.FilePath) (manifest : Json)
    (bOrder : Array (String × String))
    (excludedMap : Std.HashMap String (Array Json × Json))
    (removedMap : Std.HashMap String (Array String))
    (surfCountsMap : Std.HashMap String Nat)
    (sMap : Std.HashMap String (ByteArray × Json)) : IO (Nat × Nat × Json) := do
  let proofDir := desugarDir / "surface-check"
  let proofRepP := proofDir / "proof-report.json"
  let shardsDir := proofDir / "shards"
  let mut originalsOk : Std.HashSet String := {}
  let mut outsideObs : Std.HashMap String (Array String) := {}
  let mut allOutcomes : Array Json := #[]
  let mut batchCntAcc : Std.HashMap String Nat := {}
  for c in surfaceCategories do batchCntAcc := batchCntAcc.insert c 0
  let mut stdCheckedAcc : Nat := 0
  let mut stdTailAcc : Nat := 0
  let mut tailAgreeAcc : Bool := true
  let mut prepErrsAcc : Array Json := #[]
  let mut batchInputsAcc : Nat := 0
  let mut batchExcludedAcc : Nat := 0

  let addBatchCounts (m0 : Std.HashMap String Nat) (cnts : Json) : IO (Std.HashMap String Nat) := do
    let mut m := m0
    match cnts with
    | .obj kvs =>
      for (k, v) in kvs.toArray do
        let n ← IO.ofExcept v.getNat?
        m := m.insert k (m.getD k 0 + n)
    | _ => throw (IO.userError "surfaceCheckAll batch counts must be object")
    return m

  if (← proofRepP.pathExists) then
    let pr ← readFileStrict proofRepP
    if (pr.getObjValAs? Nat "version").toOption != some 1 then
      throw (IO.userError "named-final: unsupported surface-check/proof-report.json version")
    let prInputs ← IO.ofExcept (reqArr pr "inputs" "proof-report.json")
    if prInputs.size != bOrder.size then
      throw (IO.userError s!"named-final: proof-report.json inputs count {prInputs.size} != {bOrder.size}")
    let prRuns ← IO.ofExcept (reqArr pr "proofRuns" "proof-report.json")
    let mut runByKeyEntry : Std.HashMap (String × String) Json := {}
    for run in prRuns do
      let rk ← IO.ofExcept (reqField run "key" "proofRun")
      let rg ← IO.ofExcept (reqStr rk "group" "proofRun.key")
      let ri ← IO.ofExcept (reqStr rk "input" "proofRun.key")
      let ent ← IO.ofExcept (reqField run "entry" "proofRun")
      let mode ← IO.ofExcept (reqStr ent "mode" "proofRun.entry")
      runByKeyEntry := runByKeyEntry.insert (rg ++ "\x00" ++ ri, mode) run
    for idx in [:prInputs.size] do
      let row := prInputs[idx]!
      let rk ← IO.ofExcept (reqField row "key" "proof-report.input")
      let rg ← IO.ofExcept (reqStr rk "group" "proof-report.key")
      let ri ← IO.ofExcept (reqStr rk "input" "proof-report.key")
      if (rg, ri) != bOrder[idx]! then
        throw (IO.userError s!"named-final: proof-report input order differs at {idx}")
      let pk := rg ++ "\x00" ++ ri
      let outArr ← IO.ofExcept (reqArr row "outsideNames" pk)
      let outNames ← outArr.mapM fun x => IO.ofExcept x.getStr?
      let rustExcl ← IO.ofExcept (reqArr row "rustExcluded" pk)
      let isExcl := excludedMap.contains pk
      if (!rustExcl.isEmpty) != isExcl then
        throw (IO.userError s!"named-final: proof-report rustExcluded differs for ({rg}, {ri})")
      if isExcl || !outNames.isEmpty then
        if (row.getObjVal? "original").toOption != some Json.null ||
           (row.getObjVal? "batch").toOption != some Json.null then
          throw (IO.userError s!"named-final: excluded/outside input ({rg}, {ri}) has non-null surface run")
        if isExcl then batchExcludedAcc := batchExcludedAcc + 1
        if !outNames.isEmpty then outsideObs := outsideObs.insert pk outNames
      else
        let origObj ← IO.ofExcept (reqField row "original" pk)
        let batchObj ← IO.ofExcept (reqField row "batch" pk)
        if (origObj.getObjVal? "reason").toOption != some Json.null ||
           (batchObj.getObjVal? "reason").toOption != some Json.null then
          throw (IO.userError s!"named-final: surface proof failed for ({rg}, {ri})")
        let some origRun := runByKeyEntry[(pk, "program")]?
          | throw (IO.userError s!"named-final: missing strict proofRun for ({rg}, {ri})")
        let origFinalRel ← IO.ofExcept ((← IO.ofExcept (reqField origRun "final" pk)).getObjValAs? String "path")
        let origRep ← readFileStrict (proofDir / origFinalRel)
        if canonical ((origRep.getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
          throw (IO.userError s!"named-final: strict surface verdict not ok for ({rg}, {ri})")
        originalsOk := originalsOk.insert pk
        batchInputsAcc := batchInputsAcc + 1
        let batchFinalRel ← match batchObj.getObjVal? "report" >>= (·.getObjValAs? String "path") with
          | .ok p => pure p
          | .error _ =>
            match runByKeyEntry[(pk, "batch")]? with
            | some bRun => IO.ofExcept ((← IO.ofExcept (reqField bRun "final" pk)).getObjValAs? String "path")
            | none => throw (IO.userError s!"named-final: missing batch report path for ({rg}, {ri})")
        let bRep ← readFileStrict (proofDir / batchFinalRel)
        batchCntAcc ← addBatchCounts batchCntAcc (← IO.ofExcept (reqField bRep "counts" pk))
        let bOuts ← IO.ofExcept (reqArr bRep "outcomes" pk)
        allOutcomes := allOutcomes ++ bOuts
        let sbObj ← IO.ofExcept (reqField bRep "standardBodies" pk)
        stdCheckedAcc := stdCheckedAcc + (← IO.ofExcept (reqNat sbObj "checked" pk))
        stdTailAcc := stdTailAcc + (← IO.ofExcept (reqNat sbObj "tailNotCompared" pk))
        if (bRep.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
          tailAgreeAcc := false
        let pErrs ← IO.ofExcept (reqArr bRep "preparationErrors" pk)
        prepErrsAcc := prepErrsAcc ++ pErrs
  else if (← shardsDir.isDir) then
    let entries := (← shardsDir.readDir).qsort (fun a b => a.fileName < b.fileName)
    if entries.isEmpty then
      throw (IO.userError "named-final: surface-check/shards directory is empty")
    -- Shards hold inputs by name bucket, not by corpus position: each corpus input must be in
    -- exactly one shard, and the per-input results are combined in corpus order.
    let corpusKeys : Std.HashSet String := bOrder.foldl (fun s (g, n) => s.insert (g ++ "\x00" ++ n)) {}
    let mut seenInputs : Std.HashSet String := {}
    let mut perInput : Std.HashMap String (Array Json × Array Json) := {}
    for e in entries do
      let sDir := e.path
      let sRepP := sDir / "surface-report.json"
      if !(← sRepP.pathExists) then
        throw (IO.userError s!"named-final: missing shard surface-report.json in {sDir}")
      let sRep ← readFileStrict sRepP
      if (sRep.getObjValAs? Bool "passed").toOption != some true then
        throw (IO.userError s!"named-final: surface-all shard '{e.fileName}' did not pass")
      let sRuns ← IO.ofExcept (reqArr sRep "proofRuns" e.fileName)
      let strictRunByKey ← indexStrictShardRuns sRuns
      let sInputs ← IO.ofExcept (reqArr sRep "inputs" e.fileName)
      for pos in [:sInputs.size] do
        let row := sInputs[pos]!
        let rk ← IO.ofExcept (reqField row "key" e.fileName)
        let rg ← IO.ofExcept (reqStr rk "group" e.fileName)
        let ri ← IO.ofExcept (reqStr rk "input" e.fileName)
        let pk := rg ++ "\x00" ++ ri
        if !corpusKeys.contains pk then
          throw (IO.userError s!"named-final: surface-all shard '{e.fileName}' holds ({rg}, {ri}), which is not a corpus input")
        if seenInputs.contains pk then
          throw (IO.userError s!"named-final: surface-all input ({rg}, {ri}) is in more than one shard")
        seenInputs := seenInputs.insert pk
        let outNames ← (← IO.ofExcept (reqArr row "outsideNames" pk)).mapM fun x => IO.ofExcept x.getStr?
        let rustExcl ← IO.ofExcept (reqArr row "rustExcluded" pk)
        let isExcl := excludedMap.contains pk
        if (!rustExcl.isEmpty) != isExcl then
          throw (IO.userError s!"named-final: shard rustExcluded differs for ({rg}, {ri})")
        if isExcl || !outNames.isEmpty then
          if (row.getObjVal? "original").toOption != some Json.null ||
             (row.getObjVal? "batch").toOption != some Json.null then
            throw (IO.userError s!"named-final: shard excluded/outside input ({rg}, {ri}) has non-null surface run")
          if isExcl then batchExcludedAcc := batchExcludedAcc + 1
          if !outNames.isEmpty then outsideObs := outsideObs.insert pk outNames
        else
          let origObj ← IO.ofExcept (reqField row "original" pk)
          let batchObj ← IO.ofExcept (reqField row "batch" pk)
          if (origObj.getObjVal? "reason").toOption != some Json.null ||
             (batchObj.getObjVal? "reason").toOption != some Json.null then
            throw (IO.userError s!"named-final: shard surface failed for ({rg}, {ri})")
          let some origRun := strictRunByKey[pk]?
            | throw (IO.userError s!"named-final: missing shard strict proofRun for ({rg}, {ri})")
          let origRel ← IO.ofExcept ((← IO.ofExcept (reqField origRun "final" pk)).getObjValAs? String "path")
          let origRep ← readFileStrict (sDir / origRel)
          if canonical ((origRep.getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
            throw (IO.userError s!"named-final: shard strict verdict not ok for ({rg}, {ri})")
          originalsOk := originalsOk.insert pk
          batchInputsAcc := batchInputsAcc + 1
          let batchRel ← match batchObj.getObjVal? "report" >>= (·.getObjValAs? String "path") with
            | .ok p => pure p
            | .error _ => throw (IO.userError s!"named-final: missing shard batch report path for ({rg}, {ri})")
          let bRep ← readFileStrict (sDir / batchRel)
          batchCntAcc ← addBatchCounts batchCntAcc (← IO.ofExcept (reqField bRep "counts" pk))
          let outs ← IO.ofExcept (reqArr bRep "outcomes" pk)
          let sbObj ← IO.ofExcept (reqField bRep "standardBodies" pk)
          stdCheckedAcc := stdCheckedAcc + (← IO.ofExcept (reqNat sbObj "checked" pk))
          stdTailAcc := stdTailAcc + (← IO.ofExcept (reqNat sbObj "tailNotCompared" pk))
          if (bRep.getObjValAs? Bool "tailMatchAgrees").toOption != some true then
            tailAgreeAcc := false
          perInput := perInput.insert pk (outs, ← IO.ofExcept (reqArr bRep "preparationErrors" pk))
    if seenInputs.size != corpusKeys.size || corpusKeys.size != bOrder.size then
      throw (IO.userError s!"named-final: surface-all shards input coverage ({seenInputs.size}) != corpus ({bOrder.size})")
    for (g, n) in bOrder do
      if let some (outs, errs) := perInput[g ++ "\x00" ++ n]? then
        allOutcomes := allOutcomes ++ outs
        prepErrsAcc := prepErrsAcc ++ errs
  else
    throw (IO.userError "named-final: missing staged surface-check/proof-report.json (or surface-check/shards)")

  if outsideObs.size != removedMap.size then
    throw (IO.userError s!"named-final: surface outside ({outsideObs.size}) != P1 removed ({removedMap.size})")
  for (pk, nms) in removedMap.toArray do
    if outsideObs[pk]? != some nms then
      throw (IO.userError "named-final: surface outside names differ from P1 removed")
  let mut checkedSet : Std.HashSet String := {}
  for (g, n) in bOrder do
    let pk := g ++ "\x00" ++ n
    if !excludedMap.contains pk then checkedSet := checkedSet.insert pk
  if originalsOk.size + outsideObs.size != checkedSet.size then
    throw (IO.userError s!"named-final: strict + outside ({originalsOk.size} + {outsideObs.size}) != checked ({checkedSet.size})")
  for pk in originalsOk.toArray do
    if outsideObs.contains pk || !checkedSet.contains pk then
      throw (IO.userError "named-final: strict/outside partition invalid")
  if batchInputsAcc != originalsOk.size || batchExcludedAcc != excludedMap.size then
    throw (IO.userError s!"named-final: batch inputs ({batchInputsAcc}) / excluded ({batchExcludedAcc}) mismatch")
  if batchCntAcc.getD "preparationFailure" 0 != 0 || batchCntAcc.getD "mismatched" 0 != 0 then
    throw (IO.userError "named-final: general batch had preparationFailure or mismatched")
  let batchCntSum := batchCntAcc.toArray.foldl (init := 0) fun acc (_, v) => acc + v
  let expSurfSum := originalsOk.toArray.foldl (init := 0) fun acc pk => acc + surfCountsMap.getD pk 0
  if batchCntSum != expSurfSum then
    throw (IO.userError s!"named-final: batch counts sum ({batchCntSum}) != fixed surface cases ({expSurfSum})")

  let combinedBatch := Json.mkObj [
    ("counts", Json.mkObj (batchCntAcc.toList.map fun (k, v) => (k, toJson v))),
    ("outcomes", Json.arr allOutcomes),
    ("preparationErrors", Json.arr prepErrsAcc),
    ("standardBodies", Json.mkObj [("checked", toJson stdCheckedAcc), ("tailNotCompared", toJson stdTailAcc)]),
    ("tailMatchAgrees", Json.bool tailAgreeAcc)
  ]
  let mut sJsonMap : Std.HashMap String Json := {}
  for (pk, (_, j)) in sMap.toArray do sJsonMap := sJsonMap.insert pk j
  let mut exclSet : Std.HashSet String := {}
  for (pk, _) in excludedMap.toArray do exclSet := exclSet.insert pk
  let mut remSet : Std.HashSet String := {}
  for (pk, _) in removedMap.toArray do remSet := remSet.insert pk
  let stdChecked ← checkStandardBodyRowsIndexed formalRoot combinedBatch bOrder sJsonMap exclSet {} remSet
  let fixedSurfCounts ← IO.ofExcept ((← IO.ofExcept (reqField manifest "programReports" "manifest")).getObjVal? "surfaceCounts")
  let obsSurfCounts ← checkProgramSurfaceCounts combinedBatch fixedSurfCounts
  return (originalsOk.size, stdChecked, obsSurfCounts)

def runNamedFinal (binDir procRoot formalRoot desugarDir coverageDir batch2Dir expectationsPath outDir : System.FilePath)
    (verifyStagedReports : Bool := true) : IO Unit := do
  IO.FS.createDirAll outDir
  for stale in ["named-final-summary.json", "surface-preparation-rejections.json"] do
    let sp := outDir / stale
    if (← sp.pathExists) then IO.FS.removeFile sp
  let manifest ← readFileStrict (formalRoot / "exchange" / "desugar_export" / "exchange-manifest.json")
  let catalog ← loadCatalogInfo formalRoot

  -- 1. `batch2` checks (`op`, `failure`, `character`) + `checkBatch2Failure` + `batch2Character`
  let mut batch2Res : Array Json := #[]
  for feat in ["op", "failure", "character"] do
    let r ← checkBatch2Feature binDir (batch2Dir / feat) (outDir / s!"batch2-{feat}") feat
    batch2Res := batch2Res.push r
  let failRes ← checkBatch2Failure binDir (batch2Dir / "failure") (outDir / "batch2-failure-check") manifest
  let charDoc ← readFileStrict (batch2Dir / "character" / "corpus.json")
  let charInps ← IO.ofExcept (reqArr charDoc "inputs" "batch2/character")
  let charDefs := Json.mkObj (← charInps.toList.mapM fun i => do
    let nm ← IO.ofExcept (reqStr i "name" "char")
    let ds ← IO.ofExcept (reqArr i "definitions" "char")
    pure (nm, toJson ds.size))
  let expCharDefs ← IO.ofExcept ((← IO.ofExcept (reqField manifest "batch2Character" "manifest")).getObjVal? "definitions")
  if canonical charDefs != canonical expCharDefs then
    throw (IO.userError "batch2/character: definition counts differ from manifest")

  -- 2. Staged `batch3` reports (k3, k4, m1, t3) when staged mode enabled
  if verifyStagedReports then
    for nm in ["k3", "k4", "m1", "t3"] do
      let rep ← readFileStrict (desugarDir / "batch3" / s!"{nm}-exchange-results.json")
      let inps ← IO.ofExcept (reqArr rep "inputs" s!"batch3/{nm}")
      let sc ← IO.ofExcept (reqNat rep "surface_checks" s!"batch3/{nm}")
      if inps.isEmpty || sc == 0 then
        throw (IO.userError s!"batch3/{nm}: empty stage report")

  -- 3. `checkCoverageExports`
  let covExportSummary ← checkCoverageExports coverageDir manifest

  -- 4. `checkWidth`
  let widthSummary ← checkWidth binDir desugarDir (outDir / "width-smoke") manifest

  -- 5. Stream `named-programs-{builtins,stdlib,coverage,corpus}.json` for `checkRepoRelativeRouting`,
  --    `checkProgramSurfaceCounts` inventory, P1 outside classification, and mutation base items
  let nv ← IO.ofExcept (reqField manifest "namedVersions" "manifest")
  let cVer ← IO.ofExcept (reqNat nv "corpus" "namedVersions")
  let tVer ← IO.ofExcept (reqNat nv "table" "namedVersions")
  -- The manifest records the versions it was made from; they must be the current exchange versions.
  let covVer ← IO.ofExcept ((namedVersionsCurrent nv).mapError IO.userError)

  let loadSidecar (p : System.FilePath) (expV : Nat) (lbl : String) (checkTbl : Bool) :
      IO (StreamHeader × Array (String × String) × Std.HashMap String (ByteArray × Json)) := do
    let orderRef ← IO.mkRef (#[] : Array (String × String))
    let mapRef ← IO.mkRef ({} : Std.HashMap String (ByteArray × Json))
    let hdr ← streamArrayFile p "inputs" fun _ _ raw => do
      let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"{lbl}: invalid UTF-8")
      let row ← IO.ofExcept (parseStrict txt)
      let g ← IO.ofExcept (reqStr row "group" lbl)
      let n ← IO.ofExcept (reqStr row "name" lbl)
      let pk := g ++ "\x00" ++ n
      if (← mapRef.get).contains pk then throw (IO.userError s!"{lbl}: duplicate input ({g}, {n})")
      orderRef.modify (·.push (g, n))
      mapRef.modify (·.insert pk (raw, row))
    if (hdr.get? "version") != some (toJson expV) then
      throw (IO.userError s!"{lbl}: version mismatch (expected {expV})")
    if checkTbl then
      let some st := hdr.get? "standardTable" | throw (IO.userError s!"{lbl}: missing standardTable")
      if canonical st != canonical catalog.identityJson then
        throw (IO.userError s!"{lbl}: standardTable identity mismatch")
    return (hdr, ← orderRef.get, ← mapRef.get)

  let (bHdr, bOrder, bMap) ← loadSidecar (desugarDir / "named-programs-builtins.json") tVer "builtins" true
  let (sHdr, sOrder, sMap) ← loadSidecar (desugarDir / "named-programs-stdlib.json") tVer "stdlib" true
  let (covHdr, covOrder, covMap) ← loadSidecar (desugarDir / "named-programs-coverage.json") covVer "coverage" false
  if bOrder != sOrder || bOrder != covOrder then
    throw (IO.userError "named-final: sidecar input keys or order differ")

  -- Check disjointness from independent-program-corpus.json
  let indDoc ← readFileStrict (desugarDir / "independent-program-corpus.json")
  let indInps ← IO.ofExcept (reqArr indDoc "inputs" "independent-program-corpus")
  let mut indKeys : Std.HashSet String := {}
  for ii in indInps do
    indKeys := indKeys.insert ((← IO.ofExcept (reqStr ii "group" "ind")) ++ "\x00" ++ (← IO.ofExcept (reqStr ii "name" "ind")))
  for (g, n) in bOrder do
    if indKeys.contains (g ++ "\x00" ++ n) then
      throw (IO.userError s!"named-final: ({g}, {n}) in both general and independent inputs")

  -- Load `routing-manifest.json` from processor repo
  let rmRel ← IO.ofExcept (reqStr manifest "routingManifest" "manifest")
  let routingArr ← match ← readFileStrict (procRoot / "crates" / "benitoite-cli" / "tests" / "desugar_export" / rmRel) with
    | .arr xs => pure xs
    | _ => throw (IO.userError "routing-manifest.json must be array")
  let mut routingExpMap : Std.HashMap String Json := {}
  for re in routingArr do
    let g ← IO.ofExcept (reqStr re "group" "routingManifest")
    let n ← IO.ofExcept (reqStr re "name" "routingManifest")
    let ex ← IO.ofExcept (reqArr re "excluded" "routingManifest")
    IO.ofExcept (checkRepoRelativeRouting n ex)
    routingExpMap := routingExpMap.insert (g ++ "\x00" ++ n) re

  -- Index `manifest.programs`
  let progArr ← IO.ofExcept (reqArr manifest "programs" "manifest")
  let mut progExpMap : Std.HashMap String Json := {}
  for pe in progArr do
    let g ← IO.ofExcept (reqStr pe "group" "manifest.programs")
    let n ← IO.ofExcept (reqStr pe "name" "manifest.programs")
    progExpMap := progExpMap.insert (g ++ "\x00" ++ n) pe

  if bOrder.size != routingExpMap.size || bOrder.size != progExpMap.size then
    throw (IO.userError s!"named-final: input count {bOrder.size} != routing {routingExpMap.size} / manifest {progExpMap.size}")

  -- Stream `named-programs-corpus.json`, validating routing, manifest.programs, P1 outside, and capturing mutation targets
  let goldenNamesRef ← IO.mkRef ({} : Std.HashSet String)
  let randomNamesRef ← IO.mkRef ({} : Std.HashSet String)
  let removedRef ← IO.mkRef ({} : Std.HashMap String (Array String))
  let excludedRef ← IO.mkRef ({} : Std.HashMap String (Array Json × Json))
  let defCountsRef ← IO.mkRef ({} : Std.HashMap String Nat)
  let surfCountsRef ← IO.mkRef ({} : Std.HashMap String Nat)
  let checkedOrderRef ← IO.mkRef (#[] : Array (String × String))
  let keptCorpusHashesRef ← IO.mkRef (#[] : Array (String × String))
  let keptAnnotsRef ← IO.mkRef (Std.HashMap.ofList [("tailMatch", (0, 0))])
  let totalDefsRef ← IO.mkRef (0 : Nat)
  let totalCovRef ← IO.mkRef (0 : Nat)
  let keptCovRef ← IO.mkRef (0 : Nat)
  let checkedCntRef ← IO.mkRef (0 : Nat)
  let partialsRef ← IO.mkRef (none : Option (Json × ByteArray × ByteArray))
  let methodsRef ← IO.mkRef (none : Option (Json × ByteArray × ByteArray))
  let opsRef ← IO.mkRef (none : Option (Json × ByteArray × ByteArray))

  let cHdr ← streamArrayFile (desugarDir / "named-programs-corpus.json") "inputs" fun idx _ raw => do
    if idx >= bOrder.size then throw (IO.userError "named-final: corpus has extra inputs")
    let txt ← match String.fromUTF8? raw with | some s => pure s | none => throw (IO.userError s!"corpus[{idx}]: invalid UTF-8")
    let item ← IO.ofExcept (parseStrict txt)
    let g ← IO.ofExcept (reqStr item "group" "corpus")
    let n ← IO.ofExcept (reqStr item "name" "corpus")
    if (g, n) != bOrder[idx]! then
      throw (IO.userError s!"named-final: corpus[{idx}] key ({g}, {n}) != sidecar")
    let pk := g ++ "\x00" ++ n
    if g == "golden" then goldenNamesRef.modify (·.insert n)
    else if g == "random" then randomNamesRef.modify (·.insert n)

    let (bRaw, bRow) := bMap[pk]!
    let (sRaw, sRow) := sMap[pk]!
    let (_, covRow) := covMap[pk]!
    let exclArr ← IO.ofExcept (reqArr item "excluded" pk)
    IO.ofExcept (checkRepoRelativeRouting n exclArr)
    let defs ← IO.ofExcept (reqArr item "definitions" pk)
    totalDefsRef.modify (· + defs.size)
    defCountsRef.modify (·.insert pk defs.size)

    -- Empty sidecar check on rejected inputs
    if !exclArr.isEmpty then
      let rustDiag := (item.getObjVal? "rustDiagnostic").toOption.getD Json.null
      excludedRef.modify (·.insert pk (exclArr, rustDiag))
      for (row, flds) in [(covRow, ["matches", "bindings"]), (bRow, ["primitives", "effects", "dataDecls"]), (sRow, ["functions", "impls", "standardRefs"])] do
        for f in flds do
          if (row.getObjVal? f).toOption != some (Json.arr #[]) then
            throw (IO.userError s!"{pk}: rejected input has non-empty sidecar field {f}")

    -- Routing entry comparison vs `routing-manifest.json`
    let mut routingScopes : Std.HashMap String Nat := {}
    let mut progScopes : Std.HashMap String Nat := {}
    let mut inScopeSurfs : Array Json := #[]
    for d in defs do
      let sc ← IO.ofExcept (reqField d "scope" pk)
      match sc with
      | .obj skvs =>
        if skvs.size != 1 then throw (IO.userError s!"{pk}: ambiguous scope")
        let (sk, sv) := skvs.toList.head!
        let rKey := if sk == "inScope" || sk == "accessor" then sk else s!"{sk}:{canonical sv}"
        routingScopes := routingScopes.insert rKey ((routingScopes[rKey]?.getD 0) + 1)
        progScopes := progScopes.insert sk ((progScopes[sk]?.getD 0) + 1)
        if sk == "inScope" then
          inScopeSurfs := inScopeSurfs.push (← IO.ofExcept (reqField sv "surface" pk))
      | _ => throw (IO.userError s!"{pk}: invalid scope")
    let covM := (← IO.ofExcept (reqArr covRow "matches" pk)).size
    let covB := (← IO.ofExcept (reqArr covRow "bindings" pk)).size
    let actRouting := Json.mkObj [
      ("group", Json.str g), ("name", Json.str n), ("version", toJson cVer),
      ("excluded", Json.arr exclArr),
      ("scopes", Json.mkObj (routingScopes.toList.map fun (k, v) => (k, toJson v))),
      ("coverage", if !exclArr.isEmpty then Json.null else Json.mkObj [("matches", toJson covM), ("bindings", toJson covB)])
    ]
    let some expRouting := routingExpMap[pk]? | throw (IO.userError s!"{pk}: missing from routing-manifest.json")
    if canonical actRouting != canonical expRouting then
      throw (IO.userError s!"{pk}: routing classification mismatch")

    -- Manifest program entry comparison
    let some pe := progExpMap[pk]? | throw (IO.userError s!"{pk}: missing from manifest.programs")
    let expExcl := (pe.getObjVal? "excluded").toOption.getD (Json.arr #[])
    if canonical (Json.arr exclArr) != canonical expExcl then
      throw (IO.userError s!"{pk}: excluded differs from manifest.programs")
    if defs.size != (← IO.ofExcept (reqNat pe "definitions" pk)) then
      throw (IO.userError s!"{pk}: definition count differs from manifest.programs")
    let expPScopes ← IO.ofExcept (reqField pe "scopes" pk)
    let actPScopes := Json.mkObj (progScopes.toList.map fun (k, v) => (k, toJson v))
    if canonical actPScopes != canonical expPScopes then
      throw (IO.userError s!"{pk}: scopes differ from manifest.programs")
    let mut implSet : Std.HashSet String := {}
    let mut freeSurf : Nat := 0
    for sf in inScopeSurfs do
      match sf.getObjVal? "implementation" with
      | .ok (.str imp) => implSet := implSet.insert imp
      | _ => freeSurf := freeSurf + 1
    let surfChecks := freeSurf + implSet.size
    if implSet.size != (← IO.ofExcept (reqNat pe "implementations" pk)) ||
       surfChecks != (← IO.ofExcept (reqNat pe "surfaceChecks" pk)) then
      throw (IO.userError s!"{pk}: implementations or surfaceChecks differs from manifest.programs")
    let outOfScopeCnt := progScopes.getD "outOfScope" 0
    surfCountsRef.modify (·.insert pk (surfChecks + outOfScopeCnt))
    if !exclArr.isEmpty then
      if !defs.isEmpty || covM + covB > 0 || (pe.getObjVal? "coverage").toOption != some Json.null then
        throw (IO.userError s!"{pk}: Rust rejection has definitions or coverage")
    else
      checkedCntRef.modify (· + 1)
      checkedOrderRef.modify (·.push (g, n))
      let actCov := Json.mkObj [("matches", toJson covM), ("bindings", toJson covB)]
      if canonical actCov != canonical (← IO.ofExcept (reqField pe "coverage" pk)) then
        throw (IO.userError s!"{pk}: coverage counts differ from manifest.programs")
      totalCovRef.modify (· + covM + covB)

    -- P1 outside reference check
    let outs ← IO.ofExcept (outsideReferences catalog.outsideNames bRow sRow)
    if !outs.isEmpty then
      if !exclArr.isEmpty then throw (IO.userError s!"{pk}: excluded input has outside references")
      removedRef.modify (·.insert pk outs)
    else
      keptCorpusHashesRef.modify (·.push (hashString (canonical item), hashBytes raw))
      keptAnnotsRef.modify (fun acc => addAnnotCounts acc item)
      if exclArr.isEmpty then
        keptCovRef.modify (· + covM + covB)

    -- Capture mutation targets
    if n.endsWith "named_partials.bnt" then partialsRef.set (some (item, bRaw, sRaw))
    if n.endsWith "named_methods.bnt" then methodsRef.set (some (item, bRaw, sRaw))
    if n.endsWith "named_operations.bnt" then opsRef.set (some (item, bRaw, sRaw))

  if (cHdr.get? "version") != some (toJson cVer) then
    throw (IO.userError s!"named-final: corpus version != {cVer}")
  let some cStbl := cHdr.get? "standardTable" | throw (IO.userError "named-final: corpus missing standardTable")
  if canonical cStbl != canonical catalog.identityJson then
    throw (IO.userError "named-final: corpus standardTable mismatch")

  -- Golden discovery & random 0..999 verification
  let discoveredGolden ← discoverGoldenRec (procRoot / "crates" / "benitoite-cli")
    (procRoot / "crates" / "benitoite-cli" / "testdata")
  let actualGolden ← goldenNamesRef.get
  if actualGolden.size != discoveredGolden.size || actualGolden.toArray.any (fun k => !discoveredGolden.contains k) then
    throw (IO.userError s!"named-final: golden set ({actualGolden.size}) != discovered testdata ({discoveredGolden.size})")
  let actualRandom ← randomNamesRef.get
  if actualRandom.size != 1000 || !(List.range 1000).all (fun s => actualRandom.contains s!"random-{s}.bnt") then
    throw (IO.userError s!"named-final: random set ({actualRandom.size}) != random-0..999.bnt")

  let removedMap ← removedRef.get
  let excludedMap ← excludedRef.get

  -- 6. Staged program reports, P1 scoped docs, desugar/builtins/coverage counts, surface-all & standard body checks, 10 named inputs, coverage reports
  let mut stagedSummaryFields : List (String × Json) := []
  if verifyStagedReports then
    -- Verify staged P1 `outside-inputs.json` and exact scoped documents (or `scoped-hashes.json`)
    let scopedDir := desugarDir / "p1-scope"
    verifyStagedScopedDocs scopedDir desugarDir bOrder removedMap (← defCountsRef.get)
      cHdr bHdr sHdr covHdr bMap sMap covMap (← keptCorpusHashesRef.get) (← keptAnnotsRef.get)
    -- Staged `program-desugar` report: full `evaluateProgramDesugarGate` (fixed outside + golden/random counts)
    let ddRep ← readFileStrict (desugarDir / "report.json")
    let byGroup := manifest.getObjVal? "p1OutsideByGroup" |>.toOption
    let expOutMap ← expectedInputsMap progArr byGroup
    let mut fixedNonEmpty : Std.HashMap String (Array String) := {}
    for (pk, nms) in expOutMap.toArray do
      if !nms.isEmpty then fixedNonEmpty := fixedNonEmpty.insert pk (nms.qsort (· < ·))
    if removedMap.size != fixedNonEmpty.size ||
        fixedNonEmpty.toArray.any (fun (pk, nms) => removedMap[pk]? != some nms) then
      throw (IO.userError "named-final: removed P1 inputs differ from manifest p1Outside")
    let (_, obsDesugarJson, ddErr?) ← IO.ofExcept (FormalSuite.Exchange.Group3Programs.evaluateProgramDesugarGate ddRep progArr removedMap)
    if let some err := ddErr? then
      throw (IO.userError s!"named-final: staged program-desugar failed: {err}")
    -- Staged `program-builtins` report (exact `inputs` list order + `checkedInputs`)
    let biRep ← readFileStrict (desugarDir / "builtin-report.json")
    let comparedOrder := (← checkedOrderRef.get).filter fun (g, n) => !removedMap.contains (g ++ "\x00" ++ n)
    let biInputs ← IO.ofExcept (reqArr biRep "inputs" "builtin-report.json")
    let biPairs ← biInputs.mapM fun row => do
      pure (← IO.ofExcept (reqStr row "group" "builtin.input"), ← IO.ofExcept (reqStr row "name" "builtin.input"))
    if (biRep.getObjVal? "errors").toOption != some (Json.arr #[]) ||
       (biRep.getObjValAs? Nat "summaryMismatchCount").toOption != some 0 ||
       (biRep.getObjValAs? Nat "nonconvergedCount").toOption != some 0 ||
       (biRep.getObjValAs? Nat "checkedInputs").toOption != some comparedOrder.size ||
       biPairs != comparedOrder then
      throw (IO.userError "named-final: staged program-builtins report invalid or input order differs")
    -- Staged `program-coverage` report
    let cpRep ← readFileStrict (desugarDir / "named-programs-coverage-report.json")
    let keptCov ← keptCovRef.get
    if keptCov == 0 ||
       (cpRep.getObjValAs? Nat "inputs").toOption != some (bOrder.size - removedMap.size) ||
       (cpRep.getObjValAs? Nat "cases").toOption != some keptCov ||
       (cpRep.getObjValAs? Nat "matched").toOption != some keptCov ||
       (cpRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
       (cpRep.getObjValAs? Nat "outOfScope").toOption != some 0 ||
       (cpRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
      throw (IO.userError "named-final: staged program-coverage report invalid")
    -- Staged `surface-all`: full strict ok, outside == removed, surfaceCounts, and checkStandardBodyRowsIndexed
    let (surfOrigOk, stdBodiesChecked, obsSurfCounts) ←
      verifyStagedSurfaceCheck formalRoot desugarDir manifest bOrder excludedMap removedMap (← surfCountsRef.get) sMap
    -- Staged 10 named input reports
    for entry in ← IO.ofExcept (reqArr manifest "named" "manifest.named") do
      let stem ← IO.ofExcept (reqStr entry "stem" "manifest.named")
      let nRep ← readFileStrict (desugarDir / s!"{stem}-surfaceCheck-report.json")
      if canonical ((nRep.getObjVal? "result").toOption.getD Json.null) != canonical (Json.mkObj [("ok", Json.bool true)]) then
        throw (IO.userError s!"named-final: staged {stem} was not accepted")
    -- Staged `allCoverageReport` & `futureCoverageReport`
    let allCovExp ← IO.ofExcept (reqField manifest "allCoverageReport" "manifest")
    let allCovGot ← readFileStrict (coverageDir / "report.json")
    for k in ["matched", "mismatched", "fuelExhausted"] do
      if (allCovGot.getObjVal? k).toOption.map canonical != (allCovExp.getObjVal? k).toOption.map canonical then
        throw (IO.userError s!"named-final: allCoverageReport.{k} mismatch")
    let futCovExp ← IO.ofExcept (reqField manifest "futureCoverageReport" "manifest")
    let futCovGot ← readFileStrict (coverageDir / "future-report.json")
    for k in ["matched", "mismatched", "fuelExhausted"] do
      if (futCovGot.getObjVal? k).toOption.map canonical != (futCovExp.getObjVal? k).toOption.map canonical then
        throw (IO.userError s!"named-final: futureCoverageReport.{k} mismatch")
    stagedSummaryFields := [
      ("stagedDesugarCounts", obsDesugarJson),
      ("stagedBuiltinsChecked", toJson comparedOrder.size),
      ("stagedCoverageMatched", toJson keptCov),
      ("stagedSurfaceOriginalsOk", toJson surfOrigOk),
      ("stagedStandardBodiesChecked", toJson stdBodiesChecked),
      ("stagedSurfaceCounts", obsSurfCounts)
    ]

  -- 7. `checkSpecialRejections` (3) & `checkProgramRejections` (6)
  let some mTarget := (← methodsRef.get) | throw (IO.userError "named-final: named_methods.bnt not found")
  let some oTarget := (← opsRef.get) | throw (IO.userError "named-final: named_operations.bnt not found")
  let some pTarget := (← partialsRef.get) | throw (IO.userError "named-final: named_partials.bnt not found")
  let specialRej ← checkSpecialRejections binDir (outDir / "special-rejections") cHdr bHdr sHdr mTarget oTarget
  let progRej ← checkProgramRejections binDir (outDir / "program-rejections") cHdr bHdr sHdr pTarget.1 pTarget.2.1 pTarget.2.2

  -- 8. `named-corpus.json` independent coverageDiff
  let namedCovP := coverageDir / "named-corpus.json"
  let namedCovDoc ← readFileStrict namedCovP
  -- `namedCoverageCases` must agree with the `named-` coverage export's cases.
  let expNamedCovCases ← IO.ofExcept ((namedCoverageCaseCount manifest).mapError IO.userError)
  let expNamedCovVer ← IO.ofExcept ((← IO.ofExcept (reqField manifest "coverageExports" "manifest")).getObjVal? "named-" >>= (·.getObjValAs? Nat "version"))
  if (namedCovDoc.getObjValAs? Nat "version").toOption != some expNamedCovVer ||
     (← IO.ofExcept (reqArr namedCovDoc "cases" "named-corpus")).size != expNamedCovCases then
    throw (IO.userError "named-final: named-corpus.json version or case count mismatch")
  let (_, namedCovRep?, _) ← runTool (binDir / "coverageDiff") #[namedCovP.toString] (outDir / "named-coverage-report.json")
  let ncr := namedCovRep?.getD Json.null
  if (ncr.getObjValAs? Nat "matched").toOption != some expNamedCovCases ||
     (ncr.getObjValAs? Nat "mismatched").toOption != some 0 ||
     (ncr.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError "named-final: named-corpus coverageDiff failed")

  -- 9. `checkExtensiblePackage` (5 mutations) & `checkNamedRejections` (6 mutations)
  let extPkgRes ← checkExtensiblePackage binDir formalRoot desugarDir (outDir / "extensible-package")
  let namedRejRes ← checkNamedRejections binDir desugarDir (outDir / "named-rejections")

  -- 10. Expectations & approval alignment (`formal-surface-expectations.json` + `expectedDiffSha256`)
  let allExps ← loadExpectations expectationsPath none
  -- No orphan expectation rows: a stage reads only the rows of the inputs it compares (the
  -- `surface-all` shards by input name, `budget-whole-inner` its own input), so a row naming no
  -- compared input would be checked by no stage (`ExpectationScope.orphanExpectationRow?`).
  let corpusInputs : Std.HashSet (String × String) := bOrder.foldl (fun s k => s.insert k) {}
  if let some orphan := FormalCore.Surface.ExpectationScope.orphanExpectationRow? allExps corpusInputs.contains then
    throw (IO.userError s!"named-final: expectation row {canonical ((orphan.getObjVal? "key").toOption.getD Json.null)} names no compared input (orphan row)")
  let mut expExclKeys : Std.HashSet String := {}
  let mut expOutsideKeys : Std.HashSet String := {}
  let mut matchedExpRows : Array Json := #[]
  for er in allExps do
    let key ← IO.ofExcept (reqField er "key" "expectation")
    let g ← IO.ofExcept (reqStr key "group" "expectation.key")
    let inp ← IO.ofExcept (reqStr key "input" "expectation.key")
    let kind ← IO.ofExcept (reqStr key "kind" "expectation.key")
    let cmp ← IO.ofExcept (reqStr er "comparison" "expectation")
    if inp == "budget-whole-inner" then continue
    if kind == "program" then
      let pk := g ++ "\x00" ++ inp
      if cmp == "excluded" then
        expExclKeys := expExclKeys.insert pk
        matchedExpRows := matchedExpRows.push er
      else if cmp == "notComparable" && (er.getObjValAs? String "reason").toOption == some "outOfScope" then
        expOutsideKeys := expOutsideKeys.insert pk
        matchedExpRows := matchedExpRows.push er
  if expExclKeys.size != excludedMap.size || excludedMap.toArray.any (fun (k, _) => !expExclKeys.contains k) then
    throw (IO.userError s!"named-final: excluded programs ({excludedMap.size}) != approved excluded expectations ({expExclKeys.size})")
  if expOutsideKeys.size != removedMap.size || removedMap.toArray.any (fun (k, _) => !expOutsideKeys.contains k) then
    throw (IO.userError s!"named-final: P1 outside programs ({removedMap.size}) != approved outOfScope expectations ({expOutsideKeys.size})")
  let expectedDiffSha256 := hashString (canonical (Json.arr allExps))

  -- 11. Emit `surface-preparation-rejections.json` and `named-final-summary.json`
  let prepSummary := Json.mkObj [("rejected", toJson (0 : Nat)), ("causes", Json.mkObj []), ("entries", Json.arr #[])]
  writePretty (outDir / "surface-preparation-rejections.json") prepSummary
  let totalDefs ← totalDefsRef.get
  let totalCov ← totalCovRef.get
  let summary := Json.mkObj ([
    ("passed", Json.bool true),
    ("batch2", Json.arr batch2Res),
    ("batch2Failure", failRes),
    ("batch2Character", charDefs),
    ("coverageExports", covExportSummary),
    ("width", widthSummary),
    ("routingInputs", toJson bOrder.size),
    ("goldenInputs", toJson actualGolden.size),
    ("randomInputs", toJson actualRandom.size),
    ("excludedInputs", toJson excludedMap.size),
    ("p1OutsideInputs", toJson removedMap.size),
    ("totalDefinitions", toJson totalDefs),
    ("totalCoverageEntries", toJson totalCov),
    ("namedCoverageMatched", (ncr.getObjVal? "matched").toOption.getD Json.null),
    ("namedCoverageMismatched", (ncr.getObjVal? "mismatched").toOption.getD Json.null),
    ("namedCoverageFuelExhausted", (ncr.getObjVal? "fuelExhausted").toOption.getD Json.null),
    ("specialRejections", specialRej),
    ("programRejections", progRej),
    ("extensiblePackage", extPkgRes),
    ("namedRejections", namedRejRes),
    ("approvedExpectationCount", toJson allExps.size),
    ("expectedDiffSha256", Json.str expectedDiffSha256),
    ("preparationRejections", prepSummary)
  ] ++ stagedSummaryFields)
  writePretty (outDir / "named-final-summary.json") summary
  IO.println s!"named-final: passed (inputs={bOrder.size}, defs={totalDefs}, cov={totalCov}, excluded={excludedMap.size}, outside={removedMap.size}, expectedDiffSha256={expectedDiffSha256.take 12})"


/-- `named-final` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let fRoot ← cliReqPathOpt args "--formal-root"
  let d ← cliReqPathOpt args "--desugar"
  let c ← cliReqPathOpt args "--coverage"
  let b2 ← cliReqPathOpt args "--batch2"
  let expP := (cliGetOpt args "--expectations").map System.FilePath.mk |>.getD (fRoot / "scripts" / "check" / "fixtures" / "formal-surface-expectations.json")
  let o ← cliReqPathOpt args "--output"
  -- Derive binary directory from the running executable so sandboxed `BENITOITE_FORMAL_REPO` works cleanly
  let binDir ← do
    let appDir? := (← IO.appPath).parent
    match appDir? with
    | some dir =>
      if (← (dir / "desugarDiff").pathExists) then pure dir
      else pure ((← resolveFormalRoot) / ".lake" / "build" / "bin")
    | none => pure ((← resolveFormalRoot) / ".lake" / "build" / "bin")
  -- Prefer staged sandbox processor directory (`<formalRoot>/processor`) before falling back to `BENITOITE_REPO`
  let procRoot ← do
    let stagedProc := fRoot / "processor"
    if (← (stagedProc / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "routing-manifest.json").pathExists) then
      pure stagedProc
    else
      match ← IO.getEnv "BENITOITE_REPO" with
      | some envProc =>
        let p := System.FilePath.mk envProc
        if (← (p / "crates" / "benitoite-cli" / "tests" / "desugar_export" / "routing-manifest.json").pathExists) then
          pure p
        else
          pure (← resolveRoots).processor
      | none => pure (← resolveRoots).processor
  runNamedFinal binDir procRoot fRoot d c b2 expP o (!cliHasFlag args "--no-staged-reports")
  return 0

end FormalSuite.Exchange.NamedFinal
