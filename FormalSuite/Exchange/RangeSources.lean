/-
Range-source and rejection verifiers:
- Verifies real-source SHA-256 digests and Rust observations (`rust-observed.json`) against
  independent `expected.json`, running all 6 comparison tools (`desugarDiff`, `builtinCheck`,
  `surfaceCheck`, `surfaceCheckAll`, `coverageProgramDiff`, `coverageDiff`) plus CLI `run`
  VM checks for cases declaring `runStdout`.
- Verifies all 3 contract counterparts (`contract-counterparts/expected.json`),
  `source-only-required` rejections, and all 16 independent rejection/counterpart fixtures.
- Verifies all 26 CLI reporting subset inputs (`report-expected.json`) in `check`/`test`/`doc` modes.
- Emits `summary.json` and `source-manifest.json` with the exact schema consumed by downstream
  manifest verification.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import FormalCore.Crypto.Sha256
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.ProcessExec
import FormalSuite.Exchange.Group4Range

namespace FormalSuite.Exchange.RangeSources
open Lean
open FormalCore.Crypto.Sha256
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalSuite.Exchange.Group4Range

private def sixToolsList : Array String := #[
  "desugarDiff", "builtinCheck", "surfaceCheck", "surfaceCheckAll", "coverageDiff", "coverageProgramDiff"
]

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def countSubstr (hay needle : String) : Nat :=
  if needle.isEmpty then 0 else (hay.splitOn needle).length - 1

private def runTimed (exe : System.FilePath) (args : Array String) (timeoutSec : Nat := 60) :
    IO (Nat × String × String × Bool × Nat) := do
  let res ← FormalCore.Sys.Process.runTimed { cmd := exe.toString, args := args, timeoutSec := some timeoutSec }
  return (res.exitCode, res.stdout, res.stderr, res.timedOut, res.elapsedMs)

private def redactLog (roots : RepoRoots) (s : String) : IO String := do
  let r1 := redactPaths roots s
  match ← IO.getEnv "HOME" with
  | some h => if !h.isEmpty then return r1.replace h "<home>" else return r1
  | none => return r1

/-! ## 1. Independent public range-syntax parser (`parseExpectedRange`) -/

private def parseIpv4Bits (s : String) : Option Nat := do
  let parts := s.splitOn "."
  if parts.length != 4 then none
  let mut acc : Nat := 0
  for p in parts do
    if p.isEmpty || (p.length > 1 && p.startsWith "0") then none
    let n ← p.toNat?
    if n > 255 then none
    acc := acc * 256 + n
  return acc

private def parseHexNat (s : String) : Option Nat := do
  if s.isEmpty || s.length > 4 then none
  let mut acc : Nat := 0
  for c in s.toList do
    let d : Option Nat :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    let v ← d
    acc := acc * 16 + v
  return acc

private def parseIpv6Bits (s : String) : Option Nat := do
  if !hasSubstr s ":" then none
  let halves := s.splitOn "::"
  if halves.length > 2 then none
  let groups : List Nat ← match halves with
    | [single] =>
      let gs := single.splitOn ":"
      if gs.length != 8 then none
      gs.mapM parseHexNat
    | [leftS, rightS] =>
      let lgs := if leftS.isEmpty then [] else leftS.splitOn ":"
      let rgs := if rightS.isEmpty then [] else rightS.splitOn ":"
      if lgs.length + rgs.length >= 8 then none
      let lns ← lgs.mapM parseHexNat
      let rns ← rgs.mapM parseHexNat
      pure (lns ++ List.replicate (8 - lns.length - rns.length) 0 ++ rns)
    | _ => none
  let mut acc : Nat := 0
  for g in groups do
    acc := acc * 65536 + g
  return acc

private def maskPrefix (bits width prefixLen : Nat) : Nat :=
  let shift := width - prefixLen
  (bits >>> shift) <<< shift

/-- Extract leading JSON string literal from `text`, returning `(decodedString, remainder)`. -/
private def splitLeadingJsonString (text : String) : Except String (String × String) := do
  let cs := text.toList.toArray
  if cs.isEmpty || cs[0]! != '"' then
    throw s!"expected leading JSON string in range syntax: {text}"
  let mut i : Nat := 1
  let mut escaped := false
  while i < cs.size do
    let c := cs[i]!
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if c == '"' then break
    i := i + 1
  if i >= cs.size then throw s!"unterminated JSON string in range syntax: {text}"
  let lit := String.ofList (cs.extract 0 (i + 1)).toList
  let rem := String.ofList (cs.extract (i + 1) cs.size).toList
  let j ← parseStrict lit
  let s ← j.getStr?
  return (s, rem)

def parseExpectedRange (text : String) : Except String Json := do
  let (value, rem) ← splitLeadingJsonString text
  if value.startsWith "/" then
    let isTree := value.endsWith "/**"
    let stripped := if isTree then (value.dropEnd 3).toString else value
    let segs : Array String :=
      if value == "/" || value == "/**" then #[]
      else (stripped.splitOn "/").filter (!·.isEmpty) |>.toArray
    return Json.mkObj [("path", Json.mkObj [(if isTree then "tree" else "exact", toJson segs)])]
  let host : Json ←
    if hasSubstr value "/" then
      match value.splitOn "/" with
      | [addrS, prefS] =>
        let some pref := prefS.toNat? | throw s!"invalid CIDR prefix: {value}"
        if let some v4 := parseIpv4Bits addrS then
          if pref > 32 then throw s!"IPv4 prefix > 32: {value}"
          pure (Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [
            ("family", Json.str "v4"), ("network", toJson (maskPrefix v4 32 pref)), ("prefixLen", toJson pref)
          ])])])
        else if let some v6 := parseIpv6Bits addrS then
          if pref > 128 then throw s!"IPv6 prefix > 128: {value}"
          pure (Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [
            ("family", Json.str "v6"), ("network", toJson (maskPrefix v6 128 pref)), ("prefixLen", toJson pref)
          ])])])
        else throw s!"invalid CIDR address: {value}"
      | _ => throw s!"invalid CIDR syntax: {value}"
    else if let some v4 := parseIpv4Bits value then
      pure (Json.mkObj [("ip", Json.mkObj [("exact", Json.mkObj [("family", Json.str "v4"), ("bits", toJson v4)])])])
    else if let some v6 := parseIpv6Bits value then
      pure (Json.mkObj [("ip", Json.mkObj [("exact", Json.mkObj [("family", Json.str "v6"), ("bits", toJson v6)])])])
    else
      let (kind, body) :=
        if value.startsWith "**." then ("many", (value.drop 3).toString)
        else if value.startsWith "*." then ("one", (value.drop 2).toString)
        else ("exact", value)
      let labels := (body.toLower.splitOn ".").toArray
      pure (Json.mkObj [("name", Json.mkObj [(kind, toJson labels)])])
  let rem1 := rem.trimAscii.toString
  let rem2 := if rem1.startsWith "," then (rem1.drop 1).toString.trimAscii.toString else rem1
  let portParts := rem2.splitOn ".."
  let some lo := (portParts.head!.trimAscii.toString).toNat? | throw s!"invalid port lo in '{text}'"
  let some hi := (portParts.getLast!.trimAscii.toString).toNat? | throw s!"invalid port hi in '{text}'"
  return Json.mkObj [("endpoint", Json.mkObj [("host", host), ("ports", Json.mkObj [("lo", toJson lo), ("hi", toJson hi)])])]

/-! ## 2. Independent rejection fixtures & contract-counterpart verification -/

private def rTop : Json := Json.str "top"
private def rTree : Json := Json.mkObj [("path", Json.mkObj [("tree", toJson #["data"])])]
private def rExact : Json := Json.mkObj [("path", Json.mkObj [("exact", toJson #["data", "a"])])]
private def rRootTree : Json := Json.mkObj [("path", Json.mkObj [("tree", toJson (#[] : Array String))])]
private def rBackup : Json := Json.mkObj [("path", Json.mkObj [("tree", toJson #["backup"])])]
private def rApiHost : Json := Json.mkObj [("name", Json.mkObj [("exact", toJson #["api", "example", "com"])])]
private def rEp (lo hi : Nat) : Json :=
  Json.mkObj [("endpoint", Json.mkObj [("host", rApiHost), ("ports", Json.mkObj [("lo", toJson lo), ("hi", toJson hi)])])]
private def rEpWide : Json :=
  Json.mkObj [("endpoint", Json.mkObj [
    ("host", Json.mkObj [("name", Json.mkObj [("many", toJson #["example", "com"])])]),
    ("ports", Json.mkObj [("lo", toJson (80 : Nat)), ("hi", toJson (443 : Nat))])
  ])]
private def rLanHost : Json :=
  Json.mkObj [("ip", Json.mkObj [("cidr", Json.mkObj [
    ("family", Json.str "v4"), ("network", toJson (3232235776 : Nat)), ("prefixLen", toJson (24 : Nat))
  ])])]

private def jBase (nm : String) : Json := Json.mkObj [("base", Json.mkObj [("name", Json.str nm)])]
private def rUnit : Json := jBase "Unit"
private def rStr : Json := jBase "String"
private def rOpaque (nm : String) (r : Json := rTop) : Json :=
  Json.mkObj [("opaqueApp", Json.mkObj [("name", Json.str nm), ("args", Json.arr #[]), ("ix", Json.mkObj [("fixed", r)])])]
private def rAtom (nm : String) (r : Json := rTop) : Json :=
  Json.mkObj [("name", Json.mkObj [("value", Json.str nm), ("ix", Json.mkObj [("fixed", r)])])]
private def rResult (a e : Json) : Json :=
  Json.mkObj [("data", Json.mkObj [("name", Json.str "Result"), ("args", Json.arr #[a, e])])]
private def rScopeErr : Json := Json.mkObj [("data", Json.mkObj [("name", Json.str "Scope.ScopeError"), ("args", Json.arr #[])])]
private def rHdr (names : List String) (params : List Json) (ret : Json) (eff : List Json := []) : Json :=
  Json.mkObj [
    ("tparams", Json.arr #[]), ("neffs", toJson (0 : Nat)), ("effParams", Json.arr #[]),
    ("names", toJson names), ("params", Json.arr params.toArray), ("ret", ret), ("eff", Json.arr eff.toArray),
    ("tparamKinds", Json.arr #[]), ("rangeParams", Json.arr #[]), ("proofSteps", Json.null)
  ]
private def rLocal (i : Nat) : Json := Json.mkObj [("local", Json.mkObj [("index", toJson i)])]
private def rLitStr (s : String) : Json := Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", Json.str s)])])])]
private def rCoreStr (s : String) : Json := Json.mkObj [("const", Json.mkObj [("value", Json.mkObj [("string", Json.mkObj [("value", Json.str s)])])])]
private def rCoreVar (i : Nat) : Json := Json.mkObj [("var", Json.mkObj [("index", toJson i)])]
private def rUnitCore : Json := Json.mkObj [("ret", Json.mkObj [("value", Json.mkObj [("const", Json.mkObj [("value", Json.str "unit")])])])]
private def rPrimCall (nm : String) (ranges : List Json) (labels : List String) (args : List Json) : Json :=
  let rs := ranges.toArray.map fun r => Json.mkObj [("fixed", r)]
  let pos := (List.range args.length).toArray.map toJson
  Json.mkObj [("call", Json.mkObj [
    ("callee", Json.mkObj [("primName", Json.mkObj [("name", Json.str nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr rs)])]),
    ("labels", toJson labels), ("positions", Json.arr pos), ("args", Json.arr args.toArray)
  ])]
private def rCoreApp (nm : String) (ranges : List Json) (args : List Json) : Json :=
  let rs := ranges.toArray.map fun r => Json.mkObj [("fixed", r)]
  Json.mkObj [("app", Json.mkObj [
    ("callee", Json.mkObj [("prim", Json.mkObj [("name", Json.str nm), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr rs)])]),
    ("args", Json.arr args.toArray)
  ])]

private def rDef (view : Array String) (key : String) (h body coreBody : Json) : Json :=
  let short := (key.drop 3).toString
  Json.mkObj [
    ("name", Json.str s!"{short}Def ({key})"),
    ("scope", Json.mkObj [("inScope", Json.mkObj [
      ("surface", Json.mkObj [
        ("header", h), ("body", body), ("dictParams", Json.arr #[]), ("implementation", Json.null), ("method", Json.null),
        ("supers", Json.arr #[]), ("effectiveProofSteps", Json.null), ("coverageView", toJson view), ("package", Json.str "author")
      ]),
      ("core", Json.mkObj [("header", h), ("body", coreBody), ("lambdaEffects", Json.arr #[]), ("supers", Json.arr #[])])
    ])]),
    ("annotations", Json.mkObj [])
  ]

private def mkRejPathCase (view : Array String) (contract : Json) (dynamic : Bool := false) : Json :=
  let pat := if dynamic then rLocal 1 else rLitStr "/data/**"
  let ty := rResult (rOpaque "Scope.PathIn" contract) rScopeErr
  let call := rPrimCall "Scope.checkPathIn" [contract] ["pattern", "path"] [pat, rLocal 0]
  let body := Json.mkObj [("bind", Json.mkObj [("shadow", Json.bool false), ("ty", ty), ("expr", call), ("rest", Json.mkObj [("last", Json.mkObj [("expr", Json.str "unit")])])])]
  let first := if dynamic then rCoreVar 1 else rCoreStr "/data/**"
  let bound := rCoreApp "Scope.checkPathIn" [contract] [first, rCoreVar 0]
  let core := Json.mkObj [("letIn", Json.mkObj [("bound", bound), ("body", rUnitCore)])]
  let (ps, ts) := if dynamic then (["pattern", "raw"], [rStr, rStr]) else (["raw"], [rStr])
  rDef view "fn:901" (rHdr ps ts rUnit) body core

private def mkRejWidenCase (view : Array String) (src dst : Json) : Json :=
  let ty := rOpaque "Http.RequestIn" dst
  let call := rPrimCall "Http.widenRequestIn" [src, dst] ["request"] [rLocal 0]
  let body := Json.mkObj [("bind", Json.mkObj [("shadow", Json.bool false), ("ty", ty), ("expr", call), ("rest", Json.mkObj [("last", Json.mkObj [("expr", Json.str "unit")])])])]
  let bound := rCoreApp "Http.widenRequestIn" [src, dst] [rCoreVar 0]
  let core := Json.mkObj [("letIn", Json.mkObj [("bound", bound), ("body", rUnitCore)])]
  rDef view "fn:901" (rHdr ["value"] [rOpaque "Http.RequestIn" src] rUnit) body core

private def mkRejEffectCase (view : Array String) (need : Json) (upper : List Json) (eff : String := "File.Read") : List Json :=
  let callee := rDef view "fn:900" (rHdr [] [] rUnit [rAtom eff need]) (Json.mkObj [("last", Json.mkObj [("expr", Json.str "unit")])]) rUnitCore
  let call := Json.mkObj [("call", Json.mkObj [
    ("callee", Json.mkObj [("funName", Json.mkObj [("name", Json.str "fn:900"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]),
    ("labels", Json.arr #[]), ("positions", Json.arr #[]), ("args", Json.arr #[])
  ])]
  let core := Json.mkObj [("app", Json.mkObj [
    ("callee", Json.mkObj [("fnRef", Json.mkObj [("name", Json.str "fn:900"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]),
    ("args", Json.arr #[])
  ])]
  let sample := rDef view "fn:901" (rHdr [] [] rUnit (upper.map (rAtom eff ·))) (Json.mkObj [("last", Json.mkObj [("expr", call)])]) core
  [callee, sample]

structure RejCaseSpec where
  name : String
  comparison : String -- "required" | "rust-rejects-lean-accepts" | "typing" | "accepted"
  reason? : Option String := none
  rustReason? : Option String := none
  index? : Option Json := none
  contract? : Option Json := none
  definitions : Nat
  nonTopRanges : Nat
  atomReasonExpected? : Option String := none
  defs : Array String → List Json

private def rejCaseSpecs : Array RejCaseSpec := #[
  { name := "required-not-covered", comparison := "required", reason? := some "notCovered",
    index? := some rTree, contract? := some rExact, definitions := 1, nonTopRanges := 3,
    defs := fun v => [mkRejPathCase v rExact false] },
  { name := "required-unknown", comparison := "required", reason? := some "unknownSource",
    index? := some rTop, contract? := some rTree, definitions := 1, nonTopRanges := 3,
    defs := fun v => [mkRejPathCase v rTree true] },
  { name := "request-widen-rejected", comparison := "rust-rejects-lean-accepts", reason? := some "unknownSource",
    index? := some rTop, contract? := some (rEp 443 443), definitions := 1, nonTopRanges := 7,
    defs := fun v => [mkRejWidenCase v (rEp 443 443) rEpWide] },
  { name := "effect-not-covered", comparison := "typing", rustReason? := some "notCovered",
    definitions := 2, nonTopRanges := 4, defs := fun v => mkRejEffectCase v rRootTree [rTree] },
  { name := "effect-atomic", comparison := "typing", rustReason? := some "atomicCoverOnly",
    definitions := 2, nonTopRanges := 6, defs := fun v => mkRejEffectCase v rRootTree [rBackup, rTree] },
  { name := "effect-top", comparison := "typing", rustReason? := some "unknownSource",
    atomReasonExpected? := some "unknownSource", definitions := 2, nonTopRanges := 2,
    defs := fun v => mkRejEffectCase v rTop [rRootTree] },
  { name := "effect-top-exceeded", comparison := "typing", rustReason? := some "unknownSource",
    atomReasonExpected? := some "budgetExceeded", definitions := 2, nonTopRanges := 2,
    defs := fun v => mkRejEffectCase v rTop [rRootTree] },
  { name := "required-not-covered-accepted", comparison := "accepted",
    definitions := 1, nonTopRanges := 3, defs := fun v => [mkRejPathCase v rTree false] },
  { name := "required-unknown-accepted", comparison := "accepted",
    definitions := 1, nonTopRanges := 0, defs := fun v => [mkRejPathCase v rTop true] },
  { name := "request-widen-rejected-accepted", comparison := "accepted",
    definitions := 1, nonTopRanges := 0, defs := fun v => [mkRejWidenCase v rTop rTop] },
  { name := "effect-not-covered-accepted", comparison := "accepted",
    definitions := 2, nonTopRanges := 4, defs := fun v => mkRejEffectCase v rRootTree [rRootTree] },
  { name := "effect-atomic-accepted", comparison := "accepted",
    definitions := 2, nonTopRanges := 4, defs := fun v => mkRejEffectCase v rRootTree [rRootTree] },
  { name := "effect-top-accepted", comparison := "accepted",
    definitions := 2, nonTopRanges := 0, defs := fun v => mkRejEffectCase v rTop [rTop] },
  { name := "atomic-union-rejected", comparison := "typing",
    definitions := 2, nonTopRanges := 6, defs := fun v => mkRejEffectCase v (rEp 0 9) [rEp 0 4, rEp 5 9] "Http.Connect" },
  { name := "atomic-left-accepted", comparison := "accepted",
    definitions := 2, nonTopRanges := 6, defs := fun v => mkRejEffectCase v (rEp 0 4) [rEp 0 4, rEp 5 9] "Http.Connect" },
  { name := "atomic-right-accepted", comparison := "accepted",
    definitions := 2, nonTopRanges := 6, defs := fun v => mkRejEffectCase v (rEp 5 9) [rEp 0 4, rEp 5 9] "Http.Connect" }
]

private def loadCatalogMeta (formalRoot : System.FilePath) : IO (Json × Array String × Array Json) := do
  let catP := formalRoot / "Benitoite" / "Exchange" / "standard" / "catalog.json"
  let (_, sha) ← hashFile catP
  let cat ← readFileStrict catP
  let rev ← IO.ofExcept (reqNat cat "revision" "catalog")
  let prof ← IO.ofExcept (reqStr cat "profile" "catalog")
  let stdTbl := Json.mkObj [("revision", toJson rev), ("profile", Json.str prof), ("digest", Json.str sha)]
  let dataArr ← IO.ofExcept (reqArr cat "data" "catalog")
  let mut view : Array String := #[]
  for d in dataArr do
    if (d.getObjValAs? Bool "extensible").toOption == some true then
      view := view.push (← IO.ofExcept (reqStr d "name" "catalog.data"))
  let effs ← IO.ofExcept (reqArr cat "effects" "catalog")
  return (stdTbl, view, effs)

private def buildRejectionFixtures (formalRoot : System.FilePath) : IO (Json × Json × Json) := do
  let (stdTbl, view, catEffs) ← loadCatalogMeta formalRoot
  let wideLim := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (1000 : Nat)), ("items", toJson (1000 : Nat))]),
    ("whole", Json.mkObj [("operations", toJson (10000 : Nat)), ("items", toJson (10000 : Nat))])
  ]
  let zeroBodyLim := Json.mkObj [
    ("body", Json.mkObj [("operations", toJson (0 : Nat)), ("items", toJson (1000 : Nat))]),
    ("whole", Json.mkObj [("operations", toJson (10000 : Nat)), ("items", toJson (10000 : Nat))])
  ]
  let mkScope (lim : Json) := Json.mkObj [
    ("patterns", Json.arr #[Json.mkObj [("text", Json.str "/data/**"), ("range", rTree)]]),
    ("hosts", Json.arr #[
      Json.mkObj [("text", Json.str "api.example.com"), ("pattern", rApiHost)],
      Json.mkObj [("text", Json.str "192.168.1.0/24"), ("pattern", rLanHost)]
    ]),
    ("limits", lim)
  ]
  let effsList := ["State", "File.Write", "File.Read", "Http.Connect"]
  let mut prims : Array Json := #[
    Json.mkObj [("name", Json.str "Scope.checkPathIn"), ("kind", Json.str "primitive"), ("owner", Json.null)],
    Json.mkObj [("name", Json.str "Http.checkRequestIn"), ("kind", Json.str "primitive"), ("owner", Json.null)],
    Json.mkObj [("name", Json.str "Http.widenRequestIn"), ("kind", Json.str "primitive"), ("owner", Json.null)]
  ]
  for eff in effsList do
    let some row := catEffs.find? (fun r => (r.getObjValAs? String "name").toOption == some eff)
      | throw (IO.userError s!"range-sources: missing catalog effect {eff}")
    for (kind, field) in [("operation", "ops"), ("issuer", "issuers")] do
      for k in ← IO.ofExcept (reqArr row field "catalog.effects") do
        prims := prims.push (Json.mkObj [("name", k), ("kind", Json.str kind), ("owner", Json.str eff)])
  let mut cInps : Array Json := #[]
  let mut bInps : Array Json := #[]
  let mut sInps : Array Json := #[]
  for spec in rejCaseSpecs do
    let lim := if spec.name == "effect-top-exceeded" then zeroBodyLim else wideLim
    cInps := cInps.push (Json.mkObj [
      ("group", Json.str "golden"), ("name", Json.str spec.name), ("excluded", Json.arr #[]),
      ("dataTypes", Json.arr #[]), ("definitions", Json.arr (spec.defs view).toArray),
      ("constants", Json.arr #[]), ("ops", Json.arr #[]), ("effects", Json.arr #[]),
      ("primOps", Json.arr #[]), ("classes", Json.arr #[]), ("impls", Json.arr #[]),
      ("issuerEffects", Json.arr #[]), ("handlerObservations", Json.arr #[]),
      ("scopeAcceptance", mkScope lim), ("candidates", Json.arr #[]), ("aliases", Json.arr #[]),
      ("records", Json.arr #[]), ("testers", Json.arr #[]), ("externals", Json.arr #[]),
      ("logicCertificates", Json.arr #[])
    ])
    bInps := bInps.push (Json.mkObj [
      ("group", Json.str "golden"), ("name", Json.str spec.name),
      ("primitives", Json.arr prims), ("effects", toJson effsList), ("dataDecls", Json.arr #[])
    ])
    sInps := sInps.push (Json.mkObj [
      ("group", Json.str "golden"), ("name", Json.str spec.name),
      ("functions", Json.arr #[]), ("impls", Json.arr #[]), ("standardRefs", Json.arr #[])
    ])
  let corpus := Json.mkObj [
    ("version", toJson (21 : Nat)), ("standardTable", stdTbl),
    ("annotations", Json.mkObj [("tailMatch", toJson #[0, 0])]), ("inputs", Json.arr cInps)
  ]
  let builtins := Json.mkObj [("version", toJson (10 : Nat)), ("standardTable", stdTbl), ("inputs", Json.arr bInps)]
  let stdlib := Json.mkObj [("version", toJson (10 : Nat)), ("standardTable", stdTbl), ("inputs", Json.arr sInps)]
  return (corpus, builtins, stdlib)

private partial def normalizeContract (typeNames : Std.HashMap String String) (caseName : String) :
    Json → Except String Json
  | .arr xs => .arr <$> xs.mapM (normalizeContract typeNames caseName)
  | .obj kvs => do
    if let some ty := kvs.get? "data" then
      let nm ← reqStr ty "name" s!"{caseName}.data"
      let lbl := typeNames.getD nm nm
      let args ← reqArr ty "args" s!"{caseName}.data"
      if lbl == "ScopeError" || lbl == "Scope.ScopeError" then
        if !args.isEmpty then throw s!"{caseName}: ScopeError has non-empty args"
        return Json.mkObj [("declaredType", Json.str "ScopeError")]
      let args' ← args.mapM (normalizeContract typeNames caseName)
      return Json.mkObj [("data", (ty.setObjVal! "name" (Json.str lbl)).setObjVal! "args" (.arr args'))]
    if let some lb := kvs.get? "lastBind" then
      let expanded := Json.mkObj [("bind", lb.setObjVal! "rest" (Json.mkObj [("last", Json.mkObj [("expr", Json.str "unit")])]))]
      return ← normalizeContract typeNames caseName expanded
    let mut pairs : List (String × Json) := []
    for (k, child) in kvs.toList do
      if k == "ix" then
        match child with
        | .obj ckvs =>
          if ckvs.size != 1 || (ckvs.get? "fixed").isNone then
            throw s!"{caseName}: unexpected range variable in ix"
          pairs := pairs ++ [(k, Json.mkObj [("fixed", Json.str "<contract>")])]
        | _ => throw s!"{caseName}: unexpected ix value"
      else if k == "ranges" then
        match child with
        | .arr rs => pairs := pairs ++ [(k, .arr (Array.replicate rs.size (Json.str "<contract>")))]
        | _ => throw s!"{caseName}: unexpected ranges value"
      else
        pairs := pairs ++ [(k, ← normalizeContract typeNames caseName child)]
    return Json.mkObj pairs
  | other => pure other

private def compareContractCounterparts (sourcesDir exportsDir outDir : System.FilePath)
    (rejCorpus : Json) : IO Json := do
  let expDoc ← readFileStrict (sourcesDir / "contract-counterparts" / "expected.json")
  let cases ← IO.ofExcept (reqArr expDoc "cases" "contract-counterparts/expected.json")
  let rejInputs ← IO.ofExcept (reqArr rejCorpus "inputs" "rejCorpus")
  let mut results : Array Json := #[]
  for c in cases do
    let nm ← IO.ofExcept (reqStr c "name" "counterpart")
    let fRel ← IO.ofExcept (reqStr c "file" "counterpart")
    let expSha ← IO.ofExcept (reqStr c "sha256" "counterpart")
    let changes ← IO.ofExcept (reqArr c "changes" "counterpart")
    let mut origTxt ← IO.FS.readFile (sourcesDir / s!"{nm}.bnt")
    for ch in changes do
      let arr ← IO.ofExcept ch.getArr?
      if arr.size != 2 then throw (IO.userError s!"{nm}: invalid change pair")
      let before ← IO.ofExcept arr[0]!.getStr?
      let after ← IO.ofExcept arr[1]!.getStr?
      if countSubstr origTxt before != 1 then
        throw (IO.userError s!"{nm}: ambiguous contract edit for '{before}'")
      origTxt := origTxt.replace before after
    let cpSrc := sourcesDir / "contract-counterparts" / fRel
    let cpTxt ← IO.FS.readFile cpSrc
    let (_, cpSha) ← hashFile cpSrc
    if cpTxt != origTxt || cpSha != expSha then
      throw (IO.userError s!"{nm}: counterpart changed outside its declared contract edits")
    let dir := exportsDir / "contract-counterparts" / nm
    let corpus ← readFileStrict (dir / "named-programs-corpus.json")
    let sidecar ← readFileStrict (dir / "named-programs-stdlib.json")
    if (corpus.getObjValAs? Nat "version").toOption != some 21 ||
       (sidecar.getObjValAs? Nat "version").toOption != some 10 ||
       canonical ((corpus.getObjVal? "standardTable").toOption.getD Json.null) !=
       canonical ((sidecar.getObjVal? "standardTable").toOption.getD Json.null) then
      throw (IO.userError s!"{nm}: counterpart corpus/stdlib version or standardTable mismatch")
    let cInps ← IO.ofExcept (reqArr corpus "inputs" nm)
    if cInps.size != 1 then throw (IO.userError s!"{nm}: expected 1 counterpart input")
    let defs ← IO.ofExcept (reqArr cInps[0]! "definitions" nm)
    if defs.size != 1 then throw (IO.userError s!"{nm}: expected 1 counterpart definition")
    let actual ← IO.ofExcept ((← IO.ofExcept (defs[0]!.getObjVal? "scope")).getObjVal? "inScope")
    let some ind := rejInputs.find? (fun r => (r.getObjValAs? String "name").toOption == some nm)
      | throw (IO.userError s!"{nm}: missing independent fixture")
    let indDefs ← IO.ofExcept (reqArr ind "definitions" nm)
    let hand ← IO.ofExcept ((← IO.ofExcept (indDefs[0]!.getObjVal? "scope")).getObjVal? "inScope")
    let sInps ← IO.ofExcept (reqArr sidecar "inputs" nm)
    if sInps.size != 1 then throw (IO.userError s!"{nm}: expected 1 stdlib input")
    let mut typeNames : Std.HashMap String String := {}
    for ref in ← IO.ofExcept (reqArr sInps[0]! "standardRefs" nm) do
      if (ref.getObjValAs? String "kind").toOption == some "data" then
        let ks ← IO.ofExcept (reqArr ref "keys" nm)
        if ks.size == 2 then
          typeNames := typeNames.insert (← IO.ofExcept ks[0]!.getStr?) (← IO.ofExcept ks[1]!.getStr?)
    let projectDef (inSc : Json) : Except String Json := do
      let surf ← reqField inSc "surface" nm
      let core ← reqField inSc "core" nm
      let mut sp : List (String × Json) := []
      for f in ["header", "body", "dictParams", "implementation", "method", "supers"] do
        sp := sp ++ [(f, ← normalizeContract typeNames nm (← reqField surf f nm))]
      let mut cp : List (String × Json) := []
      for f in ["header", "body", "lambdaEffects", "supers"] do
        cp := cp ++ [(f, ← normalizeContract typeNames nm (← reqField core f nm))]
      return Json.mkObj [("surface", Json.mkObj sp), ("core", Json.mkObj cp)]
    let projA ← IO.ofExcept (projectDef actual)
    let projB ← IO.ofExcept (projectDef hand)
    if canonical projA != canonical projB then
      throw (IO.userError s!"{nm}: contract-independent structure differs")
    writePretty (outDir / s!"{nm}-contract-structure.json") projA
    let rustDefName ← IO.ofExcept (reqStr defs[0]! "name" nm)
    let fieldsJson := Json.mkObj [
      ("surface", toJson #["header", "body", "dictParams", "implementation", "method", "supers"]),
      ("core", toJson #["header", "body", "lambdaEffects", "supers"])
    ]
    results := results.push (Json.mkObj [
      ("name", Json.str nm), ("matched", Json.bool true), ("fields", fieldsJson),
      ("sourceSha256", Json.str expSha),
      ("rustDefinition", Json.str rustDefName), ("independentDefinition", Json.str "fn:901")
    ])
  return Json.mkObj [
    ("status", Json.str "passed"),
    ("cases", Json.arr results),
    ("comparisons", toJson results.size),
    ("scope", Json.str "型と本体の全欄。契約・宣言同一性・lastBindのUnit展開を正規化。package/coverageViewは環境メタデータとして対象外")
  ]

private def checkRustRejectionRow (spec : RejCaseSpec) (observed : Json) : Except String Json := do
  if (observed.getObjValAs? Bool "accepted").toOption != some false then
    throw s!"{spec.name}: expected Rust accepted=false"
  let diags ← reqArr observed "diagnostics" spec.name
  if spec.comparison == "rust-rejects-lean-accepts" && diags.size != 1 then
    throw s!"{spec.name}: expected 1 diagnostic"
  let e0519 := diags.filter fun d => (d.getObjValAs? String "code").toOption == some "E0519"
  if e0519.size != 1 then throw s!"{spec.name}: expected 1 E0519 diagnostic, got {e0519.size}"
  let scope ← reqField (← reqField e0519[0]! "data" spec.name) "scope" spec.name
  let expReason := spec.reason?.getD (spec.rustReason?.getD "")
  let gotReason ← reqStr scope "reason" spec.name
  if gotReason != expReason then
    throw s!"{spec.name}: Rust scope reason '{gotReason}' != '{expReason}'"
  let mut fields : List (String × Json) := [("rustReason", Json.str gotReason), ("rustCode", Json.str "E0519")]
  if spec.comparison == "required" || spec.comparison == "rust-rejects-lean-accepts" then
    let defNm ← reqStr scope "definition" spec.name
    let pre ← reqNat scope "surfacePreorder" spec.name
    if defNm != "sample" || (scope.getObjVal? "definitionKind").isOk || pre != 0 then
      throw s!"{spec.name}: Rust scope key differs"
    let some idx := spec.index? | throw s!"{spec.name}: missing expected index"
    let bound : Json ← if canonical idx == canonical rTop then
      pure (Json.mkObj [("kind", Json.str "all")])
    else do
      let pObj ← reqField idx "path" spec.name
      match pObj with
      | .obj pkvs =>
        if let some (.arr segs) := pkvs.get? "tree" then
          let ss ← segs.mapM Json.getStr?
          pure (Json.mkObj [("kind", Json.str "pathTree"), ("path", Json.str ("/" ++ String.intercalate "/" ss.toList))])
        else if let some (.arr segs) := pkvs.get? "exact" then
          let ss ← segs.mapM Json.getStr?
          pure (Json.mkObj [("kind", Json.str "pathExact"), ("path", Json.str ("/" ++ String.intercalate "/" ss.toList))])
        else throw s!"{spec.name}: unexpected index.path"
      | _ => throw s!"{spec.name}: invalid index.path"
    let known ← reqField scope "known" spec.name
    if canonical known != canonical (Json.arr #[bound]) then
      throw s!"{spec.name}: Rust scope.known differs from expected bound"
    fields := fields ++ [
      ("sourceKey", Json.mkObj [("definition", Json.str defNm), ("surfacePreorder", toJson pre)]),
      ("requiredIndex", idx),
      ("contract", spec.contract?.getD Json.null)
    ]
  return Json.mkObj fields

private def runRejections (roots : RepoRoots) (formalRoot sourcesDir exportsDir outDir : System.FilePath)
    (sourceExpectedCases : Array Json) (rustMap : Std.HashMap String Json) : IO Json := do
  IO.FS.createDirAll outDir
  let (rejCorpus, rejBuiltins, rejStdlib) ← buildRejectionFixtures formalRoot
  let counterparts ← compareContractCounterparts sourcesDir exportsDir outDir rejCorpus
  -- Check source-only rejections
  let mut sourceOnly : Array Json := #[]
  for c in sourceExpectedCases do
    if (c.getObjValAs? String "comparison").toOption == some "source-only-required" then
      let nm ← IO.ofExcept (reqStr c "name" "source-only")
      let expRsn ← IO.ofExcept (reqStr c "reason" "source-only")
      let some act := rustMap[nm]? | throw (IO.userError s!"source-only rejection missing in rust-observed: {nm}")
      let diags ← IO.ofExcept (reqArr act "diagnostics" nm)
      if (act.getObjValAs? Bool "accepted").toOption != some false || diags.size != 1 ||
         (diags[0]!.getObjValAs? String "code").toOption != some "E0519" then
        throw (IO.userError s!"{nm}: source-only diagnostic mismatch")
      let sc ← IO.ofExcept ((← IO.ofExcept (diags[0]!.getObjVal? "data")).getObjVal? "scope")
      if (sc.getObjValAs? String "reason").toOption != some expRsn ||
         canonical ((sc.getObjVal? "known").toOption.getD Json.null) != canonical (Json.arr #[Json.mkObj [("kind", Json.str "all")]]) then
        throw (IO.userError s!"{nm}: source-only scope reason/known mismatch")
      sourceOnly := sourceOnly.push (Json.mkObj [
        ("name", Json.str nm), ("rustCode", Json.str "E0519"), ("rustReason", Json.str expRsn),
        ("requiredIndex", Json.str "top"), ("comparison", Json.str "Rust実ソースの手書き拒否期待")
      ])
  let binDir := roots.formal / ".lake" / "build" / "bin"
  let ddExe := binDir / "desugarDiff"
  let saExe := binDir / "surfaceCheckAll"
  let scExe := binDir / "surfaceCheck"
  let cInps ← IO.ofExcept (reqArr rejCorpus "inputs" "rejCorpus")
  let bInps ← IO.ofExcept (reqArr rejBuiltins "inputs" "rejBuiltins")
  let sInps ← IO.ofExcept (reqArr rejStdlib "inputs" "rejStdlib")
  let mut outcomes : Array Json := #[]
  let mut reqCount : Nat := 0
  let mut diffDirCount : Nat := 0
  let mut typingCount : Nat := 0
  let mut mainRustCount : Nat := 0
  let mut totalDefs : Nat := 0
  let mut totalNonTop : Nat := 0
  let rejKeyJson := Json.mkObj [("definition", Json.str "fn:901"), ("surfacePreorder", toJson (0 : Nat))]
  for spec in rejCaseSpecs do
    let inpDir := outDir / "inputs" / spec.name
    IO.FS.createDirAll inpDir
    let cRow := cInps.filter fun x => (x.getObjValAs? String "name").toOption == some spec.name
    let bRow := bInps.filter fun x => (x.getObjValAs? String "name").toOption == some spec.name
    let sRow := sInps.filter fun x => (x.getObjValAs? String "name").toOption == some spec.name
    if cRow.size != 1 || bRow.size != 1 || sRow.size != 1 then
      throw (IO.userError s!"rejections/{spec.name}: expected 1 row per sidecar")
    let cP := inpDir / "corpus.json"; let bP := inpDir / "builtins.json"; let sP := inpDir / "stdlib.json"
    writePretty cP (rejCorpus.setObjVal! "inputs" (.arr cRow))
    writePretty bP (rejBuiltins.setObjVal! "inputs" (.arr bRow))
    writePretty sP (rejStdlib.setObjVal! "inputs" (.arr sRow))
    -- 1. desugarDiff
    let ddRepP := outDir / s!"{spec.name}-desugarDiff.json"
    let (ddRc, _, ddErr, ddTo, _) ← runTimed ddExe #[cP.toString, bP.toString, sP.toString, ddRepP.toString] 30
    if ddTo || ddRc != 0 || !(← ddRepP.pathExists) then
      throw (IO.userError s!"rejections/{spec.name}: desugarDiff exit={ddRc}: {ddErr}")
    let dd ← readFileStrict ddRepP
    let expGDefs := Json.mkObj [("matched", toJson spec.definitions), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
    if canonical ((dd.getObjVal? "golden" >>= (·.getObjVal? "definitions")).toOption.getD Json.null) != canonical expGDefs ||
       (dd.getObjValAs? Nat "nonTopRanges").toOption != some spec.nonTopRanges then
      throw (IO.userError s!"rejections/{spec.name}: desugarDiff defs/nonTopRanges mismatch")
    -- 2. surfaceCheckAll
    let rejected : Bool := spec.comparison == "required" || spec.comparison == "typing"
    let expRc : Nat := if rejected then 1 else 0
    let saRepP := outDir / s!"{spec.name}-surfaceCheckAll.json"
    let (saRc, _, saErr, saTo, _) ← runTimed saExe #[cP.toString, bP.toString, sP.toString, saRepP.toString] 30
    if saTo || saRc != expRc || !(← saRepP.pathExists) then
      throw (IO.userError s!"rejections/{spec.name}: surfaceCheckAll exit={saRc} (expected {expRc}): {saErr}")
    let sa ← readFileStrict saRepP
    if (sa.getObjValAs? Nat "nonTopRanges").toOption != some spec.nonTopRanges then
      throw (IO.userError s!"rejections/{spec.name}: surfaceCheckAll nonTopRanges mismatch")
    let saCnts ← IO.ofExcept (reqField sa "counts" spec.name)
    let expSaCnts := Json.mkObj [
      ("matched", toJson (spec.definitions - expRc)), ("mismatched", toJson expRc),
      ("tailMatchNormalized", toJson (0 : Nat)), ("outOfScope", toJson (0 : Nat)),
      ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
    ]
    if canonical saCnts != canonical expSaCnts then
      throw (IO.userError s!"rejections/{spec.name}: surfaceCheckAll counts mismatch")
    -- 3. surfaceCheck (selected=fn:901)
    let scRepP := outDir / s!"{spec.name}-surfaceCheck.json"
    let (scRc, _, scErr, scTo, _) ← runTimed scExe #[cP.toString, bP.toString, sP.toString, "golden", spec.name, scRepP.toString, "fn:901"] 30
    if scTo || scRc != expRc || !(← scRepP.pathExists) then
      throw (IO.userError s!"rejections/{spec.name}: surfaceCheck exit={scRc} (expected {expRc}): {scErr}")
    let sc ← readFileStrict scRepP
    let actual ← IO.ofExcept (reqField sc "result" spec.name)
    if !rejected then
      if canonical actual != canonical (Json.mkObj [("ok", Json.bool true)]) then
        throw (IO.userError s!"rejections/{spec.name}: expected ok=true")
    else if spec.comparison == "required" then
      let expRsn := spec.reason?.getD ""
      let expRes := Json.mkObj [("ok", Json.bool false), ("cover", Json.mkObj [("key", rejKeyJson), ("reason", Json.str expRsn)])]
      if canonical actual != canonical expRes then
        throw (IO.userError s!"rejections/{spec.name}: surfaceCheck cover mismatch")
      let saOuts ← IO.ofExcept (reqArr sa "outcomes" spec.name)
      let some mm := saOuts.find? (fun o => (o.getObjValAs? String "category").toOption == some "mismatched")
        | throw (IO.userError s!"rejections/{spec.name}: missing mismatched outcome")
      let mmTxt := mm.compress
      if !hasSubstr mmTxt "required check is not covered:" || !hasSubstr mmTxt expRsn then
        throw (IO.userError s!"rejections/{spec.name}: surfaceCheckAll outcome missing required cover reason")
    else
      let expReason := "declared effect range does not cover the inferred range"
      let expErrObj := Json.mkObj [("reason", Json.str expReason), ("path", toJson #[0, 1, 1])]
      if (actual.getObjVal? "cover").isOk || (actual.getObjValAs? Bool "ok").toOption != some false ||
         canonical ((actual.getObjVal? "error").toOption.getD Json.null) != canonical expErrObj then
        throw (IO.userError s!"rejections/{spec.name}: surfaceCheck typing error mismatch")
      let saOuts ← IO.ofExcept (reqArr sa "outcomes" spec.name)
      let some mm := saOuts.find? (fun o => (o.getObjValAs? String "category").toOption == some "mismatched")
        | throw (IO.userError s!"rejections/{spec.name}: missing mismatched typing outcome")
      if (mm.getObjVal? "error" >>= (·.getObjValAs? String "reason")).toOption != some expReason ||
         (mm.getObjVal? "error" >>= (·.getObjVal? "path")).toOption.map canonical != some (canonical (toJson #[0, 1, 1])) then
        throw (IO.userError s!"rejections/{spec.name}: surfaceCheckAll typing error mismatch")
    let mut rowFields : List (String × Json) := [
      ("name", Json.str spec.name), ("comparison", Json.str spec.comparison),
      ("lean", actual), ("definitions", toJson spec.definitions), ("nonTopRanges", toJson spec.nonTopRanges)
    ]
    if spec.comparison == "rust-rejects-lean-accepts" && !rustMap.contains spec.name then
      throw (IO.userError s!"rejections/{spec.name}: missing Rust diagnosis for accepted difference")
    if let some obsRow := rustMap[spec.name]? then
      mainRustCount := mainRustCount + 1
      let rInfo ← IO.ofExcept (checkRustRejectionRow spec obsRow)
      match rInfo with
      | .obj kvs => rowFields := rowFields ++ kvs.toList
      | _ => pure ()
    if spec.comparison == "typing" && rustMap.contains spec.name then
      rowFields := rowFields ++ [("reasonComparison", Json.str "E0519と型付け拒否の一致。cover理由の直接一致とは数えない")]
    if spec.name == "effect-top" || spec.name == "effect-top-exceeded" then
      let expAtom := if spec.name == "effect-top" then "unknownSource" else "budgetExceeded"
      rowFields := rowFields ++ [
        ("reasonNote", Json.str "入口の被覆不足の診断は、原子の由来や予算を区別しない"),
        ("leanAtomReasonExpected", Json.str expAtom),
        ("leanAtomReasonObserved", Json.null)
      ]
    if spec.name == "effect-top-exceeded" then
      let prov ← readFileStrict (exportsDir / "effect-top-exceeded-provenance.json")
      if (prov.getObjValAs? Bool "numberingComplete").toOption != some true ||
         (prov.getObjValAs? Bool "lastRunExceeded").toOption != some true then
        throw (IO.userError "rejections/effect-top-exceeded: provenance mismatch")
      rowFields := rowFields ++ [
        ("rustProvenance", Json.mkObj [
          ("numberingComplete", (prov.getObjVal? "numberingComplete").toOption.getD Json.null),
          ("lastRunExceeded", (prov.getObjVal? "lastRunExceeded").toOption.getD Json.null),
          ("stop", (prov.getObjVal? "stop").toOption.getD Json.null),
          ("operations", (prov.getObjVal? "operations").toOption.getD Json.null)
        ]),
        ("leanProvenance", Json.mkObj [
          ("bodyOperationsLimit", toJson (0 : Nat)),
          ("lastRunExceededByDefinition", Json.bool true),
          ("atomFailureByDefinition", Json.str "budgetExceeded"),
          ("atomFailureObserved", Json.null)
        ])
      ]
    outcomes := outcomes.push (Json.mkObj rowFields)
    if spec.comparison == "required" then reqCount := reqCount + 1
    else if spec.comparison == "rust-rejects-lean-accepts" then diffDirCount := diffDirCount + 1
    else if spec.comparison == "typing" then typingCount := typingCount + 1
    totalDefs := totalDefs + spec.definitions
    totalNonTop := totalNonTop + spec.nonTopRanges
  if reqCount != 2 || diffDirCount != 1 || typingCount != 5 || mainRustCount != 7 then
    throw (IO.userError s!"rejections: counts mismatch (req={reqCount}, diffDir={diffDirCount}, typing={typingCount}, main={mainRustCount})")
  let summary := Json.mkObj [
    ("status", Json.str "passed"),
    ("contractCounterparts", counterparts),
    ("groups", toJson outcomes.size),
    ("sourceRejections", toJson (7 + sourceOnly.size)),
    ("sourceOnlyRejections", Json.arr sourceOnly),
    ("requiredIndependentExpectationComparisons", toJson (2 : Nat)),
    ("requiredSameInputDirectComparisons", toJson (0 : Nat)),
    ("typingRejectionComparisons", toJson (4 : Nat)),
    ("rustRejectsLeanAccepts", toJson (1 : Nat)),
    ("independentAtomicUnionRejections", toJson (1 : Nat)),
    ("acceptedCounterparts", toJson (8 : Nat)),
    ("definitions", toJson totalDefs),
    ("nonTopRanges", toJson totalNonTop),
    ("preparationRejected", toJson (0 : Nat)),
    ("outcomes", Json.arr outcomes)
  ]
  writePretty (outDir / "summary.json") summary
  return summary

/-! ## 3. 26 CLI report subset inputs (`checkReports`) -/

private def checkReports (roots : RepoRoots) (cliExe reportExpectedPath reportInputsDir outDir : System.FilePath) : IO Json := do
  IO.FS.createDirAll outDir
  let handoff ← readFileStrict reportExpectedPath
  let cases ← IO.ofExcept (reqArr handoff "cases" "report-expected.json")
  let mut checked : Nat := 0
  for c in cases do
    let fRel ← IO.ofExcept (reqStr c "file" "report case")
    let fName := (System.FilePath.mk fRel).fileName.getD fRel
    let src := reportInputsDir / fName
    let expSha ← IO.ofExcept (reqStr c "sha256" fName)
    let (_, actSha) ← hashFile src
    if actSha != expSha then
      throw (IO.userError s!"range-sources report-subset/{fName}: SHA-256 mismatch")
    let expected ← IO.ofExcept (reqField c "expected" fName)
    let isDoc := (expected.getObjValAs? Bool "doc").toOption == some true
    let modes : List String := if isDoc then ["doc"] else ["check", "test"]
    let stem := if fName.endsWith ".bnt" then (fName.dropEnd 4).toString else fName
    for mode in modes do
      let cmdArgs : Array String := match mode with
        | "doc" => #["test", "--doc", "--check", "--report=json", src.toString]
        | "test" => #["test", "--check", "--report=json", src.toString]
        | _ => #["check", "--report=json", src.toString]
      let (rc, stdout, stderr, timedOut, _) ← runTimed cliExe cmdArgs 30
      let label := s!"{stem}-{mode}"
      IO.FS.writeFile (outDir / s!"{label}.log") (← redactLog roots (stdout ++ stderr))
      let expExit ← IO.ofExcept (reqNat expected "exit" label)
      if timedOut || rc != expExit then
        throw (IO.userError s!"report-subset/{label}: exit={rc} (expected {expExit})")
      let rep ← IO.ofExcept (parseStrict stdout)
      let expComplete ← IO.ofExcept (reqBool expected "complete" label)
      if (rep.getObjValAs? Bool "complete").toOption != some expComplete then
        throw (IO.userError s!"report-subset/{label}: complete mismatch")
      let targets ← IO.ofExcept (reqArr rep "targets" label)
      if targets.isEmpty then throw (IO.userError s!"report-subset/{label}: empty targets")
      let target := targets[0]!
      if let .ok (.str expCode) := expected.getObjVal? "code" then
        let diags ← IO.ofExcept (reqArr rep "diagnostics" label)
        if !diags.any (fun d => (d.getObjValAs? String "code").toOption == some expCode) then
          throw (IO.userError s!"report-subset/{label}: missing expected code {expCode}")
        if let .ok (.str expReason) := expected.getObjVal? "reason" then
          let okRsn := diags.any fun d =>
            (d.getObjValAs? String "code").toOption == some expCode &&
            (d.getObjVal? "data" >>= (·.getObjVal? "scope") >>= (·.getObjValAs? String "reason")).toOption == some expReason
          if !okRsn then throw (IO.userError s!"report-subset/{label}: missing expected scope reason {expReason}")
        if (rep.getObjVal? "aggregateEffects").toOption.getD Json.null != Json.null then
          throw (IO.userError s!"report-subset/{label}: expected null aggregateEffects on error")
      else if !isDoc then
        let expEff ← IO.ofExcept (reqField expected "effects" label)
        if mode == "check" then
          let gotEff ← IO.ofExcept ((← IO.ofExcept (target.getObjVal? "main")).getObjVal? "effects")
          if canonical gotEff != canonical expEff then
            throw (IO.userError s!"report-subset/{label}: main effects mismatch")
        else
          let ts ← IO.ofExcept (reqArr target "tests" label)
          for t in ts do
            if canonical ((t.getObjVal? "effects").toOption.getD Json.null) != canonical expEff then
              throw (IO.userError s!"report-subset/{label}: test effects mismatch")
      else
        let exs ← IO.ofExcept (reqArr target "docExamples" label)
        if exs.isEmpty then throw (IO.userError s!"report-subset/{label}: empty docExamples")
        let ex0 := exs[0]!
        let expEff ← IO.ofExcept (reqField expected "effects" label)
        if canonical ((ex0.getObjVal? "effects").toOption.getD Json.null) != canonical expEff then
          throw (IO.userError s!"report-subset/{label}: doc effects mismatch")
        if let .ok expDocTests := expected.getObjVal? "docExampleTests" then
          if canonical ((ex0.getObjVal? "tests").toOption.getD Json.null) != canonical expDocTests then
            throw (IO.userError s!"report-subset/{label}: docExampleTests mismatch")
        if let .ok (.str expDiagCode) := expected.getObjVal? "diagnosticCode" then
          if !hasSubstr ex0.compress expDiagCode then
            throw (IO.userError s!"report-subset/{label}: missing doc diagnosticCode {expDiagCode}")
      checked := checked + 1
  let res := Json.mkObj [("inputs", toJson cases.size), ("commands", toJson checked), ("status", Json.str "passed")]
  writePretty (outDir / "summary.json") res
  return res

/-! ## 4. Main `range-sources` entrypoint -/

def runRangeSources (roots : RepoRoots) (formalRoot exportsDir sourcesDir reportExpectedPath reportInputsDir cliExe outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  for stale in ["summary.json", "p1-scope.json", "range-rejections.json", "report-subset.json"] do
    let sp := outDir / stale
    if (← sp.pathExists) then IO.FS.removeFile sp
  let expPath := sourcesDir / "expected.json"
  let expected ← readFileStrict expPath
  let (_, expSha) ← hashFile expPath
  let expCases ← IO.ofExcept (reqArr expected "cases" "range-sources expected.json")
  let obsDoc ← readFileStrict (exportsDir / "rust-observed.json")
  let observed ← IO.ofExcept obsDoc.getArr?
  let obsNames ← observed.mapM fun c => IO.ofExcept (reqStr c "name" "rust-observed")
  let expNames ← expCases.mapM fun c => IO.ofExcept (reqStr c "name" "expected.json")
  if obsNames != expNames then
    throw (IO.userError "range-sources: missing/extra source routing between rust-observed.json and expected.json")
  let mut rustMap : Std.HashMap String Json := {}
  for row in observed do
    rustMap := rustMap.insert (← IO.ofExcept (reqStr row "name" "rust-observed")) row

  let binDir := roots.formal / ".lake" / "build" / "bin"
  let ddExe := binDir / "desugarDiff"
  let biExe := binDir / "builtinCheck"
  let scExe := binDir / "surfaceCheck"
  let scaExe := binDir / "surfaceCheckAll"
  let cpExe := binDir / "coverageProgramDiff"
  let cdExe := binDir / "coverageDiff"

  let mut successes : Array Json := #[]
  let mut exclusions : Array Json := #[]
  let mut nonTopPairs : List (String × Json) := []
  let mut topPairs : List (String × Json) := []
  let mut definitions : Nat := 0
  let mut coverageEntries : Nat := 0
  let mut surfaceOutcomes : Array Json := #[]

  for i in [:expCases.size] do
    let c := expCases[i]!
    let actual := observed[i]!
    let nm ← IO.ofExcept (reqStr c "name" "case")
    let fRel ← IO.ofExcept (reqStr c "file" nm)
    let srcPath := sourcesDir / fRel
    let expSrcSha ← IO.ofExcept (reqStr c "sha256" nm)
    let (_, actSrcSha) ← hashFile srcPath
    if actSrcSha != expSrcSha then
      throw (IO.userError s!"range-sources/{nm}: source SHA-256 mismatch")
    let expExit ← IO.ofExcept (reqNat c "exit" nm)
    if (actual.getObjValAs? Bool "accepted").toOption != some (expExit == 0) then
      throw (IO.userError s!"range-sources/{nm}: acceptance mismatch")
    let actDiags ← IO.ofExcept (reqArr actual "diagnostics" nm)
    let actCodes ← actDiags.mapM fun d => IO.ofExcept (reqStr d "code" nm)
    let expCodes : Array String ← match c.getObjVal? "codes" with
      | .ok (.arr xs) => xs.mapM fun x => IO.ofExcept x.getStr?
      | _ => pure #[]
    if actCodes != expCodes then
      throw (IO.userError s!"range-sources/{nm}: codes {actCodes.toList} != {expCodes.toList}")
    if expExit != 0 then
      if (c.getObjValAs? String "comparison").toOption == some "excluded" then
        exclusions := exclusions.push (Json.mkObj [
          ("name", Json.str nm), ("codes", toJson expCodes),
          ("excluded", (c.getObjVal? "excluded").toOption.getD (Json.arr #[]))
        ])
      continue
    let caseDir := exportsDir / nm
    let caseOut := outDir / nm
    IO.FS.createDirAll caseOut
    let rawCorpus ← readFileStrict (caseDir / "named-programs-corpus.json")
    let cInps ← IO.ofExcept (reqArr rawCorpus "inputs" nm)
    if cInps.isEmpty then throw (IO.userError s!"range-sources/{nm}: empty corpus inputs")
    let item0 := cInps[0]!
    let expDefCnt ← IO.ofExcept (reqNat c "definitions" nm)
    let defs ← IO.ofExcept (reqArr item0 "definitions" nm)
    if (rawCorpus.getObjValAs? Nat "version").toOption != some 21 ||
       (item0.getObjVal? "excluded").toOption != some (Json.arr #[]) ||
       defs.size != expDefCnt then
      throw (IO.userError s!"range-sources/{nm}: corpus version/excluded/definitions mismatch")
    for d in defs do
      let sc ← IO.ofExcept (reqField d "scope" nm)
      if !(sc.getObjVal? "inScope").isOk && !(sc.getObjVal? "accessor").isOk then
        throw (IO.userError s!"range-sources/{nm}: excluded body inside accepted source")
    -- Strip top-level `candidates` on each input entry
    let cleanedInps := cInps.map fun entry => entry.setObjVal! "candidates" (Json.arr #[])
    let cleanCorpus := rawCorpus.setObjVal! "inputs" (.arr cleanedInps)
    let cleanP := caseOut / "corpus.json"
    writePretty cleanP cleanCorpus
    let n := countNonTopRanges cleanCorpus
    let minNonTop ← IO.ofExcept (reqNat c "nonTopRangesMinimum" nm)
    if n < minNonTop then
      throw (IO.userError s!"range-sources/{nm}: nonTopRanges={n} < minimum {minNonTop}")
    if let .ok expExact := c.getObjValAs? Nat "nonTopRanges" then
      if n != expExact then
        throw (IO.userError s!"range-sources/{nm}: nonTopRanges={n} != expected {expExact}")
    if minNonTop > 0 then nonTopPairs := nonTopPairs ++ [(nm, toJson n)]
    else topPairs := topPairs ++ [(nm, toJson n)]
    -- Check `required`
    if let .ok (.arr reqRules) := c.getObjVal? "required" then
      let actReq ← IO.ofExcept (reqArr actual "required" nm)
      for rule in reqRules do
        let rDef ← IO.ofExcept (reqStr rule "definition" nm)
        let rPre ← IO.ofExcept (reqNat rule "surfacePreorder" nm)
        let rDecl ← IO.ofExcept (reqStr rule "declaration" nm)
        let rIdx ← IO.ofExcept (reqStr rule "index" nm)
        let parsedIdx ← IO.ofExcept (parseExpectedRange rIdx)
        let matchedRules := actReq.filter fun r =>
          (r.getObjValAs? String "definition").toOption == some ("." ++ rDef) &&
          (r.getObjValAs? Nat "surfacePreorder").toOption == some rPre &&
          (r.getObjValAs? String "declaration").toOption == some rDecl
        if matchedRules.size != 1 ||
           canonical ((matchedRules[0]!.getObjVal? "ranges").toOption.getD Json.null) != canonical (Json.arr #[Json.arr #[parsedIdx]]) then
          throw (IO.userError s!"range-sources/{nm}: required index/key mismatch")
    -- Check `sourceLine` + `bounds`
    if let .ok srcLine := c.getObjValAs? Nat "sourceLine" then
      let srcTxt ← IO.FS.readFile srcPath
      let parts := srcTxt.splitOn "File.readTextIn"
      if parts.length < 2 then throw (IO.userError s!"range-sources/{nm}: File.readTextIn not found")
      let before := parts.head!
      let lineNo := (before.splitOn "\n").length
      if lineNo != srcLine then
        throw (IO.userError s!"range-sources/{nm}: sourceLine {lineNo} != {srcLine}")
      let startByte := before.utf8ByteSize
      let positions ← IO.ofExcept (reqArr actual "positions" nm)
      if !positions.any (fun p => (p.getObjValAs? Nat "start").toOption == some startByte) then
        throw (IO.userError s!"range-sources/{nm}: source span start={startByte} lost")
      let effs ← IO.ofExcept ((← IO.ofExcept (defs[0]!.getObjVal? "scope" >>= (·.getObjVal? "inScope") >>= (·.getObjVal? "surface") >>= (·.getObjVal? "header"))).getObjVal? "eff")
      let effArr ← IO.ofExcept effs.getArr?
      let mut gotBounds : Std.HashSet String := {}
      for a in effArr do
        let segs ← IO.ofExcept (a.getObjVal? "name" >>= (·.getObjVal? "ix") >>= (·.getObjVal? "fixed") >>= (·.getObjVal? "path") >>= (·.getObjVal? "tree") >>= (·.getArr?))
        if segs.isEmpty then throw (IO.userError s!"range-sources/{nm}: empty shorthand tree")
        gotBounds := gotBounds.insert (← IO.ofExcept segs[0]!.getStr?)
      let expBoundsArr ← IO.ofExcept (reqArr c "bounds" nm)
      let mut expBounds : Std.HashSet String := {}
      for b in expBoundsArr do
        let pr ← IO.ofExcept (parseExpectedRange (← IO.ofExcept b.getStr?))
        let segs ← IO.ofExcept (pr.getObjVal? "path" >>= (·.getObjVal? "tree") >>= (·.getArr?))
        expBounds := expBounds.insert (← IO.ofExcept segs[0]!.getStr?)
      if gotBounds.size != expBounds.size || !expBounds.toArray.all (gotBounds.contains ·) then
        throw (IO.userError s!"range-sources/{nm}: shorthand atoms mismatch")
    if nm == "user-spelling" then
      if (actual.getObjVal? "required").toOption != some (Json.arr #[]) then
        throw (IO.userError "range-sources/user-spelling: same spelling recognized as standard Scope rule")
    let bP := caseDir / "named-programs-builtins.json"
    let sP := caseDir / "named-programs-stdlib.json"
    let cStdTbl ← IO.ofExcept (reqField rawCorpus "standardTable" nm)
    for tblP in [bP, sP] do
      let t ← readFileStrict tblP
      if (t.getObjValAs? Nat "version").toOption != some 10 ||
         canonical ((t.getObjVal? "standardTable").toOption.getD Json.null) != canonical cStdTbl then
        throw (IO.userError s!"range-sources/{nm}: table version or identity mismatch")
    -- 1. desugarDiff
    let ddRepP := caseOut / "desugar.json"
    let (ddRc, _, ddErr, ddTo, _) ← runTimed ddExe #[cleanP.toString, bP.toString, sP.toString, ddRepP.toString] 60
    if ddTo || ddRc != 0 || !(← ddRepP.pathExists) then
      throw (IO.userError s!"range-sources/{nm}: desugarDiff exit={ddRc}: {ddErr}")
    let dd ← readFileStrict ddRepP
    let expGDefs := Json.mkObj [("matched", toJson expDefCnt), ("mismatched", toJson (0 : Nat)),
      ("outside", toJson (0 : Nat)), ("excluded", toJson (0 : Nat))]
    if canonical ((dd.getObjVal? "golden" >>= (·.getObjVal? "definitions")).toOption.getD Json.null) != canonical expGDefs ||
       (dd.getObjValAs? Nat "nonTopRanges").toOption != some n then
      throw (IO.userError s!"range-sources/{nm}: desugarDiff defs/nonTopRanges mismatch")
    -- 2. builtinCheck
    let biRepP := caseOut / "builtins.json"
    let (biRc, _, biErr, biTo, _) ← runTimed biExe #[cleanP.toString, bP.toString, sP.toString, biRepP.toString] 60
    if biTo || biRc != 0 || !(← biRepP.pathExists) then
      throw (IO.userError s!"range-sources/{nm}: builtinCheck exit={biRc}: {biErr}")
    let bi ← readFileStrict biRepP
    if (bi.getObjVal? "errors").toOption != some (Json.arr #[]) || (bi.getObjValAs? Nat "checkedInputs").toOption != some 1 then
      throw (IO.userError s!"range-sources/{nm}: builtinCheck mismatch")
    -- 3. surfaceCheck + surfaceCheckAll
    let scRepP := caseOut / "surface.json"
    let (scRc, scOut, scErr, scTo, _) ← runTimed scExe #[cleanP.toString, bP.toString, sP.toString, "golden", nm, scRepP.toString] 60
    let scLog := scOut ++ scErr
    IO.FS.writeFile (caseOut / "surface.log") scLog
    let expRej? := c.getObjVal? "preparationRejected" |>.toOption
    let diag := let t := scLog.trimAscii.toString; if t.startsWith "surfaceCheck: " then (t.drop "surfaceCheck: ".length).toString else t
    let surfOutcome : Json ← if !scTo && scRc == 2 && !diag.isEmpty && expRej?.map canonical == some (canonical (Json.arr #[Json.str diag])) then
      pure (Json.mkObj [("name", Json.str nm), ("outcome", Json.str "preparationRejected"), ("causes", Json.arr #[Json.str diag])])
    else if !scTo && expRej?.isNone && scRc == 0 && (← scRepP.pathExists) &&
        canonical (((← readFileStrict scRepP).getObjVal? "result").toOption.getD Json.null) == canonical ((c.getObjVal? "surface").toOption.getD Json.null) then do
      let saRepP := caseOut / "surface-all.json"
      let (saRc, _, saErr, saTo, _) ← runTimed scaExe #[cleanP.toString, bP.toString, sP.toString, saRepP.toString] 60
      if saTo || saRc != 0 || !(← saRepP.pathExists) then
        throw (IO.userError s!"range-sources/{nm}: surfaceCheckAll exit={saRc}: {saErr}")
      let sa ← readFileStrict saRepP
      let stdKeys : Array String ← match c.getObjVal? "standardBodyKeys" with
        | .ok (.arr xs) => xs.mapM fun x => IO.ofExcept x.getStr?
        | _ => pure #[]
      let outs ← IO.ofExcept (reqArr sa "outcomes" nm)
      let mut actStdKeys : Array String := #[]
      for row in outs do
        if (row.getObjValAs? Bool "standardBody").toOption == some true then
          actStdKeys := actStdKeys.push (← IO.ofExcept (reqStr row "definition" nm))
      let expSaCnts := Json.mkObj [
        ("matched", toJson expDefCnt), ("mismatched", toJson (0 : Nat)), ("tailMatchNormalized", toJson (0 : Nat)),
        ("outOfScope", toJson (0 : Nat)), ("lazyRestriction", toJson (0 : Nat)), ("preparationFailure", toJson (0 : Nat))
      ]
      let expStdBodies := Json.mkObj [("checked", toJson stdKeys.size), ("tailNotCompared", toJson stdKeys.size)]
      let same :=
        canonical ((sa.getObjVal? "counts").toOption.getD Json.null) == canonical expSaCnts &&
        canonical ((sa.getObjVal? "standardBodies").toOption.getD Json.null) == canonical expStdBodies &&
        actStdKeys.qsort (· < ·) == stdKeys.qsort (· < ·) &&
        (sa.getObjValAs? Bool "tailMatchAgrees").toOption == some true &&
        (sa.getObjValAs? Nat "nonTopRanges").toOption == some n &&
        (sa.getObjVal? "preparationErrors").toOption == some (Json.arr #[])
      pure (Json.mkObj [("name", Json.str nm), ("outcome", Json.str (if same then "matched" else "mismatched"))])
    else
      pure (Json.mkObj [("name", Json.str nm), ("outcome", Json.str "mismatched"), ("exit", toJson scRc)])
    surfaceOutcomes := surfaceOutcomes.push surfOutcome
    -- 4. coverageProgramDiff
    let covP := caseDir / "named-programs-coverage.json"
    let covDoc ← readFileStrict covP
    let mut covSize : Nat := 0
    for ci in ← IO.ofExcept (reqArr covDoc "inputs" nm) do
      covSize := covSize + (← IO.ofExcept (reqArr ci "matches" nm)).size + (← IO.ofExcept (reqArr ci "bindings" nm)).size
    let cpRepP := caseOut / "coverage.json"
    let expCpRc : Nat := if covSize > 0 then 0 else 1
    let (cpRc, _, cpErr, cpTo, _) ← runTimed cpExe #[covP.toString, bP.toString, cpRepP.toString] 60
    if cpTo || cpRc != expCpRc || !(← cpRepP.pathExists) then
      throw (IO.userError s!"range-sources/{nm}: coverageProgramDiff exit={cpRc} (expected {expCpRc}): {cpErr}")
    let cpRep ← readFileStrict cpRepP
    if (cpRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
       (cpRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 ||
       (cpRep.getObjValAs? Nat "matched").toOption != some covSize then
      throw (IO.userError s!"range-sources/{nm}: coverageProgramDiff counts mismatch")
    coverageEntries := coverageEntries + covSize
    -- 5. Optional VM run check (`runStdout`)
    if let .ok (.str expStdout) := c.getObjVal? "runStdout" then
      let runEff ← IO.ofExcept (reqStr c "runEffects" nm)
      let (vmRc, vmOut, vmErr, vmTo, _) ← runTimed cliExe #["run", srcPath.toString, "--allow-effects", runEff] 30
      IO.FS.writeFile (caseOut / "vm.log") (vmOut ++ vmErr)
      if vmTo || vmRc != 0 || vmOut != expStdout then
        throw (IO.userError s!"range-sources/{nm}: CLI run mismatch (exit={vmRc}, stdout={vmOut})")
    if (surfOutcome.getObjValAs? String "outcome").toOption == some "matched" then
      let defKeys ← defs.mapM fun d => IO.ofExcept (reqStr d "name" nm)
      let bDoc ← readFileStrict bP
      let bInps ← IO.ofExcept (reqArr bDoc "inputs" nm)
      let tableEntriesJson ← match bInps[0]? with
        | some (Json.obj bkvs) =>
          let mut pairs : List (String × Json) := []
          for (bk, bv) in bkvs.toList do
            match bv with
            | .arr arr =>
              if arr.all (fun e => match e with | .obj _ => true | _ => false) then
                let nms := arr.map fun e => (e.getObjVal? "name").toOption.getD Json.null
                pairs := pairs ++ [(bk, Json.arr nms)]
            | _ => pure ()
          pure (Json.mkObj pairs)
        | _ => pure (Json.mkObj [])
      successes := successes.push (Json.mkObj [
        ("name", Json.str nm), ("definitions", toJson expDefCnt),
        ("definitionKeys", toJson defKeys), ("tableEntries", tableEntriesJson),
        ("nonTopRanges", toJson n),
        ("coverageEntries", toJson covSize), ("allDefinitionsChecked", Json.bool true)
      ])
      definitions := definitions + expDefCnt

  if coverageEntries == 0 then
    throw (IO.userError "range-sources: empty program coverage only")

  -- 6. Independent 1-case coverageDiff check
  let indCov := Json.mkObj [
    ("version", toJson (8 : Nat)), ("seedXor", toJson (0 : Nat)), ("randomCases", toJson (0 : Nat)),
    ("boundaryCases", toJson (1 : Nat)), ("kinds", Json.mkObj []),
    ("cases", Json.arr #[Json.mkObj [
      ("name", Json.str "ranged-function"), ("decls", Json.arr #[]),
      ("ty", Json.mkObj [
        ("kind", Json.str "function"), ("names", toJson #["value"]),
        ("params", Json.arr #[Json.mkObj [("kind", Json.str "integer"), ("args", Json.arr #[])]]),
        ("ret", Json.mkObj [("kind", Json.str "integer"), ("args", Json.arr #[])]),
        ("eff", Json.arr #[rAtom "File.Write" rTree])
      ]),
      ("arms", Json.arr #[Json.mkObj [("guarded", Json.bool false), ("alts", Json.arr #[Json.mkObj [("kind", Json.str "wild")]])]]),
      ("pattern", Json.mkObj [("kind", Json.str "wild")]),
      ("expected", Json.mkObj [("exhaustive", Json.bool true), ("uncovered", Json.null), ("unreachable", Json.arr #[])]),
      ("irrefutable", Json.bool true), ("irrefutableWitness", Json.null),
      ("coverageView", Json.arr #[]), ("package", Json.str "author")
    ]])
  ]
  let indCovP := outDir / "independent-coverage.json"
  let indCovRepP := outDir / "independent-coverage-report.json"
  writePretty indCovP indCov
  let (cdRc, _, cdErr, cdTo, _) ← runTimed cdExe #[indCovP.toString, indCovRepP.toString] 60
  if cdTo || cdRc != 0 || !(← indCovRepP.pathExists) then
    throw (IO.userError s!"range-sources: independent coverageDiff exit={cdRc}: {cdErr}")
  let cdRep ← readFileStrict indCovRepP
  if (cdRep.getObjValAs? Nat "matched").toOption != some 1 ||
     (cdRep.getObjValAs? Nat "mismatched").toOption != some 0 ||
     (cdRep.getObjValAs? Nat "fuelExhausted").toOption != some 0 then
    throw (IO.userError "range-sources: independent coverageDiff counts != (1, 0, 0)")

  -- 7. Rejections + contract counterparts
  let rejections ← runRejections roots formalRoot sourcesDir exportsDir (outDir / "rejections") expCases rustMap
  -- 8. 26 CLI report subset cases
  let reports ← checkReports roots cliExe reportExpectedPath reportInputsDir (outDir / "report-subset")

  let matchedOuts := surfaceOutcomes.filter fun o => (o.getObjValAs? String "outcome").toOption == some "matched"
  let mismatchedOuts := surfaceOutcomes.filter fun o => (o.getObjValAs? String "outcome").toOption == some "mismatched"
  let prepRejOuts := surfaceOutcomes.filter fun o => (o.getObjValAs? String "outcome").toOption == some "preparationRejected"
  let mut causeCounts : Std.HashMap String Nat := {}
  for o in surfaceOutcomes do
    if let .ok (.arr cs) := o.getObjVal? "causes" then
      for cJ in cs do
        if let .ok csStr := cJ.getStr? then
          causeCounts := causeCounts.insert csStr ((causeCounts[csStr]?.getD 0) + 1)
  let causeObj := Json.mkObj (causeCounts.toList.map fun (k, v) => (k, toJson v))
  let surfSummary := Json.mkObj [
    ("outcomes", Json.arr surfaceOutcomes),
    ("counts", Json.mkObj [
      ("matched", toJson matchedOuts.size), ("mismatched", toJson mismatchedOuts.size),
      ("preparationRejected", toJson prepRejOuts.size)
    ]),
    ("preparationCauses", causeObj)
  ]
  let rejSrcCnt ← IO.ofExcept (reqNat rejections "sourceRejections" "rejections")
  let statusStr := if mismatchedOuts.isEmpty then "passed" else "failed"
  let summary := Json.mkObj [
    ("reportSubset", reports),
    ("status", Json.str statusStr),
    ("surfaceCheck", surfSummary),
    ("groups", toJson successes.size),
    ("definitions", toJson definitions),
    ("rejections", toJson rejSrcCnt),
    ("excluded", toJson exclusions.size),
    ("nonTopRanges", Json.mkObj nonTopPairs),
    ("topCompatibility", Json.mkObj topPairs),
    ("sixEntries", toJson sixToolsList),
    ("successes", Json.arr successes),
    ("exclusions", Json.arr exclusions),
    ("programCoverageEntries", toJson coverageEntries),
    ("rejectionReport", rejections)
  ]
  let manifest := Json.mkObj [
    ("expectedSha256", Json.str expSha),
    ("sourceCases", Json.arr expCases),
    ("successes", Json.arr successes),
    ("exclusions", Json.arr exclusions),
    ("rejections", (rejections.getObjVal? "outcomes").toOption.getD (Json.arr #[]))
  ]
  writePretty (outDir / "source-manifest.json") manifest
  writePretty (outDir / "summary.json") summary
  if !mismatchedOuts.isEmpty then
    throw (IO.userError s!"range-sources: {mismatchedOuts.size} surface check mismatches")
  IO.println s!"range-sources: passed (groups={successes.size}, defs={definitions}, rejections={rejSrcCnt}, excluded={exclusions.size}, coverage={coverageEntries})"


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

/-- `range-sources` command entry point. -/
def cliMain (args : List String) : IO UInt32 := do
  let roots ← resolveRoots
  let fRoot ← cliReqPathOpt args "--formal-root"
  let exp ← cliReqPathOpt args "--exports"
  let srcs ← cliReqPathOpt args "--sources"
  let repExp ← cliReqPathOpt args "--report-expected"
  let repIn ← cliReqPathOpt args "--report-inputs"
  let cli ← cliReqPathOpt args "--cli"
  let o ← cliReqPathOpt args "--output"
  runRangeSources roots fRoot exp srcs repExp repIn cli o
  return 0

end FormalSuite.Exchange.RangeSources
