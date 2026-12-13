/-
Full Lean implementation of the `interval` full-comparison stage
(corresponding to `tests/test_interval_exchange.py`, `tests/interval_source_compare.py`,
`tests/interval_vm_compare.py`, `tests/interval_range_vm.py`, and `tests/interval_shift_vm.py`).

Executes:
1. Observation & exclusion inventory validation (positive + negative probes).
2. Independent VM comparisons (`vm/`, `vm/range/`, `vm/shifts/`) when `--vm-dir` is passed.
3. Real-source reader/correspondence verification (`--source-dir`), writing `source-summary.json`.
4. Real-source Rust/Lean interval analysis comparison (`--rust-dir`, repeatable), writing
   `real-source-<i>/source-analysis-*.report.json`, `real-source-<i>/source-analysis-summary.json`,
   and `real-source-summary.json`.
5. Independent 5-profile fixtures (`base`, `flow`, `width`, `range`, `domain`) + `flow-containers`,
   fuel selection, `profile-manifest.json`, `fuel-selection.json`, negative/boundary probes,
   and `intervalDiff` CLI IO/argument exit-2 boundary checks.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Benitoite.Interval.Exchange
import FormalCore.Json.Strict
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs
import FormalCore.Sys.Process
import FormalSuite.Interval.Compare
import FormalSuite.Interval.Vm

namespace FormalSuite.Interval.Stage
open Lean
open Benitoite.Interval.Exchange
open FormalCore.Json.Strict
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs
open FormalCore.Sys.Process
open FormalSuite.Interval.Compare
open FormalSuite.Interval.Vm

-- ============================================================================
-- Compact builders for the 5 independent interval-corpus profiles
-- ============================================================================

private def intTy : Json := Json.mkObj [("base", Json.mkObj [("name", Json.str "Integer")])]
private def boolTy : Json := Json.mkObj [("base", Json.mkObj [("name", Json.str "Boolean")])]
private def baseTy (nm : String) : Json := Json.mkObj [("base", Json.mkObj [("name", Json.str nm)])]

private def litInt (n : Int) : Json :=
  Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("integer", Json.mkObj [("value", toJson n)])])])]

private def litBool (b : Bool) : Json :=
  Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [("boolean", Json.mkObj [("value", Json.bool b)])])])]

private def typedLit (nm : String) (v : Int) : Json :=
  let low :=
    if nm == "Integer8" then "integer8"
    else if nm == "Integer16" then "integer16"
    else if nm == "Integer32" then "integer32"
    else if nm == "UnsignedInteger16" then "unsignedInteger16"
    else if nm == "UnsignedInteger32" then "unsignedInteger32"
    else if nm == "UnsignedInteger64" then "unsignedInteger64"
    else if nm == "Byte" then "byte"
    else "integer"
  Json.mkObj [("literal", Json.mkObj [("value", Json.mkObj [(low, Json.mkObj [("value", toJson v)])])])]

private def binExpr (op : String) (lhs rhs : Json) (ty : Json := intTy) : Json :=
  Json.mkObj [("binary", Json.mkObj [("op", Json.str op), ("operand", ty), ("lhs", lhs), ("rhs", rhs)])]

private def lastBlk (expr : Json) : Json :=
  Json.mkObj [("last", Json.mkObj [("expr", expr)])]

private def closedRng (lo : Int) (hi : Option Int := none) : Json :=
  let hiV := hi.getD lo
  Json.mkObj [("closed", Json.arr #[Json.str (toString lo), Json.str (toString hiV)])]

private def widthDefs : List (String × Int × Int × Nat) := [
  ("Integer8", -128, 127, 8),
  ("Integer16", -32768, 32767, 16),
  ("Integer32", -(Int.ofNat (2 ^ 31)), Int.ofNat (2 ^ 31 - 1), 32),
  ("UnsignedInteger16", 0, 65535, 16),
  ("UnsignedInteger32", 0, Int.ofNat (2 ^ 32 - 1), 32),
  ("UnsignedInteger64", 0, Int.ofNat (2 ^ 64 - 1), 64)
]

private def mkWidths (val : Json) : Json :=
  Json.mkObj (widthDefs.map fun (nm, _, _, _) => (nm, val))

private def mkWidthsWith (own? : Option String) (ownVal : Json) (unknown : Bool := false) : Json :=
  Json.mkObj (widthDefs.map fun (nm, _, _, _) =>
    let v := if unknown then Json.str "top" else if own? == some nm then ownVal else Json.str "bottom"
    (nm, v))

private def mkAfter (ops saved peak : Nat) : Json :=
  Json.mkObj [
    ("body", zeroBodyStateJson),
    ("whole", Json.mkObj [
      ("operations", Json.str (toString ops)),
      ("saved", Json.str (toString saved)),
      ("peak", Json.str (toString peak))
    ])
  ]

private def mkContext (name : String) (bOps bSaved bPeak wOps wSaved wPeak nextKey : Nat) (unsupported : Bool := false) : Json :=
  let idents : Array Json := (Array.range nextKey).map fun i => Json.arr #[Json.str name, Json.str (toString i)]
  Json.mkObj [
    ("budget", Json.mkObj [
      ("body", Json.mkObj [
        ("operations", Json.str (toString bOps)),
        ("temporary", Json.str "0"),
        ("saved", Json.str (toString bSaved)),
        ("peak", Json.str (toString bPeak))
      ]),
      ("whole", Json.mkObj [
        ("operations", Json.str (toString wOps)),
        ("saved", Json.str (toString wSaved)),
        ("peak", Json.str (toString wPeak))
      ])
    ]),
    ("next", Json.arr #[Json.str name, Json.str (toString nextKey)]),
    ("identities", Json.arr idents),
    ("unsupported", Json.bool unsupported)
  ]

private def mkOpJson (op : String) (ty : Json := intTy) : Json :=
  if op == "neg" then Json.mkObj [("neg", ty)]
  else Json.mkObj [("binary", Json.str op), ("type", ty)]

private def mkWarn (name : String) (key : Nat) (op cause : String) (ty : Json := intTy) : Json :=
  Json.mkObj [
    ("key", Json.arr #[Json.str name, Json.str (toString key)]),
    ("operation", mkOpJson op ty),
    ("cause", Json.str cause)
  ]

private def mkEvent (name : String) (key : Nat) (op : String) (args : List Int) (outcome : Json) : Json :=
  Json.mkObj [
    ("key", Json.arr #[Json.str name, Json.str (toString key)]),
    ("operation", mkOpJson op),
    ("arguments", Json.arr (args.toArray.map fun n => Json.mkObj [("integer", Json.str (toString n))])),
    ("result", outcome)
  ]

private def normalInt (n : Int) : Json :=
  Json.mkObj [("normal", Json.mkObj [("integer", Json.str (toString n))])]

private def mkExpected (rng : Json) (ops saved peak : Nat)
    (warns : Array Json := #[]) (boolRng : Bool × Bool := (false, false))
    (other : Bool := false) (mayFail : Bool := false) (cov : String := "complete")
    (retInt? : Option Json := none) : Json :=
  let defRng := if cov == "complete" then Json.str "bottom" else Json.str "top"
  Json.mkObj [
    ("integer", rng),
    ("boolean", Json.arr #[Json.bool boolRng.1, Json.bool boolRng.2]),
    ("other", Json.bool other),
    ("mayFail", Json.bool mayFail),
    ("widths", mkWidths defRng),
    ("nonIntegerOther", Json.bool other),
    ("returnedInteger", retInt?.getD defRng),
    ("returnedWidths", mkWidths defRng),
    ("warnings", Json.arr warns),
    ("coverage", Json.str cov),
    ("after", mkAfter ops saved peak)
  ]

private def applyExtended (ex : Json) (own? : Option String := none) (rng : Json := Json.str "bottom")
    (unknown : Bool := false) : Json :=
  let other := (ex.getObjValAs? Bool "other").toOption.getD false
  let nonIntOther := unknown || (other && own?.isNone)
  ex |>.setObjVal! "widths" (mkWidthsWith own? rng unknown)
     |>.setObjVal! "nonIntegerOther" (Json.bool nonIntOther)

private def mkDef (label : String) (body : Json) (types : Array Json) (sources : Array Nat)
    (expect : Json) (evaluation : Json) : Json :=
  let name := "M." ++ label
  let expect' :=
    if (expect.getObjVal? "context").isOk then expect
    else
      let w := (expect.getObjVal? "after" >>= (·.getObjVal? "whole")).toOption.getD Json.null
      let ops := ((w.getObjValAs? String "operations").toOption.bind String.toNat?).getD 0
      let saved := ((w.getObjValAs? String "saved").toOption.bind String.toNat?).getD 0
      let peak := ((w.getObjValAs? String "peak").toOption.bind String.toNat?).getD 0
      let unsup := (expect.getObjValAs? String "coverage").toOption == some "unsupported"
      expect.setObjVal! "context" (mkContext name (ops - 1) saved peak ops 0 peak types.size unsup)
  let typesArr : Array Json := (Array.range types.size).map fun i =>
    Json.mkObj [("key", Json.arr #[Json.str name, Json.str (toString i)]), ("type", types[i]!)]
  let srcArr : Array Json := sources.map fun k => Json.arr #[Json.str name, Json.str (toString k)]
  Json.mkObj [
    ("name", Json.str name),
    ("kind", Json.str "function"),
    ("params", Json.arr #[]),
    ("rangeParams", Json.arr #[]),
    ("type", types[0]!),
    ("body", body),
    ("types", Json.arr typesArr),
    ("sourceKeys", Json.arr srcArr),
    ("expected", expect'),
    ("evaluation", evaluation)
  ]

private def mkInputOf (d : Json) (standards : Array Json := #[]) (apiAt : Array (Nat × String) := #[]) : Json :=
  let dn := (d.getObjValAs? String "name").toOption.getD ""
  let apiArr := apiAt.map fun (k, decl) =>
    Json.mkObj [("key", Json.arr #[Json.str dn, Json.str (toString k)]), ("declaration", Json.str decl)]
  Json.mkObj [
    ("name", Json.str dn),
    ("fuel", Json.str "0"),
    ("limits", Json.mkObj [
      ("body", Json.mkObj [("operations", Json.str "100000"), ("items", Json.str "100000")]),
      ("whole", Json.mkObj [("operations", Json.str "1000000"), ("items", Json.str "1000000")])
    ]),
    ("initial", Json.mkObj [("body", zeroBodyStateJson), ("whole", zeroUsageJson)]),
    ("constants", Json.arr #[]),
    ("standards", Json.arr standards),
    ("apiAt", Json.arr apiArr),
    ("modules", Json.arr #[Json.mkObj [("name", Json.str "M"), ("definitions", Json.arr #[d])]])
  ]

private def mkCallExpr (decl : String) (args : Array Json) (labels : Array Json)
    (positions : Array Nat) (primitive : Bool := false) : Json :=
  let headTag := if primitive then "primName" else "funName"
  Json.mkObj [("call", Json.mkObj [
    ("callee", Json.mkObj [(headTag, Json.mkObj [
      ("name", Json.str decl), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])
    ])]),
    ("labels", Json.arr labels),
    ("positions", toJson positions),
    ("args", Json.arr args)
  ])]

private def mkCorpus (profile : String) (inputs : Array Json) : Json :=
  Json.mkObj [
    ("kind", Json.str "interval-corpus"),
    ("version", toJson exchangeVersion),
    ("surfaceVersion", toJson embeddedSurfaceVersion),
    ("traversalVersion", toJson (1 : Nat)),
    ("profile", Json.str profile),
    ("inputs", Json.arr inputs)
  ]

private def corpusDefRows (c : Json) : Array Json := Id.run do
  let mut out : Array Json := #[]
  for inp in (c.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[] do
    for mod in (inp.getObjVal? "modules" >>= (·.getArr?)).toOption.getD #[] do
      for d in (mod.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[] do
        out := out.push d
  return out

private def computeSelectedFuel (c : Json) : Nat :=
  let totalTypes := (corpusDefRows c).foldl (init := 0) fun acc d =>
    acc + ((d.getObjVal? "types" >>= (·.getArr?)).toOption.getD #[]).size
  4 * totalTypes + 32

private def setCorpusFuel (c : Json) (fuel : Nat) : Json :=
  let inps := (c.getObjVal? "inputs" >>= (·.getArr?)).toOption.getD #[]
  c.setObjVal! "inputs" (Json.arr (inps.map fun i => i.setObjVal! "fuel" (Json.str (toString fuel))))

private def buildFiveProfileCorpora : Array Json := Id.run do
  let i64Min : Int := -(Int.ofNat (2 ^ 63))
  let i64Max : Int := Int.ofNat (2 ^ 63 - 1)
  -- 1. base (8 definitions)
  let mut baseDefs : Array Json := #[]
  for (lbl, n) in [("point", (42 : Int)), ("minimum", i64Min), ("maximum", i64Max)] do
    let ex := (mkExpected (closedRng n) 8 3 7)
      |>.setObjVal! "context" (mkContext ("M." ++ lbl) 7 3 7 8 0 7 2 false)
    baseDefs := baseDefs.push (mkDef lbl (lastBlk (litInt n)) #[intTy, intTy] #[] ex
      (Json.mkObj [("outcome", normalInt n), ("trace", Json.arr #[])]))
  for (lbl, op, a, b, rng, outcome, cause?) in [
    ("addition", "add", (8 : Int), (2 : Int), closedRng 10, normalInt 10, (none : Option String)),
    ("overflow", "add", i64Max, 1, Json.str "bottom", Json.mkObj [("failed", Json.str "overflow")], some "overflow"),
    ("division", "intDiv", 8, 0, Json.str "top", Json.mkObj [("failed", Json.str "zeroDivisor")], some "zeroDivisor"),
    ("remainder", "mod", 8, 0, Json.str "top", Json.mkObj [("failed", Json.str "zeroDivisor")], some "zeroDivisor")
  ] do
    let nm := "M." ++ lbl
    let hasC := cause?.isSome
    let warns := match cause? with | some c => #[mkWarn nm 1 op c] | none => #[]
    let saved := 5 + if hasC then 1 else 0
    let peak := 10 + if hasC then 1 else 0
    baseDefs := baseDefs.push (mkDef lbl (lastBlk (binExpr op (litInt a) (litInt b)))
      #[intTy, intTy, intTy, intTy] #[1]
      (mkExpected rng 12 saved peak warns (mayFail := hasC))
      (Json.mkObj [("outcome", outcome), ("trace", Json.arr #[mkEvent nm 1 op [a, b] outcome])]))
  let negOut := Json.mkObj [("failed", Json.str "overflow")]
  baseDefs := baseDefs.push (mkDef "negation"
    (lastBlk (Json.mkObj [("neg", Json.mkObj [("operand", intTy), ("inner", litInt i64Min)])]))
    #[intTy, intTy, intTy] #[1]
    (mkExpected (Json.str "bottom") 10 5 10 #[mkWarn "M.negation" 1 "neg" "overflow"] (mayFail := true))
    (Json.mkObj [("outcome", negOut), ("trace", Json.arr #[mkEvent "M.negation" 1 "neg" [i64Min] negOut])]))
  let baseCorpus := mkCorpus "base" (baseDefs.map mkInputOf)

  -- 2. flow (9 definitions + 1 expectedBody)
  let mut flowInps : Array Json := #[]
  flowInps := flowInps.push (mkInputOf (mkDef "returned"
    (lastBlk (Json.mkObj [("returnE", Json.mkObj [("ret", intTy), ("inner", litInt 7)])]))
    #[intTy, intTy, intTy] #[]
    (mkExpected (Json.str "bottom") 10 4 9 (retInt? := some (closedRng 7)))
    (Json.mkObj [("outcome", Json.mkObj [("returned", Json.mkObj [("integer", Json.str "7")])]), ("trace", Json.arr #[])])))
  for (lbl, op, a, b) in [("shortAnd", "and", false, true), ("shortOr", "or", true, false)] do
    flowInps := flowInps.push (mkInputOf (mkDef lbl
      (lastBlk (Json.mkObj [(op, Json.mkObj [("lhs", litBool a), ("rhs", litBool b)])]))
      #[boolTy, boolTy, boolTy, boolTy] #[]
      (mkExpected (Json.str "bottom") 12 5 11 (boolRng := (!a, a)))
      (Json.mkObj [("outcome", Json.mkObj [("normal", Json.mkObj [("boolean", Json.bool a)])]), ("trace", Json.arr #[])])))
  flowInps := flowInps.push (mkInputOf (mkDef "branch"
    (lastBlk (Json.mkObj [("ite", Json.mkObj [("cond", litBool true), ("yes", lastBlk (litInt 9)), ("no", lastBlk (litInt 10))])]))
    #[intTy, intTy, boolTy, intTy, intTy] #[]
    (mkExpected (closedRng 9) 16 6 13)
    (Json.mkObj [("outcome", normalInt 9), ("trace", Json.arr #[])])))
  let mut seqBody := lastBlk (litInt 99)
  for k in [:24] do
    let n : Int := Int.ofNat (23 - k)
    seqBody := Json.mkObj [("discard", Json.mkObj [("expr", litInt n), ("rest", seqBody)])]
  flowInps := flowInps.push (mkInputOf (mkDef "sequence" seqBody (Array.replicate 26 intTy) #[]
    (mkExpected (closedRng 99) 80 27 55)
    (Json.mkObj [("outcome", normalInt 99), ("trace", Json.arr #[])])))
  let ordBody := lastBlk (binExpr "add" (binExpr "add" (litInt 1) (litInt 1)) (binExpr "intDiv" (litInt 1) (litInt 0)))
  let zdFail := Json.mkObj [("failed", Json.str "zeroDivisor")]
  flowInps := flowInps.push (mkInputOf (mkDef "order" ordBody (Array.replicate 8 intTy) #[1, 2, 5]
    (mkExpected (closedRng (i64Min + 2) (some i64Max)) 20 10 16 #[mkWarn "M.order" 5 "intDiv" "zeroDivisor"] (mayFail := true))
    (Json.mkObj [("outcome", zdFail), ("trace", Json.arr #[
      mkEvent "M.order" 2 "add" [1, 1] (normalInt 2),
      mkEvent "M.order" 5 "intDiv" [1, 0] zdFail
    ])])))
  let ovFail := Json.mkObj [("failed", Json.str "overflow")]
  flowInps := flowInps.push (mkInputOf (mkDef "childFailure"
    (lastBlk (binExpr "intDiv" (binExpr "add" (litInt i64Max) (litInt 1)) (litInt 0)))
    (Array.replicate 6 intTy) #[1, 2]
    (mkExpected (Json.str "bottom") 15 8 13 #[mkWarn "M.childFailure" 2 "add" "overflow"] (mayFail := true))
    (Json.mkObj [("outcome", ovFail), ("trace", Json.arr #[mkEvent "M.childFailure" 2 "add" [i64Max, 1] ovFail])])))
  let indEx := (mkExpected (Json.str "top") 16 10 16 (boolRng := (true, true)) (other := true) (mayFail := true) (cov := "unsupported"))
    |>.setObjVal! "independent" (Json.arr #[
      Json.mkObj [
        ("key", Json.arr #[Json.str "M.independent", Json.str "2"]),
        ("integer", Json.str "top"), ("boolean", Json.arr #[Json.bool false, Json.bool false]),
        ("other", Json.bool false), ("widths", mkWidths (Json.str "bottom")),
        ("nonIntegerOther", Json.bool false), ("returnedInteger", Json.str "bottom"),
        ("returnedWidths", mkWidths (Json.str "bottom")),
        ("warnings", Json.arr #[mkWarn "M.independent" 2 "intDiv" "zeroDivisor"]),
        ("coverage", Json.str "complete")
      ],
      Json.mkObj [
        ("key", Json.arr #[Json.str "M.independent", Json.str "5"]),
        ("integer", closedRng 9), ("boolean", Json.arr #[Json.bool false, Json.bool false]),
        ("other", Json.bool false), ("widths", mkWidths (Json.str "bottom")),
        ("nonIntegerOther", Json.bool false), ("returnedInteger", Json.str "bottom"),
        ("returnedWidths", mkWidths (Json.str "bottom")),
        ("warnings", Json.arr #[]), ("coverage", Json.str "complete")
      ]
    ])
  flowInps := flowInps.push (mkInputOf (mkDef "independent"
    (lastBlk (Json.mkObj [("pipe", Json.mkObj [("lhs", binExpr "intDiv" (litInt 8) (litInt 0)), ("rhs", litInt 9)])]))
    (Array.replicate 6 intTy) #[2] indEx (Json.mkObj [("excluded", Json.str "notClosedOrFuel")])))
  let lazyTy := Json.mkObj [("lazyT", Json.mkObj [("elem", intTy)])]
  let lazyInp0 := mkInputOf (mkDef "lazy"
    (lastBlk (Json.mkObj [("lazyE", Json.mkObj [("body", lastBlk (litInt 9))])]))
    #[lazyTy, lazyTy, intTy] #[]
    (mkExpected (Json.str "top") 10 4 10 (boolRng := (true, true)) (other := true) (mayFail := true) (cov := "unsupported"))
    (Json.mkObj [("excluded", Json.str "notClosedOrFuel")]))
  let lazyBodyEx := (mkExpected (closedRng 9) 26 9 13)
    |>.setObjVal! "context" (mkContext "M.lazy%body:1:0" 6 3 7 26 6 13 2 false)
  let lazyInp := lazyInp0.setObjVal! "expectedBodies" (Json.arr #[Json.mkObj [
    ("definition", Json.str "M.lazy%body:1:0"), ("expected", lazyBodyEx)
  ]])
  flowInps := flowInps.push lazyInp
  let flowCorpus := mkCorpus "flow" flowInps

  -- 3. width (41 definitions)
  let mut widthDefsArr : Array Json := #[]
  for (nm, lo, hi, _) in widthDefs do
    let ty := baseTy nm
    for (suf, n) in [("min", lo), ("max", hi)] do
      let ex := applyExtended (mkExpected (Json.str "bottom") 8 3 7 (other := true)) (some nm) (closedRng n)
      widthDefsArr := widthDefsArr.push (mkDef (nm ++ suf) (lastBlk (typedLit nm n)) #[ty, ty] #[] ex
        (Json.mkObj [("outcome", Json.mkObj [("normal", Json.mkObj [(nm, Json.str (toString n))])]), ("trace", Json.arr #[])]))
    for (op, a, b, res?, cause?) in [
      ("add", hi, (1 : Int), (none : Option Int), some "overflow"),
      ("sub", lo, 1, none, some "overflow"),
      ("mul", hi, 0, some 0, none),
      ("mul", hi, hi, none, some "overflow")
    ] do
      let lbl := nm ++ op ++ (if b == 0 then "zero" else "")
      let ownOp := Json.mkObj [("binary", Json.str op), ("type", ty)]
      let hasC := cause?.isSome
      let warns := match cause? with
        | some c => #[Json.mkObj [("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]), ("operation", ownOp), ("cause", Json.str c)]]
        | none => #[]
      let ex := applyExtended
        (mkExpected (Json.str "bottom") 12 (5 + if hasC then 1 else 0) (10 + if hasC then 1 else 0)
          warns (other := res?.isSome) (mayFail := hasC))
        (some nm) (match res? with | some r => closedRng r | none => Json.str "bottom")
      let outcome := match cause?, res? with
        | some c, _ => Json.mkObj [("failed", Json.str c)]
        | none, some r => Json.mkObj [("normal", Json.mkObj [(nm, Json.str (toString r))])]
        | _, _ => Json.null
      let trEv := Json.mkObj [
        ("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]),
        ("operation", ownOp),
        ("arguments", Json.arr #[Json.mkObj [(nm, Json.str (toString a))], Json.mkObj [(nm, Json.str (toString b))]]),
        ("result", outcome)
      ]
      widthDefsArr := widthDefsArr.push (mkDef lbl
        (lastBlk (binExpr op (typedLit nm a) (typedLit nm b) ty))
        #[ty, ty, ty, ty] #[1] ex (Json.mkObj [("outcome", outcome), ("trace", Json.arr #[trEv])]))
  for (nm, lo, _, _) in widthDefs.take 3 do
    let ty := baseTy nm
    let lbl := nm ++ "negateMinimum"
    let ownOp := Json.mkObj [("neg", ty)]
    let outc := Json.mkObj [("failed", Json.str "overflow")]
    let ex := applyExtended (mkExpected (Json.str "bottom") 10 5 10
      #[Json.mkObj [("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]), ("operation", ownOp), ("cause", Json.str "overflow")]]
      (mayFail := true))
    widthDefsArr := widthDefsArr.push (mkDef lbl
      (lastBlk (Json.mkObj [("neg", Json.mkObj [("operand", ty), ("inner", typedLit nm lo)])]))
      #[ty, ty, ty] #[1] ex
      (Json.mkObj [("outcome", outc), ("trace", Json.arr #[Json.mkObj [
        ("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]),
        ("operation", ownOp), ("arguments", Json.arr #[Json.mkObj [(nm, Json.str (toString lo))]]), ("result", outc)
      ]])]))
  for (op, a, b, val?) in [("sub", (8 : Int), (3 : Int), some (5 : Int)), ("mul", i64Min, -1, none)] do
    let lbl := "Integer64" ++ op
    let cause? := if val?.isNone then some "overflow" else none
    let hasC := cause?.isSome
    let outc := match cause?, val? with
      | some c, _ => Json.mkObj [("failed", Json.str c)]
      | none, some v => normalInt v
      | _, _ => Json.null
    let ex := applyExtended (mkExpected (match val? with | some v => closedRng v | none => Json.str "bottom")
      12 (5 + if hasC then 1 else 0) (10 + if hasC then 1 else 0)
      (match cause? with | some c => #[mkWarn ("M." ++ lbl) 1 op c] | none => #[]) (mayFail := hasC))
    widthDefsArr := widthDefsArr.push (mkDef lbl (lastBlk (binExpr op (litInt a) (litInt b)))
      #[intTy, intTy, intTy, intTy] #[1] ex
      (Json.mkObj [("outcome", outc), ("trace", Json.arr #[mkEvent ("M." ++ lbl) 1 op [a, b] outc])]))
  let widthCorpus := mkCorpus "width" (widthDefsArr.map mkInputOf)

  -- 4. range (7 definitions)
  let rOwner := "data:checked"
  let rCheckedCtor := "con:checked:record"
  let rResult := "data:result"
  let rError := "data:error"
  let rOk := "con:result:ok"
  let rErr := "con:result:error"
  let rInv := "con:error:invalid"
  let rOor := "con:error:outside"
  let rRecord := Json.mkObj [
    ("fields", toJson #["minimum", "maximum", "value"]),
    ("data", Json.str rOwner), ("ntys", toJson (0 : Nat)),
    ("args", Json.arr #[intTy, intTy, intTy])
  ]
  let checkedTy := Json.mkObj [("data", Json.mkObj [("name", Json.str rOwner), ("args", Json.arr #[])])]
  let errTy := Json.mkObj [("data", Json.mkObj [("name", Json.str rError), ("args", Json.arr #[])])]
  let resTy := Json.mkObj [("data", Json.mkObj [("name", Json.str rResult), ("args", Json.arr #[checkedTy, errTy])])]
  let checkBinding := Json.mkObj [
    ("declaration", Json.str "fn:check"), ("name", Json.str "Benitoite.Range.checkInteger"),
    ("argumentTypes", Json.arr #[intTy, intTy, intTy]),
    ("rule", Json.mkObj [("rangeCheck", Json.mkObj [
      ("owner", Json.str rOwner), ("checkedConstructor", Json.str rCheckedCtor),
      ("result", Json.str rResult), ("error", Json.str rError),
      ("ok", Json.str rOk), ("err", Json.str rErr),
      ("invalidBounds", Json.str rInv), ("outOfRange", Json.str rOor),
      ("record", rRecord)
    ])])
  ]
  let valueBinding := Json.mkObj [
    ("declaration", Json.str "fn:value"), ("name", Json.str "Benitoite.Range.value"),
    ("argumentTypes", Json.arr #[checkedTy]),
    ("rule", Json.mkObj [("rangeValue", Json.mkObj [
      ("owner", Json.str rOwner), ("constructor", Json.str rCheckedCtor), ("record", rRecord)
    ])])
  ]
  let mkCon (owner name : String) (args : Array Json) (tys : Array Json := #[]) : Json :=
    Json.mkObj [("con", Json.mkObj [("owner", Json.str owner), ("types", Json.arr tys), ("name", Json.str name), ("args", Json.arr args)])]
  let checkFnTy := Json.mkObj [("fn", Json.mkObj [
    ("names", toJson #["minimum", "maximum", "value"]),
    ("params", Json.arr #[intTy, intTy, intTy]), ("ret", resTy), ("eff", Json.arr #[])
  ])]
  let mut rangeInps : Array Json := #[]
  for (lbl, lo, hi, n) in [
    ("rangeOk", (0 : Int), (10 : Int), (5 : Int)),
    ("rangePoint", 7, 7, 7),
    ("rangeReversed", 10, 0, 100),
    ("rangeOutside", 0, 10, 11),
    ("rangeMinimum", i64Min, i64Min, i64Min)
  ] do
    let pay := mkCon rOwner rCheckedCtor #[Json.mkObj [("integer", Json.str (toString lo))],
      Json.mkObj [("integer", Json.str (toString hi))], Json.mkObj [("integer", Json.str (toString n))]]
    let rej := if hi < lo then Json.mkObj [("invalidBounds", toJson #[toString lo, toString hi])]
      else Json.mkObj [("outOfRange", toJson #[toString lo, toString hi, toString n])]
    let isRej := hi < lo || n < lo || n > hi
    let resVal :=
      if isRej then
        mkCon rResult rErr #[Json.mkObj [("rangeError", Json.mkObj [
          ("owner", Json.str rError), ("name", Json.str (if hi < lo then rInv else rOor)), ("error", rej)
        ])]] #[checkedTy, errTy]
      else mkCon rResult rOk #[pay] #[checkedTy, errTy]
    let ex := applyExtended (mkExpected (Json.str "top") 37 7 15 (boolRng := (true, true)) (other := true) (mayFail := true)) (unknown := true)
    let src := mkCallExpr "fn:check" #[litInt n, litInt hi, litInt lo] #[Json.str "value", Json.str "maximum", Json.str "minimum"] #[2, 1, 0] false
    let d := mkDef lbl (lastBlk src) #[resTy, resTy, checkFnTy, intTy, intTy, intTy] #[1] ex
      (Json.mkObj [
        ("outcome", Json.mkObj [("normal", resVal)]),
        ("trace", Json.arr #[Json.mkObj [
          ("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]),
          ("operation", Json.mkObj [("standard", Json.str "fn:check")]),
          ("arguments", Json.arr #[Json.mkObj [("integer", Json.str (toString lo))],
            Json.mkObj [("integer", Json.str (toString hi))], Json.mkObj [("integer", Json.str (toString n))]]),
          ("result", if isRej then Json.mkObj [("failed", rej)] else Json.mkObj [("normal", pay)])
        ]])
      ])
    rangeInps := rangeInps.push (mkInputOf d #[checkBinding] #[(1, "fn:check")])
  let rawCall := mkCallExpr "fn:check" #[litInt 5, litInt 10, litInt 0] #[Json.str "value", Json.str "maximum", Json.str "minimum"] #[2, 1, 0] false
  let projCall := mkCallExpr "fn:value" #[Json.mkObj [("local", Json.mkObj [("index", toJson (0 : Nat))])]] #[Json.str "value"] #[0] false
  let matchSrc := Json.mkObj [("matchE", Json.mkObj [
    ("ret", intTy), ("scrutinee", rawCall),
    ("arms", Json.arr #[Json.mkObj [("mk", Json.mkObj [
      ("alts", Json.arr #[Json.mkObj [
        ("pat", Json.mkObj [("con", Json.mkObj [("name", Json.str rOk), ("args", toJson #["var"])])]),
        ("slots", toJson #[(0 : Nat)])
      ]]),
      ("guard", Json.null), ("body", lastBlk projCall)
    ])]])
  ])]
  let valFnTy := Json.mkObj [("fn", Json.mkObj [
    ("names", toJson #["value"]), ("params", Json.arr #[checkedTy]), ("ret", intTy), ("eff", Json.arr #[])
  ])]
  let pay5 := mkCon rOwner rCheckedCtor #[Json.mkObj [("integer", Json.str "0")], Json.mkObj [("integer", Json.str "10")], Json.mkObj [("integer", Json.str "5")]]
  let projDef := mkDef "rangeProjection" (lastBlk matchSrc)
    #[intTy, intTy, resTy, checkFnTy, intTy, intTy, intTy, intTy, valFnTy, checkedTy] #[2, 7]
    (applyExtended (mkExpected (closedRng 0 (some 10)) 129 11 24 (mayFail := true)))
    (Json.mkObj [
      ("outcome", normalInt 5),
      ("trace", Json.arr #[
        Json.mkObj [("key", Json.arr #[Json.str "M.rangeProjection", Json.str "2"]),
          ("operation", Json.mkObj [("standard", Json.str "fn:check")]),
          ("arguments", Json.arr #[Json.mkObj [("integer", Json.str "0")], Json.mkObj [("integer", Json.str "10")], Json.mkObj [("integer", Json.str "5")]]),
          ("result", Json.mkObj [("normal", pay5)])],
        Json.mkObj [("key", Json.arr #[Json.str "M.rangeProjection", Json.str "7"]),
          ("operation", Json.mkObj [("standard", Json.str "fn:value")]),
          ("arguments", Json.arr #[pay5]), ("result", normalInt 5)]
      ])
    ])
  rangeInps := rangeInps.push (mkInputOf projDef #[checkBinding, valueBinding] #[(2, "fn:check"), (7, "fn:value")])
  let sentDef := mkDef "rangeSentinel" (lastBlk (litInt 7)) #[intTy, intTy] #[]
    (applyExtended (mkExpected (closedRng 7) 8 3 7))
    (Json.mkObj [("outcome", normalInt 7), ("trace", Json.arr #[])])
  rangeInps := rangeInps.push (mkInputOf sentDef)
  let rangeCorpus := mkCorpus "range" rangeInps

  -- 5. domain (108 shift definitions)
  let shiftTypes : List (String × Json × Nat × Bool) := [
    ("Integer", intTy, 64, true),
    ("Integer64", intTy, 64, false),
    ("UnsignedInteger", baseTy "UnsignedInteger64", 64, false),
    ("UnsignedInteger8", baseTy "Byte", 8, false)
  ] ++ (widthDefs.map fun (nm, _, _, bits) => (nm, baseTy nm, bits, true)) ++ [
    ("Byte", baseTy "Byte", 8, true)
  ]
  let mut domainInps : Array Json := #[]
  for (mod, ty, bits, prim) in shiftTypes do
    let dirs := if mod.startsWith "Integer" then [("left", "shiftLeft"), ("right", "shiftRight"), ("rightUnsigned", "shiftRightUnsigned")]
                else [("left", "shiftLeft"), ("right", "shiftRight")]
    let tyNm := (ty.getObjVal? "base" >>= (·.getObjValAs? String "name")).toOption.getD "Integer"
    for (dir, sufNm) in dirs do
      let decl := s!"resolved:{mod}.{sufNm}"
      let binding := Json.mkObj [
        ("declaration", Json.str decl),
        ("name", Json.str s!"Benitoite.{mod}.{sufNm}"),
        ("argumentTypes", Json.arr #[ty, intTy]),
        ("rule", Json.mkObj [("fixedDomain", Json.mkObj [("operand", ty), ("direction", Json.str dir)])])
      ]
      for (suf, amt, rev) in [("negative", (-1 : Int), false), ("width", Int.ofNat bits, true),
                              ("inside0", 0, false), ("insideLast", Int.ofNat (bits - 1), false)] do
        let lbl := mod ++ sufNm ++ suf
        let outside := amt < 0 || amt >= Int.ofNat bits
        let isByte := tyNm == "Byte"
        let warns := if outside then #[Json.mkObj [
          ("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]),
          ("operation", Json.mkObj [("standard", Json.str decl)]),
          ("cause", Json.str "outsideDomain")
        ]] else #[]
        let ops := if rev then 45 else 43
        let saved := 6 + if outside then 1 else 0
        let peak := if rev then 14 else 13
        let ex := applyExtended
          (mkExpected (if outside then Json.str "bottom" else Json.str "top") ops saved peak warns
            (boolRng := (!outside, !outside)) (other := !outside) (mayFail := true)
            (cov := if isByte then "unsupported" else "complete"))
          (unknown := !outside)
        let opnd := if tyNm == "Integer" then litInt 1 else typedLit tyNm 1
        let args := if rev then #[litInt amt, opnd] else #[opnd, litInt amt]
        let fnTy := Json.mkObj [("fn", Json.mkObj [
          ("names", toJson #["a", "n"]), ("params", Json.arr #[ty, intTy]), ("ret", ty), ("eff", Json.arr #[])
        ])]
        let types := #[ty, ty, fnTy] ++ (if rev then #[intTy, ty] else #[ty, intTy])
        let labels := if rev then #[Json.str "n", Json.str "a"] else #[Json.null, Json.null]
        let pos := if rev then #[1, 0] else #[0, 1]
        let src := mkCallExpr decl args labels pos prim
        let cv :=
          if tyNm == "Integer" then Json.mkObj [("integer", Json.str "1")]
          else if isByte then Json.mkObj [("other", ty)]
          else Json.mkObj [(tyNm, Json.str "1")]
        let outc := Json.mkObj [("failed", Json.str "outsideDomain")]
        let ev :=
          if isByte then Json.mkObj [("excluded", Json.str "notClosedOrFuel")]
          else if outside then
            Json.mkObj [("outcome", outc), ("trace", Json.arr #[Json.mkObj [
              ("key", Json.arr #[Json.str ("M." ++ lbl), Json.str "1"]),
              ("operation", Json.mkObj [("standard", Json.str decl)]),
              ("arguments", Json.arr #[cv, Json.mkObj [("integer", Json.str (toString amt))]]),
              ("result", outc)
            ]])]
          else Json.mkObj [("excluded", Json.str "unknownFailure")]
        let d := mkDef lbl (lastBlk src) types #[1] ex ev
        domainInps := domainInps.push (mkInputOf d #[binding] #[(1, decl)])
  let domainCorpus := mkCorpus "domain" domainInps
  return #[baseCorpus, flowCorpus, widthCorpus, rangeCorpus, domainCorpus]

-- ============================================================================
-- Helper: run analyze / eval in-process and write report
-- ============================================================================

private def invokeInProcess (outDir : System.FilePath) (label mode : String) (corpusJson : Json)
    (expectedExit : Nat) (contains? : Option String := none) (writeInput : Bool := false) : IO Json := do
  let raw := corpusJson.compress
  if writeInput then
    IO.FS.writeFile (outDir / s!"{label}.json") raw
  let (exitCode, reportJson) ←
    match readCorpus raw with
    | .error err =>
      let rep := Json.mkObj [
        ("kind", Json.str "interval-report"), ("version", toJson exchangeVersion),
        ("matched", Json.bool false), ("accepted", Json.bool false), ("error", Json.str err)
      ]
      pure (2, rep)
    | .ok c =>
      let cmp := if mode == "eval" then evalCorpus c else analyzeCorpus c
      let ec := if cmp.matched && cmp.accepted then 0 else 1
      pure (ec, cmp.report)
  if writeInput then
    IO.FS.writeFile (outDir / s!"{label}.report.json") (reportJson.compress ++ "\n")
  if exitCode != expectedExit then
    throw (IO.userError s!"[interval:{label}] expected exit {expectedExit}, got {exitCode}: {reportJson.compress}")
  if let some needle := contains? then
    if (reportJson.compress.splitOn needle).length < 2 then
      throw (IO.userError s!"[interval:{label}] expected '{needle}' in report: {reportJson.compress}")
  return reportJson

private def invokeRawInProcess (label : String) (raw : String) (expectedExit : Nat) (contains? : Option String := none) : IO Unit := do
  let (exitCode, msg) :=
    match readCorpus raw with
    | .error err => (2, err)
    | .ok c =>
      let cmp := analyzeCorpus c
      (if cmp.matched && cmp.accepted then 0 else 1, cmp.report.compress)
  if exitCode != expectedExit then
    throw (IO.userError s!"[interval:{label}] raw expected exit {expectedExit}, got {exitCode}: {msg}")
  if let some needle := contains? then
    if (msg.splitOn needle).length < 2 then
      throw (IO.userError s!"[interval:{label}] raw expected '{needle}' in: {msg}")

-- ============================================================================
-- Observation inventory self-check (`exercise_observation_inventory`)
-- ============================================================================

private def exerciseObservationInventory : IO Unit := do
  let inv := Json.mkObj [("bodies", Json.arr #[
    Json.mkObj [("kind", Json.str "definition"), ("definition", Json.str "M.f"), ("coverage", Json.str "Prepared")],
    Json.mkObj [("kind", Json.str "separate"), ("definition", Json.str "M.f%body:1:0"), ("coverage", Json.str "Prepared")],
    Json.mkObj [("kind", Json.str "whole"), ("definition", Json.str "")]
  ])]
  let ledger := Json.mkObj [
    ("excluded", Json.arr #[Json.mkObj [
      ("definition", Json.str "M.f"), ("reasons", toJson #["outsideGeneratedTester"]),
      ("bodies", toJson #["M.f", "M.f%body:1:0"])
    ]]),
    ("counts", Json.mkObj [("excludedDefinitions", Json.str "1"), ("excludedBodies", Json.str "2")])
  ]
  let empty := Json.mkObj [
    ("excluded", Json.arr #[]),
    ("counts", Json.mkObj [("excludedDefinitions", Json.str "0"), ("excludedBodies", Json.str "0")])
  ]
  let obs ← IO.ofExcept (validateObservedBodies inv)
  if obs.size != 2 then throw (IO.userError "observation inventory: expected 2 observed bodies")
  let ex1 ← IO.ofExcept (validateExclusionRows ledger)
  if ex1.size != 1 then throw (IO.userError "observation inventory: expected 1 exclusion")
  let ex0 ← IO.ofExcept (validateExclusionRows empty)
  if !ex0.isEmpty then throw (IO.userError "observation inventory: expected 0 exclusions")
  -- Negative checks: invalid kind, wrong owner
  for badKind in ["future", "definition"] do
    let badBodies := Json.arr #[
      Json.mkObj [("kind", Json.str "definition"), ("definition", Json.str "M.f"), ("coverage", Json.str "Prepared")],
      Json.mkObj [("kind", Json.str badKind), ("definition", Json.str "M.f%body:1:0"), ("coverage", Json.str "Prepared")],
      Json.mkObj [("kind", Json.str "whole"), ("definition", Json.str "")]
    ]
    if (validateObservedBodies (Json.mkObj [("bodies", badBodies)])).isOk then
      throw (IO.userError s!"observation inventory: accepted invalid separate kind '{badKind}'")
  let badOwner := Json.mkObj [
    ("excluded", Json.arr #[Json.mkObj [
      ("definition", Json.str "M.f"), ("reasons", toJson #["outsideGeneratedTester"]),
      ("bodies", toJson #["M.f", "M.g%body:1:0"])
    ]]),
    ("counts", Json.mkObj [("excludedDefinitions", Json.str "1"), ("excludedBodies", Json.str "2")])
  ]
  if (validateExclusionRows badOwner).isOk then
    throw (IO.userError "observation inventory: accepted wrong excluded body owner")

-- ============================================================================
-- Real-source reader/correspondence check (`exercise_source`)
-- ============================================================================

private partial def mutateFirstTagged (v : Json) (tag : String) (f : Json → Json) : (Bool × Json) :=
  match v with
  | .obj kvs =>
    if let .ok inner := v.getObjVal? tag then
      (true, v.setObjVal! tag (f inner))
    else
      Id.run do
        let mut changed := false
        let mut out : List (String × Json) := []
        for (k, c) in kvs.toArray do
          if !changed then
            let (ch, c') := mutateFirstTagged c tag f
            changed := ch
            out := out ++ [(k, c')]
          else out := out ++ [(k, c)]
        return (changed, Json.mkObj out)
  | .arr xs =>
    Id.run do
      let mut changed := false
      let mut out : Array Json := #[]
      for c in xs do
        if !changed then
          let (ch, c') := mutateFirstTagged c tag f
          changed := ch
          out := out.push c'
        else out := out.push c
      return (changed, Json.arr out)
  | other => (false, other)

private def exerciseSourceIdentity (outDir sourceDir : System.FilePath) : IO Json := do
  let source ← readFileStrict (sourceDir / "reader-corpus.json")
  let records ← IO.ofExcept ((← readFileStrict (sourceDir / "correspondence.json")).getArr?)
  let srcInps ← IO.ofExcept (reqArr source "inputs" "reader-corpus")
  if srcInps.size != records.size || records.isEmpty then
    throw (IO.userError s!"exerciseSourceIdentity: input/record count mismatch {srcInps.size} vs {records.size}")
  let r ← invokeInProcess outDir "source-reader" "analyze" source 1 (some "allTop")
  if (r.getObjValAs? Bool "matched").toOption != some true ||
     (r.getObjValAs? Bool "accepted").toOption != some false ||
     (r.getObjValAs? String "comparedCount").toOption != some "0" ||
     (r.getObjValAs? String "excludedCount").toOption != some "0" ||
     (r.getObjValAs? String "phaseDepthCount").toOption != some "0" then
    throw (IO.userError s!"exerciseSourceIdentity: unexpected source-reader report: {r.compress}")
  let point ← readFileStrict (sourceDir / "point.json")
  let acc ← invokeInProcess outDir "source-point" "analyze" point 0
  if (acc.getObjValAs? Bool "matched").toOption != some true ||
     (acc.getObjValAs? Bool "accepted").toOption != some true ||
     (acc.getObjValAs? String "informativeCount").toOption != some "1" then
    throw (IO.userError "exerciseSourceIdentity: source-point not accepted")
  -- Missing returnedInteger / returnedWidths & old surfaceVersion
  let _ ← invokeInProcess outDir "source-old-surface" "analyze" (point.setObjVal! "surfaceVersion" (toJson (17 : Nat))) 2 (some "unsupported Surface version")
  let rInps ← IO.ofExcept (reqArr r "inputs" "source-reader report")
  if rInps.size != records.size then throw (IO.userError "exerciseSourceIdentity: report input count mismatch")
  let mut arithmetic : Std.HashSet (String × String) := {}
  let mut declarations : Std.HashSet String := {}
  let mut primHeads : Nat := 0
  let mut funHeads : Nat := 0
  let mut targetCount : Nat := 0
  let mut occurrences : Nat := 0
  let mut synthetic : Nat := 0
  let mut spreadNodes : Array Json := #[]
  let mut interpNodes : Array Json := #[]
  let mut withForms : Nat := 0
  let mut hasPrimOp : Bool := false
  let mut hasOpName : Bool := false
  let mut hasFunOp : Bool := false
  for i in [:records.size] do
    let inp := srcInps[i]!
    let recJ := records[i]!
    let rep := rInps[i]!
    let d := (((inp.getObjVal? "modules" >>= (·.getArr?)).toOption.getD #[])[0]!.getObjVal? "definitions" >>= (·.getArr?)).toOption.getD #[] |>.getD 0 Json.null
    let dName ← IO.ofExcept (reqStr d "name" "def")
    if dName != (← IO.ofExcept (reqStr recJ "name" "record")) then
      throw (IO.userError s!"exerciseSourceIdentity: def name mismatch at {i}")
    let entries ← IO.ofExcept (reqArr recJ "correspondence" "record")
    if (rep.getObjVal? "bodies").toOption != some (Json.arr #[]) ||
       (rep.getObjVal? "mismatches").toOption != some (Json.arr #[]) ||
       (rep.getObjVal? "counts" >>= (·.getObjValAs? String "wholeBudgetSkipped")).toOption != some "1" then
      throw (IO.userError s!"exerciseSourceIdentity: unexpected report row at {dName}")
    occurrences := occurrences + entries.size
    synthetic := synthetic + 1
    let srcKeys := (d.getObjVal? "sourceKeys" >>= (·.getArr?)).toOption.getD #[]
    for sk in srcKeys do
      let idx := (sk.getArr?.toOption.bind (·[1]?) |>.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
      let ent := entries[idx]!
      let expr := (ent.getObjVal? "expression").toOption.getD Json.null
      if let .ok bin := expr.getObjVal? "binary" then
        let bn := (bin.getObjVal? "operand" >>= (·.getObjVal? "base") >>= (·.getObjValAs? String "name")).toOption.getD ""
        let op := (bin.getObjValAs? String "op").toOption.getD ""
        arithmetic := arithmetic.insert (bn, op)
      else if let .ok ng := expr.getObjVal? "neg" then
        let bn := (ng.getObjVal? "operand" >>= (·.getObjVal? "base") >>= (·.getObjValAs? String "name")).toOption.getD ""
        arithmetic := arithmetic.insert (bn, "neg")
      else if !(expr.getObjVal? "call").isOk then
        throw (IO.userError s!"exerciseSourceIdentity: unexpected sourceKey expr at {dName}:{idx}")
      targetCount := targetCount + 1
    let recInp := (recJ.getObjValAs? String "input").toOption.getD ""
    if recInp == "shifts" then
      let apis := (inp.getObjVal? "apiAt" >>= (·.getArr?)).toOption.getD #[]
      if apis.size != 1 then throw (IO.userError s!"exerciseSourceIdentity: expected 1 apiAt on shifts {dName}")
      let a0 := apis[0]!
      let aIdx := (a0.getObjVal? "key" >>= (·.getArr?) |>.toOption.bind (·[1]?) |>.bind (fun j => j.getStr?.toOption >>= String.toNat?)).getD 0
      let head := (entries[aIdx]!.getObjVal? "expression" >>= (·.getObjVal? "call") >>= (·.getObjVal? "callee")).toOption.getD Json.null
      if (head.getObjVal? "primName").isOk then primHeads := primHeads + 1
      else if (head.getObjVal? "funName").isOk then funHeads := funHeads + 1
      else throw (IO.userError s!"exerciseSourceIdentity: unexpected shift head on {dName}")
      let decl ← IO.ofExcept (reqStr a0 "declaration" "apiAt")
      let stds := (inp.getObjVal? "standards" >>= (·.getArr?)).toOption.getD #[]
      if let some b := stds.find? (fun s => (s.getObjValAs? String "declaration").toOption == some decl) then
        declarations := declarations.insert (← IO.ofExcept (reqStr b "name" "std"))
    for ent in entries do
      let fm := (ent.getObjValAs? String "form").toOption.getD ""
      if recInp == "with" && fm == "With" then withForms := withForms + 1
      if recInp == "spread" then spreadNodes := spreadNodes.push ent
      if recInp == "interpolation" then interpNodes := interpNodes.push ent
      if recInp == "heads" then
        let ex := (ent.getObjVal? "expression").toOption.getD Json.null
        if (ex.getObjVal? "primName").isOk then hasPrimOp := true
        if (ex.getObjVal? "opName").isOk then hasOpName := true
        if (ex.getObjVal? "funName").isOk then hasFunOp := true
  if arithmetic.size != 81 || declarations.size != 27 || primHeads != 40 || funHeads != 14 then
    throw (IO.userError s!"exerciseSourceIdentity: counts mismatch arith={arithmetic.size} decls={declarations.size} prim={primHeads} fun={funHeads}")
  if withForms != 2 || !hasPrimOp || !hasOpName || !hasFunOp then
    throw (IO.userError s!"exerciseSourceIdentity: forms check failed with={withForms}")
  -- Deep field & constructor & duplicate JSON negative checks
  for tag in ["withE", "interpolation", "listSpread", "lam", "lazyE", "handleE", "matchE", "constName"] do
    let (found, mutated) := mutateFirstTagged source tag fun node => node.setObjVal! "futureField" (Json.bool true)
    if !found then throw (IO.userError s!"exerciseSourceIdentity: tag '{tag}' not found")
    let _ ← invokeInProcess outDir ("source-deep-" ++ tag) "analyze" mutated 2 (some "noncanonical Surface fields or constructor")
  let _ ← invokeInProcess outDir "source-invalid-version" "analyze" (source.setObjVal! "traversalVersion" (toJson (2 : Nat))) 2 (some "version")
  let rawSrc := source.compress
  invokeRawInProcess "source-duplicate-header"
    (rawSrc.replace "\"traversalVersion\":1" "\"traversalVersion\":1,\"traversalVersion\":1") 2 (some "duplicate")
  let summary := Json.mkObj [
    ("readerInputs", toJson records.size),
    ("readerOccurrences", toJson occurrences),
    ("sourceTargets", toJson targetCount),
    ("arithmeticKinds", toJson arithmetic.size),
    ("shiftDeclarations", toJson declarations.size),
    ("shiftHeads", Json.mkObj [("primName", toJson primHeads), ("funName", toJson funHeads)]),
    ("syntheticRoots", toJson synthetic),
    ("analyzedProbeBodies", toJson (0 : Nat)),
    ("acceptedPointBodies", toJson (1 : Nat))
  ]
  writePretty (outDir / "source-summary.json") summary
  return summary

-- ============================================================================
-- Independent 5-profile execution + fuel-selection + negative probes + IO checks
-- ============================================================================

private def exerciseIndependentAndIo (outDir : System.FilePath) (intervalDiffExe : System.FilePath) : IO Json := do
  let corpora := buildFiveProfileCorpora
  let mut selections : Array Json := #[]
  let mut manifests : Array Json := #[]
  let mut selectedCorpora : Array Json := #[]
  for c0 in corpora do
    let prof ← IO.ofExcept (reqStr c0 "profile" "corpus")
    let start := computeSelectedFuel c0
    let mut fuel := start
    let mut attempts : Array Json := #[]
    let mut finalRes? : Option Json := none
    let mut cCur := c0
    for attempt in [:8] do
      cCur := setCorpusFuel c0 fuel
      let probeLabel := s!"{prof}-analyze-{attempt}"
      let raw := cCur.compress
      IO.FS.writeFile (outDir / s!"{probeLabel}.input.json") raw
      let parsed ← IO.ofExcept (readCorpus raw)
      let cmp := analyzeCorpus parsed
      let ec : Nat := if cmp.matched && cmp.accepted then 0 else 1
      IO.FS.writeFile (outDir / s!"{probeLabel}.report.json") (cmp.report.compress ++ "\n")
      let exclStr := (cmp.report.getObjValAs? String "excludedCount").toOption.getD ""
      let pDepthStr := (cmp.report.getObjValAs? String "phaseDepthCount").toOption.getD ""
      attempts := attempts.push (Json.mkObj [
        ("fuel", Json.str (toString fuel)), ("exit", toJson ec),
        ("excluded", Json.str exclStr), ("matched", Json.bool cmp.matched)
      ])
      if exclStr == "0" && pDepthStr == "0" then
        if !cmp.matched || ec != 0 || !cmp.accepted then
          throw (IO.userError s!"[interval:{probeLabel}] failed with zero depth exclusions: {cmp.report.compress}")
        finalRes? := some cmp.report
        break
      fuel := fuel * 2
    let some analyzeRep := finalRes?
      | throw (IO.userError s!"[interval:{prof}] fuel selection did not close")
    selections := selections.push (Json.mkObj [
      ("profile", Json.str prof), ("initial", Json.str (toString start)),
      ("selected", Json.str (toString fuel)), ("attempts", Json.arr attempts)
    ])
    let evalRep ← invokeInProcess outDir s!"{prof}-eval" "eval" cCur 0 (writeInput := true)
    let defCount := (corpusDefRows cCur).size
    for (mode, rep) in [("analyze", analyzeRep), ("eval", evalRep)] do
      let pm ← IO.ofExcept (reqField rep "profileManifest" s!"{prof}-{mode}")
      if (pm.getObjValAs? String "profile").toOption != some prof ||
         (pm.getObjValAs? String "definitionCount").toOption != some (toString defCount) ||
         (pm.getObjValAs? String "comparedCount").toOption != (rep.getObjValAs? String "comparedCount").toOption ||
         (pm.getObjValAs? String "excludedCount").toOption != (rep.getObjValAs? String "excludedCount").toOption then
        throw (IO.userError s!"[interval:{prof}-{mode}] profileManifest mismatch")
      let cmpN := ((pm.getObjValAs? String "comparedCount").toOption.bind String.toNat?).getD 0
      if cmpN == 0 then throw (IO.userError s!"[interval:{prof}-{mode}] comparedCount == 0")
      match pm with
      | .obj kvs => manifests := manifests.push (Json.mkObj (("mode", Json.str mode) :: kvs.toArray.toList))
      | _ => throw (IO.userError s!"[interval:{prof}-{mode}] profileManifest not object")
    selectedCorpora := selectedCorpora.push cCur
  let reqProfs := toJson #["base", "flow", "width", "range", "domain"]
  writePretty (outDir / "profile-manifest.json") (Json.mkObj [
    ("requiredProfiles", reqProfs),
    ("profiles", Json.arr manifests),
    ("rustAnalysisCompared", Json.bool false),
    ("vmCompared", Json.bool false)
  ])
  -- Core negative & boundary probes in-process (base / flow / empty / all-top / depth / budget)
  let baseC := selectedCorpora[0]!
  let flowC := selectedCorpora[1]!
  let emptyC := mkCorpus "base" #[]
  for mode in ["analyze", "eval"] do
    let r ← invokeInProcess outDir ("empty-" ++ mode) mode emptyC 1 (some "emptyComparison")
    if (r.getObjValAs? Bool "matched").toOption != some true || (r.getObjValAs? Bool "accepted").toOption != some false then
      throw (IO.userError s!"empty-{mode} invariant failed")
  let unkDef := mkDef "unknown"
    (lastBlk (Json.mkObj [("funName", Json.mkObj [("name", Json.str "User.value"), ("tys", Json.arr #[]), ("effs", Json.arr #[]), ("ranges", Json.arr #[])])]))
    #[intTy, intTy] #[]
    (mkExpected (Json.str "top") 8 3 7 (boolRng := (true, true)) (other := true) (mayFail := true) (cov := "unsupported"))
    (Json.mkObj [("excluded", Json.str "notClosedOrFuel")])
  let onlyTop := setCorpusFuel (mkCorpus "base" #[mkInputOf unkDef]) 40
  let _ ← invokeInProcess outDir "all-top" "analyze" onlyTop 1 (some "allTop")
  let _ ← invokeInProcess outDir "all-excluded-eval" "eval" onlyTop 1 (some "notClosedOrFuel")
  -- Version / profile / duplicate key negative gates
  let _ ← invokeInProcess outDir "invalid-version" "analyze" (baseC.setObjVal! "version" (toJson (1 : Nat))) 2 (some "unsupported interval corpus version")
  let _ ← invokeInProcess outDir "invalid-profile" "analyze" (baseC.setObjVal! "profile" (Json.str "future")) 2 (some "profile")
  invokeRawInProcess "invalid-duplicate"
    (baseC.compress.replace "\"value\":42" "\"value\":42,\"value\":43") 2 (some "duplicate JSON field")
  -- Flow-containers 64-builderBind fuel test (initial=40 fails with depthExclusions, 80 passes!)
  let mut bBody := lastBlk (litInt 9)
  for _ in [:64] do
    bBody := Json.mkObj [("builderBind", Json.mkObj [("kind", Json.str "bytes"), ("rest", bBody)])]
  let fcDef := mkDef "containerFuel" bBody #[intTy, intTy] #[]
    (mkExpected (closedRng 9) 136 3 135)
    (Json.mkObj [("outcome", normalInt 9), ("trace", Json.arr #[])])
  let fc0 := mkCorpus "flow" #[mkInputOf fcDef]
  let fcStart := computeSelectedFuel fc0
  if fcStart != 40 then throw (IO.userError s!"flow-containers expected start fuel 40, got {fcStart}")
  let fcInit := setCorpusFuel fc0 fcStart
  let rInit ← invokeInProcess outDir "fuel-initial" "analyze" fcInit 1 (some "depthExclusions")
  if (rInit.getObjValAs? Bool "matched").toOption != some true ||
     (rInit.getObjValAs? String "excludedCount").toOption != some "1" then
    throw (IO.userError "flow-containers fuel-initial invariant failed")
  let fcSel := setCorpusFuel fc0 (fcStart * 2)
  let rSel ← invokeInProcess outDir "fuel-selected" "analyze" fcSel 0 (writeInput := true)
  if (rSel.getObjValAs? String "excludedCount").toOption != some "0" ||
     (rSel.getObjValAs? String "phaseDepthCount").toOption != some "0" then
    throw (IO.userError "flow-containers fuel-selected invariant failed")
  let _ ← invokeInProcess outDir "fuel-selected-eval" "eval" fcSel 0
  selections := selections.push (Json.mkObj [
    ("profile", Json.str "flow-containers"),
    ("initial", Json.str (toString fcStart)),
    ("selected", Json.str (toString (fcStart * 2))),
    ("attempts", Json.arr #[
      Json.mkObj [("fuel", Json.str (toString fcStart)), ("exit", toJson (1 : Nat)), ("excluded", Json.str "1")],
      Json.mkObj [("fuel", Json.str (toString (fcStart * 2))), ("exit", toJson (0 : Nat)), ("excluded", Json.str "0")]
    ])
  ])
  writePretty (outDir / "fuel-selection.json") (Json.arr selections)
  let _ := flowC
  -- CLI IO/argument exit-2 checks via `intervalDiff`
  IO.FS.createDirAll (outDir / "path-subdir")
  let ioCases : Array (Array String × String) := #[
    (#[], "usage:"),
    (#["future", "a", "b"], "usage:"),
    (#["analyze", "missing.json", "missing.report.json"], "missing.json"),
    (#["analyze", "base-eval.json", "absent/report.json"], "absent/report.json"),
    (#["analyze", "base-eval.json", "base-eval.json"], "must differ"),
    (#["analyze", "./base-eval.json", "base-eval.json"], "must differ"),
    (#["analyze", "base-eval.json", "path-subdir/../base-eval.json"], "must differ")
  ]
  for i in [:ioCases.size] do
    let (args, expectedMsg) := ioCases[i]!
    let r ← runSimple { cmd := intervalDiffExe.toString, args := args, cwd := some outDir }
    if r.exitCode != 2 || (r.stderr.splitOn expectedMsg).length < 2 then
      throw (IO.userError s!"[interval:io-{i}] expected exit 2 with '{expectedMsg}', got exit {r.exitCode}: {r.stderr}")
    IO.FS.writeFile (outDir / s!"io-{i}.stderr") (r.stderr.replace outDir.toString "<tmp>")
  return Json.mkObj [
    ("profiles", reqProfs),
    ("definitions", toJson (corpora.map fun c => (corpusDefRows c).size)),
    ("fuel", Json.arr selections)
  ]

-- ============================================================================
-- Main stage entry point (`formalSuite interval`)
-- ============================================================================

def runIntervalStage (roots : RepoRoots) (outDir : System.FilePath)
    (sourceDir? : Option System.FilePath) (rustDirs : Array System.FilePath)
    (vmDir? : Option System.FilePath) (cliExe? : Option System.FilePath)
    (intervalDiffExe? : Option System.FilePath) (jobs : Nat := 4) : IO UInt32 := do
  IO.FS.createDirAll outDir
  exerciseObservationInventory
  if let some vmDir := vmDir? then
    let cliExe := cliExe?.getD (roots.processor / "target" / "debug" / "benitoite")
    let vmOut := outDir / "vm"
    IO.FS.createDirAll vmOut
    let _ ← exerciseArithmeticVm vmDir cliExe vmOut jobs
    let _ ← exerciseRangeVm roots.formal (vmDir / "range") cliExe (vmOut / "range") jobs
    let _ ← exerciseShiftVm (vmDir / "shifts") cliExe (vmOut / "shifts") jobs
  if let some srcDir := sourceDir? then
    let _ ← exerciseSourceIdentity outDir srcDir
  if !rustDirs.isEmpty then
    let mut summaries : Array Json := #[]
    for i in [:rustDirs.size] do
      let rd := rustDirs[i]!
      let subOut := outDir / s!"real-source-{i}"
      let sum ← exerciseSourceDir rd subOut "domain"
      summaries := summaries.push sum
    writePretty (outDir / "real-source-summary.json") (Json.arr summaries)
  let exe ← IO.FS.realPath (intervalDiffExe?.getD (roots.formal / ".lake" / "build" / "bin" / "intervalDiff"))
  let indSummary ← exerciseIndependentAndIo outDir exe
  IO.println indSummary.compress
  return 0

end FormalSuite.Interval.Stage
