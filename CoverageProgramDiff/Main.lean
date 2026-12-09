import Benitoite.Exchange.Builtins
import Benitoite.Release.Refinement.CoverageShow
import Lean

/-! 契約名とソース順を保持する独立した交換の入口。
処理系が受理したプログラムの照合と束縛を、篩付きの型の網羅性の判定
（設計書 01-12「Exhaustiveness reading refinements and value meaning」）で検査する。
設計書 07-04「Tools and locations」の検査対象と既存形式を区別する。 -/
open Lean Benitoite.Release.Refinement
open Benitoite.Release (Pat ConName DataName)
namespace CoverageProgramDiff
open Benitoite.Exchange

structure RawArm where
  alts : List Pattern
  guarded : Bool
  deriving FromJson, ToJson
structure RawMatch where
  package : String
  coverageView : List String
  node : Nat
  rangeParams : List Benitoite.Scope.Domain.Kind
  scrutineeTy : Benitoite.Exchange.Ty
  arms : List RawArm
  deriving FromJson, ToJson
structure RawBinding where
  package : String
  coverageView : List String
  node : Nat
  rangeParams : List Benitoite.Scope.Domain.Kind
  kind : String
  ty : Benitoite.Exchange.Ty
  pattern : Pattern
  deriving FromJson, ToJson
structure Input where
  group : String
  name : String
  «matches» : List RawMatch
  bindings : List RawBinding
  deriving FromJson, ToJson
structure Corpus where
  version : Nat
  inputs : List Input
  deriving FromJson

def program (ds : List DataMaterial) : Program :=
  { defs := fun _ => none, cons := constructorDecl ds,
    ops := fun _ => none, effects := fun _ => none, classes := fun _ => none,
    impls := fun _ => none }

def pattern (p : Pattern) : Except String Pat := do
  return (← p.toSurface).toCore

def arms (as : List RawArm) : Except String (List Benitoite.Release.Refinement.Arm) :=
  as.mapM fun a => do
    if a.alts.isEmpty then throw "empty alternatives"
    let ps ← a.alts.mapM pattern
    return .mk (ps.map (fun p => ⟨p, []⟩))
      (if a.guarded then some (.ret (.const (.boolean true))) else none) (.ret (.const .unit))

structure Result where
  exhaustive : Bool
  uncovered : Option String
  unreachable : List (Nat × Nat)
  coveredBy : List ((Nat × Nat) × List Nat)
  deriving ToJson, BEq

def typeDisplay (ds : List DataEntry) (d : DataName) : Option CoverageTypeDisplay :=
  (ds.find? (·.name == d)).map fun t => ⟨t.typeName,t.isRecord⟩

def result (ds : List DataEntry) (r : MatchCoverage) : Result :=
  ⟨r.exhaustive, r.uncovered.map (CoverageWitness.showWithTypes (fun _ => none) (typeDisplay ds)),
    r.unreachable, r.coveredBy⟩

def accepted : Result := ⟨true, none, [], []⟩

structure Counts where
  cases : Nat := 0
  matched : Nat := 0
  mismatched : Nat := 0
  outOfScope : Nat := 0
  fuelExhausted : Nat := 0
  deriving ToJson

structure Outcome where
  classification : String
  fuelExhausted : Nat := 0
  detail : Json := .null
  deriving ToJson

def compareMatch (P : Program) (ctors : DataName → List ConName) (ds : List DataEntry) (m : RawMatch) :
    Except String Outcome := do
  let view ← coverageView (ds.map DataEntry.info) m.package m.coverageView
  let t ← match m.scrutineeTy.toRelease with
    | .error e =>
        if e == "invalid parameter names" then throw e
        return ⟨"outOfScope", 0, toJson e⟩
    | .ok t => pure t
  let as ← arms m.arms
  let r := checkMatchWithView P ctors view t as
  let original := result ds r
  let fuel := if r.fuelExhausted then 1 else 0
  if original == accepted then return ⟨"matched", fuel, toJson original⟩
  return ⟨"mismatched", fuel, toJson original⟩

def compareBinding (P : Program) (ctors : DataName → List ConName) (ds : List DataEntry) (b : RawBinding) :
    Except String Outcome := do
  let view ← coverageView (ds.map DataEntry.info) b.package b.coverageView
  let t ← match b.ty.toRelease with
    | .error e =>
        if e == "invalid parameter names" then throw e
        return ⟨"outOfScope", 0, toJson e⟩
    | .ok t => pure t
  let p ← pattern b.pattern
  -- 束縛の判定と同じ初期領域の問いから、燃料切れと反例を読む。
  let r := Coverage.domainReport P ctors view (Coverage.initialDomain t) [p]
  let ok := irrefutableWithView P ctors view t p
  return ⟨if ok then "matched" else "mismatched", if r.fuelExhausted then 1 else 0,
    Json.mkObj [("irrefutable",toJson ok),
      ("uncovered",toJson (r.witness.map (fun ws =>
        CoverageWitness.showWithTypes (fun _ => none) (typeDisplay ds) (ws.headD .wild))))]⟩

def Counts.add (c : Counts) (o : Outcome) : Counts :=
  { cases := c.cases + 1
    matched := c.matched + if o.classification == "matched" then 1 else 0
    mismatched := c.mismatched + if o.classification == "mismatched" then 1 else 0
    outOfScope := c.outOfScope + if o.classification == "outOfScope" then 1 else 0
    fuelExhausted := c.fuelExhausted + o.fuelExhausted }

def read [FromJson α] (file : String) : IO α := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (fromJson? j)

def run (args : List String) : IO UInt32 := do
  let [corpusFile, builtinFile, reportFile] := args
    | throw (IO.userError "usage: coverageProgramDiff coverage-matches.json builtins.json report.json")
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile corpusFile))
  -- プログラムの網羅性の文書（版9）と table 10 を読み、標準鍵を共有する。
  let validated ← IO.ofExcept (exchangeJson "coverage-program" raw)
  let builtins ← IO.ofExcept ((Json.parse (← IO.FS.readFile builtinFile)) >>= readBuiltins)
  let corpus : Corpus ← IO.ofExcept (fromJson? validated)
  -- 各文書の版は直前の読取で検査する。組み合わせる入力は名前と順序で照合する。
  if corpus.inputs.length != builtins.inputs.length then throw (IO.userError "input count mismatch")
  let mut matchCounts : Counts := {}
  let mut bindings : Counts := {}
  let mut mismatches : Array Json := #[]
  let mut outsideExamples : Array Json := #[]
  let mut fuelExamples : Array Json := #[]
  for (input, builtin) in corpus.inputs.zip builtins.inputs do
    if input.group != builtin.group || input.name != builtin.name then
      throw (IO.userError s!"input identity mismatch: {input.group}/{input.name}")
    let ds ← IO.ofExcept (builtin.dataDecls.mapM DataEntry.toMaterial)
    let P := program ds
    let ctors := dataConstructors ds
    let tasks := (input.«matches».map fun m => ("match", m.node, toJson m, compareMatch P ctors builtin.dataDecls m)) ++
      (input.bindings.map fun b => (b.kind, b.node, toJson b, compareBinding P ctors builtin.dataDecls b))
    for (kind, node, raw, task) in tasks do
      let o ← IO.ofExcept (task.mapError fun e => s!"{input.group}/{input.name}:{node}: {e}")
      if kind == "match" then matchCounts := matchCounts.add o else bindings := bindings.add o
      let entry := Json.mkObj [("group",toJson input.group),("name",toJson input.name),
        ("kind",toJson kind),("node",toJson node),("input",raw),("outcome",toJson o)]
      match o.classification with
      | "mismatched" => mismatches := mismatches.push entry
      | "outOfScope" => if outsideExamples.size < 12 then outsideExamples := outsideExamples.push entry
      | _ => pure ()
      if o.fuelExhausted > 0 then fuelExamples := fuelExamples.push entry
  let total := matchCounts.cases + bindings.cases
  let matched := matchCounts.matched + bindings.matched
  let outside := matchCounts.outOfScope + bindings.outOfScope
  let fuel := matchCounts.fuelExhausted + bindings.fuelExhausted
  IO.FS.writeFile reportFile ((Json.mkObj [
    ("inputs",toJson corpus.inputs.length),("cases",toJson total),
    ("matched",toJson matched),("mismatched",toJson mismatches.size),
    ("outOfScope",toJson outside),("fuelExhausted",toJson fuel),
    ("matches",toJson matchCounts),("bindings",toJson bindings),
    ("mismatches",.arr mismatches),
    ("outOfScopeExamples",.arr outsideExamples),("fuelExamples",.arr fuelExamples)]).pretty ++ "\n")
  IO.println s!"coverageProgramDiff: inputs={corpus.inputs.length} matches={matchCounts.cases} bindings={bindings.cases} matched={matched} mismatched={mismatches.size} outOfScope={outside} fuelExhausted={fuel}"
  return if mismatches.isEmpty && fuel == 0 && total > 0 then 0 else 1

end CoverageProgramDiff

def main (args : List String) : IO UInt32 := do
  try CoverageProgramDiff.run args catch e =>
    (← IO.getStderr).putStrLn s!"coverageProgramDiff: {e}"
    return 2
