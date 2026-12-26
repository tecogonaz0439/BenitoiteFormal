/-
The `regex-nfa` stage: compare the Thompson automaton of the language implementation with the
Lean model `Benitoite/Release/Refinement/RegexNfa.lean`.

1. In the language implementation's working tree, run the test `nfa_dump_for_formal_comparison`
   with `BENITOITE_NFA_DUMP` naming the output file.
2. Run `tests/RegexNfaDump.lean` (`lake env lean -M 12288 --run`) from the formal root. It reads the
   syntax trees and strings of that output and writes the same lines from the model, adding the
   result of derivative-based matching (`deriv`). `lake` is the `--lake` argument (the stage
   passes the run's checked Lean toolchain's own `lake` as `--lake $LAKE`), else
   `BENITOITE_LAKE_CMD`, else `lake` on `PATH`. A non-empty `BENITOITE_LAKE_ARGS` is refused,
   as in the runner (`FormalPlan.LakeArgs`).
3. Compare the two outputs (`compare`), checking each case against the plan built from the
   generation conditions of the test (kind, parse result, list of strings, and the headers of the
   fixed boundary inputs) and the counts.

The two outputs are written to a new temporary directory under the output destination and removed
after the comparison. Only `report.json` (and `counts.json`) is kept. No expected match result is kept.
The stage fails unless the sizes are the defaults, the counts that the generation fixes equal those
of the generation conditions of the default sizes, and the state, instruction, and class line counts,
which the generation does not fix, satisfy the relations of any compared output (`checkReport`).
-/
import Lean.Data.Json
import FormalCore.CliArgs
import FormalCore.Sys.ProcessExec
import FormalPlan.LakeArgs

namespace FormalSuite.Exchange.RegexNfa
open Lean
open FormalCore.CliArgs
open FormalCore.Sys.Process

/-! ## Generation conditions of `nfa_dump_for_formal_comparison` -/

def patternLeaves : Nat := 6
def patternUnary : Nat := 7
def treeLeaves : Nat := 9
def treeUnary : Nat := 11
def defaultPatternSize : Nat := 4
def defaultTreeSize : Nat := 3
def scalarMax : Nat := 0x10FFFF

/-- The boundary patterns (`DUMP_BOUNDARY_PATTERNS`). The last three fail to parse. -/
def boundaryPatterns : List String := [
  "a{3,5}", "(a{2,3}){3}", "((x{0,2}){0,3})*", "(|)*", "(|)+", "(((a)*){1,}){0,1}", "(a*)*", "((a+)+)+",
  "(((a){1,}){1,}){1,}", "(a?|b?)*", "(a|)+", "(a{0})*", "(a{2}){2,3}", "(a{2,3}){2}", "(a?){2,4}",
  "(|a){0,5}", "(a+){2,3}", "(a{0,2})+", "(a{0,2}){1,2}", "((a){1}){1}", "((a*){1})+", "((a+){1,1})?",
  "(a{2})?", "(a{3,4}){1,2}", "(()()){10}", "a{0}", "(a{3}){0}", "a{3,}", "(ab){2,}", "a|", "|a", "(|)",
  "", ".", "[^a]", "[\\u{7f}-\\u{80}]", "[^\\u{7F}]", "[\\u{80}-\\u{10FFFF}]*", "[\\u{d7ff}-\\u{e000}]",
  "[^\\u{0}-\\u{d7ff}\\u{e000}-\\u{10ffff}]*", "([?\\u{7F}]|[@\\u{80}])*c", "((a|b)*c|b)*c",
  "((a|)*)*", "((a?b?)|c?)*", "((a{2})?){2,3}", "a**", "a{2,1}", "("
]

def parseFailing : List String := ["a**", "a{2,1}", "("]

/-- Long repetitions and the accepted boundary lengths added to 0, 1 and 999 to 1001 `a`s. -/
def longPatterns : List (String × List Nat) := [
  ("a{1000}", []), ("a{998,}", [997, 998]), ("(a{2,3}){300}", [599, 600, 900, 901]),
  ("(a?){50,100}", [99, 100, 101])
]

/-- Character classes with 3, 5 and 8 separate non-ASCII ranges, one out of order, and one with overlaps. -/
def sparseClasses : List (List (Nat × Nat)) := [
  [(0x100, 0x110), (0x200, 0x210), (0x300, 0x310)],
  [(0x100, 0x110), (0x200, 0x210), (0x300, 0x310), (0x400, 0x410), (0x500, 0x510)],
  [(0x100, 0x110), (0x800, 0x810), (0x3000, 0x3010), (0xD7F0, 0xD7FF), (0xE000, 0xE010), (0xFFF0, 0xFFFE),
   (0x10000, 0x10010), (0x10FFF0, 0x10FFFF)],
  [(0x300, 0x310), (0x100, 0x110), (0x500, 0x510), (0x200, 0x210), (0x400, 0x410)],
  [(0x100, 0x118), (0x110, 0x120), (0x300, 0x310), (0x305, 0x30A), (0x500, 0x510)]
]

def isScalar (v : Nat) : Bool := v ≤ scalarMax && !(0xD800 ≤ v && v ≤ 0xDFFF)

/-- The number of trees of leaves, unary and two binary operators with at most `size` leaves and operators. -/
def enumerated (leaves unary size : Nat) : Nat := Id.run do
  let mut bySize : Array Nat := Array.replicate (size + 1) 0
  if size ≥ 1 then bySize := bySize.set! 1 leaves
  for current in [2 : size + 1] do
    let mut binary := 0
    for left in [1 : current - 1] do
      binary := binary + bySize[left]! * bySize[current - 1 - left]!
    bySize := bySize.set! current (bySize[current - 1]! * unary + 2 * binary)
  return bySize.foldl (· + ·) 0

def numbers (values : List Nat) : String :=
  if values.isEmpty then "-" else ",".intercalate (values.map toString)

def codes (s : String) : List Nat := s.toList.map Char.toNat

def textLine (text : String) : String := "text " ++ numbers (codes text)

def repeatStr (s : String) (n : Nat) : String := String.join (List.replicate n s)

/-- All strings (`dump_texts`): length at most 3 over {a, b, c}, 4 to 7 `a`s, special characters. -/
def baseTexts : List String := Id.run do
  let mut texts : Array String := #[""]
  let mut layer : Array String := #[""]
  for _ in [0:3] do
    layer := layer.flatMap fun t => #[t ++ "a", t ++ "b", t ++ "c"]
    texts := texts ++ layer
  for n in [4:8] do texts := texts.push (repeatStr "a" n)
  let ch (n : Nat) : String := String.singleton (Char.ofNat n)
  texts := texts ++ #["abab", "ababab", "\n", ch 0, ch 0x7f, ch 0x80, ch 0xd7ff, ch 0xe000, ch 0x10ffff,
    "ab\n", "xxxxx"]
  return texts.toList

/-- Add the range ends and the characters just outside them (`dump_class_texts`). -/
def classTexts (texts : List String) (ranges : List (Nat × Nat)) : List String := Id.run do
  let mut out : Array String := texts.toArray
  for (lo, hi) in ranges do
    let vals : List (Option Nat) := [if lo > 0 then some (lo - 1) else none, some lo, some hi, some (hi + 1)]
    for v? in vals do
      if let some v := v? then
        let s := String.singleton (Char.ofNat v)
        if isScalar v && !out.contains s then out := out.push s
  return out.toList

def treeCls (ranges : List (Nat × Nat)) : String :=
  "( cls" ++ String.join (ranges.map fun (lo, hi) => s!" {lo} {hi}") ++ " )"

def treeNode (head : String) (parts : List String) : String :=
  s!"( {head}" ++ String.join (parts.map (" " ++ ·)) ++ " )"

def treeRep (lo : Nat) (hi : Option Nat) (body : String) : String :=
  s!"( rep {lo} {match hi with | none => "inf" | some h => toString h} {body} )"

/-- The extra 12 trees and the 2 repetitions around one part (`dump_tree` shapes). -/
def fixedTrees : List String :=
  let a := treeCls [(97, 97)]
  let b := treeCls [(98, 98)]
  let threeAlt := treeNode "alt" [a, b, a]
  let threeConcat := treeNode "cat" [a, "eps", b]
  let aStar := treeRep 0 none a
  [ treeCls [(97, 97), (300, 200), (0x100, 0x120)], treeCls [(0xD000, 0xE100)],
    treeCls [(0x10FFFF, 0x200000), (0x110000, 0x120000)], treeCls [(99, 100), (97, 97), (98, 98), (97, 99)],
    treeCls [(0, 0x10FFFF)], threeAlt, threeConcat, treeRep 1 (some 0) a, treeRep 1000 (some 1000) (treeNode "cat" []),
    treeRep 2 none (treeNode "alt" []), treeRep 2 (some 4) threeAlt, treeRep 0 none threeConcat,
    treeRep 0 none (treeNode "cat" [aStar]), treeRep 1 none (treeNode "alt" [aStar]) ]

/-- A planned case: kind, header (only for fixed boundary inputs), parse result, `text` lines. -/
structure Planned where
  kind : String
  header : Option String
  parsed : Bool
  texts : Array String
  deriving Inhabited

def expectedCases (patternSize treeSize : Nat) : Array Planned := Id.run do
  let texts : Array String := (baseTexts.map textLine).toArray
  let mut cases : Array Planned := #[]
  for _ in [0 : enumerated patternLeaves patternUnary patternSize] do
    cases := cases.push { kind := "pattern", header := none, parsed := true, texts }
  let pattern (cases : Array Planned) (source : String) (planned : Array String) (parsed : Bool) : Array Planned :=
    cases.push { kind := "pattern", header := some s!"case {cases.size} pattern {numbers (codes source)}",
                 parsed, texts := planned }
  for source in boundaryPatterns do
    cases := pattern cases source texts (!parseFailing.contains source)
  cases := pattern cases "[0-9a-f]{64}"
    (texts ++ #[textLine (repeatStr "0a" 32), textLine (repeatStr "0a" 31), textLine (repeatStr "0a" 31 ++ "0g")]) true
  for (source, edges) in longPatterns do
    let lengths := [0, 1] ++ edges ++ [999, 1000, 1001]
    cases := pattern cases source (lengths.map (fun n => textLine (repeatStr "a" n))).toArray true
  for _ in [0 : enumerated treeLeaves treeUnary treeSize] do
    cases := cases.push { kind := "tree", header := none, parsed := true, texts }
  for tree in fixedTrees do
    cases := cases.push { kind := "tree", header := some s!"case {cases.size} tree {tree}", parsed := true, texts }
  for ranges in sparseClasses do
    let planned := ((classTexts baseTexts ranges).map textLine).toArray
    cases := cases.push { kind := "tree", header := some s!"case {cases.size} tree {treeCls ranges}",
                          parsed := true, texts := planned }
  return cases

/-- Planned counts: pattern and tree cases, parse failures, string runs, deriv lines. -/
structure Counts where
  pattern : Nat
  tree : Nat
  parseFail : Nat
  runs : Nat
  derivLines : Nat
  deriving BEq, Repr

def Counts.toJsonObj (c : Counts) : Json :=
  Json.mkObj [("pattern", toJson c.pattern), ("tree", toJson c.tree), ("parseFail", toJson c.parseFail),
              ("runs", toJson c.runs), ("derivLines", toJson c.derivLines)]

def Counts.fields (c : Counts) : List (String × Nat) :=
  [("pattern", c.pattern), ("tree", c.tree), ("parseFail", c.parseFail), ("runs", c.runs),
   ("derivLines", c.derivLines)]

def countsOf (cases : Array Planned) : Counts :=
  cases.foldl (init := { pattern := 0, tree := 0, parseFail := 0, runs := 0, derivLines := 0 }) fun c p =>
    { pattern := c.pattern + (if p.kind == "pattern" then 1 else 0)
      tree := c.tree + (if p.kind == "tree" then 1 else 0)
      parseFail := c.parseFail + (if p.parsed then 0 else 1)
      runs := c.runs + p.texts.size
      derivLines := c.derivLines + (if p.parsed then p.texts.size else 0) }

def expectedCounts (patternSize treeSize : Nat) : Counts := countsOf (expectedCases patternSize treeSize)

/-! ## Structure of the outputs -/

def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

def splitCases (lines : Array String) (side : String) : Except String (Array (Array String)) := do
  let mut cases : Array (Array String) := #[]
  let mut number := 0
  for line in lines do
    number := number + 1
    if line.startsWith "case " then
      cases := cases.push #[line]
    else if cases.isEmpty then
      throw s!"{side}: line {number} before the first case: {repr line}"
    else
      cases := cases.modify (cases.size - 1) (·.push line)
  return cases

/-- Read a number list: Unicode scalar values, or numbers below `below`. -/
def scalars (field : String) (below : Option Nat := none) : Except String (List Nat) := do
  if field == "-" then return []
  let values := field.splitOn ","
  unless values.all isDigits do throw s!"bad number list: {repr field}"
  let nums := values.map String.toNat!
  match below with
  | none => unless nums.all isScalar do throw s!"not a Unicode scalar value: {repr field}"
  | some b => unless nums.all (· < b) do throw s!"state outside the {b} instructions: {repr field}"
  return nums

def dropStr (s : String) (n : Nat) : String := (s.drop n).toString

def showText (line : String) : String :=
  match scalars (dropStr line 5) with
  | .ok vs => toString (repr (String.ofList (vs.map Char.ofNat)))
  | .error _ => toString (repr line)

/-- Remove the model's `deriv` lines, checking each against its `final`. -/
def stripDeriv (lines : Array String) : Except String (Array String × Nat × Option (Option String × String × String)) := do
  let mut kept : Array String := #[]
  let mut count := 0
  let mut bad : Option (Option String × String × String) := none
  let mut text : Option String := none
  let mut position := 0
  while position < lines.size do
    let line := lines[position]!
    position := position + 1
    if line.startsWith "deriv " then throw s!"deriv without a preceding final: {repr line}"
    if line.startsWith "text " then text := some line
    kept := kept.push line
    if line.startsWith "final " then
      let following := lines[position]?
      position := position + 1
      match following with
      | some f =>
        if !f.startsWith "deriv " then throw s!"final is not followed by deriv: next line {repr f}"
        let value := dropStr f 6
        if value != "0" && value != "1" then throw s!"bad deriv value: {repr f}"
        count := count + 1
        if value != dropStr line 6 && bad.isNone then bad := some (text, dropStr line 6, value)
      | none => throw "final is not followed by deriv: next line None"
  return (kept, count, bad)

structure CaseStats where
  st : Nat := 0
  inst : Nat := 0
  cls : Nat := 0

/-- Check the shape of one case; return the kind, the parse result, the `text` lines and the line counts. -/
def checkCase (lines : Array String) (number : Nat) (side : String) :
    Except String (String × Bool × Array String × CaseStats) := do
  let words := (lines[0]!).splitOn " "
  if words.length < 4 || words[1]! != toString number || !(words[2]! == "pattern" || words[2]! == "tree") then
    throw s!"{side}: case {number}: bad header {repr lines[0]!}"
  let kind := words[2]!
  if kind == "pattern" && words.length != 4 then
    throw s!"{side}: case {number}: bad pattern header {repr lines[0]!}"
  if kind == "pattern" then
    match scalars words[3]! with
    | .ok _ => pure ()
    | .error e => throw s!"{side}: case {number}: pattern: {e}"
  let mut position := 1
  let take (position : Nat) (pfx : String) : Except String String :=
    match lines[position]? with
    | some l => if l.startsWith pfx then .ok l
      else .error s!"{side}: case {number}: expected {repr pfx.trimAscii.toString}, found {repr l}"
    | none => .error s!"{side}: case {number}: expected {repr pfx.trimAscii.toString}, found None"
  let bit (line pfx : String) : Except String Unit :=
    let v := dropStr line pfx.length
    if v == "0" || v == "1" then .ok () else .error s!"{side}: case {number}: bad value {repr line}"
  let mut parsed := true
  if kind == "pattern" then
    let line ← take position "parse "
    position := position + 1
    if line == "parse fail" then parsed := false
    else if !line.startsWith "parse ok " then throw s!"{side}: case {number}: bad parse line {repr line}"
  let mut stats : CaseStats := {}
  let mut size := 0
  if parsed then
    let header := (← take position "nfa ").splitOn " "
    position := position + 1
    let ok := header.length == 5 && header[1]! == "start" && header[3]! == "size" &&
      isDigits header[2]! && isDigits header[4]! && header[2]!.toNat! < header[4]!.toNat!
    unless ok do throw s!"{side}: case {number}: bad nfa line {repr (" ".intercalate header)}"
    size := header[4]!.toNat!
    let mut classes : Array Nat := #[]
    for index in [0:size] do
      let inst := (← take position "inst ").splitOn " "
      position := position + 1
      let targets := inst.drop 3
      let shape : Option Nat := match inst[2]? with
        | some "M" => some 0 | some "C" => some 1 | some "S" => some 2 | _ => none
      let good := inst[1]! == toString index && shape == some targets.length &&
        targets.all (fun t => isDigits t && t.toNat! < size)
      unless good do throw s!"{side}: case {number}: bad instruction {repr (" ".intercalate inst)}"
      if inst[2]? == some "C" then classes := classes.push index
    let probes ← scalars (dropStr (← take position "probes ") 7)
    position := position + 1
    let increasing := probes.zip (probes.drop 1) |>.all fun (x, y) => x < y
    if probes.isEmpty || !increasing then
      throw s!"{side}: case {number}: probes are empty or not increasing"
    for index in classes do
      let row := (← take position "cls ").splitOn " "
      position := position + 1
      let good := row.length == 3 && row[1]! == toString index && row[2]!.length == probes.length &&
        row[2]!.all (fun c => c == '0' || c == '1')
      unless good do throw s!"{side}: case {number}: bad class line for instruction {index}"
    stats := { stats with inst := stats.inst + size, cls := stats.cls + classes.size }
  let mut texts : Array String := #[]
  while position < lines.size do
    let line ← take position "text "
    position := position + 1
    let length ← match scalars (dropStr line 5) with
      | .ok vs => pure vs.length
      | .error e => throw s!"{side}: case {number}: text: {e}"
    texts := texts.push line
    if parsed then
      let mut read := 0
      let mut fuel := length + 2
      while fuel > 0 do
        fuel := fuel - 1
        let state := (← take position "st ").splitOn " "
        position := position + 1
        let good := state.length == 4 && state[1]! == toString read && (state[3]! == "0" || state[3]! == "1")
        unless good do throw s!"{side}: case {number}: bad state line {repr (" ".intercalate state)}"
        match scalars state[2]! (some size) with
        | .ok _ => pure ()
        | .error e => throw s!"{side}: case {number}: {repr (" ".intercalate state)}: {e}"
        stats := { stats with st := stats.st + 1 }
        if state[2]! == "-" || read == length then break
        read := read + 1
      bit (← take position "final ") "final "
      position := position + 1
    if kind == "pattern" then
      bit (← take position "pfinal ") "pfinal "
      position := position + 1
  if texts.isEmpty then throw s!"{side}: case {number}: no text"
  return (kind, parsed, texts, stats)

def brief (line : String) : String :=
  if line.length ≤ 80 then line
  else s!"{(line.take 60).toString}... ({(line.splitOn ",").length} numbers)"

/-- Check a case against the plan: kind, parse result, fixed headers, list of strings. -/
def checkPlanned (lines : Array String) (number : Nat) (kind : String) (parsed : Bool)
    (texts : Array String) (planned : Planned) : Except String Unit := do
  if kind != planned.kind || parsed != planned.parsed then
    throw s!"case {number}: {kind} parsed={parsed} where the generation has {planned.kind} parsed={planned.parsed}"
  if let some h := planned.header then
    if lines[0]! != h then throw s!"case {number}: header {repr lines[0]!} where the generation has {repr h}"
  if texts != planned.texts then
    let n := min texts.size planned.texts.size
    let index := (List.range n).find? (fun i => texts[i]! != planned.texts[i]!) |>.getD n
    let found := (texts[index]?.map brief).getD "None"
    let wanted := (planned.texts[index]?.map brief).getD "None"
    throw s!"case {number}: {texts.size} texts where the generation has {planned.texts.size}; text #{index} is {repr found} where the generation has {repr wanted}"

def describeSource (header : String) : String :=
  let parts := header.splitOn " "
  let rest := " ".intercalate (parts.drop 3)
  if parts[2]? == some "pattern" then "pattern " ++ showText ("text " ++ rest) else "tree " ++ rest

def item (line : Option String) : String :=
  match line with
  | none => "(none)"
  | some l =>
    let words := l.splitOn " "
    match words with
    | w :: n :: _ => if w == "inst" || w == "cls" then s!"{w} #{n}" else if w == "st" then s!"states after {n} chars" else w
    | w :: _ => w
    | [] => ""

/-- The comparison report. -/
structure Report where
  cases : Nat := 0
  patternCases : Nat := 0
  treeCases : Nat := 0
  parseOk : Nat := 0
  parseFail : Nat := 0
  runs : Nat := 0
  stateLines : Nat := 0
  instLines : Nat := 0
  clsLines : Nat := 0
  derivLines : Nat := 0
  structureErrors : Nat := 0
  differences : Nat := 0
  expectedCounts : Option Counts := none
  countMismatches : Array Json := #[]
  plannedCases : Option Nat := none
  messages : Array String := #[]
  shown : Nat := 0
  /-- Cases that agree line for line with the plan and the derivatives (`matched` of `counts.json`). -/
  matchedCases : Nat := 0

def Report.fail (r : Report) (isStructure : Bool) (message : String) : Report :=
  let r := if isStructure then { r with structureErrors := r.structureErrors + 1 }
           else { r with differences := r.differences + 1 }
  let r := if r.shown < 20 then { r with messages := r.messages.push message } else r
  { r with shown := r.shown + 1 }

/-- Compare the two outputs. `cases` is the plan (`expectedCases`); with `none` the plan is not checked. -/
def compare (rustLines leanLines : Array String) (cases : Option (Array Planned)) : Report := Id.run do
  let counts := cases.map countsOf
  let mut report : Report := { expectedCounts := counts, plannedCases := cases.map (·.size) }
  let rustE := splitCases rustLines "processor"
  let leanE := splitCases leanLines "model"
  if let .error e := rustE then return report.fail true s!"STRUCTURE {e}"
  if let .error e := leanE then return report.fail true s!"STRUCTURE {e}"
  let rust := match rustE with | .ok r => r | .error _ => #[]
  let lean := match leanE with | .ok l => l | .error _ => #[]
  if rust.isEmpty || lean.isEmpty then
    return report.fail true s!"STRUCTURE empty output: processor {rust.size} cases, model {lean.size} cases"
  if rust.size != lean.size then
    report := report.fail true s!"STRUCTURE case count differs: processor {rust.size}, model {lean.size}"
  if let some cs := cases then
    if rust.size != cs.size then
      report := report.fail true s!"STRUCTURE processor has {rust.size} cases where the generation has {cs.size}"
  for number in [0 : min rust.size lean.size] do
    let r := rust[number]!
    let l := lean[number]!
    let checked : Except String (String × Bool × Array String × CaseStats × Array String × Nat ×
        Option (Option String × String × String)) := do
      let (kind, parsed, texts, stats) ← checkCase r number "processor"
      let (kept, derivs, derivBad) ← stripDeriv l
      let _ ← checkCase kept number "model"
      pure (kind, parsed, texts, stats, kept, derivs, derivBad)
    match checked with
    | .error e => report := report.fail true s!"STRUCTURE {e}"
    | .ok (kind, parsed, texts, stats, kept, derivs, derivBad) =>
      let mut planOk := true
      if let some cs := cases then
        if h : number < cs.size then
          match checkPlanned r number kind parsed texts cs[number] with
          | .ok () => pure ()
          | .error e =>
            report := report.fail true s!"STRUCTURE {e}"
            planOk := false
      report := { report with
        cases := report.cases + 1
        patternCases := report.patternCases + (if kind == "pattern" then 1 else 0)
        treeCases := report.treeCases + (if kind == "tree" then 1 else 0)
        parseOk := report.parseOk + (if kind == "pattern" && parsed then 1 else 0)
        parseFail := report.parseFail + (if kind == "pattern" && !parsed then 1 else 0)
        runs := report.runs + texts.size
        stateLines := report.stateLines + stats.st
        instLines := report.instLines + stats.inst
        clsLines := report.clsLines + stats.cls
        derivLines := report.derivLines + derivs }
      let mut first : Option (Option String × Option String) := none
      let mut text : Option String := none
      for index in [0 : max r.size kept.size] do
        let a := r[index]?
        let b := kept[index]?
        if let some a' := a then
          if a'.startsWith "text " then text := some a'
        if a != b then
          first := some (a, b)
          break
      if first.isNone && derivBad.isNone then
        if planOk then report := { report with matchedCases := report.matchedCases + 1 }
        continue
      let mut lines : Array String := #[s!"DIFF {number} {describeSource r[0]!}"]
      if let some (a, b) := first then
        let mut whereS := item (if a.isSome then a else b)
        if let some t := text then
          if whereS.startsWith "states" || whereS.startsWith "final" || whereS.startsWith "pfinal" then
            whereS := whereS ++ " of text " ++ showText t
        lines := lines ++ #[s!"  first difference at {whereS}", s!"  processor: {a.getD "None"}",
                             s!"  model:     {b.getD "None"}"]
      if let some (t, nfa, deriv) := derivBad then
        lines := lines.push s!"  model NFA {nfa} differs from derivatives {deriv} on text {showText (t.getD "text -")}"
      report := report.fail false ("\n".intercalate lines.toList)
  if let some c := counts then
    let observed : Counts := { pattern := report.patternCases, tree := report.treeCases,
                               parseFail := report.parseFail, runs := report.runs, derivLines := report.derivLines }
    for ((name, value), (_, obs)) in c.fields.zip observed.fields do
      if obs != value then
        let mm := Json.mkObj [("name", Json.str name), ("expected", toJson value), ("observed", toJson obs)]
        report := { report with countMismatches := report.countMismatches.push mm }
        let label := if name == "pattern" || name == "tree" || name == "parseFail" then s!"{name} cases" else name
        report := report.fail true s!"STRUCTURE {label}: expected {value} from the generation, found {obs}"
  return report

def passed (r : Report) : Bool := r.cases > 0 && r.structureErrors == 0 && r.differences == 0

def Report.countFields (r : Report) : List (String × Nat) :=
  [("cases", r.cases), ("patternCases", r.patternCases), ("treeCases", r.treeCases), ("parseOk", r.parseOk),
   ("parseFail", r.parseFail), ("runs", r.runs), ("stateLines", r.stateLines), ("instLines", r.instLines),
   ("clsLines", r.clsLines), ("derivLines", r.derivLines), ("structureErrors", r.structureErrors),
   ("differences", r.differences)]

def summary (r : Report) : String :=
  "summary " ++ " ".intercalate (r.countFields.map fun (n, v) => s!"{n}={v}")

def Report.toJsonObj (r : Report) (patternSize treeSize : Nat) : Json :=
  Json.mkObj ([("version", toJson (1 : Nat)), ("kind", Json.str "regex-nfa-comparison")] ++
    r.countFields.map (fun (n, v) => (n, toJson v)) ++
    [("expectedCounts", match r.expectedCounts with | some c => c.toJsonObj | none => Json.null),
     ("countMismatches", Json.arr r.countMismatches),
     ("plannedCases", match r.plannedCases with | some n => toJson n | none => Json.null),
     ("sizes", Json.mkObj [("pattern", toJson patternSize), ("tree", toJson treeSize)])])

/-! ## The stage's check of the report -/

def reportCountNames : List String :=
  ["cases", "patternCases", "treeCases", "parseOk", "parseFail", "runs", "stateLines", "instLines",
   "clsLines", "derivLines", "structureErrors", "differences", "plannedCases"]

/-- A JSON number that is a non-negative integer. Booleans, strings, and numbers with a decimal
    fraction are not: `Lean.Json` keeps `4.0` as mantissa 40 and exponent 1, so it is refused
    rather than read as 4. -/
private def natValue (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def natField (j : Json) (name : String) : Option Nat :=
  (j.getObjVal? name).toOption.bind natValue

/-- An object whose keys are exactly `names`, each a non-negative integer; the values in that order. -/
private def natObject (j : Json) (names : List String) : Option (List Nat) :=
  match j with
  | .obj kvs =>
    if kvs.foldl (init := 0) (fun n _ _ => n + 1) != names.length then none
    else names.mapM fun n => (kvs.get? n).bind natValue
  | _ => none

/--
Check a `report.json` against the generation conditions of the default sizes. It holds no expected
match result. It fails when no case was compared, a structure error or a difference was found, a
count, the version, or a value of `sizes` or `expectedCounts` is missing or not a non-negative
integer, the sizes are not the defaults, the expected counts, the planned cases and the counts
differ from those of the generation conditions, or the line counts that the generation does not fix
break the relations that every output of the comparison satisfies.
-/
def checkReport (code : Nat) (report : Json) : Except String Unit := do
  let expected := expectedCounts defaultPatternSize defaultTreeSize
  unless code == 0 && (report.getObjValAs? String "kind").toOption == some "regex-nfa-comparison" &&
      natField report "version" == some 1 do
    throw "regex NFA comparison failed"
  let mut vals : List (String × Nat) := []
  for name in reportCountNames do
    match natField report name with
    | some v => vals := (name, v) :: vals
    | none => throw "regex NFA comparison counts are missing or not non-negative integers"
  let v (n : String) : Nat := (vals.lookup n).getD 0
  let observed : Counts := { pattern := v "patternCases", tree := v "treeCases", parseFail := v "parseFail",
                             runs := v "runs", derivLines := v "derivLines" }
  let sizes := (report.getObjVal? "sizes").toOption.bind (natObject · ["pattern", "tree"])
  let exp := (report.getObjVal? "expectedCounts").toOption.bind (natObject · (expected.fields.map (·.1)))
  if sizes.isNone || exp.isNone then
    throw "regex NFA comparison sizes or expected counts are missing or not non-negative integers"
  let sizesOk := sizes == some [defaultPatternSize, defaultTreeSize]
  let expOk := exp == some (expected.fields.map (·.2))
  let mismatchesOk := (report.getObjVal? "countMismatches").toOption == some (Json.arr #[])
  unless sizesOk && expOk && observed == expected && mismatchesOk &&
      v "plannedCases" == v "cases" && v "cases" == expected.pattern + expected.tree do
    throw "regex NFA comparison does not match the generation of the default sizes"
  unless v "cases" > 0 && v "structureErrors" == 0 && v "differences" == 0 &&
      v "patternCases" + v "treeCases" == v "cases" && v "parseOk" + v "parseFail" == v "patternCases" &&
      v "runs" > 0 && v "derivLines" > 0 do
    throw "regex NFA comparison failed or is incomplete"
  -- The state, instruction, and class line counts are not computed from the generation; they are
  -- held to relations that `checkCase` and the model's `Nfa.compile` make true of any output that
  -- passes the comparison. Every run of a parsed case has at least `st 0`, and each `deriv` follows
  -- the `final` of such a run, so there are at least as many state lines as derivative lines. Every
  -- parsed case has an `nfa` line with `start < size`, so at least one instruction. A `cls` line is
  -- written for each class instruction only, and the fixed boundary inputs at the default sizes
  -- (checked by their headers) include character classes, so there is at least one.
  unless v "stateLines" ≥ v "derivLines" && v "instLines" ≥ v "parseOk" + v "treeCases" &&
      0 < v "clsLines" && v "clsLines" ≤ v "instLines" do
    throw "regex NFA comparison line counts break the relations of the output"

/-! ## The stage -/

def nfaTest : String := "string_pattern::nfa_tests::nfa_dump_for_formal_comparison"

/-- Split a dump into lines. Both writers end lines with LF only; a carriage return anywhere is
    refused (instead of being kept at the end of a line or removed), so a converted file is never
    compared. The empty element after a final newline is dropped. -/
def splitDumpText (text : String) (side : String) : Except String (Array String) := do
  if text.contains '\r' then throw s!"{side} dump contains a carriage return (CRLF line endings are refused)"
  let ls := text.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  return ls.toArray

private def readLines (p : System.FilePath) (side : String) : IO (Array String) := do
  IO.ofExcept (splitDumpText (← IO.FS.readFile p) side)

private def resolveLake (lake? : Option String) : IO (String × Array String) := do
  FormalPlan.LakeArgs.refuseParentLakeArgs
  let cmd ← match lake? with
    | some l => pure l
    | none => pure ((← IO.getEnv "BENITOITE_LAKE_CMD").getD "lake")
  let cmd := if cmd.isEmpty then "lake" else cmd
  return (cmd, #[])

private def runEcho (cmd : String) (args : Array String) (cwd : System.FilePath)
    (env : Array (String × Option String)) : IO Nat := do
  IO.println ("$ " ++ " ".intercalate (cmd :: args.toList))
  let r ← runSimple { cmd, args, cwd := some cwd, env }
  IO.print r.stdout
  IO.eprint r.stderr
  return r.exitCode

/-- The commands the stage starts: `cargo`, and `lake` with its leading arguments. -/
structure StageTools where
  cargo : String := "cargo"
  lake : String × Array String := ("lake", #[])

/-- `mismatched` of `counts.json`: the differences and structure errors of the comparison, and one
    more only when the stage's check of the report fails without any of them (so a failure that
    the comparison already counted is not counted twice). -/
def mismatchedCount (differences structureErrors : Nat) (gateOk : Bool) : Nat :=
  differences + structureErrors + (if gateOk || differences + structureErrors > 0 then 0 else 1)

/-- The stage run after the dump directory `tmp` is made; `runStageWith` removes it afterwards. -/
private def runStageIn (tools : StageTools) (processor formal output : System.FilePath) (patternSize treeSize : Nat)
    (tmp : System.FilePath) : IO UInt32 := do
  let rust := tmp / "processor.dump"
  let lean := tmp / "model.dump"
  let env : Array (String × Option String) := #[
    ("BENITOITE_NFA_DUMP", some rust.toString),
    ("BENITOITE_NFA_DUMP_PATTERN_SIZE", some (toString patternSize)),
    ("BENITOITE_NFA_DUMP_TREE_SIZE", some (toString treeSize))]
  let code ← runEcho tools.cargo #["test", "--offline", "-p", "benitoite-core", "--lib", nfaTest, "--", "--exact", "--nocapture"]
    processor env
  let present ← rust.pathExists
  if code != 0 || !present then
    IO.println s!"regex-nfa: the processor dump failed (exit {code}, dump {if present then "present" else "missing"})"
    IO.FS.removeDirAll tmp
    return 1
  let unsetEnv : Array (String × Option String) := #[
    ("BENITOITE_NFA_DUMP", none), ("BENITOITE_NFA_DUMP_PATTERN_SIZE", none), ("BENITOITE_NFA_DUMP_TREE_SIZE", none)]
  let (lakeCmd, lakeExtra) := tools.lake
  let code ← runEcho lakeCmd (lakeExtra ++ #["env", "lean", "-M", "12288", "--run", "tests/RegexNfaDump.lean",
    rust.toString, lean.toString]) formal unsetEnv
  let present ← lean.pathExists
  if code != 0 || !present then
    IO.println s!"regex-nfa: the model dump failed (exit {code}, dump {if present then "present" else "missing"})"
    IO.FS.removeDirAll tmp
    return 1
  let cases := expectedCases patternSize treeSize
  let report := compare (← readLines rust "processor") (← readLines lean "model") (some cases)
  IO.FS.removeDirAll tmp
  for m in report.messages do IO.println m
  let j := report.toJsonObj patternSize treeSize
  IO.FS.writeFile (output / "report.json") (j.pretty ++ "\n")
  IO.println (summary report)
  let ok := passed report
  IO.println ("regex-nfa: " ++ if ok then "the processor and the model agree" else "the processor and the model differ")
  -- The stage accepts the report only at the default sizes and the counts of their generation.
  let gate := checkReport (if ok then 0 else 1) j
  let gateOk := match gate with | .ok () => true | .error _ => false
  if let .error e := gate then IO.println s!"regex-nfa: {e}"
  IO.FS.writeFile (output / "counts.json")
    ((Json.mkObj [("matched", toJson report.matchedCases),
                  ("mismatched", toJson (mismatchedCount report.differences report.structureErrors gateOk))]).pretty ++ "\n")
  return if ok && gateOk then 0 else 1

/--
`formalSuite regex-nfa --processor <dir> --formal-root <dir> --output <new dir>
 [--pattern-size N] [--tree-size N]`.
-/
def runStageWith (tools : StageTools) (processor formal output : System.FilePath) (patternSize treeSize : Nat) :
    IO UInt32 := do
  -- The output destination is new, so that a previous report.json is never read by mistake.
  if ← output.pathExists then
    if (← output.readDir).size > 0 then
      throw (IO.userError s!"regex-nfa: output destination already exists: {output}")
  IO.FS.createDirAll output
  let tmp := output / "dump-tmp"
  if ← tmp.pathExists then IO.FS.removeDirAll tmp
  IO.FS.createDirAll tmp
  -- The dumps are removed also when reading or comparing them throws.
  try
    runStageIn tools processor formal output patternSize treeSize tmp
  finally
    if (← tmp.pathExists) then IO.FS.removeDirAll tmp


def runStage (processor formal output : System.FilePath) (patternSize treeSize : Nat)
    (lake? : Option String := none) : IO UInt32 := do
  runStageWith { lake := ← resolveLake lake? } processor formal output patternSize treeSize


/-! ## Self-test (small handwritten outputs; needs no build of the processor or the model) -/

/-- The processor side: `a*` (Split to Class and Match), a tree of an empty alternation, a parse failure. -/
def selfTestProcessor : Array String := #[
  "case 0 pattern 40,97,41,42", "parse ok ( rep 0 inf ( cls 97 97 ) )", "nfa start 2 size 3",
  "inst 0 M", "inst 1 C 2", "inst 2 S 1 0", "probes 96,97,98", "cls 1 010",
  "text -", "st 0 1,0 1", "final 1", "pfinal 1",
  "text 97,98", "st 0 1,0 1", "st 1 1,0 1", "st 2 - 0", "final 0", "pfinal 0",
  "case 1 tree ( alt )", "nfa start 0 size 1", "inst 0 M", "probes 0,1", "text 97", "st 0 - 0", "final 0",
  "case 2 pattern 40", "parse fail", "text 97", "pfinal 0"]

def selfTestPlan : Array Planned := #[
  { kind := "pattern", header := some "case 0 pattern 40,97,41,42", parsed := true, texts := #["text -", "text 97,98"] },
  { kind := "tree", header := some "case 1 tree ( alt )", parsed := true, texts := #["text 97"] },
  { kind := "pattern", header := some "case 2 pattern 40", parsed := false, texts := #["text 97"] }]

/-- The model side: a `deriv` with the same value right after each `final`. -/
def modelOf (lines : Array String) : Array String :=
  lines.foldl (init := #[]) fun out l =>
    if l.startsWith "final " then (out.push l).push ("deriv " ++ dropStr l 6) else out.push l

def replaceFirst (lines : Array String) (old new : String) : Array String :=
  let text := "\n".intercalate lines.toList
  match text.splitOn old with
  | h :: t => (((h ++ new ++ old.intercalate t).splitOn "\n").toArray)
  | [] => lines

def withoutCase (lines : Array String) (number : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut skip := false
  for l in lines do
    if l.startsWith "case " then skip := (l.splitOn " ")[1]! == toString number
    if !skip then out := out.push l
  return out

/-- Comparison and plan tests on hand-written outputs (both sides changed alike, lines missing,
    numbering, the plan's counts and headers). Returns the failures. -/
def selfTestComparisons : Array String := Id.run do
  let mut failures : Array String := #[]
  let p := selfTestProcessor
  let msgs (r : Report) : String := "\n".intercalate r.messages.toList
  let has (r : Report) (needle : String) : Bool := (msgs r |>.splitOn needle).length > 1
  -- Fails as a structure error (and, with `noDiff`, without any difference).
  let structFail (name : String) (rust lean : Array String) (needle : String) (cases : Option (Array Planned))
      (noDiff : Bool) (failures : Array String) : Array String :=
    let r := compare rust lean cases
    if passed r || r.structureErrors == 0 || !has r needle || (noDiff && r.differences != 0) then
      failures.push s!"{name}: expected a structure failure with {repr needle}, got {summary r}: {msgs r}"
    else failures
  let diffFail (name : String) (rust lean : Array String) (needle : String) (failures : Array String) : Array String :=
    let r := compare rust lean none
    if passed r || r.differences == 0 || r.structureErrors != 0 || !has r needle then
      failures.push s!"{name}: expected a difference with {repr needle} and no structure error, got {summary r}: {msgs r}"
    else failures
  let passes (name : String) (rust lean : Array String) (cases : Option (Array Planned)) (failures : Array String) :
      Array String :=
    let r := compare rust lean cases
    if passed r then failures else failures.push s!"{name}: expected to pass, got {summary r}: {msgs r}"
  let plan := selfTestPlan
  -- A duplicated case on both sides breaks the numbering.
  let dup := (p.extract 0 12) ++ p
  failures := structFail "duplicate case" dup (modelOf dup) "case 1: bad header" none false failures
  -- Lines other than `st` missing on both sides.
  for (old, new, needle) in [("final 0\npfinal 0\ncase 1", "pfinal 0\ncase 1", "final"),
                             ("nfa start 0 size 1\ninst 0 M\n", "", "nfa"),
                             ("cls 1 010\n", "", "cls"),
                             ("pfinal 1\n", "", "pfinal")] do
    let r := replaceFirst p old new
    failures := structFail s!"missing line {repr old}" r (modelOf r) needle none false failures
  -- The last case loses its only run on both sides (whole lines, so no empty line is left behind).
  let noText := p.extract 0 (p.size - 2)
  failures := structFail "parse failure without text" noText (modelOf noText) "case 2: no text" none false failures
  -- One side empty; a line before the first case.
  failures := structFail "processor empty" #[] (modelOf p) "empty output" none false failures
  failures := structFail "model empty" p #[] "empty output" none false failures
  failures := structFail "before the first case" #["text 97"] #["text 97"] "before the first case" none false failures
  -- `matched` counts the agreeing cases only: one differing case of the three leaves two.
  let oneDiff := compare p (modelOf (replaceFirst p "inst 2 S 1 0" "inst 2 S 0 1")) none
  unless oneDiff.cases == 3 && oneDiff.differences == 1 && oneDiff.matchedCases == 2 do
    failures := failures.push s!"matched cases with one difference: {oneDiff.matchedCases} of {oneDiff.cases}"
  let allAgree := compare p (modelOf p) (some plan)
  unless allAgree.cases == 3 && allAgree.matchedCases == 3 && passed allAgree do
    failures := failures.push s!"matched cases with no difference: {allAgree.matchedCases} of {allAgree.cases}"
  -- The order of an instruction's targets; the order of a state list (no structure error).
  failures := diffFail "instruction targets" p (modelOf (replaceFirst p "inst 2 S 1 0" "inst 2 S 0 1"))
    "first difference at inst #2" failures
  failures := diffFail "state order" p (modelOf (replaceFirst p "st 1 1,0 1" "st 1 0,1 1"))
    "states after 1 chars of text \"ab\"" failures
  failures := diffFail "final of the last text" p
    (replaceFirst (modelOf p) "final 0\nderiv 0\npfinal 0\ncase 1" "final 1\nderiv 1\npfinal 0\ncase 1")
    "final of text \"ab\"" failures
  -- deriv: another line between final and deriv; the missing deriv at the end of a tree case; a bad value.
  failures := structFail "line between final and deriv" p
    (replaceFirst (modelOf p) "final 1\nderiv 1\npfinal 1" "final 1\npfinal 1\nderiv 1")
    "final is not followed by deriv" none false failures
  failures := structFail "deriv missing at the end of a tree case" p
    (replaceFirst (modelOf p) "final 0\nderiv 0\ncase 2" "final 0\ncase 2") "final is not followed by deriv" none false failures
  failures := structFail "bad deriv value" p (replaceFirst (modelOf p) "deriv 1" "deriv x") "bad deriv value" none false failures
  -- The same run removed from both sides: the outputs agree, the plan finds it.
  let removed := replaceFirst p "text 97,98\nst 0 1,0 1\nst 1 1,0 1\nst 2 - 0\nfinal 0\npfinal 0\n" ""
  failures := passes "run removed from both, without the plan" removed (modelOf removed) none failures
  failures := structFail "run removed from both" removed (modelOf removed) "case 0: 1 texts where the generation has 2"
    (some plan) true failures
  let rRemoved := compare removed (modelOf removed) (some plan)
  unless rRemoved.countMismatches.contains (Json.mkObj [("name", Json.str "runs"), ("expected", toJson (4 : Nat)),
      ("observed", toJson (3 : Nat))]) do
    failures := failures.push s!"run removed from both: countMismatches {rRemoved.countMismatches}"
  -- The same run duplicated on both sides; one string replaced by another without changing the count.
  let run := "text -\nst 0 1,0 1\nfinal 1\npfinal 1\n"
  let twice := replaceFirst p run (run ++ run)
  failures := structFail "run duplicated in both" twice (modelOf twice) "case 0: 3 texts where the generation has 2"
    (some plan) true failures
  let swapped := replaceFirst p "text 97,98\nst 0 1,0 1\nst 1 1,0 1\nst 2 - 0\nfinal 0\npfinal 0\n" run
  failures := structFail "run replaced in both" swapped (modelOf swapped) "text #1 is" (some plan) true failures
  let rSwapped := compare swapped (modelOf swapped) (some plan)
  if rSwapped.countMismatches.any (fun m => (m.getObjValAs? String "name").toOption == some "runs") then
    failures := failures.push s!"run replaced in both: the run count should not differ: {rSwapped.countMismatches}"
  -- A run removed from both sides of a parse failure.
  let planFail := plan.set! 2 { (plan[2]!) with texts := #["text 97", "text 98"] }
  let full := p ++ #["text 98", "pfinal 0"]
  failures := passes "parse failure with two texts" full (modelOf full) (some planFail) failures
  failures := structFail "run removed from a parse failure" p (modelOf p) "case 2: 1 texts where the generation has 2"
    (some planFail) true failures
  -- A fixed tree, a fixed pattern, a parse result and a kind replaced on both sides.
  let tree := replaceFirst p "case 1 tree ( alt )" "case 1 tree ( cat ( alt ) )"
  failures := structFail "fixed tree replaced" tree (modelOf tree) "case 1: header" (some plan) true failures
  let pat := replaceFirst p "case 0 pattern 40,97,41,42" "case 0 pattern 40,98,41,42"
  failures := structFail "fixed pattern replaced" pat (modelOf pat) "case 0: header" (some plan) true failures
  let kind := replaceFirst p "case 2 pattern 40\nparse fail\ntext 97\npfinal 0"
    "case 2 tree ( alt )\nnfa start 0 size 1\ninst 0 M\nprobes 0,1\ntext 97\nst 0 - 0\nfinal 0"
  failures := structFail "kind and parse result swapped" kind (modelOf kind) "case 2:" (some plan) true failures
  -- The plan alone changes the kind, or the parse result, of one case.
  let wrongKind := plan.set! 2 { (plan[2]!) with kind := "tree" }
  failures := structFail "planned kind changed" p (modelOf p) "pattern parsed=false where the generation has tree parsed=false"
    (some wrongKind) true failures
  let wrongParse := plan.set! 2 { (plan[2]!) with parsed := true }
  failures := structFail "planned parse result changed" p (modelOf p)
    "pattern parsed=false where the generation has pattern parsed=true" (some wrongParse) true failures
  -- Cases without a header (enumerated trees) do not constrain the header.
  let planNoHeader := plan.set! 1 { (plan[1]!) with header := none }
  failures := passes "enumerated case without a header" tree (modelOf tree) (some planNoHeader) failures
  -- The processor's case count against the plan.
  let short := withoutCase p 2
  failures := structFail "plan case count" short (modelOf short) "processor has 2 cases where the generation has 3"
    (some plan) false failures
  -- Numbers out of range on both sides; a direct tree's class ends may be any number.
  for (old, new, needle) in [("st 1 1,0 1", "st 1 1,999 1", "state outside the 3 instructions"),
                             ("st 0 - 0", "st 0 1 0", "state outside the 1 instructions"),
                             ("text 97\npfinal 0", "text 1114112\npfinal 0", "not a Unicode scalar value"),
                             ("case 2 pattern 40", "case 2 pattern 57343", "not a Unicode scalar value"),
                             ("probes 0,1", "probes 0,55296", "not a Unicode scalar value")] do
    let r := replaceFirst p old new
    failures := structFail s!"out of range {repr new}" r (modelOf r) needle none false failures
  let cls := replaceFirst p "case 1 tree ( alt )" "case 1 tree ( cls 55296 57343 1114112 2097152 )"
  failures := passes "direct tree class ends" cls (modelOf cls) none failures
  -- CRLF line endings are refused.
  if (splitDumpText "case 0 pattern 97\r\nparse fail\r\n" "processor").toOption.isSome then
    failures := failures.push "a CRLF dump was accepted"
  unless (splitDumpText "a\nb\n" "processor").toOption == some #["a", "b"] do
    failures := failures.push "an LF dump was not split into its lines"
  return failures

/-- The generation fixed by independent numbers (not computed from `expectedCases`). -/
def selfTestGeneration : Array String := Id.run do
  let mut failures : Array String := #[]
  let check (name : String) (ok : Bool) (failures : Array String) : Array String :=
    if ok then failures else failures.push s!"generation: {name}"
  failures := check "enumerated pattern trees 3984" (enumerated patternLeaves patternUnary 4 == 3984) failures
  failures := check "enumerated direct trees 1359" (enumerated treeLeaves treeUnary 3 == 1359) failures
  failures := check "enumerated at sizes 5 and 4"
    (enumerated patternLeaves patternUnary 5 + enumerated treeLeaves treeUnary 4 == 41286 + 18684) failures
  let cases := expectedCases defaultPatternSize defaultTreeSize
  let counts := countsOf cases
  failures := check s!"default cases 5415 ({cases.size})" (cases.size == 5415) failures
  failures := check s!"default counts {repr counts}"
    (counts == { pattern := 3984 + 53, tree := 1359 + 19, parseFail := 3, runs := 297734, derivLines := 297569 }) failures
  -- 55 strings per case; the four long repetitions have 5, 7, 9 and 8 instead; [0-9a-f]{64} 3 more;
  -- the sparse classes 97 more. deriv lines leave out the 3 parse failures (55 each).
  failures := check "runs formula" (5415 * 55 - 4 * 55 + (5 + 7 + 9 + 8) + 3 + 97 == 297734) failures
  let larger := expectedCounts 5 4
  failures := check s!"larger sizes 60042 ({larger.pattern + larger.tree})" (larger.pattern + larger.tree == 60042) failures
  let headed := (List.range cases.size).filter fun n => (cases[n]!).header.isSome
  failures := check "fixed headers at 3984..4036 and 5396..5414"
    (headed == List.range' 3984 53 ++ List.range' 5396 19) failures
  failures := check "header 4029" ((cases[4029]!).header == some "case 4029 pattern 97,42,42") failures
  failures := check "parse results 4028..4032"
    ([4028, 4029, 4030, 4031, 4032].map (fun n => (cases[n]!).parsed) == [true, false, false, false, true]) failures
  failures := check "header 4035"
    ((cases[4035]!).header == some "case 4035 pattern 40,97,123,50,44,51,125,41,123,51,48,48,125") failures
  failures := check "texts of 4035" ((cases[4035]!).texts.size == 9) failures
  failures := check "header 5408"
    ((cases[5408]!).header == some "case 5408 tree ( rep 0 inf ( cat ( rep 0 inf ( cls 97 97 ) ) ) )") failures
  failures := check "header 5409"
    ((cases[5409]!).header == some "case 5409 tree ( rep 1 inf ( alt ( rep 0 inf ( cls 97 97 ) ) ) )") failures
  failures := check "header 5412" ((((cases[5412]!).header.getD "").splitOn " 65520 65534 65536 65552 ").length > 1) failures
  failures := check "texts of the sparse classes"
    ((List.range' 5410 5).map (fun n => (cases[n]!).texts.size) == [67, 75, 80, 75, 75]) failures
  return failures

/-- The stage run with stand-in `cargo` and `lake` executables (shell scripts). Returns the failures. -/
def selfTestStage : IO (Array String) := do
  let mut failures : Array String := #[]
  let base ← match ← IO.getEnv "BENITOITE_FORMAL_TMP" with
    | some d => if d.isEmpty then IO.FS.createTempDir else do
        let dir := System.FilePath.mk d / s!"regex-nfa-stage-{← IO.monoNanosNow}"
        IO.FS.createDirAll dir
        pure dir
    | none => IO.FS.createTempDir
  try
    let procDump := base / "processor.dump"
    let modelDump := base / "model.dump"
    IO.FS.writeFile procDump ("\n".intercalate selfTestProcessor.toList ++ "\n")
    let differing := replaceFirst (modelOf selfTestProcessor) "final 0\nderiv 0" "final 1\nderiv 1"
    IO.FS.writeFile modelDump ("\n".intercalate differing.toList ++ "\n")
    let script (name body : String) : IO String := do
      let path := base / name
      IO.FS.writeFile path ("#!/bin/sh\n" ++ body ++ "\n")
      IO.setAccessRights path { user := { read := true, write := true, execution := true } }
      return path.toString
    let cargoFail ← script "cargo-fail" "exit 3"
    let cargoNoDump ← script "cargo-nodump" "exit 0"
    let cargoOk ← script "cargo-ok" s!"cp '{procDump}' \"$BENITOITE_NFA_DUMP\""
    -- The marker shows whether the stage started Lake at all.
    let marker := base / "lake-ran"
    let lakeFail ← script "lake-fail" s!"touch '{marker}'\nexit 4"
    let lakeNoDump ← script "lake-nodump" s!"touch '{marker}'\nexit 0"
    let lakeOk ← script "lake-ok" s!"for a; do last=$a; done; cp '{modelDump}' \"$last\""
    -- A stand-in that writes a whole dump and then exits non-zero: the stage must not use the dump.
    -- The side file shows that the dump was really written before the failure.
    let cargoWrote := base / "cargo-wrote"
    let lakeWrote := base / "lake-wrote"
    let cargoFailDump ← script "cargo-fail-with-dump"
      s!"cp '{procDump}' \"$BENITOITE_NFA_DUMP\" || exit 99\ntouch '{cargoWrote}'\nexit 3"
    -- Exit 101 is what Cargo returns when a test fails, here after a whole, valid dump was written.
    let cargoWrote101 := base / "cargo-wrote-101"
    let cargoFailDump101 ← script "cargo-fail-101-with-dump"
      s!"cp '{procDump}' \"$BENITOITE_NFA_DUMP\" || exit 99\ntouch '{cargoWrote101}'\nexit 101"
    let lakeFailDump ← script "lake-fail-with-dump"
      s!"touch '{marker}'\nfor a; do last=$a; done\ncp '{modelDump}' \"$last\" || exit 99\ntouch '{lakeWrote}'\nexit 4"
    let lakeMarked ← script "lake-marked"
      s!"touch '{marker}'\nfor a; do last=$a; done; cp '{modelDump}' \"$last\""
    let mut n : Nat := 0
    for (name, cargo, lake, wantReport, wantLake, wrote) in [
        ("cargo fails", cargoFail, lakeMarked, false, some false, none),
        ("cargo fails after writing a dump", cargoFailDump, lakeMarked, false, some false, some cargoWrote),
        ("cargo exits 101 after writing a dump", cargoFailDump101, lakeMarked, false, some false, some cargoWrote101),
        ("cargo passes without a dump", cargoNoDump, lakeMarked, false, some false, none),
        ("lean fails", cargoOk, lakeFail, false, some true, none),
        ("lean fails after writing a dump", cargoOk, lakeFailDump, false, some true, some lakeWrote),
        ("lean passes without a dump", cargoOk, lakeNoDump, false, some true, none),
        ("the outputs differ", cargoOk, lakeMarked, true, some true, none)] do
      n := n + 1
      if (← marker.pathExists) then IO.FS.removeFile marker
      let out := base / s!"out-{n}"
      let code ← runStageWith { cargo, lake := (lake, #[]) } base base out defaultPatternSize defaultTreeSize
      let hasReport ← (out / "report.json").pathExists
      let hasCounts ← (out / "counts.json").pathExists
      if code != 1 || hasReport != wantReport || hasCounts != wantReport then
        failures := failures.push s!"stage {name}: exit {code}, report.json {hasReport}, counts.json {hasCounts}"
      if let some want := wantLake then
        let ran ← marker.pathExists
        if ran != want then
          failures := failures.push s!"stage {name}: lake {if ran then "ran" else "did not run"}"
      if let some side := wrote then
        unless (← side.pathExists) do
          failures := failures.push s!"stage {name}: the stand-in did not write its dump"
      if wantReport && hasReport then
        let rep ← IO.ofExcept (Json.parse (← IO.FS.readFile (out / "report.json")))
        let cnt ← IO.ofExcept (Json.parse (← IO.FS.readFile (out / "counts.json")))
        let d := (rep.getObjValAs? Nat "differences").toOption.getD 0
        let st := (rep.getObjValAs? Nat "structureErrors").toOption.getD 0
        let mm := (cnt.getObjValAs? Nat "mismatched").toOption.getD 0
        if d == 0 || mm != d + st then
          failures := failures.push s!"stage {name}: differences {d}, structure errors {st}, mismatched {mm}"
    -- An output destination that already holds a report is refused before anything runs.
    let old := base / "out-existing"
    IO.FS.createDirAll old
    IO.FS.writeFile (old / "report.json") "{}\n"
    let refused ← try
        let _ ← runStageWith { cargo := cargoOk, lake := (lakeOk, #[]) } base base old defaultPatternSize defaultTreeSize
        pure false
      catch e => pure (((toString e).splitOn "already exists").length > 1)
    unless refused do failures := failures.push "stage: an output destination with a report was not refused"
    if (← IO.FS.readFile (old / "report.json")) != "{}\n" then
      failures := failures.push "stage: the existing report was overwritten"
    -- A dump that is refused while it is read (CRLF line endings) leaves no dump directory behind.
    let crlfDump := base / "processor-crlf.dump"
    IO.FS.writeFile crlfDump ("\r\n".intercalate selfTestProcessor.toList ++ "\r\n")
    let cargoCrlf ← script "cargo-crlf" s!"cp '{crlfDump}' \"$BENITOITE_NFA_DUMP\""
    let outCrlf := base / "out-crlf"
    let crlfRefused ← try
        let _ ← runStageWith { cargo := cargoCrlf, lake := (lakeOk, #[]) } base base outCrlf
          defaultPatternSize defaultTreeSize
        pure false
      catch e => pure (((toString e).splitOn "carriage return").length > 1)
    unless crlfRefused do failures := failures.push "stage: a CRLF dump was not refused while it was read"
    if (← (outCrlf / "dump-tmp").pathExists) then
      failures := failures.push "stage: the dump directory was left after a read failure"
  finally
    try IO.FS.removeDirAll base catch _ => pure ()
  -- mismatched is not counted twice.
  unless mismatchedCount 1 0 false == 1 && mismatchedCount 0 0 false == 1 && mismatchedCount 0 0 true == 0 &&
      mismatchedCount 2 3 false == 5 do
    failures := failures.push "mismatchedCount"
  return failures

def runSelfTest : IO UInt32 := do
  let mut failures : Array String := #[]
  let expectFail (name : String) (rust lean : Array String) (isStruct : Bool) (needle : String)
      (cases : Option (Array Planned)) (failures : Array String) : Array String :=
    let r := compare rust lean cases
    let field := if isStruct then r.structureErrors else r.differences
    let text := "\n".intercalate r.messages.toList
    if passed r || field == 0 || (text.splitOn needle).length < 2 then
      failures.push s!"{name}: expected a failure with {repr needle}, got {summary r}: {text}"
    else failures
  -- Agreeing outputs pass, with and without the plan.
  let ok := compare selfTestProcessor (modelOf selfTestProcessor) none
  unless passed ok && (ok.cases, ok.patternCases, ok.treeCases, ok.parseOk, ok.parseFail, ok.runs, ok.stateLines,
      ok.derivLines) == (3, 2, 1, 1, 1, 4, 5, 3) do
    failures := failures.push s!"agreeing outputs: {summary ok} {ok.messages}"
  let okPlan := compare selfTestProcessor (modelOf selfTestProcessor) (some selfTestPlan)
  unless passed okPlan do failures := failures.push s!"agreeing outputs with the plan: {okPlan.messages}"
  let p := selfTestProcessor
  -- A case missing from both sides breaks the numbering; at the end, the plan's counts find it.
  let r1 := withoutCase p 1
  failures := expectFail "missing case" r1 (modelOf r1) true "case 1: bad header" none failures
  let r2 := withoutCase p 2
  failures := expectFail "missing last case" r2 (modelOf r2) true "parseFail cases: expected 1" (some selfTestPlan) failures
  failures := expectFail "case count" p (modelOf r2) true "case count differs" none failures
  -- Empty outputs.
  failures := expectFail "empty" #[] #[] true "empty output" none failures
  -- A differing final, a differing state list, and a differing class membership.
  failures := expectFail "final" p (replaceFirst (modelOf p) "final 0\nderiv 0" "final 1\nderiv 1") false
    "first difference at final" none failures
  failures := expectFail "states" p (modelOf (replaceFirst p "st 1 1,0 1" "st 1 0,1 1")) false
    "first difference at states after 1 chars" none failures
  failures := expectFail "class" p (modelOf (replaceFirst p "cls 1 010" "cls 1 011")) false "cls #1" none failures
  -- deriv missing, duplicated, and differing from the NFA.
  failures := expectFail "deriv missing" p (replaceFirst (modelOf p) "final 1\nderiv 1" "final 1") true
    "final is not followed by deriv" none failures
  failures := expectFail "deriv duplicated" p (replaceFirst (modelOf p) "deriv 1" "deriv 1\nderiv 1") true
    "deriv without a preceding final" none failures
  failures := expectFail "deriv value" p (replaceFirst (modelOf p) "final 1\nderiv 1" "final 1\nderiv 0") false
    "differs from derivatives" none failures
  -- A state outside the instructions, a text number that is not a scalar value, a missing st line.
  let bad1 := replaceFirst p "st 0 1,0 1\nfinal 1" "st 0 1,3 1\nfinal 1"
  failures := expectFail "state range" bad1 (modelOf bad1) true "state outside the 3 instructions" none failures
  let bad2 := replaceFirst p "text 97\nst 0 - 0" "text 55296\nst 0 - 0"
  failures := expectFail "scalar" bad2 (modelOf bad2) true "not a Unicode scalar value" none failures
  let bad3 := replaceFirst p "st 2 - 0\n" ""
  failures := expectFail "missing st" bad3 (modelOf bad3) true "expected \"st\"" none failures
  -- A list of strings and a header that differ from the plan.
  let plan2 := selfTestPlan.set! 1 { (selfTestPlan[1]!) with texts := #["text 98"] }
  failures := expectFail "planned texts" p (modelOf p) true "text #0 is" (some plan2) failures
  let plan3 := selfTestPlan.set! 1 { (selfTestPlan[1]!) with header := some "case 1 tree ( cat )" }
  failures := expectFail "planned header" p (modelOf p) true "where the generation has" (some plan3) failures
  -- The generation of the default sizes.
  let counts := expectedCounts defaultPatternSize defaultTreeSize
  unless (counts.pattern, counts.tree, counts.parseFail) == (4037, 1378, 3) do
    failures := failures.push s!"default generation counts: {repr counts}"
  -- The stage's check: a valid report passes and broken ones fail.
  let cases := counts.pattern + counts.tree
  let good : Json := Json.mkObj [
    ("version", toJson (1 : Nat)), ("kind", Json.str "regex-nfa-comparison"), ("cases", toJson cases),
    ("patternCases", toJson counts.pattern), ("treeCases", toJson counts.tree),
    ("parseOk", toJson (counts.pattern - counts.parseFail)), ("parseFail", toJson counts.parseFail),
    ("runs", toJson counts.runs), ("stateLines", toJson (741000 : Nat)), ("instLines", toJson (22874 : Nat)),
    ("clsLines", toJson (10743 : Nat)), ("derivLines", toJson counts.derivLines), ("structureErrors", toJson (0 : Nat)),
    ("differences", toJson (0 : Nat)), ("expectedCounts", counts.toJsonObj), ("countMismatches", Json.arr #[]),
    ("plannedCases", toJson cases), ("sizes", Json.mkObj [("pattern", toJson (4 : Nat)), ("tree", toJson (3 : Nat))])]
  if let .error e := checkReport 0 good then failures := failures.push s!"valid report rejected: {e}"
  -- The same report read back from its text (as `report.json` is written) still passes.
  match Json.parse good.pretty with
  | .ok j => if let .error e := checkReport 0 j then failures := failures.push s!"valid report text rejected: {e}"
  | .error e => failures := failures.push s!"valid report text does not parse: {e}"
  let fromText (s : String) : Json := (Json.parse s).toOption.getD (Json.str s!"unparsed {s}")
  let withNats (j : Json) (kvs : List (String × Nat)) : Json := kvs.foldl (fun j (k, n) => j.setObjVal! k (toJson n)) j
  if (checkReport 1 good).toOption.isSome then failures := failures.push "nonzero exit accepted"
  let erase (j : Json) (k : String) : Json := match j with
    | .obj kvs => .obj (kvs.erase k)
    | other => other
  let broken : List (String × Json) := [
    ("no stateLines", erase good "stateLines"), ("no instLines", erase good "instLines"),
    ("no clsLines", erase good "clsLines"), ("no sizes", erase good "sizes"), ("no plan", erase good "plannedCases"),
    ("sizes", good.setObjVal! "sizes" (Json.mkObj [("pattern", toJson (5 : Nat)), ("tree", toJson (4 : Nat))])),
    ("negative", good.setObjVal! "clsLines" (toJson (-1 : Int))), ("boolean", good.setObjVal! "differences" (Json.bool false)),
    ("text", good.setObjVal! "runs" (Json.str (toString counts.runs))),
    ("expected", good.setObjVal! "expectedCounts" ({ counts with runs := counts.runs - 1 }).toJsonObj),
    ("runs", good.setObjVal! "runs" (toJson (counts.runs - 1))),
    ("derivs", good.setObjVal! "derivLines" (toJson (counts.derivLines + 1))),
    ("planned", good.setObjVal! "plannedCases" (toJson (cases + 1))),
    ("mismatches", good.setObjVal! "countMismatches" (Json.arr #[Json.mkObj [("name", Json.str "runs")]])),
    ("differences", good.setObjVal! "differences" (toJson (1 : Nat))),
    ("structure", good.setObjVal! "structureErrors" (toJson (1 : Nat))),
    ("parse", good.setObjVal! "parseOk" (toJson counts.pattern)),
    ("kind", good.setObjVal! "kind" (Json.str "other")), ("version", good.setObjVal! "version" (toJson (2 : Nat))),
    -- Line counts that break the relations of any compared output.
    ("zero lines", withNats good [("stateLines", 0), ("instLines", 0), ("clsLines", 0)]),
    ("no class line", good.setObjVal! "clsLines" (toJson (0 : Nat))),
    ("class lines above instructions", good.setObjVal! "clsLines" (toJson (22874 + 1 : Nat))),
    ("state lines below derivatives", good.setObjVal! "stateLines" (toJson (counts.derivLines - 1))),
    ("instructions below parsed cases", withNats good [("instLines", cases - counts.parseFail - 1), ("clsLines", 1)]),
    -- Values of another JSON type, read from text as a report file would be.
    ("version true", good.setObjVal! "version" (Json.bool true)), ("version 1.0", good.setObjVal! "version" (fromText "1.0")),
    ("count with a fraction", good.setObjVal! "cases" (fromText s!"{cases}.0")),
    ("line count with a fraction", good.setObjVal! "clsLines" (fromText "10743.0")),
    ("sizes 4.0", good.setObjVal! "sizes" (fromText "{\"pattern\": 4.0, \"tree\": 3}")),
    ("sizes true", good.setObjVal! "sizes" (fromText "{\"pattern\": 4, \"tree\": true}")),
    ("sizes text", good.setObjVal! "sizes" (fromText "{\"pattern\": \"4\", \"tree\": 3}")),
    ("sizes extra key", good.setObjVal! "sizes" (fromText "{\"pattern\": 4, \"tree\": 3, \"other\": 0}")),
    ("expected with a fraction", good.setObjVal! "expectedCounts" ((counts.toJsonObj).setObjVal! "runs" (fromText s!"{counts.runs}.0"))),
    ("expected text", good.setObjVal! "expectedCounts" ((counts.toJsonObj).setObjVal! "tree" (Json.str (toString counts.tree)))),
    ("expected false", good.setObjVal! "expectedCounts" ((counts.toJsonObj).setObjVal! "parseFail" (Json.bool false)))]
  for (name, j) in broken do
    match checkReport 0 j with
    | .ok () => failures := failures.push s!"broken report accepted: {name}"
    | .error e => unless (e.splitOn "regex NFA").length > 1 do failures := failures.push s!"{name}: {e}"
  failures := failures ++ selfTestComparisons ++ selfTestGeneration ++ (← selfTestStage)
  for f in failures do IO.eprintln s!"FAIL regex-nfa self-test: {f}"
  IO.println s!"regex-nfa self-test: {if failures.isEmpty then "OK" else s!"{failures.size} failures"}"
  return if failures.isEmpty then 0 else 1

def cliMain (args : List String) : IO UInt32 := do
  if cliHasFlag args "--self-test" then return ← runSelfTest
  -- `--compare <processor dump> <model dump> [--report <file>]`: compare two existing outputs only.
  if let some rustPath := cliGetOpt args "--compare" then
    let modelPath ← match args.dropWhile (· != "--compare") with
      | _ :: _ :: m :: _ => pure m
      | _ => throw (IO.userError "regex-nfa --compare requires <processor dump> <model dump>")
    let ps := ((cliGetOpt args "--pattern-size").bind String.toNat?).getD defaultPatternSize
    let ts := ((cliGetOpt args "--tree-size").bind String.toNat?).getD defaultTreeSize
    let report := compare (← readLines rustPath "processor") (← readLines modelPath "model") (some (expectedCases ps ts))
    for m in report.messages do IO.println m
    if let some out := cliGetOpt args "--report" then
      IO.FS.writeFile out ((report.toJsonObj ps ts).pretty ++ "\n")
    IO.println (summary report)
    return if passed report then 0 else 1
  let some processor := cliGetOpt args "--processor" | throw (IO.userError "regex-nfa: missing --processor")
  let some formal := cliGetOpt args "--formal-root" | throw (IO.userError "regex-nfa: missing --formal-root")
  let some output := cliGetOpt args "--output" | throw (IO.userError "regex-nfa: missing --output")
  let ps := ((cliGetOpt args "--pattern-size").bind String.toNat?).getD defaultPatternSize
  let ts := ((cliGetOpt args "--tree-size").bind String.toNat?).getD defaultTreeSize
  runStage (System.FilePath.mk processor) (System.FilePath.mk formal) (System.FilePath.mk output) ps ts
    (cliGetOpt args "--lake")

end FormalSuite.Exchange.RegexNfa
