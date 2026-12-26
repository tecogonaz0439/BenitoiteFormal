import Benitoite.Release.Refinement.RegexNfa

/-!
# 処理系の NFA と形式化の模型を照らすための書き出し

処理系の試験 `nfa_dump_for_formal_comparison`（`crates/benitoite-core/src/string_pattern/nfa_tests.rs`）
は、環境変数 `BENITOITE_NFA_DUMP` で指したファイルに、構文木（パターンの文字列か、解析器を通さない木）と
文字列の組ごとに、組み立てた命令と実行の移り変わりを書き出す。この台本はその書き出しから構文木と文字列
だけを読み、同じ形を形式化の模型 `Nfa.compile`・`Nfa.startStates`・`Nfa.step`・`Nfa.matches` で書き出す。
二つの書き出しを比べると、処理系の組み立てと実行が模型と同じかが分かる。

```sh
lake env lean -M 12288 --run tests/RegexNfaDump.lean <処理系の書き出し> <この台本の書き出し>
```

書き出しの行:

- `case <番号> pattern <パターンのスカラー値の列>`、または `case <番号> tree <木>`。
- `parse ok <木>`・`parse fail`（パターンのときだけ）。
- `nfa start <入口> size <命令の数>` と、命令ごとの `inst <番号> M`・`inst <番号> C <行き先>`・
  `inst <番号> S <一つ目> <二つ目>`。
- `probes <文字の番号の列>` と、文字の集まりの命令ごとの `cls <番号> <所属の 0・1 の列>`。
  模型は構文木の区間の列をそのまま持ち、所属を `Regex.inRanges` で判定する。
- 文字列ごとの `text <スカラー値の列>`、状態の列 `st <読んだ文字の数> <状態の列> <受理>`（状態の列が
  空になったら残りを読まない）、`final <一致>`。この台本は導関数の一致 `deriv <一致>` を足す。
  パターンのときは解析を通した一致 `pfinal <一致>` も書く。

番号の列は `,` で区切り、空は `-` と書く。木は空白で区切った字句の列で、`emp`・`eps`・
`( cls <下端> <上端> … )`・`( cat <木> … )`・`( alt <木> … )`・`( rep <下限> <上限か inf> <木> )` である。
直接作った木は、読んだ木を `printTree` で印字し直して元の字句の列と比べ、違えば失敗にする。
期待する結果は持たない。比べるのは `formalSuite regex-nfa`（`FormalSuite/Exchange/RegexNfa.lean`）である。
-/

open Benitoite.Release.Refinement

namespace RegexNfaDump

def numbers (xs : List Nat) : String :=
  if xs.isEmpty then "-" else ",".intercalate (xs.map toString)

def parseNumbers (s : String) : Option (List Nat) :=
  if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?

def ofScalars (xs : List Nat) : String := String.ofList (xs.map Char.ofNat)

def bit (b : Bool) : String := if b then "1" else "0"

partial def printTree : Regex → String
  | .empty => "emp"
  | .epsilon => "eps"
  | .charClass rs => "( cls" ++ String.join (rs.map fun p => s!" {p.1} {p.2}") ++ " )"
  | .concat ps => "( cat" ++ String.join (ps.map fun p => " " ++ printTree p) ++ " )"
  | .alt ps => "( alt" ++ String.join (ps.map fun p => " " ++ printTree p) ++ " )"
  | .repeat b lo hi =>
      let h := match hi with
        | some n => toString n
        | none => "inf"
      s!"( rep {lo} {h} " ++ printTree b ++ " )"

partial def readRanges : List String → List (Nat × Nat) → Option (Regex × List String)
  | ")" :: rest, acc => some (.charClass acc.reverse, rest)
  | lo :: hi :: rest, acc => do
      let lo ← lo.toNat?
      let hi ← hi.toNat?
      readRanges rest ((lo, hi) :: acc)
  | _, _ => none

mutual
  partial def readTree : List String → Option (Regex × List String)
    | "emp" :: rest => some (.empty, rest)
    | "eps" :: rest => some (.epsilon, rest)
    | "(" :: "cls" :: rest => readRanges rest []
    | "(" :: "cat" :: rest => do
        let (ps, rest) ← readParts rest []
        some (.concat ps, rest)
    | "(" :: "alt" :: rest => do
        let (ps, rest) ← readParts rest []
        some (.alt ps, rest)
    | "(" :: "rep" :: lo :: hi :: rest => do
        let lo ← lo.toNat?
        let hi ← if hi == "inf" then some none else hi.toNat?.map some
        let (b, rest) ← readTree rest
        match rest with
        | ")" :: rest => some (.repeat b lo hi, rest)
        | _ => none
    | _ => none

  partial def readParts : List String → List Regex → Option (List Regex × List String)
    | ")" :: rest, acc => some (acc.reverse, rest)
    | tokens, acc => do
        let (p, rest) ← readTree tokens
        readParts rest (p :: acc)
end

partial def treeRanges : Regex → List (Nat × Nat)
  | .empty => []
  | .epsilon => []
  | .charClass rs => rs
  | .concat ps => ps.flatMap treeRanges
  | .alt ps => ps.flatMap treeRanges
  | .repeat b _ _ => treeRanges b

/-- 所属を比べる文字の番号。処理系の試験の `dump_probes` と同じ決め方である。 -/
def probes (rs : List (Nat × Nat)) : List Nat :=
  let base := List.range 128 ++
    [0x80, 0xFF, 0x100, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
  let around (e : Nat) : List Nat := (if e = 0 then [] else [e - 1]) ++ [e, e + 1]
  let ends := rs.flatMap fun p => around p.1 ++ around p.2
  let all := (base ++ ends).filter Regex.isScalar
  (all.mergeSort (· ≤ ·)).eraseDups

/-- 状態の列の移り変わり。`Nfa.run` と同じく、状態の列が空になったら残りを読まない。 -/
def stateLines (n : Nfa) (text : List Char) : List String :=
  let rec go (cur : List Nat) (read : Nat) : List Char → List String
    | [] => []
    | c :: cs =>
        if cur.isEmpty then []
        else
          let nxt := n.step cur c
          s!"st {read + 1} {numbers nxt} {bit (n.accepts nxt)}" :: go nxt (read + 1) cs
  let s0 := n.startStates
  s!"st 0 {numbers s0} {bit (n.accepts s0)}" :: go s0 0 text

def compiledLines (r : Regex) (pattern : Option String) (texts : List String) : List String :=
  let n := Nfa.compile r
  let insts := n.insts.toList
  let header := s!"nfa start {n.start} size {insts.length}"
  let instLines := (List.range insts.length).zip insts |>.map fun (i, inst) =>
    match inst with
    | .accept => s!"inst {i} M"
    | .cls _ next => s!"inst {i} C {next}"
    | .split a b => s!"inst {i} S {a} {b}"
  let ps := probes (treeRanges r)
  let clsLines := (List.range insts.length).zip insts |>.filterMap fun (i, inst) =>
    match inst with
    | .cls rs _ =>
        some s!"cls {i} {String.join (ps.map fun p => bit (Regex.inRanges rs (Char.ofNat p)))}"
    | _ => none
  let textLines := texts.flatMap fun t =>
    [s!"text {numbers (t.toList.map Char.toNat)}"] ++ stateLines n t.toList ++
      [s!"final {bit (n.matches t)}", s!"deriv {bit (Regex.matchesString r t)}"] ++
      (match pattern with
        | some p => [s!"pfinal {bit (Regex.matchesPattern p t)}"]
        | none => [])
  [header] ++ instLines ++ [s!"probes {numbers ps}"] ++ clsLines ++ textLines

/-- 一つの組の行。`header` は処理系の書き出しの `case` の行で、そのまま写す。 -/
def caseLines (header : String) (texts : List String) : Except String (List String) := do
  match header.splitOn " " with
  | "case" :: _ :: "pattern" :: [cps] =>
      let some xs := parseNumbers cps | throw s!"bad pattern: {header}"
      let p := ofScalars xs
      match Regex.parse p with
      | some r => pure ([header, s!"parse ok {printTree r}"] ++ compiledLines r (some p) texts)
      | none =>
          pure ([header, "parse fail"] ++ texts.flatMap fun t =>
            [s!"text {numbers (t.toList.map Char.toNat)}",
              s!"pfinal {bit (Regex.matchesPattern p t)}"])
  | "case" :: _ :: "tree" :: tokens =>
      match readTree tokens with
      | some (r, []) =>
          -- 読んだ木を印字し直し、元の字句の列と同じときだけ模型に渡す。ヘッダーはそのまま写すので、
          -- 読み違い（例えば一部品の連結を部品に変える）をヘッダーの一致では見つけられないためである。
          if printTree r != " ".intercalate tokens then
            throw s!"tree round-trip mismatch: {header}"
          else
            pure ([header] ++ compiledLines r none texts)
      | _ => throw s!"bad tree: {header}"
  | _ => throw s!"bad case: {header}"

end RegexNfaDump

open RegexNfaDump in
def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | IO.eprintln "usage: RegexNfaDump.lean <processor dump> <output>"; return 2
  let lines ← IO.FS.lines input
  let h ← IO.FS.Handle.mk output .write
  let mut header : Option String := none
  let mut texts : Array String := #[]
  let mut cases := 0
  let flush (header : Option String) (texts : Array String) : IO Unit := do
    match header with
    | none => pure ()
    | some hd =>
        match caseLines hd texts.toList with
        | .ok ls => for l in ls do h.putStrLn l
        | .error e => throw (IO.userError e)
  for line in lines do
    if line.startsWith "case " then
      flush header texts
      header := some line
      texts := #[]
      cases := cases + 1
    else if line.startsWith "text " then
      let some xs := parseNumbers (String.ofList (line.toList.drop 5))
        | throw (IO.userError s!"bad text: {line}")
      texts := texts.push (ofScalars xs)
  flush header texts
  h.flush
  IO.println s!"regex nfa dump cases={cases}"
  return 0
