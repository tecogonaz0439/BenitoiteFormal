import Benitoite.Release.Refinement.RegexNfa

namespace Benitoite.Release.Refinement.RegexNfaExamples

open Benitoite.Release.Refinement

private def pat (s : String) : Regex := (Regex.parse s).getD .empty

/-- NFA の一致。 -/
private def nfa (p t : String) : Bool := (Nfa.compile (pat p)).matches t

/-- NFA の一致と導関数の一致が同じか。 -/
private def agree (p t : String) : Bool := nfa p t == Regex.matchesString (pat p) t

private def repeated (s : String) (n : Nat) : String :=
  String.join (List.replicate n s)

private def d7ff : String := String.singleton (Char.ofNat 0xD7FF)
private def e000 : String := String.singleton (Char.ofNat 0xE000)
private def maxChar : String := String.singleton (Char.ofNat 0x10FFFF)
private def nul : String := String.singleton (Char.ofNat 0)

/-! ### 命令の組み立て

処理系と同じ順の命令の配列。番号 0 は受理の命令である。 -/

-- `a*`: 分岐を先に置き、本体の後で一つ目の行き先を書き換える。
#guard (Nfa.compile (pat "a*")).insts.toList ==
  [.accept, .split 2 0, .cls [(97, 97)] 1]
#guard (Nfa.compile (pat "a*")).start == 1
-- `ab`: 連結は最後の部品から作り、命令を足さない。
#guard (Nfa.compile (pat "ab")).insts.toList ==
  [.accept, .cls [(98, 98)] 0, .cls [(97, 97)] 1]
-- `a|b|c`: 部品を前から作り、最後の二つの分岐から足す。
#guard (Nfa.compile (pat "a|b|c")).insts.toList ==
  [.accept, .cls [(97, 97)] 0, .cls [(98, 98)] 0, .cls [(99, 99)] 0, .split 2 3, .split 1 4]
-- `a{2,}`: `a` の 1 回の写しの後に `a+`。
#guard (Nfa.compile (pat "a{2,}")).insts.toList ==
  [.accept, .split 2 0, .cls [(97, 97)] 1, .cls [(97, 97)] 2]
#guard (Nfa.compile (pat "a{2,}")).start == 3
-- `a{1,3}`: `a` の 1 回の後に `a?` の 2 回。`a?` の抜け道は全体の出口 0 へつなぐ。
#guard (Nfa.compile (pat "a{1,3}")).insts.toList ==
  [.accept, .cls [(97, 97)] 0, .split 1 0, .cls [(97, 97)] 2, .split 3 0, .cls [(97, 97)] 4]
-- 畳み込み: `(a*)*`・`((a+)+)+`・`(((a){1,}){1,}){1,}` は三つの命令になる。
#guard (Nfa.compile (pat "(a*)*")).insts.size == 3
#guard (Nfa.compile (pat "((a+)+)+")).insts.size == 3
#guard (Nfa.compile (pat "(((a){1,}){1,}){1,}")).insts.size == 3
-- `((x{0,2}){0,3})*` は `(x{0,2})*` を経て `x*` になる。
#guard (Nfa.compile (pat "((x{0,2}){0,3})*")).insts.size == 3
-- `{0}` は命令を作らない。`a{0}` の入口は受理の命令である。
#guard (Nfa.compile (pat "a{0}")).insts.size == 1
#guard (Nfa.compile (pat "a{0}")).start == 0
-- 何も受理しない集まり `[^\u{0}-\u{10ffff}]` も一つの文字の集まりの命令になる。
#guard (Nfa.compile (pat "[^\\u{0}-\\u{10ffff}]")).insts.size == 2

/-! ### 受理と拒否

`nfa` の期待の値と、導関数の一致 `Regex.matchesString` との一致の両方を確かめる。 -/

-- 空のパターンと空の文字列
#guard nfa "" "" = true
#guard nfa "" "a" = false
#guard agree "" "" && agree "" "a"
#guard nfa "a" "" = false
#guard agree "a" ""

-- `{m,n}` の境
#guard nfa "a{2,4}" "a" = false
#guard nfa "a{2,4}" "aa" = true
#guard nfa "a{2,4}" "aaaa" = true
#guard nfa "a{2,4}" "aaaaa" = false
#guard [0, 1, 2, 3, 4, 5, 6].all (fun n => agree "a{2,4}" (repeated "a" n))
#guard nfa "a{3}" "aaa" = true
#guard nfa "a{3}" "aa" = false
#guard [0, 2, 3, 4].all (fun n => agree "a{3}" (repeated "a" n))
#guard nfa "a{0,0}" "" = true
#guard nfa "a{0}" "a" = false
#guard nfa "(a{3}){0}" "" = true
#guard agree "a{0}" "" && agree "a{0}" "a" && agree "(a{3}){0}" "aaa"

-- `{m,}` の境
#guard nfa "a{3,}" "aa" = false
#guard nfa "a{3,}" "aaa" = true
#guard nfa "a{3,}" "aaaaaaa" = true
#guard [0, 1, 2, 3, 4, 8].all (fun n => agree "a{3,}" (repeated "a" n))
#guard nfa "(ab){2,}" "abab" = true
#guard nfa "(ab){2,}" "aba" = false
#guard ["", "ab", "abab", "ababab", "aba", "abba"].all (agree "(ab){2,}")

-- 空の選択肢
#guard nfa "a|" "" = true
#guard nfa "|a" "a" = true
#guard nfa "a|" "b" = false
#guard nfa "(|)" "" = true
#guard nfa "(|)" "a" = false
#guard ["", "a", "b", "aa"].all (fun t => agree "a|" t && agree "|a" t && agree "(|)" t)

-- 空遷移の閉路
#guard nfa "(a*)*" "" = true
#guard nfa "(a*)*" "aaaa" = true
#guard nfa "(a*)*" "ab" = false
#guard nfa "(|)*" "" = true
#guard nfa "(|)+" "" = true
#guard nfa "(|)*" "a" = false
#guard nfa "(a?|b?)*" "abba" = true
#guard nfa "(a?|b?)*" "abc" = false
#guard nfa "(a|)+" "aaa" = true
#guard ["", "a", "aa", "b", "ab", "ba"].all
  (fun t => agree "(a*)*" t && agree "(|)*" t && agree "(|)+" t && agree "(a?|b?)*" t &&
    agree "(a|)+" t && agree "(a*)+" t && agree "(a+)*" t && agree "(a?)+" t)

-- 入れ子の量指定子
#guard nfa "(a{2,3}){2}" "aaaaa" = true
#guard nfa "(a{2,3}){2}" "aaa" = false
#guard nfa "(a{2,3}){2}" "aaaaaaa" = false
#guard [0, 1, 2, 3, 4, 5, 6, 7].all (fun n => agree "(a{2,3}){2}" (repeated "a" n))
#guard nfa "(a?){2,4}" "" = true
#guard nfa "(a?){2,4}" "aaaa" = true
#guard nfa "(a?){2,4}" "aaaaa" = false
#guard [0, 1, 4, 5].all (fun n => agree "(a?){2,4}" (repeated "a" n))
#guard nfa "(|a){0,5}" "aaaaa" = true
#guard nfa "(|a){0,5}" "aaaaaa" = false
#guard [0, 5, 6].all (fun n => agree "(|a){0,5}" (repeated "a" n))
#guard nfa "((x{0,2}){0,3})*" "xxxxxxxxx" = true
#guard nfa "(a+){2,3}" "a" = false
#guard nfa "(a+){2,3}" "aaaaaaa" = true
#guard [0, 1, 2, 7].all (fun n => agree "(a+){2,3}" (repeated "a" n))
#guard nfa "(a{0,2})+" "aaaaa" = true
#guard nfa "(a{0,2}){1,2}" "aaaaa" = false
#guard [0, 3, 4, 5].all (fun n => agree "(a{0,2}){1,2}" (repeated "a" n) && agree "(a{0,2})+" (repeated "a" n))
#guard nfa "((a){1}){1}" "a" = true
#guard nfa "(((a)*){1,}){0,1}" "aaa" = true
#guard [0, 1, 3].all (fun n => agree "(((a)*){1,}){0,1}" (repeated "a" n))

-- 文字の集まりの端
#guard nfa "[a-c]" "a" = true
#guard nfa "[a-c]" "c" = true
#guard nfa "[a-c]" "d" = false
#guard nfa "[^a]" "a" = false
#guard nfa "[^a]" "b" = true
#guard nfa "." "\n" = false
#guard nfa "." "a" = true
#guard nfa "[\\u{d7ff}]" d7ff = true
#guard nfa "[\\u{e000}]" e000 = true
#guard nfa "[\\u{d7ff}-\\u{e000}]" e000 = true
#guard nfa "[^\\u{0}-\\u{d7ff}\\u{e000}-\\u{10ffff}]*" "" = true
#guard nfa "[^\\u{0}-\\u{d7ff}\\u{e000}-\\u{10ffff}]*" "a" = false
#guard nfa "." maxChar = true
#guard nfa "[^a]" nul = true
#guard ["a", "c", "d", "\n", "\r", d7ff, e000, maxChar, nul].all (fun t =>
  agree "[a-c]" t && agree "[^a]" t && agree "." t && agree "[\\u{d7ff}-\\u{e000}]" t &&
    agree "[^\\u{0}-\\u{d7ff}\\u{e000}-\\u{10ffff}]*" t)

-- 篩の型の例のパターン
#guard nfa "[0-9a-f]{64}" (repeated "0a" 32) = true
#guard nfa "[0-9a-f]{64}" (repeated "0a" 31) = false
#guard nfa "[0-9a-f]{64}" (repeated "0a" 31 ++ "0g") = false
#guard agree "[0-9a-f]{64}" (repeated "0a" 32) && agree "[0-9a-f]{64}" (repeated "0a" 31 ++ "0g")

/-! ### 解析器を通らない構文木

逆さの区間、`n < m` の繰り返し、部品の無い連結と選択の繰り返しも、導関数の一致と同じになる。 -/

private def treeAgree (r : Regex) (t : String) : Bool :=
  (Nfa.compile r).matches t == Regex.matchesString r t

private def litA : Regex := .charClass [(97, 97)]

private def publicTrees : List Regex :=
  [.concat [], .alt [], .repeat litA 3 (some 1), .repeat (.concat []) 0 none,
    .repeat (.alt []) 0 none, .repeat (.concat []) 1000 (some 1000), .charClass [(98, 97)],
    .charClass [(97, 97), (300, 200), (0x100, 0x120)], .repeat (.alt []) 2 none,
    .concat [litA], .alt [litA], .repeat (.concat [.repeat litA 0 none]) 0 none]

private def publicTexts : List String :=
  ["", "a", "aa", "b", String.singleton (Char.ofNat 0x110), String.singleton (Char.ofNat 0x150)]

#guard publicTrees.all (fun r => publicTexts.all (treeAgree r))
#guard (Nfa.compile (.repeat litA 3 (some 1))).matches "aaa" = false
#guard (Nfa.compile (.concat [])).matches "" = true
#guard (Nfa.compile (.alt [])).matches "" = false
#guard (Nfa.compile (.repeat (.alt []) 0 none)).matches "" = true
#guard (Nfa.compile (.charClass [(97, 97), (300, 200), (0x100, 0x120)])).matches
  (String.singleton (Char.ofNat 0x110)) = true

end Benitoite.Release.Refinement.RegexNfaExamples
