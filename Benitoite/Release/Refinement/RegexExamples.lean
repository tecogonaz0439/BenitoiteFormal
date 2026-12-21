import Benitoite.Release.Refinement.Regex

namespace Benitoite.Release.Refinement.RegexExamples

open Benitoite.Release.Refinement

private def pat (s : String) : Regex := (Regex.parse s).getD .empty

private def repeated (s : String) (n : Nat) : String :=
  String.join (List.replicate n s)

private def nul : Char := Char.ofNat 0
private def d7ff : Char := Char.ofNat 0xD7FF
private def e000 : Char := Char.ofNat 0xE000
private def emoji : Char := Char.ofNat 0x1F600
private def maxChar : Char := Char.ofNat 0x10FFFF

private def reachableStates (start : RegexState) (fuel : Nat) : List RegexState :=
  let rec loop : Nat → List RegexState → List RegexState → List RegexState
    | 0, _, seen => seen
    | n + 1, frontier, seen =>
      let next := frontier.flatMap (fun st =>
        (Regex.statePartition st.pos st.neg).map
          (fun iv => Regex.derivState (Regex.intervalChar iv) st))
      let fresh := (next.eraseDups).filter (fun st => !(seen.any (fun s => s == st)))
      if fresh.isEmpty then seen else loop n fresh (seen ++ fresh)
  loop fuel [start] [start]

private def inclusionCheck (p q : String) (fuel : Nat) : Bool :=
  let rp := pat p
  let rq := pat q
  Regex.checkWitness [rp] [rq] (reachableStates (Regex.initialState [rp] [rq]) fuel)

/-! ### 解析器の受理と拒否 -/

#guard (Regex.parse "").isSome
#guard (Regex.parse "()").isSome
#guard (Regex.parse "(a|)").isSome
#guard (Regex.parse "(|)").isSome
#guard (Regex.parse "(|a)").isSome
#guard (Regex.parse "a?").isSome
#guard (Regex.parse "a*").isSome
#guard (Regex.parse "a+").isSome
#guard (Regex.parse "a{2,3}").isSome
#guard (Regex.parse "a{0}").isSome
#guard (Regex.parse "a{0,0}").isSome
#guard (Regex.parse "a{1000}").isSome
#guard (Regex.parse "a{0,1000}").isSome
#guard (Regex.parse "a{1000,}").isSome
#guard (Regex.parse "[a-z]").isSome
#guard (Regex.parse "[^a]").isSome
#guard (Regex.parse "[a-a]").isSome
#guard (Regex.parse "[a[]").isSome
#guard (Regex.parse "[$]").isSome
#guard (Regex.parse "\\n").isSome
#guard (Regex.parse "\\t").isSome
#guard (Regex.parse "\\r").isSome
#guard (Regex.parse "\\.").isSome
#guard (Regex.parse "\\^").isSome
#guard (Regex.parse "\\$").isSome
#guard (Regex.parse "[a-z0-9\\-]+").isSome
#guard (Regex.parse "[\\u{D7FF}-\\u{E000}]").isSome
#guard (Regex.parse "\\u{000041}").isSome
#guard (Regex.parse "\\u{0}").isSome
#guard (Regex.parse (String.singleton nul)).isSome
#guard (Regex.parse "[^\\u{0}-\\u{D7FF}\\u{E000}-\\u{10FFFF}]").isSome

#guard (Regex.parse "(").isNone
#guard (Regex.parse ")").isNone
#guard (Regex.parse "[").isNone
#guard (Regex.parse "[a").isNone
#guard (Regex.parse "a)").isNone
#guard (Regex.parse "[z-a]").isNone
#guard (Regex.parse "*").isNone
#guard (Regex.parse "+").isNone
#guard (Regex.parse "?").isNone
#guard (Regex.parse "a{,3}").isNone
#guard (Regex.parse "a**").isNone
#guard (Regex.parse "a+?").isNone
#guard (Regex.parse "a{2}{3}").isNone
#guard (Regex.parse "[]").isNone
#guard (Regex.parse "[^]").isNone
#guard (Regex.parse "[a-]").isSome
#guard (Regex.parse "[-a]").isSome
#guard (Regex.parse "[^-a]").isSome
#guard (Regex.parse "[-]").isSome
#guard (Regex.parse "[a-z-]").isSome
#guard (Regex.parse "[a-z0-9-]*").isSome
#guard (Regex.parse "[--]").isSome
#guard (Regex.parse "[a&b]").isSome
#guard (Regex.parse "a&&b").isSome
#guard (Regex.parse "[a&b~c]").isSome
#guard (Regex.parse "[a&&b]").isNone
#guard (Regex.parse "[a~~b]").isNone
#guard (Regex.parse "[&&]").isNone
#guard (Regex.parse "[~~]").isNone
#guard (Regex.parse "[a&~~b]").isNone
#guard (Regex.parse "[a-c-e]").isNone
#guard (Regex.parse "[a--]").isNone
#guard (Regex.parse "[--a]").isNone
#guard (Regex.parse "[---]").isNone
#guard (Regex.parse "a{1001}").isNone
#guard (Regex.parse "a{0,1001}").isNone
#guard (Regex.parse "a{1001,}").isNone
#guard (Regex.parse "a{5,3}").isNone
#guard (Regex.parse (repeated "a" 4096)).isSome
#guard (Regex.parse (repeated "a" 4097)).isNone
#guard (Regex.parse "((a{64}){64})").isSome
#guard (Regex.parse "((a{64}){65})").isNone
#guard (Regex.parse (repeated "(" 100 ++ "a" ++ repeated ")" 100)).isSome
#guard (Regex.parse (repeated "(" 101 ++ "a" ++ repeated ")" 101)).isNone
#guard (Regex.parse "\\/").isNone
#guard (Regex.parse "^a").isNone
#guard (Regex.parse "a$").isNone
#guard (Regex.parse "\\u{}").isNone
#guard (Regex.parse "\\u{110000}").isNone
#guard (Regex.parse "\\u{D800}").isNone
#guard (Regex.parse "\\u{1234567}").isNone
#guard (Regex.parse "\\d").isNone
#guard (Regex.parse "\\w").isNone
#guard (Regex.parse "\\s").isNone
#guard (Regex.parse "\\p{L}").isNone
#guard (Regex.parse "\\b").isNone
#guard (Regex.parse "\\1").isNone
#guard (Regex.parse "(?i)a").isNone
#guard (Regex.parse "(?=a)").isNone
#guard (Regex.parse "{").isNone
#guard (Regex.parse "}").isNone
#guard (Regex.parse "]").isNone
#guard (Regex.parse "/").isSome
#guard (Regex.parse "a{1001}").isNone
#guard (Regex.parse "a{0,1001}").isNone
#guard (Regex.parse "a{1001,}").isNone
#guard (Regex.parse "a{5,3}").isNone

#guard Regex.parse "[\\u{D7FF}-\\u{E000}]" ==
  some (.charClass [(0xD7FF, 0xD7FF), (0xE000, 0xE000)])
#guard Regex.parse "\\u{000041}" == some (.charClass [(65, 65)])
#guard Regex.parse "[^\\u{0}-\\u{D7FF}\\u{E000}-\\u{10FFFF}]" == some .empty
#guard Regex.parse "[a-a]" == some (.charClass [(97, 97)])

/-! ### 失敗の位置と理由

次の表は、処理系の `string_pattern/tests.rs` の試験と同じ並び・同じ値である。
各行は (入力, 位置, 理由の番号) の順に並べる。理由の番号は `Malformed` が 1、
`OutsideDialect` が 2、`NestedQuantifier` が 3、`RepeatLimit` が 4、`SizeLimit` が 5、
`DepthLimit` が 6 である。 -/

#guard Regex.inspect "\\" = (0, 1)
#guard Regex.inspect "\\u" = (1, 1)
#guard Regex.inspect "\\uX" = (1, 1)
#guard Regex.inspect "\\u{" = (0, 1)
#guard Regex.inspect "\\u{}" = (0, 1)
#guard Regex.inspect "\\u{12" = (0, 1)
#guard Regex.inspect "\\u{1g}" = (4, 1)
#guard Regex.inspect "\\u{1234567}" = (9, 1)
#guard Regex.inspect "\\u{D800}" = (0, 2)
#guard Regex.inspect "\\u{110000}" = (0, 2)
#guard Regex.inspect "\\d" = (1, 2)
#guard Regex.inspect "a{x}" = (2, 1)
#guard Regex.inspect "a{,3}" = (2, 1)
#guard Regex.inspect "a{1001}" = (2, 4)
#guard Regex.inspect "a{0,1001}" = (4, 4)
#guard Regex.inspect "(a{64}){65}" = (7, 5)
#guard Regex.inspect "a{1" = (1, 1)
#guard Regex.inspect "a{1,2" = (1, 1)
#guard Regex.inspect "a{5,3}" = (1, 1)
#guard Regex.inspect "a{1x}" = (3, 1)
#guard Regex.inspect "a**" = (2, 3)
#guard Regex.inspect "😀a**" = (3, 3)
#guard Regex.inspect "a+?" = (2, 3)
#guard Regex.inspect "a{2}{3}" = (4, 3)
#guard Regex.inspect "é(" = (2, 1)
#guard Regex.inspect "[a-" = (3, 1)
#guard Regex.inspect "[a^b]" = (2, 1)
#guard Regex.inspect "[a-c-e]" = (4, 1)
#guard Regex.inspect "[a&&b]" = (2, 2)
#guard Regex.inspect "[a~~b]" = (2, 2)
#guard Regex.inspect "[" = (1, 1)
#guard Regex.inspect "[]" = (1, 1)
#guard Regex.inspect "[^" = (2, 1)
#guard Regex.inspect "[^]" = (2, 1)
#guard Regex.inspect "[a" = (2, 1)
#guard Regex.inspect "[z-a]" = (2, 1)
#guard Regex.inspect (repeated "(" 101) = (100, 6)
#guard Regex.inspect ")" = (0, 1)
#guard Regex.inspect "((a{64}){64}|b)" = (14, 5)
#guard Regex.inspect "(a{64}){64}(b)" = (13, 5)
#guard Regex.inspect "(a{64}){64}|b|c" = (13, 5)
#guard Regex.inspect (repeated "a" 4097) = (4096, 5)
#guard Regex.inspect (repeated "a" 4096 ++ "\\n") = (4096, 5)
#guard Regex.inspect (repeated "a" 4096 ++ "[b]") = (4096, 5)
#guard Regex.inspect (repeated "a" 4096 ++ ".") = (4096, 5)
#guard Regex.inspect "*" = (0, 1)
#guard Regex.inspect "+" = (0, 1)
#guard Regex.inspect "?" = (0, 1)
#guard Regex.inspect "{" = (0, 1)
#guard Regex.inspect "}" = (0, 1)
#guard Regex.inspect "]" = (0, 1)
#guard Regex.inspect "^a" = (0, 2)
#guard Regex.inspect "a$" = (1, 2)
#guard Regex.inspect "(" = (1, 1)
#guard Regex.inspect "(a{64}){64}|b" = (13, 5)
#guard Regex.inspect "a{2,3}" = (0, 0)

/-! ### 一致と導関数 -/

#guard Regex.matchesString (pat "a") "a"
#guard !Regex.matchesString (pat "a") "b"
#guard Regex.matchesString (pat "") ""
#guard !Regex.matchesString (pat "") "a"
#guard Regex.matchesString (pat "(a|)") "a"
#guard Regex.matchesString (pat "(a|)") ""
#guard Regex.matchesString (pat "(|)") ""
#guard !Regex.matchesString (pat "(|)") "a"
#guard Regex.matchesString (pat "a{2,3}") "aa"
#guard Regex.matchesString (pat "a{2,3}") "aaa"
#guard !Regex.matchesString (pat "a{2,3}") "a"
#guard !Regex.matchesString (pat "a{2,3}") "aaaa"
#guard Regex.matchesString (pat "a{0}") ""
#guard Regex.matchesString (pat "a{0,1000}") ""
#guard Regex.matchesString (pat "(a?){2,3}") ""
#guard Regex.matchesString (pat "(a?){2,3}") "a"
#guard Regex.matchesString (pat "(a?){2,3}") "aa"
#guard Regex.matchesString (pat "(a?){2,3}") "aaa"
#guard !Regex.matchesString (pat "(a?){2,3}") "aaaa"
#guard !Regex.matchesString (pat "(a?){2,3}") "b"
#guard !Regex.matchesString (pat "(a?){2,3}") "ab"
#guard Regex.nullable (pat "(a?){2,3}")
#guard Regex.nullable (Regex.deriv 'a' (pat "(a?){2,3}"))
#guard Regex.nullable (Regex.deriv 'a' (Regex.deriv 'a' (pat "(a?){2,3}")))
#guard Regex.matchesString (Regex.deriv 'a' (pat "(a?){2,3}")) "aa"
#guard !Regex.matchesString (Regex.deriv 'a' (pat "(a?){2,3}")) "aaa"
#guard !Regex.matchesString (Regex.deriv 'b' (pat "(a?){2,3}")) ""

#guard Regex.deriv 'a' (pat "(ab|ac)d") = Regex.normalize (pat "(b|c)d")
#guard Regex.deriv 'a' (pat "(a|ab)c") = Regex.normalize (pat "(|b)c")
#guard Regex.deriv 'a' (pat "a*b") = Regex.normalize (pat "a*b")
#guard Regex.deriv 'a' (pat "a(b|c)") = Regex.normalize (pat "b|c")
#guard Regex.deriv 'a' (pat "a{2,3}") = Regex.normalize (pat "a{1,2}")
#guard Regex.deriv 'a' (pat "(ab|a)b") = Regex.normalize (pat "(|b)b")

#guard Regex.matchesString (pat "\\u{0}") (String.singleton nul)
#guard Regex.matchesString (pat (String.singleton nul)) (String.singleton nul)
#guard Regex.matchesString (pat ".") (String.singleton nul)
#guard !Regex.matchesString (pat ".") "\n"
#guard Regex.matchesString (pat "\\n") "\n"
#guard Regex.matchesString (pat "\n") "\n"
#guard Regex.matchesString (pat "\\u{1F600}") (String.singleton emoji)
#guard Regex.matchesString (pat ".") (String.singleton emoji)
#guard Regex.matchesString (pat "[\\u{D7FF}-\\u{E000}]") (String.singleton d7ff)
#guard Regex.matchesString (pat "[\\u{D7FF}-\\u{E000}]") (String.singleton e000)
#guard !Regex.matchesString
  (pat "[^\\u{0}-\\u{D7FF}\\u{E000}-\\u{10FFFF}]") "a"

/-! ### 長さ・文字の範囲・UTF-8 -/

#guard Regex.lengthBounds .empty == none
#guard Regex.lengthBounds .epsilon == some (0, some 0)
#guard Regex.lengthBounds (.repeat .empty 0 none) == some (0, some 0)
#guard Regex.lengthBounds (.repeat .empty 1 none) == none
#guard Regex.lengthBounds (.repeat .empty 0 (some 5)) == some (0, some 0)
#guard Regex.lengthBounds (.repeat .empty 1 (some 5)) == none
#guard Regex.lengthBounds (pat "[0-9a-f]{64}") == some (64, some 64)
#guard Regex.lengthBounds (pat "a*") == some (0, none)
#guard Regex.lengthBounds (pat "a+") == some (1, none)
#guard Regex.lengthBounds (pat "a?") == some (0, some 1)
#guard Regex.lengthBounds (pat "(a?){2,3}") == some (0, some 3)
#guard Regex.lengthBounds (pat "(a?){2,}") == some (0, none)
#guard Regex.lengthBounds (pat "(a|b){2,3}") == some (2, some 3)
#guard Regex.lengthBounds (pat ".{1,255}") == some (1, some 255)
#guard Regex.lengthBounds (pat "[^\\u{0}-\\u{D7FF}\\u{E000}-\\u{10FFFF}]") == none

#guard Regex.charsWithin (pat "[a-c]") 'a' 'c'
#guard !Regex.charsWithin (pat "[a-c]") 'b' 'c'
#guard Regex.charsWithin (pat "[a-c]+") 'a' 'c'
#guard Regex.charsWithin (pat "\\u{0}") nul nul
#guard Regex.charsWithin (pat "[\\u{D7FF}-\\u{E000}]") d7ff e000
#guard Regex.charsWithin .epsilon 'z' 'a'
#guard Regex.charsWithin .empty 'z' 'a'
#guard !Regex.charsWithin (pat "a") 'b' 'a'
#guard !Regex.charsWithin (pat "a") 'b' 'b'
#guard Regex.charsWithin (pat "a|b") 'a' 'b'
#guard Regex.charsWithin (pat ".") nul maxChar
#guard Regex.charsWithin (pat "\\u{1F600}") emoji emoji

#guard "abc".utf8ByteSize == 3
#guard (String.singleton nul).utf8ByteSize == 1
#guard (String.singleton emoji).utf8ByteSize == 4
#guard "aé😀".utf8ByteSize == 7

/-! ### 証人の検査 -/

#guard inclusionCheck "[0-9a-f]{64}" "[0-9a-f]{64}" 100
#guard inclusionCheck "[a-z0-9\\-]+" "[a-z0-9\\-]+" 50
#guard inclusionCheck "[A-Za-z_][A-Za-z0-9_]*" "[A-Za-z0-9_]+" 50
#guard inclusionCheck
  "[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}" ".{36}" 100
#guard inclusionCheck ".{1,255}" ".*" 400
#guard !inclusionCheck "[0-9a-f]+" "[0-9a-f]{64}" 200
#guard !inclusionCheck "[a-z]+" "[a-z]{1,5}" 50

private def chainWitness : List RegexState :=
  reachableStates (Regex.initialState [pat "aa"] [pat "aa"]) 20

#guard Regex.checkWitness [pat "aa"] [pat "aa"] chainWitness
#guard !Regex.checkWitness [pat "aa"] [pat "aa"] chainWitness.tail
#guard !Regex.checkWitness [pat "aa"] [pat "aa"] chainWitness.dropLast
#guard !Regex.checkWitness [pat "aa"] [pat "aa"]
  (chainWitness ++ [⟨[.epsilon], []⟩])

private def optionalWitness : List RegexState :=
  reachableStates (Regex.initialState [pat "a?"] [pat "a?"]) 20

#guard Regex.checkWitness [pat "a?"] [pat "a?"] optionalWitness
#guard Regex.checkWitness [pat "a?"] [pat "a?"]
  (optionalWitness ++ [⟨[pat "a?", pat "a?"], [pat "a?"]⟩])

private def hexBody : Regex := .charClass [(48, 57), (97, 102)]
private def hexPlus : Regex := .repeat hexBody 1 none
private def hex64 : Regex := .repeat hexBody 64 (some 64)

#guard Regex.parse "[0-9a-f]+" == some hexPlus
#guard Regex.parse "[0-9a-f]{64}" == some hex64

private theorem hexPlus_matches_a : Regex.Matches hexPlus ['a'] := by
  exact Regex.Matches.repeatMatch (k := 1) (hc := by simp [Regex.RepeatCount])
    (h := (Regex.MatchesRepeat_one_iff hexBody ['a']).mpr
      (Regex.Matches.charClass (by decide)))

private theorem hex64_not_matches_a : ¬ Regex.Matches hex64 ['a'] := by
  intro hm
  have hb : Regex.lengthBounds hex64 = some (64, some 64) := by
    simp [Regex.lengthBounds, hex64, hexBody, Regex.classHasScalar,
      Regex.rangeHasScalar, Regex.repeatLength, Regex.repeatUpperSome]
  have h := Regex.lengthBounds_sound hex64 ['a'] hm hb
  have h64 := h.1
  simp at h64

private theorem prefix_no_witness (w : List RegexState) :
    Regex.checkWitness [hexPlus] [hex64] w ≠ true := by
  intro h
  have hc : ∃ s : List Char,
      (∀ r ∈ [hexPlus], Regex.Matches r s) ∧
      (∀ r ∈ [hex64], ¬ Regex.Matches r s) := by
    refine ⟨['a'], ?_, ?_⟩
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hexPlus_matches_a
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hex64_not_matches_a
  exact Regex.checkWitness_sound h hc

end Benitoite.Release.Refinement.RegexExamples
