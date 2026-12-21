import Benitoite.Release.Refinement.FieldRelationSyntax
import Benitoite.Release.Refinement.Regex
import Benitoite.Release.Refinement.Surface.PatternValuesCore

/-! # 定数の文字列の値の評価と、パターンを読む目標への値の流れの例 -/

namespace Benitoite.Release.Refinement.Surface.PatternValuesExamples

open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface.PatternValues

private def isPatternString (s : String) : Bool :=
  (Regex.parse s).isSome

private def strLit (s : String) : Expr := .literal (.string s)
private def concat (a b : Expr) : Expr := .binary .add (.base .string) a b

private def exprsOf : List Expr → Exprs
  | [] => .nil
  | e :: es => .cons e (exprsOf es)

private def interp (parts : List InterpPart) (es : List Expr) : Expr :=
  .interpolation parts (exprsOf es) .nil

private def intLit (n : Nat) (h : n ≤ 9223372036854775807) : Expr :=
  .literal (.integer ⟨n, h⟩)

private def unsignedLit (n : Nat) : Expr := .literal (.unsignedInteger64 n)

private def repeated (n : Nat) (s : String) : String :=
  String.join (List.replicate n s)

private def nested (n : Nat) : String :=
  repeated n "(" ++ "a" ++ repeated n ")"

/-! ### リテラル・定数の本体・連結・文字列の補間と、基本型の補間 -/

#guard (constantString? (strLit "") == some "")
#guard (constantString? (strLit "😀a\n\t\"\\$") == some "😀a\n\t\"\\$")
#guard (constantString? (concat (strLit "[0-9]") (strLit "+")) == some "[0-9]+")
#guard (constantString? (.constE (.base .string) (strLit "abc")) == some "abc")
#guard (constantString?
    (.constE (.base .string) (.constE (.base .string) (strLit "[0-9]+"))) == some "[0-9]+")
#guard (constantString?
    (interp [.text "v", .stringExpr] [.constE (.base .string) (strLit "[0-9]+")]) ==
    some "v[0-9]+")
#guard (constantString?
    (interp [.text "[0-9]{", .converted (.base .integer), .text "}"] [intLit 4 (by decide)]) ==
    some "[0-9]{4}")
#guard (constantString?
    (interp [.converted (.base .integer), .text "-", .converted (.base .integer8)]
      [intLit 12 (by decide), .negInteger8 4]) == some "12--4")
#guard (constantString?
    (interp [.converted (.base .unsignedInteger64)]
      [unsignedLit 18446744073709551615]) == some "18446744073709551615")
#guard (constantString?
    (interp [.converted (.base .boolean), .text "-", .converted (.base .character)]
      [.literal (.boolean true), .literal (.character 'あ')]) == some "true-あ")
#guard (constantString?
    (interp [.converted (.base .character)] [.literal (.character '😀')]) == some "😀")
#guard (constantString?
    (interp [.formatted (.base .string) { kind := .default, align := .center, width := some 6 }]
      [strLit "abc"]) == some " abc  ")
#guard (constantString?
    (interp [.formatted (.base .string) { kind := .s, align := .right, width := some 5 }]
      [strLit "ab"]) == some "   ab")
#guard (constantString?
    (interp [.formatted (.base .string) { kind := .default, width := some 4 }]
      [strLit "é"]) == some "é   ")
#guard ((evalConstant 100 100 100
    (interp [.formatted (.base .string) { kind := .s, precision := some 1 }] [strLit "abc"])).isNone)
#guard (constantString?
    (interp [.converted (.base .decimal)] [.literal (.decimal 150 2)]) == some "1.50")
#guard (constantString?
    (interp [.converted (.base .decimal)] [.negDecimal 150 2]) == some "-1.50")
#guard (constantString?
    (interp [.converted (.base .float)] [.literal (.float (1.5 : Float))]) == some "1.5")
#guard (constantString?
    (interp [.converted (.base .float)] [.negFloat (1.5 : Float)]) == some "-1.5")
#guard (constantString?
    (interp [.converted (.base .float32)] [.literal (.float32 1069547520)]) == some "1.5")
#guard (constantString?
    (interp [.converted (.base .float32)] [.negFloat32 1069547520]) == some "-1.5")
#guard (constantString?
    (interp [.converted (.base .float)]
      [.neg (.base .float) (.literal (.float (1.5 : Float)))]) == some "-1.5")
#guard (constantString?
    (interp [.converted (.base .float32)]
      [.neg (.base .float32) (.literal (.float32 1069547520))]) == some "-1.5")
#guard (constantString?
    (interp [.converted (.base .decimal)]
      [.neg (.base .decimal) (.literal (.decimal 15 1))]) == some "-1.5")
#guard (constantString?
    (interp [.converted (.base .float)]
      [.neg (.base .float) (.literal (.float (0.0 : Float)))]) == some "-0.0")
#guard (constantString?
    (interp [.converted (.base .float32)]
      [.neg (.base .float32) (.literal (.float32 0))]) == some "-0.0")
#guard (constantString?
    (interp [.converted (.base .decimal)]
      [.neg (.base .decimal) (.literal (.decimal 0 1))]) == some "0.0")
#guard (constantString?
    (interp [.converted (.base .integer8)]
      [.binary .add (.base .integer8) (.literal (.integer8 12)) (.negInteger8 4)]) == some "8")
#guard (constantString?
    (interp [.converted (.base .integer8)]
      [.binary .add (.base .integer8) (.literal (.integer8 127)) (.literal (.integer8 1))])).isNone
#guard (constantString? (.literal (.integer8 128))).isNone
#guard (constantString?
    (interp [.converted (.base .byte)]
      [.binary .add (.base .byte) (.literal (.byte 1)) (.literal (.byte 2))])).isNone
#guard (constantString?
    (interp [.converted (.base .unsignedInteger16)]
      [.neg (.base .unsignedInteger16) (.literal (.unsignedInteger16 1))])).isNone
#guard (constantString?
    (interp [.formatted (.base .integer) { kind := .default, width := some 5 }]
      [intLit 1 (by decide)])).isNone

/-! ### 値の表の式が同じ値を返すこと -/

private def valueRoundTrip (v : ConstantValue) : Bool :=
  decide (evalConstant 100 100 100 ((valueExpr v).getD .unit) = some v)

#guard valueRoundTrip (.string "abc")
#guard valueRoundTrip (.integer 7)
#guard valueRoundTrip (.integer (-7))
#guard valueRoundTrip (.integer8 127)
#guard valueRoundTrip (.integer8 (-128))
#guard valueRoundTrip (.integer16 (-32768))
#guard valueRoundTrip (.integer32 2147483647)
#guard valueRoundTrip (.byte 255)
#guard valueRoundTrip (.unsignedInteger16 65535)
#guard valueRoundTrip (.unsignedInteger32 4294967295)
#guard valueRoundTrip (.unsignedInteger64 18446744073709551615)
#guard valueRoundTrip (.boolean true)
#guard valueRoundTrip (.character 'あ')
#guard valueRoundTrip (.decimal 150 2)
#guard valueRoundTrip (.decimal (-150) 2)
#guard valueRoundTrip (.decimal 0 1)
#guard valueRoundTrip (.float64 (1.5 : Float).toBits)
#guard valueRoundTrip (.float64 ((1.5 : Float).toBits ^^^ (0x8000000000000000 : UInt64)))
#guard valueRoundTrip (.float64 (0 : Float).toBits)
#guard valueRoundTrip (.float64 ((0 : Float).toBits ^^^ (0x8000000000000000 : UInt64)))
#guard valueRoundTrip (.float32 1069547520)
#guard valueRoundTrip (.float32 (1069547520 ^^^ 0x80000000))
#guard valueRoundTrip (.float32 0)
#guard valueRoundTrip (.float32 0x80000000)

/-! ### 値の計算の上限と、正しくないパターンの値 -/

#guard (evalConstant 100 3 100 (strLit "abcd")).isNone
#guard (evalConstant 100 4 100 (strLit "abcd")).isSome
#guard (evalConstant 100 100 6 (concat (strLit "ab") (strLit "cd"))).isNone
#guard (evalConstant 100 100 8 (concat (strLit "ab") (strLit "cd"))).isSome
#guard (constantString? (strLit "[") == some "[")
#guard (!isPatternString "[")
#guard isPatternString "[0-9]+"
#guard (constantString? (strLit (repeated 4096 "a")) == some (repeated 4096 "a"))
#guard (constantString? (strLit (repeated 4097 "a")) == some (repeated 4097 "a"))
#guard isPatternString (repeated 4096 "a")
#guard (!isPatternString (repeated 4097 "a"))
#guard isPatternString (nested 100)
#guard (!isPatternString (nested 101))

/-! ### 閉じた評価 -/

#guard ((regexMatchAtom (.string "123")
    (.string ((constantString? (concat (strLit "[0-9]") (strLit "+"))).getD ""))).evalClosed ==
    some true)
#guard ((regexMatchAtom (.string "abc")
    (.string ((constantString? (concat (strLit "[0-9]") (strLit "+"))).getD ""))).evalClosed ==
    some false)
#guard ((regexPatternAtom (.string ((constantString? (strLit "[")).getD ""))).evalClosed ==
    some false)
#guard ((regexPatternAtom (.string (nested 100))).evalClosed == some true)
#guard ((regexPatternAtom (.string (nested 101))).evalClosed == some false)
end Benitoite.Release.Refinement.Surface.PatternValuesExamples
