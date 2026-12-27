import Benitoite.Release.Refinement.StandardNumericRemainingResponse
import Benitoite.Release.Refinement.StandardStringTables
import Benitoite.Release.Refinement.Surface.Syntax

/-!
# 定数の文字列式の値の評価

文字列の定数式を、表層の式の形だけから評価する。リテラル・括弧・定数の本体
（`constE`）・文字列の連結・文字列の補間・整数の三演算と単項の負を扱い、
14 の基本型の書式なしの補間と String の書式を値に変える。値の計算の上限は処理系の
定数の評価に合わせる（文字列一つ 2^30 byte、評価で作る文字列の合計 64 MiB）。
-/
namespace Benitoite.Release.Refinement.Surface.PatternValues

open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.StandardStringTables
open Benitoite.Release.Refinement.StandardNumericRemainingResponse

/-- 文字列全体の表示幅。標準の `String.displayWidth` の定義と同じ表と境界を使う。 -/
private def widthBoundary (c : Char) : Bool :=
  c.toNat ≤ 31 || (127 ≤ c.toNat && c.toNat ≤ 159) || c.toNat = 8232 || c.toNat = 8233

/-- 文字列全体の表示幅。標準の `displayWidth` と同じ規則である。 -/
def patternDisplayWidth (cjk : Bool) (s : String) : Nat :=
  (s.toList.foldr (fun c (st : Int × Nat) =>
    if widthBoundary c then (st.1, 0) else
      let next := transition cjk st.2 c
      (st.1 + next.1, next.2)) (0, 0)).1.toNat

/-- 一つの文字列の値の byte 数の上限（処理系の `MAX_STRING_BYTES`）。 -/
def maxStringBytes : Nat := 1073741824

/-- 定数式の評価で作る文字列の byte 数の合計の上限（処理系の定数の評価の予算に合わせる）。 -/
def maxStringBudget : Nat := 67108864

/-- 式をたどる段数の上限。有限の表層の式に余裕を与える。 -/
def defaultFuel : Nat := 1000000

/-- 定数式の値。書式なしの補間に使う基本型の値だけを持つ。 -/
inductive ConstantValue where
  | string (s : String)
  | integer (n : Int)
  | integer8 (n : Int)
  | integer16 (n : Int)
  | integer32 (n : Int)
  | byte (n : Int)
  | unsignedInteger16 (n : Int)
  | unsignedInteger32 (n : Int)
  | unsignedInteger64 (n : Int)
  | boolean (b : Bool)
  | character (c : Char)
  | decimal (coefficient : Int) (scale : Nat)
  | float64 (bits : UInt64)
  | float32 (bits : UInt32)
  deriving DecidableEq

/-- 書式なしの補間での値の表記。処理系の `value_text` の対応する型と同じ規則である。 -/
def ConstantValue.render : ConstantValue → String
  | .string s => s
  | .integer n | .integer8 n | .integer16 n | .integer32 n | .byte n
  | .unsignedInteger16 n | .unsignedInteger32 n | .unsignedInteger64 n => toString n
  | .boolean b => if b then "true" else "false"
  | .character c => String.ofList [c]
  | .decimal coefficient scale => decimalText coefficient scale
  | .float64 bits => FloatText.text false bits.toNat
  | .float32 bits => FloatText.text true bits.toNat

/-- 残りの予算があれば文字列を作り、作った byte 数を引く。 -/
private def spend (bytes : Nat) (s : String) : StateT Nat Option String := fun budget =>
  if bytes ≤ budget then some (s, budget - bytes) else none

/-- 文字列を作る。一つの文字列の上限と、残りの予算の両方を確かめる。 -/
private def checkedString (stringLimit : Nat) (s : String) : StateT Nat Option String :=
  let size := s.utf8ByteSize
  if size ≤ stringLimit then spend size s else fun _ => none

/-- 表層の引数の列を通常の列にする。 -/
def exprsList : Exprs → List Expr
  | .nil => []
  | .cons e es => e :: exprsList es

/-- 文字列に許された書式を適用する。幅は表示幅で数え、既定の寄せは左である。
処理系の `FormatSpec.prepare` の String の場合と同じ規則である。 -/
def formatString (spec : FormatSpec) (s : String) : Option String :=
  let width := spec.width.getD 0
  if spec.alternate ∨ spec.zero ∨ spec.precision.isSome ∨ spec.sign ≠ .default then
    none
  else if spec.width.isSome ∧ (width < 1 ∨ 65535 < width) then
    none
  else if spec.align ≠ .default ∧ spec.width.isNone then
    none
  else
    match spec.kind, spec.align with
    | .default, align | .s, align =>
        let current := patternDisplayWidth false s
        if current ≥ width then some s
        else
          let padding := width - current
          let spaces := fun n => String.ofList (List.replicate n ' ')
          match align with
          | .default | .left => some (s ++ spaces padding)
          | .right => some (spaces padding ++ s)
          | .center =>
              let before := padding / 2
              some (spaces before ++ s ++ spaces (padding - before))
    | _, _ => none

/-- 補間の部分と値の列から文字列を作る。作った文字列の長さは呼び出し側が数える。 -/
private def evalInterpParts : List InterpPart → List ConstantValue → Option String
  | [], [] => some ""
  | .text text :: parts, values => do
      let rest ← evalInterpParts parts values
      pure (text ++ rest)
  | .stringExpr :: parts, .string s :: values => do
      let rest ← evalInterpParts parts values
      pure (s ++ rest)
  | .converted _ :: parts, value :: values => do
      let rest ← evalInterpParts parts values
      pure (value.render ++ rest)
  | .formatted (.base .string) spec :: parts, .string s :: values => do
      let fragment ← formatString spec s
      let rest ← evalInterpParts parts values
      pure (fragment ++ rest)
  | _, _ => none

/-- オプションの失敗を状態つきの計算の失敗にする。 -/
private def ofOption {α : Type} : Option α → StateT Nat Option α
  | some value => pure value
  | none => fun _ => none

private def minI64 : Int := -9223372036854775808
private def maxI64 : Int := 9223372036854775807

private def maxDecimalCoefficient : Int := 79228162514264337593543950335

private def literalValue (stringLimit : Nat) (l : Literal) : StateT Nat Option ConstantValue :=
  match l with
  | .string s => do
      let text ← checkedString stringLimit s
      pure (.string text)
  | .integer n => pure (.integer (Int.ofNat n.val))
  | .integer8 n => if n ≤ 127 then pure (.integer8 (Int.ofNat n)) else fun _ => none
  | .integer16 n => if n ≤ 32767 then pure (.integer16 (Int.ofNat n)) else fun _ => none
  | .integer32 n => if n ≤ 2147483647 then pure (.integer32 (Int.ofNat n)) else fun _ => none
  | .byte n => if n ≤ 255 then pure (.byte (Int.ofNat n)) else fun _ => none
  | .unsignedInteger16 n =>
      if n ≤ 65535 then pure (.unsignedInteger16 (Int.ofNat n)) else fun _ => none
  | .unsignedInteger32 n =>
      if n ≤ 4294967295 then pure (.unsignedInteger32 (Int.ofNat n)) else fun _ => none
  | .unsignedInteger64 n =>
      if n ≤ 18446744073709551615 then pure (.unsignedInteger64 (Int.ofNat n)) else fun _ => none
  | .boolean b => pure (.boolean b)
  | .character c => pure (.character c)
  | .float x => if x.isFinite then pure (.float64 x.toBits) else fun _ => none
  | .float32 bits => pure (.float32 bits)
  | .decimal coefficient scale =>
      if scale ≤ 28 ∧ -maxDecimalCoefficient ≤ coefficient ∧ coefficient ≤ maxDecimalCoefficient then
        pure (.decimal coefficient scale)
      else fun _ => none

/-- 幅ごとの整数の三演算。同じ幅の値だけを扱い、桁あふれは値を返さない。 -/
private def binaryInteger (op : BinOp) (a b : ConstantValue) : Option ConstantValue :=
  match op with
  | .add =>
      match a, b with
      | .string x, .string y => none
      | _, _ =>
          -- 呼び出し側で文字列の連結を扱う。整数は幅ごとに検査する。
          (match a, b with
          | .integer x, .integer y => let r := x + y; if minI64 ≤ r ∧ r ≤ maxI64 then some (.integer r) else none
          | .integer8 x, .integer8 y => let r := x + y; if -128 ≤ r ∧ r ≤ 127 then some (.integer8 r) else none
          | .integer16 x, .integer16 y => let r := x + y; if -32768 ≤ r ∧ r ≤ 32767 then some (.integer16 r) else none
          | .integer32 x, .integer32 y => let r := x + y; if -2147483648 ≤ r ∧ r ≤ 2147483647 then some (.integer32 r) else none
          | .unsignedInteger16 x, .unsignedInteger16 y => let r := x + y; if 0 ≤ r ∧ r ≤ 65535 then some (.unsignedInteger16 r) else none
          | .unsignedInteger32 x, .unsignedInteger32 y => let r := x + y; if 0 ≤ r ∧ r ≤ 4294967295 then some (.unsignedInteger32 r) else none
          | .unsignedInteger64 x, .unsignedInteger64 y => let r := x + y; if 0 ≤ r ∧ r ≤ 18446744073709551615 then some (.unsignedInteger64 r) else none
          | _, _ => none)
  | .sub =>
      match a, b with
      | .integer x, .integer y => let r := x - y; if minI64 ≤ r ∧ r ≤ maxI64 then some (.integer r) else none
      | .integer8 x, .integer8 y => let r := x - y; if -128 ≤ r ∧ r ≤ 127 then some (.integer8 r) else none
      | .integer16 x, .integer16 y => let r := x - y; if -32768 ≤ r ∧ r ≤ 32767 then some (.integer16 r) else none
      | .integer32 x, .integer32 y => let r := x - y; if -2147483648 ≤ r ∧ r ≤ 2147483647 then some (.integer32 r) else none
      | .unsignedInteger16 x, .unsignedInteger16 y => let r := x - y; if 0 ≤ r ∧ r ≤ 65535 then some (.unsignedInteger16 r) else none
      | .unsignedInteger32 x, .unsignedInteger32 y => let r := x - y; if 0 ≤ r ∧ r ≤ 4294967295 then some (.unsignedInteger32 r) else none
      | .unsignedInteger64 x, .unsignedInteger64 y => let r := x - y; if 0 ≤ r ∧ r ≤ 18446744073709551615 then some (.unsignedInteger64 r) else none
      | _, _ => none
  | .mul =>
      match a, b with
      | .integer x, .integer y => let r := x * y; if minI64 ≤ r ∧ r ≤ maxI64 then some (.integer r) else none
      | .integer8 x, .integer8 y => let r := x * y; if -128 ≤ r ∧ r ≤ 127 then some (.integer8 r) else none
      | .integer16 x, .integer16 y => let r := x * y; if -32768 ≤ r ∧ r ≤ 32767 then some (.integer16 r) else none
      | .integer32 x, .integer32 y => let r := x * y; if -2147483648 ≤ r ∧ r ≤ 2147483647 then some (.integer32 r) else none
      | .unsignedInteger16 x, .unsignedInteger16 y => let r := x * y; if 0 ≤ r ∧ r ≤ 65535 then some (.unsignedInteger16 r) else none
      | .unsignedInteger32 x, .unsignedInteger32 y => let r := x * y; if 0 ≤ r ∧ r ≤ 4294967295 then some (.unsignedInteger32 r) else none
      | .unsignedInteger64 x, .unsignedInteger64 y => let r := x * y; if 0 ≤ r ∧ r ≤ 18446744073709551615 then some (.unsignedInteger64 r) else none
      | _, _ => none
  | _ => none

/-- 一般の単項の負号。符号付き整数と、Float・Float32・Decimal を扱う。
整数の最小値の反転と、符号無しの整数・Byte の負号は値を返さない。 -/
private def negateValue (value : ConstantValue) : Option ConstantValue :=
  match value with
  | .integer n => let r := -n; if minI64 ≤ r ∧ r ≤ maxI64 then some (.integer r) else none
  | .integer8 n => let r := -n; if -128 ≤ r ∧ r ≤ 127 then some (.integer8 r) else none
  | .integer16 n => let r := -n; if -32768 ≤ r ∧ r ≤ 32767 then some (.integer16 r) else none
  | .integer32 n => let r := -n; if -2147483648 ≤ r ∧ r ≤ 2147483647 then some (.integer32 r) else none
  | .float64 bits => some (.float64 (bits ^^^ 0x8000000000000000))
  | .float32 bits => some (.float32 (bits ^^^ 0x80000000))
  | .decimal coefficient scale => some (.decimal (-coefficient) scale)
  | _ => none

/-- 表層の式が表す定数の値。範囲の外の形（数値の書式、比較、論理演算、Float・
Decimal の演算、if、呼出しなど）は `none` を返す。定数の幅ごとの桁あふれも値を返さない。 -/
private def evalConstantM (fuel stringLimit : Nat) (e : Expr) : StateT Nat Option ConstantValue :=
  match fuel with
  | 0 => fun _ => none
  | fuel + 1 =>
      match e with
      | .paren inner => evalConstantM fuel stringLimit inner
      | .constE _ body => evalConstantM fuel stringLimit body
      | .literal l => literalValue stringLimit l
      | .negInt n =>
          if n.val ≤ 9223372036854775808 then pure (.integer (-Int.ofNat n.val)) else fun _ => none
      | .negInteger8 n =>
          if n ≤ 128 then pure (.integer8 (-Int.ofNat n)) else fun _ => none
      | .negInteger16 n =>
          if n ≤ 32768 then pure (.integer16 (-Int.ofNat n)) else fun _ => none
      | .negInteger32 n =>
          if n ≤ 2147483648 then pure (.integer32 (-Int.ofNat n)) else fun _ => none
      | .negFloat x =>
          if (-x).isFinite then pure (.float64 (-x).toBits) else fun _ => none
      | .negDecimal coefficient scale =>
          if scale ≤ 28 ∧ 0 ≤ coefficient ∧ coefficient ≤ maxDecimalCoefficient then
            pure (.decimal (-coefficient) scale)
          else fun _ => none
      | .negFloat32 bits => pure (.float32 (bits ^^^ 0x80000000))
      | .binary op _ lhs rhs => do
          let left ← evalConstantM fuel stringLimit lhs
          let right ← evalConstantM fuel stringLimit rhs
          match op with
          | .add =>
              match left, right with
              | .string a, .string b => do
                  let text ← checkedString stringLimit (a ++ b)
                  pure (.string text)
              | _, _ => ofOption (binaryInteger .add left right)
          | .sub => ofOption (binaryInteger .sub left right)
          | .mul => ofOption (binaryInteger .mul left right)
          | _ => fun _ => none
      | .neg _ inner => do
          let value ← evalConstantM fuel stringLimit inner
          ofOption (negateValue value)
      | .interpolation parts es _ => do
          let values ← (exprsList es).mapM (fun e => evalConstantM fuel stringLimit e)
          let text ← ofOption (evalInterpParts parts values)
          let checked ← checkedString stringLimit text
          pure (.string checked)
      | _ => fun _ => none

/-- 定数の文字列式の値。値の計算の上限は処理系の定数の評価に合わせる。 -/
def evalConstant (fuel stringLimit byteBudget : Nat) (e : Expr) : Option ConstantValue :=
  match StateT.run (evalConstantM fuel stringLimit e) byteBudget with
  | some (value, _) => some value
  | none => none

/-- 値と同じ値を返す表層の式。リテラルは正の値に、負の整数・小数・浮動小数は
直接の負号の形にする。範囲の外の値は `none` を返す。 -/
def valueExpr : ConstantValue → Option Expr
  | .string s => some (.literal (.string s))
  | .integer n =>
      if h : 0 ≤ n ∧ n ≤ 9223372036854775807 then
        some (.literal (.integer ⟨n.toNat, by
          have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg h.1
          omega⟩))
      else if h : -9223372036854775808 ≤ n ∧ n < 0 then
        some (.negInt ⟨(-n).toNat, by
          have hn : ((-n).toNat : Int) = -n := Int.toNat_of_nonneg (by omega)
          omega⟩)
      else none
  | .integer8 n =>
      if h : 0 ≤ n ∧ n ≤ 127 then some (.literal (.integer8 n.toNat))
      else if h : -128 ≤ n ∧ n < 0 then some (.negInteger8 (-n).toNat)
      else none
  | .integer16 n =>
      if h : 0 ≤ n ∧ n ≤ 32767 then some (.literal (.integer16 n.toNat))
      else if h : -32768 ≤ n ∧ n < 0 then some (.negInteger16 (-n).toNat)
      else none
  | .integer32 n =>
      if h : 0 ≤ n ∧ n ≤ 2147483647 then some (.literal (.integer32 n.toNat))
      else if h : -2147483648 ≤ n ∧ n < 0 then some (.negInteger32 (-n).toNat)
      else none
  | .byte n =>
      if h : 0 ≤ n ∧ n ≤ 255 then some (.literal (.byte n.toNat)) else none
  | .unsignedInteger16 n =>
      if h : 0 ≤ n ∧ n ≤ 65535 then some (.literal (.unsignedInteger16 n.toNat)) else none
  | .unsignedInteger32 n =>
      if h : 0 ≤ n ∧ n ≤ 4294967295 then some (.literal (.unsignedInteger32 n.toNat)) else none
  | .unsignedInteger64 n =>
      if h : 0 ≤ n ∧ n ≤ 18446744073709551615 then
        some (.literal (.unsignedInteger64 n.toNat)) else none
  | .boolean b => some (.literal (.boolean b))
  | .character c => some (.literal (.character c))
  | .decimal coefficient scale =>
      if h : scale ≤ 28 ∧ 0 ≤ coefficient ∧ coefficient ≤ 79228162514264337593543950335 then
        some (.literal (.decimal coefficient scale))
      else if h : scale ≤ 28 ∧ -79228162514264337593543950335 ≤ coefficient ∧ coefficient < 0 then
        some (.negDecimal (-coefficient) scale)
      else none
  | .float64 bits =>
      if bits < (0x8000000000000000 : UInt64) then
        let value := Float.ofBits bits
        if value.isFinite then some (.literal (.float value)) else none
      else
        let value := Float.ofBits (bits ^^^ (0x8000000000000000 : UInt64))
        if value.isFinite then some (.negFloat value) else none
  | .float32 bits =>
      if bits < (0x80000000 : UInt32) then
        some (.literal (.float32 bits))
      else
        some (.negFloat32 (bits ^^^ (0x80000000 : UInt32)))

/-- 定数の文字列式の値。値の計算の上限は処理系の定数の評価に合わせる。 -/
def constantString? (e : Expr) : Option String :=
  match evalConstant defaultFuel maxStringBytes maxStringBudget e with
  | some (.string s) => some s
  | _ => none

/-- 文字列の値を持つ定数の式の形: 文字列のリテラル、それを括弧で包んだ式、計算する式（定数の参照・二項の演算・負号・
文字列の補間）のどれかである。 -/
inductive StringConstantShape (s : String) : Expr → Prop where
  | literal : StringConstantShape s (.literal (.string s))
  | paren {e : Expr} : StringConstantShape s e → StringConstantShape s (.paren e)
  | constE (ty : Ty) (body : Expr) : StringConstantShape s (.constE ty body)
  | binary (op : BinOp) (ty : Ty) (l r : Expr) : StringConstantShape s (.binary op ty l r)
  | neg (ty : Ty) (inner : Expr) : StringConstantShape s (.neg ty inner)
  | interpolation (parts : List InterpPart) (es fs : Exprs) : StringConstantShape s (.interpolation parts es fs)

/-- 文字列の値を返す定数の評価の式は、`StringConstantShape` の形である。 -/
theorem evalConstant_string_shape : ∀ (fuel stringLimit byteBudget : Nat) (e : Expr) (s : String),
    evalConstant fuel stringLimit byteBudget e = some (.string s) → StringConstantShape s e
  | 0, _, _, _, _, h => by simp [evalConstant, evalConstantM, StateT.run] at h
  | fuel + 1, lim, bud, e, s, h => by
    cases e with
    | paren inner =>
      refine .paren (evalConstant_string_shape fuel lim bud inner s ?_)
      simpa [evalConstant, evalConstantM] using h
    | literal l =>
      simp only [evalConstant, evalConstantM, StateT.run] at h
      split at h
      · rename_i value b' heq
        simp only [Option.some.injEq] at h
        subst h
        cases l <;> simp only [literalValue, checkedString, StateT.pure, pure, bind, StateT.bind] at heq
        all_goals (repeat' split at heq) <;> (try simp_all [StateT.pure, pure])
        all_goals (simp only [spend] at heq; (repeat' split at heq) <;> simp_all)
        all_goals exact .literal
      · cases h
    | constE ty body => exact .constE ty body
    | binary op ty l r => exact .binary op ty l r
    | neg ty inner => exact .neg ty inner
    | interpolation parts es fs => exact .interpolation parts es fs
    | _ =>
      simp only [evalConstant, evalConstantM, StateT.run] at h
      first
        | cases h
        | (split at h
           · rename_i value b' heq
             simp only [Option.some.injEq] at h
             subst h
             (repeat' split at heq) <;> simp_all [StateT.pure, pure]
           · cases h)

/-- 文字列の定数のパターンの式は、`StringConstantShape` の形である。 -/
theorem constantString?_shape {e : Expr} {s : String} (h : constantString? e = some s) : StringConstantShape s e := by
  unfold constantString? at h
  split at h
  · rename_i s' hs
    cases h
    exact evalConstant_string_shape _ _ _ _ _ hs
  · cases h

/-- 文字列の値を持つ定数の式の、値の計算の形: 文字列のリテラル、それを括弧で包んだ式、定数の参照の本体、二つの文字列の
連結、文字列の補間のどれかである。`StringConstantShape` と違い、括弧・定数の参照・連結の子の値を持つ。 -/
inductive StringConstantEval : String → Expr → Prop where
  | literal (s : String) : StringConstantEval s (.literal (.string s))
  | paren {s : String} {e : Expr} : StringConstantEval s e → StringConstantEval s (.paren e)
  | constE {s : String} (ty : Ty) {body : Expr} : StringConstantEval s body → StringConstantEval s (.constE ty body)
  | add {sl sr : String} (ty : Ty) {l r : Expr} :
      StringConstantEval sl l → StringConstantEval sr r → StringConstantEval (sl ++ sr) (.binary .add ty l r)
  | interpolation (s : String) (parts : List InterpPart) (es fs : Exprs) :
      StringConstantEval s (.interpolation parts es fs)

private theorem binaryInteger_ne_string {op : BinOp} {a b : ConstantValue} {s : String} :
    binaryInteger op a b ≠ some (.string s) := by
  intro h
  unfold binaryInteger at h
  (repeat' split at h) <;> simp_all

private theorem negateValue_ne_string {a : ConstantValue} {s : String} : negateValue a ≠ some (.string s) := by
  intro h
  unfold negateValue at h
  (repeat' split at h) <;> simp_all

private theorem checkedString_eq {lim : Nat} {s t : String} {n n' : Nat}
    (h : checkedString lim s n = some (t, n')) : t = s := by
  unfold checkedString at h
  split at h
  · unfold spend at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1.symm
    · cases h
  · cases h

private theorem ofOption_some {α : Type} {o : Option α} {n n' : Nat} {v : α} (h : ofOption o n = some (v, n')) :
    o = some v := by
  cases o with
  | none => simp [ofOption] at h
  | some w =>
    simp only [ofOption, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- 文字列の値を返す定数の評価の式は、`StringConstantEval` の形である。 -/
theorem evalConstant_string_eval : ∀ (fuel stringLimit byteBudget : Nat) (e : Expr) (s : String),
    evalConstant fuel stringLimit byteBudget e = some (.string s) → StringConstantEval s e
  | 0, _, _, _, _, h => by simp [evalConstant, evalConstantM, StateT.run] at h
  | fuel + 1, lim, bud, e, s, h => by
    cases e with
    | paren inner =>
      refine .paren (evalConstant_string_eval fuel lim bud inner s ?_)
      simpa [evalConstant, evalConstantM] using h
    | constE ty body =>
      refine .constE ty (evalConstant_string_eval fuel lim bud body s ?_)
      simpa [evalConstant, evalConstantM] using h
    | literal l =>
      have hs := evalConstant_string_shape (fuel + 1) lim bud (.literal l) s h
      cases hs
      exact .literal s
    | interpolation parts es fs => exact .interpolation s parts es fs
    | binary op ty l r =>
      simp only [evalConstant, StateT.run] at h
      split at h
      · rename_i value b' heq
        simp only [Option.some.injEq] at h
        subst h
        cases op
        all_goals first
          | (simp only [evalConstantM] at heq
             cases heq; done)
          | skip
        all_goals simp only [evalConstantM, bind, StateT.bind] at heq
        all_goals first
          | (simp at heq; done)
          | skip
        all_goals obtain ⟨⟨lv, n1⟩, hl, heq⟩ := Option.bind_eq_some_iff.mp heq
        all_goals dsimp only at heq
        all_goals obtain ⟨⟨rv, n2⟩, hr, heq⟩ := Option.bind_eq_some_iff.mp heq
        all_goals dsimp only at heq
        all_goals first
          | exact absurd (ofOption_some heq) binaryInteger_ne_string
          | skip
        case add =>
          have hl' : evalConstant fuel lim bud l = some lv := by simp [evalConstant, StateT.run, hl]
          have hr' : evalConstant fuel lim n1 r = some rv := by simp [evalConstant, StateT.run, hr]
          cases lv <;> cases rv
          all_goals first
            | exact absurd (ofOption_some heq) binaryInteger_ne_string
            | skip
          obtain ⟨⟨t, n3⟩, ht, heq2⟩ := Option.bind_eq_some_iff.mp heq
          have ht' := checkedString_eq ht
          subst ht'
          simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq, ConstantValue.string.injEq] at heq2
          obtain ⟨rfl, -⟩ := heq2
          exact .add ty (evalConstant_string_eval fuel lim bud l _ hl')
            (evalConstant_string_eval fuel lim n1 r _ hr')
      · cases h
    | neg ty inner =>
      simp only [evalConstant, StateT.run] at h
      split at h
      · rename_i value b' heq
        simp only [Option.some.injEq] at h
        subst h
        simp only [evalConstantM, bind, StateT.bind] at heq
        obtain ⟨⟨v, n1⟩, -, heq⟩ := Option.bind_eq_some_iff.mp heq
        exact absurd (ofOption_some heq) negateValue_ne_string
      · cases h
    | _ =>
      exact match evalConstant_string_shape (fuel + 1) lim bud _ s h with | _ => by contradiction

/-- 文字列の定数のパターンの式は、`StringConstantEval` の形である。 -/
theorem constantString?_eval {e : Expr} {s : String} (h : constantString? e = some s) : StringConstantEval s e := by
  unfold constantString? at h
  split at h
  · rename_i s' hs
    cases h
    exact evalConstant_string_eval _ _ _ _ _ hs
  · cases h

end Benitoite.Release.Refinement.Surface.PatternValues
