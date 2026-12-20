import Init

/-!
# 正規表現の構文木・解析器・意味・導関数・証人の検査

文字列の全体一致を判定する正規表現の土台である。構文木は一つの帰納型 `Regex` に置き、
`*`・`+`・`?` は有界の繰り返しの特別な場合として表す。解析器は文字列を左から右へ
明示の積み重ねで読み、入れ子の深さに応じた再帰をしない。意味は宣言的な `Matches` で定め、
一致の関数は正規化した導関数の繰り返しで計算する。文字の類の分割から作った証人の閉包を
確かめると、正負の正規表現に同時に一致する文字列が無いことが従う。
-/
namespace Benitoite.Release.Refinement

/-! ## 文字の全体と文字の集まり -/

/-- Unicode のスカラー値かどうか。サロゲートの範囲を含まない。 -/
def Regex.isScalar (n : Nat) : Bool :=
  decide (n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000))

/-- 文字の集まりの区間を、スカラー値の全体へ切り詰める。サロゲートをまたぐ区間は二つに分ける。 -/
def Regex.clipRange (lo hi : Nat) : List (Nat × Nat) :=
  let first := if lo < 0xD800 then [(lo, min hi 0xD7FF)] else []
  let second :=
    if lo ≤ 0x10FFFF ∧ 0xE000 ≤ hi then
      [(max lo 0xE000, min hi 0x10FFFF)]
    else []
  first ++ second

/-- 隣り合う区間を併合するか。`0xD7FF` と `0xE000` の間では併合しない。 -/
def Regex.mergeable (a b : Nat × Nat) : Bool :=
  b.1 ≤ a.2 + 1 && !(a.2 == 0xD7FF && b.1 == 0xE000)

/-- 昇順に並んだ区間を、重なりと隣接を併合する。 -/
def Regex.mergeRangesLoop : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc.reverse
  | r :: rs, [] => Regex.mergeRangesLoop rs [r]
  | r :: rs, cur :: acc =>
      if Regex.mergeable cur r then
        Regex.mergeRangesLoop rs ((cur.1, max cur.2 r.2) :: acc)
      else
        Regex.mergeRangesLoop rs (r :: cur :: acc)

def Regex.normalizeRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  let clipped := rs.flatMap (fun p => Regex.clipRange p.1 p.2)
  let sorted := clipped.mergeSort (fun a b => a.1 ≤ b.1 || (a.1 == b.1 && a.2 ≤ b.2))
  Regex.mergeRangesLoop sorted []

/-- スカラー値の全体から区間の列を引いた残り。区間は正準形であるとする。 -/
def Regex.subtractSegment (segLo segHi : Nat) : List (Nat × Nat) → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], cur, acc =>
      if cur ≤ segHi then acc ++ [(cur, segHi)] else acc
  | (lo, hi) :: rs, cur, acc =>
      if hi < cur then
        Regex.subtractSegment segLo segHi rs cur acc
      else if segHi < lo then
        if cur ≤ segHi then acc ++ [(cur, segHi)] else acc
      else
        let acc := if cur < lo then acc ++ [(cur, min (lo - 1) segHi)] else acc
        let next := max cur (hi + 1)
        if segHi < next then acc
        else Regex.subtractSegment segLo segHi rs next acc

def Regex.complementRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  let rs := Regex.normalizeRanges rs
  let first := Regex.subtractSegment 0 0xD7FF rs 0 []
  let second := Regex.subtractSegment 0xE000 0x10FFFF rs 0xE000 []
  Regex.normalizeRanges (first ++ second)

/-- 区間の列が表す文字の集合。 -/
def Regex.inRanges (rs : List (Nat × Nat)) (c : Char) : Bool :=
  rs.any (fun p => decide (p.1 ≤ c.toNat ∧ c.toNat ≤ p.2))

/-- スカラー値 `n` が文字の集まりにあるか。 -/
def Regex.inRangesNat (rs : List (Nat × Nat)) (n : Nat) : Bool :=
  rs.any (fun p => decide (p.1 ≤ n ∧ n ≤ p.2))

/-! ## 構文木 -/

/-- 正規表現の構文木。空の言語、空の文字列、文字の集まり、連結、選択、有界の繰り返しの
六つだけを持つ。`*`・`+`・`?` は `repeat` で表す。 -/
inductive Regex where
  | empty : Regex
  | epsilon : Regex
  | charClass (ranges : List (Nat × Nat)) : Regex
  | concat (parts : List Regex) : Regex
  | alt (parts : List Regex) : Regex
  | repeat (body : Regex) (lo : Nat) (hi : Option Nat) : Regex
  deriving Repr

mutual
  /-- 構文木の構造の等しさを判定する。再帰は構文木の大きさで減る。 -/
  def Regex.decEq (a b : Regex) : Decidable (a = b) :=
    match a, b with
    | .empty, .empty => isTrue rfl
    | .epsilon, .epsilon => isTrue rfl
    | .charClass rs, .charClass ss =>
        if h : rs = ss then isTrue (by rw [h])
        else isFalse (by intro h'; cases h'; exact h rfl)
    | .concat rs, .concat ss =>
        match Regex.listDecEq rs ss with
        | isTrue h => isTrue (by rw [h])
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | .alt rs, .alt ss =>
        match Regex.listDecEq rs ss with
        | isTrue h => isTrue (by rw [h])
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | .repeat r lo hi, .repeat r' lo' hi' =>
        match Regex.decEq r r' with
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
        | isTrue hr =>
            if hlo : lo = lo' then
              if hhi : hi = hi' then
                isTrue (by rw [hr, hlo, hhi])
              else isFalse (by intro h'; cases h'; exact hhi rfl)
            else isFalse (by intro h'; cases h'; exact hlo rfl)
    | .empty, .epsilon => isFalse (by intro h; cases h)
    | .empty, .charClass _ => isFalse (by intro h; cases h)
    | .empty, .concat _ => isFalse (by intro h; cases h)
    | .empty, .alt _ => isFalse (by intro h; cases h)
    | .empty, .repeat _ _ _ => isFalse (by intro h; cases h)
    | .epsilon, .empty => isFalse (by intro h; cases h)
    | .epsilon, .charClass _ => isFalse (by intro h; cases h)
    | .epsilon, .concat _ => isFalse (by intro h; cases h)
    | .epsilon, .alt _ => isFalse (by intro h; cases h)
    | .epsilon, .repeat _ _ _ => isFalse (by intro h; cases h)
    | .charClass _, .empty => isFalse (by intro h; cases h)
    | .charClass _, .epsilon => isFalse (by intro h; cases h)
    | .charClass _, .concat _ => isFalse (by intro h; cases h)
    | .charClass _, .alt _ => isFalse (by intro h; cases h)
    | .charClass _, .repeat _ _ _ => isFalse (by intro h; cases h)
    | .concat _, .empty => isFalse (by intro h; cases h)
    | .concat _, .epsilon => isFalse (by intro h; cases h)
    | .concat _, .charClass _ => isFalse (by intro h; cases h)
    | .concat _, .alt _ => isFalse (by intro h; cases h)
    | .concat _, .repeat _ _ _ => isFalse (by intro h; cases h)
    | .alt _, .empty => isFalse (by intro h; cases h)
    | .alt _, .epsilon => isFalse (by intro h; cases h)
    | .alt _, .charClass _ => isFalse (by intro h; cases h)
    | .alt _, .concat _ => isFalse (by intro h; cases h)
    | .alt _, .repeat _ _ _ => isFalse (by intro h; cases h)
    | .repeat _ _ _, .empty => isFalse (by intro h; cases h)
    | .repeat _ _ _, .epsilon => isFalse (by intro h; cases h)
    | .repeat _ _ _, .charClass _ => isFalse (by intro h; cases h)
    | .repeat _ _ _, .concat _ => isFalse (by intro h; cases h)
    | .repeat _ _ _, .alt _ => isFalse (by intro h; cases h)
  termination_by 2 * sizeOf a + 2 * sizeOf b + 1
  decreasing_by all_goals simp_wf <;> omega

  /-- 構文木の列の等しさを判定する。 -/
  def Regex.listDecEq (as bs : List Regex) : Decidable (as = bs) :=
    match as, bs with
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match Regex.decEq a b with
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
        | isTrue hab =>
            match Regex.listDecEq as bs with
            | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
            | isTrue h => isTrue (by rw [hab, h])
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
  termination_by 2 * sizeOf as + 2 * sizeOf bs + 1
  decreasing_by all_goals simp_wf <;> omega
end
instance : DecidableEq Regex := Regex.decEq

instance : BEq Regex := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq Regex where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq]

/-- `.` が一致する文字の集まり。改行を除くスカラー値の全体。 -/
def Regex.dotClass : Regex :=
  .charClass (Regex.normalizeRanges [(0, 9), (11, 0x10FFFF)])

def Regex.star (r : Regex) : Regex := .repeat r 0 none
def Regex.plus (r : Regex) : Regex := .repeat r 1 none
def Regex.optional (r : Regex) : Regex := .repeat r 0 (some 1)

/-- 一文字のリテラル。 -/
def Regex.literal (c : Char) : Regex := .charClass [(c.toNat, c.toNat)]

/-! ## 解析器

設計の正規表現の方言を読む。入力は Benitoite の文字列のエスケープを解いた後の文字の列である。
直に重ねた繰り返し、空の文字の集まり、空の回数、大きさの上限と括弧の入れ子の上限を超える
パターンは、下の一か所ずつの判定で断る。 -/

/-- パターンの展開した大きさの上限。 -/
private def parserSizeLimit : Nat := 4096

/-- 括弧の入れ子の段数の上限。 -/
private def parserDepthLimit : Nat := 100

private def isQuantifierStart (c : Char) : Bool :=
  match c with
  | '*' | '+' | '?' | '{' => true
  | _ => false

private def isEscapable (c : Char) : Bool :=
  match c with
  | '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '\\'
  | '^' | '$' | '-' => true
  | _ => false

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- 解析を断る理由。 -/
inductive Regex.ParseReason where
  | malformed | outsideDialect | nestedQuantifier | repeatLimit | sizeLimit | depthLimit
  deriving DecidableEq, Repr

/-- 理由の番号。処理系の `inspectPattern` と同じ並びである。 -/
def Regex.ParseReason.number : Regex.ParseReason → Nat
  | .malformed => 1 | .outsideDialect => 2 | .nestedQuantifier => 3
  | .repeatLimit => 4 | .sizeLimit => 5 | .depthLimit => 6

/-- 失敗した所から後ろに残る文字の列の長さと、理由。 -/
private structure ParseFailure where
  remaining : Nat
  reason : Regex.ParseReason

private def failAt {α : Type} (rest : List Char) (reason : Regex.ParseReason) :
    Except ParseFailure α :=
  .error ⟨rest.length, reason⟩

private def parseUnicodeDigits (slash : List Char) :
    List Char → Nat → Nat → Except ParseFailure (Nat × List Char)
  | [], _, _ => failAt slash .malformed
  | '}' :: tail, acc, count =>
      if count = 0 then failAt slash .malformed
      else if Regex.isScalar acc then .ok (acc, tail)
      else failAt slash .outsideDialect
  | c :: tail, acc, count =>
      match hexValue c with
      | none => failAt (c :: tail) .malformed
      | some d =>
          if count ≥ 6 then failAt (c :: tail) .malformed
          else parseUnicodeDigits slash tail (acc * 16 + d) (count + 1)

private def parseEscape (slash : List Char) (rest : List Char) :
    Except ParseFailure (Nat × List Char) :=
  match rest with
  | 'n' :: tail => .ok (10, tail)
  | 't' :: tail => .ok (9, tail)
  | 'r' :: tail => .ok (13, tail)
  | 'u' :: '{' :: tail => parseUnicodeDigits slash tail 0 0
  | 'u' :: _ => failAt rest .malformed
  | c :: tail =>
      if isEscapable c then .ok (c.toNat, tail)
      else failAt (c :: tail) .outsideDialect
  | [] => failAt slash .malformed

private def digitValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

private def parseNumberGo (start : List Char) :
    List Char → Option Nat → Except ParseFailure (Nat × List Char)
  | [], none => failAt start .malformed
  | [], some n => .ok (n, [])
  | c :: tail, acc =>
      match digitValue c with
      | none =>
          match acc with
          | none => failAt start .malformed
          | some n => .ok (n, c :: tail)
      | some d =>
          let n := (acc.getD 0) * 10 + d
          if n > 1000 then failAt start .repeatLimit
          else parseNumberGo start tail (some n)

/-- 数の始まりの列を渡して、回数と後ろの列を読む。数字が無ければ始まりで断り、
上限を超えたら超えた桁でなく始まりで断る。 -/
private def parseNumber (start : List Char) : Except ParseFailure (Nat × List Char) :=
  parseNumberGo start start none

/-- 繰り返しの回数から展開した大きさを求め、上限を超えれば断る。
断る位置は繰り返しの記号の列 `rest` から測る。 -/
private def repeatSize (bodySize factor : Nat) (rest : List Char) :
    Except ParseFailure Nat :=
  if factor = 0 then .ok 0
  else if bodySize > parserSizeLimit / factor then failAt rest .sizeLimit
  else .ok (bodySize * factor)

private def parseQuantifierOnce (atom : Regex) (atomSize : Nat) (rest : List Char) :
    Except ParseFailure (Regex × Nat × List Char) :=
  match rest with
  | '*' :: tail =>
      match repeatSize atomSize 1 rest with
      | .error f => .error f
      | .ok size => .ok (.repeat atom 0 none, size, tail)
  | '+' :: tail =>
      match repeatSize atomSize 1 rest with
      | .error f => .error f
      | .ok size => .ok (.repeat atom 1 none, size, tail)
  | '?' :: tail =>
      match repeatSize atomSize 1 rest with
      | .error f => .error f
      | .ok size => .ok (.repeat atom 0 (some 1), size, tail)
  | '{' :: tail =>
      match parseNumber tail with
      | .error f => .error f
      | .ok (m, rest1) =>
          match rest1 with
          | [] => failAt rest .malformed
          | '}' :: rest2 =>
              match repeatSize atomSize (max m 1) rest with
              | .error f => .error f
              | .ok size => .ok (.repeat atom m (some m), size, rest2)
          | ',' :: rest2 =>
              match rest2 with
              | '}' :: rest3 =>
                  match repeatSize atomSize (max m 1) rest with
                  | .error f => .error f
                  | .ok size => .ok (.repeat atom m none, size, rest3)
              | _ =>
                  match parseNumber rest2 with
                  | .error f => .error f
                  | .ok (n, rest3) =>
                      match rest3 with
                      | '}' :: rest4 =>
                          if n ≤ 1000 ∧ m ≤ n then
                            match repeatSize atomSize (max n 1) rest with
                            | .error f => .error f
                            | .ok size => .ok (.repeat atom m (some n), size, rest4)
                          else failAt rest .malformed
                      | _ => failAt rest .malformed
          | _ => failAt rest1 .malformed
  | _ => .ok (atom, atomSize, rest)

private def parseQuantifierSuffix (atom : Regex) (atomSize : Nat) (rest : List Char) :
    Except ParseFailure (Regex × Nat × List Char) :=
  match rest with
  | c :: _ =>
      if isQuantifierStart c then
        match parseQuantifierOnce atom atomSize rest with
        | .error f => .error f
        | .ok (r', size', rest') =>
            match rest' with
            | c' :: _ =>
                if isQuantifierStart c' then failAt rest' .nestedQuantifier
                else .ok (r', size', rest')
            | [] => .ok (r', size', [])
      else .ok (atom, atomSize, rest)
  | [] => .ok (atom, atomSize, [])

private def parseClassChar (rest : List Char) : Except ParseFailure (Nat × List Char) :=
  match rest with
  | '\\' :: tail => parseEscape rest tail
  | ']' :: _ => failAt rest .malformed
  | '^' :: _ => failAt rest .malformed
  | '-' :: ']' :: tail => .ok ('-'.toNat, ']' :: tail)
  | '-' :: _ => failAt rest .malformed
  | '&' :: '&' :: _ => failAt rest .outsideDialect
  | '~' :: '~' :: _ => failAt rest .outsideDialect
  | '[' :: tail => .ok ('['.toNat, tail)
  | c :: tail => .ok (c.toNat, tail)
  | [] => failAt rest .malformed

private def parseClassItemsGo :
    Nat → List Char → List (Nat × Nat) → Except ParseFailure (List (Nat × Nat) × List Char)
  -- 燃料は残りの文字数 + 1 で、この歩は毎回一文字以上を消費するので尽きない。
  | 0, rest, _ => failAt rest .malformed
  | _ + 1, [], _ => failAt [] .malformed
  | _ + 1, ']' :: tail, acc => .ok (acc.reverse, tail)
  | fuel + 1, rest, acc =>
      match parseClassChar rest with
      | .error f => .error f
      | .ok (lo, rest1) =>
          match rest1 with
          | '-' :: rest2 =>
              match rest2 with
              | ']' :: _ =>
                  parseClassItemsGo fuel rest1 ((lo, lo) :: acc)
              | _ =>
                  match parseClassChar rest2 with
                  | .error f => .error f
                  | .ok (hi, rest3) =>
                      if lo ≤ hi then
                        parseClassItemsGo fuel rest3 ((lo, hi) :: acc)
                      else failAt rest1 .malformed
          | _ => parseClassItemsGo fuel rest1 ((lo, lo) :: acc)

private def parseClassItems (rest : List Char) (acc : List (Nat × Nat)) :
    Except ParseFailure (List (Nat × Nat) × List Char) :=
  parseClassItemsGo (rest.length + 1) rest acc

private def parseClass (rest : List Char) : Except ParseFailure (Regex × List Char) :=
  let (negated, rest1) :=
    match rest with
    | '^' :: tail => (true, tail)
    | _ => (false, rest)
  match rest1 with
  | [] => failAt rest1 .malformed
  | ']' :: _ => failAt rest1 .malformed
  | _ =>
      let (initial, rest2) :=
        match rest1 with
        | '-' :: tail => ([(('-'.toNat), ('-'.toNat))], tail)
        | _ => ([], rest1)
      match parseClassItems rest2 initial with
      | .error f => .error f
      | .ok (rs, rest3) =>
          let canonical := Regex.normalizeRanges rs
          let final := if negated then Regex.complementRanges canonical else canonical
          if final.isEmpty then .ok (.empty, rest3)
          else .ok (.charClass final, rest3)

private structure ParseState where
  rest : List Char
  current : List Regex
  currentSize : Nat
  alts : List Regex
  altsSize : Nat
  stack : List (List Regex × Nat × List Regex × Nat)

private def finishConcat (rev : List Regex) : Regex :=
  match rev.reverse with
  | [] => .epsilon
  | [r] => r
  | rs => .concat rs

private def finishAlt (altsRev : List Regex) (currentRev : List Regex) : Regex :=
  let parts := ((finishConcat currentRev) :: altsRev).reverse
  match parts with
  | [] => .empty
  | [r] => r
  | rs => .alt rs

private def branchSize (currentSize : Nat) : Nat :=
  if currentSize = 0 then 1 else currentSize

private def appendAtom (st : ParseState) (atom : Regex) (atomSize : Nat)
    (partRest : List Char) : Except ParseFailure ParseState :=
  if atomSize > parserSizeLimit - st.currentSize then failAt partRest .sizeLimit
  else .ok { st with rest := st.rest, current := atom :: st.current, currentSize := st.currentSize + atomSize }

private def parseGo : Nat → ParseState → Except ParseFailure Regex
  -- 燃料は文字数の二倍 + 2 で、この歩は毎回一文字以上を消費するので尽きない。
  | 0, st => failAt st.rest .malformed
  | fuel + 1, st =>
      match st.rest with
      | [] =>
          if st.stack.isEmpty then
            let size := st.altsSize + branchSize st.currentSize
            if size > parserSizeLimit then failAt [] .sizeLimit
            else .ok (finishAlt st.alts st.current)
          else failAt [] .malformed
      | c :: tail =>
          match c with
          | '|' =>
              let size := st.altsSize + branchSize st.currentSize
              if size > parserSizeLimit then failAt st.rest .sizeLimit
              else
                parseGo fuel { rest := tail, current := [], currentSize := 0,
                               alts := (finishConcat st.current :: st.alts),
                               altsSize := size, stack := st.stack }
          | ')' =>
              match st.stack with
              | [] => failAt st.rest .malformed
              | (outerCurrent, outerSize, outerAlts, outerAltsSize) :: stack =>
                  let groupSize := st.altsSize + branchSize st.currentSize
                  if groupSize > parserSizeLimit then failAt st.rest .sizeLimit
                  else
                    let group := finishAlt st.alts st.current
                    match parseQuantifierSuffix group groupSize tail with
                    | .error f => .error f
                    | .ok (atom, atomSize, rest') =>
                        if atomSize > parserSizeLimit - outerSize then
                          failAt st.rest .sizeLimit
                        else
                          parseGo fuel { rest := rest',
                                         current := (atom :: outerCurrent),
                                         currentSize := outerSize + atomSize,
                                         alts := outerAlts, altsSize := outerAltsSize,
                                         stack := stack }
          | '(' =>
              if st.stack.length ≥ parserDepthLimit then failAt st.rest .depthLimit
              else
                parseGo fuel { rest := tail, current := [], currentSize := 0,
                               alts := [], altsSize := 0,
                               stack := ((st.current, st.currentSize, st.alts, st.altsSize) :: st.stack) }
          | '\\' =>
              match parseEscape st.rest tail with
              | .error f => .error f
              | .ok (n, rest1) =>
                  match parseQuantifierSuffix (.charClass [(n, n)]) 1 rest1 with
                  | .error f => .error f
                  | .ok (atom, atomSize, rest2) =>
                      let st1 := { st with rest := rest2 }
                      match appendAtom st1 atom atomSize st.rest with
                      | .error f => .error f
                      | .ok st' => parseGo fuel st'
          | '[' =>
              match parseClass tail with
              | .error f => .error f
              | .ok (atom, rest1) =>
                  match parseQuantifierSuffix atom 1 rest1 with
                  | .error f => .error f
                  | .ok (atom', atomSize, rest2) =>
                      let st1 := { st with rest := rest2 }
                      match appendAtom st1 atom' atomSize st.rest with
                      | .error f => .error f
                      | .ok st' => parseGo fuel st'
          | '.' =>
              match parseQuantifierSuffix Regex.dotClass 1 tail with
              | .error f => .error f
              | .ok (atom, atomSize, rest1) =>
                  let st1 := { st with rest := rest1 }
                  match appendAtom st1 atom atomSize st.rest with
                  | .error f => .error f
                  | .ok st' => parseGo fuel st'
          | '*' | '+' | '?' | '{' | '}' | ']' => failAt st.rest .malformed
          | '^' | '$' => failAt st.rest .outsideDialect
          | _ =>
              match parseQuantifierSuffix (.charClass [(c.toNat, c.toNat)]) 1 tail with
              | .error f => .error f
              | .ok (atom, atomSize, rest1) =>
                  let st1 := { st with rest := rest1 }
                  match appendAtom st1 atom atomSize st.rest with
                  | .error f => .error f
                  | .ok st' => parseGo fuel st'

/-- 位置は 0 から数えた文字の番号である。 -/
structure Regex.ParseError where
  position : Nat
  reason : Regex.ParseReason
  deriving DecidableEq, Repr

def Regex.parseWithError (s : String) : Except Regex.ParseError Regex :=
  let chars := s.toList
  -- 括弧の開閉で消費する一文字ごとに一段以上進むので、文字数の二倍で足りる。
  match parseGo (2 * chars.length + 2)
      { rest := chars, current := [], currentSize := 0, alts := [], altsSize := 0, stack := [] } with
  | .ok r => .ok r
  | .error f => .error ⟨chars.length - f.remaining, f.reason⟩

/-- 正規表現の文字列を読む。全域の関数であり、失敗は `none` で返す。 -/
def Regex.parse (s : String) : Option Regex := (Regex.parseWithError s).toOption

/-- 位置と理由の番号。正しいパターンは (0, 0)。 -/
def Regex.inspect (s : String) : Nat × Nat :=
  match Regex.parseWithError s with
  | .ok _ => (0, 0)
  | .error e => (e.position, e.reason.number)

/-! ## 宣言的な意味 -/

/-- 繰り返しの回数の範囲。上端が無いときは下限だけを見る。 -/
def Regex.RepeatCount (lo : Nat) (hi : Option Nat) (k : Nat) : Prop :=
  lo ≤ k ∧ match hi with | none => True | some n => k ≤ n

mutual
  /-- 正規表現が文字列に一致するという宣言的な意味。連結は分割、選択は和、繰り返しは
  回数分の分割した列の連結である。 -/
  inductive Regex.Matches : Regex → List Char → Prop where
    | epsilon : Regex.Matches .epsilon []
    | charClass {ranges : List (Nat × Nat)} {c : Char}
        (h : Regex.inRanges ranges c = true) :
        Regex.Matches (.charClass ranges) [c]
    | concat {parts : List Regex} {s : List Char}
        (h : Regex.ConcatMatches parts s) :
        Regex.Matches (.concat parts) s
    | alt {parts : List Regex} {r : Regex} {s : List Char}
        (hr : r ∈ parts) (h : Regex.Matches r s) :
        Regex.Matches (.alt parts) s
    | repeatMatch {body : Regex} {lo : Nat} {hi : Option Nat} {k : Nat} {s : List Char}
        (hc : Regex.RepeatCount lo hi k) (h : Regex.MatchesRepeat body k s) :
        Regex.Matches (.repeat body lo hi) s

  /-- 連結する部分列の言語。 -/
  inductive Regex.ConcatMatches : List Regex → List Char → Prop where
    | nil : Regex.ConcatMatches [] []
    | cons {r : Regex} {rs : List Regex} {u v : List Char}
        (hr : Regex.Matches r u) (h : Regex.ConcatMatches rs v) :
        Regex.ConcatMatches (r :: rs) (u ++ v)

  /-- 同じ正規表現のちょうど `k` 回の繰り返しの言語。 -/
  inductive Regex.MatchesRepeat : Regex → Nat → List Char → Prop where
    | zero (r : Regex) : Regex.MatchesRepeat r 0 []
    | succ {r : Regex} {k : Nat} {u v : List Char}
        (hu : Regex.Matches r u) (hv : Regex.MatchesRepeat r k v) :
        Regex.MatchesRepeat r (k + 1) (u ++ v)
end

/-! ## 宣言的な意味の基本の補題 -/

theorem Regex.ConcatMatches_nil {s : List Char}
    (h : Regex.ConcatMatches [] s) : s = [] := by
  cases h
  rfl

theorem Regex.ConcatMatches_nil_iff {s : List Char} :
    Regex.ConcatMatches [] s ↔ s = [] := by
  constructor
  · exact Regex.ConcatMatches_nil
  · intro hs
    subst hs
    exact .nil

theorem Regex.ConcatMatches_singleton_iff (r : Regex) (s : List Char) :
    Regex.ConcatMatches [r] s ↔ Regex.Matches r s := by
  constructor
  · intro h
    cases h with
    | cons hr hnil =>
      cases hnil
      simpa using hr
  · intro h
    simpa using Regex.ConcatMatches.cons h Regex.ConcatMatches.nil

theorem Regex.ConcatMatches_append_iff (xs ys : List Regex) (w : List Char) :
    Regex.ConcatMatches (xs ++ ys) w ↔
      ∃ u v, Regex.ConcatMatches xs u ∧ Regex.ConcatMatches ys v ∧ u ++ v = w := by
  induction xs generalizing w with
  | nil =>
    constructor
    · intro h
      refine ⟨[], w, .nil, h, by simp⟩
    · rintro ⟨u, v, hu, hv, rfl⟩
      have hu' := Regex.ConcatMatches_nil hu
      subst hu'
      simpa using hv
  | cons r rs ih =>
    constructor
    · intro h
      cases h with
      | cons hr hrest =>
        rcases (ih _).mp hrest with ⟨u, v, hu, hv, huv⟩
        refine ⟨_ ++ u, v, .cons hr hu, hv, ?_⟩
        rw [List.append_assoc, ← huv]
    · rintro ⟨u, v, hu, hv, rfl⟩
      cases hu with
      | cons hr hrest =>
        have h' : Regex.ConcatMatches (rs ++ ys) (_ ++ v) :=
          (ih _).mpr ⟨_, v, hrest, hv, rfl⟩
        simpa only [List.append_assoc, List.cons_append] using (Regex.ConcatMatches.cons hr h')

theorem Regex.MatchesRepeat_zero_iff (r : Regex) (s : List Char) :
    Regex.MatchesRepeat r 0 s ↔ s = [] := by
  constructor
  · intro h
    cases h
    rfl
  · intro hs
    subst hs
    exact .zero r

theorem Regex.MatchesRepeat_succ_iff (r : Regex) (k : Nat) (s : List Char) :
    Regex.MatchesRepeat r (k + 1) s ↔
      ∃ u v, Regex.Matches r u ∧ Regex.MatchesRepeat r k v ∧ u ++ v = s := by
  constructor
  · intro h
    cases h with
    | succ hu hv => exact ⟨_, _, hu, hv, rfl⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact .succ hu hv

theorem Regex.MatchesRepeat_append_iff (r : Regex) (i j : Nat) (w : List Char) :
    Regex.MatchesRepeat r (i + j) w ↔
      ∃ u v, Regex.MatchesRepeat r i u ∧ Regex.MatchesRepeat r j v ∧ u ++ v = w := by
  induction i generalizing w with
  | zero =>
    constructor
    · intro h
      have h' : Regex.MatchesRepeat r j w := by simpa only [Nat.zero_add] using h
      exact ⟨[], w, .zero r, h', by simp⟩
    · rintro ⟨u, v, hu, hv, rfl⟩
      have hu' := (Regex.MatchesRepeat_zero_iff r u).mp hu
      subst hu'
      simpa using hv
  | succ i ih =>
    have hnat : (i + 1) + j = (i + j) + 1 := by omega
    rw [hnat, Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      rcases (ih b).mp hb with ⟨u, v, hu, hv, huv⟩
      refine ⟨a ++ u, v, ?_, hv, ?_⟩
      · exact .succ ha hu
      · rw [List.append_assoc, huv]
    · rintro ⟨u, v, hu, hv, rfl⟩
      cases hu with
      | succ ha hu =>
        have h' : Regex.MatchesRepeat r (i + j) (_ ++ v) :=
          (ih _).mpr ⟨_, v, hu, hv, rfl⟩
        exact ⟨_, _, ha, h', (List.append_assoc _ _ _).symm⟩

theorem Regex.MatchesRepeat_one_iff (r : Regex) (s : List Char) :
    Regex.MatchesRepeat r 1 s ↔ Regex.Matches r s := by
  have h := Regex.MatchesRepeat_succ_iff r 0 s
  rw [h]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hv' := (Regex.MatchesRepeat_zero_iff r v).mp hv
    subst hv'
    simpa using hu
  · intro hs
    exact ⟨s, [], hs, .zero r, by simp⟩

/-! ## 構文木の大きさの目安 -/

mutual
  /-- 帰納法のための構文木の重み。子の列は要素の重みの和で数える。 -/
  def Regex.weight (r : Regex) : Nat :=
    match r with
    | .empty => 1
    | .epsilon => 1
    | .charClass _ => 1
    | .concat parts => 1 + Regex.listWeight parts
    | .alt parts => 1 + Regex.listWeight parts
    | .repeat body lo hi => 1 + Regex.weight body + lo + (match hi with | none => 0 | some n => n + 1)
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.listWeight (parts : List Regex) : Nat :=
    match parts with
    | [] => 0
    | r :: rs => Regex.weight r + 1 + Regex.listWeight rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

theorem Regex.weight_mem_le_listWeight {r : Regex} {parts : List Regex}
    (h : r ∈ parts) : Regex.weight r + 1 ≤ Regex.listWeight parts := by
  induction parts with
  | nil => cases h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [Regex.listWeight]
    · have := ih h
      simp only [Regex.listWeight]
      omega

theorem Regex.weight_lt_concat {r : Regex} {parts : List Regex} (h : r ∈ parts) :
    Regex.weight r < Regex.weight (.concat parts) := by
  have := Regex.weight_mem_le_listWeight h
  simp only [Regex.weight]
  omega

theorem Regex.weight_lt_alt {r : Regex} {parts : List Regex} (h : r ∈ parts) :
    Regex.weight r < Regex.weight (.alt parts) := by
  have := Regex.weight_mem_le_listWeight h
  simp only [Regex.weight]
  omega

theorem Regex.weight_lt_repeat (r : Regex) (lo : Nat) (hi : Option Nat) :
    Regex.weight r < Regex.weight (.repeat r lo hi) := by
  cases hi <;> simp only [Regex.weight] <;> omega

theorem Regex.weight_pos (r : Regex) : 0 < Regex.weight r := by
  cases r with
  | empty => simp [Regex.weight]
  | epsilon => simp [Regex.weight]
  | charClass _ => simp [Regex.weight]
  | concat _ => simp [Regex.weight]; omega
  | alt _ => simp [Regex.weight]; omega
  | «repeat» body lo hi => cases hi <;> simp [Regex.weight] <;> omega

/-! ## 意味の場合分けと空の文字列の受理 -/

theorem Regex.matches_epsilon_iff (s : List Char) :
    Regex.Matches .epsilon s ↔ s = [] := by
  constructor
  · intro h; cases h; rfl
  · intro hs; subst hs; exact .epsilon

theorem Regex.matches_empty_false (s : List Char) :
    ¬ Regex.Matches .empty s := by
  intro h; cases h

theorem Regex.matches_charClass_iff (ranges : List (Nat × Nat)) (s : List Char) :
    Regex.Matches (.charClass ranges) s ↔
      ∃ c : Char, s = [c] ∧ Regex.inRanges ranges c = true := by
  constructor
  · intro h; cases h with | charClass hc => exact ⟨_, rfl, hc⟩
  · rintro ⟨c, rfl, hc⟩; exact .charClass hc

theorem Regex.matches_concat_iff (parts : List Regex) (s : List Char) :
    Regex.Matches (.concat parts) s ↔ Regex.ConcatMatches parts s := by
  constructor
  · intro h; cases h with | concat hc => exact hc
  · intro h; exact .concat h

theorem Regex.matches_alt_iff (parts : List Regex) (s : List Char) :
    Regex.Matches (.alt parts) s ↔ ∃ r ∈ parts, Regex.Matches r s := by
  constructor
  · intro h; cases h with | alt hr hm => exact ⟨_, hr, hm⟩
  · rintro ⟨r, hr, hm⟩; exact .alt hr hm

theorem Regex.matches_repeat_iff (body : Regex) (lo : Nat) (hi : Option Nat)
    (s : List Char) :
    Regex.Matches (.repeat body lo hi) s ↔
      ∃ k, Regex.RepeatCount lo hi k ∧ Regex.MatchesRepeat body k s := by
  constructor
  · intro h; cases h with | repeatMatch hc hm => exact ⟨_, hc, hm⟩
  · rintro ⟨k, hc, hm⟩; exact .repeatMatch hc hm

theorem Regex.matchesRepeat_nil_iff (r : Regex) (k : Nat) :
    Regex.MatchesRepeat r k [] ↔ (k = 0 ∨ Regex.Matches r []) := by
  induction k with
  | zero =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact .zero r
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      rcases (List.append_eq_nil_iff.mp huv) with ⟨rfl, rfl⟩
      exact Or.inr hu
    · intro h
      cases h with
      | inl hk => cases hk
      | inr hm =>
        exact ⟨[], [], hm, ih.mpr (Or.inr hm), rfl⟩

theorem Regex.matchesRepeat_of_nil {r : Regex} (h : Regex.Matches r []) :
    ∀ k : Nat, Regex.MatchesRepeat r k [] := by
  intro k
  exact (Regex.matchesRepeat_nil_iff r k).mpr (Or.inr h)

mutual
  /-- 空の文字列を受理するか。 -/
  def Regex.nullable (r : Regex) : Bool :=
    match r with
    | .empty => false
    | .epsilon => true
    | .charClass _ => false
    | .concat parts => Regex.allNullable parts
    | .alt parts => Regex.anyNullable parts
    | .repeat body lo hi =>
        match hi with
        | some n => if n < lo then false else if lo = 0 then true else body.nullable
        | none => if lo = 0 then true else body.nullable
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.allNullable (parts : List Regex) : Bool :=
    match parts with
    | [] => true
    | r :: rs => Regex.nullable r && Regex.allNullable rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.anyNullable (parts : List Regex) : Bool :=
    match parts with
    | [] => false
    | r :: rs => Regex.nullable r || Regex.anyNullable rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

theorem Regex.ConcatMatches_cons_iff (r : Regex) (rs : List Regex) (s : List Char) :
    Regex.ConcatMatches (r :: rs) s ↔
      ∃ u v, Regex.Matches r u ∧ Regex.ConcatMatches rs v ∧ u ++ v = s := by
  constructor
  · intro h
    cases h with
    | cons hr hrest => exact ⟨_, _, hr, hrest, rfl⟩
  · rintro ⟨u, v, hr, hrest, rfl⟩
    exact .cons hr hrest

theorem Regex.concatMatches_nil_iff_all_nullable (parts : List Regex)
    (h : ∀ r ∈ parts, r.nullable = true ↔ r.Matches []) :
    Regex.ConcatMatches parts [] ↔ parts.all Regex.nullable = true := by
  induction parts with
  | nil =>
    simp [Regex.ConcatMatches_nil_iff]
  | cons r rs ih =>
    rw [Regex.ConcatMatches_cons_iff, List.all_cons, Bool.and_eq_true]
    constructor
    · rintro ⟨u, v, hr, hrest, huv⟩
      rcases List.append_eq_nil_iff.mp huv with ⟨rfl, rfl⟩
      have hr' : Regex.Matches r [] := hr
      have hh : Regex.nullable r = true := (h r (by simp)).mpr hr'
      have hhrest : rs.all Regex.nullable = true :=
        (ih (fun x hx => h x (by simp [hx]))).mp hrest
      exact ⟨hh, hhrest⟩
    · rintro ⟨hr, hrest⟩
      have hmr : Regex.Matches r [] := (h r (by simp)).mp hr
      have hmrest : Regex.ConcatMatches rs [] :=
        (ih (fun x hx => h x (by simp [hx]))).mpr hrest
      exact ⟨[], [], hmr, hmrest, rfl⟩


theorem Regex.allNullable_iff (parts : List Regex) :
    Regex.allNullable parts = true ↔ parts.all Regex.nullable = true := by
  induction parts with
  | nil => simp [Regex.allNullable]
  | cons r rs ih =>
    simp only [Regex.allNullable, List.all_cons, Bool.and_eq_true]
    constructor
    · rintro ⟨hr, hrest⟩
      exact ⟨hr, ih.mp hrest⟩
    · rintro ⟨hr, hrest⟩
      exact ⟨hr, ih.mpr hrest⟩

theorem Regex.anyNullable_iff (parts : List Regex) :
    Regex.anyNullable parts = true ↔ ∃ r ∈ parts, Regex.nullable r = true := by
  induction parts with
  | nil => simp [Regex.anyNullable]
  | cons r rs ih =>
    simp only [Regex.anyNullable, List.mem_cons]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with hr | hrest
      · exact ⟨r, Or.inl rfl, hr⟩
      · rcases ih.mp hrest with ⟨x, hx, hnx⟩
        exact ⟨x, Or.inr hx, hnx⟩
    · rintro ⟨x, hx | hx, hnx⟩
      · subst hx; exact Bool.or_eq_true_iff.mpr (Or.inl hnx)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ih.mpr ⟨x, hx, hnx⟩))

theorem Regex.nullable_spec (whole : Regex) :
    whole.nullable = true ↔ whole.Matches [] := by
  have h : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      (x.nullable = true ↔ x.Matches []) := by
    intro n
    induction n with
    | zero =>
      intro x hle
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hle
      cases x with
      | empty =>
        simp [Regex.nullable, Regex.matches_empty_false]
      | epsilon =>
        simp [Regex.nullable, Regex.matches_epsilon_iff]
      | charClass ranges =>
        simp only [Regex.nullable, Bool.false_eq_true, false_iff, Regex.matches_charClass_iff]
        intro hc
        rcases hc with ⟨c, hnil, _⟩
        cases hnil
      | concat parts =>
        simp only [Regex.weight] at hle
        have hsub : ∀ x ∈ parts, x.nullable = true ↔ x.Matches [] := by
          intro x hx
          have hm := Regex.weight_mem_le_listWeight hx
          exact ih x (by omega)
        have hall := Regex.concatMatches_nil_iff_all_nullable parts hsub
        have hiff := Regex.allNullable_iff parts
        simp only [Regex.nullable, Regex.matches_concat_iff]
        constructor
        · intro hc
          exact hall.mpr (hiff.mp hc)
        · intro hc
          exact hiff.mpr (hall.mp hc)
      | alt parts =>
        simp only [Regex.weight] at hle
        have hsub : ∀ x ∈ parts, x.nullable = true ↔ x.Matches [] := by
          intro x hx
          have hm := Regex.weight_mem_le_listWeight hx
          exact ih x (by omega)
        have hany := Regex.anyNullable_iff parts
        simp only [Regex.nullable, Regex.matches_alt_iff]
        rw [hany]
        constructor
        · rintro ⟨x, hx, hnx⟩
          exact ⟨x, hx, (hsub x hx).mp hnx⟩
        · rintro ⟨x, hx, hm⟩
          exact ⟨x, hx, (hsub x hx).mpr hm⟩
      | «repeat» body lo hi =>
        have hrep : Regex.Matches (.repeat body lo hi) [] ↔
            ∃ k, Regex.RepeatCount lo hi k ∧ (k = 0 ∨ Regex.Matches body []) := by
          rw [Regex.matches_repeat_iff]
          constructor
          · rintro ⟨k, hc, hm⟩
            exact ⟨k, hc, (Regex.matchesRepeat_nil_iff body k).mp hm⟩
          · rintro ⟨k, hc, hk⟩
            exact ⟨k, hc, (Regex.matchesRepeat_nil_iff body k).mpr hk⟩
        rw [hrep]
        cases hi with
        | some m =>
          simp only [Regex.weight] at hle
          have hb : body.nullable = true ↔ body.Matches [] :=
            ih body (by omega)
          by_cases hlt : m < lo
          · simp only [Regex.nullable, hlt, ite_true, Bool.false_eq_true, false_iff]
            rintro ⟨k, hk, _⟩
            rcases hk with ⟨hlo, hkm⟩
            omega
          · have hge : lo ≤ m := Nat.le_of_not_gt hlt
            simp only [Regex.nullable, hlt, ite_false]
            by_cases hlo : lo = 0
            · simp only [hlo, ite_true, true_iff]
              refine ⟨0, ⟨Nat.le_refl 0, by omega⟩, Or.inl rfl⟩
            · have hpos : 0 < lo := Nat.pos_of_ne_zero hlo
              simp only [hlo, ite_false]
              constructor
              · intro hnb
                refine ⟨lo, ⟨Nat.le_refl lo, hge⟩, Or.inr (hb.mp hnb)⟩
              · rintro ⟨k, hk, hk0 | hm⟩
                · rcases hk with ⟨hlo, _⟩
                  omega
                · exact hb.mpr hm
        | none =>
          simp only [Regex.weight] at hle
          have hb : body.nullable = true ↔ body.Matches [] :=
            ih body (by omega)
          simp only [Regex.nullable]
          by_cases hlo : lo = 0
          · simp only [hlo, ite_true, true_iff]
            refine ⟨0, ⟨Nat.le_refl 0, trivial⟩, Or.inl rfl⟩
          · have hpos : 0 < lo := Nat.pos_of_ne_zero hlo
            simp only [hlo, ite_false]
            constructor
            · intro hnb
              refine ⟨lo, ⟨Nat.le_refl lo, trivial⟩, Or.inr (hb.mp hnb)⟩
            · rintro ⟨k, hk, hk0 | hm⟩
              · rcases hk with ⟨hlo, _⟩
                omega
              · exact hb.mpr hm
  exact h (Regex.weight whole) whole (Nat.le_refl _)

/-! ## 正規化 -/

def Regex.orderNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

def Regex.orderOptionNat : Option Nat → Option Nat → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => Regex.orderNat a b

def Regex.orderPair (a b : Nat × Nat) : Ordering :=
  match Regex.orderNat a.1 b.1 with
  | .lt => .lt
  | .gt => .gt
  | .eq => Regex.orderNat a.2 b.2

def Regex.compareRangeList : List (Nat × Nat) → List (Nat × Nat) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match Regex.orderPair a b with
      | .lt => .lt
      | .gt => .gt
      | .eq => Regex.compareRangeList as bs
termination_by a b => 2 * sizeOf a + 2 * sizeOf b + 1
decreasing_by all_goals simp_wf <;> omega

def Regex.rank : Regex → Nat
  | .empty => 0
  | .epsilon => 1
  | .charClass _ => 2
  | .concat _ => 3
  | .alt _ => 4
  | .repeat _ _ _ => 5

mutual
  /-- 正規表現の正準の順序。型・節の番号・欄の順を固定して比べる。 -/
  def Regex.compare (a b : Regex) : Ordering :=
    if Regex.rank a < Regex.rank b then .lt
    else if Regex.rank b < Regex.rank a then .gt
    else
      match a, b with
      | .empty, .empty => .eq
      | .epsilon, .epsilon => .eq
      | .charClass rs, .charClass ss => Regex.compareRangeList rs ss
      | .concat rs, .concat ss => Regex.compareList rs ss
      | .alt rs, .alt ss => Regex.compareList rs ss
      | .repeat r lo hi, .repeat r' lo' hi' =>
          match Regex.compare r r' with
          | .lt => .lt
          | .gt => .gt
          | .eq =>
              match Regex.orderNat lo lo' with
              | .lt => .lt
              | .gt => .gt
              | .eq => Regex.orderOptionNat hi hi'
      | _, _ => .eq
  termination_by 2 * sizeOf a + 2 * sizeOf b + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.compareList (as bs : List Regex) : Ordering :=
    match as, bs with
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs =>
        match Regex.compare a b with
        | .lt => .lt
        | .gt => .gt
        | .eq => Regex.compareList as bs
  termination_by 2 * sizeOf as + 2 * sizeOf bs + 1
  decreasing_by all_goals simp_wf <;> omega
end

def Regex.leCompare (a b : Regex) : Bool :=
  match Regex.compare a b with
  | .gt => false
  | _ => true

def Regex.flattenConcatPart : Regex → List Regex
  | .concat rs => rs
  | r => [r]

def Regex.flattenAltPart : Regex → List Regex
  | .alt rs => rs
  | r => [r]

def Regex.normalizeFlatNoEmpty (xs : List Regex) : Regex :=
  match xs with
  | [] => .epsilon
  | [r] => r
  | rs => .concat rs

def Regex.normalizeFlat (flat : List Regex) : Regex :=
  if flat.any (fun r => r == .empty) then .empty
  else Regex.normalizeFlatNoEmpty (flat.filter (fun r => r != .epsilon))

def Regex.normalizeConcatList (parts : List Regex) : Regex :=
  Regex.normalizeFlat (parts.flatMap Regex.flattenConcatPart)

def Regex.normalizeAltUniq (uniq : List Regex) : Regex :=
  match uniq with
  | [] => .empty
  | [r] => r
  | rs => .alt rs

def Regex.normalizeAltFlat (flat : List Regex) : Regex :=
  let nonempty := flat.filter (fun r => r != .empty)
  let sorted := nonempty.mergeSort Regex.leCompare
  let uniq := sorted.eraseDups
  Regex.normalizeAltUniq uniq

def Regex.normalizeAltList (parts : List Regex) : Regex :=
  Regex.normalizeAltFlat (parts.flatMap Regex.flattenAltPart)

def Regex.normalizeRepeat (body : Regex) (lo : Nat) (hi : Option Nat) : Regex :=
  match hi with
  | some n =>
      if n < lo then .empty
      else if n = 0 then .epsilon
      else if lo = 1 ∧ n = 1 then body
      else if body == .empty then (if lo = 0 then .epsilon else .empty)
      else if body == .epsilon then .epsilon
      else .repeat body lo hi
  | none =>
      if body == .empty then (if lo = 0 then .epsilon else .empty)
      else if body == .epsilon then .epsilon
      else .repeat body lo hi

mutual
  /-- 正規表現の正規化。選択の結合・交換・冪等と、空の言語・空の文字列の簡約だけを行う。 -/
  def Regex.normalize (r : Regex) : Regex :=
    match r with
    | .empty => .empty
    | .epsilon => .epsilon
    | .charClass rs => .charClass rs
    | .concat parts => Regex.normalizeConcatList (Regex.normalizeList parts)
    | .alt parts => Regex.normalizeAltList (Regex.normalizeList parts)
    | .repeat body lo hi => Regex.normalizeRepeat (Regex.normalize body) lo hi
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.normalizeList (parts : List Regex) : List Regex :=
    match parts with
    | [] => []
    | r :: rs => Regex.normalize r :: Regex.normalizeList rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

/-! ## 正規化の意味の保存 -/

theorem Regex.beq_empty_iff (r : Regex) : (r == .empty) = true ↔ r = .empty := by
  change decide (r = .empty) = true ↔ r = .empty
  simp

theorem Regex.bne_empty_iff (r : Regex) : (r != .empty) = true ↔ r ≠ .empty := by
  simp [bne]

theorem Regex.beq_epsilon_iff (r : Regex) : (r == .epsilon) = true ↔ r = .epsilon := by
  change decide (r = .epsilon) = true ↔ r = .epsilon
  simp

theorem Regex.bne_epsilon_iff (r : Regex) : (r != .epsilon) = true ↔ r ≠ .epsilon := by
  simp [bne]

theorem Regex.ConcatMatches_empty_mem {parts : List Regex}
    (h : Regex.empty ∈ parts) : ∀ w : List Char, ¬ Regex.ConcatMatches parts w := by
  revert h
  induction parts with
  | nil => intro h w; cases h
  | cons r rs ih =>
    intro h w
    rw [Regex.ConcatMatches_cons_iff]
    rintro ⟨u, v, hr, hrest, huv⟩
    rcases List.mem_cons.mp h with rfl | hmem
    · cases hr
    · exact ih hmem v hrest

theorem Regex.ConcatMatches_epsilon_cons_iff (rs : List Regex) (w : List Char) :
    Regex.ConcatMatches (Regex.epsilon :: rs) w ↔ Regex.ConcatMatches rs w := by
  rw [Regex.ConcatMatches_cons_iff]
  constructor
  · rintro ⟨u, v, hu, hrest, rfl⟩
    have hu' := (Regex.matches_epsilon_iff u).mp hu
    subst hu'
    simpa using hrest
  · intro h
    exact ⟨[], w, Regex.Matches.epsilon, h, rfl⟩

theorem Regex.ConcatMatches_filter_ne_epsilon (parts : List Regex) (w : List Char) :
    Regex.ConcatMatches (parts.filter (fun r => r != .epsilon)) w ↔
      Regex.ConcatMatches parts w := by
  induction parts generalizing w with
  | nil => simp
  | cons r rs ih =>
    by_cases hr : r = .epsilon
    · subst hr
      simp only [List.filter_cons]
      have hb : (Regex.epsilon != Regex.epsilon) = false := by simp [bne]
      rw [hb]
      simp only [Bool.false_eq_true, ite_false, Regex.ConcatMatches_epsilon_cons_iff]
      exact ih w
    · have hb : (r != .epsilon) = true := (Regex.bne_epsilon_iff r).mpr hr
      simp only [List.filter_cons, hb, ite_true, Regex.ConcatMatches_cons_iff]
      constructor
      · rintro ⟨u, v, hu, hrest, huv⟩
        exact ⟨u, v, hu, (ih v).mp hrest, huv⟩
      · rintro ⟨u, v, hu, hrest, huv⟩
        exact ⟨u, v, hu, (ih v).mpr hrest, huv⟩

theorem Regex.flattenConcat_sound (r : Regex) (s : List Char) :
    Regex.Matches r s ↔ Regex.ConcatMatches (Regex.flattenConcatPart r) s := by
  cases r with
  | concat rs => simp [Regex.flattenConcatPart, Regex.matches_concat_iff]
  | empty => simp [Regex.flattenConcatPart, Regex.matches_empty_false, Regex.ConcatMatches_singleton_iff]
  | epsilon => simp [Regex.flattenConcatPart, Regex.ConcatMatches_singleton_iff]
  | charClass rs => simp [Regex.flattenConcatPart, Regex.ConcatMatches_singleton_iff]
  | alt rs => simp [Regex.flattenConcatPart, Regex.ConcatMatches_singleton_iff]
  | «repeat» body lo hi => simp [Regex.flattenConcatPart, Regex.ConcatMatches_singleton_iff]

theorem Regex.ConcatMatches_flatMap_flattenConcat (parts : List Regex) (w : List Char) :
    Regex.ConcatMatches (parts.flatMap Regex.flattenConcatPart) w ↔
      Regex.ConcatMatches parts w := by
  induction parts generalizing w with
  | nil => simp [Regex.ConcatMatches_nil_iff]
  | cons r rs ih =>
    rw [List.flatMap_cons, Regex.ConcatMatches_append_iff, Regex.ConcatMatches_cons_iff]
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      refine ⟨u, v, (Regex.flattenConcat_sound r u).mpr hu, (ih v).mp hv, rfl⟩
    · rintro ⟨u, v, hr, hrest, rfl⟩
      exact ⟨u, v, (Regex.flattenConcat_sound r u).mp hr, (ih v).mpr hrest, rfl⟩

theorem Regex.normalizeFlatNoEmpty_sound (xs : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeFlatNoEmpty xs) w ↔
      Regex.ConcatMatches xs w := by
  cases xs with
  | nil =>
    simp [Regex.normalizeFlatNoEmpty, Regex.matches_epsilon_iff,
      Regex.ConcatMatches_nil_iff]
  | cons r rs =>
    cases rs with
    | nil =>
      simp [Regex.normalizeFlatNoEmpty, Regex.ConcatMatches_singleton_iff]
    | cons r2 rs2 =>
      simp [Regex.normalizeFlatNoEmpty, Regex.matches_concat_iff]

theorem Regex.mem_empty_of_any_empty {flat : List Regex}
    (h : flat.any (fun r => r == .empty) = true) : Regex.empty ∈ flat := by
  rcases List.any_eq_true.mp h with ⟨r, hr, hbeq⟩
  have hre : r = .empty := (Regex.beq_empty_iff r).mp hbeq
  subst hre
  exact hr

theorem Regex.any_empty_of_mem {flat : List Regex}
    (h : Regex.empty ∈ flat) : flat.any (fun r => r == .empty) = true := by
  exact List.any_eq_true.mpr ⟨.empty, h, (Regex.beq_empty_iff .empty).mpr rfl⟩

theorem Regex.normalizeFlat_sound (flat : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeFlat flat) w ↔ Regex.ConcatMatches flat w := by
  by_cases hAny : flat.any (fun r => r == .empty) = true
  · simp only [Regex.normalizeFlat, hAny, ite_true]
    constructor
    · intro h; cases h
    · intro hc
      exact False.elim (Regex.ConcatMatches_empty_mem (Regex.mem_empty_of_any_empty hAny) w hc)
  · have hAny' : flat.any (fun r => r == .empty) = false := by
      cases h : flat.any (fun r => r == .empty) <;> simp_all
    simp only [Regex.normalizeFlat, hAny', Bool.false_eq_true, ite_false]
    rw [Regex.normalizeFlatNoEmpty_sound]
    rw [Regex.ConcatMatches_filter_ne_epsilon]

theorem Regex.normalizeConcatList_sound (parts : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeConcatList parts) w ↔
      Regex.Matches (.concat parts) w := by
  simp only [Regex.normalizeConcatList, Regex.normalizeFlat_sound,
    Regex.ConcatMatches_flatMap_flattenConcat, Regex.matches_concat_iff]

theorem Regex.flattenAlt_sound (r : Regex) (w : List Char) :
    Regex.Matches r w ↔ ∃ x ∈ Regex.flattenAltPart r, Regex.Matches x w := by
  cases r with
  | alt rs =>
    simp [Regex.flattenAltPart, Regex.matches_alt_iff]
  | empty => simp [Regex.flattenAltPart, Regex.matches_empty_false]
  | epsilon => simp [Regex.flattenAltPart, Regex.matches_epsilon_iff]
  | charClass rs => simp [Regex.flattenAltPart]
  | concat rs => simp [Regex.flattenAltPart]
  | «repeat» body lo hi => simp [Regex.flattenAltPart]

theorem Regex.alt_flatMap_flattenAlt_iff (parts : List Regex) (w : List Char) :
    (∃ x, x ∈ parts.flatMap Regex.flattenAltPart ∧ Regex.Matches x w) ↔
      ∃ r, r ∈ parts ∧ Regex.Matches r w := by
  constructor
  · rintro ⟨x, hx, hmx⟩
    rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
    exact ⟨p, hp, (Regex.flattenAlt_sound p w).mpr ⟨x, hxp, hmx⟩⟩
  · rintro ⟨p, hp, hmp⟩
    rcases (Regex.flattenAlt_sound p w).mp hmp with ⟨x, hxp, hmx⟩
    exact ⟨x, List.mem_flatMap.mpr ⟨p, hp, hxp⟩, hmx⟩

theorem Regex.alt_matches_filter_ne_empty (flat : List Regex) (w : List Char) :
    (∃ r, r ∈ flat.filter (fun r => r != .empty) ∧ Regex.Matches r w) ↔
      ∃ r, r ∈ flat ∧ Regex.Matches r w := by
  constructor
  · rintro ⟨r, hr, hm⟩
    rw [List.mem_filter] at hr
    exact ⟨r, hr.1, hm⟩
  · rintro ⟨r, hr, hm⟩
    have hne : r ≠ .empty := by
      intro he; subst he; cases hm
    have hb : (r != .empty) = true := (Regex.bne_empty_iff r).mpr hne
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hb⟩, hm⟩

theorem Regex.normalizeAltUniq_sound (uniq : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeAltUniq uniq) w ↔
      ∃ r, r ∈ uniq ∧ Regex.Matches r w := by
  cases uniq with
  | nil =>
    simp [Regex.normalizeAltUniq, Regex.matches_empty_false]
  | cons r rs =>
    cases rs with
    | nil =>
      simp [Regex.normalizeAltUniq]
    | cons r2 rs2 =>
      simp [Regex.normalizeAltUniq, Regex.matches_alt_iff]

theorem Regex.normalizeAltFlat_sound (flat : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeAltFlat flat) w ↔
      ∃ r, r ∈ flat ∧ Regex.Matches r w := by
  let nonempty := flat.filter (fun r => r != .empty)
  let sorted := nonempty.mergeSort Regex.leCompare
  let uniq := sorted.eraseDups
  have hflat : (∃ r, r ∈ flat ∧ Regex.Matches r w) ↔
      ∃ r, r ∈ nonempty ∧ Regex.Matches r w :=
    (Regex.alt_matches_filter_ne_empty flat w).symm
  have hsort : (∃ r, r ∈ nonempty ∧ Regex.Matches r w) ↔
      ∃ r, r ∈ sorted ∧ Regex.Matches r w := by
    constructor
    · rintro ⟨r, hr, hm⟩
      exact ⟨r, by simpa [sorted] using hr, hm⟩
    · rintro ⟨r, hr, hm⟩
      exact ⟨r, by simpa [sorted] using hr, hm⟩
  have hdedup : (∃ r, r ∈ sorted ∧ Regex.Matches r w) ↔
      ∃ r, r ∈ uniq ∧ Regex.Matches r w := by
    constructor
    · rintro ⟨r, hr, hm⟩
      exact ⟨r, by simpa [uniq] using hr, hm⟩
    · rintro ⟨r, hr, hm⟩
      exact ⟨r, by simpa [uniq] using hr, hm⟩
  have hchain : (∃ r, r ∈ flat ∧ Regex.Matches r w) ↔
      ∃ r, r ∈ uniq ∧ Regex.Matches r w := hflat.trans (hsort.trans hdedup)
  show Regex.Matches (Regex.normalizeAltUniq uniq) w ↔
      ∃ r, r ∈ flat ∧ Regex.Matches r w
  rw [Regex.normalizeAltUniq_sound, hchain]

theorem Regex.normalizeAltList_sound (parts : List Regex) (w : List Char) :
    Regex.Matches (Regex.normalizeAltList parts) w ↔
      Regex.Matches (.alt parts) w := by
  simp only [Regex.normalizeAltList, Regex.normalizeAltFlat_sound,
    Regex.alt_flatMap_flattenAlt_iff, Regex.matches_alt_iff]


theorem Regex.beq_eq_true_iff (a b : Regex) : (a == b) = true ↔ a = b := by
  change decide (a = b) = true ↔ a = b
  simp

theorem Regex.beq_eq_false (a b : Regex) (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  simp [h]

theorem Regex.matchesRepeat_epsilon_iff (k : Nat) (w : List Char) :
    Regex.MatchesRepeat .epsilon k w ↔ w = [] := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro h; exact (Regex.MatchesRepeat_zero_iff .epsilon w).mp h
    · intro hw; subst hw; exact .zero .epsilon
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      have hu' := (Regex.matches_epsilon_iff u).mp hu
      have hv' := ih v |>.mp hv
      subst hu'; subst hv'
      simpa using huv
    · intro hw
      subst hw
      exact ⟨[], [], .epsilon, ih [] |>.mpr rfl, rfl⟩

theorem Regex.matchesRepeat_empty_iff (k : Nat) (w : List Char) :
    Regex.MatchesRepeat .empty k w ↔ (k = 0 ∧ w = []) := by
  cases k with
  | zero =>
    constructor
    · intro h; exact ⟨rfl, (Regex.MatchesRepeat_zero_iff .empty w).mp h⟩
    · rintro ⟨_, rfl⟩; exact .zero .empty
  | succ k =>
    rw [Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩; cases hu
    · rintro ⟨h, _⟩; omega

theorem Regex.matches_repeat_empty_iff (lo : Nat) (hi : Option Nat) (w : List Char) :
    Regex.Matches (.repeat .empty lo hi) w ↔ (lo = 0 ∧ w = []) := by
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    have hk0 := (Regex.matchesRepeat_empty_iff k w).mp hm
    exact ⟨by rcases hk with ⟨hlo, _⟩; omega, hk0.2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, ?_, ?_⟩
    · constructor
      · exact Nat.le_refl 0
      · cases hi with
        | none => trivial
        | some n => omega
    · exact .zero .empty

theorem Regex.matches_repeat_epsilon_iff (lo : Nat) (hi : Option Nat) (w : List Char) :
    Regex.Matches (.repeat .epsilon lo hi) w ↔
      (∃ k, Regex.RepeatCount lo hi k) ∧ w = [] := by
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    exact ⟨⟨k, hk⟩, (Regex.matchesRepeat_epsilon_iff k w).mp hm⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, hk, (Regex.matchesRepeat_epsilon_iff k []).mpr rfl⟩

theorem Regex.normalizeRepeat_sound (body : Regex) (lo : Nat) (hi : Option Nat)
    (w : List Char) :
    Regex.Matches (Regex.normalizeRepeat body lo hi) w ↔
      Regex.Matches (.repeat body lo hi) w := by
  cases hi with
  | some n =>
    simp only [Regex.normalizeRepeat]
    split
    · rename_i hlt
      simp only [Regex.matches_empty_false, false_iff]
      intro hm
      rw [Regex.matches_repeat_iff] at hm
      rcases hm with ⟨k, hk, _⟩
      rcases hk with ⟨hlo, hkn⟩
      omega
    · rename_i hlt
      split
      · rename_i hn0
        have hlo0 : lo = 0 := by omega
        subst lo
        subst n
        simp only [Regex.matches_epsilon_iff, Regex.matches_repeat_iff]
        constructor
        · intro hw
          subst hw
          exact ⟨0, ⟨Nat.le_refl 0, Nat.le_refl 0⟩, .zero body⟩
        · rintro ⟨k, hk, hm⟩
          rcases hk with ⟨_, hkn⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact (Regex.MatchesRepeat_zero_iff body w).mp hm
      · rename_i hn0
        split
        · rename_i h11
          rcases h11 with ⟨rfl, rfl⟩
          simp only [Regex.matches_repeat_iff]
          constructor
          · intro hb
            exact ⟨1, ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
              (Regex.MatchesRepeat_one_iff body w).mpr hb⟩
          · rintro ⟨k, hk, hm⟩
            rcases hk with ⟨hlo, hkn⟩
            have hk1 : k = 1 := by omega
            subst hk1
            exact (Regex.MatchesRepeat_one_iff body w).mp hm
        · rename_i h11
          split
          · rename_i hbeq
            have hbody : body = .empty := (Regex.beq_empty_iff body).mp hbeq
            subst hbody
            split
            · rename_i hlo0
              simp only [Regex.matches_epsilon_iff, Regex.matches_repeat_empty_iff]
              constructor
              · intro hw; exact ⟨hlo0, hw⟩
              · rintro ⟨_, hw⟩; exact hw
            · rename_i hlo0
              simp only [Regex.matches_empty_false, false_iff, Regex.matches_repeat_empty_iff]
              rintro ⟨h0, _⟩
              exact hlo0 h0
          · rename_i hbeq
            have hbe : body ≠ .empty := by
              intro h; apply hbeq; exact (Regex.beq_empty_iff body).mpr h
            split
            · rename_i heq
              have heps : body = .epsilon := (Regex.beq_epsilon_iff body).mp heq
              subst heps
              simp only [Regex.matches_epsilon_iff, Regex.matches_repeat_epsilon_iff]
              constructor
              · intro hw
                exact ⟨⟨lo, ⟨Nat.le_refl lo, Nat.le_of_not_gt hlt⟩⟩, hw⟩
              · rintro ⟨_, hw⟩
                exact hw
            · exact Iff.rfl
  | none =>
    simp only [Regex.normalizeRepeat]
    split
    · rename_i hbeq
      have hbody : body = .empty := (Regex.beq_empty_iff body).mp hbeq
      subst hbody
      split
      · rename_i hlo0
        simp only [Regex.matches_epsilon_iff, Regex.matches_repeat_empty_iff]
        constructor
        · intro hw; exact ⟨hlo0, hw⟩
        · rintro ⟨_, hw⟩; exact hw
      · rename_i hlo0
        simp only [Regex.matches_empty_false, false_iff, Regex.matches_repeat_empty_iff]
        rintro ⟨h0, _⟩
        exact hlo0 h0
    · rename_i hbeq
      have hbe : body ≠ .empty := by
        intro h; apply hbeq; exact (Regex.beq_empty_iff body).mpr h
      split
      · rename_i heq
        have heps : body = .epsilon := (Regex.beq_epsilon_iff body).mp heq
        subst heps
        simp only [Regex.matches_epsilon_iff, Regex.matches_repeat_epsilon_iff]
        constructor
        · intro hw
          exact ⟨⟨lo, ⟨Nat.le_refl lo, trivial⟩⟩, hw⟩
        · rintro ⟨_, hw⟩
          exact hw
      · exact Iff.rfl

theorem Regex.matchesRepeat_congr {b1 b2 : Regex}
    (h : ∀ w, Regex.Matches b1 w ↔ Regex.Matches b2 w) (k : Nat) (w : List Char) :
    Regex.MatchesRepeat b1 k w ↔ Regex.MatchesRepeat b2 k w := by
  induction k generalizing w with
  | zero =>
    rw [Regex.MatchesRepeat_zero_iff, Regex.MatchesRepeat_zero_iff]
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff, Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (h u).mp hu, (ih v).mp hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (h u).mpr hu, (ih v).mpr hv, huv⟩

theorem Regex.repeatMatches_congr {b1 b2 : Regex}
    (h : ∀ w, Regex.Matches b1 w ↔ Regex.Matches b2 w)
    (lo : Nat) (hi : Option Nat) (s : List Char) :
    Regex.Matches (.repeat b1 lo hi) s ↔ Regex.Matches (.repeat b2 lo hi) s := by
  rw [Regex.matches_repeat_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    exact ⟨k, hk, (Regex.matchesRepeat_congr h k s).mp hm⟩
  · rintro ⟨k, hk, hm⟩
    exact ⟨k, hk, (Regex.matchesRepeat_congr h k s).mpr hm⟩

theorem Regex.normalizeList_alt_iff (parts : List Regex)
    (h : ∀ r ∈ parts, ∀ s, Regex.Matches (Regex.normalize r) s ↔ Regex.Matches r s)
    (s : List Char) :
    (∃ r, r ∈ Regex.normalizeList parts ∧ Regex.Matches r s) ↔
      ∃ r, r ∈ parts ∧ Regex.Matches r s := by
  induction parts with
  | nil => simp [Regex.normalizeList]
  | cons r rs ih =>
    have hsub : ∀ x ∈ rs, ∀ t, Regex.Matches (Regex.normalize x) t ↔ Regex.Matches x t :=
      fun x hx => h x (by simp [hx])
    simp only [Regex.normalizeList, List.mem_cons]
    constructor
    · rintro ⟨x, hx | hx, hm⟩
      · subst hx
        exact ⟨r, Or.inl rfl, (h r (by simp) s).mp hm⟩
      · rcases (ih hsub).mp ⟨x, hx, hm⟩ with ⟨y, hy, hmy⟩
        exact ⟨y, Or.inr hy, hmy⟩
    · rintro ⟨x, hx | hx, hm⟩
      · cases hx
        exact ⟨Regex.normalize r, Or.inl rfl, (h r (by simp) s).mpr hm⟩
      · rcases (ih hsub).mpr ⟨x, hx, hm⟩ with ⟨y, hy, hmy⟩
        exact ⟨y, Or.inr hy, hmy⟩

theorem Regex.ConcatMatches_normalizeList_iff (parts : List Regex)
    (h : ∀ r ∈ parts, ∀ w, Regex.Matches (Regex.normalize r) w ↔ Regex.Matches r w) :
    ∀ w, Regex.ConcatMatches (Regex.normalizeList parts) w ↔
      Regex.ConcatMatches parts w := by
  induction parts with
  | nil =>
    intro w
    simp [Regex.normalizeList, Regex.ConcatMatches_nil_iff]
  | cons r rs ih =>
    intro w
    have hsub : ∀ x ∈ rs, ∀ t, Regex.Matches (Regex.normalize x) t ↔ Regex.Matches x t :=
      fun x hx => h x (by simp [hx])
    simp only [Regex.normalizeList]
    rw [Regex.ConcatMatches_cons_iff, Regex.ConcatMatches_cons_iff]
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (h r (by simp) u).mp hu, (ih hsub v).mp hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (h r (by simp) u).mpr hu, (ih hsub v).mpr hv, huv⟩

theorem Regex.normalize_sound (whole : Regex) (s : List Char) :
    Regex.Matches (Regex.normalize whole) s ↔ Regex.Matches whole s := by
  have h : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      (∀ s, Regex.Matches (Regex.normalize x) s ↔ Regex.Matches x s) := by
    intro n
    induction n with
    | zero =>
      intro x hw s
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw s
      cases x with
      | empty => simp [Regex.normalize, Regex.matches_empty_false]
      | epsilon => simp [Regex.normalize, Regex.matches_epsilon_iff]
      | charClass rs => simp [Regex.normalize]
      | concat parts =>
        simp only [Regex.weight] at hw
        have hsub : ∀ r ∈ parts, ∀ t,
            Regex.Matches (Regex.normalize r) t ↔ Regex.Matches r t := by
          intro r hr t
          have hm := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) t
        simp only [Regex.normalize]
        rw [Regex.normalizeConcatList_sound]
        simp only [Regex.matches_concat_iff]
        rw [Regex.ConcatMatches_normalizeList_iff parts hsub s]
      | alt parts =>
        simp only [Regex.weight] at hw
        have hsub : ∀ r ∈ parts, ∀ t,
            Regex.Matches (Regex.normalize r) t ↔ Regex.Matches r t := by
          intro r hr t
          have hm := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) t
        simp only [Regex.normalize]
        rw [Regex.normalizeAltList_sound]
        simp only [Regex.matches_alt_iff]
        rw [Regex.normalizeList_alt_iff parts hsub s]
      | «repeat» body lo hi =>
        have hbody : ∀ t,
            Regex.Matches (Regex.normalize body) t ↔ Regex.Matches body t := by
          intro t
          have hwlt := Regex.weight_lt_repeat body lo hi
          exact ih body (by omega) t
        simp only [Regex.normalize]
        rw [Regex.normalizeRepeat_sound (Regex.normalize body) lo hi s]
        exact Regex.repeatMatches_congr hbody lo hi s
  exact h (Regex.weight whole) whole (Nat.le_refl _) s


/-! ## 文字の類の分割 -/

mutual
  /-- 構文木に現れる文字の集まりの区間の全ての列挙。 -/
  def Regex.rangeList (r : Regex) : List (Nat × Nat) :=
    match r with
    | .empty => []
    | .epsilon => []
    | .charClass rs => rs
    | .concat parts => Regex.rangeListList parts
    | .alt parts => Regex.rangeListList parts
    | .repeat body _ _ => Regex.rangeList body
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.rangeListList (parts : List Regex) : List (Nat × Nat) :=
    match parts with
    | [] => []
    | r :: rs => Regex.rangeList r ++ Regex.rangeListList rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

def Regex.stateRanges (pos neg : List Regex) : List (Nat × Nat) :=
  (pos ++ neg).flatMap Regex.rangeList

def Regex.segmentRange (lo hi segLo segHi : Nat) : Option (Nat × Nat) :=
  let a := max lo segLo
  let b := min hi segHi
  if a ≤ b then some (a, b) else none

def Regex.segmentCuts (segLo segHi : Nat) (ranges : List (Nat × Nat)) : List Nat :=
  let pairs := ranges.filterMap (fun p => Regex.segmentRange p.1 p.2 segLo segHi)
  let cuts := segLo :: (segHi + 1) :: pairs.flatMap (fun p => [p.1, p.2 + 1])
  cuts.mergeSort (fun a b => a ≤ b)

def Regex.intervalsFromCuts : List Nat → List (Nat × Nat)
  | a :: b :: rest =>
      (if a < b then [(a, b - 1)] else []) ++ Regex.intervalsFromCuts (b :: rest)
  | _ => []

def Regex.segmentPartition (segLo segHi : Nat) (ranges : List (Nat × Nat)) :
    List (Nat × Nat) :=
  Regex.intervalsFromCuts (Regex.segmentCuts segLo segHi ranges)

def Regex.statePartition (pos neg : List Regex) : List (Nat × Nat) :=
  let ranges := Regex.stateRanges pos neg
  Regex.segmentPartition 0 0xD7FF ranges ++
    Regex.segmentPartition 0xE000 0x10FFFF ranges

def Regex.intervalChar (iv : Nat × Nat) : Char := Char.ofNat iv.1

/-! ## 導関数と一致 -/

mutual
  /-- 一文字に対する導関数（正規化の前の形）。 -/
  def Regex.derivAux (c : Char) (r : Regex) : Regex :=
    match r with
    | .empty => .empty
    | .epsilon => .empty
    | .charClass ranges => if Regex.inRanges ranges c then .epsilon else .empty
    | .concat parts => .alt (Regex.derivConcatCandidates c parts)
    | .alt parts => .alt (Regex.derivAltList c parts)
    | .repeat body lo hi =>
        match hi with
        | some n =>
            if n < lo then .empty
            else if n = 0 then .empty
            else if lo = 0 then
              .concat [Regex.derivAux c body, .repeat body 0 (some (n - 1))]
            else
              .concat [Regex.derivAux c body, .repeat body (lo - 1) (some (n - 1))]
        | none =>
            if lo = 0 then
              .concat [Regex.derivAux c body, .repeat body 0 none]
            else
              .concat [Regex.derivAux c body, .repeat body (lo - 1) none]
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.derivConcatCandidates (c : Char) (parts : List Regex) : List Regex :=
    match parts with
    | [] => []
    | r :: rs =>
        let head := Regex.concat (Regex.derivAux c r :: rs)
        if Regex.nullable r then
          head :: Regex.derivConcatCandidates c rs
        else [head]
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.derivAltList (c : Char) (parts : List Regex) : List Regex :=
    match parts with
    | [] => []
    | r :: rs => Regex.derivAux c r :: Regex.derivAltList c rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

/-- 一文字に対する導関数。結果は正規化した形で返す。 -/
def Regex.deriv (c : Char) (r : Regex) : Regex :=
  Regex.normalize (Regex.derivAux c r)

/-- 導関数の繰り返しで文字列全体の一致を判定する。 -/
def Regex.matches (r : Regex) (s : List Char) : Bool :=
  Regex.nullable (s.foldl (fun current c => Regex.deriv c current) (Regex.normalize r))

/-- 文字列に対する一致の判定。 -/
def Regex.matchesString (r : Regex) (s : String) : Bool :=
  Regex.matches r s.toList

theorem Regex.matches_concat_two_iff (a b : Regex) (s : List Char) :
    Regex.Matches (.concat [a, b]) s ↔
      ∃ u v, Regex.Matches a u ∧ Regex.Matches b v ∧ u ++ v = s := by
  rw [Regex.matches_concat_iff, Regex.ConcatMatches_cons_iff]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨u, v, hu, (Regex.ConcatMatches_singleton_iff b v).mp hv, rfl⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨u, v, hu, (Regex.ConcatMatches_singleton_iff b v).mpr hv, rfl⟩

theorem Regex.matchesRepeat_cons_iff (body : Regex) (k : Nat) (c : Char)
    (t : List Char) :
    Regex.MatchesRepeat body (k + 1) (c :: t) ↔
      ∃ u v, Regex.Matches body (c :: u) ∧ Regex.MatchesRepeat body k v ∧ u ++ v = t := by
  induction k with
  | zero =>
    rw [Regex.MatchesRepeat_one_iff]
    constructor
    · intro hm
      exact ⟨t, [], hm, (Regex.MatchesRepeat_zero_iff body []).mpr rfl, by simp⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have hv' := (Regex.MatchesRepeat_zero_iff body v).mp hv
      subst hv'
      have htu : t = u := by simpa using huv.symm
      subst htu
      exact hu
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      cases a with
      | nil =>
        simp only [List.nil_append] at hab
        subst hab
        rcases ih.mp hb with ⟨u, v, hu, hv, huv⟩
        refine ⟨u, v, hu, ?_, huv⟩
        exact .succ ha hv
      | cons d a' =>
        simp only [List.cons_append, List.cons.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact ⟨a', b, ha, hb, rfl⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      refine ⟨c :: u, v, hu, hv, ?_⟩
      simp [huv]

theorem Regex.derivAltList_matches_iff (c : Char) (parts : List Regex) (s : List Char)
    (h : ∀ r ∈ parts, ∀ t, Regex.Matches (Regex.derivAux c r) t ↔
      Regex.Matches r (c :: t)) :
    Regex.Matches (.alt (Regex.derivAltList c parts)) s ↔
      ∃ r, r ∈ parts ∧ Regex.Matches r (c :: s) := by
  rw [Regex.matches_alt_iff]
  have hmem : (∃ q, q ∈ Regex.derivAltList c parts ∧ Regex.Matches q s) ↔
      ∃ r, r ∈ parts ∧ Regex.Matches (Regex.derivAux c r) s := by
    induction parts with
    | nil => simp [Regex.derivAltList]
    | cons r rs ih =>
      have htail : ∀ x ∈ rs, ∀ t, Regex.Matches (Regex.derivAux c x) t ↔
          Regex.Matches x (c :: t) := fun x hx => h x (by simp [hx])
      have ih' := ih htail
      simp only [Regex.derivAltList, List.mem_cons]
      constructor
      · rintro ⟨q, hq, hm⟩
        rcases hq with hq | hq
        · rw [hq] at hm
          exact ⟨r, Or.inl rfl, hm⟩
        · rcases ih'.mp ⟨q, hq, hm⟩ with ⟨x, hx, hmx⟩
          exact ⟨x, Or.inr hx, hmx⟩
      · rintro ⟨x, hx, hm⟩
        rcases hx with hx | hx
        · rw [hx] at hm
          exact ⟨Regex.derivAux c r, Or.inl rfl, hm⟩
        · rcases ih'.mpr ⟨x, hx, hm⟩ with ⟨q, hq, hmq⟩
          exact ⟨q, Or.inr hq, hmq⟩
  rw [hmem]
  constructor
  · rintro ⟨r, hr, hm⟩
    exact ⟨r, hr, (h r hr s).mp hm⟩
  · rintro ⟨r, hr, hm⟩
    exact ⟨r, hr, (h r hr s).mpr hm⟩

theorem Regex.ConcatMatches_cons_char_iff (r : Regex) (rs : List Regex)
    (c : Char) (s : List Char) :
    Regex.ConcatMatches (r :: rs) (c :: s) ↔
      (∃ u v, Regex.Matches r (c :: u) ∧ Regex.ConcatMatches rs v ∧ u ++ v = s) ∨
        (Regex.nullable r = true ∧ Regex.ConcatMatches rs (c :: s)) := by
  rw [Regex.ConcatMatches_cons_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    cases a with
    | nil =>
      simp only [List.nil_append] at hab
      subst hab
      exact Or.inr ⟨(Regex.nullable_spec r).mpr ha, hb⟩
    | cons d a' =>
      simp only [List.cons_append, List.cons.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      exact Or.inl ⟨a', b, ha, hb, rfl⟩
  · rintro (⟨u, v, hu, hb, huv⟩ | ⟨hn, hb⟩)
    · refine ⟨c :: u, v, hu, hb, ?_⟩
      simp [huv]
    · have hnil : Regex.Matches r [] := (Regex.nullable_spec r).mp hn
      exact ⟨[], c :: s, hnil, hb, rfl⟩

theorem Regex.derivConcatCandidates_matches_iff (c : Char) (parts : List Regex)
    (s : List Char)
    (h : ∀ r ∈ parts, ∀ t, Regex.Matches (Regex.derivAux c r) t ↔
      Regex.Matches r (c :: t)) :
    Regex.Matches (.alt (Regex.derivConcatCandidates c parts)) s ↔
      Regex.ConcatMatches parts (c :: s) := by
  induction parts generalizing s with
  | nil =>
    simp [Regex.derivConcatCandidates, Regex.matches_alt_iff,
      Regex.ConcatMatches_nil_iff]
  | cons r rs ih =>
    have hhead := h r (by simp)
    have htail : ∀ x ∈ rs, ∀ t, Regex.Matches (Regex.derivAux c x) t ↔
        Regex.Matches x (c :: t) := fun x hx => h x (by simp [hx])
    have ihr := ih s htail
    simp only [Regex.derivConcatCandidates]
    have hhead_iff : Regex.Matches (.concat (Regex.derivAux c r :: rs)) s ↔
        ∃ u v, Regex.Matches r (c :: u) ∧ Regex.ConcatMatches rs v ∧ u ++ v = s := by
      rw [Regex.matches_concat_iff, Regex.ConcatMatches_cons_iff]
      constructor
      · rintro ⟨u, v, hu, hv, huv⟩
        exact ⟨u, v, (hhead u).mp hu, hv, huv⟩
      · rintro ⟨u, v, hu, hv, huv⟩
        exact ⟨u, v, (hhead u).mpr hu, hv, huv⟩
    by_cases hn : Regex.nullable r = true
    · simp only [hn, ite_true]
      rw [Regex.matches_alt_iff]
      have hmem : (∃ q, q ∈ Regex.concat (Regex.derivAux c r :: rs) ::
            Regex.derivConcatCandidates c rs ∧ Regex.Matches q s) ↔
          Regex.Matches (.concat (Regex.derivAux c r :: rs)) s ∨
            ∃ q, q ∈ Regex.derivConcatCandidates c rs ∧ Regex.Matches q s := by
        simp [List.mem_cons]
      rw [hmem, hhead_iff]
      have htailAlt : (∃ q, q ∈ Regex.derivConcatCandidates c rs ∧
          Regex.Matches q s) ↔ Regex.ConcatMatches rs (c :: s) := by
        rw [← Regex.matches_alt_iff]
        exact ihr
      rw [htailAlt, Regex.ConcatMatches_cons_char_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hn, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · have hnfalse : Regex.nullable r = false := by
        cases h : Regex.nullable r <;> simp_all
      simp only [hnfalse, Bool.false_eq_true, ite_false]
      rw [Regex.matches_alt_iff]
      have hsing : (∃ q, q ∈ [Regex.concat (Regex.derivAux c r :: rs)] ∧
          Regex.Matches q s) ↔ Regex.Matches (.concat (Regex.derivAux c r :: rs)) s := by
        simp
      rw [hsing, hhead_iff, Regex.ConcatMatches_cons_char_iff]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨hn', _⟩)
        · exact h
        · exact absurd hn' hn

theorem Regex.deriv_repeat_some_zero (body : Regex) (n : Nat) (hn : 0 < n)
    (c : Char) (s : List Char)
    (hbody : ∀ t, Regex.Matches (Regex.derivAux c body) t ↔
      Regex.Matches body (c :: t)) :
    Regex.Matches (.concat [Regex.derivAux c body, .repeat body 0 (some (n - 1))]) s ↔
      Regex.Matches (.repeat body 0 (some n)) (c :: s) := by
  rw [Regex.matches_concat_two_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨u, v, hdu, hv, huv⟩
    rw [Regex.matches_repeat_iff] at hv
    rcases hv with ⟨k, hk, hvk⟩
    refine ⟨k + 1, ⟨Nat.zero_le (k + 1), by rcases hk with ⟨_, hkn⟩; omega⟩, ?_⟩
    exact (Regex.matchesRepeat_cons_iff body k c s).mpr
      ⟨u, v, (hbody u).mp hdu, hvk, huv⟩
  · rintro ⟨K, hK, hmK⟩
    cases K with
    | zero =>
      have hnil := (Regex.MatchesRepeat_zero_iff body (c :: s)).mp hmK
      cases hnil
    | succ k =>
      rcases (Regex.matchesRepeat_cons_iff body k c s).mp hmK with ⟨u, v, hu, hvk, huv⟩
      refine ⟨u, v, (hbody u).mpr hu, ?_, huv⟩
      exact (Regex.matches_repeat_iff body 0 (some (n - 1)) v).mpr
        ⟨k, ⟨Nat.zero_le k, by rcases hK with ⟨_, hkn⟩; omega⟩, hvk⟩

theorem Regex.deriv_repeat_some_pos (body : Regex) (lo n : Nat) (hlo : 0 < lo)
    (hle : lo ≤ n) (c : Char) (s : List Char)
    (hbody : ∀ t, Regex.Matches (Regex.derivAux c body) t ↔
      Regex.Matches body (c :: t)) :
    Regex.Matches
      (.concat [Regex.derivAux c body, .repeat body (lo - 1) (some (n - 1))]) s ↔
      Regex.Matches (.repeat body lo (some n)) (c :: s) := by
  rw [Regex.matches_concat_two_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨u, v, hdu, hv, huv⟩
    rw [Regex.matches_repeat_iff] at hv
    rcases hv with ⟨k, hk, hvk⟩
    rcases hk with ⟨hklo, hkn⟩
    refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
    exact (Regex.matchesRepeat_cons_iff body k c s).mpr
      ⟨u, v, (hbody u).mp hdu, hvk, huv⟩
  · rintro ⟨K, hK, hmK⟩
    rcases hK with ⟨hKlo, hKn⟩
    cases K with
    | zero => omega
    | succ k =>
      rcases (Regex.matchesRepeat_cons_iff body k c s).mp hmK with ⟨u, v, hu, hvk, huv⟩
      refine ⟨u, v, (hbody u).mpr hu, ?_, huv⟩
      exact (Regex.matches_repeat_iff body (lo - 1) (some (n - 1)) v).mpr
        ⟨k, ⟨by omega, by omega⟩, hvk⟩

theorem Regex.deriv_repeat_none_zero (body : Regex) (c : Char) (s : List Char)
    (hbody : ∀ t, Regex.Matches (Regex.derivAux c body) t ↔
      Regex.Matches body (c :: t)) :
    Regex.Matches (.concat [Regex.derivAux c body, .repeat body 0 none]) s ↔
      Regex.Matches (.repeat body 0 none) (c :: s) := by
  rw [Regex.matches_concat_two_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨u, v, hdu, hv, huv⟩
    rw [Regex.matches_repeat_iff] at hv
    rcases hv with ⟨k, hk, hvk⟩
    refine ⟨k + 1, ⟨Nat.zero_le (k + 1), trivial⟩, ?_⟩
    exact (Regex.matchesRepeat_cons_iff body k c s).mpr
      ⟨u, v, (hbody u).mp hdu, hvk, huv⟩
  · rintro ⟨K, hK, hmK⟩
    cases K with
    | zero =>
      have hnil := (Regex.MatchesRepeat_zero_iff body (c :: s)).mp hmK
      cases hnil
    | succ k =>
      rcases (Regex.matchesRepeat_cons_iff body k c s).mp hmK with ⟨u, v, hu, hvk, huv⟩
      refine ⟨u, v, (hbody u).mpr hu, ?_, huv⟩
      exact (Regex.matches_repeat_iff body 0 none v).mpr ⟨k, ⟨Nat.zero_le k, trivial⟩, hvk⟩

theorem Regex.deriv_repeat_none_pos (body : Regex) (lo : Nat) (hlo : 0 < lo)
    (c : Char) (s : List Char)
    (hbody : ∀ t, Regex.Matches (Regex.derivAux c body) t ↔
      Regex.Matches body (c :: t)) :
    Regex.Matches (.concat [Regex.derivAux c body, .repeat body (lo - 1) none]) s ↔
      Regex.Matches (.repeat body lo none) (c :: s) := by
  rw [Regex.matches_concat_two_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨u, v, hdu, hv, huv⟩
    rw [Regex.matches_repeat_iff] at hv
    rcases hv with ⟨k, hk, hvk⟩
    refine ⟨k + 1, ⟨by rcases hk with ⟨hkl, _⟩; omega, trivial⟩, ?_⟩
    exact (Regex.matchesRepeat_cons_iff body k c s).mpr
      ⟨u, v, (hbody u).mp hdu, hvk, huv⟩
  · rintro ⟨K, hK, hmK⟩
    rcases hK with ⟨hKlo, _⟩
    cases K with
    | zero => omega
    | succ k =>
      rcases (Regex.matchesRepeat_cons_iff body k c s).mp hmK with ⟨u, v, hu, hvk, huv⟩
      refine ⟨u, v, (hbody u).mpr hu, ?_, huv⟩
      exact (Regex.matches_repeat_iff body (lo - 1) none v).mpr ⟨k, ⟨by omega, trivial⟩, hvk⟩

theorem Regex.derivAux_sound (c : Char) (whole : Regex) (s : List Char) :
    Regex.Matches (Regex.derivAux c whole) s ↔ Regex.Matches whole (c :: s) := by
  have h : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      (∀ s, Regex.Matches (Regex.derivAux c x) s ↔ Regex.Matches x (c :: s)) := by
    intro n
    induction n with
    | zero =>
      intro x hw s
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw s
      cases x with
      | empty =>
        simp [Regex.derivAux, Regex.matches_empty_false]
      | epsilon =>
        simp [Regex.derivAux, Regex.matches_empty_false, Regex.matches_epsilon_iff]
      | charClass ranges =>
        simp only [Regex.derivAux]
        by_cases hc : Regex.inRanges ranges c = true
        · simp only [hc, ite_true, Regex.matches_epsilon_iff, Regex.matches_charClass_iff]
          constructor
          · intro hw'
            subst hw'
            exact ⟨c, rfl, hc⟩
          · rintro ⟨d, hds, _⟩
            cases s with
            | nil => rfl
            | cons _ _ => cases hds
        · have hcf : Regex.inRanges ranges c = false := by
            cases hval : Regex.inRanges ranges c <;> simp_all
          simp only [hcf, Bool.false_eq_true, ite_false, Regex.matches_empty_false,
            false_iff, Regex.matches_charClass_iff]
          rintro ⟨d, hds, hd⟩
          cases s with
          | nil =>
            cases hds
            apply hc
            simpa using hd
          | cons _ _ => cases hds
      | concat parts =>
        have hsub : ∀ r ∈ parts, ∀ t,
            Regex.Matches (Regex.derivAux c r) t ↔ Regex.Matches r (c :: t) := by
          intro r hr t
          have hm := Regex.weight_mem_le_listWeight hr
          simp only [Regex.weight] at hw
          exact ih r (by omega) t
        simp only [Regex.derivAux]
        rw [Regex.derivConcatCandidates_matches_iff c parts s hsub]
        simp only [Regex.matches_concat_iff]
      | alt parts =>
        have hsub : ∀ r ∈ parts, ∀ t,
            Regex.Matches (Regex.derivAux c r) t ↔ Regex.Matches r (c :: t) := by
          intro r hr t
          have hm := Regex.weight_mem_le_listWeight hr
          simp only [Regex.weight] at hw
          exact ih r (by omega) t
        simp only [Regex.derivAux]
        rw [Regex.derivAltList_matches_iff c parts s hsub]
        simp only [Regex.matches_alt_iff]
      | «repeat» body lo hi =>
        have hbody : ∀ t,
            Regex.Matches (Regex.derivAux c body) t ↔ Regex.Matches body (c :: t) := by
          intro t
          have hwlt := Regex.weight_lt_repeat body lo hi
          exact ih body (by omega) t
        cases hi with
        | some n =>
          simp only [Regex.derivAux]
          split
          · rename_i hlt
            simp only [Regex.matches_empty_false, false_iff]
            intro hm
            rw [Regex.matches_repeat_iff] at hm
            rcases hm with ⟨k, hk, _⟩
            rcases hk with ⟨hlo, hkn⟩
            omega
          · rename_i hlt
            split
            · rename_i hn0
              subst n
              have hlo0 : lo = 0 := by omega
              simp only [Regex.matches_empty_false, false_iff]
              intro hm
              rw [Regex.matches_repeat_iff] at hm
              rcases hm with ⟨k, hk, hmk⟩
              rcases hk with ⟨hlo, hkn⟩
              have hk0 : k = 0 := by omega
              subst k
              have hnil := (Regex.MatchesRepeat_zero_iff body (c :: s)).mp hmk
              cases hnil
            · rename_i hn0
              split
              · rename_i hlo0
                rw [hlo0]
                exact Regex.deriv_repeat_some_zero body n (by omega) c s hbody
              · rename_i hlo0
                have hpos : 0 < lo := Nat.pos_of_ne_zero hlo0
                have hle : lo ≤ n := Nat.le_of_not_gt hlt
                exact Regex.deriv_repeat_some_pos body lo n hpos hle c s hbody
        | none =>
          simp only [Regex.derivAux]
          split
          · rename_i hlo0
            rw [hlo0]
            exact Regex.deriv_repeat_none_zero body c s hbody
          · rename_i hlo0
            have hpos : 0 < lo := Nat.pos_of_ne_zero hlo0
            exact Regex.deriv_repeat_none_pos body lo hpos c s hbody
  exact h (Regex.weight whole) whole (Nat.le_refl _) s

theorem Regex.deriv_sound (c : Char) (r : Regex) (s : List Char) :
    Regex.Matches (Regex.deriv c r) s ↔ Regex.Matches r (c :: s) := by
  simp only [Regex.deriv]
  rw [Regex.normalize_sound (Regex.derivAux c r) s]
  exact Regex.derivAux_sound c r s

theorem Regex.foldl_deriv_spec (s : List Char) (r : Regex) (t : List Char) :
    Regex.Matches (s.foldl (fun current c => Regex.deriv c current) r) t ↔
      Regex.Matches r (s ++ t) := by
  induction s generalizing r with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.cons_append]
    rw [ih (Regex.deriv c r)]
    exact Regex.deriv_sound c r (cs ++ t)

theorem Regex.matches_spec (r : Regex) (s : List Char) :
    Regex.matches r s = true ↔ Regex.Matches r s := by
  simp only [Regex.matches, Regex.nullable_spec]
  rw [Regex.foldl_deriv_spec s (Regex.normalize r) []]
  simp only [List.append_nil]
  exact Regex.normalize_sound r s

theorem Regex.matchesString_spec (r : Regex) (s : String) :
    Regex.matchesString r s = true ↔ Regex.Matches r s.toList := by
  simp only [Regex.matchesString, Regex.matches_spec]

theorem Regex.segmentRange_bounds {lo hi segLo segHi a b : Nat}
    (h : Regex.segmentRange lo hi segLo segHi = some (a, b)) :
    segLo ≤ a ∧ a ≤ b ∧ b ≤ segHi := by
  unfold Regex.segmentRange at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · cases h

theorem Regex.segmentCuts_sorted (segLo segHi : Nat) (ranges : List (Nat × Nat)) :
    (Regex.segmentCuts segLo segHi ranges).Pairwise (· ≤ ·) := by
  unfold Regex.segmentCuts
  dsimp only
  apply List.Pairwise.imp (R := fun a b => (decide (a ≤ b)) = true)
  · intro a b h
    exact of_decide_eq_true h
  · apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b
      by_cases h : a ≤ b
      · simp [h]
      · have h' : b ≤ a := Nat.le_of_not_le h
        simp [h']

theorem Regex.mem_segmentCuts_bounds (segLo segHi : Nat) (ranges : List (Nat × Nat))
    (hsegLo : segLo ≤ segHi + 1) {x : Nat}
    (hx : x ∈ Regex.segmentCuts segLo segHi ranges) :
    segLo ≤ x ∧ x ≤ segHi + 1 := by
  unfold Regex.segmentCuts at hx
  rw [List.mem_mergeSort] at hx
  simp only [List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨p, hp, hmem⟩
  · exact ⟨Nat.le_refl _, hsegLo⟩
  · exact ⟨hsegLo, Nat.le_refl _⟩
  · rcases List.mem_filterMap.mp hp with ⟨q, hq, hseg⟩
    have hb := Regex.segmentRange_bounds hseg
    simp only [List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨hb.1, by omega⟩
    · exact ⟨by omega, by omega⟩

theorem Regex.segmentCuts_contains_segLo (segLo segHi : Nat) (ranges : List (Nat × Nat)) :
    segLo ∈ Regex.segmentCuts segLo segHi ranges := by
  unfold Regex.segmentCuts
  dsimp only
  rw [List.mem_mergeSort]
  simp

theorem Regex.segmentCuts_contains_segHi1 (segLo segHi : Nat) (ranges : List (Nat × Nat)) :
    segHi + 1 ∈ Regex.segmentCuts segLo segHi ranges := by
  unfold Regex.segmentCuts
  dsimp only
  rw [List.mem_mergeSort]
  simp

theorem Regex.segmentCuts_contains_range_endpoints (segLo segHi : Nat)
    (ranges : List (Nat × Nat)) {lo hi a b : Nat}
    (hmem : (lo, hi) ∈ ranges)
    (hseg : Regex.segmentRange lo hi segLo segHi = some (a, b)) :
    a ∈ Regex.segmentCuts segLo segHi ranges ∧
      b + 1 ∈ Regex.segmentCuts segLo segHi ranges := by
  have hp' : (a, b) ∈ ranges.filterMap (fun p => Regex.segmentRange p.1 p.2 segLo segHi) := by
    exact List.mem_filterMap.mpr ⟨(lo, hi), hmem, by simpa using hseg⟩
  constructor <;> unfold Regex.segmentCuts <;> dsimp only <;> rw [List.mem_mergeSort]
  · simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr (Or.inr ⟨(a, b), hp', ?_⟩)
    simp
  · simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr (Or.inr ⟨(a, b), hp', ?_⟩)
    simp

theorem Regex.pairwise_head_le_mem {a : Nat} {l : List Nat}
    (h : (a :: l).Pairwise (· ≤ ·)) {x : Nat} (hx : x ∈ a :: l) : a ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact Nat.le_refl _
  · cases h with
    | cons hhead _ => exact hhead x hmem

theorem Regex.intervalsFromCuts_start_ge {b : Nat} {rest : List Nat}
    (hsort : (b :: rest).Pairwise (· ≤ ·)) {a c : Nat}
    (h : (a, c) ∈ Regex.intervalsFromCuts (b :: rest)) : b ≤ a := by
  induction rest generalizing b a c with
  | nil => cases h
  | cons d ds ih =>
    simp only [Regex.intervalsFromCuts] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact Nat.le_refl _
      · simp at h
    · cases hsort with
      | cons hhead htail =>
        have hd : d ≤ a := ih htail h
        exact Nat.le_trans (hhead d (by simp)) hd

theorem Regex.intervalsFromCuts_mem_adjacent {cuts : List Nat}
    (hsort : cuts.Pairwise (· ≤ ·)) {a c : Nat}
    (h : (a, c) ∈ Regex.intervalsFromCuts cuts) :
    a ≤ c ∧ a ∈ cuts ∧ c + 1 ∈ cuts ∧
      ∀ x ∈ cuts, a < x → c + 1 ≤ x := by
  induction cuts generalizing a c with
  | nil => simp [Regex.intervalsFromCuts] at h
  | cons x rest ih =>
    cases rest with
    | nil => simp [Regex.intervalsFromCuts] at h
    | cons y ys =>
      cases hsort with
      | cons hhead htail =>
        have hxy : x ≤ y := hhead y (by simp)
        by_cases hlt : x < y
        · simp only [Regex.intervalsFromCuts, hlt, ite_true] at h
          rcases List.mem_append.mp h with hh | ht
          · simp only [List.mem_singleton, Prod.mk.injEq] at hh
            have hax : a = x := hh.1
            have hcy : c = y - 1 := hh.2
            rw [hax, hcy]
            refine ⟨by omega, List.mem_cons_self, ?_, ?_⟩
            · have hy : y - 1 + 1 = y := by omega
              rw [hy]
              exact List.mem_cons_of_mem x List.mem_cons_self
            · intro z hz hzlt
              rcases List.mem_cons.mp hz with rfl | hz'
              · omega
              · have hyz : y ≤ z := Regex.pairwise_head_le_mem htail hz'
                omega
          · have hrec := ih htail ht
            refine ⟨hrec.1, List.mem_cons_of_mem x hrec.2.1,
              List.mem_cons_of_mem x hrec.2.2.1, ?_⟩
            intro z hz hzlt
            rcases List.mem_cons.mp hz with hzx | hz'
            · subst hzx
              have hy_le_a : y ≤ a := Regex.pairwise_head_le_mem htail hrec.2.1
              omega
            · exact hrec.2.2.2 z hz' hzlt
        · simp only [Regex.intervalsFromCuts, hlt, ite_false, List.nil_append] at h
          have hrec := ih htail h
          refine ⟨hrec.1, List.mem_cons_of_mem x hrec.2.1,
            List.mem_cons_of_mem x hrec.2.2.1, ?_⟩
          intro z hz hzlt
          rcases List.mem_cons.mp hz with hzx | hz'
          · have hx_le_y : x ≤ y := hhead y (by simp)
            have hy_le_a : y ≤ a := Regex.pairwise_head_le_mem htail hrec.2.1
            omega
          · exact hrec.2.2.2 z hz' hzlt

theorem Regex.intervalsFromCuts_cover (cuts : List Nat) (start finish n : Nat)
    (hsort : cuts.Pairwise (· ≤ ·))
    (hhead : cuts.head? = some start)
    (hend : cuts.getLast? = some finish)
    (hstart : start ≤ n) (hnend : n < finish) :
    ∃ iv : Nat × Nat,
      (iv ∈ Regex.intervalsFromCuts cuts ∧ iv.1 ≤ n ∧ n ≤ iv.2) ∧
      ∀ iv' : Nat × Nat,
        (iv' ∈ Regex.intervalsFromCuts cuts ∧ iv'.1 ≤ n ∧ n ≤ iv'.2) → iv' = iv := by
  induction cuts generalizing start finish n with
  | nil => simp at hhead
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hfin : finish = a := by simpa [List.getLast?] using hend.symm
      omega
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst start
      simp only [List.getLast?_cons_cons] at hend
      cases hsort with
      | cons hheadPair htail =>
        have hab : a ≤ b := hheadPair b (by simp)
        by_cases hlt : a < b
        · by_cases hn : n < b
          · refine ⟨(a, b - 1), ⟨?_, by omega, by omega⟩, ?_⟩
            · simp only [Regex.intervalsFromCuts, hlt, ite_true]
              exact List.mem_cons_self
            · rintro iv' ⟨hiv', hlo', hhi'⟩
              simp only [Regex.intervalsFromCuts, hlt, ite_true] at hiv'
              rcases List.mem_cons.mp hiv' with hheadiv | htailmem
              · simpa using hheadiv
              · have hstart_tail := Regex.intervalsFromCuts_start_ge htail htailmem
                omega
          · have hnge : b ≤ n := Nat.le_of_not_gt hn
            have hex := ih b finish n htail (by simp) hend hnge hnend
            rcases hex with ⟨iv, hiv, huniq⟩
            refine ⟨iv, ⟨?_, hiv.2.1, hiv.2.2⟩, ?_⟩
            · simp only [Regex.intervalsFromCuts, hlt, ite_true]
              exact List.mem_cons_of_mem (a, b - 1) hiv.1
            · intro iv' hiv'
              simp only [Regex.intervalsFromCuts, hlt, ite_true] at hiv'
              rcases List.mem_cons.mp hiv'.1 with hheadiv | htailiv
              · rw [hheadiv] at hiv'
                omega
              · exact huniq iv' ⟨htailiv, hiv'.2⟩
        · have heq : a = b := by omega
          subst b
          have hnorm : Regex.intervalsFromCuts (a :: a :: bs) =
              Regex.intervalsFromCuts (a :: bs) := by
            simp only [Regex.intervalsFromCuts]
            simp
          have hres := ih a finish n htail (by simp) hend (by omega) hnend
          simpa [hnorm] using hres

/-! ## 状態と状態の正規化 -/

structure RegexState where
  pos : List Regex
  neg : List Regex
  deriving DecidableEq, Repr

instance : BEq RegexState := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq RegexState where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq]

def RegexState.Violated (st : RegexState) (s : List Char) : Prop :=
  (∀ r ∈ st.pos, Regex.Matches r s) ∧ (∀ r ∈ st.neg, ¬ Regex.Matches r s)

def Regex.normalizeListSorted (rs : List Regex) : List Regex :=
  let normalized := (rs.map Regex.normalize).mergeSort Regex.leCompare
  normalized.eraseDups

def Regex.normalizeState (st : RegexState) : RegexState :=
  let pos := Regex.normalizeListSorted st.pos
  let neg := (Regex.normalizeListSorted st.neg).filter (fun r => r != .empty)
  if pos.any (fun r => r == .empty) then ⟨[.empty], []⟩ else ⟨pos, neg⟩

def Regex.initialState (pos neg : List Regex) : RegexState :=
  Regex.normalizeState ⟨pos, neg⟩

def Regex.derivState (c : Char) (st : RegexState) : RegexState :=
  Regex.normalizeState ⟨st.pos.map (Regex.deriv c), st.neg.map (Regex.deriv c)⟩

theorem Regex.normalizeListSorted_mem_iff (rs : List Regex) (r : Regex) :
    r ∈ Regex.normalizeListSorted rs ↔ ∃ q ∈ rs, Regex.normalize q = r := by
  simp only [Regex.normalizeListSorted, List.mem_eraseDups, List.mem_mergeSort,
    List.mem_map]

theorem Regex.normalizeListSorted_all_matches_iff (rs : List Regex) (s : List Char) :
    (∀ r ∈ Regex.normalizeListSorted rs, Regex.Matches r s) ↔
      ∀ q ∈ rs, Regex.Matches q s := by
  constructor
  · intro h q hq
    have hmem : Regex.normalize q ∈ Regex.normalizeListSorted rs :=
      (Regex.normalizeListSorted_mem_iff rs _).mpr ⟨q, hq, rfl⟩
    exact (Regex.normalize_sound q s).mp (h _ hmem)
  · intro h r hr
    rcases (Regex.normalizeListSorted_mem_iff rs r).mp hr with ⟨q, hq, rfl⟩
    exact (Regex.normalize_sound q s).mpr (h q hq)

theorem Regex.normalizeListSorted_neg_matches_iff (rs : List Regex) (s : List Char) :
    (∀ r ∈ (Regex.normalizeListSorted rs).filter (fun r => r != .empty),
        ¬ Regex.Matches r s) ↔
      ∀ q ∈ rs, ¬ Regex.Matches q s := by
  constructor
  · intro h q hq hmq
    have hnorm_mem : Regex.normalize q ∈ Regex.normalizeListSorted rs :=
      (Regex.normalizeListSorted_mem_iff rs _).mpr ⟨q, hq, rfl⟩
    have hnorm_match : Regex.Matches (Regex.normalize q) s :=
      (Regex.normalize_sound q s).mpr hmq
    by_cases hempty : Regex.normalize q = .empty
    · rw [hempty] at hnorm_match
      cases hnorm_match
    · have hb : (Regex.normalize q != .empty) = true :=
        (Regex.bne_empty_iff _).mpr hempty
      have hf : Regex.normalize q ∈
          (Regex.normalizeListSorted rs).filter (fun r => r != .empty) :=
        List.mem_filter.mpr ⟨hnorm_mem, by simpa using hb⟩
      exact h _ hf hnorm_match
  · intro h r hr hmr
    rcases List.mem_filter.mp hr with ⟨hmem, _⟩
    rcases (Regex.normalizeListSorted_mem_iff rs r).mp hmem with ⟨q, hq, rfl⟩
    exact h q hq ((Regex.normalize_sound q s).mp hmr)

theorem Regex.normalizeState_violated_iff (st : RegexState) (s : List Char) :
    (Regex.normalizeState st).Violated s ↔ st.Violated s := by
  unfold Regex.normalizeState
  dsimp only
  by_cases hdead : (Regex.normalizeListSorted st.pos).any (fun r => r == .empty) = true
  · simp only [hdead, ite_true]
    constructor
    · intro h
      exact False.elim (Regex.matches_empty_false s (h.1 .empty (by simp)))
    · intro h
      rcases List.any_eq_true.mp hdead with ⟨r, hr, hbeq⟩
      have hre : r = .empty := (Regex.beq_empty_iff r).mp hbeq
      subst hre
      have hall := (Regex.normalizeListSorted_all_matches_iff st.pos s).mpr h.1
      exfalso
      exact Regex.matches_empty_false s (hall .empty hr)
  · have hdead' : (Regex.normalizeListSorted st.pos).any (fun r => r == .empty) = false := by
      cases h : (Regex.normalizeListSorted st.pos).any (fun r => r == .empty) <;> simp_all
    simp only [hdead', Bool.false_eq_true, ite_false]
    have hpos := Regex.normalizeListSorted_all_matches_iff st.pos s
    have hneg := Regex.normalizeListSorted_neg_matches_iff st.neg s
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hpos.mp hp, hneg.mp hn⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hpos.mpr hp, hneg.mpr hn⟩

theorem Regex.derivState_violated_iff (c : Char) (st : RegexState) (s : List Char) :
    (Regex.derivState c st).Violated s ↔ st.Violated (c :: s) := by
  unfold Regex.derivState
  rw [Regex.normalizeState_violated_iff]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have h := hp (Regex.deriv c r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact (Regex.deriv_sound c r s).mp h
    · intro hm
      have h : Regex.Matches (Regex.deriv c r) s :=
        (Regex.deriv_sound c r s).mpr hm
      exact hn (Regex.deriv c r) (List.mem_map.mpr ⟨r, hr, rfl⟩) h
  · rintro ⟨hp, hn⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact (Regex.deriv_sound c r s).mpr (hp r hr)
    · rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      intro hm
      exact hn r hr ((Regex.deriv_sound c r s).mp hm)

def RegexState.bad (st : RegexState) : Bool :=
  st.pos.all Regex.nullable && st.neg.all (fun r => !Regex.nullable r)

theorem RegexState.bad_iff (st : RegexState) : st.bad = true ↔ st.Violated [] := by
  unfold RegexState.bad RegexState.Violated
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun r hr => (Regex.nullable_spec r).mp (hp r hr), fun r hr => ?_⟩
    have hnot : Regex.nullable r = false := by
      cases h : Regex.nullable r <;> simp_all
    intro hm
    have ht := (Regex.nullable_spec r).mpr hm
    rw [hnot] at ht
    cases ht
  · rintro ⟨hp, hn⟩
    refine ⟨fun r hr => (Regex.nullable_spec r).mpr (hp r hr), fun r hr => ?_⟩
    cases h : Regex.nullable r with
    | false => rfl
    | true =>
      exact absurd ((Regex.nullable_spec r).mp h) (hn r hr)

theorem Regex.char_toNat_range (c : Char) :
    c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat ≤ 0x10FFFF) := by
  have h := c.valid
  change (c.val < (0xD800 : UInt32) ∨
    ((0xDFFF : UInt32) < c.val ∧ c.val < (0x110000 : UInt32))) at h
  have h' : c.val.toNat < 0xD800 ∨
      (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000) := by
    rcases h with h | ⟨h1, h2⟩
    · left
      exact (UInt32.lt_iff_toNat_lt).mp h
    · right
      constructor
      · exact (UInt32.lt_iff_toNat_lt).mp h1
      · exact (UInt32.lt_iff_toNat_lt).mp h2
  change c.val.toNat < 0xD800 ∨ (0xE000 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x10FFFF)
  omega

theorem Regex.getLast?_append_singleton (l : List Nat) (x : Nat) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append]
    have hne : as ++ [x] ≠ [] := by simp
    rw [List.getLast?_cons_of_ne_nil hne]
    exact ih

theorem Regex.pairwise_last_ge_mem {cuts : List Nat} {x : Nat}
    (hsort : cuts.Pairwise (· ≤ ·)) (hlast : cuts.getLast? = some x)
    {y : Nat} (hy : y ∈ cuts) : y ≤ x := by
  rcases List.getLast?_eq_some_iff.mp hlast with ⟨ys, rfl⟩
  induction ys with
  | nil =>
    simp only [List.nil_append, List.mem_singleton] at hy
    subst hy
    exact Nat.le_refl _
  | cons a as ih =>
    simp only [List.cons_append] at hsort hy
    cases hsort with
    | cons hhead htail =>
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hhead x (by simp)
      · exact ih htail (Regex.getLast?_append_singleton as x) hmem

theorem Regex.segmentCuts_head (segLo segHi : Nat) (ranges : List (Nat × Nat))
    (hle : segLo ≤ segHi + 1) :
    (Regex.segmentCuts segLo segHi ranges).head? = some segLo := by
  have hmem := Regex.segmentCuts_contains_segLo segLo segHi ranges
  have hsort := Regex.segmentCuts_sorted segLo segHi ranges
  cases hcuts : Regex.segmentCuts segLo segHi ranges with
  | nil => rw [hcuts] at hmem; cases hmem
  | cons h t =>
    rw [hcuts] at hsort hmem
    simp only [List.head?_cons, Option.some.injEq]
    have hh_mem : h ∈ Regex.segmentCuts segLo segHi ranges := by
      rw [hcuts]
      exact List.mem_cons_self
    have hhead_le : h ≤ segLo := Regex.pairwise_head_le_mem hsort hmem
    have hle_head : segLo ≤ h :=
      (Regex.mem_segmentCuts_bounds segLo segHi ranges hle hh_mem).1
    exact Nat.le_antisymm hhead_le hle_head

theorem Regex.segmentCuts_last (segLo segHi : Nat) (ranges : List (Nat × Nat))
    (hle : segLo ≤ segHi + 1) :
    (Regex.segmentCuts segLo segHi ranges).getLast? = some (segHi + 1) := by
  have hmem := Regex.segmentCuts_contains_segHi1 segLo segHi ranges
  have hsort := Regex.segmentCuts_sorted segLo segHi ranges
  cases hlast : (Regex.segmentCuts segLo segHi ranges).getLast? with
  | none =>
    have hnil : Regex.segmentCuts segLo segHi ranges = [] :=
      List.getLast?_eq_none_iff.mp hlast
    rw [hnil] at hmem
    cases hmem
  | some x =>
    have hxmem : x ∈ Regex.segmentCuts segLo segHi ranges := by
      rcases List.getLast?_eq_some_iff.mp hlast with ⟨ys, hcut⟩
      rw [hcut]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hx_le : x ≤ segHi + 1 :=
      (Regex.mem_segmentCuts_bounds segLo segHi ranges hle hxmem).2
    have hle_x : segHi + 1 ≤ x :=
      Regex.pairwise_last_ge_mem hsort hlast hmem
    have hx : x = segHi + 1 := Nat.le_antisymm hx_le hle_x
    exact congrArg (fun y => some y) hx

theorem Regex.segmentPartition_mem_bounds (segLo segHi : Nat) (hle : segLo ≤ segHi + 1)
    (ranges : List (Nat × Nat)) {iv : Nat × Nat}
    (hiv : iv ∈ Regex.segmentPartition segLo segHi ranges) :
    segLo ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ segHi := by
  have hsort := Regex.segmentCuts_sorted segLo segHi ranges
  have hadj := Regex.intervalsFromCuts_mem_adjacent hsort hiv
  have hboundsLeft := (Regex.mem_segmentCuts_bounds segLo segHi ranges
    hle hadj.2.1).1
  have hboundsRight := (Regex.mem_segmentCuts_bounds segLo segHi ranges
    hle hadj.2.2.1).2
  refine ⟨hboundsLeft, hadj.1, by omega⟩

theorem Regex.segmentPartition_cover (segLo segHi : Nat) (hle : segLo ≤ segHi + 1)
    (ranges : List (Nat × Nat)) {n : Nat}
    (hnlo : segLo ≤ n) (hnhi : n ≤ segHi) :
    ∃ iv : Nat × Nat,
      (iv ∈ Regex.segmentPartition segLo segHi ranges ∧ iv.1 ≤ n ∧ n ≤ iv.2) ∧
      ∀ iv' : Nat × Nat,
        (iv' ∈ Regex.segmentPartition segLo segHi ranges ∧ iv'.1 ≤ n ∧ n ≤ iv'.2) →
          iv' = iv := by
  have hsort := Regex.segmentCuts_sorted segLo segHi ranges
  have hhead := Regex.segmentCuts_head segLo segHi ranges hle
  have hlast := Regex.segmentCuts_last segLo segHi ranges hle
  exact Regex.intervalsFromCuts_cover (Regex.segmentCuts segLo segHi ranges)
    segLo (segHi + 1) n hsort hhead hlast hnlo (by omega)

theorem Regex.statePartition_cover (pos neg : List Regex) (c : Char) :
    ∃ iv : Nat × Nat,
      (iv ∈ Regex.statePartition pos neg ∧ iv.1 ≤ c.toNat ∧ c.toNat ≤ iv.2) ∧
      ∀ iv' : Nat × Nat,
        (iv' ∈ Regex.statePartition pos neg ∧ iv'.1 ≤ c.toNat ∧ c.toNat ≤ iv'.2) →
          iv' = iv := by
  have hcr := Regex.char_toNat_range c
  have hseg1 : (0 : Nat) ≤ 0xD7FF + 1 := by omega
  have hseg2 : 0xE000 ≤ 0x10FFFF + 1 := by omega
  unfold Regex.statePartition
  dsimp only
  rcases hcr with hlow | ⟨hhigh1, hhigh2⟩
  · have hres := Regex.segmentPartition_cover 0 0xD7FF hseg1
      (Regex.stateRanges pos neg) (n := c.toNat) (Nat.zero_le _) (by omega)
    rcases hres with ⟨iv, hiv, huniq⟩
    refine ⟨iv, ⟨List.mem_append.mpr (Or.inl hiv.1), hiv.2.1, hiv.2.2⟩, ?_⟩
    intro iv' hiv'
    rcases List.mem_append.mp hiv'.1 with hleft | hright
    · exact huniq iv' ⟨hleft, hiv'.2.1, hiv'.2.2⟩
    · have hb := Regex.segmentPartition_mem_bounds 0xE000 0x10FFFF
        (by omega) (Regex.stateRanges pos neg) hright
      omega
  · have hres := Regex.segmentPartition_cover 0xE000 0x10FFFF hseg2
      (Regex.stateRanges pos neg) (n := c.toNat) hhigh1 (by omega)
    rcases hres with ⟨iv, hiv, huniq⟩
    refine ⟨iv, ⟨List.mem_append.mpr (Or.inr hiv.1), hiv.2.1, hiv.2.2⟩, ?_⟩
    intro iv' hiv'
    rcases List.mem_append.mp hiv'.1 with hleft | hright
    · have hb := Regex.segmentPartition_mem_bounds 0 0xD7FF
        (by omega) (Regex.stateRanges pos neg) hleft
      omega
    · exact huniq iv' ⟨hright, hiv'.2.1, hiv'.2.2⟩

theorem Regex.rangeContains_iff_segmentRange_some {lo hi segLo segHi a b n : Nat}
    (hlo : segLo ≤ n) (hhi : n ≤ segHi)
    (hseg : Regex.segmentRange lo hi segLo segHi = some (a, b)) :
    (lo ≤ n ∧ n ≤ hi) ↔ (a ≤ n ∧ n ≤ b) := by
  unfold Regex.segmentRange at hseg
  dsimp only at hseg
  by_cases hc : max lo segLo ≤ min hi segHi
  · rw [if_pos hc] at hseg
    cases hseg
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.max_le.mpr ⟨h1, hlo⟩, Nat.le_min.mpr ⟨h2, hhi⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.le_trans (Nat.le_max_left lo segLo) h1,
        Nat.le_trans h2 (Nat.min_le_left hi segHi)⟩
  · rw [if_neg hc] at hseg
    cases hseg

theorem Regex.not_rangeContains_of_segmentRange_none {lo hi segLo segHi n : Nat}
    (hlo : segLo ≤ n) (hhi : n ≤ segHi)
    (hseg : Regex.segmentRange lo hi segLo segHi = none) :
    ¬ (lo ≤ n ∧ n ≤ hi) := by
  unfold Regex.segmentRange at hseg
  dsimp only at hseg
  by_cases hc : max lo segLo ≤ min hi segHi
  · rw [if_pos hc] at hseg
    cases hseg
  · rw [if_neg hc] at hseg
    intro hmem
    apply hc
    exact Nat.max_le.mpr
      ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, Nat.le_min.mpr ⟨by omega, by omega⟩⟩

theorem Regex.rangeContains_const_on_segment (segLo segHi : Nat)
    (_hsegLo : segLo ≤ segHi + 1) (ranges : List (Nat × Nat))
    {iv : Nat × Nat} (hiv : iv ∈ Regex.segmentPartition segLo segHi ranges)
    {c1 c2 : Char}
    (hc1 : iv.1 ≤ c1.toNat ∧ c1.toNat ≤ iv.2)
    (hc2 : iv.1 ≤ c2.toNat ∧ c2.toNat ≤ iv.2)
    (hs1 : segLo ≤ c1.toNat ∧ c1.toNat ≤ segHi)
    (hs2 : segLo ≤ c2.toNat ∧ c2.toNat ≤ segHi)
    {lo hi : Nat} (hmem : (lo, hi) ∈ ranges) :
    (lo ≤ c1.toNat ∧ c1.toNat ≤ hi) ↔ (lo ≤ c2.toNat ∧ c2.toNat ≤ hi) := by
  have hsort := Regex.segmentCuts_sorted segLo segHi ranges
  have hadj := Regex.intervalsFromCuts_mem_adjacent hsort hiv
  have ha_le_b : iv.1 ≤ iv.2 := hadj.1
  have ha_cuts : iv.1 ∈ Regex.segmentCuts segLo segHi ranges := hadj.2.1
  have hb_cuts : iv.2 + 1 ∈ Regex.segmentCuts segLo segHi ranges := hadj.2.2.1
  have hno : ∀ x ∈ Regex.segmentCuts segLo segHi ranges,
      iv.1 < x → iv.2 + 1 ≤ x := hadj.2.2.2
  cases hrange : Regex.segmentRange lo hi segLo segHi with
  | none =>
    have h1 := Regex.not_rangeContains_of_segmentRange_none hs1.1 hs1.2 hrange
    have h2 := Regex.not_rangeContains_of_segmentRange_none hs2.1 hs2.2 hrange
    constructor
    · intro h; exact False.elim (h1 h)
    · intro h; exact False.elim (h2 h)
  | some ab =>
    rcases ab with ⟨p, q⟩
    have hcuts := Regex.segmentCuts_contains_range_endpoints segLo segHi ranges hmem hrange
    have h1 := Regex.rangeContains_iff_segmentRange_some hs1.1 hs1.2 hrange
    have h2 := Regex.rangeContains_iff_segmentRange_some hs2.1 hs2.2 hrange
    have hp_iff : (p ≤ c1.toNat) ↔ (p ≤ c2.toNat) := by
      have hpc1 : (p ≤ c1.toNat) ↔ p ≤ iv.1 := by
        constructor
        · intro hp
          by_cases hle : p ≤ iv.1
          · exact hle
          · have hlt : iv.1 < p := by omega
            have := hno p hcuts.1 hlt
            omega
        · intro hpa; omega
      have hpc2 : (p ≤ c2.toNat) ↔ p ≤ iv.1 := by
        constructor
        · intro hp
          by_cases hle : p ≤ iv.1
          · exact hle
          · have hlt : iv.1 < p := by omega
            have := hno p hcuts.1 hlt
            omega
        · intro hpa; omega
      exact hpc1.trans hpc2.symm
    have hq_iff : (c1.toNat ≤ q) ↔ (c2.toNat ≤ q) := by
      have hqc1 : (c1.toNat ≤ q) ↔ iv.2 ≤ q := by
        constructor
        · intro hq
          by_cases hle : iv.2 ≤ q
          · exact hle
          · have hlt : q < iv.2 := by omega
            have hq1 : q + 1 ≤ iv.1 := by
              by_cases hgt : iv.1 < q + 1
              · have := hno (q + 1) hcuts.2 hgt
                omega
              · omega
            omega
        · intro hle; omega
      have hqc2 : (c2.toNat ≤ q) ↔ iv.2 ≤ q := by
        constructor
        · intro hq
          by_cases hle : iv.2 ≤ q
          · exact hle
          · have hlt : q < iv.2 := by omega
            have hq1 : q + 1 ≤ iv.1 := by
              by_cases hgt : iv.1 < q + 1
              · have := hno (q + 1) hcuts.2 hgt
                omega
              · omega
            omega
        · intro hle; omega
      exact hqc1.trans hqc2.symm
    exact h1.trans ((and_congr hp_iff hq_iff).trans h2.symm)

theorem Regex.any_eq_of_pointwise {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem Regex.inRanges_eq_of_const (ranges : List (Nat × Nat)) {c1 c2 : Char}
    (h : ∀ p ∈ ranges,
      (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔ (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2)) :
    Regex.inRanges ranges c1 = Regex.inRanges ranges c2 := by
  unfold Regex.inRanges
  apply Regex.any_eq_of_pointwise
  intro p hp
  exact decide_eq_decide.mpr (h p hp)

theorem Regex.mem_rangeListList_of_mem {parts : List Regex} {r : Regex}
    (hr : r ∈ parts) {p : Nat × Nat} (hp : p ∈ Regex.rangeList r) :
    p ∈ Regex.rangeListList parts := by
  induction parts with
  | nil => cases hr
  | cons a as ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · simp only [Regex.rangeListList, List.mem_append]
      exact Or.inl hp
    · simp only [Regex.rangeListList, List.mem_append]
      exact Or.inr (ih hmem)

theorem Regex.mem_rangeList_concat {parts : List Regex} {r : Regex}
    (hr : r ∈ parts) {p : Nat × Nat} (hp : p ∈ Regex.rangeList r) :
    p ∈ Regex.rangeList (.concat parts) := by
  simpa only [Regex.rangeList] using Regex.mem_rangeListList_of_mem hr hp

theorem Regex.mem_rangeList_alt {parts : List Regex} {r : Regex}
    (hr : r ∈ parts) {p : Nat × Nat} (hp : p ∈ Regex.rangeList r) :
    p ∈ Regex.rangeList (.alt parts) := by
  simpa only [Regex.rangeList] using Regex.mem_rangeListList_of_mem hr hp

theorem Regex.mem_rangeList_repeat (body : Regex) (lo : Nat) (hi : Option Nat)
    {p : Nat × Nat} (hp : p ∈ Regex.rangeList body) :
    p ∈ Regex.rangeList (.repeat body lo hi) := by
  simpa only [Regex.rangeList] using hp

theorem Regex.derivAltList_char_const (c1 c2 : Char) (parts : List Regex)
    (h : ∀ r ∈ parts, Regex.derivAux c1 r = Regex.derivAux c2 r) :
    Regex.derivAltList c1 parts = Regex.derivAltList c2 parts := by
  induction parts with
  | nil => simp [Regex.derivAltList]
  | cons r rs ih =>
    have hhead := h r (by simp)
    have htail : ∀ x ∈ rs, Regex.derivAux c1 x = Regex.derivAux c2 x :=
      fun x hx => h x (by simp [hx])
    simp only [Regex.derivAltList]
    rw [hhead, ih htail]

theorem Regex.derivConcatCandidates_char_const (c1 c2 : Char) (parts : List Regex)
    (h : ∀ r ∈ parts, Regex.derivAux c1 r = Regex.derivAux c2 r) :
    Regex.derivConcatCandidates c1 parts = Regex.derivConcatCandidates c2 parts := by
  induction parts with
  | nil => simp [Regex.derivConcatCandidates]
  | cons r rs ih =>
    have hhead := h r (by simp)
    have htail : ∀ x ∈ rs, Regex.derivAux c1 x = Regex.derivAux c2 x :=
      fun x hx => h x (by simp [hx])
    have hir := ih htail
    simp only [Regex.derivConcatCandidates]
    rw [hhead]
    by_cases hn : Regex.nullable r = true
    · simp only [hn, ite_true]
      rw [hir]
    · have hnf : Regex.nullable r = false := by
        cases h : Regex.nullable r <;> simp_all
      simp only [hnf, Bool.false_eq_true, ite_false]

theorem Regex.derivAux_char_const (c1 c2 : Char) (whole : Regex)
    (h : ∀ p ∈ Regex.rangeList whole,
      (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
        (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2)) :
    Regex.derivAux c1 whole = Regex.derivAux c2 whole := by
  have key : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      (∀ p ∈ Regex.rangeList x,
        (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
          (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2)) →
      Regex.derivAux c1 x = Regex.derivAux c2 x := by
    intro n
    induction n with
    | zero =>
      intro x hw _
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw hx
      cases x with
      | empty => simp [Regex.derivAux]
      | epsilon => simp [Regex.derivAux]
      | charClass rs =>
        have hconst : ∀ p ∈ rs,
            (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
              (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2) := by
          intro p hp
          exact hx p (by simpa [Regex.rangeList] using hp)
        have heq : Regex.inRanges rs c1 = Regex.inRanges rs c2 :=
          Regex.inRanges_eq_of_const rs hconst
        simp only [Regex.derivAux, heq]
      | concat parts =>
        simp only [Regex.weight] at hw
        have hsub : ∀ r ∈ parts, Regex.derivAux c1 r = Regex.derivAux c2 r := by
          intro r hr
          have hcond : ∀ p ∈ Regex.rangeList r,
              (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
                (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2) := by
            intro p hp
            exact hx p (Regex.mem_rangeList_concat hr hp)
          have hm := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) hcond
        have hlist := Regex.derivConcatCandidates_char_const c1 c2 parts hsub
        simp only [Regex.derivAux, hlist]
      | alt parts =>
        simp only [Regex.weight] at hw
        have hsub : ∀ r ∈ parts, Regex.derivAux c1 r = Regex.derivAux c2 r := by
          intro r hr
          have hcond : ∀ p ∈ Regex.rangeList r,
              (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
                (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2) := by
            intro p hp
            exact hx p (Regex.mem_rangeList_alt hr hp)
          have hm := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) hcond
        have hlist := Regex.derivAltList_char_const c1 c2 parts hsub
        simp only [Regex.derivAux, hlist]
      | «repeat» body lo hi =>
        have hcond : ∀ p ∈ Regex.rangeList body,
            (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
              (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2) := by
          intro p hp
          exact hx p (Regex.mem_rangeList_repeat body lo hi hp)
        have hbody := ih body (by
          have := Regex.weight_lt_repeat body lo hi
          omega) hcond
        cases hi with
        | none =>
          simp only [Regex.derivAux]
          by_cases hlo : lo = 0
          · simp only [hlo, ite_true, hbody]
          · simp only [hlo, ite_false, hbody]
        | some n =>
          simp only [Regex.derivAux]
          by_cases hlt : n < lo
          · simp only [hlt, ite_true]
          · simp only [hlt, ite_false]
            by_cases hn0 : n = 0
            · simp only [hn0, ite_true]
            · simp only [hn0, ite_false]
              by_cases hlo : lo = 0
              · simp only [hlo, ite_true, hbody]
              · simp only [hlo, ite_false, hbody]
  exact key (Regex.weight whole) whole (Nat.le_refl _) h

theorem Regex.map_eq_of_mem {α β : Type} (l : List α) (f g : α → β)
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem Regex.nat_isValidChar_of_scalar {n : Nat}
    (hn : n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF)) : n.isValidChar := by
  change n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)
  omega

theorem Regex.char_ofNat_toNat {n : Nat}
    (hn : n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF)) :
    (Char.ofNat n).toNat = n := by
  have hv := Regex.nat_isValidChar_of_scalar hn
  unfold Char.ofNat
  rw [dif_pos hv]
  simp only [Char.toNat, Char.ofNatAux]
  exact UInt32.toNat_ofNatLT

theorem Regex.intervalChar_toNat (pos neg : List Regex) {iv : Nat × Nat}
    (hiv : iv ∈ Regex.statePartition pos neg) :
    (Regex.intervalChar iv).toNat = iv.1 := by
  apply Regex.char_ofNat_toNat
  unfold Regex.statePartition at hiv
  rcases List.mem_append.mp hiv with hleft | hright
  · have hb := Regex.segmentPartition_mem_bounds 0 0xD7FF (by omega)
      (Regex.stateRanges pos neg) hleft
    omega
  · have hb := Regex.segmentPartition_mem_bounds 0xE000 0x10FFFF (by omega)
      (Regex.stateRanges pos neg) hright
    omega

theorem Regex.derivState_char_const (st : RegexState) {iv : Nat × Nat}
    (hiv : iv ∈ Regex.statePartition st.pos st.neg)
    {c1 c2 : Char}
    (hc1 : iv.1 ≤ c1.toNat ∧ c1.toNat ≤ iv.2)
    (hc2 : iv.1 ≤ c2.toNat ∧ c2.toNat ≤ iv.2) :
    Regex.derivState c1 st = Regex.derivState c2 st := by
  have hrange : ∀ (r : Regex), (r ∈ st.pos ∨ r ∈ st.neg) →
      ∀ p ∈ Regex.rangeList r,
        (p.1 ≤ c1.toNat ∧ c1.toNat ≤ p.2) ↔
          (p.1 ≤ c2.toNat ∧ c2.toNat ≤ p.2) := by
    intro r hr p hp
    have hpmem : p ∈ Regex.stateRanges st.pos st.neg := by
      unfold Regex.stateRanges
      apply List.mem_flatMap.mpr
      refine ⟨r, ?_, hp⟩
      rcases hr with hpos | hneg
      · exact List.mem_append.mpr (Or.inl hpos)
      · exact List.mem_append.mpr (Or.inr hneg)
    unfold Regex.statePartition at hiv
    rcases List.mem_append.mp hiv with hleft | hright
    · have hb := Regex.segmentPartition_mem_bounds 0 0xD7FF (by omega)
        (Regex.stateRanges st.pos st.neg) hleft
      have hs1 : 0 ≤ c1.toNat ∧ c1.toNat ≤ 0xD7FF := by omega
      have hs2 : 0 ≤ c2.toNat ∧ c2.toNat ≤ 0xD7FF := by omega
      exact Regex.rangeContains_const_on_segment 0 0xD7FF (by omega)
        (Regex.stateRanges st.pos st.neg) hleft hc1 hc2 hs1 hs2 hpmem
    · have hb := Regex.segmentPartition_mem_bounds 0xE000 0x10FFFF (by omega)
        (Regex.stateRanges st.pos st.neg) hright
      have hs1 : 0xE000 ≤ c1.toNat ∧ c1.toNat ≤ 0x10FFFF := by omega
      have hs2 : 0xE000 ≤ c2.toNat ∧ c2.toNat ≤ 0x10FFFF := by omega
      exact Regex.rangeContains_const_on_segment 0xE000 0x10FFFF (by omega)
        (Regex.stateRanges st.pos st.neg) hright hc1 hc2 hs1 hs2 hpmem
  have hpos : st.pos.map (Regex.deriv c1) = st.pos.map (Regex.deriv c2) := by
    apply Regex.map_eq_of_mem
    intro r hr
    have hcond := hrange r (Or.inl hr)
    have haux := Regex.derivAux_char_const c1 c2 r hcond
    simp only [Regex.deriv, haux]
  have hneg : st.neg.map (Regex.deriv c1) = st.neg.map (Regex.deriv c2) := by
    apply Regex.map_eq_of_mem
    intro r hr
    have hcond := hrange r (Or.inr hr)
    have haux := Regex.derivAux_char_const c1 c2 r hcond
    simp only [Regex.deriv, haux]
  simp only [Regex.derivState, hpos, hneg]

/-! ## 証人の検査と健全性 -/

theorem Regex.intervalChar_in_interval (pos neg : List Regex) {iv : Nat × Nat}
    (hiv : iv ∈ Regex.statePartition pos neg) :
    iv.1 ≤ (Regex.intervalChar iv).toNat ∧ (Regex.intervalChar iv).toNat ≤ iv.2 := by
  have hto := Regex.intervalChar_toNat pos neg hiv
  have hbounds : iv.1 ≤ iv.2 := by
    unfold Regex.statePartition at hiv
    rcases List.mem_append.mp hiv with hleft | hright
    · exact (Regex.segmentPartition_mem_bounds 0 0xD7FF (by omega)
        (Regex.stateRanges pos neg) hleft).2.1
    · exact (Regex.segmentPartition_mem_bounds 0xE000 0x10FFFF (by omega)
        (Regex.stateRanges pos neg) hright).2.1
  rw [hto]
  exact ⟨Nat.le_refl _, hbounds⟩

theorem RegexState.beq_eq_true_iff (a b : RegexState) : (a == b) = true ↔ a = b := by
  change decide (a = b) = true ↔ a = b
  simp

def Regex.checkWitness (pos neg : List Regex) (witness : List RegexState) : Bool :=
  let states := witness.map Regex.normalizeState
  let start := Regex.initialState pos neg
  states.any (fun st => st == start) &&
    states.all (fun st =>
      !st.bad &&
        (Regex.statePartition st.pos st.neg).all (fun iv =>
          states.any (fun st' => st' == Regex.derivState (Regex.intervalChar iv) st)))

theorem Regex.checkWitness_start_mem {pos neg : List Regex} {witness : List RegexState}
    (h : Regex.checkWitness pos neg witness = true) :
    Regex.initialState pos neg ∈ witness.map Regex.normalizeState := by
  unfold Regex.checkWitness at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  rcases List.any_eq_true.mp h.1 with ⟨st, hst, hbeq⟩
  have heq := (RegexState.beq_eq_true_iff st (Regex.initialState pos neg)).mp hbeq
  rw [← heq]
  exact hst

theorem Regex.checkWitness_not_bad {pos neg : List Regex} {witness : List RegexState}
    (h : Regex.checkWitness pos neg witness = true)
    {st : RegexState} (hst : st ∈ witness.map Regex.normalizeState) :
    st.bad = false := by
  unfold Regex.checkWitness at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 st hst
  rw [Bool.and_eq_true] at hall
  cases hb : st.bad with
  | false => rfl
  | true =>
    rw [hb] at hall
    simp at hall

theorem Regex.checkWitness_closure {pos neg : List Regex} {witness : List RegexState}
    (h : Regex.checkWitness pos neg witness = true)
    {st : RegexState} (hst : st ∈ witness.map Regex.normalizeState)
    {iv : Nat × Nat} (hiv : iv ∈ Regex.statePartition st.pos st.neg) :
    Regex.derivState (Regex.intervalChar iv) st ∈ witness.map Regex.normalizeState := by
  unfold Regex.checkWitness at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 st hst
  rw [Bool.and_eq_true] at hall
  have hclosure := List.all_eq_true.mp hall.2 iv hiv
  rcases List.any_eq_true.mp hclosure with ⟨st', hst', hbeq⟩
  have heq := (RegexState.beq_eq_true_iff st' (Regex.derivState (Regex.intervalChar iv) st)).mp hbeq
  rw [← heq]
  exact hst'

theorem Regex.checkWitness_sound {pos neg : List Regex} {witness : List RegexState}
    (h : Regex.checkWitness pos neg witness = true) :
    ¬ ∃ s : List Char,
      (∀ r ∈ pos, Regex.Matches r s) ∧ (∀ r ∈ neg, ¬ Regex.Matches r s) := by
  intro hex
  rcases hex with ⟨s, hs⟩
  have hstartMem := Regex.checkWitness_start_mem h
  have hstartViol : (Regex.initialState pos neg).Violated s :=
    (Regex.normalizeState_violated_iff ⟨pos, neg⟩ s).mpr hs
  have noViol : ∀ (rest : List Char) (st : RegexState),
      st ∈ witness.map Regex.normalizeState → st.Violated rest → False := by
    intro rest
    induction rest with
    | nil =>
      intro st hst hv
      have hbadFalse := Regex.checkWitness_not_bad h hst
      have hbadTrue := (RegexState.bad_iff st).mpr hv
      rw [hbadFalse] at hbadTrue
      cases hbadTrue
    | cons c rest ih =>
      intro st hst hv
      rcases Regex.statePartition_cover st.pos st.neg c with ⟨iv, hiv, _huniq⟩
      have hivmem : iv ∈ Regex.statePartition st.pos st.neg := hiv.1
      have hcIn : iv.1 ≤ c.toNat ∧ c.toNat ≤ iv.2 := hiv.2
      have hreprMem := Regex.checkWitness_closure h hst hivmem
      have hreprIn := Regex.intervalChar_in_interval st.pos st.neg hivmem
      have heq := Regex.derivState_char_const st hivmem hreprIn hcIn
      have hderivMem : Regex.derivState c st ∈ witness.map Regex.normalizeState := by
        rw [← heq]
        exact hreprMem
      have hderivViol : (Regex.derivState c st).Violated rest :=
        (Regex.derivState_violated_iff c st rest).mpr hv
      exact ih (Regex.derivState c st) hderivMem hderivViol
  exact noViol s (Regex.initialState pos neg) hstartMem hstartViol

/-! ## 長さの界 -/

def Regex.rangeHasScalar (p : Nat × Nat) : Bool :=
  decide (p.1 ≤ p.2) &&
    (decide (p.1 ≤ 0xD7FF) || (decide (0xE000 ≤ p.2) && decide (p.1 ≤ 0x10FFFF)))

def Regex.classHasScalar (rs : List (Nat × Nat)) : Bool :=
  rs.any Regex.rangeHasScalar

theorem Regex.rangeHasScalar_iff (p : Nat × Nat) :
    Regex.rangeHasScalar p = true ↔
      ∃ c : Char, p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 := by
  unfold Regex.rangeHasScalar
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hab, h1 | ⟨h2, h3⟩⟩
    · -- p.1 ≤ p.2, p.1 ≤ D7FF
      have hscalar : p.1 < 0xD800 ∨ (0xE000 ≤ p.1 ∧ p.1 ≤ 0x10FFFF) := by
        left; omega
      refine ⟨Char.ofNat p.1, ?_, ?_⟩
      · rw [Regex.char_ofNat_toNat hscalar]
        exact Nat.le_refl _
      · rw [Regex.char_ofNat_toNat hscalar]
        exact hab
    · -- p.1 ≤ 10FFFF, E000 ≤ p.2
      let hn : Nat := max p.1 0xE000
      have hmax1 : p.1 ≤ hn := Nat.le_max_left p.1 0xE000
      have hmax2 : 0xE000 ≤ hn := Nat.le_max_right p.1 0xE000
      have hmax3 : hn ≤ 0x10FFFF := Nat.max_le.mpr ⟨h3, by omega⟩
      have hmaxle : hn ≤ p.2 := Nat.max_le.mpr ⟨hab, h2⟩
      have hscalar : hn < 0xD800 ∨ (0xE000 ≤ hn ∧ hn ≤ 0x10FFFF) := by
        right; exact ⟨hmax2, hmax3⟩
      refine ⟨Char.ofNat hn, ?_, ?_⟩
      · rw [Regex.char_ofNat_toNat hscalar]
        exact hmax1
      · rw [Regex.char_ofNat_toNat hscalar]
        exact hmaxle
  · rintro ⟨c, hlo, hhi⟩
    have hcr := Regex.char_toNat_range c
    refine ⟨by omega, ?_⟩
    rcases hcr with hlow | ⟨hhigh1, hhigh2⟩
    · left; omega
    · right; omega

theorem Regex.classHasScalar_iff (rs : List (Nat × Nat)) :
    Regex.classHasScalar rs = true ↔
      ∃ c : Char, Regex.inRanges rs c = true := by
  unfold Regex.classHasScalar Regex.inRanges
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hscalar⟩
    rcases (Regex.rangeHasScalar_iff p).mp hscalar with ⟨c, hlo, hhi⟩
    exact ⟨c, List.any_eq_true.mpr ⟨p, hp, by simpa using decide_eq_true (show p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 from ⟨hlo, hhi⟩)⟩⟩
  · rintro ⟨c, hc⟩
    rcases List.any_eq_true.mp hc with ⟨p, hp, hmem⟩
    have hcond : p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 := of_decide_eq_true hmem
    exact ⟨p, hp, (Regex.rangeHasScalar_iff p).mpr ⟨c, hcond.1, hcond.2⟩⟩

def Regex.combineUpper (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

def Regex.concatLength : List (Option (Nat × Option Nat)) → Option (Nat × Option Nat)
  | [] => some (0, some 0)
  | none :: _ => none
  | some (lo, hi) :: rest =>
      match Regex.concatLength rest with
      | none => none
      | some (lo', hi') => some (lo + lo', Regex.combineUpper hi hi')

def Regex.altLength : List (Option (Nat × Option Nat)) → Option (Nat × Option Nat)
  | [] => none
  | none :: rest => Regex.altLength rest
  | some (lo, hi) :: rest =>
      match Regex.altLength rest with
      | none => some (lo, hi)
      | some (lo', hi') =>
          some (min lo lo', match hi, hi' with
            | some a, some b => some (max a b)
            | _, _ => none)

def Regex.repeatUpperSome (bHi : Option Nat) (n : Nat) : Option Nat :=
  match bHi with
  | some m => some (m * n)
  | none => none

def Regex.repeatUpperNone (bHi : Option Nat) : Option Nat :=
  match bHi with
  | some 0 => some 0
  | _ => none

def Regex.repeatLength (body : Option (Nat × Option Nat)) (lo : Nat) (hi : Option Nat) :
    Option (Nat × Option Nat) :=
  match body with
  | none =>
      if lo = 0 then some (0, some 0) else none
  | some (bLo, bHi) =>
      match hi with
      | some n =>
          if n < lo then none
          else
            some (bLo * lo, Regex.repeatUpperSome bHi n)
      | none =>
          some (bLo * lo, Regex.repeatUpperNone bHi)

mutual
  def Regex.lengthBounds (r : Regex) : Option (Nat × Option Nat) :=
    match r with
    | .empty => none
    | .epsilon => some (0, some 0)
    | .charClass rs =>
        if Regex.classHasScalar rs then some (1, some 1) else none
    | .concat parts => Regex.concatLength (Regex.lengthBoundsList parts)
    | .alt parts => Regex.altLength (Regex.lengthBoundsList parts)
    | .repeat body lo hi => Regex.repeatLength (Regex.lengthBounds body) lo hi
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.lengthBoundsList (parts : List Regex) :
      List (Option (Nat × Option Nat)) :=
    match parts with
    | [] => []
    | r :: rs => Regex.lengthBounds r :: Regex.lengthBoundsList rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end


inductive Regex.ListBounds : List (Option (Nat × Option Nat)) → List Nat → Prop where
  | nil : Regex.ListBounds [] []
  | cons {lo : Nat} {bh : Option Nat} {bs : List (Option (Nat × Option Nat))}
      {n : Nat} {ns : List Nat}
      (hlo : lo ≤ n) (hhi : ∀ k, bh = some k → n ≤ k)
      (hrest : Regex.ListBounds bs ns) :
      Regex.ListBounds (some (lo, bh) :: bs) (n :: ns)

theorem Regex.concatLength_sound (bs : List (Option (Nat × Option Nat)))
    {lens : List Nat} {lo : Nat} {hi : Option Nat}
    (h : Regex.concatLength bs = some (lo, hi))
    (hlen : Regex.ListBounds bs lens) :
    lo ≤ lens.sum ∧ ∀ n, hi = some n → lens.sum ≤ n := by
  induction bs generalizing lens lo hi with
  | nil =>
    cases lens with
    | nil =>
      simp only [Regex.concatLength, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hsum : ([] : List Nat).sum = 0 := rfl
      rw [hsum]
      constructor
      · exact Nat.zero_le 0
      · intro n hn
        cases hn
        exact Nat.zero_le 0
    | cons _ _ => cases hlen
  | cons b bs ih =>
    cases b with
    | none => simp [Regex.concatLength] at h
    | some p =>
      rcases p with ⟨l0, h0⟩
      cases lens with
      | nil => cases hlen
      | cons n ns =>
        cases hlen with
        | cons hlo hhi hrest =>
          cases hrestLen : Regex.concatLength bs with
          | none =>
            simp only [Regex.concatLength, hrestLen] at h
            cases h
          | some restPair =>
            rcases restPair with ⟨lo', hi'⟩
            simp only [Regex.concatLength, hrestLen, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨hloeq, hhieq⟩
            have ihb := ih hrestLen hrest
            constructor
            · rw [← hloeq]
              simp only [List.sum_cons]
              omega
            · intro k hik
              rw [← hhieq] at hik
              unfold Regex.combineUpper at hik
              cases h0 with
              | none => simp at hik
              | some a =>
                cases hi' with
                | none => simp at hik
                | some b =>
                  simp only [Option.some.injEq] at hik
                  have hna := hhi a rfl
                  have hnb := ihb.2 b rfl
                  simp only [List.sum_cons]
                  omega

theorem Regex.altLength_none_iff (bs : List (Option (Nat × Option Nat))) :
    Regex.altLength bs = none ↔ ∀ l h, some (l, h) ∉ bs := by
  induction bs with
  | nil => simp [Regex.altLength]
  | cons b rest ih =>
    cases b with
    | none =>
      simp only [Regex.altLength]
      simpa [List.mem_cons] using ih
    | some p =>
      rcases p with ⟨l, h⟩
      have hleft : Regex.altLength (some (l, h) :: rest) ≠ none := by
        cases hrest : Regex.altLength rest with
        | none => simp [Regex.altLength, hrest]
        | some q => simp [Regex.altLength, hrest]
      have hright : ¬ (∀ l' h', some (l', h') ∉ some (l, h) :: rest) := by
        intro hall
        exact hall l h (by simp)
      constructor
      · intro heq
        exact absurd heq hleft
      · intro hall
        exact absurd hall hright

theorem Regex.altLength_sound (bs : List (Option (Nat × Option Nat)))
    {lo : Nat} {hi : Option Nat} (h : Regex.altLength bs = some (lo, hi))
    {b : Option (Nat × Option Nat)} (hb : b ∈ bs)
    {bl : Nat} {bh : Option Nat} (hbv : b = some (bl, bh))
    {n : Nat} (hn : bl ≤ n ∧ ∀ k, bh = some k → n ≤ k) :
    lo ≤ n ∧ ∀ k, hi = some k → n ≤ k := by
  induction bs generalizing lo hi b bl bh n with
  | nil => cases hb
  | cons first rest ih =>
    rcases List.mem_cons.mp hb with hfirst | hmem
    · subst hfirst
      rw [hbv] at h
      simp only [Regex.altLength] at h
      cases hrest : Regex.altLength rest with
      | none =>
        simp only [hrest] at h
        cases h
        exact hn
      | some p =>
        rcases p with ⟨lo', hi'⟩
        simp only [hrest] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hlo, hhi⟩
        constructor
        · rw [← hlo]
          exact Nat.le_trans (Nat.min_le_left _ _) hn.1
        · intro k hik
          rw [← hhi] at hik
          cases bh with
          | none => simp at hik
          | some m =>
            cases hi' with
            | none => simp at hik
            | some q =>
              simp only [Option.some.injEq] at hik
              have hnm := hn.2 m rfl
              omega
    · cases first with
      | none =>
        have hrest : Regex.altLength rest = some (lo, hi) := by
          simpa [Regex.altLength] using h
        exact ih hrest hmem hbv hn
      | some p =>
        rcases p with ⟨l0, h0⟩
        simp only [Regex.altLength] at h
        cases hrest : Regex.altLength rest with
        | none =>
          have hnone := Regex.altLength_none_iff rest |>.mp hrest
          have hmemSome : some (bl, bh) ∈ rest := by
            rw [← hbv]; exact hmem
          exact False.elim (hnone bl bh hmemSome)
        | some q =>
          rcases q with ⟨lo', hi'⟩
          simp only [hrest] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hlo, hhi⟩
          have ihb := ih hrest hmem hbv hn
          constructor
          · rw [← hlo]
            exact Nat.le_trans (Nat.min_le_right _ _) ihb.1
          · intro k hik
            rw [← hhi] at hik
            cases h0 with
            | none => simp at hik
            | some a =>
              cases hi' with
              | none => simp at hik
              | some q2 =>
                simp only [Option.some.injEq] at hik
                have hnq := ihb.2 q2 rfl
                omega

theorem Regex.lengthBoundsList_mem (parts : List Regex) {r : Regex} (hr : r ∈ parts) :
    Regex.lengthBounds r ∈ Regex.lengthBoundsList parts := by
  induction parts with
  | nil => cases hr
  | cons a as ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · simp [Regex.lengthBoundsList]
    · simp only [Regex.lengthBoundsList, List.mem_cons]
      exact Or.inr (ih hmem)

theorem Regex.concatLength_some_of_listBounds {bs : List (Option (Nat × Option Nat))}
    {lens : List Nat} (h : Regex.ListBounds bs lens) :
    ∃ lo hi, Regex.concatLength bs = some (lo, hi) := by
  induction bs generalizing lens with
  | nil =>
    cases h
    exact ⟨0, some 0, rfl⟩
  | cons b bs ih =>
    cases b with
    | none => cases h
    | some p =>
      rcases p with ⟨l, bh⟩
      cases lens with
      | nil => cases h
      | cons n ns =>
        cases h with
        | cons hlo hhi hrest =>
          rcases ih hrest with ⟨lo', hi', hrestSome⟩
          refine ⟨l + lo', Regex.combineUpper bh hi', ?_⟩
          simp only [Regex.concatLength, hrestSome]

theorem Regex.ConcatMatches_lengthBounds (parts : List Regex) (s : List Char)
    (hm : Regex.ConcatMatches parts s)
    (hpart : ∀ r ∈ parts, ∀ t, Regex.Matches r t →
      ∃ lo hi, Regex.lengthBounds r = some (lo, hi) ∧
        lo ≤ t.length ∧ ∀ n, hi = some n → t.length ≤ n) :
    ∃ lens : List Nat,
      lens.sum = s.length ∧ Regex.ListBounds (Regex.lengthBoundsList parts) lens := by
  induction parts generalizing s with
  | nil =>
    have hs : s = [] := Regex.ConcatMatches_nil hm
    subst hs
    refine ⟨[], rfl, ?_⟩
    simpa [Regex.lengthBoundsList] using Regex.ListBounds.nil
  | cons r rs ih =>
    rw [Regex.ConcatMatches_cons_iff] at hm
    rcases hm with ⟨u, v, hu, hrest, huv⟩
    rcases hpart r (by simp) u hu with ⟨lo, hi, hlb, hlo, hhi⟩
    have htailpart : ∀ x ∈ rs, ∀ t, Regex.Matches x t →
        ∃ l h, Regex.lengthBounds x = some (l, h) ∧
          l ≤ t.length ∧ ∀ n, h = some n → t.length ≤ n :=
      fun x hx => hpart x (by simp [hx])
    rcases ih v hrest htailpart with ⟨lens, hsum, hbounds⟩
    refine ⟨u.length :: lens, ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      rw [← huv, List.length_append]
    · simp only [Regex.lengthBoundsList, hlb]
      exact Regex.ListBounds.cons hlo hhi hbounds

theorem Regex.MatchesRepeat_length_bounds (r : Regex) (bl : Nat) (bh : Option Nat)
    (hbound : ∀ t, Regex.Matches r t →
      bl ≤ t.length ∧ ∀ n, bh = some n → t.length ≤ n)
    (k : Nat) (s : List Char) (hm : Regex.MatchesRepeat r k s) :
    k * bl ≤ s.length ∧ ∀ n, bh = some n → s.length ≤ k * n := by
  induction k generalizing s with
  | zero =>
    have hs := (Regex.MatchesRepeat_zero_iff r s).mp hm
    subst hs
    constructor
    · simp
    · intro n hn
      simp
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff] at hm
    rcases hm with ⟨u, v, hu, hv, huv⟩
    have huB := hbound u hu
    have hvB := ih v hv
    constructor
    · rw [← huv, List.length_append, Nat.succ_mul]
      omega
    · intro n hn
      rw [← huv, List.length_append, Nat.succ_mul]
      have := huB.2 n hn
      have := hvB.2 n hn
      omega

theorem Regex.MatchesRepeat_none_impossible {r : Regex}
    (hno : ∀ t, ¬ Regex.Matches r t) (k : Nat) (s : List Char)
    (hm : Regex.MatchesRepeat r k s) : k = 0 ∧ s = [] := by
  cases k with
  | zero => exact ⟨rfl, (Regex.MatchesRepeat_zero_iff r s).mp hm⟩
  | succ k =>
    rw [Regex.MatchesRepeat_succ_iff] at hm
    rcases hm with ⟨u, v, hu, _, _⟩
    exact False.elim (hno u hu)

theorem Regex.repeatLength_body_none (lo : Nat) (hi : Option Nat) (hlo : lo = 0) :
    Regex.repeatLength none lo hi = some (0, some 0) := by
  unfold Regex.repeatLength
  simp [hlo]

theorem Regex.repeatLength_body_some_some (bLo : Nat) (bHi : Option Nat)
    (lo n : Nat) (hlt : ¬ n < lo) :
    Regex.repeatLength (some (bLo, bHi)) lo (some n) =
      some (bLo * lo, Regex.repeatUpperSome bHi n) := by
  unfold Regex.repeatLength
  simp [hlt]

theorem Regex.repeatLength_body_some_none (bLo : Nat) (bHi : Option Nat) (lo : Nat) :
    Regex.repeatLength (some (bLo, bHi)) lo none =
      some (bLo * lo, Regex.repeatUpperNone bHi) := by
  unfold Regex.repeatLength
  rfl

theorem Regex.lengthBounds_sound_all (r : Regex) (s : List Char)
    (hm : Regex.Matches r s) :
    ∃ lo hi, Regex.lengthBounds r = some (lo, hi) ∧
      lo ≤ s.length ∧ ∀ n, hi = some n → s.length ≤ n := by
  have key : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      ∀ s, Regex.Matches x s →
        ∃ lo hi, Regex.lengthBounds x = some (lo, hi) ∧
          lo ≤ s.length ∧ ∀ k, hi = some k → s.length ≤ k := by
    intro n
    induction n with
    | zero =>
      intro x hw s _
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw s hmx
      cases x with
      | empty => cases hmx
      | epsilon =>
        rw [Regex.matches_epsilon_iff] at hmx
        subst hmx
        refine ⟨0, some 0, ?_, by simp, ?_⟩
        · simp [Regex.lengthBounds]
        · intro k hk
          cases hk
          simp
      | charClass rs =>
        rw [Regex.matches_charClass_iff] at hmx
        rcases hmx with ⟨c, rfl, hc⟩
        have hcls := (Regex.classHasScalar_iff rs).mpr ⟨c, hc⟩
        refine ⟨1, some 1, ?_, by simp, ?_⟩
        · simp [Regex.lengthBounds, hcls]
        · intro k hk
          cases hk
          simp
      | concat parts =>
        simp only [Regex.weight] at hw
        rw [Regex.matches_concat_iff] at hmx
        have hpart : ∀ r ∈ parts, ∀ t, Regex.Matches r t →
            ∃ lo hi, Regex.lengthBounds r = some (lo, hi) ∧
              lo ≤ t.length ∧ ∀ n, hi = some n → t.length ≤ n := by
          intro r hr t hmt
          have hlr := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) t hmt
        rcases Regex.ConcatMatches_lengthBounds parts s hmx hpart with
          ⟨lens, hsum, hbounds⟩
        rcases Regex.concatLength_some_of_listBounds hbounds with ⟨lo, hi, hsome⟩
        refine ⟨lo, hi, ?_, ?_, ?_⟩
        · simp only [Regex.lengthBounds, hsome]
        · have hsnd := Regex.concatLength_sound (Regex.lengthBoundsList parts)
            hsome hbounds
          rw [hsum] at hsnd
          exact hsnd.1
        · intro k hk
          have hsnd := Regex.concatLength_sound (Regex.lengthBoundsList parts) hsome hbounds
          rw [hsum] at hsnd
          exact hsnd.2 k hk
      | alt parts =>
        simp only [Regex.weight] at hw
        rw [Regex.matches_alt_iff] at hmx
        rcases hmx with ⟨r, hr, hmr⟩
        have hlr := Regex.weight_mem_le_listWeight hr
        rcases ih r (by omega) s hmr with ⟨l, h, hlb, hlo, hhi⟩
        have hmem := Regex.lengthBoundsList_mem parts hr
        rw [hlb] at hmem
        cases hres : Regex.altLength (Regex.lengthBoundsList parts) with
        | none =>
          have := (Regex.altLength_none_iff _).mp hres l h hmem
          exact False.elim this
        | some p =>
          rcases p with ⟨lo, hi⟩
          have hbounds := Regex.altLength_sound (Regex.lengthBoundsList parts)
            hres hmem (b := some (l, h)) (bl := l) (bh := h) rfl ⟨hlo, hhi⟩
          refine ⟨lo, hi, ?_, hbounds.1, hbounds.2⟩
          simp only [Regex.lengthBounds, hres]
      | «repeat» body lo hi =>
        have hwlt := Regex.weight_lt_repeat body lo hi
        rw [Regex.matches_repeat_iff] at hmx
        rcases hmx with ⟨k, hk, hmk⟩
        cases hbl : Regex.lengthBounds body with
        | none =>
          have hno : ∀ t, ¬ Regex.Matches body t := by
            intro t hmt
            rcases ih body (by omega) t hmt with ⟨lo', hi', hsome, _, _⟩
            rw [hbl] at hsome
            cases hsome
          rcases Regex.MatchesRepeat_none_impossible hno k s hmk with ⟨rfl, rfl⟩
          have hlo0 : lo = 0 := by
            rcases hk with ⟨hlo, _⟩
            omega
          refine ⟨0, some 0, ?_, by simp, ?_⟩
          · simp only [Regex.lengthBounds, hbl, Regex.repeatLength_body_none lo hi hlo0]
          · intro nn hnn
            cases hnn
            simp
        | some p =>
          rcases p with ⟨bLo, bHi⟩
          have hbodyB : ∀ t, Regex.Matches body t →
              bLo ≤ t.length ∧ ∀ nn, bHi = some nn → t.length ≤ nn := by
            intro t hmt
            rcases ih body (by omega) t hmt with ⟨lo', hi', hsome, hlo, hhi⟩
            rw [hbl] at hsome
            cases hsome
            exact ⟨hlo, hhi⟩
          have hmrep := Regex.MatchesRepeat_length_bounds body bLo bHi hbodyB k s hmk
          cases hi with
          | some n =>
            by_cases hlt : n < lo
            · exfalso
              rcases hk with ⟨hlo, hkn⟩
              omega
            · have hsome := Regex.repeatLength_body_some_some bLo bHi lo n hlt
              refine ⟨bLo * lo, Regex.repeatUpperSome bHi n, ?_, ?_, ?_⟩
              · simp only [Regex.lengthBounds, hbl, hsome]
              · rw [Nat.mul_comm bLo lo]
                have hklo : lo ≤ k := hk.1
                have hmono : lo * bLo ≤ k * bLo := Nat.mul_le_mul_right bLo hklo
                exact Nat.le_trans hmono hmrep.1
              · intro nn hnn
                unfold Regex.repeatUpperSome at hnn
                cases bHi with
                | none => simp at hnn
                | some m =>
                  simp only [Option.some.injEq] at hnn
                  subst nn
                  have hkn : k ≤ n := hk.2
                  have hmono : k * m ≤ n * m := Nat.mul_le_mul_right m hkn
                  rw [Nat.mul_comm m n]
                  exact Nat.le_trans (hmrep.2 m rfl) hmono
          | none =>
            have hsome := Regex.repeatLength_body_some_none bLo bHi lo
            refine ⟨bLo * lo, Regex.repeatUpperNone bHi, ?_, ?_, ?_⟩
            · simp only [Regex.lengthBounds, hbl, hsome]
            · rw [Nat.mul_comm bLo lo]
              have hklo : lo ≤ k := hk.1
              have hmono : lo * bLo ≤ k * bLo := Nat.mul_le_mul_right bLo hklo
              exact Nat.le_trans hmono hmrep.1
            · intro nn hnn
              unfold Regex.repeatUpperNone at hnn
              cases bHi with
              | none => cases hnn
              | some m =>
                cases m with
                | zero =>
                  cases hnn
                  have hzero := hmrep.2 0 rfl
                  simpa using hzero
                | succ m' => cases hnn
  exact key (Regex.weight r) r (Nat.le_refl _) s hm

theorem Regex.lengthBounds_sound (r : Regex) (s : List Char)
    (hm : Regex.Matches r s) {lo : Nat} {hi : Option Nat}
    (hb : Regex.lengthBounds r = some (lo, hi)) :
    lo ≤ s.length ∧ ∀ n, hi = some n → s.length ≤ n := by
  rcases Regex.lengthBounds_sound_all r s hm with ⟨lo', hi', hb', hlo, hhi⟩
  rw [hb] at hb'
  cases hb'
  exact ⟨hlo, hhi⟩

/-! ## 文字の範囲 -/

def Regex.rangeScalarMin (p : Nat × Nat) : Option Nat :=
  if p.1 ≤ min p.2 0xD7FF then some p.1
  else if max p.1 0xE000 ≤ min p.2 0x10FFFF then some (max p.1 0xE000)
  else none

def Regex.rangeScalarMax (p : Nat × Nat) : Option Nat :=
  if max p.1 0xE000 ≤ min p.2 0x10FFFF then some (min p.2 0x10FFFF)
  else if p.1 ≤ min p.2 0xD7FF then some (min p.2 0xD7FF)
  else none

def Regex.rangeWithin (p : Nat × Nat) (loN hiN : Nat) : Bool :=
  match Regex.rangeScalarMin p, Regex.rangeScalarMax p with
  | some mn, some mx => decide (loN ≤ mn) && decide (mx ≤ hiN)
  | _, _ => true

theorem Regex.rangeScalarMin_spec {p : Nat × Nat} {c : Char}
    (hc : p.1 ≤ c.toNat ∧ c.toNat ≤ p.2) :
    ∃ mn : Nat, Regex.rangeScalarMin p = some mn ∧ mn ≤ c.toNat := by
  have hcr := Regex.char_toNat_range c
  unfold Regex.rangeScalarMin
  by_cases hfirst : p.1 ≤ min p.2 0xD7FF
  · rw [ite_eq_left hfirst]
    exact ⟨p.1, rfl, hc.1⟩
  · rw [ite_eq_right hfirst]
    have hcond : max p.1 0xE000 ≤ min p.2 0x10FFFF := by
      rcases hcr with hlow | ⟨hhigh1, hhigh2⟩
      · have hp1 : p.1 ≤ 0xD7FF := by omega
        have hmin : p.1 ≤ min p.2 0xD7FF := Nat.le_min.mpr ⟨by omega, hp1⟩
        exact False.elim (hfirst hmin)
      · have h1 : p.1 ≤ 0x10FFFF := by omega
        have h2 : 0xE000 ≤ p.2 := by omega
        exact Nat.max_le.mpr
          ⟨Nat.le_min.mpr ⟨by omega, by omega⟩,
            Nat.le_min.mpr ⟨by omega, by omega⟩⟩
    rw [ite_eq_left hcond]
    exact ⟨max p.1 0xE000, rfl, by omega⟩

theorem Regex.rangeScalarMax_spec {p : Nat × Nat} {c : Char}
    (hc : p.1 ≤ c.toNat ∧ c.toNat ≤ p.2) :
    ∃ mx : Nat, Regex.rangeScalarMax p = some mx ∧ c.toNat ≤ mx := by
  have hcr := Regex.char_toNat_range c
  unfold Regex.rangeScalarMax
  by_cases hfirst : max p.1 0xE000 ≤ min p.2 0x10FFFF
  · rw [ite_eq_left hfirst]
    refine ⟨min p.2 0x10FFFF, rfl, Nat.le_min.mpr ⟨hc.2, ?_⟩⟩
    rcases hcr with hlow | ⟨hhigh1, hhigh2⟩ <;> omega
  · rw [ite_eq_right hfirst]
    have hlow : c.toNat ≤ 0xD7FF := by
      rcases hcr with hlow | ⟨hhigh1, hhigh2⟩
      · omega
      · exfalso
        exact hfirst (Nat.max_le.mpr
          ⟨Nat.le_min.mpr ⟨by omega, by omega⟩,
            Nat.le_min.mpr ⟨by omega, by omega⟩⟩)
    have hcond : p.1 ≤ min p.2 0xD7FF := Nat.le_min.mpr ⟨by omega, by omega⟩
    rw [ite_eq_left hcond]
    exact ⟨min p.2 0xD7FF, rfl, Nat.le_min.mpr ⟨hc.2, hlow⟩⟩

theorem Regex.rangeScalarMin_char {p : Nat × Nat} {mn : Nat}
    (h : Regex.rangeScalarMin p = some mn) :
    ∃ c : Char, c.toNat = mn ∧ p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 := by
  unfold Regex.rangeScalarMin at h
  by_cases hfirst : p.1 ≤ min p.2 0xD7FF
  · rw [ite_eq_left hfirst] at h
    cases h
    have hp2 : p.1 ≤ p.2 := Nat.le_trans hfirst (Nat.min_le_left _ _)
    have hscalar : p.1 < 0xD800 ∨ (0xE000 ≤ p.1 ∧ p.1 ≤ 0x10FFFF) := by
      left; have := Nat.le_trans hfirst (Nat.min_le_right _ _); omega
    refine ⟨Char.ofNat p.1, Regex.char_ofNat_toNat hscalar, ?_⟩
    rw [Regex.char_ofNat_toNat hscalar]
    exact ⟨Nat.le_refl _, hp2⟩
  · rw [ite_eq_right hfirst] at h
    by_cases hsecond : max p.1 0xE000 ≤ min p.2 0x10FFFF
    · rw [ite_eq_left hsecond] at h
      cases h
      have hmax1 : p.1 ≤ max p.1 0xE000 := Nat.le_max_left _ _
      have hmax2 : 0xE000 ≤ max p.1 0xE000 := Nat.le_max_right _ _
      have hmax3 : max p.1 0xE000 ≤ 0x10FFFF :=
        Nat.le_trans hsecond (Nat.min_le_right _ _)
      have hmax4 : max p.1 0xE000 ≤ p.2 :=
        Nat.le_trans hsecond (Nat.min_le_left _ _)
      have hscalar : max p.1 0xE000 < 0xD800 ∨
          (0xE000 ≤ max p.1 0xE000 ∧ max p.1 0xE000 ≤ 0x10FFFF) :=
        Or.inr ⟨hmax2, hmax3⟩
      refine ⟨Char.ofNat (max p.1 0xE000), Regex.char_ofNat_toNat hscalar, ?_⟩
      rw [Regex.char_ofNat_toNat hscalar]
      exact ⟨hmax1, hmax4⟩
    · rw [ite_eq_right hsecond] at h
      cases h

theorem Regex.rangeScalarMax_char {p : Nat × Nat} {mx : Nat}
    (h : Regex.rangeScalarMax p = some mx) :
    ∃ c : Char, c.toNat = mx ∧ p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 := by
  unfold Regex.rangeScalarMax at h
  by_cases hfirst : max p.1 0xE000 ≤ min p.2 0x10FFFF
  · rw [ite_eq_left hfirst] at h
    cases h
    have hle2 : 0xE000 ≤ min p.2 0x10FFFF :=
      Nat.le_trans (Nat.le_max_right _ _) hfirst
    have hle3 : min p.2 0x10FFFF ≤ 0x10FFFF := Nat.min_le_right _ _
    have hp1 : p.1 ≤ min p.2 0x10FFFF :=
      Nat.le_trans (Nat.le_max_left _ _) hfirst
    have hscalar : min p.2 0x10FFFF < 0xD800 ∨
        (0xE000 ≤ min p.2 0x10FFFF ∧ min p.2 0x10FFFF ≤ 0x10FFFF) :=
      Or.inr ⟨hle2, hle3⟩
    refine ⟨Char.ofNat (min p.2 0x10FFFF), Regex.char_ofNat_toNat hscalar, ?_⟩
    rw [Regex.char_ofNat_toNat hscalar]
    exact ⟨hp1, Nat.min_le_left _ _⟩
  · rw [ite_eq_right hfirst] at h
    by_cases hsecond : p.1 ≤ min p.2 0xD7FF
    · rw [ite_eq_left hsecond] at h
      cases h
      have hp2 : min p.2 0xD7FF ≤ p.2 := Nat.min_le_left _ _
      have hlow : min p.2 0xD7FF ≤ 0xD7FF := Nat.min_le_right _ _
      have hscalar : min p.2 0xD7FF < 0xD800 ∨
          (0xE000 ≤ min p.2 0xD7FF ∧ min p.2 0xD7FF ≤ 0x10FFFF) := by
        left; omega
      refine ⟨Char.ofNat (min p.2 0xD7FF), Regex.char_ofNat_toNat hscalar, ?_⟩
      rw [Regex.char_ofNat_toNat hscalar]
      exact ⟨hsecond, hp2⟩
    · rw [ite_eq_right hsecond] at h
      cases h

theorem Regex.rangeWithin_spec (p : Nat × Nat) (lo hi : Char) :
    Regex.rangeWithin p lo.toNat hi.toNat = true ↔
      ∀ c : Char, p.1 ≤ c.toNat → c.toNat ≤ p.2 →
        lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  unfold Regex.rangeWithin
  cases hmin : Regex.rangeScalarMin p with
  | none =>
    constructor
    · intro _ c h1 h2
      rcases Regex.rangeScalarMin_spec (p := p) (c := c) ⟨h1, h2⟩ with ⟨mn, hmn, _⟩
      rw [hmin] at hmn
      cases hmn
    · intro _; rfl
  | some mn =>
    cases hmax : Regex.rangeScalarMax p with
    | none =>
      constructor
      · intro _ c h1 h2
        rcases Regex.rangeScalarMax_spec (p := p) (c := c) ⟨h1, h2⟩ with ⟨mx, hmx, _⟩
        rw [hmax] at hmx
        cases hmx
      · intro _; rfl
    | some mx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hlo, hhi⟩ c h1 h2
        rcases Regex.rangeScalarMin_spec (p := p) (c := c) ⟨h1, h2⟩ with ⟨mn', hmn', hle⟩
        rw [hmin] at hmn'
        cases hmn'
        rcases Regex.rangeScalarMax_spec (p := p) (c := c) ⟨h1, h2⟩ with ⟨mx', hmx', hge⟩
        rw [hmax] at hmx'
        cases hmx'
        omega
      · intro hc
        rcases Regex.rangeScalarMin_char hmin with ⟨c1, hc1, h1a, h1b⟩
        rcases Regex.rangeScalarMax_char hmax with ⟨c2, hc2, h2a, h2b⟩
        have hb1 := hc c1 h1a h1b
        have hb2 := hc c2 h2a h2b
        omega

def Regex.charsWithinRanges (rs : List (Nat × Nat)) (lo hi : Char) : Bool :=
  rs.all (fun p => Regex.rangeWithin p lo.toNat hi.toNat)

mutual
  def Regex.charsWithin (r : Regex) (lo hi : Char) : Bool :=
    match r with
    | .empty => true
    | .epsilon => true
    | .charClass rs => Regex.charsWithinRanges rs lo hi
    | .concat parts => Regex.charsWithinList parts lo hi
    | .alt parts => Regex.charsWithinList parts lo hi
    | .repeat body _ _ => Regex.charsWithin body lo hi
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Regex.charsWithinList (parts : List Regex) (lo hi : Char) : Bool :=
    match parts with
    | [] => true
    | r :: rs => Regex.charsWithin r lo hi && Regex.charsWithinList rs lo hi
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

theorem Regex.charsWithinRanges_spec (rs : List (Nat × Nat)) (lo hi : Char) :
    Regex.charsWithinRanges rs lo hi = true ↔
      ∀ p ∈ rs, ∀ c : Char, p.1 ≤ c.toNat → c.toNat ≤ p.2 →
        lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  unfold Regex.charsWithinRanges
  rw [List.all_eq_true]
  constructor
  · intro h p hp c h1 h2
    exact (Regex.rangeWithin_spec p lo hi).mp (h p hp) c h1 h2
  · intro h p hp
    exact (Regex.rangeWithin_spec p lo hi).mpr (h p hp)

theorem Regex.charsWithinList_spec (parts : List Regex) (lo hi : Char) :
    Regex.charsWithinList parts lo hi = true ↔
      ∀ r ∈ parts, Regex.charsWithin r lo hi = true := by
  induction parts with
  | nil => simp [Regex.charsWithinList]
  | cons r rs ih =>
    simp only [Regex.charsWithinList, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨hr, hrest⟩ x hx
      rcases hx with rfl | hmem
      · exact hr
      · exact ih.mp hrest x hmem
    · intro h
      exact ⟨h r (by simp), ih.mpr (fun x hx => h x (by simp [hx]))⟩

theorem Regex.ConcatMatches_chars (parts : List Regex) (lo hi : Char) :
    ∀ s, Regex.ConcatMatches parts s →
      (∀ r ∈ parts, ∀ t, Regex.Matches r t →
        Regex.charsWithin r lo hi = true →
          ∀ c ∈ t, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat) →
      (∀ r ∈ parts, Regex.charsWithin r lo hi = true) →
      ∀ c ∈ s, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  induction parts with
  | nil =>
    intro s hm _ _ c hc
    have hs := Regex.ConcatMatches_nil hm
    subst hs
    cases hc
  | cons r rs ih =>
    intro s hm hmain hpart c hc
    rw [Regex.ConcatMatches_cons_iff] at hm
    rcases hm with ⟨u, v, hu, hrest, rfl⟩
    rw [List.mem_append] at hc
    rcases hc with hcu | hcv
    · exact hmain r (by simp) u hu (hpart r (by simp)) c hcu
    · exact ih v hrest (fun x hx => hmain x (by simp [hx]))
        (fun x hx => hpart x (by simp [hx])) c hcv

theorem Regex.charsWithin_sound (r : Regex) (lo hi : Char) :
    ∀ s, Regex.Matches r s → Regex.charsWithin r lo hi = true →
      ∀ c ∈ s, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
  have key : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      ∀ s, Regex.Matches x s → Regex.charsWithin x lo hi = true →
        ∀ c ∈ s, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
    intro n
    induction n with
    | zero =>
      intro x hw s _ _
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw s hmx hwx
      cases x with
      | empty => cases hmx
      | epsilon =>
        rw [Regex.matches_epsilon_iff] at hmx
        subst hmx
        intro c hc
        cases hc
      | charClass rs =>
        rw [Regex.matches_charClass_iff] at hmx
        rcases hmx with ⟨c0, rfl, hc0⟩
        intro c hc
        have hc_eq : c = c0 := by simpa using hc
        subst hc_eq
        have hlist := (Regex.charsWithinRanges_spec rs lo hi).mp
          (by simpa [Regex.charsWithin] using hwx)
        have hmem : ∃ p ∈ rs, p.1 ≤ c.toNat ∧ c.toNat ≤ p.2 := by
          unfold Regex.inRanges at hc0
          rcases List.any_eq_true.mp hc0 with ⟨p, hp, hdec⟩
          exact ⟨p, hp, of_decide_eq_true hdec⟩
        rcases hmem with ⟨p, hp, hp1, hp2⟩
        exact hlist p hp c hp1 hp2
      | concat parts =>
        simp only [Regex.weight] at hw
        have hpart : ∀ r ∈ parts, Regex.charsWithin r lo hi = true := by
          have hlist := (Regex.charsWithinList_spec parts lo hi).mp
            (by simpa [Regex.charsWithin] using hwx)
          exact hlist
        have hmain : ∀ r ∈ parts, ∀ t, Regex.Matches r t →
            Regex.charsWithin r lo hi = true →
              ∀ c ∈ t, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
          intro r hr t hrt hwr
          have hlr := Regex.weight_mem_le_listWeight hr
          exact ih r (by omega) t hrt hwr
        have hcm : Regex.ConcatMatches parts s :=
          (Regex.matches_concat_iff parts s).mp hmx
        exact Regex.ConcatMatches_chars parts lo hi s hcm hmain hpart
      | alt parts =>
        simp only [Regex.weight] at hw
        rw [Regex.matches_alt_iff] at hmx
        rcases hmx with ⟨r, hr, hmr⟩
        have hlist := (Regex.charsWithinList_spec parts lo hi).mp
          (by simpa [Regex.charsWithin] using hwx)
        have hwr : Regex.charsWithin r lo hi = true := hlist r hr
        have hlr := Regex.weight_mem_le_listWeight hr
        exact ih r (by omega) s hmr hwr
      | «repeat» body lo' hi' =>
        have hwlt := Regex.weight_lt_repeat body lo' hi'
        rw [Regex.matches_repeat_iff] at hmx
        rcases hmx with ⟨k, hk, hmk⟩
        have hwbody : Regex.charsWithin body lo hi = true := by
          simpa [Regex.charsWithin] using hwx
        have hbodySound : ∀ t, Regex.Matches body t →
            Regex.charsWithin body lo hi = true →
              ∀ c ∈ t, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
          intro t hmt hwt
          exact ih body (by omega) t hmt hwt
        have hrep : ∀ k s, Regex.MatchesRepeat body k s →
            ∀ c ∈ s, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat := by
          intro kk
          induction kk with
          | zero =>
            intro ss hms c hc
            have hs := (Regex.MatchesRepeat_zero_iff body ss).mp hms
            subst hs
            cases hc
          | succ kk ihk =>
            intro ss hms c hc
            rw [Regex.MatchesRepeat_succ_iff] at hms
            rcases hms with ⟨u, v, hu, hv, rfl⟩
            rw [List.mem_append] at hc
            rcases hc with hcu | hcv
            · exact hbodySound u hu hwbody c hcu
            · exact ihk v hv c hcv
        exact hrep k s hmk
  exact key (Regex.weight r) r (Nat.le_refl _)

/-! ## UTF-8 のバイト数 -/

theorem Regex.list_utf8Encode_size (l : List Char) :
    l.utf8Encode.size = (l.map Char.utf8Size).sum := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c cs ih =>
    rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton]
    have hc : (String.utf8EncodeChar c).toByteArray.size = c.utf8Size := by
      rw [List.size_toByteArray, String.length_utf8EncodeChar]
    rw [hc]
    simp only [List.map_cons, List.sum_cons]
    rw [ih]

theorem Regex.utf8ByteSize_eq_sum (s : String) :
    s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have h1 := String.size_toByteArray (s := s)
  have h2 := String.utf8Encode_toList (b := s)
  rw [← h1, ← h2]
  exact Regex.list_utf8Encode_size s.toList

theorem Regex.char_utf8Size_mono {c d : Char} (h : c.toNat ≤ d.toNat) :
    c.utf8Size ≤ d.utf8Size := by
  have hval : c.val.toNat ≤ d.val.toNat := h
  clear h
  have h127 : (127 : UInt32).toNat = 127 := by
    rw [UInt32.toNat_ofNat]
  have h2047 : (2047 : UInt32).toNat = 2047 := by
    rw [UInt32.toNat_ofNat]
  have h65535 : (65535 : UInt32).toNat = 65535 := by
    rw [UInt32.toNat_ofNat]
  rcases Char.utf8Size_eq c with h1 | h2 | h3 | h4
  · rw [h1]
    exact Char.utf8Size_pos d
  · have hgt : 127 < c.val.toNat :=
      UInt32.lt_iff_toNat_lt.mp (Char.utf8Size_eq_two_iff.mp h2).1
    have hd1 : d.utf8Size ≠ 1 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_one_iff.mp hd)
      rw [h127] at hle
      omega
    rcases Char.utf8Size_eq d with hd | hd | hd | hd <;> simp_all
  · have hgt : 2047 < c.val.toNat :=
      UInt32.lt_iff_toNat_lt.mp (Char.utf8Size_eq_three_iff.mp h3).1
    have hd1 : d.utf8Size ≠ 1 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_one_iff.mp hd)
      rw [h127] at hle
      omega
    have hd2 : d.utf8Size ≠ 2 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_two_iff.mp hd).2
      rw [h2047] at hle
      omega
    rcases Char.utf8Size_eq d with hd | hd | hd | hd <;> simp_all
  · have hgt : 65535 < c.val.toNat :=
      UInt32.lt_iff_toNat_lt.mp (Char.utf8Size_eq_four_iff.mp h4)
    have hd1 : d.utf8Size ≠ 1 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_one_iff.mp hd)
      rw [h127] at hle
      omega
    have hd2 : d.utf8Size ≠ 2 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_two_iff.mp hd).2
      rw [h2047] at hle
      omega
    have hd3 : d.utf8Size ≠ 3 := by
      intro hd
      have hle := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_three_iff.mp hd).2
      rw [h65535] at hle
      omega
    rcases Char.utf8Size_eq d with hd | hd | hd | hd <;> simp_all

theorem Regex.list_utf8Size_sum_bounds (l : List Char) {lo hi : Char}
    (h : ∀ c ∈ l, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat) :
    lo.utf8Size * l.length ≤ (l.map Char.utf8Size).sum ∧
      (l.map Char.utf8Size).sum ≤ hi.utf8Size * l.length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs : ∀ x ∈ cs, lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat :=
      fun x hx => h x (by simp [hx])
    have ihb := ih hcs
    have hl := Regex.char_utf8Size_mono hc.1
    have hh := Regex.char_utf8Size_mono hc.2
    constructor
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.mul_succ]
      omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.mul_succ]
      omega

theorem Regex.string_characters_utf8_bounds (s : String) {lo hi : Char}
    (h : ∀ c ∈ s.toList, lo.toNat ≤ c.toNat ∧ c.toNat ≤ hi.toNat) :
    lo.utf8Size * s.toList.length ≤ s.utf8ByteSize ∧
      s.utf8ByteSize ≤ hi.utf8Size * s.toList.length := by
  rw [Regex.utf8ByteSize_eq_sum s]
  exact Regex.list_utf8Size_sum_bounds s.toList h

theorem Regex.regex_characters_bytes_sound (r : Regex) (s : String) (lo hi : Char)
    (hw : Regex.charsWithin r lo hi = true) (hm : Regex.Matches r s.toList) :
    lo.utf8Size * s.toList.length ≤ s.utf8ByteSize ∧
      s.utf8ByteSize ≤ hi.utf8Size * s.toList.length := by
  apply Regex.string_characters_utf8_bounds
  exact Regex.charsWithin_sound r lo hi s.toList hm hw

theorem Regex.matches_star_iff (r : Regex) (s : List Char) :
    Regex.Matches (.star r) s ↔ ∃ k, Regex.MatchesRepeat r k s := by
  unfold Regex.star
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, _, hm⟩
    exact ⟨k, hm⟩
  · rintro ⟨k, hm⟩
    refine ⟨k, ?_, hm⟩
    simp [Regex.RepeatCount]

theorem Regex.matches_plus_iff (r : Regex) (s : List Char) :
    Regex.Matches (.plus r) s ↔ ∃ k, 1 ≤ k ∧ Regex.MatchesRepeat r k s := by
  unfold Regex.plus
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    exact ⟨k, hk.1, hm⟩
  · rintro ⟨k, hk, hm⟩
    refine ⟨k, ?_, hm⟩
    simp [Regex.RepeatCount, hk]

theorem Regex.matches_optional_iff (r : Regex) (s : List Char) :
    Regex.Matches (.optional r) s ↔ s = [] ∨ Regex.Matches r s := by
  unfold Regex.optional
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, hm⟩
    simp only [Option.some.injEq] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left
      exact (Regex.MatchesRepeat_zero_iff r s).mp hm
    · right
      exact (Regex.MatchesRepeat_one_iff r s).mp hm
  · rintro (rfl | hm)
    · exact ⟨0, ⟨Nat.zero_le _, by simp [Regex.RepeatCount]⟩,
        (Regex.MatchesRepeat_zero_iff r []).mpr rfl⟩
    · exact ⟨1, ⟨Nat.zero_le _, by simp [Regex.RepeatCount]⟩,
        (Regex.MatchesRepeat_one_iff r s).mpr hm⟩


/-! ## 文字列からの一致と正しいパターン -/

/-- パターンを解析し、全体一致を調べる。解析できないパターンは偽である。 -/
def Regex.matchesPattern (pattern text : String) : Bool :=
  match Regex.parse pattern with
  | some r => Regex.matchesString r text
  | none => false

/-- 文字列が正しいパターンである。 -/
def Regex.isValidPattern (pattern : String) : Bool :=
  (Regex.parse pattern).isSome

theorem Regex.matchesPattern_spec (pattern text : String) :
    Regex.matchesPattern pattern text = true ↔
      ∃ r, Regex.parse pattern = some r ∧ Regex.Matches r text.toList := by
  unfold Regex.matchesPattern
  cases hp : Regex.parse pattern with
  | none => simp [hp]
  | some r => simp [hp, Regex.matchesString_spec]

theorem Regex.isValidPattern_of_matchesPattern {pattern text : String}
    (h : Regex.matchesPattern pattern text = true) : Regex.isValidPattern pattern = true := by
  unfold Regex.matchesPattern at h
  unfold Regex.isValidPattern
  cases hp : Regex.parse pattern with
  | none => simp [hp] at h
  | some r => simp [hp]


/-- 位置と理由の番号が (0, 0) であることと、正しいパターンであることは同値である。 -/
theorem Regex.inspect_eq_zero_iff (s : String) :
    Regex.inspect s = (0, 0) ↔ Regex.isValidPattern s = true := by
  unfold Regex.inspect Regex.isValidPattern Regex.parse
  cases h : Regex.parseWithError s with
  | ok r => simp [Except.toOption]
  | error e =>
      simp only [Except.toOption, Option.isSome_none, Bool.false_eq_true, iff_false]
      intro hp
      have hr : e.reason.number ≠ 0 := by cases e.reason <;> decide
      exact hr (congrArg Prod.snd hp)

end Benitoite.Release.Refinement
