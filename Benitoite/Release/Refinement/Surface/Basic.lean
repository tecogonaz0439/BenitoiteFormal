import Benitoite.Release.Refinement.Surface.Syntax
import Benitoite.Release.Refinement.Patterns
import Benitoite.Release.Refinement.FieldRelations
import Benitoite.Release.BuiltinTable

/-!
# 篩付きの表層の構文の派生の定義

脱糖と型付けが共通に読む、構文の上の関数と述語である（設計書 01-12「Elaborated surface syntax and surface typing」）。
パターンは核のパターン `Pat` へ写し、辞書の根拠は核の値へ写す。型は篩付きの型の判断の `Ty` である。
-/

namespace Benitoite.Release.Refinement.Surface

/-! ## 演算子 -/

def Operator.typeArgs : Operator → Ty → List Ty
  | .binary .eq, t => [t]
  | .binary .ne, t => [t]
  | _, _ => []

/-- 演算子の選択に使うtは基の型（eq/neは多相の型）であり、実被演算子の型は別に保つ。 -/
def Operator.allowed : Operator → Ty → Bool
  | .binary .add, .base .string => true
  | .binary .add, .base b | .binary .sub, .base b | .binary .mul, .base b =>
      Benitoite.Release.arithmeticB (.base b)
  | .binary .div, .base b => Benitoite.Release.divisionB (.base b)
  | .binary .intDiv, .base b | .binary .mod, .base b => Benitoite.Release.integerArithmeticB (.base b)
  | .binary .lt, .base b | .binary .le, .base b | .binary .gt, .base b | .binary .ge, .base b =>
      Benitoite.Release.orderedB (.base b)
  | .binary .eq, _ | .binary .ne, _ => true
  | .neg, .base b => Benitoite.Release.negationB (.base b)
  | _, _ => false

/-! ## リテラルとパターン -/

def Literal.toConst : Literal → Const
  | .integer n => .integer n.toValue
  | .float x => .float64 x.toBits
  | .decimal n scale => .decimal n scale
  | .string s => .string s
  | .character c => .character c
  | .boolean b => .boolean b
  | .integer8 n => .integer8 (Int.ofNat n)
  | .integer16 n => .integer16 (Int.ofNat n)
  | .integer32 n => .integer32 (Int.ofNat n)
  | .byte n => .byte n
  | .unsignedInteger16 n => .unsignedInteger16 (Int.ofNat n)
  | .unsignedInteger32 n => .unsignedInteger32 (Int.ofNat n)
  | .unsignedInteger64 n => .unsignedInteger64 (Int.ofNat n)
  | .float32 bits => .float32 bits

/-- 核のパターンの定数の形。パターンの範囲の両端は Integer と Character だけが型付く（`P_RangeInt`・`P_RangeChar`）。 -/
def _root_.Benitoite.Release.Refinement.Const.legacy : Const → Benitoite.Release.Const
  | .integer n => .integer n
  | .float64 bits => .float (Float.ofBits bits)
  | .string s => .string s
  | .character c => .character c
  | .boolean b => .boolean b
  | .unit => .unit
  | .byte n => .byte n
  | .decimal n s => .decimal n s
  | .opaque o i => .opaque o i
  | .integer8 n => .integer8 n
  | .integer16 n => .integer16 n
  | .integer32 n => .integer32 n
  | .unsignedInteger16 n => .unsignedInteger16 n
  | .unsignedInteger32 n => .unsignedInteger32 n
  | .unsignedInteger64 n => .unsignedInteger64 n
  | .float32 b => .float32 b

/-- 書いた順の位置と値を同時に辿る。範囲外・書かなかった位置は none。 -/
def fieldAt {α : Type} (i : Nat) : List Nat → List α → Option α
  | j :: js, v :: vs => if i = j then some v else fieldAt i js vs
  | _, _ => none

/-- 宣言の順に並べ、書かなかった位置を fallback で埋める。 -/
def recordFields {α : Type} (n : Nat) (positions : List Nat) (values : List α)
    (fallback : α) : List α :=
  (List.range n).map fun i => (fieldAt i positions values).getD fallback

/-- 更新は書き換える位置を束縛せず、残す位置だけを宣言の順に束縛する。 -/
def recordUpdatePattern (c : ConName) (n : Nat) (positions : List Nat) : Pat :=
  .con c ((List.range n).map fun i => if i ∈ positions then .wild else .var)

/-- 取得する位置だけを束縛する。 -/
def accessorPattern (c : ConName) (n k : Nat) : Pat :=
  .con c ((List.range n).map fun i => if i = k then .var else .wild)

mutual
  /-- 01-12 の pi'。修飾を除き、-n を負の定数にする。 -/
  def Pattern.toCore : Pattern → Pat
    | .wild => .wild
    | .var => .var
    | .integer n => .const (.integer n.toValue)
    | .negInt n => .const (.integer n.negValue)
    | .string s => .const (.string s)
    | .character c => .const (.character c)
    | .boolean b => .const (.boolean b)
    | .unit => .const .unit
    | .range lo hi => .range lo.legacy hi.legacy
    | .list before rest after => .list (Pattern.toCoreList before) rest (Pattern.toCoreList after)
    | .con _ c ps => .con c (Pattern.toCoreList ps)
    | .record c n positions ps =>
        .con c (recordFields n positions (Pattern.toCoreList ps) .wild)

  def Pattern.toCoreList : List Pattern → List Pat
    | [] => []
    | p :: ps => p.toCore :: Pattern.toCoreList ps
end

/-! ## record の位置

record のパターン・構築・更新の位置の列（書いた順の、宣言の欄の位置）の条件。型付けの規則が述語を、二つの検査器と
交換の読み手と `@reflect` の写しが全域の判定を使い、同値の補題で両者を結ぶ。`n` は宣言の欄の数、`count` は書いた子
（パターンか値）の数である。 -/

/-- 同じ値を二度持たない列は、`eraseDups` で変わらない（逆も成り立つ）。 -/
theorem nodup_eraseDups_nat : (l : List Nat) → l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups_nat _⟩
      simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length
decreasing_by
  all_goals
    have := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]
    omega

theorem eraseDups_eq_self_of_nodup : {l : List Nat} → l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
      obtain ⟨ha, hn⟩ := List.nodup_cons.mp h
      have hf : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr fun b hb => by
        have hne : b ≠ a := fun e => ha (e ▸ hb)
        simp [hne]
      rw [List.eraseDups_cons, hf, eraseDups_eq_self_of_nodup hn]

/-- 交換の読み手の重複の検査（`positions.eraseDups != positions`）は `Nodup` の否定と同じ。 -/
theorem eraseDups_eq_self_iff_nodup {l : List Nat} : l.eraseDups = l ↔ l.Nodup :=
  ⟨fun h => h ▸ nodup_eraseDups_nat l, eraseDups_eq_self_of_nodup⟩

/-- 交換の読み手の構築の検査（`positions.mergeSort (· ≤ ·) != List.range n`）は、`List.range n` の並べ替えでない
ことと同じ。 -/
theorem mergeSort_eq_range_iff_perm {l : List Nat} {n : Nat} :
    l.mergeSort (· ≤ ·) = List.range n ↔ l.Perm (List.range n) := by
  constructor
  · intro h
    have hp := List.mergeSort_perm l (fun a b => decide (a ≤ b))
    rw [h] at hp
    exact hp.symm
  · intro hp
    apply List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true)
    · intro a b _ _ hab hba
      simp only [decide_eq_true_eq] at hab hba
      omega
    · exact List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
    · simpa only [decide_eq_true_eq] using (List.pairwise_le_range (n := n))
    · exact (List.mergeSort_perm l _).trans hp

/-- record のパターンの位置: 子の数と同じ数、空でない、重複しない、どの位置も欄の数より小さい（処理系の E0225・
E0428〜E0430 と同じ範囲）。 -/
def RecordPatPositionsOk (n : Nat) (positions : List Nat) (count : Nat) : Prop :=
  positions.length = count ∧ positions ≠ [] ∧ positions.Nodup ∧ ∀ i ∈ positions, i < n

/-- record の構築の位置: 値の数と同じ数で、欄の位置 `List.range n` の並べ替え（全ての欄をちょうど一度書く）。交換の
読み手は宣言を参照しないので、書いた値の数（`es.length`）を `n` に渡す。型付けの規則では宣言の欄の数（`cd.args.length`）
を渡す。この条件が成り立てば、位置の数は書いた値の数に等しく、また `List.range n` の並べ替えなので宣言の欄の数にも
等しい（`RecordBuildPositionsOk.count_eq`）。 -/
def RecordBuildPositionsOk (n : Nat) (positions : List Nat) (count : Nat) : Prop :=
  positions.length = count ∧ positions.Perm (List.range n)

/-- 構築の位置の条件の下では、書いた値の数は `n`（規則では宣言の欄の数）に等しい。 -/
theorem RecordBuildPositionsOk.count_eq
    {n count : Nat} {positions : List Nat}
    (h : RecordBuildPositionsOk n positions count) :
    count = n := by
  calc
    count = positions.length := h.1.symm
    _ = (List.range n).length := h.2.length_eq
    _ = n := List.length_range

/-- record の更新の位置: 空でない、重複しない、どの位置も欄の数より小さい、値の数と同じ数（処理系の E0224・
E0429・E0430 と同じ範囲）。 -/
def RecordUpdatePositionsOk (n : Nat) (positions : List Nat) (count : Nat) : Prop :=
  positions ≠ [] ∧ positions.Nodup ∧ (∀ i ∈ positions, i < n) ∧ positions.length = count

/-- 更新の位置の条件の下では、位置の数は書いた値の数に等しい。 -/
theorem RecordUpdatePositionsOk.length_eq {n count : Nat} {positions : List Nat}
    (h : RecordUpdatePositionsOk n positions count) : positions.length = count :=
  h.2.2.2

/-- `RecordPatPositionsOk` の全域の判定。 -/
def recordPatPositionsOkB (n : Nat) (positions : List Nat) (count : Nat) : Bool :=
  positions.length == count && !positions.isEmpty && positions.eraseDups == positions &&
    !positions.any (fun i => i >= n)

/-- `RecordBuildPositionsOk` の全域の判定。 -/
def recordBuildPositionsOkB (n : Nat) (positions : List Nat) (count : Nat) : Bool :=
  positions.length == count && positions.mergeSort (· ≤ ·) == List.range n

/-- `RecordUpdatePositionsOk` の全域の判定。 -/
def recordUpdatePositionsOkB (n : Nat) (positions : List Nat) (count : Nat) : Bool :=
  !positions.isEmpty && positions.length == count && positions.eraseDups == positions &&
    !positions.any (fun i => i >= n)

private theorem not_any_ge_iff {l : List Nat} {n : Nat} :
    l.any (fun i => i >= n) = false ↔ ∀ i ∈ l, i < n := by
  simp only [List.any_eq_false, ge_iff_le, decide_eq_true_eq, Nat.not_le]

theorem recordPatPositionsOkB_iff {n : Nat} {positions : List Nat} {count : Nat} :
    recordPatPositionsOkB n positions count = true ↔ RecordPatPositionsOk n positions count := by
  simp only [recordPatPositionsOkB, RecordPatPositionsOk, Bool.and_eq_true, beq_iff_eq,
    eraseDups_eq_self_iff_nodup, not_any_ge_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc]

theorem recordBuildPositionsOkB_iff {n : Nat} {positions : List Nat} {count : Nat} :
    recordBuildPositionsOkB n positions count = true ↔ RecordBuildPositionsOk n positions count := by
  simp only [recordBuildPositionsOkB, RecordBuildPositionsOk, Bool.and_eq_true, beq_iff_eq,
    mergeSort_eq_range_iff_perm]

theorem recordUpdatePositionsOkB_iff {n : Nat} {positions : List Nat} {count : Nat} :
    recordUpdatePositionsOkB n positions count = true ↔ RecordUpdatePositionsOk n positions count := by
  simp only [recordUpdatePositionsOkB, RecordUpdatePositionsOk, Bool.and_eq_true, beq_iff_eq,
    eraseDups_eq_self_iff_nodup, not_any_ge_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4, h2⟩
  · rintro ⟨h1, h3, h4, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

instance (n : Nat) (positions : List Nat) (count : Nat) : Decidable (RecordPatPositionsOk n positions count) :=
  decidable_of_iff _ recordPatPositionsOkB_iff

instance (n : Nat) (positions : List Nat) (count : Nat) : Decidable (RecordBuildPositionsOk n positions count) :=
  decidable_of_iff _ recordBuildPositionsOkB_iff

instance (n : Nat) (positions : List Nat) (count : Nat) : Decidable (RecordUpdatePositionsOk n positions count) :=
  decidable_of_iff _ recordUpdatePositionsOkB_iff

/-- 交換の読み手のパターンの検査の前の書き方（括弧の中。空を断らない）に空の判定を加えたものは、`recordPatPositionsOkB`
の否定と同じ。前の書き方との違いは空の位置の列を断ることだけである。 -/
theorem recordPat_reader_old_eq {n : Nat} {positions : List Nat} {count : Nat} :
    (positions.isEmpty ||
        (positions.length != count || positions.eraseDups != positions || positions.any (fun i => i >= n))) =
      !recordPatPositionsOkB n positions count := by
  simp only [recordPatPositionsOkB, bne]
  generalize (positions.isEmpty) = a
  generalize (positions.length == count) = b
  generalize (positions.eraseDups == positions) = c
  generalize (positions.any (fun i => i >= n)) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- 交換の読み手の構築の検査の書き方は、`recordBuildPositionsOkB` の否定（`n` と `count` に値の数を渡す）。 -/
theorem recordBuild_reader_eq {positions : List Nat} {count : Nat} :
    (positions.length != count || positions.mergeSort (· ≤ ·) != List.range count) =
      !recordBuildPositionsOkB count positions count := by
  simp only [recordBuildPositionsOkB, bne]
  generalize (positions.length == count) = a
  generalize (positions.mergeSort (· ≤ ·) == List.range count) = b
  cases a <;> cases b <;> rfl

/-- 交換の読み手の更新の検査の書き方は、`recordUpdatePositionsOkB` の否定。 -/
theorem recordUpdate_reader_eq {n : Nat} {positions : List Nat} {count : Nat} :
    (positions.isEmpty || positions.length != count || positions.eraseDups != positions ||
        positions.any (fun i => i >= n)) = !recordUpdatePositionsOkB n positions count := by
  simp only [recordUpdatePositionsOkB, bne]
  generalize (positions.isEmpty) = a
  generalize (positions.length == count) = b
  generalize (positions.eraseDups == positions) = c
  generalize (positions.any (fun i => i >= n)) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! 01-05 の範囲の大小とリストの形と record の位置。両端の種類は核の `PatTy` が検査する。 -/
mutual
  def Pattern.Valid : Pattern → Prop
    | .range (.integer lo) (.integer hi) => lo.toInt ≤ hi.toInt
    | .range (.character lo) (.character hi) => lo.toNat ≤ hi.toNat
    | .con _ _ ps => Pattern.ValidList ps
    | .record _ n positions ps => RecordPatPositionsOk n positions ps.length ∧ Pattern.ValidList ps
    | .list before rest after =>
        Pattern.ValidList before ∧ Pattern.ValidList after ∧ (rest = none → after = [])
    | _ => True

  def Pattern.ValidList : List Pattern → Prop
    | [] => True
    | p :: ps => p.Valid ∧ Pattern.ValidList ps
end

/-- 妥当な record のパターンの位置の条件。`@reflect` の写しの束縛の数と順を型付けの束縛と対応させるときに使う。 -/
theorem Pattern.Valid.record_positions {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : (Pattern.record c n positions ps).Valid) : RecordPatPositionsOk n positions ps.length := by
  simp only [Pattern.Valid] at h
  exact h.1

/-- 妥当な record のパターンの位置の数は、子の数と同じ。 -/
theorem Pattern.Valid.record_length {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : (Pattern.record c n positions ps).Valid) : positions.length = ps.length :=
  h.record_positions.1

/-- 妥当な record のパターンは、同じ欄の位置を二度書かない。 -/
theorem Pattern.Valid.record_nodup {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : (Pattern.record c n positions ps).Valid) : positions.Nodup :=
  h.record_positions.2.2.1

/-- 妥当な record のパターンの位置は、どれも欄の数より小さい。 -/
theorem Pattern.Valid.record_lt {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : (Pattern.record c n positions ps).Valid) : ∀ i ∈ positions, i < n :=
  h.record_positions.2.2.2

/-- 妥当な record のパターンの子は妥当。 -/
theorem Pattern.Valid.record_args {c : ConName} {n : Nat} {positions : List Nat} {ps : List Pattern}
    (h : (Pattern.record c n positions ps).Valid) : Pattern.ValidList ps := by
  simp only [Pattern.Valid] at h
  exact h.2

def Alternative.toCore (alt : Alternative) : Alt := ⟨alt.pat.toCore, alt.slots⟩

def Alternative.toCoreList (alts : List Alternative) : List Alt := alts.map Alternative.toCore

def Alternative.Valid (alts : List Alternative) : Prop := ∀ alt ∈ alts, alt.pat.Valid

def Pattern.binders (p : Pattern) : Nat := p.toCore.binders

/-- 変数と _ の束縛は別の構文を使う。 -/
def Pattern.Nontrivial : Pattern → Prop
  | .wild | .var => False
  | _ => True

/-! ## 辞書 -/

/-- 宣言順の辞書番号を、継続と値引数の後の de Bruijn 番号へ写す。 -/
def ClauseScope.slot (s : ClauseScope) (i : Nat) : Nat :=
  1 + s.arity + (s.dictCount - 1 - i)

mutual
  /-- 節の辞書の番号が節の辞書の数より小さい。範囲の外の番号は、`ClauseScope.slot` の自然数の引き算が切り詰めて
  範囲の中の番号と同じ位置を指すので、検査器はこの判定で断る。 -/
  def DictEv.inScope : DictEv → Bool
    | .impl _ _ ds _ => DictEv.inScopeList ds
    | .local _ => true
    | .clause s i _ => decide (i < s.dictCount)
    | .super d _ => d.inScope

  def DictEv.inScopeList : List DictEv → Bool
    | [] => true
    | d :: ds => d.inScope && DictEv.inScopeList ds
end

mutual
  /-- V-Dict・受け取った辞書・V-Super。計算も let も作らない。 -/
  def DictEv.toVal : DictEv → Val
    | .impl i ts ds rs => .dict i ts (DictEv.toValList ds) rs
    | .local j => .var j
    | .clause s i depth => .var (depth + s.slot i)
    | .super d s => .super d.toVal s

  def DictEv.toValList : List DictEv → List Val
    | [] => []
    | d :: ds => d.toVal :: DictEv.toValList ds
end

/-! ## 補間の書式 -/

namespace FormatSpec

/-- 型とは独立した、空指定・範囲・併用の条件。字句の検査はこの定義の前に行う。 -/
def SyntaxValid (s : FormatSpec) : Prop :=
  s ≠ {} ∧
  (match s.width with | none => True | some w => 1 ≤ w ∧ w ≤ 65535) ∧
  (match s.precision with | none => True | some p => p ≤ 28 ∧ s.kind = .f) ∧
  (s.align ≠ .default → s.width.isSome = true) ∧
  (s.zero = true → s.width.isSome = true ∧ s.align = .default) ∧
  (s.alternate = true → s.kind = .b ∨ s.kind = .o ∨ s.kind = .x ∨ s.kind = .upperX)

instance (s : FormatSpec) : Decidable s.SyntaxValid := by
  unfold SyntaxValid
  cases s.width <;> cases s.precision <;> infer_instance

/-- Byte を含む八つの整数型。 -/
def IntegerType : Ty → Prop
  | .base .integer | .base .integer8 | .base .integer16 | .base .integer32
  | .base .byte | .base .unsignedInteger16 | .base .unsignedInteger32
  | .base .unsignedInteger64 => True
  | _ => False

/-- f が使える三型。 -/
def FractionalType : Ty → Prop
  | .base .float | .base .float32 | .base .decimal => True
  | _ => False

/-- 書式付き補間に許す閉じた14型。 -/
def SupportedType : Ty → Prop
  | .base .integer | .base .integer8 | .base .integer16 | .base .integer32
  | .base .byte | .base .unsignedInteger16 | .base .unsignedInteger32
  | .base .unsignedInteger64 | .base .float | .base .float32 | .base .decimal
  | .base .string | .base .character | .base .boolean => True
  | _ => False

/-- 種類による型の制限と、符号・ゼロ埋めを数に限る条件。 -/
def Compatible (t : Ty) (s : FormatSpec) : Prop :=
  SupportedType t ∧
  (match s.kind with
   | .default => True
   | .d | .b | .o | .x | .upperX => IntegerType t
   | .f => FractionalType t
   | .s => match t with | .base .string => True | _ => False
   | .c => match t with | .base .character => True | _ => False) ∧
  ((s.sign = .plus ∨ s.zero = true) → IntegerType t ∨ FractionalType t)

/-- 表層の型付けと検査が共通に使う書式の条件。 -/
def Valid (t : Ty) (s : FormatSpec) : Prop := s.SyntaxValid ∧ s.Compatible t

def kindCode : FormatKind → Integer64Value
  | .default => ⟨0, by decide⟩
  | .d => ⟨1, by decide⟩
  | .b => ⟨2, by decide⟩
  | .o => ⟨3, by decide⟩
  | .x => ⟨4, by decide⟩
  | .upperX => ⟨5, by decide⟩
  | .f => ⟨6, by decide⟩
  | .s => ⟨7, by decide⟩
  | .c => ⟨8, by decide⟩

def alignCode : FormatAlign → Integer64Value
  | .default => ⟨0, by decide⟩
  | .left => ⟨1, by decide⟩
  | .right => ⟨2, by decide⟩
  | .center => ⟨3, by decide⟩

def signCode : FormatSign → Integer64Value
  | .default => ⟨0, by decide⟩
  | .plus => ⟨1, by decide⟩

/-- 幅の省略は0で表す。 -/
def widthCode (s : FormatSpec) (h : s.SyntaxValid) : Integer64Value :=
  ⟨Int.ofNat (s.width.getD 0), by
    have hw := h.2.1
    cases he : s.width with
    | none => simp [min64, max64]
    | some w => simp only [he] at hw; simp [min64, max64]; omega⟩

/-- 精度の省略は-1で表す。 -/
def precisionCode (s : FormatSpec) (h : s.SyntaxValid) : Integer64Value :=
  ⟨match s.precision with | none => -1 | some p => Int.ofNat p, by
    have hp := h.2.2.1
    cases he : s.precision with
    | none => simp [min64, max64]
    | some p => simp only [he] at hp; simp [min64, max64]; omega⟩

/-- value の後へ渡す七定数。 -/
def constants (s : FormatSpec) (h : s.SyntaxValid) : List Const :=
  [.integer (kindCode s.kind), .integer (alignCode s.align), .integer (signCode s.sign),
   .boolean s.alternate, .boolean s.zero, .integer (s.widthCode h), .integer (s.precisionCode h)]

/-- 妥当な解析済み書式を七つの定数値へ写す。不正な注記の空列は型判断から到達しない。 -/
def arguments (s : FormatSpec) : List Val :=
  if h : s.SyntaxValid then (s.constants h).map Val.const else []

end FormatSpec

/-- 補間の式の部分の型。書式なしの String の式は String、変換する式は部分が持つ型である。 -/
def InterpPart.exprTypes : List InterpPart → List Ty
  | [] => []
  | .text _ :: ps => exprTypes ps
  | .stringExpr :: ps => .base .string :: exprTypes ps
  | .converted t :: ps | .formatted t _ :: ps => t :: exprTypes ps

/-- 01-06「Operator typing」の補間に許す型。 -/
def InterpPart.Allowed : List InterpPart → Prop
  | [] => True
  | .converted t :: ps =>
      (t = .base .integer ∨ t = .base .float ∨ t = .base .character ∨
        t = .base .boolean ∨ t = .base .byte ∨ t = .base .decimal ∨
        t = .base .integer8 ∨ t = .base .integer16 ∨ t = .base .integer32 ∨
        t = .base .unsignedInteger16 ∨ t = .base .unsignedInteger32 ∨
        t = .base .unsignedInteger64 ∨ t = .base .float32) ∧ Allowed ps
  | .formatted t s :: ps => s.Valid t ∧ Allowed ps
  | _ :: ps => Allowed ps

/-! ## 呼出しの契約 -/

/-- 位置フィールドの契約名。宣言中の位置から arg1, arg2, … を作る。 -/
def positionalNames (n : Nat) : List String :=
  (List.range n).map fun i => "arg" ++ toString (i + 1)

/-- 辞書の内部名。% は表層の識別子に含まれない（設計書 01-01「Identifiers」）。 -/
def internalNames (n : Nat) : List String :=
  (List.range n).map fun i => "%dict" ++ toString (i + 1)

/-- ラベルはソース順で位置と対応する。通常呼び出しの位置指定は一引数だけである。
パイプ挿入は位置 0 を先に占め、明示引数からの重複も Perm で排除する。`arity` は依存列の引数の数である。 -/
def CallOk (names : List String) (arity : Nat) (inserted : Bool)
    (labels : List (Option String)) (positions : List Nat) : Prop :=
  names.length = arity ∧ names.Nodup ∧ labels.length = positions.length ∧
    ((if inserted then [0] else []) ++ positions).Perm (List.range arity) ∧
    ((labels = [] ∧ positions = []) ∨
      (inserted = false ∧ arity = 1 ∧ labels = [none] ∧ positions = [0]) ∨
      (labels = positions.map (fun i => names[i]?) ∧
        ∀ label ∈ labels, label.isSome = true))

/-! ## 穴・分岐・節 -/

/-- 穴の型だけをソース順に集める。 -/
def HoleArgs.holeTypes : HoleArgs → List Ty
  | .nil => []
  | .expr _ _ _ rest => rest.holeTypes
  | .hole _ _ t rest => t :: rest.holeTypes

def HoleArgs.labels : HoleArgs → List (Option String)
  | .nil => []
  | .expr label _ _ rest | .hole label _ _ rest => label :: rest.labels

def HoleArgs.positions : HoleArgs → List Nat
  | .nil => []
  | .expr _ i _ rest | .hole _ i _ rest => i :: rest.positions

/-- 穴の名前は元の契約から取り出し、穴を書いた順を維持する。 -/
def HoleArgs.holeNames (names : List String) : HoleArgs → List String
  | .nil => []
  | .expr _ _ _ rest => rest.holeNames names
  | .hole _ i _ rest => names[i]?.getD "" :: rest.holeNames names

/-- 直接の構成子の穴にはラベルを許さず、宣言の位置順を保つ。 -/
def HoleArgs.ConstructorOk (args : HoleArgs) (n : Nat) : Prop :=
  args.labels = List.replicate n none ∧ args.positions = List.range n

/-- ガードなしの分岐の全選択肢だけを網羅性に数える。 -/
def Arms.unguardedPatterns : Arms → List Pat
  | .nil => []
  | .cons alts none _ rest => (Alternative.toCoreList alts).map Alt.pat ++ rest.unguardedPatterns
  | .cons _ (some _) _ rest => rest.unguardedPatterns

/-- handled は操作名だけを読む。本体を捨てた節の並び。 -/
def Clauses.skeleton : Clauses → List Clause
  | .nil => []
  | .cons o n k _ rest d nr => .mk o (d + n) k (.ret (.const .unit)) nr :: rest.skeleton

/-- パイプの規則 2。呼び出しと裸の構成子の名前は別の規則で型付けする。 -/
def Expr.PipeValue : Expr → Prop
  | .call _ _ _ _ | .conCall _ _ _ | .conValue _ _ _ _ => False
  | _ => True

def Exprs.length : Exprs → Nat
  | .nil => 0
  | .cons _ es => es.length + 1

mutual
  /-- 01-06「Terminating statements」。呼び出しやオペランドの中まで検査しない。 -/
  def Expr.Exits : Expr → Prop
    | .returnE _ _ => True
    | .ite _ yes no => yes.Exits ∧ no.Exits
    | .elseIf _ yes no => yes.Exits ∧ no.Exits
    | .paren e => e.Exits
    | .block body => body.Exits
    | .matchE _ _ arms => arms.Exits
    | .withE _ _ body => body.Exits
    | _ => False

  def Block.Exits : Block → Prop
    | .builderBind _ rest => rest.Exits
    | .last e => e.Exits
    | .seq e rest => e.Exits ∨ rest.Exits
    | .bind _ _ _ rest | .discard _ rest | .bindPat _ _ _ _ rest => rest.Exits
    | _ => False

  def Arms.Exits : Arms → Prop
    | .nil => True
    | .cons _ _ body rest => body.Exits ∧ rest.Exits
end

/-! ## 宣言 -/

/-- 01-12「Type classes」: 制約ごとの辞書の引数を値の引数の前に置く。 -/
def FunDecl.dictTys (d : FunDecl) : List Ty :=
  d.dictParams.map fun p => .dict p.1 (.tvar p.2)

/-- コアの引数名は内部辞書と利用者の契約をこの順に持つ。 -/
def FunDecl.coreNames (d : FunDecl) : List String :=
  internalNames d.dictParams.length ++ d.names

/-- コアの引数の型。辞書の引数は値の引数の前にあり、値の引数の型は辞書の引数の下で格納されている。 -/
def FunDecl.coreParams (d : FunDecl) : List Ty :=
  d.dictTys ++ d.params

/-- コアの依存列。値の引数と結果は前の引数を値変数として参照できる。 -/
def FunDecl.tel (d : FunDecl) : Tel :=
  signatureTel d.coreNames d.coreParams d.ret d.eff

def ImplSig.dictTys (id : ImplSig) : List Ty :=
  id.dictParams.map fun p => .dict p.1 (.tvar p.2)

def Declarations.constructorNames (D : Declarations) (c : ConName) (cd : ConDecl) : List String :=
  (D.conFields c).getD (positionalNames cd.args.length)

/-- 型の宣言の照合に使う核のプログラム。関数の定義と実装の本体は持たない（型の判断はこれらを読まない）。 -/
def Declarations.core (D : Declarations) : Refinement.Program where
  defs := fun _ => none
  cons := D.cons
  ops := D.ops
  effects := D.effects
  classes := D.classes
  impls := fun _ => none
  externals := D.externals
  dataInfo := D.dataInfo
  logic := D.logic

/-- フィールドを取り出す関数の基の結果型。引数 `value` の下へ移した欄の型である。 -/
def accessorBase (cd : ConDecl) (k : Nat) : Ty := ((cd.args[k]?).getD (.base .unit)).shiftV 1 0

/-- 欄の基の型に対応する、宣言された構成子の有限列。 -/
def accessorConstructors (ctors : DataName → List ConName) (cd : ConDecl) (k : Nat) : List ConName :=
  match (accessorBase cd k).core with | .data d _ => ctors d | _ => []

/-- 値の比較・分類・測度又は構成子判定を持つ欄。対象の所属は列挙しない。 -/
def accessorObserved (cd : ConDecl) (k : Nat) (cs : List ConName := []) : Bool :=
  match (accessorBase cd k).sort? with
  | none | some (.target _) => false
  | some .data => !cs.isEmpty
  | some _ => true

/-- 欄の型が持つ観測の sort。 -/
def accessorSort (cd : ConDecl) (k : Nat) : «Sort» :=
  (accessorBase cd k).sort?.getD .integer

/-- 測度だけを持つ sort ではその測度を選ぶ。値の比較を持つ sort の測度は関係に含める。 -/
def accessorMeasure (cd : ConDecl) (k : Nat) : Option Measure :=
  match accessorSort cd k with
  | .bytes => some .bytesLength
  | .map => some .mapSize | .set => some .setSize | _ => none

/-- 欄の観測の参照。 -/
def accessorRef (c : ConName) (cd : ConDecl) (k : Nat) : FieldRef := ⟨cd.data, c, k, accessorSort cd k⟩

/-- 取り出しの結果と引数の欄について、比較・分類・測度・構成子の判定を結ぶ。 -/
def accessorPred (c : ConName) (cd : ConDecl) (k : Nat) (cs : List ConName := []) : Pred :=
  fieldRelation (accessorSort cd k) cs (accessorMeasure cd k) (.var 0)
    (.field (accessorRef c cd k) (.var 1))

/-- 観測できる欄の結果は、欄の観測との関係を篩に持つ。 -/
def accessorRet (c : ConName) (cd : ConDecl) (k : Nat) (cs : List ConName := []) : Ty :=
  if accessorObserved cd k cs then .refined (accessorBase cd k) (accessorPred c cd k cs)
  else accessorBase cd k

/-- 01-05 の型パラメータは無制約。番号は構成子の宣言と同じ。 -/
def accessorDecl (c : ConName) (cd : ConDecl) (k : Nat) (cs : List ConName := []) : FunDecl :=
  { tparams := List.replicate cd.ntys TypeCtx.valueParam, neffs := 0,
    names := ["value"], params := [.data cd.data ((List.range cd.ntys).map Ty.tvar)],
    ret := accessorRet c cd k cs, eff := Eff.empty }

/-! ## record の欄の依存 -/

/-- 欄の型の篩を除いた基の型。核の構成子の宣言はこの型を持つ。 -/
def fieldBase : Ty → Ty
  | .refined a _ => fieldBase a
  | a => a

/-- 欄の型の篩の列（外側が後）。番号 0 は欄自身、番号 j+1 は j 個前の欄である。 -/
def fieldPreds : Ty → List Pred
  | .refined a p => fieldPreds a ++ [p]
  | _ => []

/-- 欄 i の篩を record 全体の値（番号 0）の欄の観測へ移す対応。i 個以下の番号は欄の観測、それより外は record の外の
変数である。欄の型が sort を持たなければ観測できない。 -/
def RecordDecl.fieldEnv (r : RecordDecl) (c : ConName) (i : Nat) : ObservationEnv := fun k =>
  if k ≤ i then
    match r.fields[i - k]? with
    | some (_, t) => (fieldBase t).sort?.map fun s => .field ⟨r.data, c, i - k, s⟩ (.var 0)
    | none => none
  else some (.var (k - i))

/-- 欄の依存を写した record 全体の篩。 -/
def RecordDecl.refinement (r : RecordDecl) (c : ConName) : Pred :=
  ((List.range r.fields.length).flatMap fun i =>
    match r.fields[i]? with
    | some (_, t) => (fieldPreds t).map (predBind (r.fieldEnv c i))
    | none => []).foldr .and .truth

/-- 核の構成子の宣言。欄の型は篩を除いた基の型である。 -/
def RecordDecl.conDecl (r : RecordDecl) : ConDecl := ⟨r.data, r.ntys, r.fields.map fun f => fieldBase f.2⟩

/-- 篩の外側の変数を k 個の束縛の下へ移す（篩の self は移さない）。`Ty.shiftV` の篩の欄と同じ。 -/
def liftRef (k : Nat) (p : Pred) : Pred := predBind (fun i => some (.var (if i < 1 then i else i + k))) p

theorem shiftV_refined (k : Nat) (a : Ty) (p : Pred) :
    (Ty.refined a p).shiftV k 0 = .refined (a.shiftV k 0) (liftRef k p) := rfl

/-- 07-04「Scope of the formalization with refinements」: 判定の関数の結果の篩。結果（番号 0）が true であることと、引数（番号 1）の構成子が c で
あることが一致する（`Boolean{r | r = true ⇔ Pred.constructorIs value C}` を or・and・not で表す）。 -/
def testerPred (c : ConName) : Pred :=
  .or (.and (.compare .boolean .eq (.var 0) (.boolean true)) (.constructorIs (.var 1) c))
    (.and (.not (.compare .boolean .eq (.var 0) (.boolean true))) (.not (.constructorIs (.var 1) c)))

/-- 構成子 c の判定の関数 `isC[T…](value: D[T…]) -> Boolean{…}` の宣言。 -/
def testerDecl (c : ConName) (cd : ConDecl) : FunDecl :=
  { tparams := List.replicate cd.ntys TypeCtx.valueParam, neffs := 0,
    names := ["value"], params := [.data cd.data ((List.range cd.ntys).map Ty.tvar)],
    ret := .refined (.base .boolean) (testerPred c), eff := Eff.empty }

/-- 通常の定義を先に引き、次にフィールドを取り出す関数、最後に構成子の判定の関数を引く。宣言と脱糖後の Σ が同じ
優先順を使う。判定の関数と同名の定義・取り出しの関数は整形式が拒む。 -/
def Program.lookupFun {α : Type} (p : Program) (ordinary : Def → α)
    (accessor : ConName → ConDecl → Nat → List ConName → α) (tester : ConName → ConDecl → α) (f : FunName) : Option α :=
  match p.defs f with
  | some d => some (ordinary d)
  | none => match p.accessors f with
      | some (c, k) => (p.cons c).map fun cd => accessor c cd k (accessorConstructors p.dataConstructors cd k)
      | none => match p.testers f with
          | none => none
          | some c => (p.cons c).map fun cd => tester c cd

/-- 本体ごとの view を渡す宣言の表。 -/
def Program.declarationsFor (p : Program) (view : CoverageView) : Declarations :=
  { view := view, funs := p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl,
    cons := p.cons, conFields := p.conFields, dataConstructors := p.dataConstructors, ops := p.ops, effects := p.effects,
    classes := p.classes, impls := fun i => (p.impls i).map ImplDecl.toImplSig,
    aliases := p.aliases, records := p.records, testers := p.testers,
    externals := p.externals, dataInfo := p.dataInfo, logic := p.logic }

def Program.declarations (p : Program) : Declarations := p.declarationsFor closedView

end Benitoite.Release.Refinement.Surface
