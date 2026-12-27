import Benitoite.Release.Refinement.ClosedEvaluation

/-! # 欄の観測を結ぶ述語と移送できる原子 -/
namespace Benitoite.Release.Refinement

/-- リストの要素を取り出す記号の適用。要素が data のときは名前と消した型引数を持つ。 -/
def listAtTerm (s : «Sort») (list index : Term)
    (resultData : Option (DataName × ErasedTyList) := none) : Term :=
  .app (.builtin .listAt) (listAtSig s resultData) [some list, some index]

/-- 観測を持たない要素を取り出す記号の適用（結果の位置は `unobserved`。設計書 4.11 節）。 -/
def listAtUnobservedTerm (list index : Term) : Term :=
  .app (.builtin .listAt) listAtUnobservedSig [some list, some index]

/-- 観測を持たない欄の射影の適用（結果の位置は `unobserved`。設計書 4.11 節）。 -/
def fieldProjTerm (d : DataName) (c : ConName) (k : Nat) (s : Term) : Term :=
  .app (.builtin (.fieldProj d c k)) fieldProjSig [some s]

/-- 観測を持たない欄の射影の項の解釈は、受け手の構成子の値の欄の観測そのものである。写しが定数の `none` を置いた形
（九十八回目の反例の形）と違い、欄の観測を濾さずに運ぶ。 -/
theorem fieldProjTerm_interpret {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName} {k : Nat}
    {s : Term} {fs : List (Option Observation)} (hs : s.interpret ι η = some (.dataValue c fs)) :
    (fieldProjTerm d c k s).interpret ι η = (fs[k]?).join := by
  simp [fieldProjTerm, fieldProjSig, Term.interpret, symArgs, hs, Observation.alignTo, SortSlot.viewSort,
    SymbolModel.applyRef, LogicBuiltin.evalFieldProj, SortSlot.resolve, Observation.sort]

/-- 受け手の観測が構成子 `c` の値でなければ（別の構成子の値か、data の値でないか、値が無いとき）、観測を持たない欄の
射影の項は値を持たない。 -/
theorem fieldProjTerm_interpret_of_ne {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName}
    {k : Nat} {s : Term} (hs : ∀ fs, s.interpret ι η ≠ some (.dataValue c fs)) :
    (fieldProjTerm d c k s).interpret ι η = none := by
  simp only [fieldProjTerm, fieldProjSig, Term.interpret, symArgs, SortSlot.resolve, Observation.alignTo,
    List.head?_cons, Option.bind_some, SortSlot.viewSort, List.tail_cons, SymbolModel.applyRef]
  cases h : s.interpret ι η with
  | none => simp [Observation.alignTo, LogicBuiltin.evalFieldProj, Observation.default]
  | some o =>
    by_cases ho : o.sort = .data
    · cases o <;> simp [Observation.sort] at ho
      rename_i c' fs
      have hc : c' ≠ c := fun hc => hs fs (by rw [h, hc])
      simp [Observation.alignTo, Observation.sort, LogicBuiltin.evalFieldProj, hc]
    · simp [Observation.alignTo, ho, LogicBuiltin.evalFieldProj, Observation.default]

/-- 観測を持たない要素の `listAt` の項の解釈は、範囲の内ではリストの要素の観測である（整形式でない範囲の対象は値を
持たない）。 -/
theorem listAtUnobservedTerm_interpret {ι : SymbolModel} {η : ObservationEnvModel} {s k : Term}
    {xs : List (Option Observation)} {i : Int} (hs : s.interpret ι η = some (.listValue xs))
    (hk : k.interpret ι η = some (.integer i)) (hi : 0 ≤ i ∧ i < (xs.length : Int)) :
    (listAtUnobservedTerm s k).interpret ι η = Observation.filterTarget (xs[i.toNat]?).join := by
  simp [listAtUnobservedTerm, listAtUnobservedSig, Term.interpret, symArgs, hs, hk, Observation.alignTo,
    SortSlot.viewSort, SymbolModel.applyRef, LogicBuiltin.eval, SortSlot.resolve, Observation.sort, hi]

/-- リストの部分を取り出す記号の適用。 -/
def listSliceTerm (list start stop : Term) : Term :=
  .app (.builtin .listSlice) listSliceSig [some list, some start, some stop]

/-- 正規表現の原子の比較の三つの形。 -/
inductive RegexAtomForm where
  | eqTrue
  | eqFalse
  | neTrue
  deriving DecidableEq

def RegexAtomForm.comparison : RegexAtomForm → Comparison
  | .eqTrue => .eq
  | .eqFalse => .eq
  | .neTrue => .ne

def RegexAtomForm.constant : RegexAtomForm → Bool
  | .eqTrue => true
  | .eqFalse => false
  | .neTrue => true

def RegexAtomForm.all : List RegexAtomForm := [.eqTrue, .eqFalse, .neTrue]

/-- 正規表現の全体一致の記号の適用。 -/
def regexMatchTerm (text pattern : Term) : Term :=
  .app (.builtin .regexMatch) regexMatchSig [some text, some pattern]

/-- スロットのままの正規表現の全体一致の記号の適用。 -/
def regexMatchTermSlots (text pattern : Option Term) : Term :=
  .app (.builtin .regexMatch) regexMatchSig [text, pattern]

/-- 正しいパターンかの記号の適用。 -/
def regexPatternTerm (pattern : Term) : Term :=
  .app (.builtin .regexPattern) regexPatternSig [some pattern]

/-- スロットのままの正しいパターンかの記号の適用。 -/
def regexPatternTermSlots (pattern : Option Term) : Term :=
  .app (.builtin .regexPattern) regexPatternSig [pattern]

/-- 比較の三つの形の正規表現の全体一致の原子。 -/
def regexMatchAtomForm (form : RegexAtomForm) (text pattern : Term) : Pred :=
  .compare .boolean form.comparison (regexMatchTerm text pattern) (.boolean form.constant)

/-- スロットのままの比較の三つの形の正規表現の全体一致の原子。 -/
def regexMatchAtomSlotsForm (form : RegexAtomForm) (text pattern : Option Term) : Pred :=
  .compare .boolean form.comparison (regexMatchTermSlots text pattern) (.boolean form.constant)

/-- 比較の三つの形の正しいパターンかの原子。 -/
def regexPatternAtomForm (form : RegexAtomForm) (pattern : Term) : Pred :=
  .compare .boolean form.comparison (regexPatternTerm pattern) (.boolean form.constant)

/-- スロットのままの比較の三つの形の正しいパターンかの原子。 -/
def regexPatternAtomSlotsForm (form : RegexAtomForm) (pattern : Option Term) : Pred :=
  .compare .boolean form.comparison (regexPatternTermSlots pattern) (.boolean form.constant)

/-- 比較の三つの形の、左右を入れ替えた正規表現の全体一致の原子。 -/
def regexMatchAtomFormSwapped (form : RegexAtomForm) (text pattern : Term) : Pred :=
  .compare .boolean form.comparison (.boolean form.constant) (regexMatchTerm text pattern)

/-- スロットのままの、左右を入れ替えた正規表現の全体一致の原子。 -/
def regexMatchAtomSlotsFormSwapped (form : RegexAtomForm) (text pattern : Option Term) : Pred :=
  .compare .boolean form.comparison (.boolean form.constant) (regexMatchTermSlots text pattern)

/-- 比較の三つの形の、左右を入れ替えた正しいパターンかの原子。 -/
def regexPatternAtomFormSwapped (form : RegexAtomForm) (pattern : Term) : Pred :=
  .compare .boolean form.comparison (.boolean form.constant) (regexPatternTerm pattern)

/-- スロットのままの、左右を入れ替えた正しいパターンかの原子。 -/
def regexPatternAtomSlotsFormSwapped (form : RegexAtomForm) (pattern : Option Term) : Pred :=
  .compare .boolean form.comparison (.boolean form.constant) (regexPatternTermSlots pattern)

/-- 正規表現の全体一致の原子。 -/
def regexMatchAtom (text pattern : Term) : Pred :=
  regexMatchAtomForm .eqTrue text pattern

/-- スロットのままの正規表現の全体一致の原子。 -/
def regexMatchAtomSlots (text pattern : Option Term) : Pred :=
  regexMatchAtomSlotsForm .eqTrue text pattern

/-- 正しいパターンかの原子。 -/
def regexPatternAtom (pattern : Term) : Pred :=
  regexPatternAtomForm .eqTrue pattern

/-- スロットのままの正しいパターンかの原子。 -/
def regexPatternAtomSlots (pattern : Option Term) : Pred :=
  regexPatternAtomSlotsForm .eqTrue pattern

@[simp] theorem regexMatchTerm_bind (ν : ObservationEnv) (text pattern : Term) :
    termBind ν (regexMatchTerm text pattern) =
      regexMatchTermSlots (termBind? ν text) (termBind? ν pattern) := by
  simp [regexMatchTerm, regexMatchTermSlots, termBind_app, bindSlots, slotBind]

@[simp] theorem regexPatternTerm_bind (ν : ObservationEnv) (pattern : Term) :
    termBind ν (regexPatternTerm pattern) =
      regexPatternTermSlots (termBind? ν pattern) := by
  simp [regexPatternTerm, regexPatternTermSlots, termBind_app, bindSlots, slotBind]

theorem regexMatchAtomForm_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (text pattern : Term) :
    predBind ν (regexMatchAtomForm form text pattern) =
      regexMatchAtomSlotsForm form (termBind? ν text) (termBind? ν pattern) := by
  cases form <;> simp [regexMatchAtomForm, regexMatchAtomSlotsForm, predBind,
    regexMatchTerm_bind]

theorem regexPatternAtomForm_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (pattern : Term) :
    predBind ν (regexPatternAtomForm form pattern) =
      regexPatternAtomSlotsForm form (termBind? ν pattern) := by
  cases form <;> simp [regexPatternAtomForm, regexPatternAtomSlotsForm, predBind,
    regexPatternTerm_bind]

theorem regexMatchAtomSlotsForm_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (text pattern : Option Term) :
    predBind ν (regexMatchAtomSlotsForm form text pattern) =
      regexMatchAtomSlotsForm form (slotBind ν text) (slotBind ν pattern) := by
  cases form <;> cases text <;> cases pattern <;>
    simp [regexMatchAtomSlotsForm, regexMatchTermSlots, predBind, bindSlots, slotBind]

theorem regexPatternAtomSlotsForm_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (pattern : Option Term) :
    predBind ν (regexPatternAtomSlotsForm form pattern) =
      regexPatternAtomSlotsForm form (slotBind ν pattern) := by
  cases form <;> cases pattern <;>
    simp [regexPatternAtomSlotsForm, regexPatternTermSlots, predBind, bindSlots, slotBind]

theorem regexMatchAtomFormSwapped_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (text pattern : Term) :
    predBind ν (regexMatchAtomFormSwapped form text pattern) =
      regexMatchAtomSlotsFormSwapped form (termBind? ν text) (termBind? ν pattern) := by
  cases form <;> simp [regexMatchAtomFormSwapped, regexMatchAtomSlotsFormSwapped, predBind,
    regexMatchTerm_bind]

theorem regexPatternAtomFormSwapped_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (pattern : Term) :
    predBind ν (regexPatternAtomFormSwapped form pattern) =
      regexPatternAtomSlotsFormSwapped form (termBind? ν pattern) := by
  cases form <;> simp [regexPatternAtomFormSwapped, regexPatternAtomSlotsFormSwapped, predBind,
    regexPatternTerm_bind]

theorem regexMatchAtomSlotsFormSwapped_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (text pattern : Option Term) :
    predBind ν (regexMatchAtomSlotsFormSwapped form text pattern) =
      regexMatchAtomSlotsFormSwapped form (slotBind ν text) (slotBind ν pattern) := by
  cases form <;> cases text <;> cases pattern <;>
    simp [regexMatchAtomSlotsFormSwapped, regexMatchTermSlots, predBind, bindSlots, slotBind]

theorem regexPatternAtomSlotsFormSwapped_bind (ν : ObservationEnv) (form : RegexAtomForm)
    (pattern : Option Term) :
    predBind ν (regexPatternAtomSlotsFormSwapped form pattern) =
      regexPatternAtomSlotsFormSwapped form (slotBind ν pattern) := by
  cases form <;> cases pattern <;>
    simp [regexPatternAtomSlotsFormSwapped, regexPatternTermSlots, predBind, bindSlots, slotBind]

@[simp] theorem regexMatchAtom_bind (ν : ObservationEnv) (text pattern : Term) :
    predBind ν (regexMatchAtom text pattern) =
      regexMatchAtomSlots (termBind? ν text) (termBind? ν pattern) := by
  simpa [regexMatchAtom, regexMatchAtomSlots] using
    regexMatchAtomForm_bind ν .eqTrue text pattern

@[simp] theorem regexPatternAtom_bind (ν : ObservationEnv) (pattern : Term) :
    predBind ν (regexPatternAtom pattern) =
      regexPatternAtomSlots (termBind? ν pattern) := by
  simpa [regexPatternAtom, regexPatternAtomSlots] using
    regexPatternAtomForm_bind ν .eqTrue pattern

theorem regexMatchAtomSlots_bind (ν : ObservationEnv) (text pattern : Option Term) :
    predBind ν (regexMatchAtomSlots text pattern) =
      regexMatchAtomSlots (slotBind ν text) (slotBind ν pattern) := by
  simpa [regexMatchAtomSlots] using
    regexMatchAtomSlotsForm_bind ν .eqTrue text pattern

theorem regexPatternAtomSlots_bind (ν : ObservationEnv) (pattern : Option Term) :
    predBind ν (regexPatternAtomSlots pattern) =
      regexPatternAtomSlots (slotBind ν pattern) := by
  simpa [regexPatternAtomSlots] using
    regexPatternAtomSlotsForm_bind ν .eqTrue pattern

private theorem slotBind_condition (ν : ObservationEnv) (a : Term) (slot : Option Term)
    (h : slot = some a ∨ (slot = none ∧ a = .integer 0)) :
    slotBind ν slot = some (termBind ν a) ∨
      (slotBind ν slot = none ∧ termBind ν a = .integer 0) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · cases ht : termBind? ν a with
    | none => right; exact ⟨by simpa [slotBind] using ht, by simp [termBind, ht]⟩
    | some v => left; simp [slotBind, ht, termBind]
  · right; simp [slotBind, termBind, termBind?]

/-- 二つの二値の判定が一致することを、既存の論理結合で表す。 -/
def predicateIff (p q : Pred) : Pred :=
  .or (.and p q) (.and (.not p) (.not q))

/-- Float の等号は NaN 同士を含み、六つの分類はゼロの符号も区別する。 -/
def floatFieldRelation (w : FloatWidth) (a b : Term) : Pred :=
  .and (.or (.compare (match w with | .binary32 => .float32 | .binary64 => .float64) .eq a b)
    (.and (.floatClass w .nan a) (.floatClass w .nan b)))
    ([FloatClass.finite, .nan, .positiveInfinity, .negativeInfinity, .positiveZero, .negativeZero].foldr
      (fun c p => .and (predicateIff (.floatClass w c a) (.floatClass w c b)) p) .truth)

/-- 構成子の有限列の各判定を保存する。 -/
def constructorFieldRelation (cs : List ConName) (a b : Term) : Pred :=
  cs.foldr (fun c p => .and (predicateIff (.constructorIs a c) (.constructorIs b c)) p) .truth

/-- 値の比較と、その sort で観測できる測度を結ぶ。 -/
def fieldRelation (s : «Sort») (cs : List ConName) (m : Option Measure) (a b : Term) : Pred :=
  match m with
  | some m => .eq (.measure m a) (.measure m b)
  | none => match s with
    | .integer => .eq a b
    | .float64 => floatFieldRelation .binary64 a b
    | .float32 => floatFieldRelation .binary32 a b
    | .character => .and (.compare .character .eq a b) (.eq (.measure .characterCode a) (.measure .characterCode b))
    | .string => .and (.compare .string .eq a b)
        (.and (.eq (.measure .stringBytes a) (.measure .stringBytes b))
          (.eq (.measure .stringCharacters a) (.measure .stringCharacters b)))
    | .decimal | .boolean | .unit => .compare s .eq a b
    | .list => .and (.eq (.measure .listLength a) (.measure .listLength b)) (.obsEq .list a b)
    | .bytes => .eq (.measure .bytesLength a) (.measure .bytesLength b)
    | .map => .eq (.measure .mapSize a) (.measure .mapSize b)
    | .set => .eq (.measure .setSize a) (.measure .setSize b)
    | .data => .and (constructorFieldRelation cs a b) (.dataEq a b)
    | .target _ => .truth

/-- 測度の入力 sort と、data の空でない構成子列を照合する。対象の所属は列挙しない。 -/
def FieldRelation.Valid (s : «Sort») (cs : List ConName) : Option Measure → Prop
  | some m => s = m.input
  | none => match s with | .target _ => False | .data => cs ≠ [] | _ => True

instance (s : «Sort») (cs : List ConName) (m : Option Measure) :
    Decidable (FieldRelation.Valid s cs m) := by
  cases m with
  | some m => exact inferInstanceAs (Decidable (s = m.input))
  | none => cases s <;> simp only [FieldRelation.Valid] <;> infer_instance

/-- 関係の形成から、両辺の元の sort を取り出す。 -/
theorem fieldRelation_sorted {Γ : Ctx} {s : «Sort»} {cs : List ConName} {m : Option Measure}
    {a b : Term} (valid : FieldRelation.Valid s cs m)
    (h : (fieldRelation s cs m a b).Sorted Γ none) : a.HasSort Γ s ∧ b.HasSort Γ s := by
  cases m with
  | some m =>
      subst s
      exact ⟨⟨h.1.1,h.1.2.1⟩,⟨h.2.1,h.2.2.1⟩⟩
  | none =>
      cases s with
      | integer => exact h
      | character | string => exact h.1.2
      | decimal | boolean | unit => exact h.2
      | float64 | float32 => exact h.1.1.2
      | list => exact ⟨h.2.2.1, h.2.2.2⟩
      | bytes | map | set => exact ⟨⟨h.1.1,h.1.2.1⟩,⟨h.2.1,h.2.2.1⟩⟩
      | data =>
          cases cs with
          | nil => exact False.elim (valid rfl)
          | cons c cs => exact h.2.2
      | target k => exact False.elim valid

@[simp] theorem predicateIff_bind (ν : ObservationEnv) (p q : Pred) :
    predBind ν (predicateIff p q) = predicateIff (predBind ν p) (predBind ν q) := rfl

@[simp] theorem floatFieldRelation_bind (ν : ObservationEnv) (w : FloatWidth) (a b : Term) :
    predBind ν (floatFieldRelation w a b) = floatFieldRelation w (termBind ν a) (termBind ν b) := rfl

@[simp] theorem constructorFieldRelation_bind (ν : ObservationEnv) (cs : List ConName) (a b : Term) :
    predBind ν (constructorFieldRelation cs a b) = constructorFieldRelation cs (termBind ν a) (termBind ν b) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [constructorFieldRelation, List.foldr_cons, predBind, predicateIff_bind] at *; rw [ih]

@[simp] theorem fieldRelation_bind (ν : ObservationEnv) (s : «Sort») (cs : List ConName)
    (m : Option Measure) (a b : Term) :
    predBind ν (fieldRelation s cs m a b) = fieldRelation s cs m (termBind ν a) (termBind ν b) := by
  cases m with
  | some m => rfl
  | none => cases s <;> simp [fieldRelation, predBind, floatFieldRelation_bind, constructorFieldRelation_bind]

/-- 数値又は値の等号で比較の結果を保存する sort。 -/
def FieldRelation.Scalar (s : «Sort») : Prop :=
  s = .character ∨ s = .decimal ∨ s = .float64 ∨ s = .float32 ∨
    s = .boolean ∨ s = .string ∨ s = .unit

/-- 欄の関係の下で同じ二値を返す原子の組。比較のもう一方の項は固定する。 -/
inductive FieldAtom : «Sort» → List ConName → Term → Term → Pred → Pred → Prop where
  | compareLeft {s cs a b} (hs : FieldRelation.Scalar s) (o : Comparison) (t : Term) :
      FieldAtom s cs a b (.compare s o a t) (.compare s o b t)
  | compareRight {s cs a b} (hs : FieldRelation.Scalar s) (o : Comparison) (t : Term) :
      FieldAtom s cs a b (.compare s o t a) (.compare s o t b)
  | charactersIn {cs a b} (lo hi : Char) :
      FieldAtom .string cs a b (.charactersIn a lo hi) (.charactersIn b lo hi)
  | floatClass {cs a b} (w : FloatWidth) (c : FloatClass) :
      FieldAtom (match w with | .binary32 => .float32 | .binary64 => .float64) cs a b
        (.floatClass w c a) (.floatClass w c b)
  | constructorIs {cs a b} (c : ConName) (hc : c ∈ cs) :
      FieldAtom .data cs a b (.constructorIs a c) (.constructorIs b c)
  | regexMatchSubject {cs a b} (form : RegexAtomForm)
      (textA textB patternSlot : Option Term)
      (hA : textA = some a ∨ (textA = none ∧ a = .integer 0))
      (hB : textB = some b ∨ (textB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexMatchAtomSlotsForm form textA patternSlot)
        (regexMatchAtomSlotsForm form textB patternSlot)
  | regexMatchPattern {cs a b} (form : RegexAtomForm)
      (textSlot patternA patternB : Option Term)
      (hA : patternA = some a ∨ (patternA = none ∧ a = .integer 0))
      (hB : patternB = some b ∨ (patternB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexMatchAtomSlotsForm form textSlot patternA)
        (regexMatchAtomSlotsForm form textSlot patternB)
  | regexPatternArg {cs a b} (form : RegexAtomForm)
      (patternA patternB : Option Term)
      (hA : patternA = some a ∨ (patternA = none ∧ a = .integer 0))
      (hB : patternB = some b ∨ (patternB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexPatternAtomSlotsForm form patternA)
        (regexPatternAtomSlotsForm form patternB)
  | regexMatchSubjectSwapped {cs a b} (form : RegexAtomForm)
      (textA textB patternSlot : Option Term)
      (hA : textA = some a ∨ (textA = none ∧ a = .integer 0))
      (hB : textB = some b ∨ (textB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexMatchAtomSlotsFormSwapped form textA patternSlot)
        (regexMatchAtomSlotsFormSwapped form textB patternSlot)
  | regexMatchPatternSwapped {cs a b} (form : RegexAtomForm)
      (textSlot patternA patternB : Option Term)
      (hA : patternA = some a ∨ (patternA = none ∧ a = .integer 0))
      (hB : patternB = some b ∨ (patternB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexMatchAtomSlotsFormSwapped form textSlot patternA)
        (regexMatchAtomSlotsFormSwapped form textSlot patternB)
  | regexPatternArgSwapped {cs a b} (form : RegexAtomForm)
      (patternA patternB : Option Term)
      (hA : patternA = some a ∨ (patternA = none ∧ a = .integer 0))
      (hB : patternB = some b ∨ (patternB = none ∧ b = .integer 0)) :
      FieldAtom .string cs a b
        (regexPatternAtomSlotsFormSwapped form patternA)
        (regexPatternAtomSlotsFormSwapped form patternB)
  | reverse {s cs a b p q} : FieldAtom s cs a b p q → FieldAtom s cs a b q p

/-- 原子の組の構文上の条件は同時置換で保存される。 -/
theorem FieldAtom.bind {s cs a b p q} (h : FieldAtom s cs a b p q) (ν : ObservationEnv) :
    FieldAtom s cs (termBind ν a) (termBind ν b) (predBind ν p) (predBind ν q) := by
  induction h with
  | compareLeft hs o t => exact .compareLeft hs o (termBind ν t)
  | compareRight hs o t => exact .compareRight hs o (termBind ν t)
  | charactersIn lo hi => exact .charactersIn lo hi
  | floatClass w c => exact .floatClass w c
  | constructorIs c hc => exact .constructorIs c hc
  | regexMatchSubject form textA textB patternSlot hA hB =>
      simpa only [regexMatchAtomSlotsForm_bind] using
        (FieldAtom.regexMatchSubject (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (textA := slotBind ν textA) (textB := slotBind ν textB)
          (patternSlot := slotBind ν patternSlot)
          (slotBind_condition ν _ textA hA) (slotBind_condition ν _ textB hB))
  | regexMatchPattern form textSlot patternA patternB hA hB =>
      simpa only [regexMatchAtomSlotsForm_bind] using
        (FieldAtom.regexMatchPattern (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (textSlot := slotBind ν textSlot)
          (patternA := slotBind ν patternA) (patternB := slotBind ν patternB)
          (slotBind_condition ν _ patternA hA) (slotBind_condition ν _ patternB hB))
  | regexPatternArg form patternA patternB hA hB =>
      simpa only [regexPatternAtomSlotsForm_bind] using
        (FieldAtom.regexPatternArg (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (patternA := slotBind ν patternA) (patternB := slotBind ν patternB)
          (slotBind_condition ν _ patternA hA) (slotBind_condition ν _ patternB hB))
  | regexMatchSubjectSwapped form textA textB patternSlot hA hB =>
      simpa only [regexMatchAtomSlotsFormSwapped_bind] using
        (FieldAtom.regexMatchSubjectSwapped (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (textA := slotBind ν textA) (textB := slotBind ν textB)
          (patternSlot := slotBind ν patternSlot)
          (slotBind_condition ν _ textA hA) (slotBind_condition ν _ textB hB))
  | regexMatchPatternSwapped form textSlot patternA patternB hA hB =>
      simpa only [regexMatchAtomSlotsFormSwapped_bind] using
        (FieldAtom.regexMatchPatternSwapped (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (textSlot := slotBind ν textSlot)
          (patternA := slotBind ν patternA) (patternB := slotBind ν patternB)
          (slotBind_condition ν _ patternA hA) (slotBind_condition ν _ patternB hB))
  | regexPatternArgSwapped form patternA patternB hA hB =>
      simpa only [regexPatternAtomSlotsFormSwapped_bind] using
        (FieldAtom.regexPatternArgSwapped (form := form) (cs := _)
          (a := termBind ν _) (b := termBind ν _)
          (patternA := slotBind ν patternA) (patternB := slotBind ν patternB)
          (slotBind_condition ν _ patternA hA) (slotBind_condition ν _ patternB hB))
  | reverse _ ih => exact .reverse ih

end Benitoite.Release.Refinement
