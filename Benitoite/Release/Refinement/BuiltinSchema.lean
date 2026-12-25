import Benitoite.Release.Refinement.BuiltinFacts
import Benitoite.Release.Refinement.ScalarLogic
import Benitoite.Release.Refinement.FieldAtomSound
import Benitoite.Release.Refinement.ValueBindingRelation

/-! # 登録済みの有限な論理補題の節 -/
namespace Benitoite.Release.Refinement

namespace BuiltinSchema

def implies (p q : Pred) : Pred := .or (.not p) q

def parsePatterns : List String → Option (List Regex)
  | [] => some []
  | pattern :: patterns =>
      match Regex.parse pattern, parsePatterns patterns with
      | some r, some rs => some (r :: rs)
      | _, _ => none

/-- 負のパターンのうち解析できるものだけを残す。解析できないパターンは一致しない。 -/
def validPatternStrings : List String → List String
  | [] => []
  | pattern :: patterns =>
      match Regex.parse pattern with
      | some _ => pattern :: validPatternStrings patterns
      | none => validPatternStrings patterns

theorem mem_validPatternStrings {p : String} {ps : List String} :
    p ∈ validPatternStrings ps ↔ p ∈ ps ∧ (Regex.parse p).isSome := by
  induction ps with
  | nil => simp [validPatternStrings]
  | cons q qs ih =>
      unfold validPatternStrings
      split
      · rename_i r hr
        change p ∈ q :: validPatternStrings qs ↔ p ∈ q :: qs ∧ (Regex.parse p).isSome = true
        constructor
        · intro h
          rcases List.mem_cons.mp h with hpq | hmem
          · subst hpq
            exact ⟨List.mem_cons.mpr (Or.inl rfl), by simp [hr]⟩
          · have hp := ih.mp hmem
            exact ⟨List.mem_cons.mpr (Or.inr hp.1), hp.2⟩
        · intro h
          rcases h with ⟨hmem, his⟩
          rcases List.mem_cons.mp hmem with hpq | hmem'
          · subst hpq
            exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨hmem', his⟩))
      · rename_i hn
        have hq : (Regex.parse q).isSome = false := by simp [hn]
        change p ∈ validPatternStrings qs ↔ p ∈ q :: qs ∧ (Regex.parse p).isSome = true
        constructor
        · intro hmem
          have hp := ih.mp hmem
          exact ⟨List.mem_cons.mpr (Or.inr hp.1), hp.2⟩
        · intro h
          rcases h with ⟨hmem, his⟩
          rcases List.mem_cons.mp hmem with hpq | hmem'
          · subst hpq
            simp [hq] at his
          · exact ih.mpr ⟨hmem', his⟩

theorem parsePatterns_validPatternStrings (ps : List String) :
    ∃ rs, parsePatterns (validPatternStrings ps) = some rs := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons q qs ih =>
      unfold validPatternStrings
      split
      · rename_i r hr
        obtain ⟨rs, hrs⟩ := ih
        exact ⟨r :: rs, by simp [parsePatterns, hr, hrs]⟩
      · exact ih

def regexConjunction : List Pred → Pred
  | [] => .truth
  | [p] => p
  | p :: ps => .and p (regexConjunction ps)

def regexDisjunction : List Pred → Pred
  | [] => .falsity
  | [p] => p
  | p :: ps => .or p (regexDisjunction ps)

/-- 文字列の符号（Lean の `code : String → Nat` と同じ、小さい桁から並べた位取り）。 -/
private def patternCharCode : List Char → Nat
  | [] => 0
  | c :: cs => c.toNat + 1 + 1114113 * patternCharCode cs

def patternCode (pattern : String) : Nat := patternCharCode pattern.toList

private def insertPattern (p : String) : List String → List String
  | [] => [p]
  | q :: qs =>
      if p = q then q :: qs
      else if patternCode p < patternCode q then p :: q :: qs
      else q :: insertPattern p qs

/-- パターンを正準の順に並べ、重複を除く。 -/
def canonicalPatterns : List String → List String
  | [] => []
  | p :: ps => insertPattern p (canonicalPatterns ps)

theorem mem_insertPattern (p x : String) (xs : List String) :
    x ∈ insertPattern p xs ↔ x = p ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertPattern]
  | cons q qs ih =>
      unfold insertPattern
      split
      · rename_i hpq
        subst hpq
        simp
      · split
        · simp
        · simp only [List.mem_cons, ih]
          constructor
          · intro h
            rcases h with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · intro h
            rcases h with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)

theorem mem_canonicalPatterns (p : String) (ps : List String) :
    p ∈ canonicalPatterns ps ↔ p ∈ ps := by
  induction ps with
  | nil => simp [canonicalPatterns]
  | cons q qs ih =>
      simp only [canonicalPatterns, mem_insertPattern, List.mem_cons]
      rw [ih]

def regexUnsatPredicate (text : Term) (pos neg : List String) : Pred :=
  let pos := canonicalPatterns pos
  let neg := canonicalPatterns neg
  implies
    (regexConjunction (pos.map fun p => regexMatchAtom text (.string p)))
    (regexDisjunction (neg.map fun p => regexMatchAtom text (.string p)))

def regexLengthBoundPredicate (text : Term) (lo : Nat) (hi : Option Nat) : Pred :=
  let count := .measure .stringCharacters text
  match hi with
  | none => .le (.integer (Int.ofNat lo)) count
  | some upper => .and (.le (.integer (Int.ofNat lo)) count)
      (.le count (.integer (Int.ofNat upper)))

def regexLengthPredicate (pattern : String) (text : Term) (lo : Nat) (hi : Option Nat) : Pred :=
  implies (regexMatchAtom text (.string pattern)) (regexLengthBoundPredicate text lo hi)

def regexCharsPredicate (pattern : String) (lo hi : Char) (text : Term) : Pred :=
  implies (regexMatchAtom text (.string pattern)) (.charactersIn text lo hi)

def charactersBytesBoundPredicate (text : Term) (lo hi : Char) : Pred :=
  .and
    (.le (.scale (Int.ofNat lo.utf8Size) (.measure .stringCharacters text))
      (.measure .stringBytes text))
    (.le (.measure .stringBytes text)
      (.scale (Int.ofNat hi.utf8Size) (.measure .stringCharacters text)))

def charactersBytesPredicate (text : Term) (lo hi : Char) : Pred :=
  implies (.charactersIn text lo hi) (charactersBytesBoundPredicate text lo hi)

def regexPatternOfMatchPredicate (text pattern : Term) : Pred :=
  implies (regexMatchAtom text pattern) (regexPatternAtom pattern)

/-- 整数の `div`・`mod` の記号の署名。 -/
def intDivSig : SymbolSig :=
  ⟨[.fixed .integer, .fixed .integer], .fixed .integer, none, []⟩

def intDivApp (a : Term) (k : Int) : Term :=
  .app (.builtin .intDiv) intDivSig [some a, some (.integer k)]

def intModApp (a : Term) (k : Int) : Term :=
  .app (.builtin .intMod) intDivSig [some a, some (.integer k)]

/-- 定数の除数 `k ≠ 0` の商と余りの関係。`a = k * intDiv(a, k) + intMod(a, k)` と、
余りの符号と大きさの範囲の連言である。 -/
def divModPredicate (k : Int) (a : Term) : Pred :=
  let limit := Int.ofNat (k.natAbs - 1)
  let q := intDivApp a k
  let r := intModApp a k
  .and
    (.eq a (.add (.scale k q) r))
    (.or
      (.and (.le (.integer 0) a)
        (.and (.le (.integer 0) r) (.le r (.integer limit))))
      (.and (.lt a (.integer 0))
        (.and (.le (.neg (.integer limit)) r) (.le r (.integer 0)))))

/-- 置換で変数の像が無いときも、引数のスロットに既定の 0 を渡すための項。 -/
def stableInteger (t : Term) : Term := .add t (.integer 0)

/-- 部分リストの長さが区間の幅に等しい。 -/
def listSliceLengthPredicate (x a b : Term) : Pred :=
  implies
    (.and (.le (.integer 0) a) (.and (.le a b) (.le b (.measure .listLength x))))
    (.eq (.measure .listLength (listSliceTerm x (stableInteger a) (stableInteger b)))
      (.add b (.neg a)))

/-- 部分リストの要素が元のリストの対応する要素と要素の sort の関係を持つ。 -/
def listAtSlicePredicate (resultData : Option (DataName × ErasedTyList))
    (sort : «Sort») (cs : List ConName) (x a b i : Term) : Pred :=
  implies
    (.and (.le (.integer 0) a)
      (.and (.le a b)
        (.and (.le b (.measure .listLength x))
          (.and (.le (.integer 0) i) (.lt i (.add b (.neg a)))))))
    (fieldRelation sort cs none
      (listAtTerm sort (listSliceTerm x (stableInteger a) (stableInteger b)) (stableInteger i) resultData)
      (listAtTerm sort x (.add a i) resultData))

/-- 全体の部分リストは元のリストと観測の構造が等しい。 -/
def listSliceWholePredicate (x : Term) : Pred :=
  .obsEq .list (listSliceTerm x (.integer 0) (.measure .listLength x)) x

def scalarOrder (s : «Sort») (r : ScalarRule) (a b c : Term) : Pred :=
  match r with
  | .eqSymm => implies (.compare s .eq a b) (.compare s .eq b a)
  | .eqTrans => implies (.and (.compare s .eq a b) (.compare s .eq b c)) (.compare s .eq a c)
  | .ltTrans => implies (.and (.compare s .lt a b) (.compare s .lt b c)) (.compare s .lt a c)
  | .leTrans => implies (.and (.compare s .le a b) (.compare s .le b c)) (.compare s .le a c)
  | .ltLe => implies (.and (.compare s .lt a b) (.compare s .le b c)) (.compare s .lt a c)
  | .leLt => implies (.and (.compare s .le a b) (.compare s .lt b c)) (.compare s .lt a c)

def scalarRules : List ScalarRule := [.eqSymm, .eqTrans, .ltTrans, .leTrans, .ltLe, .leLt]
def equalityRules : List ScalarRule := [.eqSymm, .eqTrans]
def measures : List Measure := [.stringBytes, .stringCharacters, .listLength,
  .bytesLength, .mapSize, .setSize, .characterCode]
def sorts : List «Sort» := [.integer, .character, .float64, .float32, .decimal,
  .boolean, .unit, .string, .list, .bytes, .map, .set, .data,
  .target .path, .target .host, .target .endpoint]
def classes : List FloatClass := [.finite, .nan, .positiveInfinity,
  .negativeInfinity, .positiveZero, .negativeZero]
def comparisons : List Comparison := [.eq, .ne, .lt, .le, .gt, .ge]

def observationAtom (s : «Sort») (t : Term) : Pred := match s with
  | .integer => .eq t (.integer 0)
  | .character => .compare .character .eq t (.character '\x00')
  | .float64 => .compare .float64 .eq t (.float64 0)
  | .float32 => .compare .float32 .eq t (.float32 0)
  | .decimal => .compare .decimal .eq t (.decimal 0 0)
  | .boolean => .compare .boolean .eq t (.boolean false)
  | .unit => .compare .unit .eq t .unitValue
  | .string => .compare .string .eq t (.string "")
  | .list => .le (.integer 0) (.measure .listLength t)
  | .bytes => .le (.integer 0) (.measure .bytesLength t)
  | .map => .le (.integer 0) (.measure .mapSize t)
  | .set => .le (.integer 0) (.measure .setSize t)
  | .data => .constructorIs t ""
  | .target k => .member k t .top

def comparisonInteger (o : Comparison) (a b : Term) : Pred := match o with
  | .eq => .eq a b | .ne => .not (.eq a b)
  | .lt => .lt a b | .le => .le a b | .gt => .lt b a | .ge => .le b a

def characterCompare (o : Comparison) (a b : Term) : Pred :=
  let p := .compare .character o a b
  let q := comparisonInteger o (.measure .characterCode a) (.measure .characterCode b)
  .and (implies p q) (implies q p)

def floatSort : FloatWidth → «Sort»
  | .binary32 => .float32 | .binary64 => .float64

/-- negativeは、この定数の符号である。floatClassのゼロの節は、
正のゼロを負のゼロと、負のゼロを正のゼロと比較し、数としての等号を示す。 -/
def floatZero (w : FloatWidth) (negative : Bool) : Term := match w with
  | .binary32 => .float32 (if negative then 2147483648 else 0)
  | .binary64 => .float64 (if negative then 9223372036854775808 else 0)

def floatPartition (w : FloatWidth) (a : Term) : Pred :=
  let fin := .floatClass w .finite a
  let nan := .floatClass w .nan a
  let pos := .floatClass w .positiveInfinity a
  let neg := .floatClass w .negativeInfinity a
  .and (.or (.or (.or fin nan) pos) neg)
    (.and (.not (.and fin (.or (.or nan pos) neg)))
      (.and (.not (.and nan (.or pos neg))) (.not (.and pos neg))))

def floatClass (w : FloatWidth) (c : FloatClass) (a b : Term) : Pred :=
  .and (floatPartition w a) (match c with
  | .finite => implies (.floatClass w .finite a)
      (.and (.not (.floatClass w .nan a))
        (.and (.not (.floatClass w .positiveInfinity a)) (.not (.floatClass w .negativeInfinity a))))
  | .nan => implies (.floatClass w .nan a)
      (.and (.not (.compare (floatSort w) .eq a b))
        (.and (.not (.compare (floatSort w) .lt a b))
          (.and (.not (.compare (floatSort w) .le a b))
            (.and (.not (.compare (floatSort w) .gt a b)) (.not (.compare (floatSort w) .ge a b))))))
  | .positiveInfinity => implies (.and (.floatClass w .positiveInfinity a) (.floatClass w .finite b))
      (.and (.compare (floatSort w) .gt a b) (.not (.compare (floatSort w) .le a b)))
  | .negativeInfinity => implies (.and (.floatClass w .negativeInfinity a) (.floatClass w .finite b))
      (.and (.compare (floatSort w) .lt a b) (.not (.compare (floatSort w) .ge a b)))
  | .positiveZero => implies (.floatClass w .positiveZero a)
      (.and (.and (.floatClass w .finite a) (.compare (floatSort w) .eq a (floatZero w true)))
        (.not (.floatClass w .negativeZero a)))
  | .negativeZero => implies (.floatClass w .negativeZero a)
      (.and (.and (.floatClass w .finite a) (.compare (floatSort w) .eq a (floatZero w false)))
        (.not (.floatClass w .positiveZero a))))

/-- 関係の下で二つの原子を双方向へ移す有限の節。 -/
def fieldTransfer (s : «Sort») (cs : List ConName) (a b : Term) (p q : Pred) : List Pred :=
  [implies (.and (fieldRelation s cs none a b) p) q,
   implies (.and (fieldRelation s cs none a b) q) p]

/-- 比較の相手、文字の端点、構成子名は実際の項として渡す。 -/
def fieldCandidates (s : «Sort») (cs : List ConName) (arguments : List Term) : List Pred :=
  match arguments with
  | [a,b,t] =>
      ((if s ∈ [«Sort».character, .decimal, .float64, .float32, .boolean, .string, .unit] then
        comparisons.flatMap fun o =>
          fieldTransfer s cs a b (.compare s o a t) (.compare s o b t) ++
          fieldTransfer s cs a b (.compare s o t a) (.compare s o t b)
       else []) ++
      (match s,t with
       | .data, .string c => if c ∈ cs then
           fieldTransfer .data cs a b (.constructorIs a c) (.constructorIs b c) else []
       | _, _ => [])) ++
      (if s = «Sort».string then
        RegexAtomForm.all.flatMap fun form =>
          fieldTransfer .string cs a b
            (regexMatchAtomForm form a t) (regexMatchAtomForm form b t) ++
          fieldTransfer .string cs a b
            (regexMatchAtomForm form t a) (regexMatchAtomForm form t b)
       else [])
  | [a,b,.character lo,.character hi] =>
      if s = .string then fieldTransfer .string cs a b (.charactersIn a lo hi) (.charactersIn b lo hi)
      else []
  | [a,b] =>
      ((match s with | .float32 => [FloatWidth.binary32] | .float64 => [.binary64] | _ => []).flatMap fun w =>
        classes.flatMap fun c =>
          fieldTransfer (floatSort w) cs a b (.floatClass w c a) (.floatClass w c b)) ++
      (if s = «Sort».string then
        RegexAtomForm.all.flatMap fun form =>
          fieldTransfer .string cs a b
            (regexPatternAtomForm form a) (regexPatternAtomForm form b)
       else [])
  | _ => []

mutual
  private def observationEq : Observation → Observation → Bool
    | .integer a, .integer b => decide (a = b)
    | .character a, .character b => decide (a = b)
    | .float64 a, .float64 b => decide (a = b)
    | .float32 a, .float32 b => decide (a = b)
    | .decimal a s, .decimal b t => decide (a = b ∧ s = t)
    | .boolean a, .boolean b => decide (a = b)
    | .unitValue, .unitValue => true
    | .string a, .string b => decide (a = b)
    | .listValue xs, .listValue ys | .setValue xs, .setValue ys => observationSlotsEq xs ys
    | .bytesValue xs, .bytesValue ys => decide (xs = ys)
    | .mapValue ks vs, .mapValue ls ws => observationSlotsEq ks ls && observationSlotsEq vs ws
    | .dataValue c xs, .dataValue d ys => decide (c = d) && observationSlotsEq xs ys
    | .targetValue a t, .targetValue b u => decide (a = b ∧ t = u)
    | _, _ => false
  private def observationSlotEq : Option Observation → Option Observation → Bool
    | none, none => true
    | some a, some b => observationEq a b
    | _, _ => false
  private def observationSlotsEq : List (Option Observation) → List (Option Observation) → Bool
    | [], [] => true
    | a :: as, b :: bs => observationSlotEq a b && observationSlotsEq as bs
    | _, _ => false
end

mutual
  theorem observationEq_spec (a b : Observation) : observationEq a b = true ↔ a = b := by
    cases a <;> cases b <;>
      simp [observationEq, observationSlotsEq_spec, Bool.and_eq_true]
  theorem observationSlotEq_spec (a b : Option Observation) : observationSlotEq a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [observationSlotEq, observationEq_spec]
  theorem observationSlotsEq_spec (as bs : List (Option Observation)) :
      observationSlotsEq as bs = true ↔ as = bs := by
    cases as <;> cases bs <;> simp [observationSlotsEq, observationSlotEq_spec, observationSlotsEq_spec, Bool.and_eq_true]
end

/-- 閉じた両項の観測を、欠けたスロットも含めて構造で照合する。観測は `Term.observeExact` で行い、
欄に項があるのにその観測が失敗した項と、記号の適用を含む項は受けない（全域のモデルは欄の項を既定値や
記号の意味で読むので、部分の観測と値が食い違う）。 -/
def sameClosedObservation (a b : Term) : Bool :=
  decide (a.Closed ∧ b.Closed) &&
    match a.observeExact (fun _ => none), b.observeExact (fun _ => none) with
    | some x, some y => observationEq x y
    | _, _ => false

/-- 同じ観測を持ち、その観測がどの記号の意味でも全域のモデルの値と一致する閉じた二項だけを受ける。 -/
theorem sameClosedObservation_sound {a b : Term} (h : sameClosedObservation a b = true) :
    a.Closed ∧ b.Closed ∧ ∃ o, a.observe (fun _ => none) = some o ∧ b.observe (fun _ => none) = some o ∧
      a.interpret ι (fun _ => none) = some o ∧ b.interpret ι (fun _ => none) = some o := by
  simp only [sameClosedObservation, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨closed, h⟩ := h
  split at h
  · rename_i x y hx hy
    have he := (observationEq_spec x y).mp h
    subst he
    obtain ⟨ha1, ha2⟩ := Term.observeExact_sound (ι := ι) hx
    obtain ⟨hb1, hb2⟩ := Term.observeExact_sound (ι := ι) hy
    exact ⟨closed.1, closed.2, x, ha1, hb1, ha2, hb2⟩
  · cases h

/-- 測度の部分評価が不能でも、同じ閉じた観測の全七測度を結ぶ。 -/
def measuredCandidates (a b : Term) : List Pred :=
  if sameClosedObservation a b then
    measures.map fun m => .eq (.measure m a) (.measure m b)
  else []

/-- 記号の適用のうち、組込みの記号だけで閉じた引数からなるもの。 -/
def builtinAppNoApp : Term → Bool
  | .app (.builtin _) sig args =>
      match sig.result with
      | .fixed _ => noAppSlots args
      | _ => false
  | _ => false

/-- 型変数の割当や記号の意味に依らず、深い見方の値が定まる項。 -/
def cleanModel (t : Term) : Bool := t.noApp || builtinAppNoApp t

theorem cleanModel_of_noApp {t : Term} (h : t.noApp = true) : cleanModel t = true := by
  simp [cleanModel, h]

theorem cleanModel_app {b : LogicBuiltin} {sig : SymbolSig} {args : List (Option Term)}
    {s : «Sort»} (hr : sig.result = .fixed s) (h : noAppSlots args = true) :
    cleanModel (Term.app (.builtin b) sig args) = true := by
  simp [cleanModel, Term.noApp, builtinAppNoApp, hr, h]

private theorem symArgs_model_irrel_noApp {η : ObservationEnvModel}
    {ι ι' : SymbolModel} (ss : List SortSlot) (args : List (Option Term))
    (h : noAppSlots args = true) :
    symArgs ι η ss args = symArgs ι' η ss args := by
  induction args generalizing ss with
  | nil => rfl
  | cons x xs ih =>
    simp only [noAppSlots, Bool.and_eq_true] at h
    cases x with
    | none => simp only [symArgs, ih ss.tail h.2]
    | some t =>
      simp only [symArgs]
      rw [Term.interpret_model_irrel (ι := ι) (ι' := ι') (t := t) h.1, ih ss.tail h.2]
  termination_by structural args

theorem dataSeeG_model_irrel_clean {η : ObservationEnvModel} {ι' : SymbolModel}
    {t : Term} (h : cleanModel t = true) :
    dataSeeG ι η t = dataSeeG ι' η t := by
  by_cases hna : t.noApp = true
  · exact dataSeeG_model_irrel hna
  · have hb : builtinAppNoApp t = true := by
      simp [cleanModel, hna] at h
      exact h
    cases t with
    | app f sig args =>
      cases f with
      | builtin b =>
        cases hr : sig.result with
        | fixed s =>
          simp only [builtinAppNoApp, hr] at hb
          simp only [dataSeeG, dataViewG, dataSeeView, Term.interpret, SymbolModel.applyRef_builtin,
            SortSlot.resolve, hr]
          rw [symArgs_model_irrel_noApp (ι := ι) (ι' := ι') sig.arguments args hb]
        | tvar i => simp [builtinAppNoApp, hr] at hb
        | unobserved => simp [builtinAppNoApp, hr] at hb
      | defined name => simp [builtinAppNoApp] at hb
      | param index => simp [builtinAppNoApp] at hb
    | _ => simp [builtinAppNoApp] at hb

theorem termInterpret_model_irrel_clean {η : ObservationEnvModel} {ι' : SymbolModel}
    {t : Term} (h : cleanModel t = true) : t.interpret ι η = t.interpret ι' η := by
  by_cases hna : t.noApp = true
  · exact Term.interpret_model_irrel (ι' := ι') hna
  · have hb : builtinAppNoApp t = true := by
      simp [cleanModel, hna] at h
      exact h
    cases t with
    | app f sig args =>
      cases f with
      | builtin b =>
        cases hr : sig.result with
        | fixed s =>
          simp only [builtinAppNoApp, hr] at hb
          simp only [Term.interpret, SymbolModel.applyRef_builtin, SortSlot.resolve, hr]
          rw [symArgs_model_irrel_noApp (ι := ι) (ι' := ι') sig.arguments args hb]
        | tvar i => simp [builtinAppNoApp, hr] at hb
        | unobserved => simp [builtinAppNoApp, hr] at hb
      | defined name => simp [builtinAppNoApp] at hb
      | param index => simp [builtinAppNoApp] at hb
    | _ => simp [builtinAppNoApp] at hb

/-- 閉じた清い項の全域の解釈が、リストの観測を持つときだけ返す。 -/
def listObservationClosed (t : Term) : Option Observation :=
  match t.interpret SymbolModel.empty (fun _ => none) with
  | some o => if o.sort = .list then some o else none
  | none => none

theorem listObservationClosed_eq_some_iff {t : Term} {o : Observation} :
    listObservationClosed t = some o ↔
      t.interpret SymbolModel.empty (fun _ => none) = some o ∧ o.sort = .list := by
  unfold listObservationClosed
  cases h : t.interpret SymbolModel.empty (fun _ => none) with
  | none => simp [h]
  | some x =>
    by_cases hs : x.sort = .list
    · simp only [h, if_pos hs, Option.some.injEq]
      constructor
      · intro hxo
        exact ⟨hxo, hxo ▸ hs⟩
      · exact fun hxo => hxo.1
    · simp only [h, if_neg hs, reduceCtorEq, false_iff]
      rintro ⟨hxo, ho⟩
      have hx : x = o := Option.some.inj hxo
      rw [hx] at hs
      exact hs ho

/-- 閉じた清い項どうしのリストの観測が等しく、その観測がモデルに依らない場合。 -/
def listObsEqClosedData (a b : Term) : Bool :=
  decide (a.Closed ∧ b.Closed) && cleanModel a && cleanModel b &&
    match listObservationClosed a, listObservationClosed b with
    | some x, some y => observationEq x y
    | _, _ => false

theorem listObsEqClosedData_spec {a b : Term} (h : listObsEqClosedData a b = true) :
    a.Closed ∧ b.Closed ∧ cleanModel a = true ∧ cleanModel b = true ∧
      ∃ o, listObservationClosed a = some o ∧ listObservationClosed b = some o := by
  simp only [listObsEqClosedData, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hca⟩, hcb⟩, hobs⟩ := h
  refine ⟨ha, hb, hca, hcb, ?_⟩
  cases hl : listObservationClosed a with
  | none => simp [hl] at hobs
  | some x =>
    cases hr : listObservationClosed b with
    | none => simp [hl, hr] at hobs
    | some y =>
      simp only [hl, hr, observationEq_spec] at hobs
      subst y
      exact ⟨x, rfl, rfl⟩

/-- リストの丸ごとの部分と同じスロットの値の項の組を読む。 -/
def listSliceShapeData : Term → Term → Option (List (Option Term) × List (Option Term) × Int × Int)
  | .listValue mid, .app (.builtin .listSlice) sig
      [some (.listValue root), some (.integer lo),
       some (.add (.measure .listLength (.listValue root2)) (.neg (.integer hi)))] =>
      if decide (sig = listSliceSig) && slotsEq root root2 &&
          decide (0 ≤ lo) && decide (0 ≤ hi) &&
          decide (lo + hi ≤ (root.length : Int)) &&
          slotsEq mid ((root.drop lo.toNat).take (root.length - lo.toNat - hi.toNat)) then
        some (root, mid, lo, hi)
      else none
  | _, _ => none

theorem listSliceShapeData_spec {a b root mid lo hi}
    (h : listSliceShapeData a b = some (root, mid, lo, hi)) :
    a = .listValue mid ∧
    b = Term.app (.builtin .listSlice) listSliceSig
      [some (.listValue root), some (.integer lo),
       some (.add (.measure .listLength (.listValue root)) (.neg (.integer hi)))] ∧
    mid = (root.drop lo.toNat).take (root.length - lo.toNat - hi.toNat) ∧
    0 ≤ lo ∧ 0 ≤ hi ∧ lo + hi ≤ (root.length : Int) := by
  unfold listSliceShapeData at h
  split at h
  · split at h
    · rename_i a' b' mid' sig' root' lo' root2' hi' hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨hsig, hroot⟩, hlo⟩, hhi⟩, hbound⟩, hmid⟩ := hcond
      have hreq : root' = root2' := (slotsEq_spec _ _).mp hroot
      subst hreq
      refine ⟨rfl, ?_, ?_, hlo, hhi, hbound⟩
      · simp [hsig]
      · exact (slotsEq_spec _ _).mp hmid
    · simp at h
  · simp at h

/-- 引数は実際の項だけを持ち、規則番号を項として符号化しない。 -/
def candidates (lemma : BuiltinLemma) (arguments : List Term) : List Pred :=
  match lemma, arguments with
  | .measureNonnegative, [t] => measures.map fun m => .le (.integer 0) (.measure m t)
  | .booleanApart, [t] => ([false,true].map fun b =>
      .not (.and (.compare .boolean .eq t (.boolean b)) (.compare .boolean .eq t (.boolean (!b))))) ++
      [.or (.compare .boolean .eq t (.boolean true)) (.compare .boolean .eq t (.boolean false))]
  | .compareComplement, [a,b] =>
      (scalarSorts.flatMap fun s =>
        [implies (.not (.compare s .eq a b)) (.compare s .ne a b),
         implies (.compare s .ne a b) (.not (.compare s .eq a b))]) ++
      ([«Sort».character, .decimal].flatMap fun s =>
        [implies (.not (.compare s .lt a b)) (.compare s .ge a b),
         implies (.compare s .ge a b) (.not (.compare s .lt a b)),
         implies (.not (.compare s .le a b)) (.compare s .gt a b),
         implies (.compare s .gt a b) (.not (.compare s .le a b))])
  | .charactersSubset, [a,.character lo,.character hi,.character lo',.character hi'] =>
      if lo'.toNat ≤ lo.toNat ∧ hi.toNat ≤ hi'.toNat then
        [implies (.charactersIn a lo hi) (.charactersIn a lo' hi')] else []
  | .constructorApart, [a,.string c,.string d] =>
      if c ≠ d then [.not (.and (.constructorIs a c) (.constructorIs a d))] else []
  | .sameObservation, [a,b] => if termEq a b then
      sorts.map (fun s => implies (observationAtom s a) (observationAtom s b)) else []
  | .scalarOrder, [a,b,c] =>
      (orderedScalarSorts.flatMap fun s => scalarRules.map (fun r => scalarOrder s r a b c)) ++
      (equalityScalarSorts.flatMap fun s => equalityRules.map (fun r => scalarOrder s r a b c))
  | .characterCodeRange, [t] =>
      let code := .measure .characterCode t
      [.and (.le (.integer 0) code) (.and (.le code (.integer 1114111))
        (.or (.lt code (.integer 55296)) (.lt (.integer 57343) code)))]
  | .characterCompare, [a,b] => comparisons.map (fun o => characterCompare o a b)
  | .floatCompareClass, [a,b] =>
      [FloatWidth.binary32, .binary64].flatMap (fun w => classes.map (fun c => floatClass w c a b))
  | .fieldAtom s cs, args => fieldCandidates s cs args
  | .measured, [a,b] => measuredCandidates a b
  | .valueBindingRefl s cs, [u] => [fieldRelation s cs none u u]
  | .listValueLength, [.listValue slots] =>
      [.eq (.measure .listLength (.listValue slots)) (.integer slots.length)]
  | .dataEqRefl, [a] => [.dataEq a a]
  | .dataEqChain, _ => []
  | .dataEqClosed, [a, b] =>
      (if decide (a.Closed ∧ b.Closed) && cleanModel a && cleanModel b &&
          observationEq (dataSeeG SymbolModel.empty (fun _ => none) a)
            (dataSeeG SymbolModel.empty (fun _ => none) b) then
        [.dataEq a b] else []) ++
      (match listSliceShapeData a b with
       | some _ => [.obsEq .list a b]
       | none => if listObsEqClosedData a b then [.obsEq .list a b] else [])
  | .dataEqFieldCongr r cs, [a, b] =>
      [implies (.dataEq a b) (fieldRelation r.result cs none (.field r a) (.field r b))]
  | .dataEqConstructedField r cs, [.dataValue c xs, a] =>
      match xs[r.position]? with
      | some (some a') =>
          if decide (c = r.constructor) && termEq a' a then
            [fieldRelation r.result cs none (.field r (.dataValue c xs)) a] else []
      | _ => []
  | .divMod, [a, .integer k] =>
      if k ≠ 0 then [divModPredicate k a] else []
  | .listSliceLength, [x, a, b] => [listSliceLengthPredicate x a b]
  | .listAtSlice sort cs resultData, [x, a, b, i] =>
      if decide (FieldRelation.Valid sort cs none) &&
          decide (listAtSig sort resultData).WellFormed then
        [listAtSlicePredicate resultData sort cs x a b i] else []
  | .listSliceWhole, [x] => [listSliceWholePredicate x]
  | .regexUnsat pos neg witness, [text] =>
      match parsePatterns pos, parsePatterns (validPatternStrings neg) with
      | some posRegex, some negRegex =>
          if Regex.checkWitness posRegex negRegex witness then
            [regexUnsatPredicate text pos (validPatternStrings neg)]
          else []
      | _, _ => []
  | .regexLength pattern, [text] =>
      match Regex.parse pattern with
      | none => []
      | some r =>
          match Regex.lengthBounds r with
          | none => []
          | some (lo, hi) => [regexLengthPredicate pattern text lo hi]
  | .regexChars pattern lo hi, [text] =>
      match Regex.parse pattern with
      | none => []
      | some r =>
          if Regex.charsWithin r lo hi then [regexCharsPredicate pattern lo hi text] else []
  | .charactersBytes lo hi, [text] => [charactersBytesPredicate text lo hi]
  | .regexPatternOfMatch, [text, pattern] => [regexPatternOfMatchPredicate text pattern]
  | _, _ => []

end BuiltinSchema
end Benitoite.Release.Refinement
