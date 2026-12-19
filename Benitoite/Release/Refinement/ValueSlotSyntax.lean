import Benitoite.Release.Refinement.ValueBindingRelation
import Benitoite.Release.Refinement.TermStructuralEq
import Benitoite.Release.Refinement.Conjunction

/-! # 一つの値のスロットを移せる構文上の位置

各スロットを元の層に対して判定する。項の像は一度だけ使い、探索と外部証明書を読まない。
-/
namespace Benitoite.Release.Refinement.ValueSlot

def termFree (i : Nat) (t : Term) : Bool := decide (t.VarsIn (· ≠ i))
def predFree (i : Nat) (p : Pred) : Bool := decide (p.VarsIn (· ≠ i))

def image (i : Nat) (u : Term) (j : Nat) : Option Term :=
  some (if j = i then u else .var j)
def replaceTerm (i : Nat) (u t : Term) : Term := termBind (image i u) t
def replacePred (i : Nat) (u : Term) (p : Pred) : Pred := predBind (image i u) p

def measured (s : «Sort») (m : Measure) : Bool :=
  match s, m with
  | .character, .characterCode | .string, .stringBytes | .string, .stringCharacters
  | .list, .listLength | .bytes, .bytesLength | .map, .mapSize | .set, .setSize => true
  | _, _ => false

/-- スロット（`data` の項）を根とする欄の射影の列の、最終結果の sort。 -/
def chainResult (i : Nat) : Term → Option «Sort»
  | .var j => if j = i then some .data else none
  | .field r u => match chainResult i u with
    | some .data => some r.result | _ => none
  | _ => none

def dataPosition (i : Nat) (t : Term) : Bool :=
  termFree i t || decide (chainResult i t = some .data)

def integerPosition (s : «Sort») (i : Nat) (t : Term) : Bool :=
  if termFree i t then true else match t with
  | .var j => decide (j = i ∧ s = .integer)
  | .measure m (.var j) => decide (j = i) && measured s m
  | .add a b => integerPosition s i a && integerPosition s i b
  | .neg a | .scale _ a => integerPosition s i a
  | .field r u => decide (s = .data ∧ chainResult i (.field r u) = some .integer)
  -- 組込みの論理関数の適用は、署名がその行の形で、整数の引数の位置が
  -- 整数の位置なら、結果も整数の値として移せる。
  | .app (.builtin b) sig args =>
      decide (b = .intDiv ∨ b = .intMod) &&
      (decide (sig = b.signature) &&
        match args with
        | [some a, some c] => integerPosition s i a && integerPosition s i c
        | _ => false)
  | .app _ _ _ => false
  | _ => false

def directPosition (i : Nat) (t : Term) : Bool :=
  termFree i t || match t with | .var j => decide (j = i) | _ => false

instance scalarDecidable (s : «Sort») : Decidable (FieldRelation.Scalar s) :=
  inferInstanceAs (Decidable (s = .character ∨ s = .decimal ∨ s = .float64 ∨ s = .float32 ∨ s = .boolean ∨ s = .string ∨ s = .unit))

def regexMatchRetainable (s : «Sort») (i : Nat) (sig : SymbolSig)
    (text pattern : Term) : Bool :=
  decide (s = .string) && decide (sig = regexMatchSig) &&
    ((directPosition i text && termFree i pattern) ||
     (directPosition i pattern && termFree i text))

def regexPatternRetainable (s : «Sort») (i : Nat) (sig : SymbolSig)
    (pattern : Term) : Bool :=
  decide (s = .string) && decide (sig = regexPatternSig) && directPosition i pattern

def regexAtomRetainable (s : «Sort») (i : Nat) : Pred → Bool
  | .compare .boolean .eq
      (.app (.builtin .regexMatch) sig [some text, some pattern]) (.boolean true) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .eq
      (.app (.builtin .regexMatch) sig [some text, some pattern]) (.boolean false) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .ne
      (.app (.builtin .regexMatch) sig [some text, some pattern]) (.boolean true) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .eq
      (.app (.builtin .regexPattern) sig [some pattern]) (.boolean true) =>
      regexPatternRetainable s i sig pattern
  | .compare .boolean .eq
      (.app (.builtin .regexPattern) sig [some pattern]) (.boolean false) =>
      regexPatternRetainable s i sig pattern
  | .compare .boolean .ne
      (.app (.builtin .regexPattern) sig [some pattern]) (.boolean true) =>
      regexPatternRetainable s i sig pattern
  | .compare .boolean .eq (.boolean true)
      (.app (.builtin .regexMatch) sig [some text, some pattern]) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .eq (.boolean false)
      (.app (.builtin .regexMatch) sig [some text, some pattern]) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .ne (.boolean true)
      (.app (.builtin .regexMatch) sig [some text, some pattern]) =>
      regexMatchRetainable s i sig text pattern
  | .compare .boolean .eq (.boolean true)
      (.app (.builtin .regexPattern) sig [some pattern]) =>
      regexPatternRetainable s i sig pattern
  | .compare .boolean .eq (.boolean false)
      (.app (.builtin .regexPattern) sig [some pattern]) =>
      regexPatternRetainable s i sig pattern
  | .compare .boolean .ne (.boolean true)
      (.app (.builtin .regexPattern) sig [some pattern]) =>
      regexPatternRetainable s i sig pattern
  | _ => false

def retainableAt (s : «Sort») (cs : List ConName) (i : Nat) (p : Pred) : Bool :=
  if predFree i p then true else match p with
  | .eq a b | .le a b | .lt a b => integerPosition s i a && integerPosition s i b
  | .compare r op a b =>
      regexAtomRetainable s i (.compare r op a b) ||
      (decide (r = s ∧ FieldRelation.Scalar s) && directPosition i a && directPosition i b)
  | .charactersIn t _ _ => decide (s = .string) && directPosition i t
  | .floatClass w _ t => decide (s = match w with | .binary32 => .float32 | .binary64 => .float64) && directPosition i t
  | .constructorIs t c => decide (s = .data ∧ c ∈ cs) && dataPosition i t
  | .obsEq r a b =>
      (decide (s = .data ∧ r = .data) && dataPosition i a && dataPosition i b) ||
      -- list の観測の等号も、焦点が直接の変数か焦点を読まない位置なら残す。
      (decide (s = .list ∧ r = .list) && directPosition i a && directPosition i b)
  | .and p q | .or p q => retainableAt s cs i p && retainableAt s cs i q
  | .not p => retainableAt s cs i p
  | _ => false

theorem replaceTerm_free {i u t} (h : termFree i t = true) : replaceTerm i u t = t := by
  have hf : t.VarsIn (· ≠ i) := of_decide_eq_true h
  have he := Term.bind_congr (σ := image i u) (τ := fun j => some (.var j)) (Term.varsIn_mono hf (fun j hj => by simp [image, hj]))
  simp only [termBind?_id] at he
  simp only [replaceTerm, termBind, he, Option.getD_some]

theorem replacePred_free {i u p} (h : predFree i p = true) : replacePred i u p = p := by
  have hf : p.VarsIn (· ≠ i) := of_decide_eq_true h
  have he := Pred.bind_congr (σ := image i u) (τ := fun j => some (.var j)) (Pred.varsIn_mono hf (fun j hj => by simp [image, hj]))
  simpa [replacePred, predBind_id] using he

/-- 既存の前提の連言の列だけを照合する。含意の探索は行わない。 -/
def hasPremise (facts : List Pred) (p : Pred) : Bool :=
  p.conjuncts.all fun atom => (facts.flatMap Pred.conjuncts).any (predEq atom)

/-- 一つの移送の有限な検査。恒等の移送は元の前提だけを要求する。 -/
def transferCheck (facts : List Pred) (s : «Sort») (cs : List ConName)
    (i : Nat) (p : Pred) (u : Term) (goal : Pred) : Bool :=
  if termEq u (.var i) then hasPremise facts p && predEq p goal
  else retainableAt s cs i p && hasPremise facts p &&
    hasPremise facts (fieldRelation s cs none (.var i) u) &&
    predEq (replacePred i u p) goal

end Benitoite.Release.Refinement.ValueSlot
