import Benitoite.Release.Typing

/-!
# 観測と記号付き範囲の有限構文

実行ごとに固定する基準の写しを値として保持する。静的な判断に実行の環境を渡さない。
-/
namespace Benitoite.Release.Refinement

inductive PathBase where
  | root | cwd | home | work | tmp
  deriving DecidableEq, Repr

structure PathEnv where
  root : Scope.Domain.Word
  cwd : Scope.Domain.Word
  home : Scope.Domain.Word
  work : Option Scope.Domain.Word
  tmp : Option Scope.Domain.Word
  secrets : Option (List Scope.Domain.PathPattern)
  deriving DecidableEq, Repr

inductive RangeExpr where
  | absolute (range : Scope.Domain.Range)
  | based (base : PathBase) (pattern : Scope.Domain.PathPattern)
  | secrets
  deriving DecidableEq, Repr

inductive RangeIx where
  | fixed (range : RangeExpr)
  | rvar (index : Nat)
  deriving DecidableEq

@[match_pattern] abbrev RangeExpr.top : RangeExpr := .absolute .top
@[match_pattern] abbrev RangeExpr.path (p : Scope.Domain.PathPattern) : RangeExpr := .absolute (.path p)
@[match_pattern] abbrev RangeExpr.host (p : Scope.Domain.HostPattern) : RangeExpr := .absolute (.host p)
@[match_pattern] abbrev RangeExpr.endpoint (p : Scope.Domain.EndpointPattern) : RangeExpr := .absolute (.endpoint p)
abbrev RangeIx.top : RangeIx := .fixed .top

inductive Atom where
  | name (effect : EffName) (index : RangeIx)
  | rho (index : Nat)
  deriving DecidableEq

abbrev Atom.nameTop (l : EffName) : Atom := .name l .top

def embedAtom : Benitoite.Release.Atom → Atom
  | .name l (.fixed r) => .name l (.fixed (.absolute r))
  | .name l (.rvar i) => .name l (.rvar i)
  | .rho i => .rho i

def Atom.toOld? : Atom → Option Benitoite.Release.Atom
  | .name l (.fixed (.absolute r)) => some (.name l (.fixed r))
  | .name l (.rvar i) => some (.name l (.rvar i))
  | .rho i => some (.rho i)
  | _ => none

@[simp] theorem Atom.toOld?_embed (a : Benitoite.Release.Atom) : (embedAtom a).toOld? = some a := by
  rcases a with ⟨_, _ | _⟩ | _ <;> rfl

theorem Atom.toOld?_sound {a : Atom} {b : Benitoite.Release.Atom} (h : a.toOld? = some b) :
    embedAtom b = a := by
  rcases a with ⟨l, (r | i)⟩ | i
  · cases r <;> cases h <;> rfl
  · cases h; rfl
  · cases h; rfl

def embedAtoms (f : Benitoite.Release.Atom → Bool) (a : Atom) : Bool :=
  (a.toOld?.map f).getD false

@[simp] theorem embedAtoms_embed (f : Benitoite.Release.Atom → Bool) (a : Benitoite.Release.Atom) :
    embedAtoms f (embedAtom a) = f a := by simp [embedAtoms]

theorem embedAtoms_true (f : Benitoite.Release.Atom → Bool) (a : Atom) :
    embedAtoms f a = true ↔ ∃ b, f b = true ∧ embedAtom b = a := by
  constructor
  · intro h
    cases ho : a.toOld? with
    | none => simp [embedAtoms, ho] at h
    | some b => exact ⟨b, by simpa [embedAtoms, ho] using h, Atom.toOld?_sound ho⟩
  · rintro ⟨b, hb, rfl⟩
    simpa only [embedAtoms_embed] using hb

def RangeIx.inst (rs : List RangeExpr) : RangeIx → RangeIx
  | .fixed r => .fixed r
  | .rvar i => match rs[i]? with
    | some r => .fixed r
    | none => .rvar i

/-- 閉じた範囲の式の整形式性。絶対の範囲は `Range.WF`、起点付きのパスは幹のパスのパターンの整形式性である。 -/
def RangeExpr.WF : RangeExpr → Prop
  | .absolute r => r.WF
  | .based _ p => (Scope.Domain.Range.path p).WF
  | .secrets => True

/-- 閉じた範囲の式の正規形（IP の CIDR の prefix が最大長より短い）。 -/
def RangeExpr.Canonical : RangeExpr → Prop
  | .absolute r => r.Canonical
  | .based _ p => (Scope.Domain.Range.path p).Canonical
  | .secrets => True

instance (r : RangeExpr) : Decidable r.WF := by
  cases r <;> unfold RangeExpr.WF <;> infer_instance
instance (r : RangeExpr) : Decidable r.Canonical := by
  cases r <;> unfold RangeExpr.Canonical <;> infer_instance

@[simp] theorem RangeExpr.wf_absolute (r : Scope.Domain.Range) : (RangeExpr.absolute r).WF ↔ r.WF := Iff.rfl
@[simp] theorem RangeExpr.canonical_absolute (r : Scope.Domain.Range) :
    (RangeExpr.absolute r).Canonical ↔ r.Canonical := Iff.rfl
@[simp] theorem RangeExpr.wf_secrets : RangeExpr.secrets.WF := trivial
@[simp] theorem RangeExpr.canonical_secrets : RangeExpr.secrets.Canonical := trivial
@[simp] theorem RangeExpr.canonical_based (b : PathBase) (p : Scope.Domain.PathPattern) :
    (RangeExpr.based b p).Canonical := trivial
theorem RangeExpr.top_wf : RangeExpr.top.WF := trivial
theorem RangeExpr.top_canonical : RangeExpr.top.Canonical := trivial

/-- 範囲の位置の範囲の変数の番号の上限。項と型の範囲の添字の上限（`Ty.RangesScoped` など）が読む条件であり、
閉じた範囲の整形式性と正規形は求めない。 -/
def RangeIx.Bound (nr : Nat) : RangeIx → Prop
  | .fixed _ => True
  | .rvar i => i < nr

instance (nr : Nat) (ix : RangeIx) : Decidable (ix.Bound nr) := by
  cases ix <;> unfold RangeIx.Bound <;> infer_instance

@[simp] theorem RangeIx.bound_fixed (nr : Nat) (r : RangeExpr) : (RangeIx.fixed r).Bound nr := trivial
@[simp] theorem RangeIx.bound_rvar (nr i : Nat) : (RangeIx.rvar i).Bound nr ↔ i < nr := Iff.rfl

/-- 範囲の位置の整形式性（設計書 01-12「Typing rules」）。閉じた範囲の式は整形式で正規形であり、範囲の変数は
番号が `nr` 未満である。 -/
def RangeIx.WF (nr : Nat) : RangeIx → Prop
  | .fixed r => r.WF ∧ r.Canonical
  | .rvar i => i < nr

instance (nr : Nat) (ix : RangeIx) : Decidable (ix.WF nr) := by
  cases ix <;> unfold RangeIx.WF <;> infer_instance

@[simp] theorem RangeIx.wf_fixed (nr : Nat) (r : RangeExpr) :
    (RangeIx.fixed r).WF nr ↔ r.WF ∧ r.Canonical := Iff.rfl
@[simp] theorem RangeIx.wf_rvar (nr i : Nat) : (RangeIx.rvar i).WF nr ↔ i < nr := Iff.rfl
@[simp] theorem RangeIx.top_wf (nr : Nat) : RangeIx.top.WF nr := ⟨trivial, trivial⟩

/-- 整形式の範囲の位置は、範囲の添字の上限を満たす。 -/
theorem RangeIx.WF.bound {nr : Nat} {ix : RangeIx} (h : ix.WF nr) : ix.Bound nr := by
  cases ix with
  | fixed r => trivial
  | rvar i => exact h

/-- 範囲の変数の個数の上限を広げても整形式性は保たれる。 -/
theorem RangeIx.WF.mono {n m : Nat} {ix : RangeIx} (hn : n ≤ m) (h : ix.WF n) : ix.WF m := by
  cases ix with
  | fixed r => exact h
  | rvar i => exact Nat.lt_of_lt_of_le h hn

def embedRange : Scope.Domain.Range → RangeExpr := RangeExpr.absolute

def embedIx : Scope.Signature.Ix → RangeIx
  | .fixed r => .fixed (.absolute r)
  | .rvar i => .rvar i

def RangeIx.toOld? : RangeIx → Option Scope.Signature.Ix
  | .fixed (.absolute r) => some (.fixed r)
  | .rvar i => some (.rvar i)
  | _ => none

@[simp] theorem RangeIx.toOld?_embed (ix : Scope.Signature.Ix) : (embedIx ix).toOld? = some ix := by
  cases ix <;> rfl

theorem RangeIx.toOld?_sound {a : RangeIx} {b : Scope.Signature.Ix} (h : a.toOld? = some b) :
    embedIx b = a := by
  cases a with
  | fixed r => cases r <;> cases h <;> rfl
  | rvar i => cases h; rfl

@[simp] theorem RangeIx.inst_nil (ix : RangeIx) : ix.inst [] = ix := by
  cases ix <;> rfl

@[simp] theorem RangeIx.inst_fixed (rs : List RangeExpr) (r : RangeExpr) :
    (RangeIx.fixed r).inst rs = .fixed r := rfl

theorem embedIx_injective : Function.Injective embedIx := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedIx]

theorem embedIx_inst (ix : Scope.Signature.Ix) (rs : List Scope.Domain.Range) :
    embedIx (ix.inst rs) = (embedIx ix).inst (rs.map embedRange) := by
  cases ix with
  | fixed r => rfl
  | rvar i =>
    simp only [Scope.Signature.Ix.inst, embedIx, RangeIx.inst, List.getElem?_map]
    cases rs[i]? <;> rfl

theorem embedIx_wf {nr : Nat} {ix : Scope.Signature.Ix} (h : ix.WF nr) :
    (embedIx ix).WF nr := by
  cases ix <;> exact h

inductive TargetInput where
  | absolute (target : Scope.Domain.Target)
  | relativePath (segments : Scope.Domain.Word)
  | homePath (segments : Scope.Domain.Word)
  deriving DecidableEq, Repr

inductive AtFailure where
  | outsideScope
  | unbound (base : PathBase)
  | secretsUnbound
  | invalidPattern
  | invalidTarget
  | dynamicCondition
  | staticIndex
  deriving DecidableEq, Repr

/-- 解析済みの検査の失敗。実行の入口が同じ準備の元入力を添える。 -/
structure AtCheckError where
  failure : AtFailure
  parsedPattern : RangeExpr
  parsedTarget : TargetInput
  resolvedPatterns : Option (List Scope.Domain.Range)
  resolvedTarget : Option Scope.Domain.Target
  patternBase : Option PathBase
  targetBase : Option PathBase
  deriving DecidableEq


/-- 元の入力を不活性な値として保持し、解析前・解析後・解決後を区別する。 -/
structure Detail (Raw : Type) where
  failure : AtFailure
  originalPattern : Raw
  originalTarget : Raw
  parsedPattern : Option RangeExpr
  parsedTarget : Option TargetInput
  resolvedPatterns : Option (List Scope.Domain.Range)
  resolvedTarget : Option Scope.Domain.Target
  patternBase : Option PathBase
  targetBase : Option PathBase



inductive ExternalId where
  | mk (declaration : Nat)
  deriving DecidableEq
inductive ComponentId where
  | mk (declaration : Nat)
  deriving DecidableEq
inductive ExternalFunctionId where
  | mk (declaration : Nat)
  deriving DecidableEq

inductive «Sort» where
  | integer | character | float64 | float32 | decimal | boolean | unit | string
  | list | bytes | map | set | data
  | target (kind : Scope.Domain.Kind)
  deriving DecidableEq

structure FieldRef where
  owner : DataName
  constructor : ConName
  position : Nat
  result : «Sort»
  deriving DecidableEq

inductive Measure where
  | stringBytes | stringCharacters | listLength | bytesLength | mapSize | setSize
  | characterCode
  deriving DecidableEq

def Measure.input : Measure → «Sort»
  | .stringBytes | .stringCharacters => .string
  | .listLength => .list
  | .bytesLength => .bytes
  | .mapSize => .map
  | .setSize => .set
  | .characterCode => .character

def Measure.output (_ : Measure) : «Sort» := .integer

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq
inductive FloatClass where
  | finite | nan | positiveInfinity | negativeInfinity | positiveZero | negativeZero
  deriving DecidableEq
inductive FloatWidth where
  | binary32 | binary64
  deriving DecidableEq

end Benitoite.Release.Refinement
