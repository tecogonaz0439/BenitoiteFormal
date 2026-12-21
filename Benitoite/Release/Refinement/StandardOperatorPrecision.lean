import Benitoite.Release.Refinement.StandardOrderResponse
import Benitoite.Release.Refinement.FieldRelations
import Benitoite.Release.Refinement.StandardOperatorArguments

/-! # 演算子の精密な別名と依存する結果の契約 -/
namespace Benitoite.Release.Refinement.StandardOperatorPrecision
open Benitoite.Interval StandardScalar

inductive Order where
  | lt | le | gt | ge
  deriving DecidableEq

def Order.comparison : Order → Comparison
  | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

theorem Order.ordered (op : Order) : StandardOrderResponse.Ordered op.comparison := by
  cases op <;> unfold StandardOrderResponse.Ordered Order.comparison <;> simp

inductive Signed where
  | integer8 | integer16 | integer32 | integer64
  deriving DecidableEq

def Signed.kind : Signed → IntKind
  | .integer8 => .integer8 | .integer16 => .integer16
  | .integer32 => .integer32 | .integer64 => .integer64

/-- 幅を広げる全域の整数の変換（Byte と、u64・Integer を除く五つの幅）。 -/
inductive WidenKind where
  | byte | integer8 | integer16 | integer32 | unsignedInteger16 | unsignedInteger32
  deriving DecidableEq

/-- Byte のほかの五つの幅。 -/
def WidenKind.intKind : WidenKind → IntKind
  | .byte | .integer8 => .integer8 | .integer16 => .integer16 | .integer32 => .integer32
  | .unsignedInteger16 => .unsignedInteger16 | .unsignedInteger32 => .unsignedInteger32

def WidenKind.module : WidenKind → String
  | .byte => "Byte" | k => integerModule k.intKind

inductive Entry where
  | order (kind : StandardOrderResponse.Kind) (op : Order)
  | add (kind : IntKind) | subtract (kind : IntKind) | negate (kind : Signed)
  | widen (kind : WidenKind)
  deriving DecidableEq

def Entry.original : Entry → PrimName
  | .order k op => StandardOrderResponse.name k op.comparison
  | .add k => StandardArithmeticResponse.API.name k .add
  | .subtract k => StandardArithmeticResponse.API.name k .subtract
  | .negate k => StandardArithmeticResponse.API.name k.kind .negate
  | .widen k => k.module ++ ".toInteger"

def Entry.name (entry : Entry) : PrimName := entry.original ++ ".refined"

def integerBase (k : IntKind) : BaseTy :=
  match embedTy k.type with | .base b => b | _ => .integer

def Entry.input : Entry → BaseTy
  | .order k _ => k.base
  | .add k | .subtract k => integerBase k
  | .negate k => integerBase k.kind
  | .widen .byte => .byte
  | .widen k => integerBase k.intKind

def Entry.output : Entry → BaseTy
  | .order _ _ => .boolean | .widen _ => .integer | entry => entry.input

def Entry.unary : Entry → Bool
  | .negate _ | .widen _ => true | _ => false

def Entry.predicate (entry : Entry) (left right : Term) : Pred :=
  match entry with
  | .order k op => predicateIff (boolCond (.var 0) true)
      (StandardOrderResponse.predicate k op.comparison left right)
  | .add _ => .eq (.var 0) (.add left right)
  | .subtract _ => .eq (.var 0) (.add left (.neg right))
  | .negate _ => .eq (.var 0) (.neg left)
  | .widen _ => .eq (.var 0) left

def Entry.result (entry : Entry) (left right : Term) : Ty :=
  .refined (.base entry.output) (entry.predicate left right)

/-- 単項の引数の名前。幅を広げる変換は、宣言の名前（Byte は `b`、整数は `n`）を保つ。 -/
def Entry.unaryName : Entry → String
  | .widen .byte => "b" | .widen _ => "n" | _ => "value"

def Entry.signature (entry : Entry) : PrimSig :=
  {StandardOperatorArguments.signature entry.input entry.output entry.unary with
    names := if entry.unary then [entry.unaryName] else ["left","right"]
    ret := entry.result (if entry.unary then .var 1 else .var 2) (.var 1)}

/-- 別名の応答は旧名と同じ実引数を、旧名の実δへ渡す。 -/
def Entry.delta (entry : Entry) (_ : PrimName) (ts : List Ty) (es : List Eff)
    (rs : List RangeExpr) (ws : List Val) : Option Outcome :=
  match entry with
  | .order k _ => k.delta entry.original ts es rs ws
  | .widen .byte => byteDelta entry.original ts es rs ws
  | _ => integerDelta entry.original ts es rs ws

def entries : List Entry :=
  ([StandardOrderResponse.Kind.integer8,.integer16,.integer32,.integer64,
    .unsignedInteger16,.unsignedInteger32,.unsignedInteger64,.byte,.character,.float32,.float64,.decimal].flatMap
    (fun k => [Entry.order k .lt,.order k .le,.order k .gt,.order k .ge])) ++
  ([IntKind.integer8,.integer16,.integer32,.integer64,.unsignedInteger16,.unsignedInteger32,.unsignedInteger64].flatMap
    (fun k => [Entry.add k,.subtract k])) ++
  [.negate .integer8,.negate .integer16,.negate .integer32,.negate .integer64] ++
  [.widen .byte,.widen .integer8,.widen .integer16,.widen .integer32,
    .widen .unsignedInteger16,.widen .unsignedInteger32]

def dispatch (name : PrimName) : Option Entry := entries.find? (fun entry => name = entry.name)
def lookup (name : PrimName) : Option PrimSig := (dispatch name).map Entry.signature

def table (base : Builtins) : Builtins := {base with
  sig := lookup
  ioResponse := fun _ _ _ _ _ _ => False
  delta := fun name ts es rs ws => (dispatch name).bind (fun entry => entry.delta name ts es rs ws)}

theorem entries_count : entries.length = 72 := rfl
set_option maxRecDepth 2048 in
theorem entries_unique : (entries.map Entry.name).Pairwise (· ≠ ·) := by decide

theorem dispatch_name (entry : Entry) : dispatch entry.name = some entry := by
  cases entry with
  | order k op => cases k <;> cases op <;> rfl
  | add k => cases k <;> rfl
  | subtract k => cases k <;> rfl
  | negate k => cases k <;> rfl
  | widen k => cases k <;> rfl

end Benitoite.Release.Refinement.StandardOperatorPrecision
