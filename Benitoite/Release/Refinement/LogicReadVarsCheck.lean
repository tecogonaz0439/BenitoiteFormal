import Benitoite.Release.Refinement.Types
import Benitoite.Release.Refinement.Conjunction

/-!
# 読む変数の計算できる判定

項と述語の読む変数の判定（`Term.readVarsIn?`・`Pred.readVarsIn?`）、表 `S₀` の観測を持つ位置の判定
（`SortSlot.observedAt?`・`Pred.readVarsObserved?`）と、型の読む位置の篩の述語の判定（`Ty.readVarsObserved?`）を置く。
健全性（`Term.readVarsIn_of_check`・`Pred.readVarsIn_image_of_check`・`Ty.readPredsAtT_of_check`）は、
`MathReadingReadVarsCheck.lean` と `MathReadingClaimInstReads.lean` で示す。
-/
namespace Benitoite.Release.Refinement

mutual
  /-- `Term.ReadVarsIn` の判定。 -/
  def Term.readVarsIn? (Q : Nat → Bool) : Term → Bool
    | .var i => Q i
    | .field _ a | .measure _ a | .neg a | .scale _ a => a.readVarsIn? Q
    | .add a b => a.readVarsIn? Q && b.readVarsIn? Q
    | .listValue xs | .setValue xs | .dataValue _ xs => readVarsInSlots? Q xs
    | .mapValue ks vs => readVarsInSlots? Q ks && readVarsInSlots? Q vs
    | .app _ sig xs => readVarsInArgs? Q sig.arguments xs
    | _ => true
  /-- `readVarsInSlot` の判定。 -/
  def readVarsInSlot? (Q : Nat → Bool) : Option Term → Bool
    | none => true
    | some (.var _) => true
    | some t => t.readVarsIn? Q
  /-- `readVarsInArg` の判定。 -/
  def readVarsInArg? (Q : Nat → Bool) : Option Term → Bool
    | none => true
    | some t => t.readVarsIn? Q
  /-- `readVarsInSlots` の判定。 -/
  def readVarsInSlots? (Q : Nat → Bool) : List (Option Term) → Bool
    | [] => true
    | x :: xs => readVarsInSlot? Q x && readVarsInSlots? Q xs
  /-- `readVarsInArgs` の判定。 -/
  def readVarsInArgs? (Q : Nat → Bool) : List SortSlot → List (Option Term) → Bool
    | _, [] => true
    | ss, x :: xs =>
        (if ss.head? = some .unobserved then readVarsInSlot? Q x else readVarsInArg? Q x) &&
          readVarsInArgs? Q ss.tail xs
end

/-- `Pred.ReadVarsIn` の判定。 -/
def Pred.readVarsIn? (Q : Nat → Bool) : Pred → Bool
  | .truth | .falsity => true
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => a.readVarsIn? Q && b.readVarsIn? Q
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _
  | .constructorIs a _ => a.readVarsIn? Q
  | .and p q | .or p q => Pred.readVarsIn? Q p && Pred.readVarsIn? Q q
  | .not p => Pred.readVarsIn? Q p

/-- 表 `S₀` の位置 `i` が観測を持つ（表の中で `unobserved` でない）。 -/
def SortSlot.observedAt? (S₀ : List SortSlot) (i : Nat) : Bool :=
  match S₀[i]? with
  | some .unobserved => false
  | some _ => true
  | none => false

/-- 表 `S₀` の上の検査: 述語の読む変数が全て、表の観測を持つ位置にある。 -/
def Pred.readVarsObserved? (S₀ : List SortSlot) (p : Pred) : Bool :=
  p.readVarsIn? (SortSlot.observedAt? S₀)

/-- 篩の述語の検査: 読む変数 `0` は自己の変数、`i + 1` は表 `S₀` の観測を持つ位置 `i` にある。 -/
def Pred.readVarsObservedUnder? (S₀ : List SortSlot) (q : Pred) : Bool :=
  q.readVarsIn? (fun i => match i with
    | 0 => true
    | i + 1 => SortSlot.observedAt? S₀ i)

mutual
  /-- 型の読む位置の篩の述語の連言が全て `Pred.readVarsObservedUnder? S₀` を満たす。 -/
  def Ty.readVarsObserved? (S₀ : List SortSlot) : Ty → Bool
    | .refined a p => Ty.readVarsObserved? S₀ a && p.conjuncts.all (Pred.readVarsObservedUnder? S₀)
    | .list a => Ty.readVarsObserved? S₀ a
    | .data _ as => Ty.readVarsObservedTys? S₀ as
    | .tapp _ as => Ty.readVarsObservedTys? S₀ as
    | _ => true
  def Ty.readVarsObservedTys? (S₀ : List SortSlot) : List Ty → Bool
    | [] => true
    | a :: as => Ty.readVarsObserved? S₀ a && Ty.readVarsObservedTys? S₀ as
end

end Benitoite.Release.Refinement
