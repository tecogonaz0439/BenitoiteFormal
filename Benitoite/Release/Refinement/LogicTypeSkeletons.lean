import Benitoite.Release.Refinement.Types
import Benitoite.Release.Refinement.LogicSymbol

/-!
# 篩を消した型、数学の意味が読む型の骨組み、消した型を閉じた型へ戻す写し

計算できる三つの写しを置く。`Ty.erase` は型から篩を外した型 `ErasedTy`、`Ty.mathSkel` は数学の意味が読まない子を
忘れた型、`ErasedTy.closeWith ts` は消した型を型引数 `ts` の下で閉じた型へ戻す写しである。性質は
`Declared.lean`・`LogicScopeClaimInst.lean`・`MathReadingTypeArgsClose.lean` で示す。
-/
namespace Benitoite.Release.Refinement

/- 型から篩を外し、data の名前と型引数・列・対応・集合・型変数を残す。 -/
mutual
  def Ty.erase : Ty → ErasedTy
    | .refined a _ => Ty.erase a
    | .data d args => .data d (Ty.eraseList args)
    | .list a => .list (Ty.erase a)
    | .map k v => .map (Ty.erase k) (Ty.erase v)
    | .set a => .set (Ty.erase a)
    | .tvar i => .tvar i
    | .bytes => .sort .bytes
    | .scoped _ kind _ => .sort (.target kind)
    | .base .integer | .base .integer8 | .base .integer16 | .base .integer32
    | .base .unsignedInteger16 | .base .unsignedInteger32 | .base .unsignedInteger64
    | .base .byte => .sort .integer
    | .base .float => .sort .float64
    | .base .float32 => .sort .float32
    | .base .character => .sort .character
    | .base .decimal => .sort .decimal
    | .base .boolean => .sort .boolean
    | .base .string => .sort .string
    | .base .unit => .sort .unit
    | _ => .other
  termination_by a => sizeOf a

  def Ty.eraseList : List Ty → ErasedTyList
    | [] => .nil
    | a :: as => .cons (Ty.erase a) (Ty.eraseList as)
  termination_by as => sizeOf as
end

/-- 忘れた型の効果の行。 -/
def Ty.effSkel : Eff := .mk (fun _ => false) []

mutual
  /-- 数学の意味が読まない子を忘れた型。効果と範囲の添字を消し、観測の sort だけを読む型の子を `Bytes` に替える。
  リスト・data の子、型構成子の適用の引数、篩は残す。 -/
  def Ty.mathSkel : Ty → Ty
    | .base b => .base b
    | .opaque o _ => .opaque o (.rvar 0)
    | .data d as => .data d (Ty.mathSkelTys as)
    | .list a => .list a.mathSkel
    | .fn _ _ _ _ => .fn [] [] .bytes Ty.effSkel
    | .tvar i => .tvar i
    | .reference _ => .reference .bytes
    | .lazy _ => .lazy .bytes
    | .cont _ _ _ => .cont .bytes .bytes Ty.effSkel
    | .map _ _ => .map .bytes .bytes
    | .set _ => .set .bytes
    | .bytes => .bytes
    | .dict cl _ => .dict cl .bytes
    | .tapp i as => .tapp i (Ty.mathSkelTys as)
    | .ctor φ => .ctor φ
    | .refined a p => .refined a.mathSkel p
    | .dependentFn _ => .dependentFn (.done .bytes Ty.effSkel)
    | .external id _ => .external id []
    | .scoped o k _ => .scoped o k (.rvar 0)
    | .pathBases => .pathBases
    | .scopePattern k => .scopePattern k
  def Ty.mathSkelTys : List Ty → List Ty
    | [] => []
    | a :: as => a.mathSkel :: Ty.mathSkelTys as
end

/-- 閉じた観測の無い型。 -/
def Ty.closedNoObs : Ty := .reference (.base .unit)

/-- sort ごとの閉じた代表の型。 -/
def «Sort».closedTy : «Sort» → Ty
  | .integer => .base .integer
  | .character => .base .character
  | .float64 => .base .float
  | .float32 => .base .float32
  | .decimal => .base .decimal
  | .boolean => .base .boolean
  | .unit => .base .unit
  | .string => .base .string
  | .list => .list Ty.closedNoObs
  | .bytes => .bytes
  | .map => .map Ty.closedNoObs Ty.closedNoObs
  | .set => .set Ty.closedNoObs
  | .data => .data "" []
  | .target k => .scoped "" k RangeIx.top

mutual
  /-- 消した型を、型引数 `ts` の下で閉じた型へ戻す。 -/
  def ErasedTy.closeWith (ts : List Ty) : ErasedTy → Ty
    | .sort s => s.closedTy
    | .data d as => .data d (ErasedTyList.closeWith ts as)
    | .list a => .list (a.closeWith ts)
    | .map k v => .map (k.closeWith ts) (v.closeWith ts)
    | .set a => .set (a.closeWith ts)
    | .tvar k => (ts[k]?).getD Ty.closedNoObs
    | .other => Ty.closedNoObs
  /-- 消した型の列を、型引数 `ts` の下で閉じた型の列へ戻す。 -/
  def ErasedTyList.closeWith (ts : List Ty) : ErasedTyList → List Ty
    | .nil => []
    | .cons a as => a.closeWith ts :: ErasedTyList.closeWith ts as
end

end Benitoite.Release.Refinement
