import Benitoite.Release.Refinement.Context
import Benitoite.Release.Refinement.LogicDefs

/-!
# 文脈の型の主張の列

文脈 `Γ` の値を持つ位置ごとに、変数とその型の主張 `(.var i, a)` を並べる（値の無い位置は飛ばす）。結果の篩の範囲の
型の主張の列（`ResultScope.typed`）を照会の所で作るときに使う。自己を束縛した文脈の主張の列は、範囲の
`ResultScope.extend` が作る列と同じである（`Ctx.claims_extend`）。
-/
namespace Benitoite.Release.Refinement

/-- 文脈の `k` 番目から先の位置の型の主張（値の無い位置は飛ばす）。 -/
def Ctx.claimsFrom (k : Nat) : Ctx → List (Term × Ty)
  | [] => []
  | some a :: Γ => (.var k, a) :: Ctx.claimsFrom (k+1) Γ
  | none :: Γ => Ctx.claimsFrom (k+1) Γ

/-- 文脈の型の主張の列。 -/
def Ctx.claims (Γ : Ctx) : List (Term × Ty) := Ctx.claimsFrom 0 Γ

/-- 主張を一つずらす写し（`ResultScope.shiftV 1 0` の主張の写しと同じ）。 -/
def Ctx.shiftClaim (p : Term × Ty) : Term × Ty :=
  (termBind (fun i => some (.var (shiftIndex 1 0 i))) p.1, p.2.shiftV 1 0)

theorem Ctx.claimsFrom_shift (k : Nat) (Γ : Ctx) :
    Ctx.claimsFrom (k+1) (Γ.map (Option.map (Ty.shiftV 1 0))) = (Ctx.claimsFrom k Γ).map Ctx.shiftClaim := by
  induction Γ generalizing k with
  | nil => rfl
  | cons o Γ ih =>
    cases o with
    | none => simp only [List.map_cons, Option.map_none, Ctx.claimsFrom]; exact ih (k+1)
    | some a =>
      simp only [List.map_cons, Option.map_some, Ctx.claimsFrom, List.map_cons, ih (k+1)]
      simp [Ctx.shiftClaim, shiftIndex]

/-- 自己を束縛した文脈の主張の列は、範囲の `extend` が作る主張の列である（`Ctx.extend` と `ResultScope.extend` の
一致）。 -/
theorem Ctx.claims_extend (Γ : Ctx) (a : Ty) (xs : List FunName) (r : Option (List FunName × Term)) :
    (Γ.extend a).claims = (ResultScope.extend ⟨xs, r, Γ.claims⟩ a).typed := by
  simp only [Ctx.claims, Ctx.extend, Ctx.claimsFrom, ResultScope.extend, ResultScope.shiftV]
  rw [Ctx.claimsFrom_shift]
  rfl

end Benitoite.Release.Refinement
