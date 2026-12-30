import Benitoite.Release.Refinement.MathReadingClaimsHoldsSubst
import Benitoite.Release.Refinement.MathReadingTypeArgsClose

/-!
# 型引数を代入した主張の成り立ちと、消した型引数を閉じた型へ戻す写しの例

型引数の列の中の型変数は、その型引数へ写る。列の外の型変数は、閉じた観測の無い型へ写り、sort を持たない。文脈の主張の
列の主張は、型引数を代入した文脈の型の意味から成り立つ。
-/
namespace Benitoite.Release.Refinement

namespace ClaimsHoldsSubstExample

/-- 型引数の列の中の型変数は、その型引数へ写る。 -/
example : (ErasedTy.list (.tvar 0)).closeWith [.base .string] = .list (.base .string) := rfl

/-- 型引数の列の外の型変数は、閉じた観測の無い型へ写る。 -/
example : (ErasedTy.list (.tvar 1)).closeWith [.base .string] = .list Ty.closedNoObs := rfl

/-- 列の外の型変数を写した型は、sort を持たない。 -/
example : ((ErasedTy.tvar 0).closeWith []).sort? = none := rfl

/-- 消した型の sort は、写した型の sort である。 -/
example : ((ErasedTy.sort .decimal).closeWith []).sort? = some .decimal := rfl

/-- 整数の変数の文脈では、変数 `0` の主張は、代入の無い型引数の下で成り立つ。 -/
example (cons : ConName → Option ConDecl) (ι : SymbolModel) (η : ObservationEnvModel)
    (h : ObservationEnvModel.MathCtxSubst cons ι [] η [some (.base .integer)]) :
    ClaimsHoldAt cons ι η ⟨[], none, Ctx.claims [some (.base .integer)]⟩ :=
  ClaimsHoldAtSubst.nil_iff.mp (ClaimsHoldAtSubst.of_mathCtxSubst h [] none)

end ClaimsHoldsSubstExample

end Benitoite.Release.Refinement
