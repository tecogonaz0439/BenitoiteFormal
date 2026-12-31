import Benitoite.Release.Refinement.ClosedClaims

/-!
# 閉じた主張の例

`predBind` は述語の中の署名を変えないが、変数の像の項が型変数を持つ署名の適用なら、像の述語はその署名を持つ。
-/
namespace Benitoite.Release.Refinement

/-- 一般には等式にならない: 変数の像の項が型変数を持つ署名の適用なら、像の述語はその署名を持つ。 -/
def sigT0 : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, [.tvar 0]⟩

example : (Pred.le (.integer 0) (.var 0)).allSigs? (SymbolSig.tvarsBelow? 0) = true := rfl
theorem predBind_brings_sig :
    (predBind (fun _ => some (.app (.defined "f") sigT0 [some (.var 0)])) (.le (.integer 0) (.var 0))).allSigs?
      (SymbolSig.tvarsBelow? 0) = false := rfl

end Benitoite.Release.Refinement
