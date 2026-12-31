import Benitoite.Release.Refinement.Surface.RulesTyping

/-! # 改造前の演算子の規則

改造前の二項演算子と負号の導出を、子の型をそろえた新しい規則の系として置く。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 改造前の二項演算子の導出は、子の型をtにそろえた新規則の系である。 -/
theorem HasTypeQ.binary_legacy {D B opPrim Q Δ C Γ Φ R p o t b s ts lhs rhs r e a ε} :
        (Operator.binary o).allowed t = true →
        opPrim (.binary o) t = some (b, ts) → ts = (Operator.binary o).typeArgs t →
        CallHeadTy D B Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B opPrim Q Δ C Γ Φ R .other lhs t ε → HasTypeQ D B opPrim Q Δ C Γ Φ R .other rhs t ε →
        ValsTel D B C Γ 2 (bindParams Γ [t, t]) (liftMany 2 Φ) [.var 1, .var 0] (Tel.shiftV 2 0 s) r e →
        Ty.LeQ D.core [] .empty (bindParams Γ [t, t]) (liftMany 2 Φ) r (a.shiftV 2 0) →
        Eff.Covers (bindParams Γ [t, t]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) e →
        Ty.Annotation D.core C Γ a →
        HasTypeQ D B opPrim Q Δ C Γ Φ R p (.binary o t lhs rhs) a ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact .E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- 改造前の負号の導出は、子と結果をtにそろえた新規則の系である。 -/
theorem HasTypeQ.neg_legacy {D B opPrim Q Δ C Γ Φ R p t b s ts e0 r e ε} :
        Operator.neg.allowed t = true → opPrim .neg t = some (b, ts) → ts = [] →
        CallHeadTy D B Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B opPrim Q Δ C Γ Φ R .other e0 t ε →
        ValsTel D B C Γ 1 (bindParams Γ [t]) (liftMany 1 Φ) [.var 0] (Tel.shiftV 1 0 s) r e →
        Ty.LeQ D.core [] .empty (bindParams Γ [t]) (liftMany 1 Φ) r (t.shiftV 1 0) →
        Eff.Covers (bindParams Γ [t]) (liftMany 1 Φ) (Eff.shiftV 1 0 ε) e →
        Ty.Annotation D.core C Γ t →
        HasTypeQ D B opPrim Q Δ C Γ Φ R p (.neg t e0) t ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact .E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h8

end Benitoite.Release.Refinement.Surface
