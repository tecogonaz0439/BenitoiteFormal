import Benitoite.Release.Refinement.Surface.OpenSurfaceTyping

/-! # 範囲文脈を持つ表層の型付けの組み直し

改造前の演算子の規則の系、判断ごとの組み直しの補題 `rebuild` と、依存列の本体の型付け `BodyTy` を置く。
-/

namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

/-- 改造前の二項演算子の導出は、子の型をtにそろえた新規則の系である。 -/
theorem HasTypeQ.binary_legacy {D B opPrim Q ks Δ C Γ Φ R p o t b s ts lhs rhs r e a ε} :
        (Operator.binary o).allowed t = true →
        opPrim (.binary o) t = some (b, ts) → ts = (Operator.binary o).typeArgs t →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs t ε → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other rhs t ε →
        ValsTel D B ks C Γ 2 (bindParams Γ [t, t]) (liftMany 2 Φ) [.var 1, .var 0] (Tel.shiftV 2 0 s) r e →
        Ty.LeQ D.core [] .empty (bindParams Γ [t, t]) (liftMany 2 Φ) r (a.shiftV 2 0) →
        Eff.Covers (bindParams Γ [t, t]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) e →
        Ty.AnnotationR D.core ks C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.binary o t lhs rhs) a ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact .E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- 改造前の負号の導出は、子と結果をtにそろえた新規則の系である。 -/
theorem HasTypeQ.neg_legacy {D B opPrim Q ks Δ C Γ Φ R p t b s ts e0 r e ε} :
        Operator.neg.allowed t = true → opPrim .neg t = some (b, ts) → ts = [] →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e0 t ε →
        ValsTel D B ks C Γ 1 (bindParams Γ [t]) (liftMany 1 Φ) [.var 0] (Tel.shiftV 1 0 s) r e →
        Ty.LeQ D.core [] .empty (bindParams Γ [t]) (liftMany 1 Φ) r (t.shiftV 1 0) →
        Eff.Covers (bindParams Γ [t]) (liftMany 1 Φ) (Eff.shiftV 1 0 ε) e →
        Ty.AnnotationR D.core ks C Γ t →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.neg t e0) t ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact .E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h8

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasTypeQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p e a ε}
    (h : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε) : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε := by
  cases h with
  | E_BuilderOp h0 h1 h2 h3 h4 => exact .E_BuilderOp h0 h1 h2 h3 h4
  | E_Local h0 h1 => exact .E_Local h0 h1
  | E_Const h0 => exact .E_Const h0
  | E_Fun h0 => exact .E_Fun h0
  | E_FunDicts h0 h1 h2 h3 h4 h5 h6 => exact .E_FunDicts h0 h1 h2 h3 h4 h5 h6
  | E_MethName h0 h1 h2 h3 h4 h5 h6 => exact .E_MethName h0 h1 h2 h3 h4 h5 h6
  | E_Prim h0 => exact .E_Prim h0
  | E_Raise h0 h1 h2 h3 => exact .E_Raise h0 h1 h2 h3
  | E_HandleFail h0 h1 h2 h3 h4 h5 h6 => exact .E_HandleFail h0 h1 h2 h3 h4 h5 h6
  | E_Op h0 => exact .E_Op h0
  | E_OpDicts h0 h1 h2 h3 h4 h5 h6 => exact .E_OpDicts h0 h1 h2 h3 h4 h5 h6
  | E_DictValueDep h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_DictValueDep h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_ExternalName h0 h1 h2 h3 => exact .E_ExternalName h0 h1 h2 h3
  | E_NullCon h0 h1 h2 h3 h4 => exact .E_NullCon h0 h1 h2 h3 h4
  | E_ConValue h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_ConValue h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_Refine h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_Refine h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_Literal h0 => exact .E_Literal h0
  | E_NegInt => exact .E_NegInt
  | E_NegFloat => exact .E_NegFloat
  | E_NegDecimal h0 => exact .E_NegDecimal h0
  | E_NegInteger8 h0 => exact .E_NegInteger8 h0
  | E_NegInteger16 h0 => exact .E_NegInteger16 h0
  | E_NegInteger32 h0 => exact .E_NegInteger32 h0
  | E_NegFloat32 => exact .E_NegFloat32
  | E_Unit => exact .E_Unit
  | E_Block h0 => exact .E_Block h0
  | E_Paren h0 => exact .E_Paren h0
  | E_Record h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_Record h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_RecordUpdate h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_RecordUpdate h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_RecordRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_RecordRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_RecordUpdateRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => exact .E_RecordUpdateRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | E_ConCall h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_ConCall h0 h1 h2 h3 h4 h5 h6 h7
  | E_CallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_CallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_CallDirectValues h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_CallDirectValues h0 h1 h2 h3 h4 h5 h6 h7
  | E_PredicateCall h0 h1 h2 h3 h4 h5 => exact .E_PredicateCall h0 h1 h2 h3 h4 h5
  | E_PredicateProject h0 h1 h2 h3 h4 h5 h6 => exact .E_PredicateProject h0 h1 h2 h3 h4 h5 h6
  | E_CallExternal h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_CallExternal h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_CallExternalValues h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_CallExternalValues h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Call h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_Call h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeConCall h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_PipeConCall h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_PipeConValue h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeConValue h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeCallDirect h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeCallDirect h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeCall h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_PipeCall h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_PipeApplyDirect h0 h1 h2 h3 h4 h5 h6 => exact .E_PipeApplyDirect h0 h1 h2 h3 h4 h5 h6
  | E_PipeApply h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeApply h0 h1 h2 h3 h4 h5 h6 h7
  | E_PartialCallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_PartialCallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_PartialCall h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_PartialCall h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_PartialCallDirectDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .E_PartialCallDirectDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | E_PartialCallDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_PartialCallDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_PartialCon h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact .E_PartialCon h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Not h0 h1 h2 => exact .E_Not h0 h1 h2
  | E_And h0 h1 h2 h3 h4 h5 h6 => exact .E_And h0 h1 h2 h3 h4 h5 h6
  | E_Or h0 h1 h2 h3 h4 h5 h6 => exact .E_Or h0 h1 h2 h3 h4 h5 h6
  | E_List h0 h1 h2 => exact .E_List h0 h1 h2
  | E_ListRefined h0 h1 h2 h3 => exact .E_ListRefined h0 h1 h2 h3
  | E_ListSpread h0 h1 h2 h3 h4 h5 => exact .E_ListSpread h0 h1 h2 h3 h4 h5
  | E_Interpolation h0 h1 h2 h3 => exact .E_Interpolation h0 h1 h2 h3
  | E_Lam h0 h1 h2 => exact .E_Lam h0 h1 h2
  | E_If h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_If h0 h1 h2 h3 h4 h5 h6 h7
  | E_ElseIf h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_ElseIf h0 h1 h2 h3 h4 h5 h6 h7
  | E_IfOnly h0 h1 h2 h3 h4 => exact .E_IfOnly h0 h1 h2 h3 h4
  | E_IfOnlyFacts h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_IfOnlyFacts h0 h1 h2 h3 h4 h5 h6 h7
  | E_Match h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_Match h0 h1 h2 h3 h4 h5 h6 h7
  | E_ReturnTail h0 => exact .E_ReturnTail h0
  | E_ReturnOther h0 h1 h2 => exact .E_ReturnOther h0 h1 h2
  | E_TryResult h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => exact .E_TryResult h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | E_TryOption h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => exact .E_TryOption h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | E_TryResultDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => exact .E_TryResultDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  | E_TryResultDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => exact .E_TryResultDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | E_TryOptionDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .E_TryOptionDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | E_TryOptionDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_TryOptionDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_With h0 h1 h2 h3 h4 => exact .E_With h0 h1 h2 h3 h4
  | E_Lazy h0 h1 => exact .E_Lazy h0 h1
  | E_Handle h0 h1 h2 => exact .E_Handle h0 h1 h2
  | E_Resume h0 h1 h2 h3 => exact .E_Resume h0 h1 h2 h3
  | E_Sub h0 h1 h2 h3 => exact .E_Sub h0 h1 h2 h3

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasTypesQ.rebuild {D B ks opPrim Q Δ C Γ Φ R es as ε}
    (h : HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε) : HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε := by
  cases h with
  | nil => exact .nil
  | cons h0 h1 => exact .cons h0 h1

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasEachQ.rebuild {D B ks opPrim Q Δ C Γ Φ R es a ε}
    (h : HasEachQ D B ks opPrim Q Δ C Γ Φ R es a ε) : HasEachQ D B ks opPrim Q Δ C Γ Φ R es a ε := by
  cases h with
  | nil => exact .nil
  | cons h0 h1 => exact .cons h0 h1

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasFixedQ.rebuild {D B ks opPrim Q Δ C Γ Φ R args as ε}
    (h : HasFixedQ D B ks opPrim Q Δ C Γ Φ R args as ε) : HasFixedQ D B ks opPrim Q Δ C Γ Φ R args as ε := by
  cases h with
  | nil => exact .nil
  | expr h0 h1 => exact .expr h0 h1
  | hole h0 => exact .hole h0

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasArmsQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p arms a b ε}
    (h : HasArmsQ D B ks opPrim Q Δ C Γ Φ R p arms a b ε) : HasArmsQ D B ks opPrim Q Δ C Γ Φ R p arms a b ε := by
  cases h with
  | nil => exact .nil
  | plain h0 h1 h2 h3 h4 h5 h6 h7 => exact .plain h0 h1 h2 h3 h4 h5 h6 h7
  | guarded h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .guarded h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasClausesQ.rebuild {D B ks opPrim Q Δ C Γ Φ R εb cs t ε}
    (h : HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε) : HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε := by
  cases h with
  | nil => exact .nil
  | closed h0 h1 => exact .closed h0 h1
  | cons h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .cons h0 h1 h2 h3 h4 h5 h6 h7 h8
  | consRanges h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .consRanges h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasBlockQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p body a ε}
    (h : HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε) : HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε := by
  cases h with
  | B_BuilderBind h0 h1 h2 h3 => exact .B_BuilderBind h0 h1 h2 h3
  | B_Empty => exact .B_Empty
  | B_Last h0 => exact .B_Last h0
  | B_LastBind h0 => exact .B_LastBind h0
  | B_LastDiscard h0 => exact .B_LastDiscard h0
  | B_Bind h0 h1 h2 => exact .B_Bind h0 h1 h2
  | B_Discard h0 h1 h2 => exact .B_Discard h0 h1 h2
  | B_Seq h0 h1 h2 h3 => exact .B_Seq h0 h1 h2 h3
  | B_SeqFacts h0 h1 h2 h3 h4 => exact .B_SeqFacts h0 h1 h2 h3 h4
  | B_LastPat h0 h1 h2 h3 h4 h5 h6 h7 => exact .B_LastPat h0 h1 h2 h3 h4 h5 h6 h7
  | B_BindPat h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .B_BindPat h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | B_Sub h0 h1 h2 h3 => exact .B_Sub h0 h1 h2 h3

/-- 元の依存列を一度だけ下り、表層の本体をその戻り値契約で検査する。 -/
inductive BodyTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind)
    (op : OpPrim) (Q : NoFailCtx) : TypeCtx → Ctx → List Pred → Tel → Block → Prop
  | done {C Γ Φ a e body} : HasBlockQ D B ks op Q [] C Γ Φ (some a) .tail body a e →
      BodyTy D B ks op Q C Γ Φ (.done a e) body
  | param {C Γ Φ name a rest body} : BodyTy D B ks op Q C (Γ.extend a) (Φ.map Pred.lift) rest body →
      BodyTy D B ks op Q C Γ Φ (.param name a rest) body

end
end Benitoite.Release.Refinement.Surface.OpenSurface
