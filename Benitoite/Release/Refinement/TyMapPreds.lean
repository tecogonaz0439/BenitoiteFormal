import Benitoite.Release.Refinement.ValueShiftSyntax

/-! # 型の中の篩の述語の写し

型の構造を変えずに、型の中の全ての篩の述語を写す。論理の範囲の写し（`LogicScope.lean`）からも使えるよう、
数学の読みの層の外に置く。 -/

namespace Benitoite.Release.Refinement

mutual
  /-- 型の中の全ての篩の述語を `F` で写す（型の構造は変えない）。 -/
  def Ty.mapPreds (F : Pred → Pred) : Ty → Ty
    | .base b => .base b
    | .opaque o ix => .opaque o ix
    | .data d as => .data d (Ty.mapPredsTys F as)
    | .list a => .list (a.mapPreds F)
    | .fn ns ps r e => .fn ns (Ty.mapPredsTys F ps) (r.mapPreds F) (Eff.mapPreds F e)
    | .tvar i => .tvar i
    | .reference a => .reference (a.mapPreds F)
    | .lazy a => .lazy (a.mapPreds F)
    | .cont b t e => .cont (b.mapPreds F) (t.mapPreds F) (Eff.mapPreds F e)
    | .map a b => .map (a.mapPreds F) (b.mapPreds F)
    | .set a => .set (a.mapPreds F)
    | .bytes => .bytes
    | .dict cl a => .dict cl (a.mapPreds F)
    | .tapp i as => .tapp i (Ty.mapPredsTys F as)
    | .ctor φ => .ctor φ
    | .refined a p => .refined (a.mapPreds F) (F p)
    | .dependentFn t => .dependentFn (Tel.mapPreds F t)
    | .external id as => .external id (Ty.mapPredsTys F as)
    | .scoped o k ix => .scoped o k ix
    | .pathBases => .pathBases
    | .scopePattern k => .scopePattern k
  def Tel.mapPreds (F : Pred → Pred) : Tel → Tel
    | .done r e => .done (r.mapPreds F) (Eff.mapPreds F e)
    | .param n a t => .param n (a.mapPreds F) (Tel.mapPreds F t)
  def Ty.mapPredsTys (F : Pred → Pred) : List Ty → List Ty
    | [] => []
    | a :: as => a.mapPreds F :: Ty.mapPredsTys F as
  def Eff.mapPreds (F : Pred → Pred) : Eff → Eff
    | .mk a fs => .mk a (Ty.mapPredsTys F fs)
end

end Benitoite.Release.Refinement
