import Benitoite.Release.Refinement.MathReadingTerminates

/-!
# 評価の guard の呼出しの燃料（帰納の一歩の前提）

燃料つきの評価器 `LogicDefs.evalFuel` は、節の前に評価の guard を読む。帰納の一歩（`LogicDefs.ResultStep`）の結論は、
評価の guard の呼出しが燃料を持つこと（`LogicDef.GuardCallsOk` の前半）を含む。ここでは、それを前提に置く形
（`LogicDefs.GuardCallsStep`）を定める。前提を満たす適用で、順位の小さい適用の停止と結果の篩を仮定すれば、評価の
guard の呼出しが燃料を持つ。評価の guard の呼出しが真に前の成分の関数だけを呼ぶ表では、前の成分の停止から満たす形として
置く（ここでは前提）。この形は内部の補題の前提であり、公理でも主な定理の前提でもない。
-/
namespace Benitoite.Release.Refinement

/-- 評価の guard の呼出しの燃料の前提: 前提を満たす適用で、順位の小さい適用の停止と結果の篩の行の成り立ちを仮定すれば、
評価の guard の呼出し（標準のモデルに型引数の割当を置いて読む）が燃料を持つ。 -/
def LogicDefs.GuardCallsStep (cons : ConName → Option ConDecl) (L : LogicDefs) : Prop :=
  ∀ f ts os d, L.lookup f = some d → ts.length = d.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
    MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (d.params.map (·.subst ts [])) os →
    (∀ p ∈ d.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true) →
    (∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank f (Ty.typeArgSorts ts) os) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os') →
    d.evalGuard.CallsOk L.evalFuel (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os)

end Benitoite.Release.Refinement
