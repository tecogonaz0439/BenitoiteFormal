import Benitoite.Release.Refinement.Surface.CheckOpen

/-! 閉じた入口も、範囲束縛節については空の範囲文脈の有限な開判断を使う。
旧閉判断を返す検査はCheckNoRangeClausesのcheckClausesAt_no_rangesとして保持する。 -/
namespace Benitoite.Release.Refinement.Surface.Check
noncomputable section

def closedRangeInput (q : Input) : Input :=
  {q with formation := {q.formation with rangeKinds := []}}

def checkClausesAt (q : Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (R : Option Ty) (εbody : Eff) (path : List Nat) (cs : Clauses) (a : Ty) (ε : Eff) (g : Guide) : Bool :=
  CheckOpen.checkClausesAt (closedRangeInput q) rows Δ C Γ Φ R εbody path cs a ε g

end
end Benitoite.Release.Refinement.Surface.Check
