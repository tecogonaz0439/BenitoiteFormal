import Benitoite.Release.Refinement.MathReadingCheckerStepsRecordUpdateRefined

/-! # 検査器について抽象した数学の読みの段の例

閉じた経路と開いた経路の検査器について、層を外す段・括弧の段・局所の参照の段が成り立つことを確かめる例を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 閉じた経路の検査器の場合: 層を外す段は元の段（`Expr.reflectCases?_mathMeaning_of_peeled`）の言明を与える。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Expr.ReflectReadsPeeled B e)
    (hval : ∀ v t g o, e.valueOf? = some v → v.toTerm? = some t → e.reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases)
    (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true)
    (ho : e.reflectCases? B E path g = some o) (hObs : o.ObligationsAll Obs) (hcvr : e.reflectCoveredWith q g = true) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases :=
  Expr.reflectCases?_mathMeaning_of_peeledK Check.reflectChecker_mathLayerSpec Check.reflectChecker_coreSpec hr hD hη hΦ hread hval hnode g a ε o
    ha hg hc ho hObs hcvr

/-- 開いた経路の検査器でも、括弧の段は成り立つ。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hval : ∀ v t g o, (Expr.paren x).valueOf? = some v → v.toTerm? = some t →
      (Expr.paren x).reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (ih : Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B x q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B (.paren x) q rows Δ C Γ Φ R p E path ηΓ :=
  Expr.MathMeaningAtInK.paren CheckOpen.reflectChecker_mathLayerSpec CheckOpen.reflectChecker_coreSpec hr hD hη hΦ
    hval ih

/-- 開いた経路の検査器でも、局所の参照の段は成り立つ。 -/
example {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtInK CheckOpen.reflectChecker Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ :=
  Expr.MathMeaningAtInK.local CheckOpen.reflectChecker_mathLayerSpec CheckOpen.reflectChecker_coreSpec
    CheckOpen.reflectChecker_leafSpec hr hD hctx hη hΦ hL hQ hp

end Benitoite.Release.Refinement.Surface
