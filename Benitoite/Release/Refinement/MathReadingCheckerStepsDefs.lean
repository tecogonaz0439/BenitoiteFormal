import Benitoite.Release.Refinement.MathReadingCallArmPremises
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 検査器について抽象した数学の読みの段: 検査器について抽象した言明

検査器の組についての式・ブロック・腕の列の言明と、層の規則の事実の組を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-! ### 検査器について抽象した数学の読みの言明

式・ブロック・腕の列の言明（`Expr.MathMeaningAtIn`・`Block.MathMeaningAtIn`・`Arms.MathMeaningAtIn`）は閉じた経路の
検査器の成功を前提に置く。ここでは同じ言明を検査器の組 `ReflectChecker` について置き（`…MathMeaningAtInK`）、閉じた
経路の検査器の場合が元の言明と同じであることを示す。規則の段は、検査器が満たす規則ごとの数学の読みの事実の組を受け取る。
ここでは層の規則（`E_Refine`・`E_Sub`）の組（`ReflectChecker.MathLayerSpec`）を置き、閉じた経路と開いた経路の
検査器が満たすことを示し、層を外す段と括弧の段を検査器について示す。分解の事実のうち型の位置の組（`ReflectChecker.Spec`）
が既に述べるもの（層の取り違え、案内の無い節点、括弧）は、その組から受け取る。 -/

/-- 検査器の組 `K` についての式の言明。 -/
def Expr.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (e : Expr) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 検査器の組 `K` についてのブロックの言明。 -/
def Block.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 検査器の組 `K` についての腕の列の言明。 -/
def Arms.MathMeaningAtInK (K : ReflectChecker) (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl)
    (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (arms : Arms)
    (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (R : Option Ty)
    (p : Position) (E : ReflectTermEnv) (path : List Pred) (s : Option Term) (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (sr b : Ty) (ε : Eff) (excl : Pred) (o : ReflectSlotOut),
    sr.Support (· ∈ q.formation.atoms) → b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
    K.checkArmsAt q rows Δ C Γ Φ R p path' arms (sr.shiftV 1 0) b ε g = true →
    arms.reflectCases? B E path s sr excl g = some o → o.ObligationsAll Obs → arms.reflectCoveredWith q g = true →
    excl.CallsAll ι η Q → (excl.interpret ι η = true → ∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    MathMeaning cons ι ηΓ ((sr.shiftV 1 0).subst ts []) (s.bind (Term.interpret ι η)) →
    ReflectCasesCallsAll ι η Q o.cases ∧
    (excl.interpret ι η = true →
      (∃ pat ∈ arms.reflectPlainPatterns, ∃ m bs, pat.reflectMatch? B s sr = some (m, bs) ∧ m.interpret ι η = true) →
      ∃ c ∈ o.cases, c.1.interpret ι η = true) ∧
    ∀ c ∈ o.cases, c.1.interpret ι η = true → MathMeaning cons ι ηΓ (b.subst ts []) (c.2.1.bind (Term.interpret ι η))

/-- 閉じた経路の検査器についての式の言明は、元の言明である。 -/
theorem Expr.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {e : Expr}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {ηΓ : ObservationEnvModel} :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ ↔
      Expr.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ :=
  Iff.rfl

/-- 閉じた経路の検査器についてのブロックの言明は、元の言明である。 -/
theorem Block.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {b : Block}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {ηΓ : ObservationEnvModel} :
    Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ ↔
      Block.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ :=
  Iff.rfl

/-- 閉じた経路の検査器についての腕の列の言明は、元の言明である。 -/
theorem Arms.mathMeaningAtIn_iff_K {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {arms : Arms}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {E : ReflectTermEnv} {path : List Pred} {s : Option Term} {ηΓ : ObservationEnvModel} :
    Arms.MathMeaningAtIn Obs cons ι ts η Q B arms q rows Δ C Γ Φ R p E path s ηΓ ↔
      Arms.MathMeaningAtInK Check.reflectChecker Obs cons ι ts η Q B arms q rows Δ C Γ Φ R p E path s ηΓ :=
  Iff.rfl

/-- 層の規則の数学の読みの事実: 篩の導入の層（`E_Refine`）の成功は、式が値の項を持ち、検査の型が子の型の篩で、子は
基の型で検査され、篩の証明が自己をその項に開いた篩を示すことである。包摂の層（`E_Sub`）の成功は、子が案内の型と効果で
検査され、部分型の判定が通ることである。ブロックの包摂の層（`B_Sub`）も同じである（層の取り違えで検査が通らないことは、
型の位置の組の `ReflectChecker.LayerMismatchSpec` が述べる）。 -/
structure ReflectChecker.MathLayerSpec (K : ReflectChecker) : Prop where
  refine : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    a.Support (· ∈ q.formation.atoms) → h.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true →
    ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧
      (h.proof 0).checkAt Γ q.proofSteps (Γ.factsWith q.reading ++ Φ) ((h.pred 0).open t) = true
  sub : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true →
    K.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) (h.eff 0) g' = true ∧ Check.subtype q Γ Φ h 0 (h.ty 0) a = true
  blockSub : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {b : Block} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧ Check.subtype q Γ Φ h 0 (h.ty 0) a = true

/-- 閉じた経路の検査器は、層の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathLayerSpec : Check.reflectChecker.MathLayerSpec where
  refine := by
    intro q rows Δ C Γ Φ R p path e a ε h g' ha hh hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true at hc
    change ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      Check.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧ _
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i v hv
      split at hc
      · rename_i t s ht hs
        simp only [Bool.and_eq_true] at hc
        have heq := (CheckCompare.rawTyEq_spec
          (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
        exact ⟨v, t, hv, ht, heq.symm, hc.2.1, hc.2.2.2.1⟩
      · simp at hc
    · simp at hc
  sub := by
    intro q rows Δ C Γ Φ R p path e a ε h g' hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.1, hc.2.2.1⟩
  blockSub := by
    intro q rows Δ C Γ Φ R p path b a ε h g' hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    simp only [Check.allChecks, Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2.1⟩

/-- 開いた経路の検査器は、層の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathLayerSpec : CheckOpen.reflectChecker.MathLayerSpec where
  refine := by
    intro q rows Δ C Γ Φ R p path e a ε h g' ha hh hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Refine h [g']) = true at hc
    change ∃ v t, e.valueOf? = some v ∧ v.toTerm? = some t ∧ a = .refined (h.ty 0) (h.pred 0) ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e (h.ty 0) ε g' = true ∧ _
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · rename_i v hv
      split at hc
      · rename_i t s ht hs
        simp only [Bool.and_eq_true] at hc
        have heq := (CheckCompare.rawTyEq_spec
          (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
        exact ⟨v, t, hv, ht, heq.symm, hc.2.1, hc.2.2.2.1⟩
      · simp at hc
    · simp at hc
  sub := by
    intro q rows Δ C Γ Φ R p path e a ε h g' hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node .E_Sub h [g']) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.1, hc.2.2.1⟩
  blockSub := by
    intro q rows Δ C Γ Φ R p path b a ε h g' hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    simp only [Check.allChecks, Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2.1⟩

/-- 層の規則の事実を満たす検査器では、式の写しの場合の列の意味は、層を外した案内（`g.reflectPeel = g`）について成り立てば、
全ての案内について成り立つ（`Expr.reflectCases?_mathMeaning_of_peeled` の検査器の版）。 -/
theorem Expr.reflectCases?_mathMeaning_of_peeledK {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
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
      K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true → e.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    e.reflectCases? B E path g = some o → o.ObligationsAll Obs → e.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : e.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have ih := Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hval hnode g' (h.ty 0) ε o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_refine] at hcvr)
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        have hv' := hval v t _ o hv ht ho
        refine ⟨ih.1, ih.2.1, fun c hc' hgc => ?_⟩
        rw [hv' c hc' hgc]
        refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
        rw [← hv' c hc' hgc]
        exact ih.2.2 c hc' hgc
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hval hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Expr.reflectCoveredWith_sub] at hcvr)).mono htr
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 括弧の式（検査器の版）: 子の式の言明から、括弧の式の言明を得る（`Expr.MathMeaningAtIn.paren` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.paren {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hval : ∀ v t g o, (Expr.paren x).valueOf? = some v → v.toTerm? = some t →
      (Expr.paren x).reflectCases? B E path g = some o →
      ∀ c ∈ o.cases, c.1.interpret ι η = true → c.2.1.bind (Term.interpret ι η) = t.interpret ι ηΓ)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.paren x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_paren B x) hval ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_paren ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      have hg' : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) ge a ε o ha hg' (hS.paren_inv (h := hh) (ge := ge) hc) hx hObs
        (by reflect_cov_child)

/-- 局所の参照の式の数学の読みの検査が通れば、局所の環境のその位置の値は検査の型の数学の意味を満たす
（`Check.checkExprAt_local_mathValue` の検査器の版）。 -/
theorem ReflectChecker.local_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {i : Nat} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' (.local i) a ε g = true →
    (∃ t, Γ[i]? = some (some t)) ∧ MathMeaning cons ι ηΓ (a.subst ts []) (ηΓ i)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨t, ht, rfl⟩ := hl.local_inv hctx ha he hc
      exact ⟨⟨t, ht⟩, hη.2 i t ht⟩
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .var i := by simpa [Expr.valueOf?] using hv.symm
        subst hv'
        have ht' : t = .var i := by simpa [Val.toTerm?] using ht.symm
        subst ht'
        have ih := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open_var] at hgoal
        exact ⟨ih.1, MathMeaning.subst_refined_iff.mpr ⟨ih.2, (Pred.interpret_conjuncts _ _).mp hgoal⟩⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        have ih := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc'
        exact ⟨ih.1, htr _ ih.2⟩
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

end Benitoite.Release.Refinement.Surface
