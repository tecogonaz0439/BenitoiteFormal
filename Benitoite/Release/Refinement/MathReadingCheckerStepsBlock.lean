import Benitoite.Release.Refinement.MathReadingCheckerStepsLeaves

/-! # 検査器について抽象した数学の読みの段: 文と条件分岐の段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、文と条件分岐の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 値を捨てる文（`B_Discard`）: 捨てる式が写せ、続きの言明があれば、ブロックの言明を得る（場合の列は続きの列）（`Block.MathMeaningAtIn.discard` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.discard {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihr : Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.discard e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_discard B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨_, hcr⟩ := hBk.discard_inv (e := e) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, _, hgr⟩ := guideSupport_pair_bindK hg
      exact ihr (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)

/-- 空のブロック（`B_Empty`）: 検査の型は unit であり、場合の列は unit の値の一つの場合である（`Block.MathMeaningAtIn.empty` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.empty {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B .empty q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_empty B) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [], _ =>
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp
        (hBk.empty_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p) (path := path') (hh := hh) hc)
      subst hua
      refine ⟨fun c hc => ?_, ⟨_, List.mem_singleton_self _, rfl⟩, fun c hc _ => ?_⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨trivial, fun _ t ht => by simp only [Option.some.injEq] at ht; subst ht; simp [Term.CallsAll]⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 束縛で終わるブロック（`B_LastBind`）: 束縛する式の言明から、ブロックの言明を得る（検査の型は unit）（`Block.MathMeaningAtIn.lastBind` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastBind {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastBind k t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastBind B k t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := hBk.lastBind_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (n := k) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge t ε oe ht (guideSupport_single_ctlPK hg) hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 値を捨てて終わるブロック（`B_LastDiscard`）: 捨てる式の言明から、ブロックの言明を得る（検査の型は unit）（`Block.MathMeaningAtIn.lastDiscard` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.lastDiscard {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.lastDiscard e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_lastDiscard B e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.2] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := hBk.lastDiscard_inv (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (e := e) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs := guideSupport_single_ctlPK hg
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge (hh.ty 0) ε oe ((guideSupport_hints_ctlK hg).ty 0) hs hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 条件分岐の規則の数学の読みの事実: 条件分岐（`E_If`）の成功は、二つの枝の事実が、条件の真偽を足した文脈の事実から
導かれることを含む。続きの条件分岐（`E_ElseIf`）と一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）は、検査の成功の
各項（子の検査、事実の導出、検査の型の比べ）である。 -/
structure ReflectChecker.MathCondSpec (K : ReflectChecker) : Prop where
  ite : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes no : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gc gy gn : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true →
    Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true
  elseIf : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {no : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {gc gy gn : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes a ε gy = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 1) R p (Check.child path 2) no a ε gn = true
  ifOnly : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {gc gy : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .unit) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes (.base .unit) ε gy = true
  ifOnlyFacts : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {c : Expr} {yes : Block} {a : Ty} {ε : Eff} {hh : Check.Hints} {gc gy : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true →
    CheckCompare.rawTyEq q.formation.atoms (Ty.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) c (hh.ty 0) ε gc = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 1).map (Pred.shiftV 1 0)) (hh.proofsAt 1) = true ∧
      Check.factsEntailedAt Γ q.proofSteps (Γ.factsWith q.reading ++ hh.factsAt 1) [hh.pred 0] (hh.proofsAt 2) = true ∧
      K.checkBlockAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) yes
        (Ty.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) ε gy = true

/-- 閉じた経路の検査器は、条件分岐の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathCondSpec : Check.reflectChecker.MathCondSpec where
  ite := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  elseIf := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
    exact ⟨hcc, hfy, hfn, hyc, hnc⟩
  ifOnly := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
    exact ⟨hua, hcc, hfy, hyc⟩
  ifOnlyFacts := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
    exact ⟨hba, hcc, hfy, hfn, hfu, hyc⟩

/-- 開いた経路の検査器は、条件分岐の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathCondSpec : CheckOpen.reflectChecker.MathCondSpec where
  ite := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ite c yes no) a ε (.node .E_If hh [gc, gy, gn]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  elseIf := by
    intro q rows Δ C Γ Φ R p path c yes no a ε hh gc gy gn hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.elseIf c yes no) a ε (.node .E_ElseIf hh [gc, gy, gn]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
    exact ⟨hcc, hfy, hfn, hyc, hnc⟩
  ifOnly := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnly hh [gc, gy]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
    exact ⟨hua, hcc, hfy, hyc⟩
  ifOnlyFacts := by
    intro q rows Δ C Γ Φ R p path c yes a ε hh gc gy hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.ifOnly c yes) a ε (.node .E_IfOnlyFacts hh [gc, gy]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
    exact ⟨hba, hcc, hfy, hfn, hfu, hyc⟩

/-- 条件分岐（`E_If`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での二つの枝のブロックの言明から、式の言明を得る。
枝の事実は、条件の写しの意味と、検査器が真の条件（偽の条件）の下で検査した事実の導出から得る（`cond_true_facts`・`cond_false_facts`）（`Expr.MathMeaningAtIn.ite` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.ite {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes no : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.ite c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_ite B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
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
    | [gc, gy, gn], _ =>
      obtain ⟨hfy, hfn⟩ := hM.ite (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      rw [hr] at hfy hfn
      obtain ⟨hcc, hyc, hnc⟩ := hC.ite_inv (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hyF := cond_true_facts hmc hpc hη hΦ hfy
      have hnF := cond_false_facts hmc hpc hη hΦ hfn
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (hyF hpt) (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gy a ε oy ha
          hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (hnF hnt) (reflectPathWith_of_interpret hpa hnt) (Check.child path' 2) gn a ε on ha
          hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 続きの条件分岐（`E_ElseIf`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での真の枝のブロックと偽の枝の式の言明
から、式の言明を得る（`Expr.MathMeaningAtIn.ite` と同じ形）（`Expr.MathMeaningAtIn.elseIf` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.elseIf {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {no : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtInK K Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.elseIf c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_elseIf B c yes no)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      obtain ⟨hcc, hfy, hfn, hyc, hnc⟩ := hM.elseIf (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
      rw [hr] at hfy hfn
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
          (Check.child path' 1) gy a ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (cond_false_facts hmc hpc hη hΦ hfn hnt) (reflectPathWith_of_interpret hpa hnt)
          (Check.child path' 2) gn a ε on ha hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

end Benitoite.Release.Refinement.Surface
