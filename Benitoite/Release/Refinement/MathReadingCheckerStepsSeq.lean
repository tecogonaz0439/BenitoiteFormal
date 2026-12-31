import Benitoite.Release.Refinement.MathReadingCheckerStepsBlock

/-! # 検査器について抽象した数学の読みの段: 一つの枝の条件分岐・列・論理積の段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、一つの枝の条件分岐・列・論理積の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での枝のブロックの
言明から、式の言明を得る。検査の型は unit か、偽の条件の事実から導いた述語の篩を付けた unit である（`Expr.MathMeaningAtIn.ifOnly` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.ifOnly {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathCondSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtInK K Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.ifOnly c yes) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_ifOnly B c yes)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oc, hoc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pc, hpc, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oy, hoy, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [gc, gy], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · obtain ⟨hua, hcc, hfy, hyc⟩ := hM.ifOnly (hh := hh) (gc := gc) (gy := gy) hc
        rw [hr] at hfy
        have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
        subst hua
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        exact reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun _ => MathMeaning.unit_value)
      · obtain ⟨hba, hcc, hfy, hfn, hfu, hyc⟩ := hM.ifOnlyFacts (hh := hh) (gc := gc) (gy := gy) hc
        rw [hr] at hfy hfn hfu
        have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
        subst hba
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        refine reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun hnt => ?_)
        have hfnF := cond_false_facts hmc hpc hη hΦ hfn hnt
        have hu0 := Check.factsEntailedAt_math_holds hfu hη hfnF (hh.pred 0) List.mem_cons_self
        refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.unit_value, (Pred.interpret_conjuncts _ _).mp ?_⟩
        rw [Pred.interpret_shiftV_one_withSelf]
        exact hu0

/-- 文の列の規則の数学の読みの事実: 文の列（`B_Seq`）の成功は、続きが同じ事実で検査されることを含み、事実を足す文の列
（`B_SeqFacts`）の成功は、先の式が事実の述語の篩を付けた unit で検査され、続きがその述語を足した事実で検査されることを
含む。 -/
structure ReflectChecker.MathSeqSpec (K : ReflectChecker) : Prop where
  seq : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true →
    K.checkBlockAt q rows Δ C Γ Φ R p (Check.child path 1) rest a ε gr = true
  seqFacts : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {rest : Block} {a : Ty} {ε : Eff} {hh : Check.Hints}
    {ge gr : Check.Guide},
    K.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) e (.refined (.base .unit) ((hh.pred 0).shiftV 1 0)) ε ge
        = true ∧
      K.checkBlockAt q rows Δ C Γ (Φ ++ [hh.pred 0]) R p (Check.child path 1) rest a ε gr = true

/-- 閉じた経路の検査器は、文の列の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathSeqSpec : Check.reflectChecker.MathSeqSpec where
  seq := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, _, _, hcr, _⟩ := hc
    exact hcr
  seqFacts := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change Check.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true at hc
    rw [Check.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hce, _, hcr, _⟩ := hc
    exact ⟨hce, hcr⟩

/-- 開いた経路の検査器は、文の列の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathSeqSpec : CheckOpen.reflectChecker.MathSeqSpec where
  seq := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_Seq hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, _, _, hcr, _⟩ := hc
    exact hcr
  seqFacts := by
    intro q rows Δ C Γ Φ R p path e rest a ε hh ge gr hc
    change CheckOpen.checkBlockAt q rows Δ C Γ Φ R p path (.seq e rest) a ε (.node .B_SeqFacts hh [ge, gr]) = true at hc
    rw [CheckOpen.checkBlockAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hce, _, hcr, _⟩ := hc
    exact ⟨hce, hcr⟩

/-- 文の列（`B_Seq`・`B_SeqFacts`）: 先の式の言明と、事実が成り立つ全ての事実の列での続きの言明から、ブロックの言明を得る。
`B_SeqFacts` では、先の式は事実の述語の篩を付けた unit で検査され、続きはその述語を足した事実で検査される。述語は、先の式の
guard が真の場合の値の篩から局所の環境で成り立つ（`Block.MathMeaningAtIn.seq` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.seq {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hM : K.MathSeqSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ Φ' : List Pred, (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.seq e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_seq B e rest) ?_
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
    match gs, hl with
    | [ge, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hge, hgr, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hcr := hM.seq (hh := hh) (ge := ge) (gr := gr) hc
        exact ihr Φ hΦ (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      · obtain ⟨hce, hcr⟩ := hM.seqFacts (hh := hh) (ge := ge) (gr := gr) hc
        have hme := ihe (Check.child path' 0) ge _ ε oe (by simp [Ty.Support]) hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        obtain ⟨c, hcm, hcg⟩ := hme.2.1
        have hm := MathMeaning.subst_refined_iff.mp (hme.2.2 c hcm hcg)
        have hpred : (hh.pred 0).interpret ι ηΓ = true := by
          have h1 := (Pred.interpret_conjuncts _ _).mpr hm.2
          rwa [Pred.interpret_shiftV_one_withSelf] at h1
        refine ihr _ (fun x hx => ?_) (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        rcases List.mem_append.mp hx with hx | hx
        · exact hΦ x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hpred

/-- 短絡の演算の規則の数学の読みの事実: 短絡の連言（`E_And`）と選言（`E_Or`）の成功の各項（子の検査、右の式の事実の導出、
検査の型の比べ）。案内の子が二つの形と三つの形（右の式と偽の文字・真の文字を検査の型で検査する形）がある。 -/
structure ReflectChecker.MathShortSpec (K : ReflectChecker) : Prop where
  and2 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .boolean) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r (.base .boolean) ε gr = true
  and3 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr gf : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) true :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (Check.child path 2) (.literal (.boolean false)) a ε gf = true
  or2 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true →
    CheckCompare.rawTyEq q.formation.atoms (.base .boolean) a = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r (.base .boolean) ε gr = true
  or3 : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path : List Nat} {l r : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr gt : Check.Guide},
    K.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true →
    K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.factsEntailedAt (Γ.extend (hh.ty 0)) q.proofSteps
        ((Γ.extend (hh.ty 0)).factsWith q.reading ++ boolCond (.var 0) false :: Φ.map Pred.lift)
        ((hh.factsAt 0).map (Pred.shiftV 1 0)) (hh.proofsAt 0) = true ∧
      K.checkExprAt q rows Δ C Γ (hh.factsAt 0) R p (Check.child path 1) r a ε gr = true ∧
      K.checkExprAt q rows Δ C Γ Φ R p (Check.child path 2) (.literal (.boolean true)) a ε gt = true

/-- 閉じた経路の検査器は、短絡の演算の規則の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathShortSpec : Check.reflectChecker.MathShortSpec where
  and2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfy, hcr⟩
  and3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gf hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hc
    exact ⟨hcl, hfy, hcr, hcf⟩
  or2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfn, hcr⟩
  or3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gt hc
    change Check.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true at hc
    rw [Check.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hc
    exact ⟨hcl, hfn, hcr, hct⟩

/-- 開いた経路の検査器は、短絡の演算の規則の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathShortSpec : CheckOpen.reflectChecker.MathShortSpec where
  and2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfy, hcr⟩
  and3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gf hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.and l r) a ε (.node .E_And hh [gl, gr, gf]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hc
    exact ⟨hcl, hfy, hcr, hcf⟩
  or2 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hc
    exact ⟨hba, hcl, hfn, hcr⟩
  or3 := by
    intro q rows Δ C Γ Φ R p path l r a ε hh gl gr gt hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.or l r) a ε (.node .E_Or hh [gl, gr, gt]) = true at hc
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hc
    exact ⟨hcl, hfn, hcr, hct⟩

/-- 短絡の連言（`E_And`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と偽の文字が検査の型で検査され、連言の値が偽の場合は偽の文字の
検査（`Check.checkExprAt_boolLit_mathValue`）から、真の場合は右の場合の列の真の場合から意味を得る（`Expr.MathMeaningAtIn.and` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.and {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl0 : K.LeafSpec) (hM : K.MathShortSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.and l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_and B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_And] n = some gs := by
    cases h2 : g.reflectChildren [.E_And] 2 with
    | none => rw [h2] at hgs; exact ⟨3, by simpa using hgs⟩
    | some gs2 =>
      rw [h2] at hgs
      simp only [Option.orElse_some, Option.some.injEq] at hgs
      subst hgs
      exact ⟨2, h2⟩
  obtain ⟨n, hgs⟩ := hgs'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rl, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      obtain ⟨hba, hcl, hfy, hcr⟩ := hM.and2 (hh := hh) (gl := gl) (gr := gr) hc
      rw [hr] at hfy
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gf], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgf, _⟩ := hg
      obtain ⟨hcl, hfy, hcr, hcf⟩ := hM.and3 (hh := hh) (gl := gl) (gr := gr) (gf := gf) hc
      rw [hr] at hfy
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hfalse := ReflectChecker.boolLit_mathValue hK hS hl0 hr hD hη hΦ gf a ε ha hgf hcf
      refine reflectPredCases_truth_meaning (reflectAndCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · simpa using hfalse
      · cases hpr' : pr.interpret ι η
        · simpa using hfalse
        · obtain ⟨c, hcm, hcg, hcv⟩ := (reflectCasesPred?_interpret hpr).mp hpr'
          have hm := (hmr hpt).2.2 c hcm hcg
          rw [hcv] at hm
          simpa using hm

/-- 真偽値の文字の式の検査が通れば、検査の型の sort は真偽値である（`Check.checkExprAt_boolLit_sort` の検査器の版）。 -/
theorem ReflectChecker.boolLit_sort {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    a.sort? = some .boolean
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl.boolLit_inv ha he hc]
      rfl
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨_, _, _, _, rfl, hc', _⟩ := hK.refine ha hh hc
        exact ReflectChecker.boolLit_sort hK hS hl g' (h.ty 0) ε (hh.ty 0) hg' hc'
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype] at hs
        have hle := CheckSubtyping.LeCertificate.checkAs_sound (L := []) (A := .empty) (hh.ty 0) ha (hh.le 0) hs
        exact hle.sort_target (ReflectChecker.boolLit_sort hK hS hl g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
          (fun k => by simp)
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

end Benitoite.Release.Refinement.Surface
