import Benitoite.Release.Refinement.MathReadingExprControlBind

/-! # 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）: 定数の式、局所の参照、条件分岐の残り、文の列、選言

定数の式・局所の参照・`elseIf`・一つの枝の条件分岐・文の列の腕と、真偽値の sort の事実、短絡の選言の腕を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 定数の式（`E_Const`）: 局所を全て隠した文脈と事実の無い前提で検査した本体の言明から、式の言明を得る。検査の型は注釈の
型であり、写しの場合の列は本体の列である。 -/
theorem Expr.MathMeaningAtIn.constE {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {body : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihb : ∀ path₀ : List Nat, Expr.MathMeaningAtIn Obs cons ι ts η Q B body (q.forConstant path₀) rows [] C
      (Γ.map fun _ => none) [] R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.constE t body) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_constE B t body)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ob, hob, ho⟩ := Option.bind_eq_some_iff.mp ho
  split at ho
  · cases ho
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_singleton] at hr'
      subst hr'
      match gs, hl with
      | [gb], _ =>
        obtain ⟨hta, hcb⟩ := Check.reflectChecker_const (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc
        have hta := (CheckCompare.rawTyEq_spec ht ha).mp hta
        subst hta
        exact ihb path' (Check.child path' 0) gb t Eff.empty o ht (guideSupport_single_ctl' hg) hcb hob hObs
          (by rw [Expr.reflectCoveredWith_forConstant]; reflect_cov_child)
  · cases ho

/-- 局所の参照（`E_Local`）: 局所の列の対応と経路の条件の下で、式の言明が成り立つ（`Expr.reflectCases?_local_mathMeaning`
の言明の形）。 -/
theorem Expr.MathMeaningAtIn.local {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ :=
  fun _ _ _ _ _ ha hg hc ho _ _ => Expr.reflectCases?_local_mathMeaning hr hD hctx hη hΦ hL hQ hp ha hg hc ho

/-- 続きの条件分岐（`E_ElseIf`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での真の枝のブロックと偽の枝の式の言明
から、式の言明を得る（`Expr.MathMeaningAtIn.ite` と同じ形）。 -/
theorem Expr.MathMeaningAtIn.elseIf {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {no : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.elseIf c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_elseIf B c yes no)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, hgn, _⟩ := hg
      rw [Check.checkExprAt.eq_def] at hc
      simp only [Bool.and_eq_true, Check.allChecks] at hc
      obtain ⟨_, hcc, _, _, hfy, hfn, hyc, hnc, _⟩ := hc
      rw [hr] at hfy hfn
      have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectIte_meaning hmc.1 hpc
        (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
          (Check.child path' 1) gy a ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
        (fun hnt => ihn _ _ (cond_false_facts hmc hpc hη hΦ hfn hnt) (reflectPathWith_of_interpret hpa hnt)
          (Check.child path' 2) gn a ε on ha hgn hnc hon (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 一つの枝の条件分岐（`ifOnly`）の段の場合の列の意味: 条件の場合の列の呼出しが条件を満たし、条件が真のとき枝の列が意味を
満たし、条件が偽のとき unit の値が `M` を満たせば、枝の列を条件で包んだ列と、否定の条件の unit の場合を並べた列も意味を
満たす。 -/
theorem reflectIfOnly_meaning {Q : CallCond} {M : Option Observation → Prop} {cc ys : List ReflectSlotCase} {p : Pred}
    (hc : ReflectCasesCallsAll ι η Q cc) (hp : reflectCasesPred? cc = some p)
    (hy : p.interpret ι η = true → ReflectCasesMeaning ι η Q M ys)
    (hu : (reflectNot p).interpret ι η = true → M (some .unitValue)) :
    ReflectCasesMeaning ι η Q M
      (reflectLive (ys.map (ReflectSlotCase.guarded p)) ++
        reflectLive [((reflectNot p, some .unitValue, .sort .unit) : ReflectSlotCase)]) := by
  have hpc := reflectCasesPred?_callsAll hc hp
  refine ⟨(reflectLive_callsAll (guarded_callsAll hpc fun h => (hy h).1)).append (reflectLive_callsAll ?_), ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨reflectNot_callsAll hpc, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  · cases hpi : p.interpret ι η
    · have hnp : (reflectNot p).interpret ι η = true := by rw [reflectNot_interpret, hpi]; rfl
      exact ⟨_, List.mem_append_right _ (reflectLive_mem_of_interpret (List.mem_singleton_self _) hnp), hnp⟩
    · obtain ⟨c, hcm, hcg⟩ := (hy hpi).2.1
      exact ⟨ReflectSlotCase.guarded p c,
        List.mem_append_left _ (reflectLive_mem_of_interpret (List.mem_map_of_mem hcm) (reflectAnd_interpret_of hpi hcg)),
        reflectAnd_interpret_of hpi hcg⟩
  · intro c hcm hcg
    rcases List.mem_append.mp hcm with h1 | h2
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret (reflectLive_mem h1) hcg
      exact (hy hpt).2.2 c0 hc0 hc0g
    · have h2' := reflectLive_mem h2
      simp only [List.mem_singleton] at h2'
      subst h2'
      simpa [Term.interpret] using hu hcg

/-- 一つの枝の条件分岐（`E_IfOnly`・`E_IfOnlyFacts`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での枝のブロックの
言明から、式の言明を得る。検査の型は unit か、偽の条件の事実から導いた述語の篩を付けた unit である。 -/
theorem Expr.MathMeaningAtIn.ifOnly {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.ifOnly c yes) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_ifOnly B c yes)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [gc, gy], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgc, hgy, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hua, hcc, _, _, hfy, hyc, _⟩ := hc
        rw [hr] at hfy
        have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
        subst hua
        have hmc := ihc (Check.child path' 0) gc (hh.ty 0) ε oc (hhs.ty 0) hgc hcc hoc (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
        exact reflectIfOnly_meaning hmc.1 hpc
          (fun hpt => ihy _ _ (cond_true_facts hmc hpc hη hΦ hfy hpt) (reflectPathWith_of_interpret hpa hpt)
            (Check.child path' 1) gy _ ε oy ha hgy hyc hoy (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))
          (fun _ => MathMeaning.unit_value)
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hba, hcc, _, _, hfy, hfn, hfu, _, hyc, _⟩ := hc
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

/-- 文の列（`B_Seq`・`B_SeqFacts`）: 先の式の言明と、事実が成り立つ全ての事実の列での続きの言明から、ブロックの言明を得る。
`B_SeqFacts` では、先の式は事実の述語の篩を付けた unit で検査され、続きはその述語を足した事実で検査される。述語は、先の式の
guard が真の場合の値の篩から局所の環境で成り立つ。 -/
theorem Block.MathMeaningAtIn.seq {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ Φ' : List Pred, (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ' R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.seq e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_seq B e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    match gs, hl with
    | [ge, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hge, hgr, _⟩ := hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, _, _, hcr, _⟩ := hc
        exact ihr Φ hΦ (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      · rw [Check.checkBlockAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hce, _, hcr, _⟩ := hc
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

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement

private theorem Ty.sort?_norm_ctl (a : Ty) : a.norm.sort? = a.sort? := by
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [←Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact Ty.sort?_norm_ctl a
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 部分型の下の型が、範囲の型の sort でない sort を持てば、上の型も同じ sort を持つ。範囲の型の sort では、範囲を忘れる
部分型（`scoped_forget`）が観測を持たない不透明の型へ移すので成り立たない。 -/
theorem Ty.LeQ.sort_target {P Γ Φ a b s} (h : Ty.LeQ P L A Γ Φ a b) (hs : a.sort? = some s)
    (hk : ∀ k, s ≠ .target k) : b.sort? = some s := by
  match h with
  | .refl => exact hs
  | .convert he => rw [← Ty.sort?_norm_ctl b, ← he, Ty.sort?_norm_ctl]; exact hs
  | .trans h g => exact g.sort_target (h.sort_target hs hk) hk
  | .data _ | .fn_effect _ | .list _ | .lazy _ | .map_value _ _ => exact hs
  | .forget | .introduce .. => exact hs
  | .refine h .. => exact h.sort_target hs hk
  | .dependentFn _ | .scoped _ => exact hs
  | .scoped_forget =>
    simp only [Ty.sort?, Option.some.injEq] at hs
    exact absurd hs.symm (hk _)

/-- sort が真偽値の型の数学の意味を満たす観測は、真偽値の観測である。 -/
theorem MathMeaning.boolean_of_sort {cons : ConName → Option ConDecl} {ι : SymbolModel} {ηΓ : ObservationEnvModel}
    {a : Ty} {v : Option Observation} (hs : a.sort? = some .boolean) (hm : MathMeaning cons ι ηΓ a v) :
    ∃ b, v = some (.boolean b) := by
  cases hm with
  | mk hsh _ =>
    have hcs : a.norm.core.sort? = some .boolean := by rw [Ty.sort?_core, Ty.sort?_norm_ctl]; exact hs
    generalize a.norm.core = A at hsh hcs
    cases hsh with
    | unobserved h => rw [h] at hcs; cases hcs
    | @sorted _ ob _ h _ _ hob =>
      rw [h] at hcs
      cases hcs
      cases ob <;> simp only [Observation.sort, reduceCtorEq] at hob
      exact ⟨_, rfl⟩
    | data => simp [Ty.sort?] at hcs
    | list => simp [Ty.sort?] at hcs

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

private theorem guideSupport_single_or {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 真偽値の文字の式の検査が通れば、検査の型の sort は真偽値である。篩の導入の層は sort を変えず、部分型の層は、真偽値の
sort を上の型へ保つ（`Ty.LeQ.sort_target`）。 -/
theorem Check.checkExprAt_boolLit_sort {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    Check.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    a.sort? = some .boolean
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.reflectChecker_boolLit ha he hc]
      rfl
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_or hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · split at hc
          · simp only [Bool.and_eq_true] at hc
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            exact Check.checkExprAt_boolLit_sort g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
          · simp at hc
        · simp at hc
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        have hs := hc.2.2.1
        simp only [Check.subtype] at hs
        have hle := CheckSubtyping.LeCertificate.checkAs_sound (L := []) (A := .empty) (hh.ty 0) ha (hh.le 0) hs
        exact hle.sort_target (Check.checkExprAt_boolLit_sort g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc.2.1)
          (fun k => by simp)
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 短絡の選言（`E_Or`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と真の文字が検査の型で検査され、選言の値が真の場合は真の文字の
検査から、偽の場合は右の場合の列の guard が真の場合の値から意味を得る。その値が偽であることは、検査の型の sort が真偽値で
あること（`Check.checkExprAt_boolLit_sort`）から出る。 -/
theorem Expr.MathMeaningAtIn.or {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.or l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_or B l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pl, hpl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨orr, hor, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp ho
  have hgs' : ∃ n, g.reflectChildren [.E_Or] n = some gs := by
    cases h2 : g.reflectChildren [.E_Or] 2 with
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gl, gr], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hba, hcl, _, _, hfn, hcr, _⟩ := hcs
      rw [hr] at hfn
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        (.base .boolean) ε orr (by simp [Ty.Support]) hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr)
        (MathMeaning.boolean_value _)
    | [gl, gr, gt], _ =>
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      obtain ⟨hhs, hgl, hgr, hgt, _⟩ := hg
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hcl, _, _, hfn, hcr, hct, _⟩ := hcs
      rw [hr] at hfn
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have htrue := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ gt a ε ha hgt hct
      have hsort := Check.checkExprAt_boolLit_sort gt a ε ha hgt hct
      refine reflectPredCases_truth_meaning (reflectOrCases_callsAll hml.1 hpl (fun h => (hmr h).1) hpr) ?_
      simp only [Pred.interpret]
      cases hpt : pl.interpret ι η
      · have hnt : (reflectNot pl).interpret ι η = true := by rw [reflectNot_interpret, hpt]; rfl
        cases hpr' : pr.interpret ι η
        · obtain ⟨c, hcm, hcg⟩ := (hmr hnt).2.1
          have hm := (hmr hnt).2.2 c hcm hcg
          have hne : c.2.1.bind (Term.interpret ι η) ≠ some (.boolean true) := by
            intro he
            have := (reflectCasesPred?_interpret hpr).mpr ⟨c, hcm, hcg, he⟩
            rw [hpr'] at this
            cases this
          obtain ⟨b, hb⟩ := MathMeaning.subst_boolean hsort hm
          rw [hb] at hm hne
          cases b
          · simpa using hm
          · exact absurd rfl hne
        · simpa using htrue
      · simpa using htrue

end

end Benitoite.Release.Refinement.Surface
