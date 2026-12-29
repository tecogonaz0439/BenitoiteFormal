import Benitoite.Release.Refinement.MathReadingExprMeaning

/-! # 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）: 条件の事実、ブロックの言明、層、条件分岐と否定

条件の写しから事実の導出の目標が成り立つこと、ブロックの言明 `Surface.Block.MathMeaningAtIn`、包摂の層、最後の式・式のブロック・条件分岐・否定の腕を置く。 -/

namespace Benitoite.Release.Refinement

section
variable {ι : SymbolModel} {Obs : MetricObligation → Prop}

/-- 一つ持ち上げた述語（`shiftV 1 0`）は、自己を置いた環境で、もとの述語をもとの環境で読む値になる。 -/
theorem Pred.interpret_shiftV_one_withSelf (p : Pred) (η : ObservationEnvModel) (o : Option Observation) :
    (p.shiftV 1 0).interpret ι (η.withSelf o) = p.interpret ι η := by
  unfold Pred.shiftV
  rw [Pred.interpret_rename_model]
  congr 1

/-- 真の条件（`boolCond (.var 0) true`）は、真の観測を自己に置いた環境で真である。 -/
theorem boolCond_true_withSelf (η : ObservationEnvModel) :
    (boolCond (.var 0) true).interpret ι (η.withSelf (some (.boolean true))) = true := by
  simp [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort, Observation.compare, Comparison.fromEqLt]

/-- 偽の条件（`boolCond (.var 0) false`）は、真の観測でない観測を自己に置いた環境で真である（真偽値でない観測は既定値の
偽に読む）。 -/
theorem boolCond_false_withSelf (η : ObservationEnvModel) {o : Option Observation} (ho : o ≠ some (.boolean true)) :
    (boolCond (.var 0) false).interpret ι (η.withSelf o) = true := by
  cases o with
  | none => simp [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret, ObservationEnvModel.withSelf,
      Observation.sort, Observation.compare, Comparison.fromEqLt, Observation.default]
  | some v =>
    cases v <;> simp_all [boolCond, Pred.interpret, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.sort, Observation.compare, Comparison.fromEqLt, Observation.default]

end

/-- 一つずらした型に閉じた型引数を代入した型の、自己を置いた環境での意味は、もとの環境の代入した型の意味である。 -/
theorem MathMeaning.unshift_withSelf_subst {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {a : Ty} {o o' : Option Observation}
    (h : MathMeaning cons ι (η.withSelf o') ((a.shiftV 1 0).subst ts []) o) : MathMeaning cons ι η (a.subst ts []) o := by
  rw [Ty.subst_shiftV_one_closed hts] at h
  exact MathMeaning.unshift_withSelf _ h

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 数学の読みの前提で検査した事実の列の導出は、前提が成り立つ環境で、全ての目標を真にする。 -/
theorem Check.factsEntailedAt_math_holds {Γ' Γ : Ctx} {limit : Nat} {X goals : List Pred}
    {cs : List CheckSubtyping.LogicCertificate} (h : Check.factsEntailedAt Γ' limit (Γ.factsWith .math ++ X) goals cs = true)
    {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hX : ∀ x ∈ X, x.interpret ι ηΓ = true) : ∀ x ∈ goals, x.interpret ι ηΓ = true := by
  intro x hx
  unfold Check.factsEntailedAt at h
  exact (Check.factsEntailed_sound (S := Γ.sortTable) h x hx).sound_scopeAt (cons := fun _ => none)
    LogicDefs.wellFounded_nil ι trivial ηΓ hη.wellSorted (ScopeHoldsAt.empty _ [] ι ηΓ) fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hη.facts q hq
      · exact hX q hq

/-- 真の条件の下で検査した事実: 条件の写しの場合の列が条件の型の数学の意味を満たし、条件の述語 `p` が真なら、真の条件を
前提に検査した事実の導出の目標は、局所の環境で成り立つ。 -/
theorem cond_true_facts {cons : ConName → Option ConDecl} {Q : CallCond} {cc : List ReflectSlotCase} {p : Pred}
    {Γ : Ctx} {Φ : List Pred} {t : Ty} {ηΓ : ObservationEnvModel}
    (hc : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (t.subst ts [])) cc) (hp : reflectCasesPred? cc = some p)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {limit : Nat} {fy : List Pred} {cy : List CheckSubtyping.LogicCertificate}
    (hfy : Check.factsEntailedAt (Γ.extend t) limit
      ((Γ.extend t).factsWith .math ++ boolCond (.var 0) true :: Φ.map Pred.lift) (fy.map (Pred.shiftV 1 0)) cy = true)
    (hpt : p.interpret ι η = true) : ∀ x ∈ fy, x.interpret ι ηΓ = true := by
  obtain ⟨c, hcm, hcg, hcv⟩ := (reflectCasesPred?_interpret hp).mp hpt
  have hm := hc.2.2 c hcm hcg
  rw [hcv] at hm
  intro x hx
  have h := Check.factsEntailedAt_math_holds hfy (hη.extend hm) (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact boolCond_true_withSelf ηΓ
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [Pred.interpret_lift_withSelf]
      exact hΦ z hz) _ (List.mem_map_of_mem hx)
  rwa [Pred.interpret_shiftV_one_withSelf] at h

/-- 偽の条件の下で検査した事実: 条件の写しの場合の列が条件の型の数学の意味を満たし、条件の述語 `p` の否定が真なら、偽の
条件を前提に検査した事実の導出の目標は、局所の環境で成り立つ。 -/
theorem cond_false_facts {cons : ConName → Option ConDecl} {Q : CallCond} {cc : List ReflectSlotCase} {p : Pred}
    {Γ : Ctx} {Φ : List Pred} {t : Ty} {ηΓ : ObservationEnvModel}
    (hc : ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (t.subst ts [])) cc) (hp : reflectCasesPred? cc = some p)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {limit : Nat} {fn : List Pred} {cn : List CheckSubtyping.LogicCertificate}
    (hfn : Check.factsEntailedAt (Γ.extend t) limit
      ((Γ.extend t).factsWith .math ++ boolCond (.var 0) false :: Φ.map Pred.lift) (fn.map (Pred.shiftV 1 0)) cn = true)
    (hnt : (reflectNot p).interpret ι η = true) : ∀ x ∈ fn, x.interpret ι ηΓ = true := by
  have hpf : p.interpret ι η = false := by
    rw [reflectNot_interpret] at hnt
    simpa using hnt
  obtain ⟨c, hcm, hcg⟩ := hc.2.1
  have hm := hc.2.2 c hcm hcg
  have hne : c.2.1.bind (Term.interpret ι η) ≠ some (.boolean true) := by
    intro he
    have := (reflectCasesPred?_interpret hp).mpr ⟨c, hcm, hcg, he⟩
    rw [hpf] at this
    cases this
  intro x hx
  have h := Check.factsEntailedAt_math_holds hfn (hη.extend hm) (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact boolCond_false_withSelf ηΓ hne
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [Pred.interpret_lift_withSelf]
      exact hΦ z hz) _ (List.mem_map_of_mem hx)
  rwa [Pred.interpret_shiftV_one_withSelf] at h

/-- ブロックの写しの場合の列の意味の、一つの入力・文脈・環境・経路についての言明（式の `Expr.MathMeaningAtIn` のブロックの版）。 -/
def Block.MathMeaningAtIn (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty)
    (η : ObservationEnvModel) (Q : CallCond)
    (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  ∀ (path' : List Nat) (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases

/-- 義務に条件を置かないブロックの言明（`Block.MathMeaningAtIn` の `Obs` が常に真の場合）。 -/
abbrev Block.MathMeaningAt (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty) (η : ObservationEnvModel)
    (Q : CallCond) (B : ReflectBodyEnv) (b : Block) (q : Check.Input) (rows : List Bool) (Δ : BuilderCtx) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (R : Option Ty) (p : Position) (E : ReflectTermEnv) (path : List Pred)
    (ηΓ : ObservationEnvModel) : Prop :=
  Block.MathMeaningAtIn (fun _ => True) cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ

theorem guideSupport_single_ctl {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 包摂の層（`B_Sub`）のブロックの数学の読みの検査の成功: 子は案内の型で検査され、意味は検査の型へ移る。 -/
theorem Check.checkBlockAt_sub_math {cons : ConName → Option ConDecl} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}
    {b : Block} {a : Ty} {ε : Eff} {h : Check.Hints} {g' : Check.Guide} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) (ha : a.Support (· ∈ q.formation.atoms)) (hh : h.Support q.formation.atoms)
    (hc : Check.checkBlockAt q rows Δ C Γ Φ R p path b a ε (.node .B_Sub h [g']) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkBlockAt q rows Δ C Γ Φ R p path b (h.ty 0) (h.eff 0) g' = true ∧
      ∀ o, MathMeaning cons ι ηΓ ((h.ty 0).subst ts []) o → MathMeaning cons ι ηΓ (a.subst ts []) o := by
  rw [Check.checkBlockAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true] at hc
  refine ⟨hc.1, ?_⟩
  have hs := hc.2.1
  simp only [Check.subtype, hr] at hs
  exact LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ

/-- ブロックの写しの場合の列の意味は、層を外した案内で成り立てば全ての案内で成り立つ（ブロックの案内の層は `B_Sub` だけが
通る）。 -/
theorem Block.reflectCases?_mathMeaning_of_peeled {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Block.ReflectReadsPeeled B b)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true → b.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → Check.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : b.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      obtain ⟨hh, hg'⟩ := guideSupport_single_ctl hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkBlockAt.eq_def] at hc
        simp at hc
      · rw [Check.checkBlockAt.eq_def] at hc
        simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkBlockAt_sub_math hr hD ha hh hc hη hΦ
        exact (Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ hread hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Block.reflectCoveredWith_sub] at hcvr)).mono htr
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- ブロックの最後の式（`B_Last`）: 式の言明から、ブロックの言明を得る。 -/
theorem Block.MathMeaningAtIn.last {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.last e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_last B e) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      exact ih (Check.child path' 0) ge a ε o ha (guideSupport_single_ctl hg).2
        (Check.reflectChecker_last (h := hh) (ge := ge) hc) hx hObs (by reflect_cov_child)

/-- 式のブロック（`E_Block`）: ブロックの言明から、式の言明を得る。 -/
theorem Expr.MathMeaningAtIn.block {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Block.MathMeaningAtIn Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.block b) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_block B b)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gb], _ =>
      exact ih (Check.child path' 0) gb a ε o ha (guideSupport_single_ctl hg).2
        (Check.reflectChecker_blockE (h := hh) (gb := gb) hc) hx hObs (by reflect_cov_child)

/-- 条件分岐（`E_If`）: 条件の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での二つの枝のブロックの言明から、式の言明を得る。
枝の事実は、条件の写しの意味と、検査器が真の条件（偽の条件）の下で検査した事実の導出から得る（`cond_true_facts`・`cond_false_facts`）。 -/
theorem Expr.MathMeaningAtIn.ite {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {c : Expr} {yes no : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihc : Expr.MathMeaningAtIn Obs cons ι ts η Q B c q rows Δ C Γ Φ R .other E path ηΓ)
    (ihy : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B yes q rows Δ C Γ Φ' R p E path₁ ηΓ)
    (ihn : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B no q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.ite c yes no) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_ite B c yes no)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [gc, gy, gn], _ =>
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      have hfy := hcs.2.2.2.2.1
      have hfn := hcs.2.2.2.2.2.1
      rw [hr] at hfy hfn
      obtain ⟨hcc, hyc, hnc⟩ := Check.reflectChecker_ite (hh := hh) (gc := gc) (gy := gy) (gn := gn) hc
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

/-- 真偽値の観測は、篩の無い真偽値の型の数学の意味を満たす。 -/
theorem MathMeaning.boolean_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} (b : Bool) :
    MathMeaning cons ι ηΓ ((Ty.base .boolean).subst ts []) (some (.boolean b)) :=
  MathMeaning.subst_of_base (.mk (.sorted (s := .boolean) (by simp [Ty.norm, Ty.core, Ty.sort?]) (by decide) (by decide) rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates]))

/-- 否定（`E_Not`）: 子の式の言明から、式の言明を得る。検査の型は真偽値であり、否定の値は真偽値の観測である。 -/
theorem Expr.MathMeaningAtIn.not {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.not x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_not B x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hba, hcx⟩ := Check.reflectChecker_not (p := p) (hh := hh) (ge := ge) hc
      have hs := guideSupport_single_ctl hg
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hm := ih (Check.child path' 0) ge (hh.ty 0) ε ox (hs.1.ty 0) hs.2 hcx hox (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectNotCases_meaning hm hpx (MathMeaning.boolean_value _)

end
end Benitoite.Release.Refinement.Surface
