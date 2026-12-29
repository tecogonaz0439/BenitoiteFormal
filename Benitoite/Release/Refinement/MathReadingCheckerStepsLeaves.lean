import Benitoite.Release.Refinement.MathReadingCheckerStepsDefs

/-! # 検査器について抽象した数学の読みの段: 局所の参照・ブロック・否定・定数の段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、局所の参照・ブロック・否定・定数の段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 局所の参照の式（検査器の版）: 局所の環境の対応から、式の言明を得る（`Expr.MathMeaningAtIn.local` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.local {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {i : Nat} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.local i) q rows Δ C Γ Φ R p E path ηΓ := by
  intro _ g a ε o ha hg hc ho _ _
  obtain ⟨⟨t, ht⟩, hm⟩ := ReflectChecker.local_mathValue hK hS hl hr hD hctx hη hΦ g a ε ha hg hc
  exact (Expr.reflectCases?_local_value hη hL hQ hp ht ho).mono fun v hv => hv ▸ hm

/-- 層の規則の事実を満たす検査器では、ブロックの写しの場合の列の意味は、層を外した案内で成り立てば全ての案内で成り立つ
（`Block.reflectCases?_mathMeaning_of_peeled` の検査器の版）。 -/
theorem Block.reflectCases?_mathMeaning_of_peeledK {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path' : List Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hread : Block.ReflectReadsPeeled B b)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff) (o : ReflectSlotOut), g.reflectPeel = g →
      a.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true → b.reflectCases? B E path g = some o →
      o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → (o : ReflectSlotOut) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkBlockAt q rows Δ C Γ Φ R p path' b a ε g = true →
    b.reflectCases? B E path g = some o → o.ObligationsAll Obs → b.reflectCoveredWith q g = true →
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | g, a, ε, o, ha, hg, hc, ho, hObs, hcvr => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε o he ha hg hc ho hObs hcvr
    · have ho' : b.reflectCases? B E path g' = some o := by
        rw [hread, he, ← hread] at ho
        exact ho
      rw [hgeq] at hc hg hcvr
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · rw [hS.layer_mismatch.2.2] at hc
        cases hc
      · rw [hS.layer_mismatch.2.1] at hc
        cases hc
      · obtain ⟨hc', hs⟩ := hK.blockSub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact (Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ hread hnode g' (h.ty 0) (h.eff 0) o
          (hh.ty 0) hg' hc' ho' hObs (by rwa [Block.reflectCoveredWith_sub] at hcvr)).mono htr
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- ブロックの最後の式（検査器の版）: 式の言明から、ブロックの言明を得る（`Block.MathMeaningAtIn.last` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.last {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.last e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_last B e) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.2] at hc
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
      exact ih (Check.child path' 0) ge a ε o ha hg' (hS.last_inv (h := hh) (ge := ge) hc) hx hObs
        (by reflect_cov_child)

/-- 式のブロック（検査器の版）: ブロックの言明から、式の言明を得る（`Expr.MathMeaningAtIn.block` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.block {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {b : Block} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Block.MathMeaningAtInK K Obs cons ι ts η Q B b q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.block b) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_block B b)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, hx⟩ := Option.bind_eq_some_iff.mp ho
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
    | [gb], _ =>
      have hg' : gb.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) gb a ε o ha hg' (hS.blockE_inv (h := hh) (gb := gb) hc) hx hObs
        (by reflect_cov_child)

/-- 否定（検査器の版）: 子の式の言明から、式の言明を得る（`Expr.MathMeaningAtIn.not` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.not {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {x : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.not x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_not B x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨hba, hcx⟩ := hC.not_inv (p := p) (hh := hh) (ge := ge) hc
      have hs : hh.Support q.formation.atoms ∧ ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      have hba := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hba
      subst hba
      have hm := ih (Check.child path' 0) ge (hh.ty 0) ε ox (hs.1.ty 0) hs.2 hcx hox
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      exact reflectNotCases_meaning hm hpx (MathMeaning.boolean_value _)

/-- 戻る式（検査器の版）: 末尾の位置で、子の式の言明から、式の言明を得る（`Expr.MathMeaningAtIn.returnE` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.returnE {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (ih : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .tail E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.returnE t x) q rows Δ C Γ Φ R .tail E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_returnE B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      obtain ⟨r', rfl, hra, hcx⟩ := hC.return_inv hr' hc
      have hra := (CheckCompare.rawTyEq_spec (hR r' rfl) ha).mp hra
      subst hra
      have hg' : ge.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact hg.2.1
      exact ih (Check.child path' 0) ge r' ε o ha hg' hcx hx hObs
        (by rcases hr' with rfl | rfl <;> reflect_cov_child)

/-- 真偽値の文字の式の数学の読みの検査が通れば、真偽値の観測は検査の型の数学の意味を満たす
（`Check.checkExprAt_boolLit_mathValue` の検査器の版）。 -/
theorem ReflectChecker.boolLit_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.LeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.boolean b))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl.boolLit_inv ha he hc]
      exact MathMeaning.boolean_value b
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .const (.boolean b) := by simpa [Expr.valueOf?, Literal.toConst] using hv.symm
        subst hv'
        have ht' : t = .boolean b := by simpa [Val.toTerm?] using ht.symm
        subst ht'
        have ih := ReflectChecker.boolLit_mathValue hK hS hl hr hD hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        simp only [Term.interpret] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.boolLit_mathValue hK hS hl hr hD hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

private theorem guideSupport_single_ctlK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

theorem guideSupport_single_ctlPK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.2.1

theorem guideSupport_hints_ctlK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.1

theorem guideSupport_pair_bindK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g1 g2 : Check.Guide}
    (hs : (Check.Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- 定数の式（`E_Const`）: 局所を全て隠した文脈と事実の無い前提で検査した本体の言明から、式の言明を得る。検査の型は注釈の
型であり、写しの場合の列は本体の列である（`Expr.MathMeaningAtIn.constE` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.constE {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hC : K.ControlSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {body : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihb : ∀ path₀ : List Nat, Expr.MathMeaningAtInK K Obs cons ι ts η Q B body (q.forConstant path₀) rows [] C
      (Γ.map fun _ => none) [] R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.constE t body) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_constE B t body)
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
      rw [hS.unknown.1] at hc
      cases hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_singleton] at hr'
      subst hr'
      match gs, hl with
      | [gb], _ =>
        obtain ⟨hta, hcb⟩ := hC.const_inv (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc
        have hta := (CheckCompare.rawTyEq_spec ht ha).mp hta
        subst hta
        exact ihb path' (Check.child path' 0) gb t Eff.empty o ht (guideSupport_single_ctlPK hg) hcb hob hObs
          (by rw [Expr.reflectCoveredWith_forConstant]; reflect_cov_child)
  · cases ho

/-- 束縛（`B_Bind`）: 束縛する式の言明と、束縛する値の場合ごとの続きの言明から、ブロックの言明を得る。続きは、型を足した
文脈・値の項を自己に置いた局所の環境・積んだ局所の列・場合の guard を足した経路で読む。続きの意味は、自己を置いた環境の
持ち上げた型の意味であり、`MathMeaning.unshift_withSelf` でもとの環境の型の意味へ戻す（`Block.MathMeaningAtIn.bind` の検査器の版）。 -/
theorem Block.MathMeaningAtInK.bind {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hBk : K.BlockSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
    {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (te : Option Term) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (∀ x ∈ Φ.map Pred.lift, x.interpret ι (ηΓ.withSelf (te.bind (Term.interpret ι η))) = true) →
      (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (E.push te t).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtInK K Obs cons ι ts η Q B rest q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push te t) path₁ (ηΓ.withSelf (te.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtInK K Obs cons ι ts η Q B (.bind k t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Block.reflectReadsPeeled_bind B k t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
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
      obtain ⟨hce, hcr⟩ := hBk.bind_inv (n := k) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, hge, hgr⟩ := guideSupport_pair_bindK hg
      have hme := ihe (Check.child path' 0) ge t ε oe ht hge hce hoe (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectGuardedMapM_meaning
        (F := fun c => rest.reflectCases? B (E.push c.2.1 t) (reflectPathWith path c.1) gr) hrs hme.2.1 ?_
      intro c hcm
      refine ⟨(hme.1 c hcm).1, fun o' ho' hcg => ?_⟩
      have hmv := hme.2.2 c hcm hcg
      have hm := ihr c.2.1 (reflectPathWith path c.1) (hη.extend hmv)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [Pred.interpret_lift_withSelf]
          exact hΦ y hy)
        (hL.push c.2.1 t) (hQ.push (fun hg t' ht' => (hme.1 c hcm).2 hg t' ht'))
        (reflectPathWith_of_interpret hp hcg) (Check.child path' 1) gr (a.shiftV 1 0) (ε.shiftV 1 0) o'
        ((Ty.support_shiftV_iff _ _ _ _).mpr ha) hgr hcr ho'
        (hObs.of_sub fun _ hm => List.mem_append_right _ (reflectGuardedMapM_obligations_of_mem hrs hcm ho' hm)) (by reflect_cov_child)
      exact hm.mono fun v hv => MathMeaning.unshift_withSelf_subst hη.1 hv

end Benitoite.Release.Refinement.Surface
