import Benitoite.Release.Refinement.MathReadingExprControlCond

/-! # 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）: 戻る式、連言、束縛と文

末尾の戻る式、真偽値の文字の値、短絡の連言、局所の積み、束縛・値を捨てる文・空のブロック・束縛や値を捨てて終わるブロックの腕を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 戻る式（`E_ReturnTail`）: 末尾の位置で、子の式の言明（戻りの型 `R` の下）から、式の言明を得る。検査の型は戻りの型である。
末尾でない位置の戻る式は、写しの許す形（`Expr.reflectOk`）の外である。 -/
theorem Expr.MathMeaningAtIn.returnE {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} (hr : q.reading = .math)
    (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hR : ∀ r, R = some r → r.Support (· ∈ q.formation.atoms))
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B x q rows Δ C Γ Φ R .tail E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.returnE t x) q rows Δ C Γ Φ R .tail E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_returnE B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨gs, hgs, hx⟩ := Expr.reflectCases?_returnE ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    match gs, hl with
    | [ge], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      obtain ⟨r', rfl, hra, hcx⟩ := Check.reflectChecker_return hr' hc
      have hra := (CheckCompare.rawTyEq_spec (hR r' rfl) ha).mp hra
      subst hra
      exact ih (Check.child path' 0) ge r' ε o ha (guideSupport_single_ctl hg).2 hcx hx hObs
        (by rcases hr' with rfl | rfl <;> reflect_cov_child)

/-- 真偽値の文字の式の数学の読みの検査が通れば、真偽値の観測は検査の型の数学の意味を満たす。層を外した案内では検査の型は
真偽値の型であり、篩の導入の層（`E_Refine`）は、自己を文字の項に開いた篩の証明を数学の読みの事実から得る。 -/
theorem Check.checkExprAt_boolLit_mathValue {cons : ConName → Option ConDecl} {b : Bool} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms →
    Check.checkExprAt q rows Δ C Γ Φ R p path' (.literal (.boolean b)) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.boolean b))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [Check.reflectChecker_boolLit ha he hc]
      exact MathMeaning.boolean_value b
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_single_ctl hg
      rcases hr' with rfl | rfl | rfl
      · rw [Check.checkExprAt.eq_def] at hc
        simp only [Bool.and_eq_true, Check.allChecks] at hc
        obtain ⟨_, hc⟩ := hc
        split at hc
        · rename_i v hv
          split at hc
          · rename_i t s ht hs
            simp only [Bool.and_eq_true] at hc
            have hv' : v = .const (.boolean b) := by simpa [Expr.valueOf?, Literal.toConst] using hv.symm
            subst hv'
            have ht' : t = .boolean b := by simpa [Val.toTerm?] using ht.symm
            subst ht'
            have heq := (CheckCompare.rawTyEq_spec
              (show (Ty.refined (h.ty 0) (h.pred 0)).Support (· ∈ q.formation.atoms) from hh.ty 0) ha).mp hc.1
            subst heq
            have ih := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc.2.1
            have hpf := hc.2.2.2.1
            rw [hr] at hpf
            have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
            rw [Pred.interpret_open] at hgoal
            simp only [Term.interpret] at hgoal
            exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
          · simp at hc
        · simp at hc
      · obtain ⟨hc', htr⟩ := Check.checkExprAt_sub_math hr hD ha hh hc hη hΦ
        exact htr _ (Check.checkExprAt_boolLit_mathValue hr hD hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [Check.checkExprAt.eq_def] at hc
        simp at hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 述語の真偽の値の場合の列（`reflectPredCases .truth P`）の意味: 読む位置の呼出しの条件を満たし、述語の真偽の値が `M` を
満たせば、場合の列は意味を満たす。 -/
theorem reflectPredCases_truth_meaning {Q : CallCond} {M : Option Observation → Prop} {P : Pred}
    (hc : ReflectCasesCallsAll ι η Q (reflectPredCases .truth P)) (hM : M (some (.boolean (P.interpret ι η)))) :
    ReflectCasesMeaning ι η Q M (reflectPredCases .truth P) := by
  have h := reflectPredCases_meaning (ι := ι) (η := η) (M := M) (g := .truth) (P := P) (fun _ => hM)
  exact ⟨hc, h.1 (by simp [Pred.interpret, Pred.atomValue]), h.2⟩

/-- 短絡の連言（`E_And`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と偽の文字が検査の型で検査され、連言の値が偽の場合は偽の文字の
検査（`Check.checkExprAt_boolLit_mathValue`）から、真の場合は右の場合の列の真の場合から意味を得る。 -/
theorem Expr.MathMeaningAtIn.and {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hpa : ∀ x ∈ path, x.interpret ι η = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (Φ' : List Pred) (path₁ : List Pred), (∀ x ∈ Φ', x.interpret ι ηΓ = true) →
      (∀ x ∈ path₁, x.interpret ι η = true) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B r q rows Δ C Γ Φ' R p E path₁ ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.and l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_and B l r)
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
      obtain ⟨_, hba, hcl, _, _, hfy, hcr, _⟩ := hcs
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
      have hcs := hc
      rw [Check.checkExprAt.eq_def] at hcs
      simp only [Bool.and_eq_true, Check.allChecks] at hcs
      obtain ⟨_, hcl, _, _, hfy, hcr, hcf, _⟩ := hcs
      rw [hr] at hfy
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hpt => ihr _ _ (cond_true_facts hml hpl hη hΦ hfy hpt)
        (reflectPathWith_of_interpret hpa hpt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hfalse := Check.checkExprAt_boolLit_mathValue hr hD hη hΦ gf a ε ha hgf hcf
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

end

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 局所の列に値を積む: 型を足した文脈と、値の項を自己に置いた局所の環境の間で、局所の列の対応は保たれる。 -/
theorem ReflectTermEnv.MathLocals.push {Γ : Ctx} {E : ReflectTermEnv} {ηΓ : ObservationEnvModel}
    (hL : E.MathLocals ι η ηΓ Γ) (te : Option Term) (t : Ty) :
    (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) := by
  intro i a ha
  cases i with
  | zero =>
    simp only [Ctx.extend, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨(te, t), rfl, (Ty.reflectSlot_shiftV t 1 0).symm, rfl⟩
  | succ i =>
    simp only [Ctx.extend, List.getElem?_cons_succ, List.getElem?_map] at ha
    cases hg : Γ[i]? with
    | none => simp [hg] at ha
    | some x =>
      cases x with
      | none => simp [hg] at ha
      | some a' =>
        simp only [hg, Option.map_some, Option.some.injEq] at ha
        subst ha
        obtain ⟨y, hy, hs, hv⟩ := hL i a' hg
        exact ⟨y, by simpa [ReflectTermEnv.push] using hy, by rw [Ty.reflectSlot_shiftV]; exact hs, hv⟩

theorem guideSupport_single_ctl' {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.2.1

private theorem guideSupport_hints_ctl {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact hs.1

private theorem guideSupport_pair_bind {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g1 g2 : Check.Guide}
    (hs : (Check.Guide.node r h [g1, g2]).Support s) : h.Support s ∧ g1.Support s ∧ g2.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- 束縛（`B_Bind`）: 束縛する式の言明と、束縛する値の場合ごとの続きの言明から、ブロックの言明を得る。続きは、型を足した
文脈・値の項を自己に置いた局所の環境・積んだ局所の列・場合の guard を足した経路で読む。続きの意味は、自己を置いた環境の
持ち上げた型の意味であり、`MathMeaning.unshift_withSelf` でもとの環境の型の意味へ戻す。 -/
theorem Block.MathMeaningAtIn.bind {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : ∀ (te : Option Term) (path₁ : List Pred),
      ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (∀ x ∈ Φ.map Pred.lift, x.interpret ι (ηΓ.withSelf (te.bind (Term.interpret ι η))) = true) →
      (E.push te t).MathLocals ι η (ηΓ.withSelf (te.bind (Term.interpret ι η))) (Γ.extend t) →
      (E.push te t).LocalsCallsAll ι η Q path₁ → (∀ x ∈ path₁, x.interpret ι η = true) →
      Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift)
        (R.map (Ty.shiftV 1 0)) p (E.push te t) path₁ (ηΓ.withSelf (te.bind (Term.interpret ι η)))) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.bind k t e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_bind B k t e rest) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨hce, hcr⟩ := Check.reflectChecker_bind (n := k) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, hge, hgr⟩ := guideSupport_pair_bind hg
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

/-- 値を捨てる文（`B_Discard`）: 捨てる式が写せ、続きの言明があれば、ブロックの言明を得る（場合の列は続きの列）。 -/
theorem Block.MathMeaningAtIn.discard {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {rest : Block} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihr : Block.MathMeaningAtIn Obs cons ι ts η Q B rest q rows Δ C Γ Φ R p E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.discard e rest) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_discard B e rest) ?_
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
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge, gr], _ =>
      obtain ⟨_, hcr⟩ := Check.reflectChecker_discard (e := e) (hh := hh) (ge := ge) (gr := gr) hc
      obtain ⟨_, _, hgr⟩ := guideSupport_pair_bind hg
      exact ihr (Check.child path' 1) gr a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)

/-- unit の観測は、篩の無い unit の型の数学の意味を満たす。 -/
theorem MathMeaning.unit_value {cons : ConName → Option ConDecl} {ηΓ : ObservationEnvModel} :
    MathMeaning cons ι ηΓ ((Ty.base .unit).subst ts []) (some .unitValue) :=
  MathMeaning.subst_of_base (.mk (.sorted (s := .unit) (by simp [Ty.norm, Ty.core, Ty.sort?]) (by decide) (by decide) rfl)
    (by simp [Ty.predicates_norm, Ty.refinementPredicates]))

/-- 場合の値を unit に替えた列の意味: もとの列が読む位置の呼出しの条件を満たし guard が真の場合があれば、値を unit に
替えた列は unit の型の数学の意味を満たす（束縛・捨てる文で終わるブロック）。 -/
theorem reflectUnitCases_meaning {cons : ConName → Option ConDecl} {Q : CallCond} {M : Option Observation → Prop}
    {cs : List ReflectSlotCase} {ηΓ : ObservationEnvModel} (h : ReflectCasesMeaning ι η Q M cs) :
    ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ ((Ty.base .unit).subst ts []))
      (cs.map fun ((g, _, _) : ReflectSlotCase) => ((g, some .unitValue, .sort .unit) : ReflectSlotCase)) := by
  refine ⟨fun c hc => ?_, ?_, fun c hc hg => ?_⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    refine ⟨(h.1 c0 hc0).1, fun _ t ht => ?_⟩
    simp only [Option.some.injEq] at ht
    subst ht
    simp [Term.CallsAll]
  · obtain ⟨c0, hc0, hg⟩ := h.2.1
    exact ⟨_, List.mem_map_of_mem hc0, hg⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 空のブロック（`B_Empty`）: 検査の型は unit であり、場合の列は unit の値の一つの場合である。 -/
theorem Block.MathMeaningAtIn.empty {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B .empty q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_empty B) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [], _ =>
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp
        (Check.reflectChecker_empty (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (p := p) (path := path') (hh := hh) hc)
      subst hua
      refine ⟨fun c hc => ?_, ⟨_, List.mem_singleton_self _, rfl⟩, fun c hc _ => ?_⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨trivial, fun _ t ht => by simp only [Option.some.injEq] at ht; subst ht; simp [Term.CallsAll]⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        simpa [Term.interpret] using (MathMeaning.unit_value (cons := cons) (ι := ι) (ts := ts) (ηΓ := ηΓ))

/-- 束縛で終わるブロック（`B_LastBind`）: 束縛する式の言明から、ブロックの言明を得る（検査の型は unit）。 -/
theorem Block.MathMeaningAtIn.lastBind {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {k : BindKind} {t : Ty} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ht : t.Support (· ∈ q.formation.atoms))
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastBind k t e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastBind B k t e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := Check.reflectChecker_lastBind (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (n := k) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge t ε oe ht (guideSupport_single_ctl' hg) hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

/-- 値を捨てて終わるブロック（`B_LastDiscard`）: 捨てる式の言明から、ブロックの言明を得る（検査の型は unit）。 -/
theorem Block.MathMeaningAtIn.lastDiscard {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihe : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Block.MathMeaningAtIn Obs cons ι ts η Q B (.lastDiscard e) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Block.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Block.reflectReadsPeeled_lastDiscard B e) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Block.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨oe, hoe, rfl⟩ := Option.map_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkBlockAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    match gs, hl with
    | [ge], _ =>
      obtain ⟨hua, hce⟩ := Check.reflectChecker_lastDiscard (Δ := Δ) (C := C) (Γ := Γ) (Φ := Φ) (R := R) (e := e) (p := p) (hh := hh) (ge := ge) hc
      have hua := (CheckCompare.rawTyEq_spec (by simp [Ty.Support]) ha).mp hua
      subst hua
      have hs := guideSupport_single_ctl' hg
      exact reflectUnitCases_meaning (ihe (Check.child path' 0) ge (hh.ty 0) ε oe ((guideSupport_hints_ctl hg).ty 0) hs hce hoe
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child))

end
end Benitoite.Release.Refinement.Surface
