import Benitoite.Release.Refinement.MathReadingCheckerStepsSeq

/-! # 検査器について抽象した数学の読みの段: 論理和とリテラルの段（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、論理和とリテラルの段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 短絡の選言（`E_Or`）: 左の式の言明と、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での右の式の言明から、式の言明を得る。案内の子が
二つの形では検査の型は真偽値である。三つの形では、右の式と真の文字が検査の型で検査され、選言の値が真の場合は真の文字の
検査から、偽の場合は右の場合の列の guard が真の場合の値から意味を得る。その値が偽であることは、検査の型の sort が真偽値で
あること（`Check.checkExprAt_boolLit_sort`）から出る（`Expr.MathMeaningAtIn.or` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.or {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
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
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.or l r) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_or B l r)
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
      obtain ⟨hba, hcl, hfn, hcr⟩ := hM.or2 (hh := hh) (gl := gl) (gr := gr) hc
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
      obtain ⟨hcl, hfn, hcr, hct⟩ := hM.or3 (hh := hh) (gl := gl) (gr := gr) (gt := gt) hc
      rw [hr] at hfn
      have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
        (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := fun hnt => ihr _ _ (cond_false_facts hml hpl hη hΦ hfn hnt)
        (reflectPathWith_of_interpret hpa hnt) (Check.child path' 1) gr
        a ε orr ha hgr hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have htrue := ReflectChecker.boolLit_mathValue hK hS hl0 hr hD hη hΦ gt a ε ha hgt hct
      have hsort := ReflectChecker.boolLit_sort hK hS hl0 gt a ε ha hgt hct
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

/-- 定数の葉の数学の読みの事実: 層を外した案内で定数の葉を検査に通せば、検査の型は葉の型である。 -/
def ReflectChecker.MathLeafSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    e.reflectLeaf = true → g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → a = Expr.reflectLeafTy e

/-- 閉じた経路の検査器は、定数の葉の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathLeafSpec : Check.reflectChecker.MathLeafSpec :=
  fun hleaf hp ha hc => Check.checkExprAt_leaf_peeled_ty hleaf hp ha hc

set_option hygiene false in
local macro "leaf_ty_open_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only [Bool.and_eq_true, Check.resultEq] at hc'
            first
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.1).symm
              | exact ((CheckCompare.rawTyEq_spec (by first | exact Literal.toConst_type_support _ _ | simp [Ty.Support]) ha).mp hc'.2.1).symm
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')))

private theorem CheckOpen.checkExprAt_literal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {l : Literal} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.literal l) a ε g = true) : a = Expr.reflectLeafTy (.literal l) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInt_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInt n) a ε g = true) : a = Expr.reflectLeafTy (.negInt n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negFloat_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negDecimal_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n m : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negDecimal n m) a ε g = true) : a = Expr.reflectLeafTy (.negDecimal n m) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger8_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger8 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger8 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger16_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger16 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger16 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negInteger32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negInteger32 n) a ε g = true) : a = Expr.reflectLeafTy (.negInteger32 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_negFloat32_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {n : _} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.negFloat32 n) a ε g = true) : a = Expr.reflectLeafTy (.negFloat32 n) := by
  leaf_ty_open_tac

private theorem CheckOpen.checkExprAt_unit_peeled_ty {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat}  {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.unit) a ε g = true) : a = Expr.reflectLeafTy (.unit) := by
  leaf_ty_open_tac

/-- 開いた経路の検査器は、定数の葉の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathLeafSpec : CheckOpen.reflectChecker.MathLeafSpec := by
  intro q rows Δ C Γ Φ R p path e a ε g hleaf hp ha hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true at hc
  cases e <;> (try (simp [Expr.reflectLeaf] at hleaf; done))
  · exact CheckOpen.checkExprAt_literal_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInt_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negFloat_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negDecimal_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger8_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger16_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negInteger32_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_negFloat32_peeled_ty hp ha hc
  · exact CheckOpen.checkExprAt_unit_peeled_ty hp ha hc

/-- 定数の葉の式の検査が通れば、葉の値の項の解釈は検査の型の数学の意味を満たす（`Check.checkExprAt_leaf_mathValue` の
検査器の版）。 -/
theorem ReflectChecker.leaf_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.MathLeafSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hleaf : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    {t : Term} (ht : e.valueOf?.bind Val.toTerm? = some t) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (t.interpret ι ηΓ)
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · rw [hl hleaf he ha hc]
      rw [Expr.reflectLeafTy_subst]
      exact Expr.leaf_mathValue hleaf ht
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t', hv, ht', rfl, hc', hpf⟩ := hK.refine ha hh hc
        have htt : t' = t := by
          have h2 : e.valueOf?.bind Val.toTerm? = some t' := by simp [hv, ht']
          rw [ht] at h2
          exact (Option.some.inj h2).symm
        subst htt
        have ih := ReflectChecker.leaf_mathValue hK hS hl hleaf hr hD hη hΦ ht g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.leaf_mathValue hK hS hl hleaf hr hD hη hΦ ht g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 定数の葉の式（文字・負の数の文字・`()`）: 検査が通り写しが作れれば、場合の列は検査の型の数学の意味を満たす（`Expr.MathMeaningAtIn.leaf` の検査器の版）。 -/
theorem Expr.MathMeaningAtInK.leaf {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hl : K.MathLeafSpec) {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty}
    {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {e : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (he : e.reflectLeaf = true) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R p E path ηΓ := by
  intro path' g a ε o ha hg hc ho _ _
  rw [Expr.reflectCases?_leaf he] at ho
  have hcalls := reflectTermOut?_leaf_callsAll (ι := ι) (η := η) (Q := Q) he ho
  unfold reflectTermOut? at ho
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨t, hx1, ht, hb, henv⟩ := Expr.reflectValue?_leaf_term he hx
  have hm := ReflectChecker.leaf_mathValue hK hS hl he hr hD hη hΦ ht g a ε ha hg hc
  have hbool : (x.2 == ErasedTy.sort .boolean) = true → ∀ u, x.1 = some u →
      ∃ b, u.interpret ι η = some (.boolean b) := by
    intro hb' u hu
    rw [hx1] at hu
    cases hu
    obtain ⟨b, rfl⟩ := hb (by simpa using hb')
    exact ⟨b, rfl⟩
  have h := reflectTermCases_meaning (ι := ι) (η := η) (M := MathMeaning cons ι ηΓ (a.subst ts [])) (g := .truth) (x := x)
    (fun _ => ⟨by rw [hx1, Option.bind_some, henv ι η ηΓ]; exact hm, hbool⟩)
  exact ⟨hcalls, h.1 rfl, h.2⟩

/-- 引数の無い構成子の数学の読みの事実: 層を外した案内で引数の無い構成子を検査に通せば、構成子は宣言の表にあり、検査の型は
その data の型で、欄は無い。 -/
def ReflectChecker.MathNullConSpec (K : ReflectChecker) : Prop :=
  ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) → Ty.SupportList (· ∈ q.formation.atoms) us →
    K.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true →
    ∃ cd, q.D.cons c = some cd ∧ a = .data cd.data us ∧ us.length = cd.ntys ∧ cd.args = []

/-- 閉じた経路の検査器は、引数の無い構成子の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathNullConSpec : Check.reflectChecker.MathNullConSpec :=
  fun hp ha hus hc => Check.checkExprAt_nullCon_peeled_data hp ha hus hc

/-- 開いた経路の検査器は、引数の無い構成子の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathNullConSpec : CheckOpen.reflectChecker.MathNullConSpec := by
  intro q rows Δ C Γ Φ R p path c us a ε g hp ha hus hc
  change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.nullCon c us) a ε g = true at hc
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc'⟩ := hc
    cases r
    all_goals first | (simp at hc'; done) | (simp [dictValueSig] at hc'; done) | skip
    all_goals first
      | (match cs with
          | [] =>
            simp only at hc'
            split at hc'
            · rename_i cd hcd
              simp only [Check.allChecks, Bool.and_eq_true, Check.resultEq, decide_eq_true_eq] at hc'
              exact ⟨cd, hcd, ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using hus) ha).mp hc'.1.1).symm,
                hc'.2.1.1, hc'.2.1.2⟩
            · simp at hc'
          | _ :: _ => simp at hc')
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc'
          | _ :: _ :: _ => simp at hc')

/-- 引数の無い構成子の式の検査が通れば、引数の無い構成子の値は、型引数を代入した検査の型の数学の意味を満たす
（`Check.checkExprAt_nullCon_mathValue` の検査器の版）。 -/
theorem ReflectChecker.nullCon_mathValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hN : K.MathNullConSpec) {ι : SymbolModel} {ts : List Ty}
    {cons : ConName → Option ConDecl} {c : ConName} {us : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hcons : cons = q.D.core.cons) (hus : Ty.SupportList (· ∈ q.formation.atoms) us)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' (.nullCon c us) a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.dataValue c []))
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · obtain ⟨cd, hcd, rfl, hn, hargs⟩ := hN he ha hus hc
      rw [Ty.subst_data_map]
      have := MathMeaning.dataValue_interpret (cons := cons) (ι := ι) (η := ηΓ) (ts := us.map (·.subst ts [])) (xs := [])
        ι ηΓ (by rw [hcons]; exact hcd) rfl (by rw [List.length_map]; exact hn.symm) (by simp [hargs])
        (by simp [hargs, interpretSlots]; exact .nil)
      simpa [Term.interpret, interpretSlots] using this
    · rw [hgeq] at hc hg
      have hsup : h.Support q.formation.atoms ∧ g'.Support q.formation.atoms := by
        simp only [Check.Guide.Support, Check.GuidesSupport] at hg
        exact ⟨hg.1, hg.2.1⟩
      obtain ⟨hh, hg'⟩ := hsup
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t, hv, ht, rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : v = .con c us [] := by simpa [Expr.valueOf?] using hv.symm
        subst hv'
        have ht' : t = .dataValue c [] := by simpa [Val.toTerm?, Val.toTermSlots] using ht.symm
        subst ht'
        have ih := ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hus hη hΦ g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        simp only [Term.interpret, interpretSlots] at hgoal
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.nullCon_mathValue hK hS hN hr hD hcons hus hη hΦ g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

end Benitoite.Release.Refinement.Surface
