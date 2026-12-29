import Benitoite.Release.Refinement.MathReadingCheckerStepsTel

/-! # 検査器について抽象した数学の読みの段: 演算子の数学の読みの事実（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、演算子の数学の読みの事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-! ### 演算子の数学の読みの事実

符号の反転と二項演算の数学の読みの事実を検査器の組についての命題として置く。閉じた経路の検査器では既存の事実から、
開いた経路の検査器では、頭の探索と依存列の具体化の対応（`CheckOpenArguments.head_primName_nil_tel_closed`）を通した
開いた経路の版から得る。開いた経路の頭の探索は依存列の支持を検査しないので、検査の入力の健全性と被演算子の型の支持を
前提に置く。 -/

theorem guideSupport_one_opK {s : List Atom} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide}
    (hs : (Check.Guide.node r h [g']).Support s) : h.Support s ∧ g'.Support s := by
  simp only [Check.Guide.Support, Check.GuidesSupport] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- 演算子の数学の読みの事実: 層を外した案内での括弧・定数・符号の反転の式の案内の形と、符号の反転と二項演算の数学の読み。 -/
structure ReflectChecker.MathOpSpec (K : ReflectChecker) : Prop where
  paren_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε g = true →
    ∃ hh ge, g = .node .E_Paren hh [ge]
  const_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.constE t x) a ε g = true →
    ∃ hh ge, g = .node .E_Const hh [ge]
  neg_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε g = true →
    ∃ hh ge, g = .node .E_Neg hh [ge]
  neg : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {x : Expr} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gx : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core → ReflectOpMathAgree q →
    t.reflectInteger = true → a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε (.node .E_Neg hh [gx]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ lt, hh.operatorTypes [t] = [lt] ∧ K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) x lt ε gx = true ∧
      ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer (-Observation.integerD o)))
  binary : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core →
    a.Support (· ∈ q.formation.atoms) → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧ hh.operatorTypes [t, t] = [lt, ut] ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l lt ε gl = true ∧
      K.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 1) r ut ε gr = true ∧
      ∃ rt, opRetTy2 q.formation sg ts' = some rt ∧
        ((rt.Support (· ∈ q.formation.atoms)) →
        ∀ ol or v, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          MathMeaning cons ι ((ηΓ.withSelf ol).withSelf or) (rt.subst ts []) v →
          MathMeaning cons ι ηΓ (a.subst ts []) v)
  operands : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {op : BinOp} {t : Ty} {l r : Expr}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl gr : Check.Guide},
    q.Sound → t.Support (· ∈ q.formation.atoms) →
    q.reading = .math → DataTransport cons ι q.D.core →
    CheckFormation.CtxSupport q.formation.atoms Γ → hh.Support q.formation.atoms →
    K.checkExprAt q rows Δ C Γ Φ R p path (.binary op t l r) a ε (.node .E_Binary hh [gl, gr]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    ∃ b ts' sg lt ut, q.opPrim (.binary op) t = some (b, ts') ∧ q.B.sig b = some sg ∧
      hh.operatorTypes [t, t] = [lt, ut] ∧
      (lt.Support (· ∈ q.formation.atoms) → ut.Support (· ∈ q.formation.atoms) →
        ∀ ol or, MathMeaning cons ι ηΓ (lt.subst ts []) ol → MathMeaning cons ι ηΓ (ut.subst ts []) or →
          (∀ p ∈ sg.params, p.sort? = some .integer) → (∃ n, ol = some (.integer n)) ∧ ∃ n, or = some (.integer n))

/-- 閉じた経路の検査器は、演算子の数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathOpSpec : Check.reflectChecker.MathOpSpec where
  paren_peeled := by
    intro q rows Δ C Γ Φ R p path x a ε g hp hc
    obtain ⟨hh, ge, h, -⟩ := Check.checkExprAt_paren_peeled_inv hp hc
    exact ⟨hh, ge, h⟩
  const_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    exact Check.checkExprAt_constE_peeled_inv hp hc
  neg_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    exact Check.checkExprAt_neg_peeled_inv hp hc
  neg := by
    intro cons ι ts q rows Δ C Γ Φ R p path t x a ε hh gx _ _ hr hD hops hint ha hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_neg_math (p := p) hr hD hops hint ha hhs hc hη hΦ
  binary := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr _ _ hr hD ha hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_binary_math (p := p) hr hD ha hhs hc hη hΦ
  operands := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr _ _ hr hD hctx hhs hc ηΓ hη hΦ
    exact Check.checkExprAt_binary_operands (p := p) hr hD hctx hhs hc hη hΦ

set_option hygiene false in
local macro "peeled_inv_open_tac" : tactic => `(tactic| (
  cases g with
  | unknown => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | failure _ => rw [CheckOpen.checkExprAt.eq_def] at hc; simp at hc
  | node r hh cs =>
    rw [CheckOpen.checkExprAt.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    cases r
    all_goals first | (simp at hc; done) | (simp [dictValueSig] at hc; done) | skip
    all_goals first
      | (match cs with
          | [g'] =>
            first
              | exact ⟨hh, g', rfl, by simpa using hc⟩
              | exact ⟨hh, g', rfl⟩
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 開いた経路の検査器は、演算子の数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathOpSpec : CheckOpen.reflectChecker.MathOpSpec where
  paren_peeled := by
    intro q rows Δ C Γ Φ R p path x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.paren x) a ε g = true at hc
    peeled_inv_open_tac
  const_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.constE t x) a ε g = true at hc
    peeled_inv_open_tac
  neg_peeled := by
    intro q rows Δ C Γ Φ R p path t x a ε g hp hc
    change CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.neg t x) a ε g = true at hc
    peeled_inv_open_tac
  neg := by
    intro cons ι ts q rows Δ C Γ Φ R p path t x a ε hh gx hq ht hr hD hops hint ha hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_neg_math (p := p) hr hD hops hint ha hhs hq ht hc hη hΦ
  binary := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr hq ht hr hD ha hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_binary_math (p := p) hr hD ha hhs hq ht hc hη hΦ
  operands := by
    intro cons ι ts q rows Δ C Γ Φ R p path op t l r a ε hh gl gr hq ht hr hD hctx hhs hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_binary_operands (p := p) hr hD hctx hhs hq ht hc hη hΦ

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 篩の層（`E_Refine`）と部分型の層（`E_Sub`）を外す: 層を外した案内での検査が観測 `obs` で検査の型の意味を満たし、式の値の
項の解釈が `obs` であれば、全ての案内での検査が `obs` で検査の型の意味を満たす（検査器の版）。 -/
theorem ReflectChecker.layers_math {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) {cons : ConName → Option ConDecl} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path' : List Nat} (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) {obs : Option Observation}
    (hval : ∀ v t, e.valueOf? = some v → v.toTerm? = some t → t.interpret ι ηΓ = obs)
    (hnode : ∀ (g : Check.Guide) (a : Ty) (ε : Eff), g.reflectPeel = g → a.Support (· ∈ q.formation.atoms) →
      g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
      MathMeaning cons ι ηΓ (a.subst ts []) obs) :
    (g : Check.Guide) → (a : Ty) → (ε : Eff) → a.Support (· ∈ q.formation.atoms) →
    g.Support q.formation.atoms → K.checkExprAt q rows Δ C Γ Φ R p path' e a ε g = true →
    MathMeaning cons ι ηΓ (a.subst ts []) obs
  | g, a, ε, ha, hg, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, he⟩
    · exact hnode g a ε he ha hg hc
    · rw [hgeq] at hc hg
      obtain ⟨hh, hg'⟩ := guideSupport_one_opK hg
      rcases hr' with rfl | rfl | rfl
      · obtain ⟨v, t', hv, ht', rfl, hc', hpf⟩ := hK.refine ha hh hc
        have hv' : t'.interpret ι ηΓ = obs := hval v t' hv ht'
        have ih := ReflectChecker.layers_math hK hS hr hD hη hΦ hval hnode g' (h.ty 0) ε (hh.ty 0) hg' hc'
        rw [hr] at hpf
        have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
        rw [Pred.interpret_open] at hgoal
        rw [← hv'] at ih ⊢
        exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
      · obtain ⟨hc', hs⟩ := hK.sub hc
        simp only [Check.subtype, hr] at hs
        have htr := LeCertificate.checkAs_math_transfer_subst hD (hh.ty 0) ha (hh.le 0) hs hη hΦ
        exact htr _ (ReflectChecker.layers_math hK hS hr hD hη hΦ hval hnode g' (h.ty 0) (h.eff 0) (hh.ty 0) hg' hc')
      · rw [hS.layer_mismatch.1] at hc
        cases hc
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

/-- 整数の定数の式の検査の型の数学の意味: 写しが整数の定数と読む式（`Expr.reflectIntegerConstant?`）の検査が通れば、定数の
整数の観測は検査の型の意味を満たす。定数の式（`E_Const`）の中は、局所を全て隠した文脈と事実の無い前提で検査する（検査器の版）。 -/
theorem ReflectChecker.intConst_math {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} (x : Expr) {k : Int} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {path : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {ηΓ : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hops : ReflectOpMathAgree q)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ y ∈ Φ, y.interpret ι ηΓ = true)
    (hk : x.reflectIntegerConstant? = some k) (hes : Check.ExprSupport q x) (ha : a.Support (· ∈ q.formation.atoms))
    (hg : g.Support q.formation.atoms) (hc : K.checkExprAt q rows Δ C Γ Φ R p path x a ε g = true) :
    MathMeaning cons ι ηΓ (a.subst ts []) (some (.integer k)) := by
  refine ReflectChecker.layers_math hK hS hr hD hη hΦ
    (fun v t hv ht => Expr.reflectIntegerConstant?_value ηΓ x hk v t hv ht) ?_ g a ε ha hg hc
  intro g' a' ε' hp ha' hg' hc'
  clear hc hg
  have hk0 := hk
  cases x
  all_goals first | (simp [Expr.reflectIntegerConstant?] at hk; done) | skip
  case paren e =>
    obtain ⟨hh, ge, rfl⟩ := hO.paren_peeled hp hc'
    have hce := hS.paren_inv (h := hh) (ge := ge) hc'
    exact ReflectChecker.intConst_math hK hS hC hLf hO e hq hr hD hops hη hΦ (by simpa [Expr.reflectIntegerConstant?] using hk)
      hes ha' (guideSupport_one_opK hg').2 hce
  case constE t body =>
    obtain ⟨hh, gb, rfl⟩ := hO.const_peeled hp hc'
    obtain ⟨hta, hcb⟩ := hC.const_inv (Δ := Δ) (Φ := Φ) (p := p) (hh := hh) (gb := gb) hc'
    have hta := (CheckCompare.rawTyEq_spec hes.1 ha').mp hta
    subst hta
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · exact ReflectChecker.intConst_math hK hS hC hLf hO body (q := q.forConstant path) (Check.Input.forConstant_sound hq path) hr hD hops (ObservationEnvModel.MathCtxSubst.hide hη) (fun _ hy => by cases hy) hk hes.2
        hes.1 (guideSupport_one_opK hg').2 hcb
    · cases hk
  case neg t y =>
    obtain ⟨hh, gy, rfl⟩ := hO.neg_peeled hp hc'
    simp only [Expr.reflectIntegerConstant?] at hk
    split at hk
    · rename_i hint
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      have hs := guideSupport_one_opK hg'
      obtain ⟨lt, hlt, hcy, hfin⟩ := hO.neg hq hes.1 hr hD hops hint ha' hs.1 hc' hη hΦ
      have hlts : lt.Support (· ∈ q.formation.atoms) := by
        have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
        rw [hlt] at h1
        exact h1.1
      have hm := ReflectChecker.intConst_math hK hS hC hLf hO y hq hr hD hops hη hΦ hk' hes.2 hlts hs.2 hcy
      simpa [Observation.integerD] using hfin _ hm
    · cases hk
  case literal l =>
    cases l <;> simp only [Expr.reflectIntegerConstant?, reduceCtorEq] at hk <;>
    · have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
      have h2 := ReflectChecker.leaf_mathValue (cons := cons) hK hS hLf rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
      first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
  all_goals
    have h1 := Expr.reflectIntegerConstant?_value (ι := ι) ηΓ _ hk0 _ _ rfl rfl
    have h2 := ReflectChecker.leaf_mathValue (cons := cons) hK hS hLf rfl hr hD hη hΦ rfl g' a' ε' ha' hg' hc'
    first | (rw [h1] at h2; exact h2) | simpa [h1] using h2
termination_by x

/-- 符号の反転（`E_Neg`）: 子の言明から、式の言明を得る。被演算子が整数の定数の式なら、写しは定数の符号を反転した値で、
その観測は整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.neg {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {x : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.neg t x)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihx : Expr.MathMeaningAtInK K Obs cons ι ts η Q B x q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.neg t x) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_neg B t x)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  obtain ⟨hh, gx, rfl⟩ := hO.neg_peeled hp hc
  have hs := guideSupport_one_opK hg
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have hgs' : gs = [gx] := by
    rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh', -, hn, -⟩
    · rw [hp] at hu
      cases hu
    · rw [hp] at hn
      cases hn
      rfl
  subst hgs'
  split at ho
  · cases ho
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  obtain ⟨lt, hlt, hcx, hfin⟩ := hO.neg hq hes.1 hr hD hops hint ha hs.1 hc hη hΦ
  have hlts : lt.Support (· ∈ q.formation.atoms) := by
    have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t] from ⟨hes.1, trivial⟩)
    rw [hlt] at h1
    exact h1.1
  split at ho
  · rename_i k hk
    cases ho
    have hm := ReflectChecker.intConst_math hK hS hC hLf hO x hq hr hD hops hη hΦ hk hes.2 hlts hs.2 hcx
    exact reflectCasesMeaning_single (by simp [Term.CallsAll])
      (by simpa [Term.interpret, Observation.integerD] using hfin _ hm)
  · obtain ⟨ox, hox, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hmx := ihx (Check.child path' 0) gx lt ε ox hlts hs.2 hcx hox (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hmx .nil) ?_ ?_ hcs
    · intro xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    · intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      exact ⟨by simpa [Term.interpret] using hfin _ h1, by simp⟩

/-- 乗算（`E_Binary`）: 二つの子の言明から、式の言明を得る。写しは、整数の定数の被演算子の側を係数にした、他方の被演算子の
値の項の倍（`Term.scale`）である。定数の側の観測は、整数の定数の式の検査の型の意味（`Check.checkExprAt_intConst_math`）から
得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.binary_mul {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec) (hC : K.ControlSpec)
    (hLf : K.MathLeafSpec) (hO : K.MathOpSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {l r : Expr} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {η : ObservationEnvModel}
    (hq : q.Sound) (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hops : ReflectOpMathAgree q) (hes : Check.ExprSupport q (.binary .mul t l r)) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ihr : Expr.MathMeaningAtInK K Obs cons ι ts η Q B r q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.binary .mul t l r) q rows Δ C Γ Φ R p E path ηΓ := by
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_binary B .mul t l r)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  have ho' : (if !t.reflectInteger then none
      else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
        | some k, _ => (r.reflectCases? B E path (reflectChild gs 1)).bind fun or =>
            (reflectCombine [or.cases] fun
              | [(some b, sb)] => if sb == .sort .integer then some (some (.scale k b), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := or.obligations }
        | none, some k => (l.reflectCases? B E path (reflectChild gs 0)).bind fun ol =>
            (reflectCombine [ol.cases] fun
              | [(some a, sa)] => if sa == .sort .integer then some (some (.scale k a), .sort .integer) else none
              | _ => none).map fun cs => { cases := cs, obligations := ol.obligations }
        | none, none => none) = some o := ho
  clear ho
  split at ho'
  · cases ho'
  rename_i hint
  have hint : t.reflectInteger = true := by simpa using hint
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨rr, hh, hrr, hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  rw [hp] at hn
  subst hn
  simp only [List.mem_singleton] at hrr
  subst hrr
  match gs, hl with
  | [gl, gr], _ =>
    have hs : hh.Support q.formation.atoms ∧ gl.Support q.formation.atoms ∧ gr.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    obtain ⟨b, ts', sg, lt, ut, hopr, hsg, hlu, hcl, hcr, rt, hrt, hfin⟩ :=
      hO.binary hq ht hr hD ha hs.1 hc hη hΦ
    have hlus : lt.Support (· ∈ q.formation.atoms) ∧ ut.Support (· ∈ q.formation.atoms) := by
      have h1 := hs.1.operatorTypes (show Ty.SupportList (· ∈ q.formation.atoms) [t, t] from ⟨ht, ht, trivial⟩)
      rw [hlu] at h1
      exact ⟨h1.1, h1.2.1⟩
    have hslot : reflectOpResultSlot (.binary .mul) t = some (.fixed .integer) := by
      simp [reflectOpResultSlot, hint]
    obtain ⟨hsa, hmm⟩ := hops (.binary .mul) t _ b ts' sg hslot hopr hsg rt hrt
    have hcalls : ∀ (k : Int) (xs : List ReflectValue) (v : ReflectValue),
        (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) →
        ((fun
          | [(some b, sb)] => if sb == .sort .integer then some (some (Term.scale k b), ErasedTy.sort .integer) else none
          | _ => none) : List ReflectValue → Option ReflectValue) xs = some v →
        ∀ t, v.1 = some t → t.CallsAll Q := by
      intro k xs v hx hb t' ht'
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 := hx (some a1, sa) (by simp) a1 rfl
      simp only [Option.some.injEq] at ht'
      subst ht'
      simp [Term.CallsAll, h1]
    cases hk : l.reflectIntegerConstant? with
    | some k =>
      rw [hk] at ho'
      obtain ⟨or, hor, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := ReflectChecker.intConst_math hK hS hC hLf hO l hq hr hD hops hη hΦ hk hes.2.1 hlus.1 hs.2.1 hcl
      have hmr := ihr (Check.child path' 1) gr ut ε or hlus.2 hs.2.2 hcr hor (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (ut.subst ts [])]) (.cons hmr .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h2 : MathMeaning cons ι ηΓ (ut.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h2 _ => simpa using h2
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (some (.integer k)) (a1.interpret ι η) k).1
      refine hfin hsa _ _ _ hml h2 ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
    | none =>
    cases hk2 : r.reflectIntegerConstant? with
    | none => rw [hk, hk2] at ho'; cases ho'
    | some k =>
      rw [hk, hk2] at ho'
      obtain ⟨ol, hol, ho'⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ho'
      have hml := ihl (Check.child path' 0) gl lt ε ol hlus.1 hs.2.1 hcl hol (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
      have hmr := ReflectChecker.intConst_math hK hS hC hLf hO r hq hr hD hops hη hΦ hk2 hes.2.2 hlus.2 hs.2.2 hcr
      refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hml .nil)
        (hcalls k) ?_ hcs
      intro xs v hx hb
      rcases xs with _ | ⟨⟨oa, sa⟩, _ | ⟨_, _⟩⟩ <;> (try simp at hb)
      rcases oa with _ | a1 <;> simp at hb
      obtain ⟨-, rfl⟩ := hb
      have h1 : MathMeaning cons ι ηΓ (lt.subst ts []) (a1.interpret ι η) := by
        cases hx with
        | cons h1 _ => simpa using h1
      refine ⟨?_, by simp⟩
      have hv := (hmm cons ι ηΓ ts (a1.interpret ι η) (some (.integer k)) k).2
      refine hfin hsa _ _ _ h1 hmr ?_
      simpa [Term.interpret, ObservationEnvModel.withSelf] using hv
  | [], h => cases h
  | [_], h => cases h
  | _ :: _ :: _ :: _, h => cases h

end
end Benitoite.Release.Refinement.Surface
