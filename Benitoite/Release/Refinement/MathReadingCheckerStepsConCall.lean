import Benitoite.Release.Refinement.MathReadingCheckerStepsBinary

/-! # 検査器について抽象した数学の読みの段: 構成子の呼出しと欄の位置の局所の変数の事実（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、構成子の呼出しと欄の位置の局所の変数の事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-- 構成子の呼出しの規則（`E_ConCall`。層を外した案内）の検査の成功: 引数の列は案内の型の列で検査され、引数の観測の列が
その型の列の意味を満たせば、構成子の値は、型引数を代入した検査の型の意味を満たす。欄の型は、入力の形成の支持
（`hsound`）を前提に置く（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_conCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε (.node .E_ConCall hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hty, hvt⟩ := hc
    exact ⟨hty, CheckOpen.conValsTys_math hr hD hcons hsound hcd hctx hhs (hhs.tys 0) hus ha heqa hn hwf hvt
      hη hΦ⟩
  · simp at hc

/-- 構成子の呼出しの数学の読みの事実: 空の式の列の検査の型の列は空で、構成子の呼出しの規則の検査は、引数の列を案内の型の
列で検査し、引数の観測の列がその型の列の意味を満たせば構成子の値は検査の型の意味を満たす。 -/
structure ReflectChecker.MathConSpec (K : ReflectChecker) : Prop where
  types_nil_inv : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {path : List Nat} {as : List Ty} {ε : Eff} {g : Check.Guide},
    K.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true → as = []
  conCall : ∀ {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {ga : Check.Guide},
    q.reading = .math → DataTransport cons ι q.D.core → cons = q.D.core.cons →
    CheckFormation.Input.Sound q.formation q.D.core →
    CheckFormation.CtxSupport q.formation.atoms Γ → hh.Support q.formation.atoms →
    Ty.SupportList (· ∈ q.formation.atoms) us → a.Support (· ∈ q.formation.atoms) →
    K.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε (.node .E_ConCall hh [ga]) = true →
    ∀ {ηΓ : ObservationEnvModel}, ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ →
    (∀ x ∈ Φ, x.interpret ι ηΓ = true) →
    K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η')

/-- 閉じた経路の検査器は、構成子の呼出しの数学の読みの事実を満たす。 -/
theorem Check.reflectChecker_mathConSpec : Check.reflectChecker.MathConSpec where
  types_nil_inv := by
    intro q rows Δ C Γ Φ R path as ε g hc
    change Check.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true at hc
    rw [Check.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
  conCall := by
    intro cons ι ts q rows Δ C Γ Φ R p path c us args a ε hh ga hr hD hcons hsound hctx hhs hus ha hc ηΓ hη hΦ
    exact Check.checkExprAt_conCall_math (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ

/-- 開いた経路の検査器は、構成子の呼出しの数学の読みの事実を満たす。 -/
theorem CheckOpen.reflectChecker_mathConSpec : CheckOpen.reflectChecker.MathConSpec where
  types_nil_inv := by
    intro q rows Δ C Γ Φ R path as ε g hc
    change CheckOpen.checkTypesAt q rows Δ C Γ Φ R path .nil as ε g = true at hc
    rw [CheckOpen.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
  conCall := by
    intro cons ι ts q rows Δ C Γ Φ R p path c us args a ε hh ga hr hD hcons hsound hctx hhs hus ha hc ηΓ hη hΦ
    exact CheckOpen.checkExprAt_conCall_math (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 型の列で検査した式の列（構成子の呼出し・record の引数。値の引数を飛ばさず、計画の無い写し）の写しの意味: 各要素の式の
言明があれば、検査が通った列の写しの結果は、要素ごとに、その要素を検査した型の数学の意味を満たす（検査器の版）。 -/
theorem Exprs.reflectCasesList?_types_mathMeaningK {K : ReflectChecker} (hT : K.TypesConsSpec) (hN : K.MathConSpec) {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel} :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (as : List Ty) (ε : Eff) (g : Check.Guide) (os : List ReflectSlotOut),
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) → g.Support q.formation.atoms →
    K.checkTypesAt q rows Δ C Γ Φ R path' es as ε g = true →
    es.reflectCasesList? B E path false [] g = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    es.reflectCoveredWith q g = true →
    ListForall₂ (fun (o : ReflectSlotOut) (a : Ty) =>
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) os as
  | .nil, _, path', as, ε, g, os, _, _, hc, h, _, _ => by
    obtain rfl := hN.types_nil_inv hc
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, path', as, ε, g, os, has, hg, hc, h, hobs, hcvr => by
    obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
    simp only [Exprs.reflectCoveredWith, Bool.and_eq_true] at hcvr
    unfold Exprs.reflectCasesList? at h
    have hch : (Check.Guide.node .Types_cons hh [ge, gs]).reflectChildren [.Types_cons, .Each_cons] 2 =
        some [ge, gs] := by rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hch, Option.bind_some, ReflectArgPlan.headOf,
      reflectChild, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.tail_nil] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
    have hgs : ge.Support q.formation.atoms ∧ gs.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.2.1, hg.2.2.1⟩
    refine .cons ?_ ?_
    · exact hall e (by simp [Exprs.reflectList]) (Check.child path' 0) ge a ε o (has a (by simp)) hgs.1 hce ho
        (hobs o List.mem_cons_self) hcvr.1
    · exact Exprs.reflectCasesList?_types_mathMeaningK hT hN rest (fun e' he' => hall e' (by simp [Exprs.reflectList, he']))
        (Check.child path' 1) as' ε gs os' (fun a' ha' => has a' (by simp [ha'])) hgs.2 hcs hos
        (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2


end


/-! ### 欄の位置の値の局所の変数の事実

篩の導入の層の値の条件は、値の局所の変数が文脈の型を持つ位置を指すことを前提に置く。それを検査器の組について示すための、
層の一段の分解と、層を外した案内での局所の参照・構成子の呼出し・record の構成・リストのリテラルの分解を置く。 -/

/-- 式の検査が `E_Refine`・`E_Sub` の節点で通れば、同じ文脈・事実・位置で、子の案内による式の検査が、ある型と効果で通る。
`B_Sub` の節点では式の検査は通らない（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_peelStep {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx}
    {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff}
    {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide} (hr : r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node r h [g']) = true) :
    ∃ a' ε', CheckOpen.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g' = true := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  rcases hr with rfl | rfl | rfl
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    obtain ⟨_, hc⟩ := hc
    split at hc
    · split at hc
      · simp only [Bool.and_eq_true] at hc
        exact ⟨_, _, hc.2.1⟩
      · simp at hc
    · simp at hc
  · simp only [Bool.and_eq_true, Check.allChecks] at hc
    exact ⟨_, _, hc.2.1⟩
  · simp at hc

/-- 層を外した案内で局所の参照を検査に通せば、局所は文脈の型を持つ位置を指す（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_local_peeled_inv {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff}
    {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true) : ∃ t, Γ[i]? = some (some t) := by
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
          | [] =>
            simp only at hc
            split at hc
            · rename_i t ht
              exact ⟨t, ht⟩
            · simp at hc
          | _ :: _ => simp at hc)
      | (match cs with
          | [g'] =>
            exfalso
            simp only [Check.Guide.reflectPeel] at hp
            have h1 := Check.Guide.reflectPeel_sizeOf g'
            rw [hp] at h1
            simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
            omega
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)

set_option hygiene false in
local macro "peeled_args_open_tac" : tactic => `(tactic| (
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
              | (exfalso
                 simp only [Check.Guide.reflectPeel] at hp
                 have h1 := Check.Guide.reflectPeel_sizeOf g'
                 rw [hp] at h1
                 simp only [Check.Guide.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h1
                 omega)
              | (simp only at hc
                 first
                   | exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                   | (split at hc
                      · exact ⟨g', hh.tys 0, Check.allChecks_mem hc _ (by simp)⟩
                      · simp at hc))
          | [] => simp at hc
          | _ :: _ :: _ => simp at hc)))

/-- 層を外した案内で構成子の呼出しを検査に通せば、引数の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_conCall_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_open_tac

/-- 層を外した案内で record の構成を検査に通せば、引数の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_record_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {c : ConName} {us : List Ty}
    {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true := by
  peeled_args_open_tac

/-- 層を外した案内でリストのリテラルを検査に通せば、要素の列はある型の列で検査に通る（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_list_peeled_args {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty}
    {ε : Eff} {g : Check.Guide} (hp : g.reflectPeel = g)
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε g = true) :
    ∃ ga as, CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es as ε ga = true := by
  peeled_args_open_tac

/-- 欄の位置の値の局所の変数の事実のための分解: 層の一段、層を外した案内での局所の参照と、引数の列を持つ式の引数の検査。 -/
structure ReflectChecker.MathLocalsSpec (K : ReflectChecker) : Prop where
  peelStep : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {e : Expr} {a : Ty} {ε : Eff} {r : Check.Rule} {h : Check.Hints} {g' : Check.Guide},
    (r = .E_Refine ∨ r = .E_Sub ∨ r = .B_Sub) →
    K.checkExprAt q rows Δ C Γ Φ R p path e a ε (.node r h [g']) = true →
    ∃ a' ε', K.checkExprAt q rows Δ C Γ Φ R p path e a' ε' g' = true
  local_peeled : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {i : Nat} {a : Ty} {ε : Eff} {g : Check.Guide}, g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.local i) a ε g = true → ∃ t, Γ[i]? = some (some t)
  conCall_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.conCall c us args) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true
  record_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff}
    {g : Check.Guide}, g.reflectPeel = g →
    K.checkExprAt q rows Δ C Γ Φ R p path (.record c us positions args) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) args as ε ga = true
  list_peeled_args : ∀ {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {g : Check.Guide},
    g.reflectPeel = g → K.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε g = true →
    ∃ ga as, K.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es as ε ga = true

/-- 閉じた経路の検査器は、欄の位置の値の局所の変数の事実のための分解を満たす。 -/
theorem Check.reflectChecker_mathLocalsSpec : Check.reflectChecker.MathLocalsSpec where
  peelStep := fun hr hc => Check.checkExprAt_peelStep hr hc
  local_peeled := fun hp hc => Check.checkExprAt_local_peeled_inv hp hc
  conCall_peeled_args := fun hp hc => Check.checkExprAt_conCall_peeled_args hp hc
  record_peeled_args := fun hp hc => Check.checkExprAt_record_peeled_args hp hc
  list_peeled_args := fun hp hc => Check.checkExprAt_list_peeled_args hp hc

/-- 開いた経路の検査器は、欄の位置の値の局所の変数の事実のための分解を満たす。 -/
theorem CheckOpen.reflectChecker_mathLocalsSpec : CheckOpen.reflectChecker.MathLocalsSpec where
  peelStep := fun hr hc => CheckOpen.checkExprAt_peelStep hr hc
  local_peeled := fun hp hc => CheckOpen.checkExprAt_local_peeled_inv hp hc
  conCall_peeled_args := fun hp hc => CheckOpen.checkExprAt_conCall_peeled_args hp hc
  record_peeled_args := fun hp hc => CheckOpen.checkExprAt_record_peeled_args hp hc
  list_peeled_args := fun hp hc => CheckOpen.checkExprAt_list_peeled_args hp hc

/-- 層を外した案内での検査の帰結は、全ての案内での検査の帰結である（篩の導入と包摂の層は、同じ式を子の案内で検査する。
`B_Sub` の層では式の検査は通らない）（検査器の版）。 -/
theorem ReflectChecker.peel_induct {K : ReflectChecker} (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {e : Expr} {P : Prop}
    (hnode : ∀ (g : Check.Guide) p path a ε, g.reflectPeel = g →
      K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P) :
    (g : Check.Guide) → ∀ p path a ε, K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → P
  | g, p, path, a, ε, hc => by
    rcases Check.Guide.reflectPeel_cases g with he | ⟨r, h, g', hr', hgeq, -⟩
    · exact hnode g p path a ε he hc
    · rw [hgeq] at hc
      obtain ⟨a', ε', hc'⟩ := hL.peelStep hr' hc
      exact ReflectChecker.peel_induct hL hnode g' p path a' ε' hc'
termination_by g => sizeOf g
decreasing_by
  all_goals simp_wf
  all_goals subst hgeq
  all_goals (try simp)
  all_goals (try omega)

mutual
  /-- 検査が通った式の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す（検査器の版）。 -/
  theorem ReflectChecker.fieldValue_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (e : Expr) → (g : Check.Guide) → (p : Position) → (path : List Nat) → (a : Ty) → (ε : Eff) → (v : Val) →
      K.checkExprAt q rows Δ C Γ Φ R p path e a ε g = true → e.fieldValueOf? = some v → v.LocalsIn Γ
    | e, g, p, path, a, ε, v, hc, hv => by
      cases e
      case «local» i =>
        simp only [Expr.fieldValueOf?, Option.some.injEq] at hv
        subst hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => hL.local_peeled hp hc)
          g p path a ε hc
      case paren x =>
        simp only [Expr.fieldValueOf?] at hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨hh, ge, rfl⟩ := hO.paren_peeled hp hc
          have hce := hS.paren_inv (h := hh) (ge := ge) hc
          exact ReflectChecker.fieldValue_localsIn hS hT hO hL x ge _ _ _ _ v hce hv) g p path a ε hc
      case conCall c us args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.conCall_peeled_args hp hc
          exact ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL args ga _ as _ vs hty hvs) g p path a ε hc
      case record c us positions args =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.record_peeled_args hp hc
          have hl := Val.localsInList_iff.mp (ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL args ga _ as _ vs hty hvs)
          show Val.LocalsInList Γ _
          refine Val.localsInList_iff.mpr fun w hw => ?_
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
          cases hf : fieldAt j positions vs with
          | none => simp [Val.LocalsIn]
          | some w' => simpa using hl w' (fieldAt_mem_values hf)) g p path a ε hc
      case list t es =>
        simp only [Expr.fieldValueOf?] at hv
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ReflectChecker.peel_induct hL (fun g _ _ _ _ hp hc => by
          obtain ⟨ga, as, hty⟩ := hL.list_peeled_args hp hc
          exact ReflectChecker.typesAt_elementValues_localsIn hS hT hO hL es ga _ as _ vs hty hvs) g p path a ε hc
      all_goals first
        | (simp [Expr.fieldValueOf?] at hv; done)
        | (simp only [Expr.fieldValueOf?, Option.some.injEq] at hv; subst hv; simp [Val.LocalsIn, Val.LocalsInList])

  /-- 型の列で検査が通った式の列の欄の位置の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem ReflectChecker.typesAt_fieldValues_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
      {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      K.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.fieldValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.fieldValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
      simp only [Exprs.fieldValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨ReflectChecker.fieldValue_localsIn hS hT hO hL e ge _ _ a ε v hce hv,
        ReflectChecker.typesAt_fieldValues_localsIn hS hT hO hL rest gs _ as' ε vs' hcs hvs'⟩

  /-- 型の列で検査が通ったリストの要素の列の値の局所の変数は、全て文脈の型を持つ位置を指す。 -/
  theorem ReflectChecker.typesAt_elementValues_localsIn {K : ReflectChecker} (hS : K.CoreSpec) (hT : K.TypesConsSpec)
      (hO : K.MathOpSpec) (hL : K.MathLocalsSpec) {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
      {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} :
      (es : Exprs) → (g : Check.Guide) → (path : List Nat) → (as : List Ty) → (ε : Eff) → (vs : List Val) →
      K.checkTypesAt q rows Δ C Γ Φ R path es as ε g = true → es.elementValues? = some vs → Val.LocalsInList Γ vs
    | .nil, _, _, _, _, vs, _, hvs => by
      simp only [Exprs.elementValues?, Option.some.injEq] at hvs
      subst hvs
      trivial
    | .cons e rest, g, path, as, ε, vs, hc, hvs => by
      obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := hT hc
      simp only [Exprs.elementValues?] at hvs
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp hvs
      obtain ⟨vs', hvs', hvs⟩ := Option.bind_eq_some_iff.mp hvs
      simp only [pure, Option.some.injEq] at hvs
      subst hvs
      exact ⟨ReflectChecker.fieldValue_localsIn hS hT hO hL e ge _ _ a ε v hce (Expr.fieldValueOf_of_valueOf hv),
        ReflectChecker.typesAt_elementValues_localsIn hS hT hO hL rest gs _ as' ε vs' hcs hvs'⟩
end

end Benitoite.Release.Refinement.Surface
