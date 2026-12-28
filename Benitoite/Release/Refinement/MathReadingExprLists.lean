import Benitoite.Release.Refinement.MathReadingOperators

/-! # 式の列の写しの、数学の意味の帰結

構成子の呼出し・record・パイプの構成子の呼出し（`E_ConCall` など）は、引数の列を型の列で検査する
（`Check.checkTypesAt`）。リストの式（`E_List`・`E_ListRefined`）も、要素の列を案内の型の列で検査し（`Check.checkTypesAt`）、
各要素の型が要素の型の写しの部分型であることを `valsTys` で照らす。一つの型で列を検査する `Check.checkEachAt` の結果
（`Exprs.reflectCasesList?_each_mathMeaning`）は、リストの腕では使わない。本体の写しは、どの列も値の引数を飛ばさず、
計画を持たずに写す（`Exprs.reflectCasesList? B E path false []`）。

ここでは、列の各要素の式の言明（`Expr.MathMeaningAtIn`）と、列の各要素の写しの義務の条件から、列の写しの結果が要素ごとに検査の型の数学の意味を満たすことを
導く（`Exprs.reflectCasesList?_types_mathMeaning`・`Exprs.reflectCasesList?_each_mathMeaning`）。構成子の腕は、この結果と
構成子の値の項（`ReflectTermEnv.con?`）の意味を合わせて閉じる。 -/


namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 型の列で検査した式の列（構成子の呼出し・record の引数。値の引数を飛ばさず、計画の無い写し）の写しの意味: 各要素の式の
言明があれば、検査が通った列の写しの結果は、要素ごとに、その要素を検査した型の数学の意味を満たす。 -/
theorem Exprs.reflectCasesList?_types_mathMeaning {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel} :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (as : List Ty) (ε : Eff) (g : Check.Guide) (os : List ReflectSlotOut),
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) → g.Support q.formation.atoms →
    Check.checkTypesAt q rows Δ C Γ Φ R path' es as ε g = true →
    es.reflectCasesList? B E path false [] g = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    es.reflectCoveredWith q g = true →
    ListForall₂ (fun (o : ReflectSlotOut) (a : Ty) =>
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) os as
  | .nil, _, path', as, ε, g, os, _, _, hc, h, _, _ => by
    rw [Check.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, path', as, ε, g, os, has, hg, hc, h, hobs, hcvr => by
    obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := Check.checkTypesAt_cons hc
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
    · exact Exprs.reflectCasesList?_types_mathMeaning rest (fun e' he' => hall e' (by simp [Exprs.reflectList, he']))
        (Check.child path' 1) as' ε gs os' (fun a' ha' => has a' (by simp [ha'])) hgs.2 hcs hos
        (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2


/-- 一つの型で検査した式の列（リストの要素）の写しの意味: 各要素の式の言明があれば、検査が通った列の写しの全ての結果は、
要素の型の数学の意味を満たす。 -/
theorem Exprs.reflectCasesList?_each_mathMeaning {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel}
    (a : Ty) (ε : Eff) (ha : a.Support (· ∈ q.formation.atoms)) :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (g : Check.Guide) (os : List ReflectSlotOut),
    g.Support q.formation.atoms →
    Check.checkEachAt q rows Δ C Γ Φ R path' es a ε g = true →
    es.reflectCasesList? B E path false [] g = some os → (∀ o ∈ os, o.ObligationsAll Obs) →
    es.reflectCoveredWith q g = true →
    ∀ o ∈ os, ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | .nil, _, path', g, os, _, hc, h, _, _ => by
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    intro o ho; cases ho
  | .cons e rest, hall, path', g, os, hg, hc, h, hobs, hcvr => by
    obtain ⟨hh, ge, gs, rfl, hce, hcs⟩ := Check.checkEachAt_cons hc
    simp only [Exprs.reflectCoveredWith, Bool.and_eq_true] at hcvr
    unfold Exprs.reflectCasesList? at h
    have hch : (Check.Guide.node .Each_cons hh [ge, gs]).reflectChildren [.Types_cons, .Each_cons] 2 =
        some [ge, gs] := by rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hch, Option.bind_some, ReflectArgPlan.headOf,
      reflectChild, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.tail_nil] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
    have hgs : ge.Support q.formation.atoms ∧ gs.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact ⟨hg.2.1, hg.2.2.1⟩
    intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact hall e (by simp [Exprs.reflectList]) (Check.child path' 0) ge a ε o' ha hgs.1 hce ho
        (hobs _ List.mem_cons_self) hcvr.1
    · exact Exprs.reflectCasesList?_each_mathMeaning a ε ha rest
        (fun e' he' => hall e' (by simp [Exprs.reflectList, he'])) (Check.child path' 1) gs os' hgs.2 hcs hos
        (fun x hx => hobs x (List.mem_cons_of_mem _ hx)) hcvr.2 o' ho'

end

/-! ## 依存列に束縛した変数の列の読み

構成子の呼出し（`E_ConCall`）は、引数を依存列に束縛し、束縛した変数の列（`boundVars`）を構成子の欄の型の列に照らす
（`valsTys`）。ここでは、照らした各変数の観測が欄の型の意味を満たすこと（`CheckArguments.valsTys_vars_math`）と、束縛した
変数の列の観測が前に置いた観測の列そのものであること（`boundVars_bindArgs`）を置く。構成子の腕で使う。 -/

/-- 依存列に束縛した変数の列を型の列に照らす検査（`valsTys`。構成子の呼出し・リストの式）が通れば、各変数の観測は、照らす
型の数学の意味を満たす（`CheckArguments.arg_var_math` と部分型の証明書の転送を列に重ねる）。 -/
theorem CheckArguments.valsTys_vars_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ j ∈ js, j < k) → (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckArguments.valsTys q D B sat C Γ0 k Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, hjs, has, hgs, h => by
    simp only [List.map_cons, CheckArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (hjs j (by simp)) hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckArguments.valsTys_vars_math hr hD hctx hη hΦ js as gs _
      (fun j' hj' => hjs j' (by simp [hj'])) (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [CheckArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, _, h => by simp [CheckArguments.valsTys] at h

/-- 束縛した変数の列（`boundVars`）の観測は、前に置いた観測の列である。 -/
theorem boundVars_bindArgs (η : ObservationEnvModel) (os : List (Option Observation)) :
    ((List.range os.length).reverse.map (η.bindArgs os)) = os := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  have hlt : os.length - 1 - i < os.length := by omega
  simp only [ObservationEnvModel.bindArgs, hlt, ↓reduceIte, List.getElem?_reverse hlt]
  have he : os.length - 1 - (os.length - 1 - i) = i := by omega
  rw [he, List.getElem?_eq_getElem h2, Option.join_some]

end Benitoite.Release.Refinement.Surface
