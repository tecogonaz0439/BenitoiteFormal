import Benitoite.Release.Refinement.MathReadingOperators

/-! # 式の列の写しの、数学の意味の帰結

構成子の呼出し・record・パイプの構成子の呼出し（`E_ConCall` など）は、引数の列を型の列で検査する
（`Check.checkTypesAt`）。リストの式（`E_List`・`E_ListRefined`）も、要素の列を案内の型の列で検査し（`Check.checkTypesAt`）、
各要素の型が要素の型の写しの部分型であることを `valsTys` で照らす。一つの型で列を検査する `Check.checkEachAt` の結果
（`Exprs.reflectCasesList?_each_mathMeaning`）は、リストの腕では使わない。本体の写しは、どの列も値の引数を飛ばさず、
計画を持たずに写す（`Exprs.reflectCasesList? B E path false []`）。

ここでは、列の各要素の式の言明（`Expr.MathMeaningAt`）から、列の写しの結果が要素ごとに検査の型の数学の意味を満たすことを
導く（`Exprs.reflectCasesList?_types_mathMeaning`・`Exprs.reflectCasesList?_each_mathMeaning`）。構成子の腕は、この結果と
構成子の値の項（`ReflectTermEnv.con?`）の意味を合わせて閉じる。 -/


namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {ts : List Ty}

/-- 型の列で検査した式の列（構成子の呼出し・record の引数。値の引数を飛ばさず、計画の無い写し）の写しの意味: 各要素の式の
言明があれば、検査が通った列の写しの結果は、要素ごとに、その要素を検査した型の数学の意味を満たす。 -/
theorem Exprs.reflectCasesList?_types_mathMeaning {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel} :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAt cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (as : List Ty) (ε : Eff) (g : Check.Guide) (os : List ReflectSlotOut),
    (∀ a ∈ as, a.Support (· ∈ q.formation.atoms)) → g.Support q.formation.atoms →
    Check.checkTypesAt q rows Δ C Γ Φ R path' es as ε g = true →
    es.reflectCasesList? B E path false [] g = some os →
    ListForall₂ (fun (o : ReflectSlotOut) (a : Ty) =>
      ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases) os as
  | .nil, _, path', as, ε, g, os, _, _, hc, h => by
    rw [Check.checkTypesAt.eq_def] at hc
    split at hc <;> simp_all
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .nil
  | .cons e rest, hall, path', as, ε, g, os, has, hg, hc, h => by
    obtain ⟨a, as', hh, ge, gs, rfl, rfl, hce, hcs⟩ := Check.checkTypesAt_cons hc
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
    · exact Exprs.reflectCasesList?_types_mathMeaning rest (fun e' he' => hall e' (by simp [Exprs.reflectList, he']))
        (Check.child path' 1) as' ε gs os' (fun a' ha' => has a' (by simp [ha'])) hgs.2 hcs hos


/-- 一つの型で検査した式の列（リストの要素）の写しの意味: 各要素の式の言明があれば、検査が通った列の写しの全ての結果は、
要素の型の数学の意味を満たす。 -/
theorem Exprs.reflectCasesList?_each_mathMeaning {cons : ConName → Option ConDecl} {Q : CallCond}
    {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {η ηΓ : ObservationEnvModel}
    (a : Ty) (ε : Eff) (ha : a.Support (· ∈ q.formation.atoms)) :
    (es : Exprs) →
    (∀ e ∈ es.reflectList, Expr.MathMeaningAt cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) →
    ∀ (path' : List Nat) (g : Check.Guide) (os : List ReflectSlotOut),
    g.Support q.formation.atoms →
    Check.checkEachAt q rows Δ C Γ Φ R path' es a ε g = true →
    es.reflectCasesList? B E path false [] g = some os →
    ∀ o ∈ os, ReflectCasesMeaning ι η Q (MathMeaning cons ι ηΓ (a.subst ts [])) o.cases
  | .nil, _, path', g, os, _, hc, h => by
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    intro o ho; cases ho
  | .cons e rest, hall, path', g, os, hg, hc, h => by
    obtain ⟨hh, ge, gs, rfl, hce, hcs⟩ := Check.checkEachAt_cons hc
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
    · exact Exprs.reflectCasesList?_each_mathMeaning a ε ha rest
        (fun e' he' => hall e' (by simp [Exprs.reflectList, he'])) (Check.child path' 1) gs os' hgs.2 hcs hos o' ho'

end

end Benitoite.Release.Refinement.Surface
