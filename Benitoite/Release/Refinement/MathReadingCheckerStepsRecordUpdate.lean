import Benitoite.Release.Refinement.MathReadingCheckerStepsLists

/-! # 検査器について抽象した数学の読みの段: リスト・構成子のパイプの段と record の更新の事実（検査器の版）

検査器の組 `ReflectChecker` について抽象した数学の読みの段のうち、リスト・構成子のパイプの段と record の更新の事実を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- リストのリテラル（`[x, y]` の形。`E_List`・`E_ListRefined`）: 要素の式の言明から、リストの式の言明を得る。写しは要素の
写しの値の項を並べたリストの値の項で、要素の観測は案内の型の列の意味を満たす（`Check.checkExprAt_list_math`・
`Check.checkExprAt_listRefined_math`）。リストのリテラルは値を持たない（`Expr.valueOf?` が none）ので、篩の導入の層は
検査の結果だけから得る（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.list {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {es : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.list t es))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : ∀ e ∈ es.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.list t es) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_list B t es)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ht : t.Support (· ∈ q.formation.atoms) := hes.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    obtain ⟨ga, rfl⟩ : ∃ ga, gs = [ga] := by
      match gs, hl with
      | [ga], _ => exact ⟨ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hty, hmean⟩ :
        K.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) es (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hRL.list (p := p) hr hD hctx hhs ht ha hc hη hΦ
      · exact hRL.listRefined (p := p) hr hD hctx hhs ht ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN es ih (Check.child path' 0) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos (hObs.of_flatMap fun _ hm => hm)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (ListForall₂.casesMeaning_map hall) ?_ ?_ hcs
    · intro xs w hx hb
      rw [reflectListBuild_eq hb]
      intro u hu
      cases hu
      simp only [Term.CallsAll]
      exact Term.slotsCallsAll_of_values xs hx
    · intro xs w hx hb
      rw [reflectListBuild_eq hb]
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd hbool (by simp)⟩
      rw [Option.bind_some]
      exact hmean ι η _ hms

set_option maxHeartbeats 4000000 in
/-- 右辺が構成子の呼出しのパイプ（`x |> Pair(y)` の形。`E_PipeConCall`）: 左辺と引数の式の言明から、パイプの式の言明を
得る。写しは左辺と引数の写しの値の項を欄に並べた構成子の値の項で、左辺と引数の観測の列は型の列の意味を満たす（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.pipeConCall {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hT : K.TypesConsSpec) (hN : K.MathConSpec) (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.pipe l (.conCall c us args)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtInK K Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.pipe l (.conCall c us args)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.2.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  simp only [reflectOuts, List.map_cons] at hout
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, rfl⟩ : ∃ gl ga, gs = [gl, ga] := by
      match gs, hl with
      | [gl, ga], _ => exact ⟨gl, ga, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hga : ga.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.2.1
    obtain ⟨hcl, hty, hmean⟩ :=
      hRL.pipeConCall (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_flatMap (fun _ hm => hm) ol List.mem_cons_self) (by reflect_cov_child)
    have hall := Exprs.reflectCasesList?_types_mathMeaningK hT hN args ih (Check.child path' 1) (hh.tys 0) ε ga os
      (Ty.SupportList.iff.mp (hhs.tys 0)) hga hty hos
      (fun o' ho' => hObs.of_flatMap (fun _ hm => hm) o' (List.mem_cons_of_mem _ ho')) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := (hh.ty 0 :: hh.tys 0).map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hml (ListForall₂.casesMeaning_map hall)) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

set_option maxHeartbeats 4000000 in
/-- 右辺が構成子の値のパイプ（`x |> Some` の形。`E_PipeConValue`）: 左辺の式の言明から、パイプの式の言明を得る。写しは
左辺の写しの値の項を欄に置いた構成子の値の項である（検査器の版）。 -/
theorem Expr.MathMeaningAtInK.pipeConValue {K : ReflectChecker} (hK : K.MathLayerSpec) (hS : K.CoreSpec)
    (hRL : K.MathRecListSpec) {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {names : List String}
    {ps : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.pipe l (.conValue c us names ps)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtInK K Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtInK K Obs cons ι ts η Q B (.pipe l (.conValue c us names ps)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeledK hK hS hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hus : Ty.SupportList (· ∈ q.formation.atoms) us := hes.2.1
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hgp] at hu
    subst hu
    rw [hS.unknown.1] at hc
    cases hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, rfl⟩ : ∃ gl, gs = [gl] := by
      match gs, hl with
      | [gl], _ => exact ⟨gl, rfl⟩
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    obtain ⟨hcl, hmean⟩ := hRL.pipeConValue (p := p) hr hD hcons hsound hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hol
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (fun _ hm => by simp [hm])) (by reflect_cov_child)
    refine reflectCombine_meaning (Ms := [hh.ty 0].map fun a => MathMeaning cons ι ηΓ (a.subst ts []))
      (.cons hml .nil) ?_ ?_ hcs
    · intro xs w hx hb
      exact ReflectTermEnv.con?_callsAll hx hb
    · intro xs w hx hb
      have hfst := ReflectTermEnv.con?_fst hb
      have hms := MathMeanings.of_forall₂ hx
      rw [← interpretSlots_map_fst] at hms
      refine ⟨?_, fun hbool => absurd (by simpa using hbool) (ReflectTermEnv.con?_snd_ne_boolean hb)⟩
      rw [hfst, Option.bind_some]
      exact hmean ι η _ hms

end


/-! ### record の更新の数学の読みの事実

record の更新（`E_RecordUpdate`・`E_RecordUpdateRefined`）の数学の読みの事実と網羅の判定を、検査器の組についての命題として
置く。開いた経路の検査器では、束縛した変数の列を照らす検査の開いた経路の版から得る。 -/

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 局所の辞書の検査の意味: 局所の変数を指す辞書の検査が通れば、検査の型は、その局所の変数の観測で意味を満たす（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.dict_var_math_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {d : DictEv} {a : Ty} {g : CheckArguments.DictGuide} {j : Nat} {η : ObservationEnvModel}
    (hv : d.toVal = .var j) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (ha : a.Support (· ∈ q.atoms))
    (h : CheckOpenArguments.dict q D builtinSource sat C Γ path d a g = true) : MathMeaning cons ι η (a.subst ts []) (η j) := by
  cases d with
  | «local» i =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckOpenArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | clause s i depth =>
    simp only [DictEv.toVal, Val.var.injEq] at hv
    subst hv
    cases g <;> simp only [CheckOpenArguments.dict] at h <;> try contradiction
    all_goals (split at h <;> try contradiction)
    all_goals
      rename_i cl t hb'
      have heq := (CheckCompare.rawTyEq_spec (hctx _ _ hb') ha).mp h
      subst heq
      exact hη.2 _ _ hb'
  | impl _ _ _ _ => simp [DictEv.toVal] at hv
  | super _ _ => simp [DictEv.toVal] at hv

/-- 変数の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）: 変数を辞書として検査する場合も、
辞書の型はその局所の型である（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.arg_var_math_self_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {j : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (g : CheckArguments.ArgGuide) → (path : List Nat) → (b : Ty) → b.Support (· ∈ q.atoms) → g.Support q.atoms →
    CheckOpenArguments.arg q D builtinSource sat C Γ 0 Γ Φ limit path (.var j) b g = true →
    MathMeaning cons ι η (b.subst ts []) (η j)
  | .var, path, b, hb, _, h => by
    simp only [CheckOpenArguments.arg] at h
    split at h
    · rename_i b' hb'
      simp only [Bool.and_eq_true] at h
      have heq := (CheckCompare.rawTyEq_spec (hctx j b' hb') hb).mp h.1
      subst heq
      exact hη.2 j b' hb'
    · cases h
  | .dictionary d b0 g0, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Bool.and_eq_true] at h
    obtain ⟨hv, heq, hd⟩ := h
    have hv' : d.toVal = .var j := by
      cases d with
      | «local» i => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | clause s i depth => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv ⊢; omega
      | impl _ _ _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
      | super _ _ => simp [CheckArguments.valueEq, DictEv.toVal, Val.rename] at hv
    have hb0 : b0.Support (· ∈ q.atoms) := hg.2.1
    rw [Ty.shiftV_zero] at heq
    have heq' := (CheckCompare.rawTyEq_spec hb0 hb).mp heq
    subst heq'
    exact CheckOpenArguments.dict_var_math_open hv' hctx hη hb0 hd
  | .refine base pred s proof g, path, b, hb, hg, h => by
    simp only [CheckOpenArguments.arg, Val.toTerm?, Bool.and_eq_true] at h
    obtain ⟨heq, hin, -, -, -, hpf, -⟩ := h
    have hbase : (Ty.refined base pred).Support (· ∈ q.atoms) := hg.1
    have heq := (CheckCompare.rawTyEq_spec hbase hb).mp heq
    subst heq
    have ih := CheckOpenArguments.arg_var_math_self_open hr hctx hη hΦ g (path ++ [0]) base hg.1 hg.2 hin
    rw [hr] at hpf
    have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη hΦ
    rw [Pred.interpret_open] at hgoal
    have hv : (Term.var j).interpret ι η = η j := by simp [Term.interpret]
    rw [← hv] at ih ⊢
    exact MathMeaning.subst_refined_iff.mpr ⟨ih, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  | .const, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .con, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .conFields _ _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h
  | .list _, _, _, _, _, h => by simp [CheckOpenArguments.arg] at h

/-- 変数の列の値の検査の数学の意味（深さが 0 で、辞書を検査する文脈が同じ文脈の場合）（開いた経路の実引数の検査の版）。 -/
theorem CheckOpenArguments.valsTys_vars_math_self_open {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {builtinSource : Check.BuiltinSource} {sat : CheckArguments.SatDec}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {limit : Nat} {η : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι D.core) (hctx : CheckFormation.CtxSupport q.atoms Γ)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (js : List Nat) → (as : List Ty) → (gs : List CheckArguments.ElemGuide) → (path : List Nat) →
    (∀ a ∈ as, a.Support (· ∈ q.atoms)) → CheckArguments.ElemGuidesSupport q.atoms gs →
    CheckOpenArguments.valsTys q D builtinSource sat C Γ 0 Γ Φ limit path (js.map Val.var) as gs = true →
    MathMeanings cons ι η (as.map (·.subst ts [])) (js.map η)
  | [], [], [], _, _, _, _ => .nil
  | j :: js, a :: as, .mk b g c :: gs, path, has, hgs, h => by
    simp only [List.map_cons, CheckOpenArguments.valsTys, Bool.and_eq_true] at h
    obtain ⟨-, harg, hle, hrest⟩ := h
    obtain ⟨⟨hb, hg, hc⟩, hgs⟩ := hgs
    have hm := CheckOpenArguments.arg_var_math_self_open (cons := cons) (ts := ts) hr hctx hη hΦ g _ b hb hg harg
    rw [hr] at hle
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hb (has a (by simp)) hc hle hη hΦ _ hm
    exact .cons hm' (CheckOpenArguments.valsTys_vars_math_self_open hr hD hctx hη hΦ js as gs _
      (fun a' ha' => has a' (by simp [ha'])) hgs hrest)
  | [], [], _ :: _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | [], _ :: _, _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, [], _, _, _, _, h => by simp [CheckOpenArguments.valsTys] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [CheckOpenArguments.valsTys] at h

/-- record の更新（`E_RecordUpdate`）の検査の意味: 元の値が構成子 `c` の観測 `fs` で data の型の意味を満たし、書いた順の
観測の列 `os` が案内の型の列の意味を満たせば、書いた位置を `os` に、書かない位置を `fs` の欄にした構成子の値は、検査の型の
意味を満たす（開いた経路の検査器の版）。 -/
theorem CheckOpen.checkExprAt_recordUpdate_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {c : ConName} {us : List Ty} {n : Nat} {positions : List Nat} {base : Expr}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gb ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : CheckOpen.checkExprAt q rows Δ C Γ Φ R p path (.recordUpdate c us n positions base args) a ε
      (.node .E_RecordUpdate hh [gb, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ cd, q.D.cons c = some cd ∧
      CheckOpen.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) base (Ty.data cd.data us) ε gb = true ∧
      CheckOpen.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (fs os : List (Option Observation)) (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeaning cons ι ηΓ ((Ty.data cd.data us).subst ts []) (some (.dataValue c fs)) →
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) os →
        interpretSlots ι' η' xs = recordUpdateFields n positions os fs →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [CheckOpen.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i cd hcd
    split at hc
    · rename_i δ hδ
      simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨heqa, ⟨hlen, hn⟩, -, hbase, hty, hvt, -, hwf, -, hpos⟩ := hc
      refine ⟨cd, hcd, hbase, hty, fun fs os ι' η' xs hm hms hxs => ?_⟩
      have hsrc : (Ty.data cd.data us).Support (· ∈ q.formation.atoms) := by simpa [Ty.Support] using hus
      have hl : os.length = (hh.tys 0).length := hms.length_eq.trans (by simp)
      have hpl : positions.length = os.length := by
        rw [hl]; exact (recordUpdatePositionsOkB_iff.mp hpos).2.2.2
      have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
      have hfsup := hsound.fields c cd hcd
      have hw : ∀ f ∈ cd.args, f.WF 0 cd.ntys 0 := by
        intro f hf
        have h1 := List.all_eq_true.mp hwf f hf
        exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp hfsup f hf) h1
      -- 元の値と書いた欄の値を積んだ環境
      have hms1 : MathMeanings cons ι ηΓ ((Ty.data cd.data us :: hh.tys 0).map (·.subst ts []))
          (some (.dataValue c fs) :: os) := .cons hm hms
      have hη1 := ObservationEnvModel.MathCtxSubst.bindParams hη hms1
      have hlen1 : (some (Observation.dataValue c fs) :: os).length = (hh.tys 0).length + 1 := by simp [hl]
      have hδ' : CheckPatterns.altsTy q.formation q.D.core
          [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data us).shiftV (some (Observation.dataValue c fs) :: os).length 0) = some δ := by
        rw [hlen1]; exact hδ
      have hδm := Check.recordUpdate_keptMeanings_shift hcons hsound hcd hus hη.1 _ hδ' hm
      have hη2 := ObservationEnvModel.MathCtxSubst.bindParams hη1 hδm
      have hkl : (recordKeptFields n positions fs).length = δ.length := hδm.length_eq.trans (by simp)
      have hΦ1 := liftMany_interpret_bindArgs hΦ (some (.dataValue c fs) :: os)
      rw [hlen1] at hΦ1
      have hΦ2 := liftMany_interpret_bindArgs hΦ1 (recordKeptFields n positions fs)
      rw [hkl] at hΦ2
      have hδs : ∀ b ∈ δ, b.Support (· ∈ q.formation.atoms) :=
        Ty.SupportList.iff.mp (CheckPatterns.altsTy_support hsound
          ((Ty.support_shiftV_iff _ _ _ _).mpr hsrc) hδ)
      have hctx2 := CheckFormation.CtxSupport.bindParams
        (CheckFormation.CtxSupport.bindParams hctx (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hsrc
          · exact htys b hb)) hδs
      have hsh : Ty.SupportList (· ∈ q.formation.atoms)
          (shiftTs ((hh.tys 0).length + 1 + δ.length) us) := Check.types_support_shift hus _
      have hfs : ∀ f ∈ cd.args.map
          (CheckFormation.substTy q.formation (shiftTs ((hh.tys 0).length + 1 + δ.length) us) []),
          f.Support (· ∈ q.formation.atoms) := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        exact CheckFormation.substTy_support (Ty.SupportList.iff.mp hfsup f0 hf0) hsh (by simp)
      have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
        unfold Check.Hints.args
        cases h0 : hh.arguments[0]? with
        | none => simp [CheckArguments.ElemGuidesSupport]
        | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
      unfold CheckOpen.valsTys at hvt
      rw [recordUpdateValues_boundVars, recordUpdatePattern_binders c n positions fs] at hvt
      have hm2 := CheckOpenArguments.valsTys_vars_math_self_open (cons := cons) (ts := ts) hr hD hctx2 hη2 hΦ2 _ _ _ _
        hfs hga hvt
      rw [← hl, recordUpdateIndices_bindArgs _ _ os fs n positions hpl, ← hxs, List.map_map] at hm2
      have hsh' : Ty.SupportList (· ∈ q.formation.atoms) (shiftTs (os.length + 1 + δ.length) us) :=
        Check.types_support_shift hus _
      have hX : ∀ i, ((ηΓ.bindArgs (some (Observation.dataValue c fs) :: os)).bindArgs
          (recordKeptFields n positions fs)) (shiftIndex (os.length + 1 + δ.length) 0 i) = ηΓ i := by
        intro i
        rw [show os.length + 1 + δ.length =
          (some (Observation.dataValue c fs) :: os).length + (recordKeptFields n positions fs).length by
            simp [hkl]]
        exact ObservationEnvModel.bindArgs_bindArgs_shift_zero _ _ _ i
      have hm3 : MathMeanings cons ι ηΓ (cd.args.map (·.subst (us.map (·.subst ts [])) []))
          (interpretSlots ι' η' xs) := by
        refine MathMeanings.map_imp cd.args hm2 (fun f hf o hmo => ?_)
        have hfS := Ty.SupportList.iff.mp hfsup f hf
        simp only [Function.comp] at hmo
        rw [CheckFormation.substTy_eq hfS hsh' (by simp), subst_shiftTs_eq_shiftV (hw f hf),
          Ty.subst_shiftV_closed hη.1] at hmo
        have hmo' := hmo.unshiftV hX rfl
        rwa [Ty.subst_subst_typeArgs_of_support (hw f hf) (by omega) hfS ts] at hmo'
      have hdat : a = .data cd.data us :=
        ((CheckCompare.rawTyEq_spec hsrc ha).mp heqa).symm
      rw [hdat, Ty.subst_data_map]
      exact MathMeaning.dataValue_interpret ι' η' (by rw [hcons]; exact hcd) rfl (by simp; omega) hw hm3
    · simp at hc
  · simp at hc

end
end Benitoite.Release.Refinement.Surface
