import Benitoite.Release.Refinement.MathReadingFieldValues

/-! # 構成子の判定の関数の呼出しとパイプの数学の読み

構成子の判定の関数（写しの環境で `B.testerOf f = some c`、`@reflect` の関数でない）の呼出しの写しは、引数の写しの値の項
`t` についての述語 `constructorIs t c` である（`reflectCallOut?` の判定の関数の分岐）。型付けの宣言は、写しの環境と型付けの
入力の対応（`ReflectInputsAgree.testers`）から、構成子 `c` の判定の関数の宣言 `testerDecl c cd` である。その結果の型は
篩 `testerPred c` を持つ真偽値の型で、篩は「結果が真であることと、引数の構成子が `c` であることが一致する」を言う。

- 依存列に引数を束縛する規則（評価する引数の直接の呼出し `E_CallDirect`、右辺が名前のパイプ `E_PipeApplyDirect`、右辺が
  引数の無い呼出しのパイプ `E_PipeCallDirect`）では、宣言の結果の型を束縛した変数（`.var 0`）で読む
  （`funRetTyAt_tester`）。述語の真偽の値は、どの引数の観測でも篩を満たす（`testerRet_meaning`。引数の型の意味は文脈の
  環境を伸ばすときにだけ使う）。包摂の証明書で検査の型の意味に移る（`Check.testerVals_math`）。
- 値だけの直接の呼出しの規則（`E_CallDirectValues`）では、宣言の結果の型を値の項で読む（`funRetTyAt_tester_value`）。

網羅性は要らない（判定の関数の篩は、構成子が `c` でない値も、偽の結果で満たす）。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 判定の関数の宣言の結果の型を、依存列に束縛した引数（`.var 0`）で読むと、宣言の結果の型そのものである。 -/
theorem funRetTyAt_tester {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {rs : List RangeExpr}
    {ts : List Ty} {es : List Eff} {r : Ty} (h : funRetTyAt q (testerDecl c cd) rs ts es 1 (.var 0) = some r) :
    r = .refined (.base .boolean) (testerPred c) := by
  unfold funRetTyAt at h
  cases rs <;>
    simp [testerDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, CheckFormation.instRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV,
      Ty.refineNorm, Ty.packRefinements, Ty.core, Ty.refinementPredicates,
      Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly,
      SubstEnv.up] at h <;>
    exact h.symm

/-- 判定の関数の宣言の結果の型を値 `w`（項 `u`）で読むと、篩の引数の位置に `u` を（自己の分だけずらして）置いた型である。 -/
theorem funRetTyAt_tester_value {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {rs : List RangeExpr}
    {ts : List Ty} {es : List Eff} {r : Ty} {w : Val} {u : Term} (hu : w.toTerm? = some u)
    (h : funRetTyAt q (testerDecl c cd) rs ts es 0 w = some r) :
    r = .refined (.base .boolean)
      (.or (.and (.compare .boolean .eq (.var 0) (.boolean true))
          (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c))
        (.and (.not (.compare .boolean .eq (.var 0) (.boolean true)))
          (.not (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c)))) := by
  unfold funRetTyAt at h
  cases rs <;>
    simp [testerDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, CheckFormation.instRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV, Ty.rawBind, Ty.normWith, Ty.shiftV,
      Ty.refineNorm, Ty.packRefinements, Ty.core, Ty.refinementPredicates, Pred.conjuncts, Pred.ofConjuncts, predBind,
      upValues, Tel.argumentsEnv, valEnv, typeEnvAt, SubstEnv.rangesOnly, SubstEnv.up, hu, testerPred] at h <;>
    exact h.symm

/-- 構成子の判定の述語の真偽の値を結果に置くと、判定の篩の形の述語は真である。 -/
theorem testerShape_interpret {ι : SymbolModel} {η : ObservationEnvModel} {c : ConName} {x : Term}
    (hx : ∀ o, x.interpret ι (η.withSelf o) = x.interpret ι (η.withSelf none)) :
    (Pred.or (.and (.compare .boolean .eq (.var 0) (.boolean true)) (.constructorIs x c))
        (.and (.not (.compare .boolean .eq (.var 0) (.boolean true))) (.not (.constructorIs x c)))).interpret ι
      (η.withSelf (some (.boolean ((Pred.constructorIs x c).interpret ι (η.withSelf none))))) = true := by
  have hc : (Pred.constructorIs x c).interpret ι
      (η.withSelf (some (.boolean ((Pred.constructorIs x c).interpret ι (η.withSelf none))))) =
      (Pred.constructorIs x c).interpret ι (η.withSelf none) := by
    simp only [Pred.interpret, Pred.atomValue, observeAs, hx]
  generalize hb : (Pred.constructorIs x c).interpret ι (η.withSelf none) = b at hc ⊢
  have hcmp : (Pred.compare .boolean .eq (.var 0) (.boolean true)).interpret ι (η.withSelf (some (.boolean b))) =
      b := by
    cases b <;> simp [Pred.interpret, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf, Observation.compare, Observation.sort, Comparison.fromEqLt]
  have hor : ∀ (p r : Pred) (env : ObservationEnvModel),
      (Pred.or (.and p r) (.and (.not p) (.not r))).interpret ι env =
        (p.interpret ι env && r.interpret ι env || !p.interpret ι env && !r.interpret ι env) := fun _ _ _ => rfl
  rw [hor, hcmp, hc]
  cases b <;> rfl

/-- 判定の関数の宣言の結果の型の意味: 引数（番号 0）の構成子の判定の真偽の値は、結果の型の意味を満たす。 -/
theorem testerRet_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} (c : ConName) (η : ObservationEnvModel)
    (us : List Ty) :
    MathMeaning cons ι η ((Ty.refined (.base .boolean) (testerPred c)).subst us [])
      (some (.boolean ((Pred.constructorIs (.var 0) c).interpret ι η))) := by
  refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.boolean_value (ι := ι) (ts := us) _, ?_⟩
  intro p hp
  simp only [testerPred, Pred.conjuncts, List.mem_singleton] at hp
  subst hp
  have he : (Pred.constructorIs (.var 1) c).interpret ι (η.withSelf none) =
      (Pred.constructorIs (.var 0) c).interpret ι η := by
    simp [Pred.interpret, Pred.atomValue, observeAs, Term.interpret,
      ObservationEnvModel.withSelf]
  have h := testerShape_interpret (ι := ι) (η := η) (c := c) (x := .var 1)
    (fun o => by simp [Term.interpret, ObservationEnvModel.withSelf])
  rw [he] at h
  exact h

/-- 値で読んだ判定の関数の宣言の結果の型の意味: 値の項 `u` の構成子の判定の真偽の値は、結果の型の意味を満たす。 -/
theorem testerRet_value_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} (c : ConName)
    (η : ObservationEnvModel) (us : List Ty) (u : Term) :
    MathMeaning cons ι η ((Ty.refined (.base .boolean)
      (.or (.and (.compare .boolean .eq (.var 0) (.boolean true))
          (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c))
        (.and (.not (.compare .boolean .eq (.var 0) (.boolean true)))
          (.not (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c))))).subst us [])
      (some (.boolean ((Pred.constructorIs u c).interpret ι η))) := by
  refine MathMeaning.subst_refined_iff.mpr ⟨MathMeaning.boolean_value (ι := ι) (ts := us) _, ?_⟩
  intro p hp
  simp only [Pred.conjuncts, List.mem_singleton] at hp
  subst hp
  have he : (Pred.constructorIs (termBind (fun j => some (.var (j + 1))) u) c).interpret ι (η.withSelf none) =
      (Pred.constructorIs u c).interpret ι η := by
    simp only [Pred.interpret, Pred.atomValue, observeAs, Term.interpret_succ_withSelf]
  have h := testerShape_interpret (ι := ι) (η := η) (c := c) (x := termBind (fun j => some (.var (j + 1))) u)
    (fun o => by rw [Term.interpret_succ_withSelf, Term.interpret_succ_withSelf])
  rw [he] at h
  exact h

/-- 判定の関数の宣言の結果の型は支持を持つ。 -/
theorem testerRet_support (A : Atom → Prop) (c : ConName) :
    (Ty.refined (.base .boolean) (testerPred c)).Support A := by
  simp [Ty.Support]

/-- 判定の関数の宣言の結果の型を値の項で読んだ型も、支持を持つ。 -/
theorem testerRet_value_support (A : Atom → Prop) (c : ConName) (u : Term) :
    (Ty.refined (.base .boolean)
      (.or (.and (.compare .boolean .eq (.var 0) (.boolean true))
          (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c))
        (.and (.not (.compare .boolean .eq (.var 0) (.boolean true)))
          (.not (.constructorIs (termBind (fun j => some (.var (j + 1))) u) c))))).Support A := by
  simp [Ty.Support]

/-- 構成子の判定の述語を、引数の項の解釈を自己に置いた環境の番号 0 で読む値は、項で読む値である。 -/
theorem constructorIs_interpret_self {ι : SymbolModel} {η η' : ObservationEnvModel} (c : ConName) (t : Term) :
    (Pred.constructorIs (.var 0) c).interpret ι (η'.withSelf (t.interpret ι η)) =
      (Pred.constructorIs t c).interpret ι η := by
  simp [Pred.interpret, Pred.atomValue, observeAs, Term.interpret,
    ObservationEnvModel.withSelf]

/-- 依存列に引数を束縛する規則での、判定の関数の呼出しの数学の読みの検査の成功: 引数の観測 `o` が引数の型 `lt` の意味を
満たせば、`o` の構成子の判定の真偽の値は検査の型の意味を満たす（直接の呼出しとパイプの規則に共通）。 -/
theorem Check.testerVals_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {ts' : List Ty} {es : List Eff}
    {rs : List RangeExpr} {a lt rt : Ty} {hh : Check.Hints} {c : ConName} {cd : ConDecl}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hrt : rt.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ 1 (bindParams Γ [lt]) (liftMany 1 Φ) path [.var 0]
      (Tel.shiftV 1 0 (CheckFormation.instTel q.formation
        (CheckArguments.functionRangeTel q.formation rs (testerDecl c cd).tel) ts' es)) rt (hh.eff 0) hh 0 = true)
    (hsub : Check.subtype q (bindParams Γ [lt]) (liftMany 1 Φ) hh 0 rt (a.shiftV 1 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
      MathMeaning cons ι ηΓ (a.subst ts [])
        (some (.boolean ((Pred.constructorIs (.var 0) c).interpret ι (ηΓ.withSelf o)))) := by
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c1, a', e', path'', hT, -, -, -, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : funRetTyAt q.formation (testerDecl c cd) rs ts' es 1 (.var 0) = some a' := by
    simp only [funRetTyAt, hT, hbind]
  have ha' := funRetTyAt_tester hat
  subst ha'
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  intro o hm
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) := hη.extend hm
  have hval := testerRet_meaning (cons := cons) (ι := ι) c (ηΓ.withSelf o) ts
  have hty' : Ty.refined (.base .boolean) (testerPred c) = rt :=
    (CheckCompare.rawTyEq_spec (testerRet_support _ c) hrt).mp heq
  rw [hty'] at hval
  simp only [Check.subtype, hr] at hsub
  have ha' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have hm' := LeCertificate.checkAs_math_transfer_subst hD hrt ha' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
  exact MathMeaning.unshift_withSelf_subst hη.1 hm'

/-- 判定の関数の写しの述語は、一つの観測を持つ引数の項 `t` についての `constructorIs t c` である。 -/
theorem reflectTesterPred_eq {c : ConName} {positions : List Nat} {xs : List ReflectValue} {P : Pred}
    (h : (match xs with
      | [(some t, _)] => if positions == [0] then some (Pred.constructorIs t c) else none
      | _ => none) = some P) : ∃ t ty, xs = [(some t, ty)] ∧ P = .constructorIs t c := by
  split at h
  · rename_i t ty
    split at h
    · cases h
      exact ⟨t, ty, rfl, rfl⟩
    · cases h
  · cases h

/-- 判定の関数の写しの述語は、引数の項の呼出しの条件を保つ。 -/
theorem reflectTesterPred_callsAll {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond} {c : ConName}
    {positions : List Nat} {xs : List ReflectValue} {P : Pred}
    (h : (match xs with
      | [(some t, _)] => if positions == [0] then some (Pred.constructorIs t c) else none
      | _ => none) = some P)
    (hxs : ∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) : P.CallsAll ι η Q := by
  obtain ⟨t, ty, rfl, rfl⟩ := reflectTesterPred_eq h
  simp only [Pred.CallsAll, Pred.atomCallsAll]
  exact hxs _ List.mem_cons_self t rfl

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

set_option maxHeartbeats 4000000 in
/-- 一つの評価する引数の判定の関数の呼出し（`isC(f(x))` の形。`E_CallDirect`）: 引数の式の言明から、呼出しの式の言明を
得る。写しの述語の真偽の値は、引数の写しの場合の値の構成子の判定であり、宣言の結果の型の篩を満たす
（`Check.testerVals_math`）。宣言の対応は `ReflectInputsAgree.testers` から得る。 -/
theorem Expr.MathMeaningAtIn.callTester1 {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {c : ConName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hagree : ReflectInputsAgree q B E Renv)
    (htest : B.testerOf f = some c) (hev : e.argValueOf? = none)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, cd, -, hfd⟩ := hagree.testers f c htest
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨ga, t, ds, rfl, hhd, -, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
        unfold Check.head at hhd
        obtain ⟨rfl, rs, fd, hfd', rfl⟩ := CheckArguments.head_funName_tel_nil hhd
        rw [hfd] at hfd'
        cases hfd'
        have hevl : (Exprs.cons e .nil).evaluated = .cons e .nil := by simp [hev]
        rw [hevl] at hty
        obtain ⟨lt, as', hh1, ge1, gs1, has, hg1, hce1, hrest⟩ := Check.checkTypesAt_cons hty
        obtain rfl := Check.checkTypesAt_nil_tys hrest
        rw [has] at hty hv hsub
        have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
            recordFields [0].length [0] (argValues [lt].length (Exprs.cons e .nil).argPlan) (.const .unit) =
              [.var 0] := by
          simp [Exprs.argPlan, hev, argValues, argEvals, recordFields, fieldAt]
        rw [hvals] at hv
        simp only [List.length_singleton] at hv hsub
        have hfin := Check.testerVals_math hr hD ha hhs (hhs.ty 0) hv hsub hη hΦ
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        have hlts : lt.Support (· ∈ q.formation.atoms) := by
          have h1 := hhs.tys 0
          rw [has] at h1
          exact (Ty.SupportList.iff.mp h1) lt (by simp)
        obtain ⟨lt', as', hh1, ge1, gs1, has', rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
        simp only [List.cons.injEq] at has'
        obtain ⟨rfl, rfl⟩ := has'
        have hge1 : ge1.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hga
          exact hga.2.1
        have hch : (Check.Guide.node .Types_cons hh1 [ge1, gs1]).reflectChildren [.Types_cons, .Each_cons] 2 =
            some [ge1, gs1] := by rfl
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reflectChild,
          List.getElem?_cons_zero, Option.getD_some, hch, Option.bind_some, ReflectArgPlan.headOf,
          List.getElem?_cons_succ] at hos
        obtain ⟨oe, hoe, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        have hme := ih (Check.child (Check.child path' 0) 0) ge1 lt ε oe hlts hge1 hce hoe
          (hObs.of_sub (reflectCallOut?_obligations_sub hout oe (by simp)))
          (by reflect_cov_child [hev])
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombinePred_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hme .nil)
          (fun xs P hxs hP => reflectTesterPred_callsAll hP hxs) ?_ hcs
        intro xs P hx hP
        obtain ⟨t1, ty, rfl, rfl⟩ := reflectTesterPred_eq hP
        cases hx with
        | cons hx1 _ =>
        have hm := hfin _ (by simpa using hx1)
        rwa [constructorIs_interpret_self] at hm
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · unfold Exprs.reflectCasesList? at hos
    simp [hev, reflectChild, Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hos
  · cases hf
  · cases hf

set_option maxHeartbeats 4000000 in
/-- 一つの値の引数の判定の関数の呼出し（`isC(x)` の `x` が局所の変数や定数の形。`E_CallDirectValues`）: 局所の列の対応の
下で、呼出しの式の言明が成り立つ。結果の型は宣言の結果の型を値の項で読んだ型（`funRetTyAt_tester_value`）で、写しの
述語の真偽の値は、値の項の構成子の判定である。 -/
theorem Expr.MathMeaningAtIn.callTester1Value {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {c : ConName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hagree : ReflectInputsAgree q B E Renv)
    (htest : B.testerOf f = some c) {v : Val} (hev : e.argValueOf? = some v) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, cd, -, hfd⟩ := hagree.testers f c htest
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hnone := Check.checkExprAt_callDirect_callValues_none hc
        rw [hcv] at hnone
        cases hnone
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨gs0, hgs0⟩ := Option.isSome_iff_exists.mp hv'
    rcases Check.Guide.reflectChildren_eq_some hgs0 with hu | ⟨r, hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        obtain ⟨-, t, ds, vs, hhd, hcv', hvt, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
        rw [hcv] at hcv'
        cases hcv'
        unfold Check.head at hhd
        obtain ⟨rfl, rs, fd, hfd', rfl⟩ := CheckArguments.head_funName_tel_nil hhd
        rw [hfd] at hfd'
        cases hfd'
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c', a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hat : funRetTyAt q.formation (testerDecl c cd) rs ts' es 0 v = some a' := by
          simp only [funRetTyAt, Tel.shiftV_zero, hT, hbind]
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        have ha' := funRetTyAt_tester_value hu hat
        subst ha'
        have hfin : MathMeaning cons ι ηΓ (a.subst ts [])
            (some (.boolean ((Pred.constructorIs u c).interpret ι ηΓ))) := by
          have hval := testerRet_value_meaning (cons := cons) (ι := ι) c ηΓ ts u
          have hty' := (CheckCompare.rawTyEq_spec (testerRet_value_support _ c u) (hhs.ty 0)).mp heq
          rw [hty'] at hval
          simp only [Check.subtype, hr] at hsub
          exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hval
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombinePred_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil)
          (fun xs P hxs hP => reflectTesterPred_callsAll hP hxs) ?_ hcs
        intro xs P hx hP
        obtain ⟨t1, ty, rfl, rfl⟩ := reflectTesterPred_eq hP
        cases hx with
        | cons hx1 _ =>
        have hmo : t1.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
        have hpi : (Pred.constructorIs t1 c).interpret ι η = (Pred.constructorIs u c).interpret ι ηΓ := by
          simp only [Pred.interpret, Pred.atomValue, observeAs, hmo]
        rw [hpi]
        exact hfin
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf
  · cases hf

set_option maxHeartbeats 4000000 in
/-- 右辺が判定の関数の名前のパイプ（`l |> isC`。`E_PipeApplyDirect`）: 左辺の式の言明から、パイプの式の言明を得る。 -/
theorem Expr.MathMeaningAtIn.pipeTester {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {c : ConName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hagree : ReflectInputsAgree q B E Renv)
    (htest : B.testerOf f = some c) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  obtain ⟨hsig, cd, -, hfd⟩ := hagree.testers f c htest
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
    unfold Check.head at hhd
    obtain ⟨rfl, rs, fd, hfd', rfl⟩ := CheckArguments.head_funName_tel_nil hhd
    rw [hfd] at hfd'
    cases hfd'
    simp only [List.map_nil, List.nil_append] at hv
    have hfin := Check.testerVals_math hr hD ha hhs (hhs.ty 1) hv hsub hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombinePred_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil)
      (fun xs P hxs hP => reflectTesterPred_callsAll hP hxs) ?_ hcs
    intro xs P hx hP
    obtain ⟨t1, ty, rfl, rfl⟩ := reflectTesterPred_eq hP
    cases hx with
    | cons hx1 _ =>
    have hm := hfin _ (by simpa using hx1)
    rwa [constructorIs_interpret_self] at hm

set_option maxHeartbeats 4000000 in
/-- 右辺が引数の無い判定の関数の呼出しのパイプ（`l |> isC()`。`E_PipeCallDirect`）: 左辺の式の言明から、パイプの式の
言明を得る。 -/
theorem Expr.MathMeaningAtIn.pipeCallTester {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {c : ConName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hagree : ReflectInputsAgree q B E Renv)
    (htest : B.testerOf f = some c) {ηΓ : ObservationEnvModel}
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, cd, -, hfd⟩ := hagree.testers f c htest
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hnil : os = [] := by
    unfold Exprs.reflectCasesList? at hos
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos
    rfl
  subst hnil
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeCallDirectNil_vals hc
    unfold Check.head at hhd
    obtain ⟨rfl, rs, fd, hfd', rfl⟩ := CheckArguments.head_funName_tel_nil hhd
    rw [hfd] at hfd'
    cases hfd'
    simp only [List.map_nil, List.nil_append] at hv
    have hfin := Check.testerVals_math hr hD ha hhs (hhs.ty 1) hv hsub hη hΦ
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombinePred_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil)
      (fun xs P hxs hP => reflectTesterPred_callsAll hP hxs) ?_ hcs
    intro xs P hx hP
    obtain ⟨t1, ty, rfl, rfl⟩ := reflectTesterPred_eq hP
    cases hx with
    | cons hx1 _ =>
    have hm := hfin _ (by simpa using hx1)
    rwa [constructorIs_interpret_self] at hm

end

end Benitoite.Release.Refinement.Surface
