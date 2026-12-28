import Benitoite.Release.Refinement.MathReadingConstructors

/-! # パイプの構成子とリストのリテラルの、数学の意味の部品

右辺が構成子のパイプ（`E_PipeConCall`。`x |> Pair(y)`、`E_PipeConValue`。`x |> Some`）とリストのリテラル（`E_List`・
`E_ListRefined`。`[x, y]`）の腕を、構成子の呼出しの腕（`Expr.MathMeaningAtIn.conCall`）と同じ形で閉じる。

- パイプの構成子: 左辺を先頭の引数とする構成子の値の検査は、構成子の呼出しと同じ形の `valsTys` を、左辺の型を先頭に
  足した型の列で照らす。構成子の値の読み（`Check.conValsTys_math`）をその型の列に当てる
  （`Check.checkExprAt_pipeConCall_math`・`Check.checkExprAt_pipeConValue_math`）。写しは、左辺と引数の写しの値の項を欄に
  並べた構成子の値の項である。パイプは値を持たない（`Expr.valueOf?` が none）ので、篩の導入の層は検査の結果だけから得る。
- リストのリテラル: 要素の列を案内の型の列で検査し、束縛した変数の列が要素の型を満たすことを照らす。束縛の環境で読んだ
  要素の型の意味から、要素の観測が要素の型の意味を満たすことを得る（`Check.checkExprAt_list_math`）。篩を持つリストは、
  束縛した変数のリストを自己に開いた述語の証明書を、束縛の環境で読む（`Check.checkExprAt_listRefined_math`。
  `Pred.interpret_liftRef_bindArgs`・`interpretSlots_toTermSlots_boundVars`）。写しは、要素の写しの値の項を並べたリストの
  値の項である（`reflectListBuild_eq`）。
- 腕: `Expr.MathMeaningAtIn.pipeConCall`・`Expr.MathMeaningAtIn.pipeConValue`・`Expr.MathMeaningAtIn.list`。 -/
namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}

/-- 右辺が構成子の呼出しのパイプ（`E_PipeConCall`）の検査の意味: 左辺と引数の列の検査と、左辺と引数の観測の列が型の列の
意味を満たせば構成子の値が検査の型の意味を満たすこと。 -/
theorem Check.checkExprAt_pipeConCall_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} {a : Ty} {ε : Eff}
    {hh : Check.Hints} {gl ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conCall c us args)) a ε
      (.node .E_PipeConCall hh [gl, ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 1) args (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.ty 0 :: hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hty, hvt⟩ := hc
    refine ⟨hcl, hty, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) (hh.ty 0 :: hh.tys 0) :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hhs.ty 0
        · exact Ty.SupportList.iff.mp (hhs.tys 0) b hb
    rw [← boundVars_succ] at hvt
    exact Check.conValsTys_math (tys := hh.ty 0 :: hh.tys 0) hr hD hcons hsound hcd (hrows cd hcd) hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

/-- 右辺が構成子の値のパイプ（`E_PipeConValue`）の検査の意味: 左辺の検査と、左辺の観測が型の意味を満たせば構成子の値が
検査の型の意味を満たすこと。 -/
theorem Check.checkExprAt_pipeConValue_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gl : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (hus : Ty.SupportList (· ∈ q.formation.atoms) us) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.pipe l (.conValue c us names ps)) a ε
      (.node .E_PipeConValue hh [gl]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkExprAt q rows Δ C Γ Φ R .other (Check.child path 0) l (hh.ty 0) ε gl = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ([hh.ty 0].map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.dataValue c xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i _ cd hcd
    simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hc
    obtain ⟨heqa, hn, -, hwf, -, hcl, hvt⟩ := hc
    refine ⟨hcl, ?_⟩
    have htys : Ty.SupportList (· ∈ q.formation.atoms) [hh.ty 0] :=
      Ty.SupportList.iff.mpr fun b hb => by
        rcases List.mem_singleton.mp hb with rfl
        exact hhs.ty 0
    have hbv : ([Val.var 0] : List Val) = boundVars [hh.ty 0].length := rfl
    rw [hbv] at hvt
    exact Check.conValsTys_math (tys := [hh.ty 0]) hr hD hcons hsound hcd (hrows cd hcd) hctx hhs htys
      hus ha heqa hn hwf hvt hη hΦ
  · simp at hc

set_option maxHeartbeats 4000000 in
/-- 右辺が構成子の呼出しのパイプ（`x |> Pair(y)` の形。`E_PipeConCall`）: 左辺と引数の式の言明から、パイプの式の言明を
得る。写しは左辺と引数の写しの値の項を欄に並べた構成子の値の項で、左辺と引数の観測の列は型の列の意味を満たす。 -/
theorem Expr.MathMeaningAtIn.pipeConCall {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {args : Exprs}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.pipe l (.conCall c us args)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.conCall c us args)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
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
      Check.checkExprAt_pipeConCall_math hr hD hcons hsound hrows hctx hhs hus ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ] at hol hos
    have hml := ihl (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_flatMap (fun _ hm => hm) ol List.mem_cons_self) (by reflect_cov_child)
    have hall := Exprs.reflectCasesList?_types_mathMeaning args ih (Check.child path' 1) (hh.tys 0) ε ga os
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
左辺の写しの値の項を欄に置いた構成子の値の項である。 -/
theorem Expr.MathMeaningAtIn.pipeConValue {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {l : Expr} {c : ConName} {us : List Ty} {names : List String}
    {ps : List Ty} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hsound : CheckFormation.Input.Sound q.formation q.D.core)
    (hrows : ∀ cd, q.D.cons c = some cd → ∀ f ∈ cd.args, f.RowsIn (· < 0))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hes : Check.ExprSupport q (.pipe l (.conValue c us names ps)))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ihl : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.conValue c us names ps)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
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
    obtain ⟨hcl, hmean⟩ := Check.checkExprAt_pipeConValue_math hr hD hcons hsound hrows hctx hhs hus ha hc hη hΦ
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

/-- リストの型に型引数を代入した型は、要素の型に代入したリストの型である。 -/
theorem Ty.subst_list (a : Ty) (ts : List Ty) : (Ty.list a).subst ts [] = .list (a.subst ts []) := by
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.rawBind, Ty.norm]

/-- 同じ型を並べた型の列の意味を満たす観測の列の各観測は、その型の意味を満たす。 -/
theorem MathMeanings.replicate_mem {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {A : Ty} : {n : Nat} → {os : List (Option Observation)} → MathMeanings cons ι η (List.replicate n A) os →
    ∀ o ∈ os, MathMeaning cons ι η A o
  | 0, [], _, _, ho => by cases ho
  | n + 1, o :: os, .cons h hs, o', ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h
    · exact MathMeanings.replicate_mem hs o' ho

/-- リストのリテラル（`E_List`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせばリストの値が検査の
型の意味を満たすこと。要素の列は、案内の型の列 `as` を依存列に束縛した文脈で、束縛した変数の列が要素の型を満たす
（`valsTys`）。 -/
theorem Check.checkExprAt_list_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_List hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨heqa, -, hty, hvt⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .list t :=
    ((CheckCompare.rawTyEq_spec (by simpa [Ty.Support] using ht) ha).mp heqa).symm
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : (interpretSlots ι' η' xs).length = (hh.tys 0).length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hfs : ∀ f ∈ List.replicate (hh.tys 0).length (t.shiftV (hh.tys 0).length 0),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    rw [List.eq_of_mem_replicate hf]
    exact (Ty.support_shiftV_iff _ _ _ _).mpr ht
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  unfold Check.valsTys boundVars at hvt
  have hm := CheckArguments.valsTys_vars_math (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hbv, List.map_replicate] at hm
  rw [hlist, Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

/-- 束縛の数だけずらした篩の述語を、束縛した観測を前に置き自己を置いた環境で読む値は、元の述語を元の環境に自己を置いて
読む値である。 -/
theorem Pred.interpret_liftRef_bindArgs (ι : SymbolModel) (η : ObservationEnvModel) (os : List (Option Observation))
    (X : Option Observation) (p : Pred) :
    (liftRef os.length p).interpret ι ((η.bindArgs os).withSelf X) = p.interpret ι (η.withSelf X) := by
  unfold liftRef
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun i => rfl) p)]
  congr 1
  funext j
  cases j with
  | zero => simp [ObservationEnv.imageModel, Term.interpret, ObservationEnvModel.withSelf]
  | succ j =>
    have h := ObservationEnvModel.bindArgs_shift η os j
    simp only [shiftIndex, Nat.not_lt_zero, ↓reduceIte] at h
    simp [ObservationEnv.imageModel, Term.interpret, ObservationEnvModel.withSelf, Nat.add_right_comm, h]

/-- 束縛した変数の列の項の欄は、環境の変数の観測の列に読める。 -/
theorem interpretSlots_toTermSlots_boundVars (ι : SymbolModel) (η : ObservationEnvModel) (n : Nat) :
    interpretSlots ι η (Val.toTermSlots (boundVars n)) = (List.range n).reverse.map η := by
  rw [Val.toTermSlots_eq_map]
  unfold boundVars
  generalize (List.range n).reverse = L
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, Val.toTerm?, interpretSlots] at ih ⊢
    rw [ih]
    rfl

/-- 篩を持つリストのリテラル（`E_ListRefined`）の検査の意味: 要素の列の検査と、要素の観測の列が型の列の意味を満たせば
リストの値が検査の型の意味を満たすこと。篩の述語は、束縛した要素の変数のリストを自己に開いた述語の証明書から得る。 -/
theorem Check.checkExprAt_listRefined_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {t : Ty} {es : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {ga : Check.Guide}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hhs : hh.Support q.formation.atoms)
    (ht : t.Support (· ∈ q.formation.atoms)) (ha : a.Support (· ∈ q.formation.atoms))
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.list t es) a ε (.node .E_ListRefined hh [ga]) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) es (hh.tys 0) ε ga = true ∧
      ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
        MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
        MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Check.allChecks, Bool.and_eq_true, Bool.and_true] at hc
  obtain ⟨heqa, -, hty, hvt, hpf⟩ := hc
  refine ⟨hty, fun ι' η' xs hms => ?_⟩
  have hlist : a = .refined (.list t) (hh.pred 0) :=
    ((CheckCompare.rawTyEq_spec (show (Ty.refined (.list t) (hh.pred 0)).Support (· ∈ q.formation.atoms) from
      by simpa [Ty.Support] using ht) ha).mp heqa).symm
  have htys : ∀ b ∈ hh.tys 0, b.Support (· ∈ q.formation.atoms) := Ty.SupportList.iff.mp (hhs.tys 0)
  have hl : (interpretSlots ι' η' xs).length = (hh.tys 0).length := by simpa using hms.length_eq
  have hη' := ObservationEnvModel.MathCtxSubst.bindParams hη hms
  have hΦ' := liftMany_interpret_bindArgs hΦ (interpretSlots ι' η' xs)
  rw [hl] at hΦ'
  have hctx' := CheckFormation.CtxSupport.bindParams hctx htys
  have hfs : ∀ f ∈ List.replicate (hh.tys 0).length (t.shiftV (hh.tys 0).length 0),
      f.Support (· ∈ q.formation.atoms) := by
    intro f hf
    rw [List.eq_of_mem_replicate hf]
    exact (Ty.support_shiftV_iff _ _ _ _).mpr ht
  have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
    unfold Check.Hints.args
    cases h0 : hh.arguments[0]? with
    | none => simp [CheckArguments.ElemGuidesSupport]
    | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
  have hbv : (List.range (hh.tys 0).length).reverse.map (ηΓ.bindArgs (interpretSlots ι' η' xs)) =
      interpretSlots ι' η' xs := by
    rw [← hl]
    exact boundVars_bindArgs _ _
  rw [hr] at hpf
  have hgoal := LogicCertificate.checkAt_math_holds_subst hpf hη' hΦ'
  rw [Pred.interpret_open, ← hl, Pred.interpret_liftRef_bindArgs] at hgoal
  have hlv : (Term.listValue (Val.toTermSlots (boundVars (interpretSlots ι' η' xs).length))).interpret ι
      (ηΓ.bindArgs (interpretSlots ι' η' xs)) = (Term.listValue xs).interpret ι' η' := by
    simp only [Term.interpret]
    rw [interpretSlots_toTermSlots_boundVars, boundVars_bindArgs]
  rw [hlv] at hgoal
  unfold Check.valsTys boundVars at hvt
  have hm := CheckArguments.valsTys_vars_math (cons := cons) (ts := ts) hr hD hctx' hη' hΦ'
    ((List.range (hh.tys 0).length).reverse) _ _ _ (fun j hj => by simpa using hj) hfs hga (by simpa using hvt)
  rw [hbv, List.map_replicate] at hm
  rw [hlist]
  refine MathMeaning.subst_refined_iff.mpr ⟨?_, (Pred.interpret_conjuncts _ _).mp hgoal⟩
  rw [Ty.subst_list]
  refine MathMeaning.listValue_interpret ι' η' fun x hx => ?_
  have hmo := MathMeanings.replicate_mem hm x hx
  rw [Ty.subst_shiftV_closed hη.1, ← hl] at hmo
  exact hmo.unshiftV (ObservationEnvModel.bindArgs_shift ηΓ _) rfl

/-- リストの写しの組み立て（要素の写しの値の型が全て要素の型の消去で、値が型に合い、要素の型の名前が写しの範囲にあるとき、
要素の写しの値の項を並べたリストの値の項）: 組み立てが値を返せば、その値はリストの値の項と要素の型の消去のリストである。 -/
theorem reflectListBuild_eq {E : ReflectTermEnv} {a : Ty} {xs : List ReflectValue}
    {v : ReflectValue}
    (h : (if xs.all (·.2 == a.erase) && xs.all ReflectValue.Fits && E.tysScoped [a] then
      some (some (Term.listValue (xs.map Prod.fst)), ErasedTy.list a.erase) else none) = some v) :
    v = (some (Term.listValue (xs.map Prod.fst)), ErasedTy.list a.erase) := by
  split at h
  · exact (Option.some.inj h).symm
  · cases h

set_option maxHeartbeats 4000000 in
/-- リストのリテラル（`[x, y]` の形。`E_List`・`E_ListRefined`）: 要素の式の言明から、リストの式の言明を得る。写しは要素の
写しの値の項を並べたリストの値の項で、要素の観測は案内の型の列の意味を満たす（`Check.checkExprAt_list_math`・
`Check.checkExprAt_listRefined_math`）。リストのリテラルは値を持たない（`Expr.valueOf?` が none）ので、篩の導入の層は
検査の結果だけから得る。 -/
theorem Expr.MathMeaningAtIn.list {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {path : List Pred} {t : Ty} {es : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hes : Check.ExprSupport q (.list t es))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : ∀ e ∈ es.reflectList, Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.list t es) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_list B t es)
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
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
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
        Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path' 0) es (hh.tys 0) ε ga = true ∧
          ∀ (ι' : SymbolModel) (η' : ObservationEnvModel) (xs : List (Option Term)),
            MathMeanings cons ι ηΓ ((hh.tys 0).map (·.subst ts [])) (interpretSlots ι' η' xs) →
            MathMeaning cons ι ηΓ (a.subst ts []) ((Term.listValue xs).interpret ι' η') := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact Check.checkExprAt_list_math hr hD hctx hhs ht ha hc hη hΦ
      · exact Check.checkExprAt_listRefined_math hr hD hctx hhs ht ha hc hη hΦ
    simp only [reflectChild, List.getElem?_cons_zero, Option.getD_some] at hos
    have hall := Exprs.reflectCasesList?_types_mathMeaning es ih (Check.child path' 0) (hh.tys 0) ε ga os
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

end

end Benitoite.Release.Refinement.Surface
