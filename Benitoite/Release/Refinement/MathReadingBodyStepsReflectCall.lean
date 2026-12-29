import Benitoite.Release.Refinement.MathReadingBodyStepsFields

/-! # 本体の帰納法の段: `@reflect` の関数の呼出しの段

値の引数の局所の参照と書いた型引数の整形式を呼出しの検査から出す補題と、`@reflect` の関数の呼出しの段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-! ### 値の引数の局所の参照を呼出しの検査から出す段 -/

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）から、値の引数の局所の参照が呼ぶ側の文脈で見えること。 -/
theorem Check.checkExprAt_callDirectValues_localsIn {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {a : Ty} {ε : Eff} {h : Check.Hints}
    {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call f labels positions args) a ε
      (.node .E_CallDirectValues h gs) = true) :
    ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hh hv
      simp only [Bool.and_eq_true, Check.allChecks, Bool.and_true, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, hvt, -⟩ := hc
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hperm
      have hpl := hperm.length_eq
      simp only [List.length_range] at hpl
      rw [← hpl] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      intro x hx v hxv
      have hm := mem_argValues_of_argValue 0 args x hx v hxv
      rw [hav] at hm
      have hid : (fun x : Nat => x + 0) = id := funext fun _ => rfl
      rw [hid, Val.rename_identity] at hm
      have hm' : v ∈ DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit) :=
        List.mem_append_right _ (mem_recordFields_of_mem hperm hcount hm)
      unfold Check.valsTel at hvt
      exact CheckArguments.valsTel_localsIn0 _ _ _ _ _ _ hvt v hm'
    · cases hc
  · cases hc

/-! ## 書いた型引数の整形式を呼出しの検査から出す段 -/

/-- 表の行の型パラメータの数は、定義の型パラメータの数である。 -/
theorem Program.reflectDefsWith_tparams_length {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (hl : (prog.reflectDefsWith formation guideOf U R choice).lookup f = some r) {dd : Def}
    (hd : prog.defs f = some dd) : r.tparams = dd.tparams.length := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  unfold Program.reflectDefRow? at hrow
  split at hrow
  · cases hrow
  · rw [hd, Option.bind_some] at hrow
    obtain ⟨sig, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨m, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨g, -, hrow⟩ := Option.bind_eq_some_iff.mp hrow
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp hrow
    rfl

/-- 名前付き関数の頭（辞書を持たない形）の検査の成功: 書いた型引数は型の注釈の検査に通る。 -/
theorem CheckArguments.head_funName_annotations {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    CheckFormation.annotations q D.core C Γ (path ++ [0]) ts = true := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, -, -, -, -, hsig⟩ := hok
      simp only [CheckFormation.signatureInstance, Bool.and_eq_true] at hsig
      exact hsig.1.2.1
    · cases h2

/-- 型の注釈の列の検査に通る型は、範囲の変数を持たず、型変数と値の変数は文脈の中を指す（`CheckFormation.wfTy`）。 -/
theorem CheckFormation.annotations_wfTy {q : CheckFormation.Input} {P : Refinement.Program} {C : TypeCtx} {Γ : Ctx} :
    (path : List Nat) → (as : List Ty) → CheckFormation.annotations q P C Γ path as = true →
    ∀ a ∈ as, CheckFormation.wfTy q 0 C.length Γ.length a = true
  | _, [], _, a, ha => by cases ha
  | path, b :: as, h, a, ha => by
    simp only [CheckFormation.annotations, CheckFormation.annotation, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1.1
    · exact CheckFormation.annotations_wfTy _ as h.2 a ha

/-- 名前付き関数の頭の検査の成功から、書いた型引数の整形式（範囲の変数なし、呼ぶ側の型パラメータと文脈の中）を得る。 -/
theorem Check.head_funName_typeArgsWF {q : Check.Input} {rows : List Bool} {C : TypeCtx} {Γ : Ctx} {path : List Nat}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {h : Check.Hints} {i : Nat} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hfd : q.D.funs f = some fd)
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (hhd : Check.head q rows C Γ path (.funName f ts' es xs) h i = some (t, ds)) :
    ∀ a ∈ ts', a.WF 0 C.length Γ.length := by
  unfold Check.head at hhd
  have hann := CheckArguments.head_funName_annotations hfd hhd
  intro a ha
  exact CheckFormation.wfTy_sound (Ty.SupportList.iff.mp has a ha) (CheckFormation.annotations_wfTy _ _ hann a ha)

/-- 書いた型引数が呼ぶ側の型パラメータの下で整形式で、型パラメータに当てる型が閉じていれば、当てて範囲の変数を消した型も
整形式である（型変数を持たない）。 -/
theorem typeArgs_subst_eraseRanges_wf {ts ts' : List Ty} {nt nv : Nat} (hts : ∀ t ∈ ts, t.WF 0 0 0)
    (hto : ∀ t ∈ ts, t.Ordinary) (hl : nt ≤ ts.length) (hw : ∀ a ∈ ts', a.WF 0 nt nv) :
    ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv := by
  intro a ha
  have hs : (a.subst ts []).WF 0 0 nv :=
    Ty.subst_wf ts [] (fun t ht => (hts t ht).weaken (Nat.le_refl 0) (Nat.zero_le nv))
      (by intro e he; cases he) hto a ((hw a ha).weaken hl (Nat.le_refl nv))
  exact Ty.wf_eraseRanges _ hs

/-- 呼出しの写しが成功する案内は、直接の呼出しの規則（`E_CallDirect`・`E_CallDirectValues`）の節点である（案内を剥いだ後）。 -/
theorem Check.call_funName_directGuide {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {o : ReflectSlotOut}
    (hgp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.call (.funName f ts' es xs) labels positions args) a ε g = true)
    (ho : (Expr.call (.funName f ts' es xs) labels positions args).reflectCases? B E path g = some o) :
    (∃ hh gs, g = .node .E_CallDirect hh gs) ∨ (∃ hh gs, g = .node .E_CallDirectValues hh gs) := by
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho
  rcases reflectCallGuide?_cases hgs with hdg | ⟨-, hsome, -⟩ | ⟨_, _, _, _, hf', -, -⟩ |
      ⟨_, _, _, _, _, hf', -, -⟩
  · rcases Check.Guide.reflectChildren_eq_some hdg with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inl ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hsome
    rcases Check.Guide.reflectChildren_eq_some hcs0 with hu | ⟨r, hh, hr', hn, -⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact .inr ⟨hh, _, rfl⟩
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf'
  · cases hf'

/-- 宣言のある関数の呼出しの言明は、値の引数の局所の参照が文脈の中を指すことと、書いた型引数を当てて範囲の変数を消した型が
整形式であること（値の変数は文脈の長さの下）を仮定して示せばよい。どちらも直接の呼出しの規則の検査から出る。 -/
theorem Expr.MathMeaningAtIn.of_callChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ) →
      (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
        E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
  · obtain ⟨ga, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_callDirect_vals hc
    exact H (Check.checkExprAt_callDirect_localsIn hc)
      (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o ha hg hc
      ho hObs hcvr
  · obtain ⟨-, t, ds, vs, hhd, -⟩ := Check.checkExprAt_callDirectValues_vals hc
    exact H (Check.checkExprAt_callDirectValues_localsIn hc)
      (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o ha hg hc
      ho hObs hcvr

/-- 右辺が宣言のある関数の名前のパイプの言明は、書いた型引数を当てて範囲の変数を消した型が整形式であることを仮定して
示せばよい（`E_PipeApplyDirect` の検査から出る）。 -/
theorem Expr.MathMeaningAtIn.of_pipeChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
    exact H (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o
      ha hg hc ho hObs hcvr

/-- 右辺が宣言のある関数の呼出しのパイプの言明は、書いた型引数を当てて範囲の変数を消した型が整形式であることを仮定して
示せばよい（`E_PipeCallDirect` の検査から出る）。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallChecked {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (hCl : C.length ≤ ts.length) (has : Ty.SupportList (· ∈ q.formation.atoms) ts')
    (H : (∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 Γ.length) →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ
        C Γ Φ R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have ho' := ho
  unfold Expr.reflectCases? at ho'
  obtain ⟨gs, hgs, -⟩ := Option.bind_eq_some_iff.mp ho'
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r, hh, hr', hn, -⟩
  · rw [hgp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hgp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨gl, ga, t, ds, rfl, hhd, -⟩ := Check.checkExprAt_pipeCallDirect_vals hc
    exact H (typeArgs_subst_eraseRanges_wf hts hto hCl (Check.head_funName_typeArgsWF hfd has hhd)) path' _ a ε o
      ha hg hc ho hObs hcvr

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## `@reflect` の関数の呼出しの段

`@reflect` の関数（同じ成分の関数を含む）の呼出しの段。値の引数の局所の参照が呼ぶ側の文脈で見えることと、書いた型引数を
当てて範囲の変数を消した型の整形式は、呼出しの検査から出す（`Expr.MathMeaningAtIn.of_callChecked`・
`Expr.MathMeaningAtIn.of_pipeChecked`・`Expr.MathMeaningAtIn.of_pipeCallChecked`）。呼ばれる側の宣言の事実と、入力と
写しの環境の事実は `Ok` から読む。呼ばれる側が本体の使う関数の集まりに在ること（`huse`）は段の仮定に置く。 -/

/-- `@reflect` の関数の呼出しの腕が入力と写しの環境に求める事実。 -/
structure ReflectCallFacts (cons : ConName → Option ConDecl) (prog : Program) (formation' : CheckFormation.Input)
    (U : ReflectUniverse) (fB f : FunName) (Renv : ReflectEnv) (q : Check.Input) (E : ReflectTermEnv) : Prop where
  hcons : cons = q.D.core.cons
  consFacts : ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧
    ∀ ι, DataTransport q.D.core.cons ι q.D.core
  agree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv
  sound : q.Sound
  sigEnv : E.sigOf = prog.reflectCallSig
  sig : ∃ sig, E.sigOf f = some sig
  decl : ∃ fd, q.D.funs f = some fd ∧ fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
    (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
    (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
    (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
    fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length

/-- `@reflect` の関数の呼出し（`f(x, …)` の形）。 -/
theorem Expr.MathInv.callReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {d : LogicDef} (hd : L.lookup f = some d)
    (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok e) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  have hargs := (Check.ExprSupport.callFunName_inputs hs).2.2.2
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  refine Expr.MathMeaningAtIn.of_callChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl
    (Check.ExprSupport.callFunName_inputs hs).1 (fun hlv hasw => ?_)
  exact Expr.MathMeaningAtIn.callReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0
    F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.locals k.calls
    k.path F.hcons hlv (fun e he _ => Expr.MathInv.mem_other ih hargs ho.2 k e he) hsig hwf hd hap hts hCd

/-- 右辺が `@reflect` の関数の名前のパイプ（`l |> f` の形）。 -/
theorem Expr.MathInv.pipeReflect {formation formation' : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {Rd : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (hη0 : η = ObservationEnvModel.ofArgs osB)
    (hts : ts = tsB) (hCd : C = dd.tparams) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hwf : LogicDefs.reflectWellFormedOk L = true) (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {d : LogicDef}
    (hd : L.lookup f = some d) (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ihl : Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok l) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  refine Expr.MathMeaningAtIn.of_pipeChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl hs.2.1
    (fun hasw => ?_)
  exact Expr.MathMeaningAtIn.pipeReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0
    F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.calls k.path
    F.hcons (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k) hsig hwf hd hap hts hCd

end
end Benitoite.Release.Refinement.Surface
