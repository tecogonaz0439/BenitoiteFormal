import Benitoite.Release.Refinement.MathReadingBodyStepsFrame

/-! # 本体の帰納法の段: `@reflect` の関数の呼出しの事実の出どころ

`@reflect` の関数の呼出しの事実をプログラムの検査から出す補題と、関数の分類の事実の前半を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## `@reflect` の関数の呼出しの事実の出どころ（プログラムの検査）

本体の入口の入力（関数の写しの入力の定義の入力）と環境（`Program.reflectTermEnv`）で、本体の使う `@reflect` の関数の
呼出しの事実を、プログラムの検査・表の検査と、写しの入力の対応の前提（`ReflectInputsAgree.of_program_reflectFunInput` の
前提）から出す。呼ばれる側の表の行は、表の検査から出す。 -/

/-- 入口の入力と環境での `@reflect` の関数の呼出しの事実。 -/
theorem ReflectCallFacts.of_checkProgram {q : Check.Input} {p : Program} {cons : ConName → Option ConDecl}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB f : FunName} {dd df : Def} (hfd : p.defs f = some df) (hrf : p.isReflectFun f = true) :
    ReflectCallFacts cons p q.formation (.ofInput q) fB f (ReflectEnv.ofProgramWithWidening p)
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd) := by
  have hfi : p.reflectFunInput q fB =
      { q with D := q.D.withView (p.functionViews fB), proofSteps := q.functionSteps fB } := by
    simp only [Program.reflectFunInput, hid]
  have hsig : p.reflectCallSig f = some { ntys := df.tparams.length, params := df.params, ret := df.ret } := by
    simp [Program.reflectCallSig, hfd, hrf]
  obtain ⟨r, hl⟩ := Program.reflectDefs_lookup_of_callSig htab hsig
  have hfq : q.D.funs f = some df.toFunDecl := hext.1 f df.toFunDecl (Program.declarations_funs_of_defs hfd)
  have hcf := Program.calleeFacts_of_checkProgram hid hc hq hn hds hext hl hfq
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := fB) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hcfs := Program.consFacts_of_checkProgram hid hc hq hn
  have hsnd := (hq.withView (p.functionViews fB)).withProofSteps (q.functionSteps fB)
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  refine ⟨?_, ?_, hagree, ?_, rfl, ⟨_, hsig⟩, ⟨df.toFunDecl, by rw [hfuns]; exact hfq, hcf⟩⟩
  · rw [hfi]; exact hcons0
  · rw [hfi]; exact hcfs
  · rw [hfi]
    exact ⟨⟨hsnd.formation.ctors, hsnd.formation.fields⟩, hsnd.tables, hsnd.sat, hsnd.admits, hsnd.ranges, hsnd.operators⟩

/-- 関数の名前の頭の検査が通れば、宣言の表に関数の宣言がある。 -/
theorem CheckArguments.head_funName_decl {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ∃ fd, D.funs f = some fd := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    cases hf : D.funs f with
    | none => simp [hrs, hf] at h
    | some fd => exact ⟨fd, rfl⟩

/-- 直接の呼出しの検査（`E_CallDirect`）が通れば、呼ぶ関数の宣言がある。 -/
theorem Check.checkExprAt_callDirect_decl {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    ∃ fd, q.D.funs f = some fd := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      unfold Check.head at hhd
      exact CheckArguments.head_funName_decl hhd
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が通れば、呼ぶ関数の宣言がある。 -/
theorem Check.checkExprAt_callDirectValues_decl {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    ∃ fd, q.D.funs f = some fd := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      unfold Check.head at hhd
      exact CheckArguments.head_funName_decl hhd
    · cases hc
  · cases hc

/-- 宣言の仮引数が一つの関数の呼出しの言明（宣言の在ることを前提に置かない形）: 呼出しの検査が通れば宣言があるので、宣言の
無い入力では言明は空に成り立つ。 -/
theorem Expr.MathMeaningAtIn.of_callArity1_any {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hone : ∀ fd, q.D.funs f = some fd → fd.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  cases hfd : q.D.funs f with
  | some fd => exact Expr.MathMeaningAtIn.of_callArity1 hr hD hη hΦ hfd (hone fd hfd) H
  | none =>
    intro path'
    refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
      (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
    intro g a ε o hgp ha hg hc ho hObs hcvr
    exfalso
    obtain ⟨fd, h⟩ : ∃ fd, q.D.funs f = some fd := by
      rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
      · exact Check.checkExprAt_callDirect_decl hc
      · exact Check.checkExprAt_callDirectValues_decl hc
    rw [hfd] at h
    cases h

/-- 右辺が仮引数が一つの関数の呼出しのパイプの言明（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathMeaningAtIn.of_pipeCallArity1_any {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hone : ∀ fd, q.D.funs f = some fd → fd.params.length = 1)
    (H : positions = [] →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] args)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C
      Γ Φ R p E path ηΓ := by
  cases hfd : q.D.funs f with
  | some fd => exact Expr.MathMeaningAtIn.of_pipeCallArity1 hr hD hη hΦ hfd (hone fd hfd) H
  | none =>
    intro path'
    refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
      (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
    intro g a ε o hgp ha hg hc ho hObs hcvr
    exfalso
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
      obtain ⟨t, ds, hhd, -⟩ := Check.checkExprAt_pipeCallDirect_callOk hc
      unfold Check.head at hhd
      obtain ⟨fd, h⟩ := CheckArguments.head_funName_decl hhd
      rw [hfd] at h
      cases h

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- 幅を広げる変換の呼出し（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathInv.callWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  refine Expr.MathMeaningAtIn.of_callArity1_any k.reading k.transport k.subst k.facts
    (fun fd hfd => reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun e hp ha => ?_)
  subst hp ha
  exact Expr.MathInv.callWiden1 hwd htest hsig hacc (ih e (by simp [Exprs.reflectList])) q Δ Γ Φ R p E path ηΓ hs ho k

/-- 右辺が幅を広げる変換の呼出しのパイプ（宣言の在ることを前提に置かない形）。 -/
theorem Expr.MathInv.pipeCallWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' := ho
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho'
  have hargs := Expr.MathInv.mem_other (Δ := Δ) ih hs.2.2 ho'.2 k
  have hl := ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1.2 k
  refine Expr.MathMeaningAtIn.of_pipeCallArity1_any k.reading k.transport k.subst k.facts
    (fun fd hfd => reflectWidenDeclOk_params_length (hwd q E k.ok fd hfd)) (fun hp => ?_)
  subst hp
  cases args with
  | nil => exact Expr.MathInv.pipeCallWiden hwd htest hsig hacc ihl q Δ Γ Φ R p E path ηΓ hs ho k
  | cons e rest =>
    exact Expr.MathMeaningAtIn.pipeCall_of_outNone k.reading k.transport k.subst k.facts
      (fun _ _ _ _ h => by cases h)
      (fun os hne hlen => reflectCallOut?_funCall_none_of_length htest (hsig q E k.ok) hne
        (by rw [hlen]; simp [Exprs.reflectList])) hl hargs

/-- 幅を広げる変換の分類の事実（宣言の在ることを前提に置かない形）: 三つの段を `reflect` の形の事実に置く。 -/
theorem MathFunClass.ofWidenAll {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) :
    MathFunClass Obs cons ι ts η Q B rows C Rf Ok f :=
  .reflect (fun _ _ _ _ _ _ ih => Expr.MathInv.callWidenAll hwd htest hsig hacc ih)
    (fun _ _ _ _ ihl => Expr.MathInv.pipeWiden hwd htest hsig hacc ihl)
    (fun _ _ _ _ _ _ _ ihl ih => Expr.MathInv.pipeCallWidenAll hwd htest hsig hacc ihl ih)

/-- 入口の `MathFrame` を `Ok` に取る形（宣言の在ることを前提に置かない形）: 写しの環境が幅を広げる変換とする関数は、
入力の宣言の表の宣言が `reflectWidenDeclOk` に通れば、分類の事実を持つ。 -/
theorem MathFunClass.ofWidening_checkProgram_all {q : Check.Input} {p : Program} {fB : FunName} {dd : Def}
    {g : FunName} (hw : (ReflectEnv.ofProgramWithWidening p).widening g = true)
    (hwdq : ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hk : p.reflectFunKind g = none := by
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact Option.isNone_iff_eq_none.mp hw.2
  obtain ⟨hsig, hacc, htest⟩ := Program.reflectFunKind_none hk
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  exact MathFunClass.ofWidenAll
    (MathFrame.input (fun q' => ∀ fd, q'.D.funs g = some fd → reflectWidenDeclOk fd = true)
      (by rw [hfuns]; exact hwdq) (fun _ _ h => h))
    (htest _ _ _) (MathFrame.env (fun E => E.sigOf g = none) (fun _ => hsig))
    (MathFrame.env (fun E => E.accessorOf g = none) (fun _ => hacc))

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## `@reflect` の関数の分類の事実

本体の使う `@reflect` の関数は、表の行を持てば、三つの段（`Expr.MathInv.callReflect`・`pipeReflect`・`pipeCallReflect`）で
分類の事実を持つ。表の行は、実入口の表の検査から出す（`Program.reflectDefs_lookup_of_callSig`）。 -/

/-- 表の行を持つ `@reflect` の関数の分類の事実。 -/
theorem MathFunClass.ofReflect {formation formation' : CheckFormation.Input}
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
    {Renv : ReflectEnv} {f : FunName} {d : LogicDef} (hd : L.lookup f = some d)
    (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok f :=
  .reflect
    (fun _ _ _ _ _ _ ih => Expr.MathInv.callReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd
      hpar hwf hap hd huse hfacts ih)
    (fun _ _ _ _ ihl => Expr.MathInv.pipeReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd
      hpar hwf hap hd huse hfacts ihl)
    (fun _ _ _ _ _ _ _ ihl ih => Expr.MathInv.pipeCallReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι
      hη0 hts hCd hpar hwf hap hd huse hfacts ihl ih)

/-- 実入口の表を使う形: 表の検査に通れば、本体の使う `@reflect` の関数（写しの環境が宣言の型を持つ関数）は、表の行を
持ち、分類の事実を持つ。呼ばれる側が別の成分の関数でも、行は表の検査から出る。 -/
theorem MathFunClass.ofReflectTable {q₀ : Check.Input} {prog : Program} {formation' : CheckFormation.Input}
    {L : LogicDefs} (hLt : L = prog.reflectDefs q₀) (htab : prog.reflectTableOk q₀ = true)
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
    (hap : ι.apply = L.standardModel.apply)
    {Renv : ReflectEnv} {f : FunName} (huse : f ∈ dd.body.reflectUses.funs) (q : Check.Input) (E : ReflectTermEnv)
    (hok : Ok q E) (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' (.ofInput q₀) fB f Renv q E) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' (.ofInput q₀) fB)
      rows C Rf Ok f := by
  have F := hfacts q E hok
  obtain ⟨sig, hsig⟩ := F.sig
  rw [F.sigEnv] at hsig
  obtain ⟨d, hd⟩ := Program.reflectDefs_lookup_of_callSig htab hsig
  rw [← hLt] at hd
  have hwf : LogicDefs.reflectWellFormedOk L = true := by
    rw [hLt]
    simp only [Program.reflectTableOk, Bool.and_eq_true] at htab
    exact htab.2
  exact MathFunClass.ofReflect hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hwf hap hd huse
    hfacts


/-- 入口の `MathFrame` を `Ok` に取る形: 本体の使う `@reflect` の関数は、プログラムの検査と表の検査から、分類の事実を持つ。 -/
theorem MathFunClass.ofReflect_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) (htab : p.reflectTableOk q = true)
    (hcons0 : cons = q.D.core.cons) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : (p.reflectDefs q).lookup fB = some dB)
    (hdd : p.defs fB = some dd)
    (hdec : (p.reflectDefs q).ObligationsDecrease cons) (hev : (p.reflectDefs q).EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
      (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ x ∈ dB.argumentRefinements,
      x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
        (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt ((p.reflectDefs q).fuelRank g (Ty.typeArgSorts ts') os')
        ((p.reflectDefs q).fuelRank fB (Ty.typeArgSorts tsB) osB) →
      ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g ts' os' →
        ∃ N o, (p.reflectDefs q).evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g ts' os')
    (hι : ι = (p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    (hη0 : η = ObservationEnvModel.ofArgs osB) (hts : ts = tsB) (hCd : C = dd.tparams)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hap : ι.apply = (p.reflectDefs q).standardModel.apply)
    {f : FunName} {df : Def} (hfd : p.defs f = some df) (hrf : p.isReflectFun f = true)
    (huse : f ∈ dd.body.reflectUses.funs) :
    MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
      (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) f :=
  MathFunClass.ofReflectTable rfl htab hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap huse _ _
    (MathFrame.refl _ _)
    (ReflectCallFacts.ofFrame (ReflectCallFacts.of_checkProgram (fB := fB) (dd := dd) hid hc hq hn hds hext htab hcons0
      hcons hlook hwiden hprim hops hkinds hfd hrf))

end
end
end Benitoite.Release.Refinement.Surface
