import Benitoite.Release.Refinement.MathReadingBodyStepsReflectCall

/-! # 本体の帰納法の段: 呼出しの位置の列を仮引数の数で決める段

`@reflect` の関数を右辺に置くパイプの段と、呼出しの位置の列を呼ばれる側の仮引数の数で決める段を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- 右辺が `@reflect` の関数の呼出しのパイプ（`l |> f(x, …)` の形）。 -/
theorem Expr.MathInv.pipeCallReflect {formation formation' : CheckFormation.Input}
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
    {Renv : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {d : LogicDef}
    (hd : L.lookup f = some d) (huse : f ∈ dd.body.reflectUses.funs)
    (hfacts : ∀ q E, Ok q E → ReflectCallFacts cons prog formation' U fB f Renv q E)
    (ihl : Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok e) :
    Expr.MathInv (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have F := hfacts q E k.ok
  obtain ⟨fd, hfd, hfx⟩ := F.decl
  obtain ⟨sig, hsig⟩ := F.sig
  have hCl : C.length ≤ ts.length :=
    Nat.le_of_eq (by rw [hCd, hts, hlB, Program.reflectDefsWith_tparams_length (by rw [← hLt]; exact hdB) hdd])
  have hwT : ∀ t ∈ ts, t.WF 0 0 0 := by rw [hts]; exact hwB
  have hoT : ∀ t ∈ ts, t.Ordinary := by rw [hts]; exact hoB
  have ho' : (l.reflectOk Rf false = true) ∧ args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    refine ⟨ho.1.2, ?_⟩
    simpa using ho.2
  refine Expr.MathMeaningAtIn.of_pipeCallChecked k.reading k.transport k.subst k.facts hfd hwT hoT hCl
    (Check.ExprSupport.callFunName_inputs hs.2).1 (fun hasw => ?_)
  exact Expr.MathMeaningAtIn.pipeCallReflect_inBody_ofFacts hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι
    hη0 F.sigEnv huse k.reading F.consFacts hpar F.agree k.ctx hfd F.sound hs hfx hasw k.subst k.facts k.calls k.path
    F.hcons (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1 k)
    (Expr.MathInv.mem_other ih (Check.ExprSupport.callFunName_inputs hs.2).2.2.2 ho'.2 k) hsig hwf hd hap hts hCd

end

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 呼出しの位置の列を呼ばれる側の仮引数の数で決める段 -/

theorem telBinders_normWith (s : List Atom) : (t : Tel) → telBinders (Tel.normWith s t) = telBinders t
  | .done _ _ => by simp [Tel.normWith, telBinders]
  | .param _ _ t => by simp [Tel.normWith, telBinders, telBinders_normWith s t]

theorem telBinders_instTel (q : CheckFormation.Input) (t : Tel) (ts : List Ty) (es : List Eff) :
    telBinders (CheckFormation.instTel q t ts es) = telBinders t := by
  unfold CheckFormation.instTel
  rw [telBinders_normWith, telBinders_rawBind]

theorem telBinders_functionRangeTel (q : CheckFormation.Input) (rs : List RangeExpr) (t : Tel) :
    telBinders (CheckArguments.functionRangeTel q rs t) = telBinders t := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [CheckArguments.functionRangeTel, CheckFormation.instRangeTel]
    rw [telBinders_normWith, telBinders_rawBind]

/-- 名前付き関数の頭（辞書を持たない形）の検査の成功: 頭の依存列の束縛の数は宣言の仮引数の数で、辞書の証拠は無い。 -/
theorem CheckArguments.head_funName_arity {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {fd : FunDecl} (hf : D.funs f = some fd)
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ telBinders t = fd.params.length := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      cases h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, hdict, hnw, -, -, -⟩ := hok
      refine ⟨rfl, ?_⟩
      rw [telBinders_instTel, telBinders_functionRangeTel, FunDecl.tel_of_dictParams_nil hdict]
      have hl : fd.names.length = fd.params.length := by
        simpa [NamesWF, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, hdict] using hnw.1
      exact telBinders_signatureTel _ _ _ _ hl
    · cases h2

/-- 直接の呼出しの検査（`E_CallDirect`）が通れば、位置の列は宣言の仮引数の位置の並べ替えで、引数の数は位置の数である。 -/
theorem Check.checkExprAt_callDirect_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      simp only [Check.allChecks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, hlen⟩, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      exact ⟨hperm, hlen⟩
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が通れば、位置の列は宣言の仮引数の位置の並べ替えで、引数の数は位置の数
である。 -/
theorem Check.checkExprAt_callDirectValues_shape {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {f : FunName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {fd : FunDecl}
    (hfd : q.D.funs f = some fd)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, hb⟩ := CheckArguments.head_funName_arity hfd hhd
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      refine ⟨hperm, ?_⟩
      rw [← hcount, ← hav, argValues_argPlan_length]
    · cases hc
  · cases hc

/-- 宣言の仮引数が一つの関数の呼出しの言明は、一つの引数を位置 0 に置く形の言明から出る（位置の列と引数の数は呼出しの検査が
決める）。 -/
theorem Expr.MathMeaningAtIn.of_callArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hfd : q.D.funs f = some fd) (hone : fd.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hshape : positions.Perm (List.range fd.params.length) ∧ args.length = positions.length := by
    rcases Check.call_funName_directGuide hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
    · exact Check.checkExprAt_callDirect_shape hfd hc
    · exact Check.checkExprAt_callDirectValues_shape hfd hc
  obtain ⟨hperm, hlen⟩ := hshape
  rw [hone] at hperm
  have hp0 : positions = [0] := List.perm_singleton.mp hperm
  subst hp0
  cases args with
  | nil => simp [Exprs.length] at hlen
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [Exprs.length] at hlen
    | nil => exact H e rfl rfl path' g a ε o ha hg hc ho hObs hcvr

/-! ## 仮引数が一つの組込みの関数の呼出しの位置の列 -/

/-- 組込みの関数の頭の検査の成功: 頭の依存列の束縛の数は署名の仮引数の数で、辞書の証拠は無い。 -/
theorem CheckArguments.head_primName_arity {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {b : PrimName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv}
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.primName b ts es xs) g = some (t, ds)) :
    ds = [] ∧ ∃ sg, B.sig b = some sg ∧ telBinders t = sg.params.length := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    cases hsg : B.sig b with
    | none => simp [hrs, hsg] at h
    | some sg =>
      simp only [hrs, hsg, Option.bind_eq_bind, Option.bind_some] at h
      have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
      split at h2
      · next hok =>
        cases h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨-, hnw, -⟩ := hok
        refine ⟨rfl, sg, rfl, ?_⟩
        rw [telBinders_instTel]
        simp only [CheckFormation.instRangeTel]
        rw [telBinders_normWith, telBinders_rawBind]
        exact telBinders_signatureTel _ _ _ _ hnw.1
      · cases h2

/-- 直接の呼出しの検査（`E_CallDirect`）が組込みの関数で通れば、位置の列は組込みの関数の署名の仮引数の位置の並べ替えで、引数の数は位置の数である。 -/
theorem Check.checkExprAt_callDirect_shapePrim {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : PrimName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {sg : PrimSig}
    (hsg : q.B.sig b = some sg)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName b ts' es xs) labels positions args) a ε
      (.node .E_CallDirect hh gs) = true) :
    positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' ga' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds hhd
      simp only [Check.allChecks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, hlen⟩, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
      rw [hsg] at hsg'
      cases hsg'
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      exact ⟨hperm, hlen⟩
    · cases hc
  · cases hc

/-- 全値の直接の呼出しの検査（`E_CallDirectValues`）が組込みの関数で通れば、位置の列は組込みの関数の署名の仮引数の位置の並べ替えで、引数の数は位置の数
である。 -/
theorem Check.checkExprAt_callDirectValues_shapePrim {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx}
    {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {path : List Nat} {b : PrimName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide} {sg : PrimSig}
    (hsg : q.B.sig b = some sg)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.primName b ts' es xs) labels positions args) a ε
      (.node .E_CallDirectValues hh gs) = true) :
    positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
  rw [Check.checkExprAt.eq_def] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  · rename_i f' labels' positions' args' heq
    simp only [Expr.call.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    split at hc
    · rename_i t ds vs hhd hv
      simp only [Bool.and_eq_true, Check.allChecks, decide_eq_true_eq] at hc
      obtain ⟨hcount, hok, -⟩ := hc
      unfold Check.head at hhd
      obtain ⟨rfl, sg', hsg', hb⟩ := CheckArguments.head_primName_arity hhd
      rw [hsg] at hsg'
      cases hsg'
      have hperm := hok.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.sub_zero, hb] at hperm
      obtain ⟨_, -, hvals⟩ := callValues_eq_some hv
      have hav := (planValues?_argValues_zero _ hvals).2
      refine ⟨hperm, ?_⟩
      rw [← hcount, ← hav, argValues_argPlan_length]
    · cases hc
  · cases hc


/-- `String.charactersIn` でない組込みの関数の呼出しの写しが成功する案内は、直接の呼出しの規則の節点である。 -/
theorem Check.call_primName_directGuide {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {b : PrimName}
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat}
    {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred}
    {R : Option Ty} {p : Position} {path' : List Nat} {a : Ty} {ε : Eff} {g : Check.Guide} {o : ReflectSlotOut}
    (hb : b ≠ "String.charactersIn") (hgp : g.reflectPeel = g)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path' (.call (.primName b ts' es xs) labels positions args) a ε g = true)
    (ho : (Expr.call (.primName b ts' es xs) labels positions args).reflectCases? B E path g = some o) :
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
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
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
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inr ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · simp only [Expr.primName.injEq] at hf'
    exact absurd hf'.1 hb
  · simp only [Expr.primName.injEq] at hf'
    exact absurd hf'.1 hb

/-- 仮引数が一つの組込みの関数（`String.charactersIn` でない）の呼出しの言明は、一つの引数を位置 0 に置く形の言明から出る。 -/
theorem Expr.MathMeaningAtIn.of_callPrimArity1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl}
    {ι : SymbolModel} {ts : List Ty} {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    {path : List Pred} {b : PrimName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool}
    {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {sg : PrimSig}
    {ηΓ : ObservationEnvModel}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ) (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hb : b ≠ "String.charactersIn") (hsg : q.B.sig b = some sg) (hone : sg.params.length = 1)
    (H : ∀ e, positions = [0] → args = .cons e .nil →
      Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ
        R p E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.primName b ts' es xs) labels positions args) q rows Δ C Γ Φ R p
      E path ηΓ := by
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  have hshape : positions.Perm (List.range sg.params.length) ∧ args.length = positions.length := by
    rcases Check.call_primName_directGuide hb hgp hc ho with ⟨hh, gs, rfl⟩ | ⟨hh, gs, rfl⟩
    · exact Check.checkExprAt_callDirect_shapePrim hsg hc
    · exact Check.checkExprAt_callDirectValues_shapePrim hsg hc
  obtain ⟨hperm, hlen⟩ := hshape
  rw [hone] at hperm
  have hp0 : positions = [0] := List.perm_singleton.mp hperm
  subst hp0
  cases args with
  | nil => simp [Exprs.length] at hlen
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [Exprs.length] at hlen
    | nil => exact H e rfl rfl path' g a ε o ha hg hc ho hObs hcvr

end
end Benitoite.Release.Refinement.Surface
