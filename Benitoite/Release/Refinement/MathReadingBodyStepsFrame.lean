import Benitoite.Release.Refinement.MathReadingBodyStepsInduction

/-! # 本体の帰納法の段: 関数ごとの分類の事実と入口の `Ok`

関数ごとの分類の事実から段を組む補題と、入口の入力と環境から作る `Ok` を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-! ## 関数ごとの分類の事実から段を組む

写しの環境が分類する名前の関数（判定の関数、欄の参照、幅を広げる変換、`@reflect` の関数）ごとに、段が読む事実を
`MathFunClass` に置き、呼出し・右辺が名前のパイプ・右辺が呼出しのパイプの三つの段を出す。`@reflect` の関数は、三つの段
（`Expr.MathInv.callReflect`・`pipeReflect`・`pipeCallReflect` が出す形）をそのまま事実に置く。 -/

/-- 名前の関数の分類の事実。 -/
inductive MathFunClass (Obs : MetricObligation → Prop) (cons : ConName → Option ConDecl) (ι : SymbolModel)
    (ts : List Ty) (η : ObservationEnvModel) (Q : CallCond) (B : ReflectBodyEnv) (rows : List Bool) (C : TypeCtx)
    (Rf : ReflectEnv) (Ok : Check.Input → ReflectTermEnv → Prop) (f : FunName) : Prop where
  | tester (Renv : ReflectEnv) (c : ConName) (htest : B.testerOf f = some c)
      (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
  | accessor (Renv : ReflectEnv) (r : FieldRef) (dn : DataName) (n : Nat) (fa : Ty)
      (hfacts : ∀ q E, Ok q E → AccessorFacts cons B Renv f r dn n fa q E)
  | widen (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
      (hdecl : ∀ q E, Ok q E → ∃ fd, q.D.funs f = some fd)
      (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
      (hacc : ∀ q E, Ok q E → E.accessorOf f = none)
  | reflect
      (hcall : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
        (positions : List Nat) (args : Exprs), (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args))
      (hpipe : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr),
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)))
      (hpipeCall : ∀ (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String))
        (positions : List Nat) (args : Exprs) (l : Expr), Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l →
        (∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) →
        Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)))

/-- 分類の事実から、呼出しの段。 -/
theorem MathFunClass.call {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
    (args : Exprs) (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels positions args) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.callTester hagree htest ih
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.callAccessor hfacts ih
  | widen hwd hdecl htest hsig hacc => exact Expr.MathInv.callWiden hwd hdecl htest hsig hacc ih
  | reflect hcall _ _ => exact hcall ts' es xs labels positions args ih

/-- 分類の事実から、右辺が名前のパイプの段。 -/
theorem MathFunClass.pipe {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (l : Expr)
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.pipeTester hagree htest ihl
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.pipeAccessor hfacts ihl
  | widen hwd _ htest hsig hacc => exact Expr.MathInv.pipeWiden hwd htest hsig hacc ihl
  | reflect _ hpipe _ => exact hpipe ts' es xs l ihl

/-- 分類の事実から、右辺が呼出しのパイプの段。 -/
theorem MathFunClass.pipeCall {f : FunName} (h : MathFunClass Obs cons ι ts η Q B rows C Rf Ok f)
    (ts' : List Ty) (es : List Eff) (xs : List RangeIx) (labels : List (Option String)) (positions : List Nat)
    (args : Exprs) (l : Expr) (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels positions args)) := by
  cases h with
  | tester Renv c htest hagree => exact Expr.MathInv.pipeCallTesterAny hagree htest ihl ih
  | accessor Renv r dn n fa hfacts => exact Expr.MathInv.pipeCallAccessorAny hfacts ihl ih
  | widen hwd hdecl htest hsig hacc => exact Expr.MathInv.pipeCallWidenAny hwd hdecl htest hsig hacc ihl ih
  | reflect _ _ hpipeCall => exact hpipeCall ts' es xs labels positions args l ihl ih

/-- 帰納法の前提を、段が `Ok` から読む事実と、分類される `S` の関数ごとの分類の事実から組む。 -/
theorem MathStepHyps.ofClasses {S : List FunName}
    (ops : ∀ q E, Ok q E → ReflectOpMathAgree q)
    (const : ∀ q E path₀, Ok q E → Ok (q.forConstant path₀) E)
    (consFacts : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    (recordUpdate : ∀ q E, Ok q E → E.RecordUpdateConAgree cons)
    (patterns : ∀ q E, Ok q E → ReflectPatternDeclsAgree q B)
    (read : ConsFieldsReadable cons) (ctxValue : ∀ x ∈ C, x.kind = .value)
    (push : ∀ q E te t, Ok q E → Ok q (E.push te t))
    (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) (hstr : ∀ q E, Ok q E → ReflectStrAddInputsAgree q)
    (hpsig : ∀ q E, Ok q E → ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    (hcls : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      MathFunClass Obs cons ι ts η Q B rows C Rf Ok f) :
    MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S where
  ops := ops
  const := const
  consFacts := consFacts
  recordUpdate := recordUpdate
  patterns := patterns
  read := read
  ctxValue := ctxValue
  push := push
  call := MathStepHyps.call_of_funs (fun f hf hk => (hcls f hf hk).call) hpa hstr hpsig
  pipe := MathStepHyps.pipe_of_funs_prims (fun f hf hk => (hcls f hf hk).pipe)
    (fun f hf hk => (hcls f hf hk).pipeCall) hpa hstr consFacts hpsig

/-! ## 入口の入力と環境から作る `Ok`

段の前提 `Ok` は、定数の式の入力（`Check.Input.forConstant`）と局所の束縛（`ReflectTermEnv.push`）で閉じる必要がある。
入口の入力 `q₀` に定数の式の入力を何度か当て、入口の環境 `E₀` の局所の列だけを替えたものを `MathFrame q₀ E₀` とする。
定数の式の入力は証明の上限だけを替え、局所の列は宣言の表を読む事実に現れないので、入口の事実は `MathFrame` の全体に移る。 -/

/-- 入口の入力と環境から、定数の式の入力と局所の列の差し替えで届く入力と環境。 -/
def MathFrame (q₀ : Check.Input) (E₀ : ReflectTermEnv) (q : Check.Input) (E : ReflectTermEnv) : Prop :=
  ∃ (ps : List (List Nat)) (ls : List (Option Term × Ty)),
    q = ps.foldl Check.Input.forConstant q₀ ∧ E = { E₀ with locals := ls }

theorem MathFrame.refl (q₀ : Check.Input) (E₀ : ReflectTermEnv) : MathFrame q₀ E₀ q₀ E₀ :=
  ⟨[], E₀.locals, rfl, rfl⟩

theorem MathFrame.const {q₀ : Check.Input} {E₀ : ReflectTermEnv} {q : Check.Input} {E : ReflectTermEnv}
    (h : MathFrame q₀ E₀ q E) (path : List Nat) : MathFrame q₀ E₀ (q.forConstant path) E := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  exact ⟨ps ++ [path], ls, by rw [List.foldl_append]; rfl, rfl⟩

theorem MathFrame.push {q₀ : Check.Input} {E₀ : ReflectTermEnv} {q : Check.Input} {E : ReflectTermEnv}
    (h : MathFrame q₀ E₀ q E) (te : Option Term) (t : Ty) : MathFrame q₀ E₀ q (E.push te t) := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  exact ⟨ps, (te, t) :: ls, rfl, rfl⟩

/-- 入口で局所の列を限らずに成り立ち、定数の式の入力で保たれる事実は、`MathFrame` の全体で成り立つ。 -/
theorem MathFrame.induct {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : Check.Input → ReflectTermEnv → Prop)
    (h0 : ∀ ls, P q₀ { E₀ with locals := ls }) (hc : ∀ q E path, P q E → P (q.forConstant path) E)
    {q : Check.Input} {E : ReflectTermEnv} (h : MathFrame q₀ E₀ q E) : P q E := by
  obtain ⟨ps, ls, rfl, rfl⟩ := h
  induction ps generalizing q₀ with
  | nil => exact h0 ls
  | cons p ps ih => exact ih (q₀ := q₀.forConstant p) (fun ls' => hc _ _ p (h0 ls'))

/-- 局所の列を替えても、写しの入力の対応は保たれる（対応は局所の列を読まない）。 -/
theorem ReflectInputsAgree.withLocals {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv} {Renv : ReflectEnv}
    (h : ReflectInputsAgree q B E Renv) (ls : List (Option Term × Ty)) :
    ReflectInputsAgree q B { E with locals := ls } Renv :=
  ⟨⟨h.decls.sigs, h.decls.cons, h.decls.bodyCons⟩, h.patterns, h.testers, h.accessors, h.widenings, h.prims, h.ops,
    h.noTopApp⟩

/-- `@reflect` の関数の呼出しの事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem ReflectCallFacts.ofFrame {cons : ConName → Option ConDecl} {prog : Program} {formation' : CheckFormation.Input}
    {U : ReflectUniverse} {fB f : FunName} {Renv : ReflectEnv} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : ReflectCallFacts cons prog formation' U fB f Renv q₀ E₀) :
    ∀ q E, MathFrame q₀ E₀ q E → ReflectCallFacts cons prog formation' U fB f Renv q E :=
  fun _ _ h => MathFrame.induct (ReflectCallFacts cons prog formation' U fB f Renv)
    (fun ls => ⟨h0.hcons, h0.consFacts, h0.agree.withLocals ls, h0.sound, h0.sigEnv, h0.sig, h0.decl⟩)
    (fun _ _ path h => ⟨h.hcons, h.consFacts, h.agree.forConstant path, Check.Input.forConstant_sound h.sound path,
      h.sigEnv, h.sig, h.decl⟩) h

/-- 欄の参照の関数の事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem AccessorFacts.ofFrame {cons : ConName → Option ConDecl} {B : ReflectBodyEnv} {Renv : ReflectEnv} {f : FunName}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : AccessorFacts cons B Renv f r dn n fa q₀ E₀) :
    ∀ q E, MathFrame q₀ E₀ q E → AccessorFacts cons B Renv f r dn n fa q E :=
  fun _ _ h => MathFrame.induct (AccessorFacts cons B Renv f r dn n fa)
    (fun ls => ⟨h0.hcons, h0.sound, h0.agree.withLocals ls, h0.single, h0.acc, h0.decl⟩)
    (fun _ _ path h => ⟨h.hcons, h.sound, h.agree.forConstant path, h.single, h.acc, h.decl⟩) h

/-- 写しの入力の対応は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem ReflectInputsAgree.ofFrame {B : ReflectBodyEnv} {Renv : ReflectEnv} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (h0 : ReflectInputsAgree q₀ B E₀ Renv) : ∀ q E, MathFrame q₀ E₀ q E → ReflectInputsAgree q B E Renv :=
  fun _ _ h => MathFrame.induct (fun q E => ReflectInputsAgree q B E Renv) (fun ls => h0.withLocals ls)
    (fun _ _ path h => h.forConstant path) h

/-- 入力だけを読み、定数の式の入力で保たれる事実は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem MathFrame.input {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : Check.Input → Prop) (h0 : P q₀)
    (hc : ∀ q path, P q → P (q.forConstant path)) : ∀ q E, MathFrame q₀ E₀ q E → P q :=
  fun _ _ h => MathFrame.induct (fun q _ => P q) (fun _ => h0) (fun q _ path h => hc q path h) h

/-- 環境の宣言の表だけを読む事実（局所の列を読まない）は、入口で成り立てば `MathFrame` の全体で成り立つ。 -/
theorem MathFrame.env {q₀ : Check.Input} {E₀ : ReflectTermEnv} (P : ReflectTermEnv → Prop)
    (h0 : ∀ ls, P { E₀ with locals := ls }) : ∀ q E, MathFrame q₀ E₀ q E → P E :=
  fun _ _ h => MathFrame.induct (fun _ E => P E) h0 (fun _ _ _ h => h) h

/-- 帰納法の前提を、`Ok` を `MathFrame q₀ E₀` に取り、入口の入力と環境の事実と関数ごとの分類の事実から組む。 -/
theorem MathStepHyps.ofFrame {S : List FunName} {q₀ : Check.Input} {E₀ : ReflectTermEnv}
    (ops : ReflectOpMathAgree q₀)
    (consFacts : cons = q₀.D.core.cons ∧ CheckFormation.Input.Sound q₀.formation q₀.D.core)
    (recordUpdate : E₀.RecordUpdateConAgree cons) (patterns : ReflectPatternDeclsAgree q₀ B)
    (read : ConsFieldsReadable cons) (ctxValue : ∀ x ∈ C, x.kind = .value)
    (hpa : ReflectPrimRetAgree q₀.B) (hstr : ReflectStrAddInputsAgree q₀)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q₀.B.sig b = some sg)
    (hcls : ∀ f ∈ S, (Rf.reflect f || Rf.accessor f || Rf.tester f || Rf.widening f) = true →
      MathFunClass Obs cons ι ts η Q B rows C Rf (MathFrame q₀ E₀) f) :
    MathStepHyps Obs cons ι ts η Q B rows C Rf (MathFrame q₀ E₀) S :=
  MathStepHyps.ofClasses (MathFrame.input _ ops (fun _ _ h => h)) (fun _ _ path h => h.const path)
    (MathFrame.input _ consFacts (fun _ _ h => h)) (MathFrame.env _ (fun _ => recordUpdate))
    (MathFrame.input _ patterns (fun _ _ h => ⟨h.cons, h.atoms, h.ctors, h.fields⟩)) read ctxValue
    (fun _ _ te t h => h.push te t) (MathFrame.input _ hpa (fun _ _ h => h))
    (MathFrame.input _ hstr (fun _ path h => h.forConstant path)) (MathFrame.input _ hpsig (fun _ _ h => h)) hcls

/-- 帰納法の前提の入口の事実の出どころ（プログラムの検査と入力の対応の前提）: `Ok` を本体の入口の `MathFrame` に取り、
演算子・構成子の表・record の更新・パターンの宣言・組込みの表の事実を、入力 `q` の前提から入口の入力へ移す。残る前提は、
関数ごとの分類の事実だけである。 -/
theorem MathStepHyps.ofFrame_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hread : ConsFieldsReadable cons) (hv : p.declarations.core.VarianceValid)
    (hctors : ∀ c cd, p.cons c = some cd → c ∈ p.dataConstructors cd.data)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    {S : List FunName}
    (hcls : ∀ g ∈ S, (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g) = true →
      MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) g) :
    MathStepHyps Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := f) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hru : (p.reflectTermEnv dd).RecordUpdateConAgree cons := by
    rw [hcp]; exact (Program.reflectTermEnv_recordUpdateAgree hv hctors dd).con
  have hopq : ReflectOpRetInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hopr
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hprq : ReflectPrimRetAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B := by
    rw [hfi]; exact hpr
  have hstq : ReflectStrAddInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hstr
  have hpsq : ∀ b ∈ reflectPrimNames,
      ∃ sg, (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B.sig b = some sg := by
    rw [hfi]; exact hpsig
  exact MathStepHyps.ofFrame (ReflectOpRetInputsAgree.math hopq) hcf hru hagree.patterns hread
    (Program.reflectDefsWith_tparams_value hl hd) hprq hstq hpsq hcls

/-- 段の前提の組の出どころ（data の型の構成子の一覧の完全を前提に置かない形）: record の更新の構成子の一意は検査の網羅の判定
から読むので、写しの環境には構成子の一意を求めない。ほかは `MathStepHyps.ofFrame_checkProgram` と同じ。 -/
theorem MathStepHyps.ofFrame_checkProgram_all {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hread : ConsFieldsReadable cons) (hv : p.declarations.core.VarianceValid)
    (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    (hopr : ReflectOpRetInputsAgree q) (hpr : ReflectPrimRetInputsAgree q) (hstr : ReflectStrAddInputsAgree q)
    (hpsig : ∀ b ∈ reflectPrimNames, ∃ sg, q.B.sig b = some sg)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some dd)
    {S : List FunName}
    (hcls : ∀ g ∈ S, (Rf.reflect g || Rf.accessor g || Rf.tester g || Rf.widening g) = true →
      MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) g) :
    MathStepHyps Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) f) rows dd.tparams Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) (p.reflectTermEnv dd)) S := by
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := f) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hru : (p.reflectTermEnv dd).RecordUpdateConAgree cons := by
    rw [hcp]; exact Program.reflectTermEnv_recordUpdateConAgree hv dd
  have hopq : ReflectOpRetInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hopr
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hprq : ReflectPrimRetAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B := by
    rw [hfi]; exact hpr
  have hstq : ReflectStrAddInputsAgree (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) := by
    rw [hfi]; exact hstr
  have hpsq : ∀ b ∈ reflectPrimNames,
      ∃ sg, (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).B.sig b = some sg := by
    rw [hfi]; exact hpsig
  exact MathStepHyps.ofFrame (ReflectOpRetInputsAgree.math hopq) hcf hru hagree.patterns hread
    (Program.reflectDefsWith_tparams_value hl hd) hprq hstq hpsq hcls

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境が判定の関数とする関数は、入力の対応の前提から、分類の事実を持つ。 -/
theorem MathFunClass.ofTester_checkProgram {q : Check.Input} {p : Program} (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dd : Def} {f : FunName} {c : ConName}
    (htest : (p.reflectBodyEnv q.formation (.ofInput q) fB).testerOf f = some c) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) f :=
  .tester _ c htest (ReflectInputsAgree.ofFrame (ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q)
    (f := fB) (d := dd) hcons hlook hwiden hprim hops hkinds))

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境が幅を広げる変換とする関数は、入力の宣言の表の宣言が在って
`reflectWidenDeclOk` に通れば、分類の事実を持つ。 -/
theorem MathFunClass.ofWidening_checkProgram {q : Check.Input} {p : Program} {fB : FunName} {dd : Def} {g : FunName}
    (hw : (ReflectEnv.ofProgramWithWidening p).widening g = true)
    (hwdq : ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true) (hdeclq : ∃ fd, q.D.funs g = some fd) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hk : p.reflectFunKind g = none := by
    simp only [ReflectEnv.ofProgramWithWidening, ReflectEnv.ofProgram, List.contains_iff_mem, List.mem_filter] at hw
    exact Option.isNone_iff_eq_none.mp hw.2
  obtain ⟨hsig, hacc, htest⟩ := Program.reflectFunKind_none hk
  obtain ⟨hfuns, -⟩ := Program.reflectFunInput_decls q p fB dd
  exact .widen
    (MathFrame.input (fun q' => ∀ fd, q'.D.funs g = some fd → reflectWidenDeclOk fd = true)
      (by rw [hfuns]; exact hwdq) (fun _ _ h => h))
    (MathFrame.input (fun q' => ∃ fd, q'.D.funs g = some fd) (by rw [hfuns]; exact hdeclq) (fun _ _ h => h))
    (htest _ _ _) (MathFrame.env (fun E => E.sigOf g = none) (fun _ => hsig))
    (MathFrame.env (fun E => E.accessorOf g = none) (fun _ => hacc))

/-- 入口の `MathFrame` を `Ok` に取る形: 写しの環境の欄の参照の関数は、整形式のプログラムで、欄の型の整形式と結果の型の
有限支持を入力の宣言について持てば、分類の事実を持つ。 -/
theorem MathFunClass.ofAccessor_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hq : q.Sound) (hcons0 : cons = q.D.core.cons)
    (hcp : cons = p.cons) (hwf : p.WellFormed) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q)
    (hkinds : (∀ g d', p.defs g = some d' → p.isReflectFun g = true → d'.ret.NoTopApp) ∧
      ∀ c cd, p.cons c = some cd → ∀ a ∈ cd.args, a.NoTopApp)
    {fB : FunName} {dd : Def} {g : FunName} {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hao : p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    MathFunClass Obs cons ι ts η Q (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C Rf
      (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  have hfi : p.reflectFunInput q fB =
      { q with D := q.D.withView (p.functionViews fB), proofSteps := q.functionSteps fB } := by
    simp only [Program.reflectFunInput, hid]
  have hagree := ReflectInputsAgree.of_program_reflectFunInput (U := .ofInput q) (f := fB) (d := dd) hcons hlook hwiden
    hprim hops hkinds
  have hcf : cons = (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.core.cons ∧
      CheckFormation.Input.Sound (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).formation
        (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.core := by
    rw [hfi]; exact ⟨hcons0, hq.formation.ctors, hq.formation.fields⟩
  have hdq : ∀ c cd k cs,
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.funs g = some (accessorDecl c cd k cs) →
      (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧
        (accessorRet c cd k cs).Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd).formation.atoms) := by
    rw [hfi]; exact hdeclq
  have hsingle : (p.reflectTermEnv dd).AccessorSingleCon cons := by
    rw [hcp]; exact Program.reflectTermEnv_accessorSingleCon hwf dd
  exact .accessor _ r dn n fa (AccessorFacts.ofFrame ⟨hcf.1, hcf.2, hagree, hsingle, hao, hdq⟩)

end
end Benitoite.Release.Refinement.Surface
