import Benitoite.Release.Refinement.MathReadingBodyStepsCallFacts

/-! # 本体の帰納法の段: `@reflect` の関数の分類の事実

`@reflect` の関数の分類の事実の後半（プログラムの検査からの分類）を置く。 -/

namespace Benitoite.Release.Refinement.Surface

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {Obs : MetricObligation → Prop}
  {cons : ConName → Option ConDecl} {Q : CallCond} {B : ReflectBodyEnv} {rows : List Bool} {C : TypeCtx}
  {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

section
variable {ι : SymbolModel} {η : ObservationEnvModel} {ts : List Ty} {cons : ConName → Option ConDecl}
  {rows : List Bool} {C : TypeCtx} {Rf : ReflectEnv} {Ok : Check.Input → ReflectTermEnv → Prop}

/-- `@reflect` の関数は通常の定義を持つ。 -/
theorem Program.defs_of_isReflectFun {p : Program} {f : FunName} (h : p.isReflectFun f = true) :
    ∃ df, p.defs f = some df := by
  cases hd : p.defs f with
  | some df => exact ⟨df, rfl⟩
  | none =>
    exfalso
    simp only [Program.isReflectFun, Bool.and_eq_true, Program.reflectFunKind, Program.lookupFun, hd] at h
    obtain ⟨-, h⟩ := h
    revert h
    cases p.accessors f with
    | some ck =>
      cases p.cons ck.1 <;> simp
    | none =>
      cases p.testers f with
      | none => simp
      | some c => cases p.cons c <;> simp

/-- 判定の関数（`Program.isReflectTester`）は、本体の写しの環境で判定の関数である。 -/
theorem Program.reflectBodyEnv_testerOf_of_isReflectTester {formation : CheckFormation.Input} {p : Program}
    {U : ReflectUniverse} {fB f : FunName} (h : p.isReflectTester f = true) :
    ∃ c, (p.reflectBodyEnv formation U fB).testerOf f = some c := by
  simp only [Program.isReflectTester, Program.reflectFunKind, Program.lookupFun] at h
  simp only [Program.reflectBodyEnv]
  revert h
  cases p.defs f with
  | some _ => simp
  | none =>
    cases p.accessors f with
    | some ck => cases p.cons ck.1 <;> simp
    | none =>
      cases ht : p.testers f with
      | none => simp
      | some c => cases hc : p.cons c <;> simp [hc]

/-- 本体の使う関数の分類の事実の選び: 写しの環境 `ReflectEnv.ofProgramWithWidening p` の分類で、`@reflect` の関数は
`MathFunClass.ofReflect_checkProgram`、判定の関数は `MathFunClass.ofTester_checkProgram` で分類の事実を持つ。残る前提は、
幅を広げる変換は、入力の宣言の表の宣言が在って `reflectWidenDeclOk` に通れば
`MathFunClass.ofWidening_checkProgram` で、欄の参照は、写しの環境の欄の参照の表が値を持ち、欄の型の整形式と結果の型の
有限支持を入力の宣言について持てば `MathFunClass.ofAccessor_checkProgram` で分類の事実を持つ。 -/
theorem MathFunClass.ofProgram_checkProgram {q : Check.Input} {p : Program}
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
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hdeclw : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true → ∃ fd, q.D.funs g = some fd)
    (hcp : cons = p.cons) (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    ∀ g ∈ dd.body.reflectUses.funs,
      ((ReflectEnv.ofProgramWithWidening p).reflect g || (ReflectEnv.ofProgramWithWidening p).accessor g ||
        (ReflectEnv.ofProgramWithWidening p).tester g || (ReflectEnv.ofProgramWithWidening p).widening g) = true →
      MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
        (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C (ReflectEnv.ofProgramWithWidening p)
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  intro g hg hk
  cases hr : p.isReflectFun g with
  | true =>
    obtain ⟨df, hfd⟩ := Program.defs_of_isReflectFun hr
    exact MathFunClass.ofReflect_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds
      hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap hfd hr hg
  | false =>
    cases ht : p.isReflectTester g with
    | true =>
      obtain ⟨c, htc⟩ := Program.reflectBodyEnv_testerOf_of_isReflectTester (formation := q.formation)
        (U := .ofInput q) (fB := fB) ht
      exact MathFunClass.ofTester_checkProgram hcons hlook hwiden hprim hops hkinds htc
    | false =>
      have hr' : (ReflectEnv.ofProgramWithWidening p).reflect g = false := hr
      have ht' : (ReflectEnv.ofProgramWithWidening p).tester g = false := ht
      cases ha : (ReflectEnv.ofProgramWithWidening p).accessor g with
      | true =>
        obtain ⟨r, dn, n, fa, hao⟩ := haoq g ha
        exact MathFunClass.ofAccessor_checkProgram hid hq hcons0 hcp hwf hcons hlook hwiden hprim hops hkinds hao
          (hdeclq g r dn n fa hao)
      | false =>
        have hw : (ReflectEnv.ofProgramWithWidening p).widening g = true := by simpa [hr', ht', ha] using hk
        exact MathFunClass.ofWidening_checkProgram hw (hwdq g hw) (hdeclw g hw)


/-- 本体の使う関数の分類の事実の選び（幅を広げる変換の宣言の在ることを前提に置かない形）: 幅を広げる変換は、入力の
宣言の表の宣言が `reflectWidenDeclOk` に通れば `MathFunClass.ofWidening_checkProgram_all` で分類の事実を持つ。ほかは
`MathFunClass.ofProgram_checkProgram` と同じ。 -/
theorem MathFunClass.ofProgram_checkProgram_all {q : Check.Input} {p : Program}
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
    (hwdq : ∀ g, (ReflectEnv.ofProgramWithWidening p).widening g = true →
      ∀ fd, q.D.funs g = some fd → reflectWidenDeclOk fd = true)
    (hcp : cons = p.cons) (hwf : p.WellFormed)
    (haoq : ∀ g, (ReflectEnv.ofProgramWithWidening p).accessor g = true →
      ∃ r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa))
    (hdeclq : ∀ g r dn n fa, p.reflectAccessorOf g = some (r, dn, n, fa) →
      ∀ c cd k cs, q.D.funs g = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
        fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms)) :
    ∀ g ∈ dd.body.reflectUses.funs,
      ((ReflectEnv.ofProgramWithWidening p).reflect g || (ReflectEnv.ofProgramWithWidening p).accessor g ||
        (ReflectEnv.ofProgramWithWidening p).tester g || (ReflectEnv.ofProgramWithWidening p).widening g) = true →
      MathFunClass (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => (p.reflectDefs q).CallArgsPre cons ι η g s a ∧ (p.reflectDefs q).CallCovered dB ι η g s a)
        (p.reflectBodyEnv q.formation (.ofInput q) fB) rows C (ReflectEnv.ofProgramWithWidening p)
        (MathFrame (CheckDeclarations.definitionInput (p.reflectFunInput q fB) dd) (p.reflectTermEnv dd)) g := by
  intro g hg hk
  cases hr : p.isReflectFun g with
  | true =>
    obtain ⟨df, hfd⟩ := Program.defs_of_isReflectFun hr
    exact MathFunClass.ofReflect_checkProgram hid hc hq hn hds hext htab hcons0 hcons hlook hwiden hprim hops hkinds
      hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hts hCd hpar hap hfd hr hg
  | false =>
    cases ht : p.isReflectTester g with
    | true =>
      obtain ⟨c, htc⟩ := Program.reflectBodyEnv_testerOf_of_isReflectTester (formation := q.formation)
        (U := .ofInput q) (fB := fB) ht
      exact MathFunClass.ofTester_checkProgram hcons hlook hwiden hprim hops hkinds htc
    | false =>
      have hr' : (ReflectEnv.ofProgramWithWidening p).reflect g = false := hr
      have ht' : (ReflectEnv.ofProgramWithWidening p).tester g = false := ht
      cases ha : (ReflectEnv.ofProgramWithWidening p).accessor g with
      | true =>
        obtain ⟨r, dn, n, fa, hao⟩ := haoq g ha
        exact MathFunClass.ofAccessor_checkProgram hid hq hcons0 hcp hwf hcons hlook hwiden hprim hops hkinds hao
          (hdeclq g r dn n fa hao)
      | false =>
        have hw : (ReflectEnv.ofProgramWithWidening p).widening g = true := by simpa [hr', ht', ha] using hk
        exact MathFunClass.ofWidening_checkProgram_all hw (hwdq g hw)
end

mutual
  /-- 使う関数の集まりが `S` に含まれる全ての式の不変条件。 -/
  theorem Expr.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (e : Expr) :
      e.reflectUses.funs ⊆ S → Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e := by
    cases e <;> intro hS
    case «local» i => exact Expr.MathInv.local i
    case paren x =>
      exact Expr.MathInv.paren (Expr.mathInv_of_steps H x (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case block b =>
      exact Expr.MathInv.block (Block.mathInv_of_steps H b (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case constE t body =>
      exact Expr.MathInv.constE H.const
        (Expr.mathInv_of_steps H body (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case nullCon c us => exact Expr.MathInv.nullCon H.consFacts
    case conCall c us args =>
      exact Expr.MathInv.conCall H.consFacts fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case record c us positions args =>
      exact Expr.MathInv.record H.consFacts fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case recordUpdate c us n positions base args =>
      exact Expr.MathInv.recordUpdateCon H.consFacts H.recordUpdate
        (Expr.mathInv_of_steps H base (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        fun e he =>
          have := Exprs.sizeOf_lt_of_mem_reflectList args e he
          Expr.mathInv_of_steps H e (fun y hy => hS (by
            simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case list a es =>
      exact Expr.MathInv.list fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList es e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem es e he hy]))
    case call f labels positions args =>
      exact H.call f labels positions args hS fun e he =>
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, Exprs.reflectUses_mem args e he hy]))
    case pipe l rhs =>
      refine H.pipe l rhs hS
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy]))) ?_ ?_
      · intro f labels positions args hr e he
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        have hlt : sizeOf args < sizeOf rhs := by
          subst hr
          simp only [Expr.call.sizeOf_spec]
          omega
        exact Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, hr, Exprs.reflectUses_mem args e he hy]))
      · intro c us args hr e he
        have := Exprs.sizeOf_lt_of_mem_reflectList args e he
        have hlt : sizeOf args < sizeOf rhs := by
          subst hr
          simp only [Expr.conCall.sizeOf_spec]
          omega
        exact Expr.mathInv_of_steps H e (fun y hy => hS (by
          simp [Expr.reflectUses, ReflectUses.funs_append, hr, Exprs.reflectUses_mem args e he hy]))
    case binary op t l r =>
      exact Expr.MathInv.binary H.ops
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case neg t x =>
      exact Expr.MathInv.neg H.ops
        (Expr.mathInv_of_steps H x (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case «not» x =>
      exact Expr.MathInv.not (Expr.mathInv_of_steps H x (fun y hy => hS (by simpa [Expr.reflectUses] using hy)))
    case «and» l r =>
      exact Expr.MathInv.and
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case «or» l r =>
      exact Expr.MathInv.or
        (Expr.mathInv_of_steps H l (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H r (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case ite c yes no =>
      exact Expr.MathInv.ite
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H no (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case elseIf c yes no =>
      exact Expr.MathInv.elseIf
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Expr.mathInv_of_steps H no (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case ifOnly c yes =>
      exact Expr.MathInv.ifOnly
        (Expr.mathInv_of_steps H c (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H yes (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case matchE b s arms =>
      exact Expr.MathInv.matchE H.consFacts H.patterns H.read H.ctxValue H.push
        (Expr.mathInv_of_steps H s (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
        (Arms.mathInv_of_steps H arms (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    case returnE t x =>
      exact Expr.MathInv.returnE
        (Expr.mathInv_of_steps H x (fun y hy => hS (by simp [Expr.reflectUses, ReflectUses.funs_append, hy])))
    all_goals first
      | exact Expr.MathInv.leaf rfl
      | exact Expr.MathInv.ofNotOk (fun _ => by simp [Expr.reflectOk])
  termination_by sizeOf e
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- 使う関数の集まりが `S` に含まれる全てのブロックの不変条件。 -/
  theorem Block.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (b : Block) :
      b.reflectUses.funs ⊆ S → Block.MathInv Obs cons ι ts η Q B rows C Rf Ok b := by
    cases b <;> intro hS
    case builderBind k rest => exact Block.MathInv.ofNotOk (fun _ => by simp [Block.reflectOk])
    case empty => exact Block.MathInv.empty
    case last e =>
      exact Block.MathInv.last (Expr.mathInv_of_steps H e (fun y hy => hS (by simpa [Block.reflectUses] using hy)))
    case lastDiscard e =>
      exact Block.MathInv.lastDiscard
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simpa [Block.reflectUses] using hy)))
    case lastBind bk t e =>
      exact Block.MathInv.lastBind
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case bind bk t e rest =>
      exact Block.MathInv.bind H.push
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case discard e rest =>
      exact Block.MathInv.discard
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case seq e rest =>
      exact Block.MathInv.seq
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case lastPat x pat t e =>
      exact Block.MathInv.lastPat H.consFacts H.patterns H.read H.ctxValue
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
    case bindPat x pat t e rest =>
      exact Block.MathInv.bindPat H.consFacts H.patterns H.read H.ctxValue H.push
        (Expr.mathInv_of_steps H e (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
        (Block.mathInv_of_steps H rest (fun y hy => hS (by simp [Block.reflectUses, ReflectUses.funs_append, hy])))
  termination_by sizeOf b
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- 使う関数の集まりが `S` に含まれる全ての腕の列の不変条件。 -/
  theorem Arms.mathInv_of_steps {S : List FunName} (H : MathStepHyps Obs cons ι ts η Q B rows C Rf Ok S) (arms : Arms) :
      arms.reflectUses.funs ⊆ S → Arms.MathInv Obs cons ι ts η Q B rows C Rf Ok arms := by
    cases arms <;> intro hS
    case nil => exact Arms.MathInv.nil
    case cons alts guard body rest =>
      cases guard
      case none =>
        exact Arms.MathInv.consPlain H.consFacts H.patterns H.push
          (Block.mathInv_of_steps H body (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Arms.mathInv_of_steps H rest (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
      case some g =>
        exact Arms.MathInv.consGuarded H.consFacts H.patterns H.push
          (Expr.mathInv_of_steps H g (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Block.mathInv_of_steps H body (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
          (Arms.mathInv_of_steps H rest (fun y hy => hS (by simp [Arms.reflectUses, ReflectUses.funs_append, hy])))
  termination_by sizeOf arms
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

end
end Benitoite.Release.Refinement.Surface
