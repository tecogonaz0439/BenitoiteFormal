import Benitoite.Release.Refinement.Surface.ReflectResolved
import Benitoite.Release.Refinement.Surface.ReflectEraseRangesRows
import Benitoite.Release.Refinement.Surface.ReflectTypeArgsSafe
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 定義の表の行の型変数の位置の条件

実入口の定義の表（`Program.reflectDefs`）の各行が、行の引数の表（`LogicDef.argTable`）について型変数の位置の条件を
満たすことを示す。宣言の篩の条件は `LogicDef.DeclTypeArgsSafe`、本体から作る節・停止の義務・measure の条件は
`LogicDef.BodyTypeArgsSafe` で、行全体の条件 `LogicDef.RowTypeArgsSafe` はその連言である。

行の引数と結果の型は宣言の型から範囲の変数を消した型（`Ty.eraseRanges`）で、範囲を消しても sort の位置は変わらない
（`Program.reflectDefRow?_argTable`・`_slots`）。そこで、本体の写しの結果の安全（`ReflectOut.SafeAt`。宣言の型の引数の表と
結果の位置で述べる）を、行の引数の表と結果の位置で述べ直せる。範囲の引数を持つ関数（開いた経路で検査する関数）も覆う。 -/

namespace Benitoite.Release.Refinement

/-- 行の本体から作る部分の型変数の位置の条件。節の guard と結果の項は行の引数の表について条件を満たし、結果の項は行の
結果の型の位置にある。停止の義務は条件 `MetricObligation.ArgsSafe` を満たす。measure が整数の項なら、その項も条件を
満たす。 -/
def LogicDef.BodyTypeArgsSafe (r : LogicDef) : Prop :=
  (∀ cl ∈ r.clauses, cl.guard.TypeArgsSafe r.argTable ∧ cl.result.TypeArgsSafe r.argTable ∧
      cl.result.SlotIn r.argTable r.ret.reflectSlot) ∧
    (∀ ob ∈ r.obligations, Surface.MetricObligation.ArgsSafe r.argTable ob) ∧
    ∀ t, r.measure = .metric t → t.TypeArgsSafe r.argTable

/-- 行全体の型変数の位置の条件: 宣言の篩の条件と本体から作る部分の条件。 -/
def LogicDef.RowTypeArgsSafe (r : LogicDef) : Prop := r.DeclTypeArgsSafe ∧ r.BodyTypeArgsSafe

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

/-- 整数の項の measure は、宣言の型の引数の表について型変数の位置の条件を満たす。`decreases` の項は写しの項で、既定の
measure は引数の変数、再帰しない関数の measure は整数の定数である。 -/
theorem Program.reflectMeasure_metric_safe {p : Program} {U : ReflectUniverse}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : Def} {t : Term}
    (h : p.reflectMeasure U choice f d = some (.metric t)) :
    t.TypeArgsSafe (ReflectTermEnv.paramTable d.params) := by
  unfold Program.reflectMeasure at h
  split at h
  · obtain ⟨t', ht', heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    unfold Program.reflectDecreasesTerm? at ht'
    split at ht'
    · rename_i t0 heq0
      dsimp only at ht'
      split at ht'
      · cases ht'
        exact (Expr.reflectTerm?_safe (Program.reflectTermEnv_safe p d) heq0).1
      · cases ht'
    · cases ht'
  · split at h
    · split at h
      · rename_i c _
        split at h
        · cases c <;> simp only [DefaultMeasureChoice.toMeasure, Option.some.injEq, MeasureKind.metric.injEq,
            reduceCtorEq] at h
          subst h
          trivial
        · cases h
      · cases h
    · cases h
      trivial

/-- 行の本体から作る部分の条件（行ごと）: 行の元の定義の本体の写しの結果が、宣言の型の引数の表と結果の位置について
安全なら、行は `LogicDef.BodyTypeArgsSafe` を満たす。 -/
theorem Program.reflectDefRow?_bodyTypeArgsSafe {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (h : p.reflectDefRow? formation guideOf U R choice f = some r)
    (hbody : ∀ d g, p.defs f = some d → guideOf f = some g → ∀ out, p.reflectBodyOut? formation U f d g = some out →
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot) :
    r.BodyTypeArgsSafe := by
  obtain ⟨d0, hd0, ha, _⟩ := Program.reflectDefRow?_argTable h
  obtain ⟨d1, hd1, _, hret, _⟩ := Program.reflectDefRow?_slots h
  rw [hd0] at hd1
  obtain rfl := Option.some.inj hd1
  have hr := h
  unfold Program.reflectDefRow? at hr
  split at hr
  · cases hr
  · obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp hr
    rw [hd0] at hd
    obtain rfl := Option.some.inj hd
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨g, hg, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨out, hout, hr⟩ := Option.map_eq_some_iff.mp hr
    have hsafe := hbody d0 g hd0 hg out hout
    have hcl : r.clauses = out.cases.map (fun (g, t, _) => (⟨g, t⟩ : LogicClause)) := by rw [← hr]
    have hob : r.obligations = out.obligations.map MetricObligation.eraseRanges := by rw [← hr]
    have hmeas : r.measure = m := by rw [← hr]
    refine ⟨?_, ?_, ?_⟩
    · intro cl hcl'
      rw [hcl] at hcl'
      obtain ⟨⟨g0, t0, a0⟩, hc, rfl⟩ := List.mem_map.mp hcl'
      obtain ⟨h1, h2, h3, _⟩ := hsafe.1 (g0, t0, a0) hc
      rw [ha, hret]
      exact ⟨h1, h2, h3⟩
    · intro ob hob'
      rw [hob] at hob'
      obtain ⟨ob0, hob0, rfl⟩ := List.mem_map.mp hob'
      rw [ha]
      exact (MetricObligation.argsSafe_eraseRanges _ _).mpr (hsafe.2 ob0 hob0)
    · intro t ht
      rw [hmeas] at ht
      subst ht
      rw [ha]
      exact Program.reflectMeasure_metric_safe hm

/-- 行の本体から作る部分の条件（表の全ての行）: `reflectNames` の各関数の本体の写しの結果が安全なら、実入口の定義の表の
全ての行は `LogicDef.BodyTypeArgsSafe` を満たす。 -/
theorem Program.reflectDefs_body_safe_of_bodies {q : Check.Input} {p : Program}
    (hbody : ∀ f d g, f ∈ p.reflectNames → p.defs f = some d → p.reflectGuideFor? q f = some g →
      ∀ out, p.reflectBodyOut? q.formation (.ofInput q) f d g = some out →
        out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot) :
    ∀ f r, (f, r) ∈ p.reflectDefs q → r.BodyTypeArgsSafe := by
  intro f r hm
  obtain ⟨hf, hr⟩ := Program.reflectDefRow?_of_mem_reflectDefs hm
  exact Program.reflectDefRow?_bodyTypeArgsSafe hr (fun d g hd hg => hbody f d g hf hd hg)

/-- 行の本体から作る部分の条件（表層の入口の前提、閉じた経路と開いた経路の両方。準備で本体が変わってもよい）:
`Program.reflectDefs_out_safe_of_entry` と同じ前提の下で、実入口の定義の表の全ての行は `LogicDef.BodyTypeArgsSafe` を
満たす。 -/
theorem Program.reflectDefs_body_safe_of_entry {q : Check.Input} {p : Program}
    (hc : CheckTables.checkProgram q p = .ok ())
    (hs : ∀ f d, f ∈ p.reflectNames → p.defs f = some d → CheckDeclarations.DefSupport q d)
    (hq : q.formation.Sound q.D.core)
    (hentry : p.reflectEntryOk q = true)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∀ f r, (f, r) ∈ p.reflectDefs q → r.BodyTypeArgsSafe := by
  refine Program.reflectDefs_body_safe_of_bodies ?_
  intro f d g hf hd hg out hout
  obtain ⟨i, hi⟩ := Program.idxOf?_of_reflectGuideFor? hg
  obtain ⟨g', hg', hsafe⟩ := Program.reflectBodyOut?_safe_of_entry_resolved_any (U := .ofInput q) hc hi hd
    (hs _ _ hf hd) hq hentry hf hcomplete hcons hlook hwiden hprim hops
  rw [hg] at hg'
  cases hg'
  exact hsafe out hout

/-- 行全体の条件（表層の実入口）: 実入口 `CheckAccept.checkProgramAccepted` が成功し、`reflectNames` の関数の定義の支持と、
写しの環境と型付けの入力の対応の前提（`Program.reflectDefs_out_safe_of_entry` の前提のうち、実入口の成功から出ない
もの）を満たせば、実入口の定義の表の全ての行は `LogicDef.RowTypeArgsSafe` を満たす。宣言の篩の条件は実入口の表の検査
（`Program.reflectTableOk`）から、本体から作る部分の条件は本体の写しの安全から得る。 -/
theorem CheckAccept.checkProgramAccepted_reflectDefs_safe {q : Check.Input} {A : CheckAccept.AcceptInput} {p : Program}
    (h : CheckAccept.checkProgramAccepted q A p = .ok ())
    (hs : ∀ f d, f ∈ p.reflectNames → p.defs f = some d → CheckDeclarations.DefSupport q d)
    (hq : q.formation.Sound q.D.core)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames) (hcons : q.D.cons = p.cons)
    (hlook : ∀ g x, p.lookupFun Def.toFunDecl (@accessorDecl) testerDecl g = some x → q.D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → p.reflectFunKind g = none →
      ∀ d' : FunDecl, q.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree q) (hops : ReflectOpInputsAgree q) :
    ∀ f r, (f, r) ∈ p.reflectDefs q → r.RowTypeArgsSafe := fun f r hm =>
  ⟨Program.declTypeArgsSafe_of_tableOk (CheckAccept.checkProgramAccepted_reflect_table h) f r hm,
    Program.reflectDefs_body_safe_of_entry (CheckAccept.checkProgramAccepted_ok h).1 hs hq
      (CheckAccept.checkProgramAccepted_reflect_entry h) hcomplete hcons hlook hwiden hprim hops f r hm⟩

end Benitoite.Release.Refinement.Surface
