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
満たし、整数の sort を持つ。 -/
def LogicDef.BodyTypeArgsSafe (r : LogicDef) : Prop :=
  (∀ cl ∈ r.clauses, cl.guard.TypeArgsSafe r.argTable ∧ cl.result.TypeArgsSafe r.argTable ∧
      cl.result.SlotIn r.argTable r.ret.reflectSlot) ∧
    (∀ ob ∈ r.obligations, Surface.MetricObligation.ArgsSafe r.argTable ob) ∧
    ∀ t, r.measure = .metric t → t.TypeArgsSafe r.argTable ∧ t.SortsAs r.argTable .integer

/-- 行全体の型変数の位置の条件: 宣言の篩の条件と本体から作る部分の条件。 -/
def LogicDef.RowTypeArgsSafe (r : LogicDef) : Prop := r.DeclTypeArgsSafe ∧ r.BodyTypeArgsSafe

/-! ## 行の具体化の保存

型変数の番号 `c` から先に篩を消した型の列 `ts` を代入した行（`LogicDef.instClauses`・`instObligations`・`instMeasure`）
について、宣言の篩の具体化（`LogicDef.instDecl_interpret`・`instDecl_typeArgsSafe`）と同じ形で、意味と条件の保存を述べる。
停止の義務の型引数（`MetricObligation.typeArgs`）は具体化しないので、ここでは扱わない。 -/

/-- 条件を満たす項のスロットの列の項は、条件を満たす。 -/
theorem Term.TypeArgsSafeSlots.of_mem {S : List SortSlot} :
    {xs : List (Option Term)} → Term.TypeArgsSafeSlots S xs → ∀ {t : Term}, some t ∈ xs → t.TypeArgsSafe S
  | [], _, _, h => by cases h
  | none :: xs, hs, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact Term.TypeArgsSafeSlots.of_mem (xs := xs) hs h
  | some _ :: xs, hs, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact hs.1
      · exact Term.TypeArgsSafeSlots.of_mem (xs := xs) hs.2 h

/-- 項のスロットの列の代入（各スロットの項を `Term.substTypeAt` で写す）で、条件は保たれる（位置を代入した表の下で）。 -/
theorem Term.typeArgsSafeSlots_map_substTypeAt (c : Nat) (ts : List ErasedTy) {S : List SortSlot}
    {xs : List (Option Term)} (h : Term.TypeArgsSafeSlots S xs) :
    Term.TypeArgsSafeSlots (S.map (SortSlot.substTypeAt c ts)) (xs.map (Option.map (Term.substTypeAt c ts))) := by
  have h' := Term.typeArgsSafeSlots_substTypeAt c ts xs h
  rw [Term.mapSigsSlots_eq_map] at h'
  exact h'

/-- 条件を満たす行の具体化した節・停止の義務の項・measure は、具体化した引数の表に合う環境で、代入から作った割当の下の
元の項と述語と同じ意味を持つ。 -/
theorem LogicDef.instBody_interpret {r : LogicDef} (h : r.BodyTypeArgsSafe) {c : Nat} {ts : List ErasedTy}
    {ι : SymbolModel} {η : ObservationEnvModel} (hη : η.WellSorted ι (r.instArgTable c ts)) :
    (∀ cl ∈ r.clauses, (cl.substTypeAt c ts).guard.interpret ι η = cl.guard.interpret (ι.substTypeAt c ts) η ∧
        (cl.substTypeAt c ts).result.interpret ι η = cl.result.interpret (ι.substTypeAt c ts) η) ∧
      (∀ ob ∈ r.obligations,
        (∀ t, some t ∈ ob.arguments → (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η) ∧
          ∀ p ∈ ob.path, (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η) ∧
      ∀ t, r.measure = .metric t → r.instMeasure c ts = .metric (t.substTypeAt c ts) ∧
        (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η := by
  refine ⟨?_, ?_, ?_⟩
  · intro cl hcl
    obtain ⟨h1, h2, _⟩ := h.1 cl hcl
    exact ⟨Pred.interpret_substTypeAt_of_safe hη h1, Term.interpret_substTypeAt_of_safe hη h2⟩
  · intro ob hob
    obtain ⟨ha, hp⟩ := h.2.1 ob hob
    exact ⟨fun t ht => Term.interpret_substTypeAt_of_safe hη (Term.TypeArgsSafeSlots.of_mem ha ht),
      fun p hp' => Pred.interpret_substTypeAt_of_safe hη (hp p hp')⟩
  · intro t ht
    refine ⟨?_, Term.interpret_substTypeAt_of_safe hη (h.2.2 t ht).1⟩
    simp only [LogicDef.instMeasure, ht, MeasureKind.substTypeAt]

/-- 条件を満たす行の具体化した節・停止の義務の項・measure は、具体化した引数の表と具体化した結果の位置の下で条件を
満たす（具体化を重ねられる）。measure の項は整数の sort を持つままである。 -/
theorem LogicDef.instBody_typeArgsSafe {r : LogicDef} (h : r.BodyTypeArgsSafe) (c : Nat) (ts : List ErasedTy) :
    (∀ cl ∈ r.instClauses c ts, cl.guard.TypeArgsSafe (r.instArgTable c ts) ∧
        cl.result.TypeArgsSafe (r.instArgTable c ts) ∧
        cl.result.SlotIn (r.instArgTable c ts) (r.ret.reflectSlot.substTypeAt c ts)) ∧
      (∀ ob ∈ r.instObligations c ts, Surface.MetricObligation.ArgsSafe (r.instArgTable c ts) ob) ∧
      ∀ t, r.instMeasure c ts = .metric t →
        t.TypeArgsSafe (r.instArgTable c ts) ∧ t.SortsAs (r.instArgTable c ts) .integer := by
  refine ⟨?_, ?_, ?_⟩
  · intro cl hcl
    simp only [LogicDef.instClauses, List.mem_map] at hcl
    obtain ⟨cl0, hc0, rfl⟩ := hcl
    obtain ⟨h1, h2, h3⟩ := h.1 cl0 hc0
    exact ⟨Pred.typeArgsSafe_substTypeAt c ts _ h1, Term.typeArgsSafe_substTypeAt c ts _ h2,
      Term.slotIn_substTypeAt c ts h3⟩
  · intro ob hob
    simp only [LogicDef.instObligations, List.mem_map] at hob
    obtain ⟨ob0, hob0, rfl⟩ := hob
    obtain ⟨ha, hp⟩ := h.2.1 ob0 hob0
    refine ⟨Term.typeArgsSafeSlots_map_substTypeAt c ts ha, ?_⟩
    intro p hp'
    simp only [MetricObligation.substTermsAt, List.mem_map] at hp'
    obtain ⟨p0, hp0, rfl⟩ := hp'
    exact Pred.typeArgsSafe_substTypeAt c ts p0 (hp p0 hp0)
  · intro t ht
    simp only [LogicDef.instMeasure] at ht
    cases hm : r.measure with
    | metric e =>
      rw [hm] at ht
      simp only [MeasureKind.substTypeAt, MeasureKind.metric.injEq] at ht
      subst ht
      obtain ⟨h1, h2⟩ := h.2.2 e hm
      exact ⟨Term.typeArgsSafe_substTypeAt c ts e h1, Term.sortsAs_substTypeAt c ts h2⟩
    | listLength i =>
      rw [hm] at ht
      simp only [MeasureKind.substTypeAt, reduceCtorEq] at ht
    | dataSize i =>
      rw [hm] at ht
      simp only [MeasureKind.substTypeAt, reduceCtorEq] at ht

/-- 行全体の具体化の意味の保存: 宣言の篩（`LogicDef.instDecl_interpret`）と本体から作る部分（`LogicDef.instBody_interpret`）。 -/
theorem LogicDef.instRow_interpret {r : LogicDef} (h : r.RowTypeArgsSafe) {c : Nat} {ts : List ErasedTy}
    {ι : SymbolModel} {η : ObservationEnvModel} :
    ((hη : η.WellSorted ι (r.instArgTable c ts)) →
      ((∀ p ∈ r.argumentRefinements, (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η) ∧
        (r.instEvalGuard c ts).interpret ι η = r.evalGuard.interpret (ι.substTypeAt c ts) η) ∧
      (∀ cl ∈ r.clauses, (cl.substTypeAt c ts).guard.interpret ι η = cl.guard.interpret (ι.substTypeAt c ts) η ∧
          (cl.substTypeAt c ts).result.interpret ι η = cl.result.interpret (ι.substTypeAt c ts) η) ∧
        (∀ ob ∈ r.obligations,
          (∀ t, some t ∈ ob.arguments → (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η) ∧
            ∀ p ∈ ob.path, (p.substTypeAt c ts).interpret ι η = p.interpret (ι.substTypeAt c ts) η) ∧
        ∀ t, r.measure = .metric t → r.instMeasure c ts = .metric (t.substTypeAt c ts) ∧
          (t.substTypeAt c ts).interpret ι η = t.interpret (ι.substTypeAt c ts) η) ∧
    ((hη : η.WellSorted ι (r.instResultTable c ts)) →
      (r.instResultRefinement c ts).interpret ι η = r.resultRefinement.interpret (ι.substTypeAt c ts) η) :=
  ⟨fun hη => ⟨(LogicDef.instDecl_interpret h.1).1 hη, LogicDef.instBody_interpret h.2 hη⟩,
    (LogicDef.instDecl_interpret h.1).2⟩

/-- 行全体の具体化の条件の保存: 宣言の篩（`LogicDef.instDecl_typeArgsSafe`）と本体から作る部分
（`LogicDef.instBody_typeArgsSafe`）。 -/
theorem LogicDef.instRow_typeArgsSafe {r : LogicDef} (h : r.RowTypeArgsSafe) (c : Nat) (ts : List ErasedTy) :
    ((∀ p ∈ r.instArgumentRefinements c ts, p.TypeArgsSafe (r.instArgTable c ts)) ∧
        (r.instEvalGuard c ts).TypeArgsSafe (r.instArgTable c ts) ∧
        (r.instResultRefinement c ts).TypeArgsSafe (r.instResultTable c ts)) ∧
      (∀ cl ∈ r.instClauses c ts, cl.guard.TypeArgsSafe (r.instArgTable c ts) ∧
          cl.result.TypeArgsSafe (r.instArgTable c ts) ∧
          cl.result.SlotIn (r.instArgTable c ts) (r.ret.reflectSlot.substTypeAt c ts)) ∧
        (∀ ob ∈ r.instObligations c ts, Surface.MetricObligation.ArgsSafe (r.instArgTable c ts) ob) ∧
        ∀ t, r.instMeasure c ts = .metric t →
          t.TypeArgsSafe (r.instArgTable c ts) ∧ t.SortsAs (r.instArgTable c ts) .integer :=
  ⟨LogicDef.instDecl_typeArgsSafe h.1 c ts, LogicDef.instBody_typeArgsSafe h.2 c ts⟩

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

/-- 整数の項の measure は、宣言の型の引数の表について型変数の位置の条件を満たし、整数の sort を持つ。`decreases` の項は
写しの項で、型が整数のものだけを受ける。既定の measure は型が整数の引数の変数、再帰しない関数の measure は整数の定数で
ある。 -/
theorem Program.reflectMeasure_metric_safe {p : Program} {U : ReflectUniverse}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : Def} {t : Term}
    (h : p.reflectMeasure U choice f d = some (.metric t)) :
    t.TypeArgsSafe (ReflectTermEnv.paramTable d.params) ∧ t.SortsAs (ReflectTermEnv.paramTable d.params) .integer := by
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
        have hs := Expr.reflectTerm?_safe (Program.reflectTermEnv_safe p d) heq0
        exact ⟨hs.1, hs.2⟩
      · cases ht'
    · cases ht'
  · split at h
    · split at h
      · rename_i c _
        split at h
        · rename_i hfit
          cases c with
          | listArg i => simp only [DefaultMeasureChoice.toMeasure, Option.some.injEq, reduceCtorEq] at h
          | dataArg i => simp only [DefaultMeasureChoice.toMeasure, Option.some.injEq, reduceCtorEq] at h
          | integerArg i =>
            simp only [DefaultMeasureChoice.toMeasure, Option.some.injEq, MeasureKind.metric.injEq] at h
            subst h
            refine ⟨trivial, ?_⟩
            simp only [DefaultMeasureChoice.fits] at hfit
            split at hfit
            · rename_i a ha
              have hlt : i < d.params.length := (List.getElem?_eq_some_iff.mp ha).1
              show (d.params.reverse.map Ty.reflectSlot)[d.params.length - 1 - i]? = some (.fixed .integer)
              rw [List.getElem?_map, List.getElem?_reverse (by omega)]
              have hi : d.params.length - 1 - (d.params.length - 1 - i) = i := by omega
              rw [hi, ha]
              simp only [Ty.reflectInteger] at hfit
              split at hfit
              · rename_i hs
                simp [hs]
              · cases hfit
            · cases hfit
        · cases h
      · cases h
    · cases h
      exact ⟨trivial, rfl⟩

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
