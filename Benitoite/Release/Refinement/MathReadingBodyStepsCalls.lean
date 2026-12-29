import Benitoite.Release.Refinement.MathReadingBodyStepsBlock

/-! # 本体の帰納法の段: 一つの引数の呼出しとパイプの段

一つの引数の組込み・判定の関数・幅を広げる変換の呼出しとパイプの段と、閉じた経路の入口の前提の出どころを置く。 -/

namespace Benitoite.Release.Refinement.Surface

/-! ## 一つの引数の呼出しの段

呼ばれる側の分類（判定の関数・幅を広げる変換・組込みの関数）と、それぞれの腕が置く入力の事実は仮定に置く。入力と写しの環境の
事実は `Ok` から読む。引数が値の引数（`Expr.argValueOf?`）を持つかで、値の腕と評価する腕に分ける。 -/

/-- 一つの引数の呼出しの式の引数の有限支持と写しの断片の判定。 -/
theorem Expr.call1_arg {q : Check.Input} {Rf : ReflectEnv} {f : FunName} {ts' : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {tail : Bool}
    (hs : Check.ExprSupport q (.call (.funName f ts' es xs) labels [0] (.cons e .nil)))
    (ho : (Expr.call (.funName f ts' es xs) labels [0] (.cons e .nil)).reflectOk Rf tail = true) :
    Check.ExprSupport q e ∧ e.reflectOk Rf false = true := by
  refine ⟨Check.ExprsSupport.mem (Check.ExprSupport.callFunName_inputs hs).2.2.2 e (by simp [Exprs.reflectList]), ?_⟩
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Exprs.reflectOk_mem ho.2 e (by simp [Exprs.reflectList])

/-- 一つの引数の判定の関数の呼出し。 -/
theorem Expr.MathInv.callTester1 {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {e : Expr} (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callTester1 k.reading k.transport (hagree q E k.ok) htest hev k.subst k.facts
      (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callTester1Value k.reading k.transport (hagree q E k.ok) htest hev k.subst k.facts
      k.locals k.calls k.path

/-- 一つの引数の幅を広げる変換の呼出し。 -/
theorem Expr.MathInv.callWiden1 {f : FunName} (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  obtain ⟨hse, hoe⟩ := Expr.call1_arg hs ho
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callWiden1 k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
      hev k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callWiden1Value k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok)
      (hacc q E k.ok) hev k.subst k.facts k.locals k.calls k.path

/-- 一つの引数の組込みの関数の呼出し（結果の種が決まった関数）。 -/
theorem Expr.MathInv.callPrim1 (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.call (.primName b ts' es xs) labels [0] (.cons e .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hse : Check.ExprSupport q e := by
    simp only [Check.ExprSupport] at hs
    exact hs.2.1
  have hoe : e.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    split at ho
    · simp only [Exprs.reflectOkExcept, Bool.and_eq_true, Bool.or_eq_true] at ho
      simpa using ho.2.1
    · simp only [Exprs.reflectOk, Bool.and_eq_true] at ho
      exact ho.2.1
  cases hev : e.argValueOf? with
  | none =>
    exact Expr.MathMeaningAtIn.callPrim1 k.reading k.transport (hpa q E k.ok) hslot hlen hev k.ctx k.subst k.facts
      (ih q Δ Γ Φ R .other E path ηΓ hse hoe k)
  | some v =>
    exact Expr.MathMeaningAtIn.callPrim1Value k.reading k.transport (hpa q E k.ok) hslot hlen hev k.subst k.facts
      k.locals k.calls k.path

/-- `String.charactersIn` の呼出し。値の引数を持たない引数があれば評価する腕、全ての引数が値の引数を持てば値の腕を取る。
写しの断片の判定（`reflectPrimArgsOk`）が引数の数を三つに決める。 -/
theorem Expr.MathInv.callCharactersIn (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.call (.primName "String.charactersIn" ts' es xs) labels positions args) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hok : reflectPrimArgsOk "String.charactersIn" positions args.reflectList = true ∧
      args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ⟨ho.1.2, by simpa using ho.2⟩
  by_cases hmix : ∃ e ∈ args.reflectList, e.argValueOf? = none
  · exact Expr.MathMeaningAtIn.callCharactersInDirect k.reading k.transport (hpa q E k.ok) hmix k.subst k.facts
      k.calls k.path (fun e he _ => Expr.MathInv.mem_other ih hs.2 hok.2 k e he)
  · have hall : ∀ e ∈ args.reflectList, ∃ v, e.argValueOf? = some v := by
      intro e he
      cases hv : e.argValueOf? with
      | none => exact absurd ⟨e, he, hv⟩ hmix
      | some v => exact ⟨v, rfl⟩
    have hlen : args.reflectList.length = 3 := by
      have h1 := hok.1
      unfold reflectPrimArgsOk at h1
      simp only [beq_self_eq_true, ↓reduceIte] at h1
      split at h1
      · rename_i o ho3
        exact reflectArgsInOrder_args_length ho3
      · cases h1
    match args, hlen, hall with
    | .cons e1 (.cons e2 (.cons e3 .nil)), _, hall =>
      obtain ⟨v1, hv1⟩ := hall e1 (by simp [Exprs.reflectList])
      obtain ⟨v2, hv2⟩ := hall e2 (by simp [Exprs.reflectList])
      obtain ⟨v3, hv3⟩ := hall e3 (by simp [Exprs.reflectList])
      exact Expr.MathMeaningAtIn.callCharactersInValues k.reading k.transport (hpa q E k.ok) hv1 hv2 hv3 k.subst
        k.facts k.locals k.calls k.path

/-! ## パイプの段

左辺は末尾でない位置で読む。右辺の分類と腕が置く入力の事実は、一つの引数の呼出しと同じく仮定に置き、`Ok` から読む。 -/

/-- 右辺が判定の関数の名前のパイプ。 -/
theorem Expr.MathInv.pipeTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeTester k.reading k.transport (hagree q E k.ok) htest k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が幅を広げる変換の名前のパイプ。 -/
theorem Expr.MathInv.pipeWiden {f : FunName} (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.funName f ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeWiden k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
    k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が結果の種が決まった組込みの関数の名前のパイプ。 -/
theorem Expr.MathInv.pipePrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.primName b ts' es xs)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipePrim k.reading k.transport (hpa q E k.ok) hslot hlen k.ctx k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.2 k)

/-- 右辺が構成子の値のパイプ。 -/
theorem Expr.MathInv.pipeConValue (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {l : Expr} {c : ConName} {us : List Ty} {names : List String} {ps : List Ty}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.conValue c us names ps)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk] at ho
  exact Expr.MathMeaningAtIn.pipeConValue k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst
    k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho k)

/-- 右辺が構成子の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeConCall (hcons : ∀ q E, Ok q E → cons = q.D.core.cons ∧ CheckFormation.Input.Sound q.formation q.D.core)
    {l : Expr} {c : ConName} {us : List Ty} {args : Exprs} (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.conCall c us args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeConCall k.reading k.transport (hcons q E k.ok).1 (hcons q E k.ok).2 k.ctx hs k.subst
    k.facts (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho.2 k)

/-- 右辺が引数の無い判定の関数の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallTester {Renv : ReflectEnv} (hagree : ∀ q E, Ok q E → ReflectInputsAgree q B E Renv)
    {f : FunName} {c : ConName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} (htest : B.testerOf f = some c) (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeCallTester k.reading k.transport (hagree q E k.ok) htest k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

/-- 右辺が引数の無い幅を広げる変換の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallWiden {f : FunName}
    (hwd : ∀ q E, Ok q E → ∀ fd, q.D.funs f = some fd → reflectWidenDeclOk fd = true)
    (htest : B.testerOf f = none) (hsig : ∀ q E, Ok q E → E.sigOf f = none)
    (hacc : ∀ q E, Ok q E → E.accessorOf f = none) {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr}
    {labels : List (Option String)} (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  simp only [Expr.reflectOk, Bool.and_eq_true] at ho
  exact Expr.MathMeaningAtIn.pipeCallWiden k.reading k.transport (hwd q E k.ok) htest (hsig q E k.ok) (hacc q E k.ok)
    k.ctx k.subst k.facts (ih q Δ Γ Φ R .other E path ηΓ hs.1 ho.1.2 k)

/-- 右辺が引数の無い組込みの関数の呼出しのパイプ（結果の種が決まった関数）。 -/
theorem Expr.MathInv.pipeCallPrim (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {b : PrimName} {s : «Sort»}
    (hslot : reflectPrimResultSlot b = some (.fixed s)) (hlen : (reflectPrimParamSorts b).length = 1)
    {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)}
    (ih : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok (.pipe l (.call (.primName b ts' es xs) labels [] .nil)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have hol : l.reflectOk Rf false = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    exact ho.1.2
  exact Expr.MathMeaningAtIn.pipeCallPrim k.reading k.transport (hpa q E k.ok) hslot hlen k.ctx k.subst k.facts
    (ih q Δ Γ Φ R .other E path ηΓ hs.1 hol k)

/-- 右辺が `String.charactersIn` の呼出しのパイプ。 -/
theorem Expr.MathInv.pipeCallCharactersIn (hpa : ∀ q E, Ok q E → ReflectPrimRetAgree q.B) {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (ihl : Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok l)
    (ih : ∀ e ∈ args.reflectList, Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok e) :
    Expr.MathInv Obs cons ι ts η Q B rows C Rf Ok
      (.pipe l (.call (.primName "String.charactersIn" ts' es xs) labels positions args)) := by
  intro q Δ Γ Φ R p E path ηΓ hs ho k
  have ho' : (l.reflectOk Rf false = true) ∧ args.reflectOk Rf = true := by
    simp only [Expr.reflectOk, Bool.and_eq_true] at ho
    refine ⟨ho.1.2, ?_⟩
    simpa using ho.2
  exact Expr.MathMeaningAtIn.pipeCallCharactersIn k.reading k.transport (hpa q E k.ok) k.subst k.facts
    (ihl q Δ Γ Φ R .other E path ηΓ hs.1 ho'.1 k) (Expr.MathInv.mem_other ih hs.2.2 ho'.2 k)

/-! ## 閉じた経路の入口の前提の出どころ -/

/-- 網羅の判定の一覧の辿り: 一覧の `k` 番から辿る判定が通れば、一覧の `j` 番の名前の定義で `reflect` を持つものは、位置
`[0] ++ [k + j]` で網羅の判定に通る。 -/
theorem reflectCoverageNamed_get {q : Check.Input} {p : Program} :
    ∀ (ns : List FunName) (k j : Nat) {f : FunName} {d : Def}, reflectCoverageNamed q p ns k = true →
      ns[j]? = some f → p.defs f = some d → d.reflect.isSome = true →
      d.reflectCoverageOk {q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f}
        ([0] ++ [k + j]) = true
  | [], _, _, _, _, _, hj, _, _ => by simp at hj
  | n :: ns, k, 0, f, d, h, hj, hd, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [reflectCoverageNamed, hd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.1 with h1 | h1
    · rw [h1] at hr; cases hr
    · simpa using h1
  | n :: ns, k, j + 1, f, d, h, hj, hd, hr => by
    simp only [List.getElem?_cons_succ] at hj
    simp only [reflectCoverageNamed, Bool.and_eq_true] at h
    have h2 := reflectCoverageNamed_get ns (k + 1) j h.2 hj hd hr
    rwa [show k + 1 + j = k + (j + 1) by omega] at h2

/-- 表の行を持つ関数の定義は `reflect` を持ち、名前は `reflect` の関数の一覧にある。 -/
theorem Program.reflectDefsWith_reflect {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} {d : Def} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some d) : d.reflect.isSome = true ∧ p.reflectNames.contains f = true := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  unfold Program.reflectAdmitted at hadm
  rw [hd] at hadm
  simp only [Bool.and_eq_true] at hadm
  have hf := hadm.1.1.1.1
  unfold Program.isReflectFun Program.reflectFunKind at hf
  simp only [Bool.and_eq_true] at hf
  refine ⟨?_, hf.1⟩
  have h2 := hf.2
  simp only [Program.lookupFun, hd] at h2
  exact h2

/-- 閉じた経路の入口の前提の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査と網羅の判定が通り、入力が健全で、
一覧が完全で、定義の支持があれば、表の行を持ち、範囲の仮引数を持たず、本体が範囲の節を持たない関数の定義について、
本体の再検査が通り、名前の数が仮引数の数以上で、結果の型と案内が有限支持で、案内で写しが網羅される。再検査の入力は、
関数の写しの入力（`Program.reflectFunInput`）である。 -/
theorem Program.reflectEntry_of_checkProgram_at {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    {g : Check.Guide} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some dd) (hg : p.reflectGuideFor? q f = some g) (hk : dd.rangeParams = [])
    (hb : RangeClauseSource.block dd.body = false) :
    ∃ (path : List Nat), Def.ReflectRechecked (p.reflectFunInput q f) path dd g ∧
      dd.params.length ≤ dd.names.length ∧
      dd.ret.Support (· ∈ (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms) ∧
      g.Support (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd).formation.atoms ∧
      dd.body.reflectCoveredWith (CheckDeclarations.definitionInput (p.reflectFunInput q f) dd) g = true := by
  obtain ⟨i, d', hi, hd', hgd⟩ := Program.reflectGuideFor?_eq hg
  rw [hid] at hi hd'
  rw [hd] at hd'
  cases hd'
  obtain ⟨g', hg', hr⟩ := Program.reflectGuideFor?_rechecked_of_identity hid hc hi hd hk hb
  rw [hg] at hg'
  cases hg'
  have hfi : p.reflectFunInput q f =
      { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } := by
    simp only [Program.reflectFunInput, hid]
  rw [hfi] at hgd
  obtain ⟨dd', hdd', hdict, hv⟩ := Program.reflectDefsWith_callee_def hl
  rw [hd] at hdd'
  cases hdd'
  have hfacts := Program.callArmFacts_of_checkProgram hid hc hq hn hds hd hdict hv
  have hret := (telBodyEnd_support _ [] [] (fun _ _ h => by simp at h) hfacts.1).2
  rw [telBodyEnd_signatureTel_nil _ _ _ _ _ hfacts.2.1] at hret
  obtain ⟨hrs, hnames⟩ := Program.reflectDefsWith_reflect hl hd
  have hcov' : reflectCoverageNamed q p q.defs 0 = true := by
    unfold Program.reflectCoverageOk at hcov
    have hne : p.reflectNames.isEmpty = false := by
      cases hrn : p.reflectNames with
      | nil => rw [hrn] at hnames; simp at hnames
      | cons _ _ => rfl
    simpa [hne, hid] using hcov
  have hidx : q.defs[i]? = some f := by
    obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hi
    rw [List.getElem?_eq_getElem hlt, heq]
  have hcd := reflectCoverageNamed_get q.defs 0 i hcov' hidx hd hrs
  rw [Nat.zero_add] at hcd
  have hgs := Program.reflectGuideFor?_support hg
  rw [hid] at hgs
  rw [hfi]
  exact ⟨_, hr, hfacts.2.1, hret, hgs, Def.reflectCoveredWith_of_guide hk hb hcd hgd⟩

/-- `Program.reflectEntry_of_checkProgram_at` の、再検査の入力を存在で包んだ形。 -/
theorem Program.reflectEntry_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse}
    {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {dd : Def}
    {g : Check.Guide} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    (hd : p.defs f = some dd) (hg : p.reflectGuideFor? q f = some g) (hk : dd.rangeParams = [])
    (hb : RangeClauseSource.block dd.body = false) :
    ∃ (q' : Check.Input) (path : List Nat), Def.ReflectRechecked q' path dd g ∧
      dd.params.length ≤ dd.names.length ∧
      dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q' dd).formation.atoms) ∧
      g.Support (CheckDeclarations.definitionInput q' dd).formation.atoms ∧
      dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q' dd) g = true :=
  ⟨_, Program.reflectEntry_of_checkProgram_at hid hc hq hn hds hcov hl hd hg hk hb⟩

/-- 表の行を持つ関数の本体は、写しの断片の判定に末尾の位置で通る（行は宣言の受け入れ `Program.reflectAdmitted` の後に
作る）。本体の帰納法の入口の、写しの断片の前提である。 -/
theorem Program.reflectDefsWith_body_reflectOk {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef} {d : Def}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) (hd : p.defs f = some d) :
    d.body.reflectOk R true = true := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  exact (Program.reflectAdmitted_def_ok hadm hd).2.2

/-- 閉じた経路の入口の前提 `hentry`（`Program.reflectDefsWith_bodyMeaning_of_entry`）の出どころ: 準備が恒等で、プログラムの
検査と網羅の判定が通り、入力が健全で、一覧が完全で、定義の支持があり、表の行を持つ全ての関数が範囲の仮引数と範囲の節を
持たなければ、プログラムの写しの表（`Program.reflectDefs`）で `hentry` が成り立つ。範囲の仮引数か範囲の節を持つ関数は
開いた経路で再検査する。 -/
theorem Program.reflectDefs_entry_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false) :
    ∀ f r dd g, (p.reflectDefs q).lookup f = some r → p.defs f = some dd → p.reflectGuideFor? q f = some g →
      ∃ (q' : Check.Input) (path : List Nat), Def.ReflectRechecked q' path dd g ∧
        dd.params.length ≤ dd.names.length ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q' dd).formation.atoms) ∧
        g.Support (CheckDeclarations.definitionInput q' dd).formation.atoms ∧
        dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q' dd) g = true :=
  fun _ _ _ _ hl hd hg =>
    Program.reflectEntry_of_checkProgram hid hc hq hn hds hcov hl hd hg (hclosed _ _ _ hl hd).1 (hclosed _ _ _ hl hd).2

/-- 本体の意味の閉じた経路（プログラムの検査から入口を出す形）: `Program.reflectDefsWith_bodyMeaning_of_entry` の入口の前提
`hentry` を、プログラムの検査と網羅の判定から出す（`Program.reflectDefs_entry_of_checkProgram`）。ブロックの言明 `hblock` は
仮定のまま残す。 -/
theorem Program.reflectDefs_bodyMeaning_of_checkProgram {q : Check.Input} {p : Program}
    {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d) (hcov : p.reflectCoverageOk q = true)
    (hclosed : ∀ f r dd, (p.reflectDefs q).lookup f = some r → p.defs f = some dd →
      dd.rangeParams = [] ∧ RangeClauseSource.block dd.body = false)
    (hblock : ∀ f ts os r dd g q' path, (p.reflectDefs q).lookup f = some r →
      p.defs f = some dd → p.reflectGuideFor? q f = some g → Def.ReflectRechecked q' path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefs q).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefs q).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefs q).ArgsPre cons (p.reflectDefs q).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefs q).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefs q).ResultHoldsAt cons (p.reflectDefs q).standardModel g' ts' os') →
      ObservationEnvModel.MathCtxSubst cons
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      (p.reflectTermEnv dd).MathLocals
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      Block.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ r.obligations) cons
        ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os)
        (fun g' s a =>
          (p.reflectDefs q).CallArgsPre cons
            ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a ∧
          (p.reflectDefs q).CallCovered r
            ((p.reflectDefs q).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a)
        (p.reflectBodyEnv q.formation (.ofInput q) f) dd.body (CheckDeclarations.definitionInput q' dd)
        (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) [] dd.tparams (dd.params.foldl Ctx.extend []) [] (some dd.ret)
        .tail (p.reflectTermEnv dd) [] (ObservationEnvModel.ofArgs os)) :
    (p.reflectDefs q).BodyMeaning cons :=
  Program.reflectDefsWith_bodyMeaning_of_entry hread
    (Program.reflectDefs_entry_of_checkProgram hid hc hq hn hds hcov hclosed) hblock

end Benitoite.Release.Refinement.Surface
