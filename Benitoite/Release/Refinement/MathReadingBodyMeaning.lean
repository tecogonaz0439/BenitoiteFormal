import Benitoite.Release.Refinement.MathReadingCallsCovered

/-!
# 本体の意味の土台（試行）

帰納の一歩の導出（`LogicDefs.resultStep_of_obligations`）の前提の一つ、本体の意味（`LogicDefs.BodyMeaning`）を、閉じた
経路の写しから示すための土台を置く。

- 束縛の下の範囲: 番号をずらした環境では、範囲を同じだけずらしても成り立つ（`ScopeHoldsAt.shiftV_of`。`let`・`match` で
  束縛を積むとき）。
- 本体の範囲: 関数の本体の検査の範囲（前の成分の関数と、同じ成分の関数と行の measure の項。`Program.reflectBodyScope`）は、
  順位の小さい適用の結果の篩の行から、引数の環境で成り立つ（`Program.reflectBodyScope_holds`）。
- 呼出しの引数の観測: 型の意味を持つ観測は、型の sort と食い違わない sort へそろえても変わらない
  （`MathMeaning.alignTo_eq`）。呼出しの引数の観測の列（`symArgs`）は、各位置でそろえが値を変えなければ、引数の項の値の
  列である（`symArgs_some_eq`）。
- 本体の意味の言明: 写しの場合の列の意味（`Surface.ReflectCasesMeaning`。読む位置の呼出しの条件、guard が真の場合が
  あること、guard が真の場合の値の意味）と、各行の本体の写しの場合の列がこの意味を満たせば本体の意味が成り立つこと
  （`Surface.Program.reflectDefsWith_bodyMeaning_of_cases`）。帰納の段のうち、`if` の段（`Surface.reflectIte_meaning`）と、
  場合ごとに続きを写す段（`Surface.reflectGuardedMapM_meaning`。ブロックの束縛・`match` の照合する値）を置いた。場合の列の
  意味を本体の写しの帰納の全体で示すことは、まだしていない。
- 多相の呼出しの型引数の sort: 型変数の適用（`Ty.tapp`）を持たない型の写しの位置を型引数の sort の割当で読むと、型引数を
  代入した型の sort である（`Ty.resolve_reflectSlot_subst`）。呼出しの写しの署名の型引数の sort は、呼出しの型引数に呼ぶ
  側の型引数を代入した型の列の sort である（`reflectInstSig_resolvedTypeArgs_subst`）。読む位置の呼出しの前提
  （`LogicDefs.CallArgsPre`）の型引数の列の sort の一致に使う。

閉じた型引数の列 `ts` には、型の代入の補題（`TypeSubst`）を通らず、代入した型の数学の意味（`MathMeaning`）の上で直接
示す形を取る。最後に、結果の篩を持つ単相の自己再帰の表（`SumToExample.table`）で、帰納の仮定と本体の範囲を使って本体の
意味を示し、停止の義務の意味と合わせて、0 以上の全ての引数で停止し結果が 0 以上であることを導く例を置く。
-/
namespace Benitoite.Release.Refinement

/-! ## 束縛の下の範囲 -/

/-- 番号をずらした環境（ずらした番号で元の環境を読む）では、範囲を同じだけずらしても成り立つ。`let`・`match` で束縛を
積むときに使う。 -/
theorem ScopeHoldsAt.shiftV_of {cons : ConName → Option ConDecl} {L : LogicDefs} {ι : SymbolModel}
    {η η' : ObservationEnvModel} {A : ResultScope} {k c : Nat}
    (hη : ∀ i, η' (shiftIndex k c i) = η i) (h : ScopeHoldsAt cons L ι η A) :
    ScopeHoldsAt cons L ι η' (A.shiftV k c) := by
  refine ⟨by simpa only [ResultScope.shiftV_allowed] using h.1, ?_⟩
  intro fs m' hm g hg d hd ts os k' n hk hn h0 hlt
  cases hA : A.recursion with
  | none => simp [ResultScope.shiftV, hA] at hm
  | some p =>
    obtain ⟨fs₀, m⟩ := p
    simp only [ResultScope.shiftV, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have he : (termBind (fun i => some (.var (shiftIndex k c i))) m).interpret ι η' = m.interpret ι η := by
      have hf : (fun i => η' (shiftIndex k c i)) = η := funext hη
      simp only [termBind]
      rw [Term.interpret_rename_model m (shiftIndex k c) η', hf]
    exact h.2 _ m hA g hg d hd ts os k' n hk (by rw [← he]; exact hn) h0 hlt

/-- 観測の列を先頭に置いた環境（`ObservationEnvModel.bindArgs`）では、範囲を列の長さだけずらしても成り立つ。 -/
theorem ScopeHoldsAt.bindArgs {cons : ConName → Option ConDecl} {L : LogicDefs} {ι : SymbolModel}
    {η : ObservationEnvModel} {A : ResultScope} (os : List (Option Observation)) (h : ScopeHoldsAt cons L ι η A) :
    ScopeHoldsAt cons L ι (η.bindArgs os) (A.shiftV os.length 0) :=
  ScopeHoldsAt.shiftV_of (ObservationEnvModel.bindArgs_shift η os) h

/-! ## 呼出しの引数の観測 -/

/-- 型の意味を持つ観測は、型の sort と食い違わない sort へそろえても変わらない。 -/
theorem MathMeaning.alignTo_eq {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {a : Ty} {o : Option Observation} {x : Option «Sort»} (h : MathMeaning cons ι η a o)
    (hx : ∀ s, x = some s → a.sort? = some s) : Observation.alignTo x o = o := by
  cases x with
  | none => rfl
  | some s =>
    obtain ⟨ob, rfl, hob⟩ := h.observed (hx s rfl)
    simp [Observation.alignTo, hob]

/-- 呼出しの引数の観測の列は、各位置で引数の値を署名の位置の sort へそろえても変わらなければ、引数の項の値の列である。 -/
theorem symArgs_some_eq {ι : SymbolModel} {η : ObservationEnvModel} :
    (ss : List SortSlot) → (xs : List Term) →
    (∀ (i : Nat) (x : Term), xs[i]? = some x →
      Observation.alignTo ((ss[i]?).bind SortSlot.viewSort) (x.interpret ι η) = x.interpret ι η) →
    symArgs ι η ss (xs.map some) = xs.map (·.interpret ι η)
  | _, [], _ => rfl
  | [], x :: xs, h => by
      rw [List.map_cons, symArgs_cons]
      have h0 := h 0 x rfl
      simp only [List.getElem?_nil, Option.bind_none] at h0
      simp only [List.head?_nil, Option.bind_none, List.tail_nil, List.map_cons]
      rw [h0, symArgs_some_eq [] xs (fun i y hy => by
        have := h (i + 1) y (by simpa using hy)
        simpa using this)]
  | s :: ss, x :: xs, h => by
      rw [List.map_cons, symArgs_cons]
      have h0 := h 0 x rfl
      simp only [List.getElem?_cons_zero, Option.bind_some] at h0
      simp only [List.head?_cons, Option.bind_some, List.tail_cons, List.map_cons]
      rw [h0, symArgs_some_eq ss xs (fun i y hy => by
        have := h (i + 1) y (by simpa using hy)
        simpa using this)]

namespace Surface

/-! ## 本体の範囲 -/

/-- 定義の表の行の成分の番号は関数の成分の番号で、行は関数の行である。 -/
theorem Program.reflectDefsWith_lookup_component {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {g : FunName} {dg : LogicDef}
    (h : (p.reflectDefsWith formation guideOf U R choice).lookup g = some dg) :
    dg.component = p.reflectComponent U g ∧ p.reflectDefRow? formation guideOf U R choice g = some dg := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (g, dg) ∈ p.reflectDefsWith formation guideOf U R choice := by
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_, hrow⟩ := Program.reflectDefsWith_mem hm
  exact ⟨(Program.reflectDefRow?_component hrow).1, hrow⟩

/-- 関数 `f` の本体の検査の範囲: 結果の篩を使える関数は `f` より前の成分の関数、`recursion` は `f` と同じ成分の関数と
measure の項 `m`。 -/
def Program.reflectBodyScope (p : Program) (U : ReflectUniverse) (f : FunName) (m : Term) : ResultScope :=
  ⟨p.reflectNames.filter (fun g => decide (p.reflectComponent U g < p.reflectComponent U f)),
    some (p.reflectNames.filter (fun g => p.reflectComponent U g == p.reflectComponent U f), m)⟩

/-- 本体の範囲の成り立ち: 定義の表の行 `d` の measure の項 `m` があり、代入した型の数学の意味を満たす引数では、順位の
小さい適用の結果の篩の行の成り立ちから、標準のモデルに型引数の割当を置いた記号の意味と引数の環境で、本体の範囲が
成り立つ（`ScopeHoldsAt.of_fuelRank` の `hallowed`・`hrec` を行の成分と measure から満たす）。 -/
theorem Program.reflectBodyScope_holds {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {cons : ConName → Option ConDecl} {ι' : SymbolModel}
    {f : FunName} {d : LogicDef} {ts : List Ty} {os : List (Option Observation)}
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d)
    (hargs : MathArgs cons ι' (d.params.map (·.subst ts [])) os)
    (IH : ∀ g ts' os', RankLt ((p.reflectDefsWith formation guideOf U R choice).fuelRank g (Ty.typeArgSorts ts') os')
        ((p.reflectDefsWith formation guideOf U R choice).fuelRank f (Ty.typeArgSorts ts) os) →
      (p.reflectDefsWith formation guideOf U R choice).ResultHoldsAt cons
        (p.reflectDefsWith formation guideOf U R choice).standardModel g ts' os') :
    ∃ m, LogicDef.measureTerm? d.params.length d.params d.measure = some m ∧
      ScopeHoldsAt cons (p.reflectDefsWith formation guideOf U R choice)
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (p.reflectBodyScope U f m) := by
  obtain ⟨hc, hrow⟩ := Program.reflectDefsWith_lookup_component hd
  obtain ⟨m, hm, hmn⟩ := Program.reflectDefRow?_measureAt hrow
    (ι := (p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) hargs
  refine ⟨m, hm, ScopeHoldsAt.of_fuelRank hd IH ?_ ?_⟩
  · intro g hg dg hdg
    simp only [Program.reflectBodyScope, List.mem_filter, decide_eq_true_eq] at hg
    rw [(Program.reflectDefsWith_lookup_component hdg).1, hc]
    exact hg.2
  · intro fs m' hr
    simp only [Program.reflectBodyScope, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨?_, hmn⟩
    intro g hg dg hdg
    simp only [List.mem_filter, beq_iff_eq] at hg
    rw [(Program.reflectDefsWith_lookup_component hdg).1, hc]
    exact hg.2

/-! ## 本体の意味の言明 -/

section CasesMeaning

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- 写しの場合の列の意味: 読む位置の呼出しが条件 `Q` を満たし（`ReflectCasesCallsAll`）、guard が真の場合が少なくとも
一つあり（網羅）、guard が真の場合の項の値は `M` を満たす。 -/
def ReflectCasesMeaning (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) (M : Option Observation → Prop)
    (cs : List ReflectSlotCase) : Prop :=
  ReflectCasesCallsAll ι η Q cs ∧ (∃ c ∈ cs, c.1.interpret ι η = true) ∧
    ∀ c ∈ cs, c.1.interpret ι η = true → ∀ t, c.2.1 = some t → M (t.interpret ι η)

/-- 節の列の値: guard が真の場合があり、guard が真の全ての場合の値が `M` を満たせば、最初に guard が真の節の値も満たす。 -/
theorem clausesValue_of_cases {M : Option Observation → Prop} : (cs : List ReflectCase) →
    (∃ c ∈ cs, c.1.interpret ι η = true) → (∀ c ∈ cs, c.1.interpret ι η = true → M (c.2.1.interpret ι η)) →
    M (LogicDefs.clausesValue ι η (cs.map fun (g, t, _) => (⟨g, t⟩ : LogicClause)))
  | [], ⟨_, hc, _⟩, _ => by cases hc
  | (g, t, a) :: cs, hex, hall => by
      simp only [List.map_cons, LogicDefs.clausesValue]
      split
      · rename_i hg
        exact hall (g, t, a) List.mem_cons_self hg
      · rename_i hg
        apply clausesValue_of_cases cs
        · obtain ⟨c', hc', hg'⟩ := hex
          rcases List.mem_cons.mp hc' with rfl | hm
          · exact absurd hg' hg
          · exact ⟨c', hm, hg'⟩
        · exact fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')

/-- 観測のある結果に移しても、guard が真の場合があることと、guard が真の場合の値の意味は保たれる。 -/
theorem ReflectSlotOut.observed?_meaning {o : ReflectSlotOut} {o' : ReflectOut} (h : o.observed? = some o')
    {Q : CallCond} {M : Option Observation → Prop} (hc : ReflectCasesMeaning ι η Q M o.cases) :
    (∃ c ∈ o'.cases, c.1.interpret ι η = true) ∧
      ∀ c ∈ o'.cases, c.1.interpret ι η = true → M (c.2.1.interpret ι η) := by
  unfold ReflectSlotOut.observed? at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc', hg⟩ := hc.2.1
    obtain ⟨y, hy, he⟩ := mapM_some_of_mem hcs c hc'
    obtain ⟨g, t?, a⟩ := c
    obtain ⟨t, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨_, hy, hg⟩
  · intro c hc'
    obtain ⟨⟨g, t?, a⟩, hm, he⟩ := reflectMapM_mem hcs c hc'
    obtain ⟨t, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
    exact fun hg => hc.2.2 _ hm hg t rfl

/-- guard が真の場合は、guard が偽の場合を除いた列に残る。 -/
theorem reflectLive_mem_of_interpret {cs : List ReflectSlotCase} {c : ReflectSlotCase} (hc : c ∈ cs)
    (hg : c.1.interpret ι η = true) : c ∈ reflectLive cs := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  obtain ⟨g, t, a⟩ := c
  cases g <;> simp_all [Pred.interpret, Pred.atomValue]

/-- 条件で包んだ列の guard が真の場合は、条件が真で、包む前の列の guard が真の場合を包んだものである。 -/
theorem guarded_interpret {p : Pred} {cs : List ReflectSlotCase} {c : ReflectSlotCase}
    (hc : c ∈ cs.map (ReflectSlotCase.guarded p)) (hg : c.1.interpret ι η = true) :
    ∃ c0 ∈ cs, c = ReflectSlotCase.guarded p c0 ∧ p.interpret ι η = true ∧ c0.1.interpret ι η = true := by
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact ⟨c0, hc0, rfl, (reflectAnd_interpret hg).1, (reflectAnd_interpret hg).2⟩

/-- `if` の段の場合の列の意味: 条件の場合の列の呼出しが条件を満たし、条件が真のとき then の列が、偽のとき else の列が
意味を満たせば、二つを条件で包んで並べた列も意味を満たす。 -/
theorem reflectIte_meaning {Q : CallCond} {M : Option Observation → Prop} {cc ys ns : List ReflectSlotCase}
    {p : Pred} (hc : ReflectCasesCallsAll ι η Q cc) (hp : reflectCasesPred? cc = some p)
    (hy : p.interpret ι η = true → ReflectCasesMeaning ι η Q M ys)
    (hn : (reflectNot p).interpret ι η = true → ReflectCasesMeaning ι η Q M ns) :
    ReflectCasesMeaning ι η Q M
      (reflectLive (ys.map (ReflectSlotCase.guarded p) ++ ns.map (ReflectSlotCase.guarded (reflectNot p)))) := by
  refine ⟨reflectIte_callsAll hc hp (fun h => (hy h).1) (fun h => (hn h).1), ?_, ?_⟩
  · cases hpi : p.interpret ι η
    · have hnp : (reflectNot p).interpret ι η = true := by rw [reflectNot_interpret, hpi]; rfl
      obtain ⟨c, hcm, hcg⟩ := (hn hnp).2.1
      exact ⟨ReflectSlotCase.guarded (reflectNot p) c,
        reflectLive_mem_of_interpret (List.mem_append_right _ (List.mem_map_of_mem hcm))
          (reflectAnd_interpret_of hnp hcg), reflectAnd_interpret_of hnp hcg⟩
    · obtain ⟨c, hcm, hcg⟩ := (hy hpi).2.1
      exact ⟨ReflectSlotCase.guarded p c,
        reflectLive_mem_of_interpret (List.mem_append_left _ (List.mem_map_of_mem hcm))
          (reflectAnd_interpret_of hpi hcg), reflectAnd_interpret_of hpi hcg⟩
  · intro c hcm hcg t ht
    rcases List.mem_append.mp (reflectLive_mem hcm) with h1 | h2
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret h1 hcg
      exact (hy hpt).2.2 c0 hc0 hc0g t ht
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret h2 hcg
      exact (hn hpt).2.2 c0 hc0 hc0g t ht

/-- 場合ごとに続きを写す段の場合の列の意味: guard が真の場合があり、各場合の guard の呼出しが条件を満たし、guard が真の
とき続きの写しの場合の列が意味を満たせば、場合ごとに guard で包んで並べた列も意味を満たす（ブロックの束縛・`match` の
照合する値の場合の形）。 -/
theorem reflectGuardedMapM_meaning {Q : CallCond} {M : Option Observation → Prop} {cs : List ReflectSlotCase}
    {F : ReflectSlotCase → Option ReflectSlotOut} {rs : List (List ReflectSlotCase × List MetricObligation)}
    (h : cs.mapM (fun c => (F c).map fun o =>
      ((reflectLive (o.cases.map (ReflectSlotCase.guarded c.1)), o.obligations) :
        List ReflectSlotCase × List MetricObligation)) = some rs)
    (hex : ∃ c ∈ cs, c.1.interpret ι η = true)
    (hcs : ∀ c ∈ cs, c.1.CallsAll ι η Q ∧
      ∀ o, F c = some o → c.1.interpret ι η = true → ReflectCasesMeaning ι η Q M o.cases) :
    ReflectCasesMeaning ι η Q M (rs.flatMap Prod.fst) := by
  refine ⟨reflectGuardedMapM_callsAll h (fun c hc => ⟨(hcs c hc).1, fun o ho hg => ((hcs c hc).2 o ho hg).1⟩),
    ?_, ?_⟩
  · obtain ⟨c, hc, hg⟩ := hex
    obtain ⟨r, hr, he⟩ := mapM_some_of_mem h c hc
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c', hc', hg'⟩ := ((hcs c hc).2 o ho hg).2.1
    exact ⟨ReflectSlotCase.guarded c.1 c', List.mem_flatMap.mpr ⟨_, hr,
      reflectLive_mem_of_interpret (List.mem_map_of_mem hc') (reflectAnd_interpret_of hg hg')⟩,
      reflectAnd_interpret_of hg hg'⟩
  · intro c' hc' hg' t ht
    obtain ⟨r, hr, hc'r⟩ := List.mem_flatMap.mp hc'
    obtain ⟨c, hc, he⟩ := reflectMapM_mem h r hr
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c0, hc0, rfl, hcg, hc0g⟩ := guarded_interpret (reflectLive_mem hc'r) hg'
    exact ((hcs c hc).2 o ho hcg).2.2 c0 hc0 hc0g t ht

end CasesMeaning

/-- 本体の意味の帰着: 定義の表の各行で、前提を満たす適用と順位の小さい適用の停止と結果の篩の下で、本体の写しの場合の
列が場合の列の意味（呼出しの条件は呼ばれる側の前提 `CallArgsPre`、値の条件は代入した結果の型の数学の意味）を満たせば、
表の本体の意味が成り立つ。 -/
theorem Program.reflectDefsWith_bodyMeaning_of_cases {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {cons : ConName → Option ConDecl}
    (hbody : ∀ f ts os r, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ q ∈ r.argumentRefinements,
        q.interpret ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g ts' os', RankLt ((p.reflectDefsWith formation guideOf U R choice).fuelRank g (Ty.typeArgSorts ts') os')
          ((p.reflectDefsWith formation guideOf U R choice).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefsWith formation guideOf U R choice).ArgsPre cons
            (p.reflectDefsWith formation guideOf U R choice).standardModel g ts' os' →
          ∃ N o, (p.reflectDefsWith formation guideOf U R choice).evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefsWith formation guideOf U R choice).ResultHoldsAt cons
          (p.reflectDefsWith formation guideOf U R choice).standardModel g ts' os') →
      ∀ dd g o, p.defs f = some dd → guideOf f = some g →
        dd.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv dd) [] g = some o →
        ReflectCasesMeaning
          ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os)
          ((p.reflectDefsWith formation guideOf U R choice).CallArgsPre cons
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os))
          (MathMeaning cons
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) (r.ret.subst ts []))
          o.cases) :
    (p.reflectDefsWith formation guideOf U R choice).BodyMeaning cons := by
  intro f ts os r hl hlen hw ho hargs hrefs IH
  obtain ⟨_, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  obtain ⟨dd, g, o, out, hd, hg, hoc, hobs, hcl, _⟩ := Program.reflectDefRow?_body hrow
  have hm := hbody f ts os r hl hlen hw ho hargs hrefs IH dd g o hd hg hoc
  rw [hcl]
  obtain ⟨hex, hall⟩ := ReflectSlotOut.observed?_meaning hobs hm
  exact ⟨clausesCallsAll_of_cases _ (ReflectSlotOut.observed?_callsAll hobs hm.1), clausesValue_of_cases _ hex hall⟩

end Surface

/-! ## 例: 結果の篩を持つ単相の自己再帰 -/

namespace SumToExample

open TerminatesExample (intSig)

/-- 篩 `0 <= v`（自己が番号 0）。 -/
def nonNeg : Pred := .le (.integer 0) (.var 0)

/-- 型 `Integer{v | 0 <= v}`。 -/
def natTy : Ty := .refined (.base .integer) nonNeg

/-- 呼出し `sumTo(n - 1)`。 -/
def recCall : Term := .app (.defined "sumTo") intSig [some (.add (.var 0) (.integer (-1)))]

/-- 停止の義務: 呼出しの引数は `n - 1`、経路の条件は `not (n <= 0)`。 -/
def obl : MetricObligation :=
  { callee := "sumTo", arguments := [some (.add (.var 0) (.integer (-1)))], path := [.not (.le (.var 0) (.integer 0))] }

/-- `sumTo(n: Integer{v | 0 <= v}) -> Integer{v | 0 <= v} = if n <= 0 then 0 else n + sumTo(n - 1)`（`decreases n`）の行。
引数の篩と評価の guard は `0 <= n`（同じ成分の関数を呼ばない）。 -/
def row : LogicDef :=
  { sig := intSig, tparams := 0, params := [natTy], ret := natTy, argumentRefinements := [nonNeg],
    evalGuard := nonNeg, resultRefinement := nonNeg,
    clauses := [{ guard := .le (.var 0) (.integer 0), result := .integer 0 },
      { guard := .not (.le (.var 0) (.integer 0)), result := .add (.var 0) recCall }],
    component := 0, measure := .metric (.var 0), obligations := [obl] }

def table : LogicDefs := [("sumTo", row)]

theorem lookup_sumTo {f : FunName} {d : LogicDef} (h : table.lookup f = some d) : f = "sumTo" ∧ d = row := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (f, d) ∈ table := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [table, List.mem_singleton, Prod.mk.injEq] at hm
  exact hm

theorem wellFormed : Surface.LogicDefs.reflectWellFormedOk table = true := by decide

theorem evalGuardOk : table.EvalGuardOk := by
  intro f d hd ι η h
  obtain ⟨_, rfl⟩ := lookup_sumTo hd
  exact h nonNeg (List.mem_singleton_self _)

theorem callSig_obl : obl.callSig? row = some intSig := by
  simp [MetricObligation.callSig?, row, natTy, obl, Ty.erase, ErasedTy.inst,
    Surface.reflectInstSig, intSig, ErasedTy.reflectSlot, ErasedTy.reflectResultData]

theorem natTy_subst (ts : List Ty) : natTy.subst ts [] = natTy.norm :=
  Ty.substAt_nil_of_wf (nr := 0) (nv := 0) ts _
    (by simp [natTy, nonNeg, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore, Ty.core])

/-- 0 以上の整数は、代入した `Integer{v | 0 <= v}` の数学の意味を満たす。 -/
theorem nat_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel} {n : Int}
    (h : 0 ≤ n) (ts : List Ty) : MathMeaning cons ι η (natTy.subst ts []) (some (.integer n)) := by
  rw [natTy_subst, MathMeaning.norm_iff]
  refine MathMeaning.refined_iff.mpr ⟨MathMeaning.integer _ _ _ _, ?_⟩
  simp [nonNeg, Pred.conjuncts, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret,
    ObservationEnvModel.withSelf, Observation.sort, h]

/-- 代入した `Integer{v | 0 <= v}` の数学の意味を満たす観測は、0 以上の整数である。 -/
theorem of_nat_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {o : Option Observation} (ts : List Ty) (h : MathMeaning cons ι η (natTy.subst ts []) o) :
    ∃ n : Int, o = some (.integer n) ∧ 0 ≤ n := by
  rw [natTy_subst, MathMeaning.norm_iff] at h
  obtain ⟨hb, hp⟩ := MathMeaning.refined_iff.mp h
  obtain ⟨ob, rfl, hs⟩ := hb.observed (s := .integer) rfl
  obtain ⟨k, rfl⟩ : ∃ k, ob = .integer k := by cases ob <;> simp_all [Observation.sort]
  have hk := hp nonNeg (by simp [nonNeg, Pred.conjuncts])
  simp [nonNeg, Pred.interpret, Pred.atomValue, integerAs, observeAs, Term.interpret, ObservationEnvModel.withSelf,
    Observation.sort] at hk
  exact ⟨k, rfl, hk⟩

theorem params_subst (ts : List Ty) : row.params.map (·.subst ts []) = [natTy.subst ts []] := rfl

theorem mathArgs_nat {cons : ConName → Option ConDecl} {ι : SymbolModel} {os : List (Option Observation)}
    {ts : List Ty} (h : MathArgs cons ι [natTy.subst ts []] os) : ∃ m : Int, os = [some (.integer m)] ∧ 0 ≤ m := by
  obtain ⟨hl, hm⟩ := h
  match os, hl with
  | [o], _ =>
    obtain ⟨k, rfl, hk⟩ := of_nat_meaning ts (hm 0 _ o rfl rfl)
    exact ⟨k, rfl, hk⟩

theorem mathArgs_of_nat (cons : ConName → Option ConDecl) (ι : SymbolModel) (ts : List Ty) {m : Int} (h : 0 ≤ m) :
    MathArgs cons ι [natTy.subst ts []] [some (.integer m)] := by
  refine ⟨rfl, ?_⟩
  intro i a o ha ho
  match i, ha, ho with
  | 0, ha, ho =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ho
    subst ha ho
    exact nat_meaning h ts

theorem nonNeg_ofArgs (ι : SymbolModel) (x : Int) :
    nonNeg.interpret ι (ObservationEnvModel.ofArgs [some (.integer x)]) = decide (0 ≤ x) :=
  rfl

theorem refinements_of (ι : SymbolModel) {x : Int} (h : 0 ≤ x) :
    ∀ q ∈ row.argumentRefinements, q.interpret ι (ObservationEnvModel.ofArgs [some (.integer x)]) = true := by
  intro q hq
  simp only [row, List.mem_singleton] at hq
  subst hq
  rw [nonNeg_ofArgs]
  simpa using h

/-- 経路の条件 `not (n <= 0)` が真なら、`n` は正である。 -/
theorem pos_of_path {ι : SymbolModel} {m : Int}
    (h : (Pred.not (.le (.var 0) (.integer 0))).interpret ι (ObservationEnvModel.ofArgs [some (.integer m)]) = true) :
    ¬ m ≤ 0 := by
  have : (!(Pred.le (.var 0) (.integer 0)).interpret ι (ObservationEnvModel.ofArgs [some (.integer m)])) = true := h
  rw [ResultStepExample.guard_le] at this
  simpa using this

/-- 停止の義務の意味（ここでは手で示す）。 -/
theorem decrease (cons : ConName → Option ConDecl) : table.ObligationsDecrease cons := by
  intro f d ts os hd _ _ _ hargs _ _ ob hob dg sig hdg hsig hpath
  obtain ⟨rfl, rfl⟩ := lookup_sumTo hd
  simp only [row, List.mem_singleton] at hob
  subst hob
  obtain ⟨_, rfl⟩ := lookup_sumTo hdg
  rw [callSig_obl, Option.some.injEq] at hsig
  subst hsig
  rw [params_subst] at hargs
  obtain ⟨m, rfl, _⟩ := mathArgs_nat hargs
  have hnot := pos_of_path (hpath _ (List.mem_singleton_self _))
  exact ⟨m + -1, m, rfl, rfl, by omega, by omega⟩

/-- 読む位置の同じ成分の呼出しは、停止の義務に対応する。 -/
theorem covered : table.CallsCovered := by
  intro f d hd τs os
  obtain ⟨rfl, rfl⟩ := lookup_sumTo hd
  simp only [row, recCall, LogicDefs.ClausesCallsAll, Pred.CallsAll, Pred.atomCallsAll,
    Term.CallsAll, Term.SlotsCallsAll, and_self, true_and]
  split
  · trivial
  · split
    · rename_i hg2
      intro dg hdg _
      obtain ⟨_, rfl⟩ := lookup_sumTo hdg
      exact ⟨obl, List.mem_singleton_self _, rfl, rfl, callSig_obl, fun p hp => by
        simp only [obl, List.mem_singleton] at hp
        subst hp
        exact hg2⟩
    · trivial

/-- 本体の意味: 帰納の仮定の結果の篩の半分から本体の範囲（`recursion` は `sumTo` と measure の項 `n`）を作り
（`ScopeHoldsAt.of_fuelRank`）、範囲から呼出し `sumTo(n - 1)` の結果が 0 以上であることを読んで、節の値 `n + sumTo(n - 1)`
が 0 以上であることを示す。呼出しの引数は経路の条件 `not (n <= 0)` の下で呼ばれる側の前提を満たす。 -/
theorem body (cons : ConName → Option ConDecl) : table.BodyMeaning cons := by
  intro f ts os d hd hl _ _ hargs _ IH
  obtain ⟨rfl, rfl⟩ := lookup_sumTo hd
  have hts : ts = [] := List.eq_nil_of_length_eq_zero hl
  subst hts
  rw [params_subst] at hargs
  obtain ⟨m, rfl, _⟩ := mathArgs_nat hargs
  have hscope : ScopeHoldsAt cons table (table.standardModel.withTypeArgs (Ty.typeArgSorts []))
      (ObservationEnvModel.ofArgs [some (.integer m)]) ⟨[], some (["sumTo"], .var 0)⟩ :=
    ScopeHoldsAt.of_fuelRank (ts := []) rfl (fun g ts' os' h => (IH g ts' os' h).2)
      (fun g hg => by cases hg)
      (fun fs t hr => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨fun g hg dg hdg => ?_, fun n hn => LogicDef.measureAt_metric_of_interpret rfl hn⟩
        simp only [List.mem_singleton] at hg
        subst hg
        obtain ⟨_, rfl⟩ := lookup_sumTo hdg
        rfl)
  have hrec : ¬ m ≤ 0 → ∃ k : Int,
      table.standardModel.apply (.defined "sumTo") [] [some (.integer (m + -1))] = some (.integer k) ∧ 0 ≤ k := by
    intro hm
    have hres := hscope.2 ["sumTo"] (.var 0) rfl "sumTo" (List.mem_singleton_self _) row rfl []
      [some (.integer (m + -1))] (m + -1) m (LogicDef.measureAt_metric_of_interpret rfl rfl) rfl (by omega) (by omega)
    have hmean := hres row rfl rfl (by simp) (by simp)
      (by rw [params_subst]; exact mathArgs_of_nat cons _ [] (by omega)) (refinements_of _ (by omega))
    exact of_nat_meaning [] hmean
  refine ⟨?_, ?_⟩
  · simp only [row, recCall, LogicDefs.ClausesCallsAll, Pred.CallsAll, Pred.atomCallsAll,
      Term.CallsAll, Term.SlotsCallsAll, and_self, true_and]
    split
    · trivial
    · split
      · rename_i hg2
        have hm := pos_of_path hg2
        refine ⟨[], rfl, row, rfl, rfl, by simp, by simp, ?_, ?_⟩
        · show MathArgs cons _ [natTy.subst [] []] [some (.integer (m + -1))]
          exact mathArgs_of_nat cons _ [] (by omega)
        · exact refinements_of _ (x := m + -1) (by omega)
      · trivial
  · show MathMeaning cons _ _ (natTy.subst [] []) _
    simp only [row, LogicDefs.clausesValue]
    by_cases hm : m ≤ 0
    · have hg : (Pred.le (.var 0) (.integer 0)).interpret (table.standardModel.withTypeArgs (Ty.typeArgSorts []))
          (ObservationEnvModel.ofArgs [some (.integer m)]) = true := by
        rw [ResultStepExample.guard_le]; simpa using hm
      simp only [hg, ↓reduceIte]
      exact nat_meaning (Int.le_refl 0) []
    · have hg : (Pred.le (.var 0) (.integer 0)).interpret (table.standardModel.withTypeArgs (Ty.typeArgSorts []))
          (ObservationEnvModel.ofArgs [some (.integer m)]) = false := by
        rw [ResultStepExample.guard_le]; simpa using hm
      have hg2 : (Pred.not (.le (.var 0) (.integer 0))).interpret
          (table.standardModel.withTypeArgs (Ty.typeArgSorts [])) (ObservationEnvModel.ofArgs [some (.integer m)]) =
            true := by
        show (!(Pred.le (.var 0) (.integer 0)).interpret _ _) = true
        rw [hg]; rfl
      simp only [hg, hg2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hk, hk0⟩ := hrec hm
      have hv : (Term.add (.var 0) recCall).interpret (table.standardModel.withTypeArgs (Ty.typeArgSorts []))
          (ObservationEnvModel.ofArgs [some (.integer m)]) = some (.integer (m + k)) := by
        show (some (Observation.integer (Observation.integerD (some (Observation.integer m)) + Observation.integerD
          (Observation.alignTo (some «Sort».integer)
            (table.standardModel.apply (.defined "sumTo") [] [some (Observation.integer (m + -1))])))) :
              Option Observation) = _
        rw [hk]
        rfl
      rw [hv]
      exact nat_meaning (by omega) []

/-- 0 以上の全ての整数で `sumTo` は停止し、結果は 0 以上の整数である（停止の義務の意味・呼出しの対応・本体の意味から
帰納の一歩の導出を通して得る）。 -/
theorem sumTo_holds (cons : ConName → Option ConDecl) {n : Int} (h : 0 ≤ n) :
    (∃ N o, table.evalFuel N "sumTo" [] [some (.integer n)] = some o) ∧
      ∃ k : Int, table.standardModel.apply (.defined "sumTo") [] [some (.integer n)] = some (.integer k) ∧ 0 ≤ k := by
  have hr := LogicDefs.resultsHold_of_obligations wellFormed evalGuardOk (decrease cons) covered (body cons)
    "sumTo" [] [some (.integer n)]
  have hargs : MathArgs cons (table.standardModel.withTypeArgs (Ty.typeArgSorts [])) (row.params.map (·.subst [] []))
      [some (.integer n)] := by
    rw [params_subst]; exact mathArgs_of_nat cons _ [] h
  refine ⟨hr.1 ⟨row, rfl, rfl, by simp, by simp, hargs, refinements_of _ h⟩, ?_⟩
  exact of_nat_meaning [] (hr.2 row rfl rfl (by simp) (by simp) hargs (refinements_of _ h))

end SumToExample

/-! ## 多相の呼出しの型引数の sort -/

private theorem Ty.sort?_norm_body (a : Ty) : a.norm.sort? = a.sort? := by
  cases a <;> simp only [Ty.norm, Ty.sort?]
  case refined a p =>
    rw [← Ty.sort?_core, Ty.core_refineNorm, Ty.sort?_core]
    exact Ty.sort?_norm_body a
  case dependentFn t => unfold Ty.foldFn; split <;> rfl

/-- 篩を消した位置（`Ty.sortSlot`）を読むと、型の sort である。 -/
theorem SortSlot.resolve_sortSlot (ι : SymbolModel) (a : Ty) : SortSlot.resolve ι a.sortSlot = a.sort? := by
  unfold Ty.sortSlot
  cases a.sort? <;> rfl

/-- 型の代入の像の sort は、正規化の前の写しの sort である。 -/
theorem Ty.sort?_subst_eq_rawBind (a : Ty) (ts : List Ty) :
    (a.subst ts []).sort? = (a.rawBind (typeEnvAt 0 ts [])).sort? :=
  Ty.sort?_norm_body _

/-- 型変数の適用（`Ty.tapp`）を持たない型の写しの位置を、型引数の列の sort の割当で読むと、型引数を代入した型の sort
である。`@reflect` の関数の型パラメータは値の kind に限るので（`Surface.FunDecl.reflectSignatureOk`）、本体の整 kind な型は
`Ty.HasKind.noTapp` からこの前提を満たす。型引数の列の kind は求めない。 -/
theorem Ty.resolve_reflectSlot_subst (ι : SymbolModel) (ts : List Ty) :
    (a : Ty) → a.NoTapp →
      SortSlot.resolve (ι.withTypeArgs (Ty.typeArgSorts ts)) (Ty.reflectSlot a) = (a.subst ts []).sort?
  | .tvar i, _ => by
      rw [Ty.sort?_subst_eq_rawBind]
      simp only [Ty.reflectSlot, SortSlot.resolve, SymbolModel.withTypeArgs, Ty.typeArgSorts, Ty.rawBind,
        typeEnvAt, List.getElem?_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      by_cases h : i < ts.length
      · simp [h]
      · simp [h, Ty.sort?]
  | .refined a p, h => by
      rw [Ty.sort?_subst_eq_rawBind]
      simp only [Ty.NoTapp] at h
      simp only [Ty.reflectSlot, Ty.rawBind, Ty.sort?]
      rw [Ty.resolve_reflectSlot_subst ι ts a h, Ty.sort?_subst_eq_rawBind]
  | .tapp _ _, h => by simp [Ty.NoTapp] at h
  | .base _, _ | .opaque .., _ | .data .., _ | .list .., _ | .fn .., _ | .reference .., _ | .lazy .., _
  | .cont .., _ | .map .., _ | .set .., _ | .bytes, _ | .dict .., _ | .ctor .., _
  | .dependentFn .., _ | .external .., _ | .scoped .., _ | .pathBases, _ | .scopePattern .., _ => by
      rw [Ty.sort?_subst_eq_rawBind]
      simp only [Ty.reflectSlot, SortSlot.resolve_sortSlot]
      simp [Ty.rawBind, Ty.sort?]

/-- 呼出しの写しの署名（`Surface.reflectInstSig`）の型引数を、呼ぶ側の型引数の列の sort の割当で読むと、呼出しの型引数に
呼ぶ側の型引数を代入した型の列の sort の列である（型変数の適用を持たない型引数のとき）。読む位置の呼出しの前提
`LogicDefs.CallArgsPre` の型引数の列の候補（`as.map (·.subst ts [])`）が、sort の一致を満たす。 -/
theorem reflectInstSig_resolvedTypeArgs_subst (ι : SymbolModel) (ts as : List Ty) (args : List ErasedTy)
    (res : ErasedTy) (h : ∀ a ∈ as, a.NoTapp) :
    (Surface.reflectInstSig (as.map Ty.erase) args res).resolvedTypeArgs (ι.withTypeArgs (Ty.typeArgSorts ts)) =
      Ty.typeArgSorts (as.map (·.subst ts [])) := by
  simp only [SymbolSig.resolvedTypeArgs, Surface.reflectInstSig, List.map_map, Ty.typeArgSorts]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply, ErasedTy.reflectSlot_erase]
  exact Ty.resolve_reflectSlot_subst ι ts a (h a ha)


end Benitoite.Release.Refinement
