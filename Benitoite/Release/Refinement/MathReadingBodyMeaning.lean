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
  （`LogicDefs.CallArgsPre`）の型引数の列の sort の一致に使う。呼出しの型引数に呼ぶ側の閉じた型引数を代入した列は閉じて
  いて（`typeArgs_subst_closed`）、仮引数の型への二つの代入は一つの代入に合成できる（`Ty.subst_subst_typeArgs`）。
- 場合の列の意味の段（観測の無い値も運ぶ）: 真偽値の場合の列から作る条件の真偽（`Surface.reflectCasesPred?_interpret`）、
  観測の無い引数を含む呼出しの引数の観測の列（`symArgs_eq_bind`。引数の型の数学の意味からの形は
  `symArgs_eq_bind_of_meaning`）、子の場合の列の直積と、直積から節点の項・述語を作る段
  （`Surface.reflectProduct_meaning`・`Surface.reflectCombine_meaning`・`Surface.reflectCombinePred_meaning`）、否定の段
  （`Surface.reflectNotCases_meaning`）。
- 網羅の数学の読みの版（照合する値が整数・真偽値の型の場合）: 型付けの網羅の判定（`Check.exhaustive`）が通れば、整数の
  パターンを持たない選択肢の列には、数学の整数（担い手の範囲の外を含む）や真偽値の観測で照合の条件が真になる選択肢が
  ある（`Surface.reflectMatch_integer_covered_of_check`・`Surface.reflectMatch_boolean_covered_of_check`）。篩が偽の型には
  数学の読みの観測が無い（`MathMeaning.not_falsity`）。data・リストの照合する値の版は、まだ示していない。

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

/-- 呼出しの引数の観測の列（項を持たない位置 `none` を含む一般の形）: 項を持つ位置でそろえが値を変えず、項を持たない
位置の署名の見方が文字列でなければ、引数の観測の列は各位置の値（項の値。項を持たない位置は `none`）の列である。 -/
theorem symArgs_eq_bind {ι : SymbolModel} {η : ObservationEnvModel} :
    (ss : List SortSlot) → (xs : List (Option Term)) →
    (∀ (i : Nat) (x : Term), xs[i]? = some (some x) →
      Observation.alignTo ((ss[i]?).bind SortSlot.viewSort) (x.interpret ι η) = x.interpret ι η) →
    (∀ i : Nat, xs[i]? = some none → (ss[i]?).bind SortSlot.viewSort ≠ some .string) →
    symArgs ι η ss xs = xs.map (·.bind (Term.interpret ι η))
  | _, [], _, _ => rfl
  | ss, x :: xs, hs, hn => by
      have hhead : ss.head? = ss[0]? := by cases ss <;> rfl
      have htail : ∀ i : Nat, ss.tail[i]? = ss[i + 1]? := by intro i; cases ss <;> simp
      have ih := symArgs_eq_bind ss.tail xs
        (fun i y hy => by rw [htail]; exact hs (i + 1) y (by simpa using hy))
        (fun i hy => by rw [htail]; exact hn (i + 1) (by simpa using hy))
      rw [symArgs_cons, List.map_cons, ih, hhead]
      cases x with
      | none =>
        have h0 := hn 0 rfl
        congr 1
        revert h0
        generalize (ss[0]?).bind SortSlot.viewSort = v
        intro h0
        cases v with
        | none => rfl
        | some s => cases s <;> first | rfl | exact absurd rfl h0
      | some t =>
        congr 1
        exact hs 0 t rfl

/-- 呼出しの引数の観測の列（引数の型の数学の意味から）: 項を持つ位置の値が引数の型の数学の意味を満たし、署名の位置の
見方が型の sort と食い違わず、項を持たない位置の見方が文字列でなければ、引数の観測の列は各位置の値の列である。 -/
theorem symArgs_eq_bind_of_meaning {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ss : List SortSlot} {xs : List (Option Term)} {as : List Ty} {ηs : Nat → ObservationEnvModel}
    (hm : ∀ (i : Nat) (x : Term), xs[i]? = some (some x) →
      ∃ a, as[i]? = some a ∧ MathMeaning cons ι (ηs i) a (x.interpret ι η))
    (hsort : ∀ (i : Nat) (a : Ty) (s : «Sort»), as[i]? = some a → (ss[i]?).bind SortSlot.viewSort = some s →
      a.sort? = some s)
    (hn : ∀ i : Nat, xs[i]? = some none → (ss[i]?).bind SortSlot.viewSort ≠ some .string) :
    symArgs ι η ss xs = xs.map (·.bind (Term.interpret ι η)) :=
  symArgs_eq_bind ss xs (fun i x hx => by
    obtain ⟨a, ha, hma⟩ := hm i x hx
    exact MathMeaning.alignTo_eq hma (fun s hs => hsort i a s ha hs)) hn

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
    some (p.reflectNames.filter (fun g => p.reflectComponent U g == p.reflectComponent U f), m), []⟩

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
一つあり（網羅）、guard が真の場合の値（項の値。項を持たない値は `none`）は `M` を満たす。 -/
def ReflectCasesMeaning (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) (M : Option Observation → Prop)
    (cs : List ReflectSlotCase) : Prop :=
  ReflectCasesCallsAll ι η Q cs ∧ (∃ c ∈ cs, c.1.interpret ι η = true) ∧
    ∀ c ∈ cs, c.1.interpret ι η = true → M (c.2.1.bind (Term.interpret ι η))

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
    exact fun hg => hc.2.2 _ hm hg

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
  · intro c hcm hcg
    rcases List.mem_append.mp (reflectLive_mem hcm) with h1 | h2
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret h1 hcg
      exact (hy hpt).2.2 c0 hc0 hc0g
    · obtain ⟨c0, hc0, rfl, hpt, hc0g⟩ := guarded_interpret h2 hcg
      exact (hn hpt).2.2 c0 hc0 hc0g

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
  · intro c' hc' hg'
    obtain ⟨r, hr, hc'r⟩ := List.mem_flatMap.mp hc'
    obtain ⟨c, hc, he⟩ := reflectMapM_mem h r hr
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c0, hc0, rfl, hcg, hc0g⟩ := guarded_interpret (reflectLive_mem hc'r) hg'
    exact ((hcs c hc).2 o ho hcg).2.2 c0 hc0 hc0g

/-! ### 真偽値の場合の列の条件 -/

/-- 選言の列が真であるのは、列のどれかが真のときに限る。 -/
theorem reflectOrList_interpret : (ps : List Pred) →
    ((reflectOrList ps).interpret ι η = true ↔ ∃ p ∈ ps, p.interpret ι η = true)
  | [] => by simp [reflectOrList, Pred.interpret, Pred.atomValue]
  | [p] => by simp [reflectOrList]
  | p :: q :: ps => by
      show (Pred.or p (reflectOrList (q :: ps))).interpret ι η = true ↔ _
      simp only [Pred.interpret, Bool.or_eq_true, reflectOrList_interpret (q :: ps), List.mem_cons, or_and_right,
        exists_or, exists_eq_left]

/-- 真偽値の項の述語が真であるのは、項の値が真のときに限る。 -/
theorem reflectBoolAtom_interpret (t : Term) :
    (reflectBoolAtom t).interpret ι η = true ↔ t.interpret ι η = some (.boolean true) := by
  unfold reflectBoolAtom
  split
  · simp [Pred.interpret, Pred.atomValue, Term.interpret]
  · simp [Pred.interpret, Pred.atomValue, Term.interpret]
  · simp only [Pred.interpret, Pred.atomValue, observeAs, Term.interpret]
    cases ht : t.interpret ι η with
    | none => simp [Observation.default, Observation.compare, Comparison.fromEqLt, Observation.sort]
    | some o =>
      by_cases hs : o.sort = .boolean
      · cases o <;> simp_all [Observation.sort, Observation.compare, Comparison.fromEqLt]
      · have hne : o ≠ .boolean true := fun h => hs (by subst h; rfl)
        simp only [hs, ↓reduceIte]
        simp [hne, Observation.default, Observation.compare, Comparison.fromEqLt, Observation.sort]

private theorem boolAtomCase_interpret {g : Pred} {t : Term} {q : Pred}
    (hq : (match reflectBoolAtom t with
      | .falsity => none
      | a => some (reflectAnd g a) : Option Pred) = some q) :
    q.interpret ι η = true ↔ g.interpret ι η = true ∧ (reflectBoolAtom t).interpret ι η = true := by
  revert hq
  generalize reflectBoolAtom t = a0
  intro hq
  cases a0 <;> first
    | (cases hq; exact ⟨reflectAnd_interpret, fun h => reflectAnd_interpret_of h.1 h.2⟩)
    | cases hq

private theorem boolAtomCase_some {g : Pred} {t : Term} (ha : (reflectBoolAtom t).interpret ι η = true) :
    ∃ q, (match reflectBoolAtom t with
      | .falsity => none
      | a => some (reflectAnd g a) : Option Pred) = some q := by
  revert ha
  generalize reflectBoolAtom t = a0
  intro ha
  cases a0 <;> first | exact ⟨_, rfl⟩ | simp [Pred.interpret, Pred.atomValue] at ha

private theorem casesPredPair {c : ReflectSlotCase} {b : Pred × Term}
    (he : (if c.2.2 == ErasedTy.sort .boolean then c.2.1.map fun t => (c.1, t) else (none : Option (Pred × Term))) =
      some b) :
    b.1 = c.1 ∧ c.2.1 = some b.2 := by
  split at he
  · obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨rfl, ht'⟩
  · cases he

/-- 真偽値の場合の列が真になる条件（`reflectCasesPred?`）が真であるのは、guard が真で値が真の場合があるときに限る。 -/
theorem reflectCasesPred?_interpret {cs : List ReflectSlotCase} {p : Pred} (h : reflectCasesPred? cs = some p) :
    p.interpret ι η = true ↔
      ∃ c ∈ cs, c.1.interpret ι η = true ∧ c.2.1.bind (Term.interpret ι η) = some (.boolean true) := by
  unfold reflectCasesPred? at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [reflectOrList_interpret]
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨⟨g, t⟩, hm, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨c, hc, he⟩ := reflectMapM_mem hbs (g, t) hm
    obtain ⟨h1, h2⟩ := casesPredPair he
    have hgt := (boolAtomCase_interpret hq).mp hqt
    refine ⟨c, hc, ?_, ?_⟩
    · have h1' : g = c.1 := h1
      rw [← h1']; exact hgt.1
    · rw [h2]; exact (reflectBoolAtom_interpret t).mp hgt.2
  · rintro ⟨c, hc, hg, hv⟩
    obtain ⟨⟨g, t⟩, hb, he⟩ := mapM_some_of_mem hbs c hc
    obtain ⟨h1, h2⟩ := casesPredPair he
    have h1' : g = c.1 := h1
    have h2' : c.2.1 = some t := h2
    rw [h2'] at hv
    have ha : (reflectBoolAtom t).interpret ι η = true := (reflectBoolAtom_interpret t).mpr (by simpa using hv)
    obtain ⟨q, hq⟩ := boolAtomCase_some (g := g) ha
    exact ⟨q, List.mem_filterMap.mpr ⟨(g, t), hb, hq⟩,
      (boolAtomCase_interpret hq).mpr ⟨by rw [h1']; exact hg, ha⟩⟩

/-! ### 直積で組む段 -/

/-- 二つの列の要素ごとの関係（子の場合の列と、子の値の条件の列の対応に使う）。 -/
inductive ListForall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall₂ R [] []
  | cons {x y xs ys} : R x y → ListForall₂ R xs ys → ListForall₂ R (x :: xs) (y :: ys)

/-- 子の場合の列の意味の列から、子の読む位置の呼出しの条件を取り出す。 -/
theorem forall₂_casesCallsAll {Q : CallCond} :
    {css : List (List ReflectSlotCase)} → {Ms : List (Option Observation → Prop)} →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) css Ms → ∀ cs ∈ css, ReflectCasesCallsAll ι η Q cs
  | [], [], .nil => fun _ h => by cases h
  | _ :: _, _ :: _, .cons h1 h2 => fun cs hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h1.1
      · exact forall₂_casesCallsAll h2 cs hc

/-- 子の場合の列の直積: 各子の列が意味を満たせば、guard が真の組があり、guard が真の組の各値は子の値の条件を満たす。 -/
theorem reflectProduct_meaning {Q : CallCond} :
    {css : List (List ReflectSlotCase)} → {Ms : List (Option Observation → Prop)} →
    ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) css Ms →
    (∃ x ∈ reflectProduct css, x.1.interpret ι η = true) ∧
      ∀ x ∈ reflectProduct css, x.1.interpret ι η = true →
        ListForall₂ (fun (v : ReflectValue) (M : Option Observation → Prop) => M (v.1.bind (Term.interpret ι η)))
          x.2 Ms
  | [], [], .nil => by
      refine ⟨⟨(.truth, []), by simp [reflectProduct], by simp [Pred.interpret, Pred.atomValue]⟩, ?_⟩
      intro x hx _
      simp only [reflectProduct, List.mem_singleton] at hx
      subst hx
      exact .nil
  | cs :: rest, M :: Ms, .cons hc hr => by
      obtain ⟨ihex, ihall⟩ := reflectProduct_meaning hr
      refine ⟨?_, ?_⟩
      · obtain ⟨⟨g, t, a⟩, hcm, hg⟩ := hc.2.1
        obtain ⟨⟨g', xs⟩, hxm, hg'⟩ := ihex
        refine ⟨(reflectAnd g g', (t, a) :: xs), ?_, reflectAnd_interpret_of hg hg'⟩
        simp only [reflectProduct]
        exact List.mem_flatMap.mpr ⟨(g, t, a), hcm, List.mem_map.mpr ⟨(g', xs), hxm, rfl⟩⟩
      · intro x hx hxg
        simp only [reflectProduct] at hx
        obtain ⟨⟨g, t, a⟩, hcm, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨⟨g', xs⟩, hr', rfl⟩ := List.mem_map.mp hx
        have hgg := reflectAnd_interpret hxg
        exact .cons (hc.2.2 (g, t, a) hcm hgg.1) (ihall (g', xs) hr' hgg.2)

/-- 述語の二つの場合: guard が真のとき述語の真偽の値が `M` を満たせば、guard が真なら guard が真の場合があり、guard が
真の場合の値は `M` を満たす。 -/
theorem reflectPredCases_meaning {M : Option Observation → Prop} {g P : Pred}
    (hP : g.interpret ι η = true → M (some (.boolean (P.interpret ι η)))) :
    (g.interpret ι η = true → ∃ c ∈ reflectPredCases g P, c.1.interpret ι η = true) ∧
      ∀ c ∈ reflectPredCases g P, c.1.interpret ι η = true → M (c.2.1.bind (Term.interpret ι η)) := by
  refine ⟨fun hg => ?_, fun c hc hcg => ?_⟩
  · cases hp : P.interpret ι η
    · have hn : (reflectNot P).interpret ι η = true := by rw [reflectNot_interpret, hp]; rfl
      exact ⟨_, reflectLive_mem_of_interpret (List.mem_cons_of_mem _ List.mem_cons_self)
        (reflectAnd_interpret_of hg hn), reflectAnd_interpret_of hg hn⟩
    · exact ⟨_, reflectLive_mem_of_interpret List.mem_cons_self (reflectAnd_interpret_of hg hp),
        reflectAnd_interpret_of hg hp⟩
  · have hc' := reflectLive_mem hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · have h := reflectAnd_interpret hcg
      have hm := hP h.1
      rw [h.2] at hm
      simpa [Term.interpret] using hm
    · have h := reflectAnd_interpret hcg
      have hm := hP h.1
      have hpf : P.interpret ι η = false := by
        have := h.2
        rw [reflectNot_interpret] at this
        simpa using this
      rw [hpf] at hm
      simpa [Term.interpret] using hm

/-- 値の場合: guard が真のとき値が `M` を満たし、真偽値の型の値の項が真偽値を持てば、guard が真なら guard が真の場合が
あり、guard が真の場合の値は `M` を満たす。 -/
theorem reflectTermCases_meaning {M : Option Observation → Prop} {g : Pred} {x : ReflectValue}
    (hx : g.interpret ι η = true → M (x.1.bind (Term.interpret ι η)) ∧
      ((x.2 == ErasedTy.sort .boolean) = true → ∀ t, x.1 = some t → ∃ b, t.interpret ι η = some (.boolean b))) :
    (g.interpret ι η = true → ∃ c ∈ reflectTermCases g x, c.1.interpret ι η = true) ∧
      ∀ c ∈ reflectTermCases g x, c.1.interpret ι η = true → M (c.2.1.bind (Term.interpret ι η)) := by
  obtain ⟨t?, a⟩ := x
  cases t? with
  | none =>
    simp only [reflectTermCases, List.mem_singleton]
    exact ⟨fun hg => ⟨_, rfl, hg⟩, fun c hc hcg => by subst hc; exact (hx hcg).1⟩
  | some t =>
    simp only [reflectTermCases]
    split
    · rename_i hb
      apply reflectPredCases_meaning
      intro hg
      obtain ⟨hm, hbool⟩ := hx hg
      obtain ⟨b, htb⟩ := hbool hb t rfl
      have he : some (Observation.boolean ((reflectBoolAtom t).interpret ι η)) = t.interpret ι η := by
        cases b
        · cases hat : (reflectBoolAtom t).interpret ι η
          · exact htb.symm
          · have := (reflectBoolAtom_interpret t).mp hat
            rw [htb] at this; cases this
        · rw [(reflectBoolAtom_interpret t).mpr htb, htb]
      rw [he]; exact hm
    · simp only [List.mem_singleton]
      exact ⟨fun hg => ⟨_, rfl, hg⟩, fun c hc hcg => by subst hc; exact (hx hcg).1⟩

/-- 直積の各組から節点の項を作る段の場合の列の意味: guard が真の組があり、guard が真の組から作った値が `M` を満たし、
真偽値の型の値の項が真偽値を持てば、作った場合の列は意味を満たす（読む位置の呼出しの条件は別に受ける）。 -/
theorem reflectCombineProd_meaning {Q : CallCond} {M : Option Observation → Prop}
    {prod : List (Pred × List ReflectValue)} {build : List ReflectValue → Option ReflectValue}
    {cs : List ReflectSlotCase} (hcall : ReflectCasesCallsAll ι η Q cs)
    (hex : ∃ x ∈ prod, x.1.interpret ι η = true)
    (hb : ∀ g xs v, (g, xs) ∈ prod → g.interpret ι η = true → build xs = some v →
      M (v.1.bind (Term.interpret ι η)) ∧
        ((v.2 == ErasedTy.sort .boolean) = true → ∀ t, v.1 = some t → ∃ b, t.interpret ι η = some (.boolean b)))
    (h : reflectCombineProd prod build = some cs) : ReflectCasesMeaning ι η Q M cs := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨hcall, ?_, ?_⟩
  · obtain ⟨⟨g, xs⟩, hx, hg⟩ := hex
    obtain ⟨l, hl, he⟩ := mapM_some_of_mem hls (g, xs) hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c, hc, hcg⟩ := (reflectTermCases_meaning (fun hg' => hb g xs v hx hg' hv)).1 hg
    exact ⟨c, List.mem_flatten.mpr ⟨_, hl, hc⟩, hcg⟩
  · intro c hc hcg
    obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (reflectTermCases_meaning (fun hg' => hb g xs v hx hg' hv)).2 c hc hcg

/-- 子の場合の直積から節点の項を作る段（`reflectCombine`）は、場合の列の意味を保つ: 子の列が意味を満たし、子の値の
条件を満たす値の列から作った値が `M` を満たし（真偽値の型の値の項は真偽値を持ち）、読む位置の呼出しの条件を保てば、
作った列も意味を満たす。 -/
theorem reflectCombine_meaning {Q : CallCond} {M : Option Observation → Prop}
    {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hbc : ∀ xs v, (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) → build xs = some v →
      ∀ t, v.1 = some t → t.CallsAll Q)
    (hb : ∀ xs v,
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η)))
        xs Ms →
      build xs = some v → M (v.1.bind (Term.interpret ι η)) ∧
        ((v.2 == ErasedTy.sort .boolean) = true → ∀ t, v.1 = some t → ∃ b, t.interpret ι η = some (.boolean b)))
    (h : reflectCombine children build = some cs) : ReflectCasesMeaning ι η Q M cs :=
  have hp := reflectProduct_meaning hcs
  reflectCombineProd_meaning (reflectCombine_callsAll (forall₂_casesCallsAll hcs) hbc h) hp.1
    (fun g xs v hx hg hv => hb xs v (hp.2 (g, xs) hx hg) hv) h

/-- 子の場合の直積から節点の述語を作る段（`reflectCombinePred`）は、場合の列の意味を保つ: 子の列が意味を満たし、子の
値の条件を満たす値の列から作った述語の真偽の値が `M` を満たし、読む位置の呼出しの条件を保てば、作った列も意味を
満たす。 -/
theorem reflectCombinePred_meaning {Q : CallCond} {M : Option Observation → Prop}
    {children : List (List ReflectSlotCase)} {Ms : List (Option Observation → Prop)}
    {build : List ReflectValue → Option Pred} {cs : List ReflectSlotCase}
    (hcs : ListForall₂ (fun cs M => ReflectCasesMeaning ι η Q M cs) children Ms)
    (hbc : ∀ xs P, (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) → build xs = some P → P.CallsAll ι η Q)
    (hb : ∀ xs P,
      ListForall₂ (fun (x : ReflectValue) (M' : Option Observation → Prop) => M' (x.1.bind (Term.interpret ι η)))
        xs Ms →
      build xs = some P → M (some (.boolean (P.interpret ι η))))
    (h : reflectCombinePred children build = some cs) : ReflectCasesMeaning ι η Q M cs := by
  have hp := reflectProduct_meaning hcs
  refine ⟨reflectCombinePred_callsAll (forall₂_casesCallsAll hcs) hbc h, ?_, ?_⟩
  · unfold reflectCombinePred at h
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨g, xs⟩, hx, hg⟩ := hp.1
    obtain ⟨l, hl, he⟩ := mapM_some_of_mem hls (g, xs) hx
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c, hc, hcg⟩ := (reflectPredCases_meaning (M := M) (fun hg' => hb xs P (hp.2 (g, xs) hx hg') hP)).1 hg
    exact ⟨c, List.mem_flatten.mpr ⟨_, hl, hc⟩, hcg⟩
  · unfold reflectCombinePred at h
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc hcg
    obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (reflectPredCases_meaning (fun hg' => hb xs P (hp.2 (g, xs) hx hg') hP)).2 c hc hcg

/-- 否定の段の場合の列の意味: 子の場合の列が意味を満たし、子の条件の否定の真偽の値が `M` を満たせば、否定の場合の列も
意味を満たす（否定が真であるのは、guard が真で値が真の子の場合が無いときに限る。`reflectCasesPred?_interpret`）。 -/
theorem reflectNotCases_meaning {Q : CallCond} {M M' : Option Observation → Prop} {cs : List ReflectSlotCase} {p : Pred}
    (hc : ReflectCasesMeaning ι η Q M cs) (hp : reflectCasesPred? cs = some p)
    (hM : M' (some (.boolean ((reflectNot p).interpret ι η)))) :
    ReflectCasesMeaning ι η Q M' (reflectPredCases .truth (reflectNot p)) := by
  have h := reflectPredCases_meaning (ι := ι) (η := η) (M := M') (g := .truth) (P := reflectNot p) (fun _ => hM)
  exact ⟨reflectNotCases_callsAll hc.1 hp, h.1 (by simp [Pred.interpret, Pred.atomValue]), h.2⟩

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

/-! ## 網羅の数学の読みの版（照合する値が整数・真偽値の型の場合） -/

section CoverageMath

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- 篩が偽の型には、数学の読みの観測が無い（初期領域 `.empty`）。 -/
theorem _root_.Benitoite.Release.Refinement.MathMeaning.not_falsity {cons : ConName → Option ConDecl} {a : Ty} {o : Option Observation} :
    ¬ MathMeaning cons ι η (.refined a .falsity) o := by
  intro h
  cases h with
  | mk _ hp =>
    have hm : Pred.falsity ∈ (Ty.refined a .falsity).norm.refinementPredicates := by
      simp only [Ty.norm, Ty.predicates_refineNorm]
      simp [Pred.conjuncts]
    have := hp _ hm
    simp [Pred.interpret, Pred.atomValue] at this

/-- 整数の型の照合する値: 実行時の値の網羅（`Exhaustive`）が成り立てば、整数のパターンを持たない選択肢の列には、照合
の条件が真になる選択肢がある。照合する値の項と観測は問わない（数学の整数の値が担い手の範囲の外でもよい）。 -/
theorem reflectMatch_integer_covered {P : Refinement.Program} {ps : List Pattern}
    (hex : Exhaustive P (.base .integer) (ps.map Pattern.toCore)) (hno : ∀ p ∈ ps, p.reflectHasInteger = false)
    (B : ReflectBodyEnv) (s : Option Term) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B s (.base .integer) = some (g, bs) ∧ g.interpret ι η = true := by
  have hv : Inhabits P (Ty.base .integer).norm (.const (.integer (⟨0, by decide⟩ : Integer64Value))) := by
    simpa [Ty.norm, Const.type] using (Inhabits.const (P := P) (c := .integer (⟨0, by decide⟩ : Integer64Value)))
  obtain ⟨p', hp', hm⟩ := hex _ hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  have hn := hno p hp
  refine ⟨p, hp, ?_⟩
  cases p with
  | wild => exact ⟨_, _, rfl, rfl⟩
  | var => exact ⟨_, _, rfl, rfl⟩
  | range lo hi =>
    cases lo <;> simp_all [Pattern.reflectHasInteger, Const.reflectInteger, Pattern.toCore, matchVal, patternRange,
      Const.legacy]
  | _ => simp_all [Pattern.reflectHasInteger, Pattern.toCore, matchVal, patternMatches]

/-- 真偽値の型の照合する値: 実行時の値の網羅が成り立てば、照合する値の項の数学の読みの値が真偽値なら、照合の条件が
真になる選択肢がある。 -/
theorem reflectMatch_boolean_covered {P : Refinement.Program} {ps : List Pattern}
    (hex : Exhaustive P (.base .boolean) (ps.map Pattern.toCore)) (B : ReflectBodyEnv) {s : Term} {b : Bool}
    (hs : s.interpret ι η = some (.boolean b)) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) (.base .boolean) = some (g, bs) ∧ g.interpret ι η = true := by
  have hv : Inhabits P (Ty.base .boolean).norm (.const (.boolean b)) := by
    simpa [Ty.norm, Const.type] using (Inhabits.const (P := P) (c := .boolean b))
  obtain ⟨p', hp', hm⟩ := hex _ hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  refine ⟨p, hp, ?_⟩
  cases p with
  | wild => exact ⟨_, _, rfl, rfl⟩
  | var => exact ⟨_, _, rfl, rfl⟩
  | boolean b' =>
    have hb : b' = b := by simpa [Pattern.toCore, matchVal, patternMatches] using hm
    subst hb
    refine ⟨_, _, rfl, ?_⟩
    simp [Pred.interpret, Pred.atomValue, observeAs, hs, Term.interpret, Observation.sort, Observation.compare,
      Comparison.fromEqLt]
  | range lo hi =>
    cases lo <;> cases hi <;> simp_all [Pattern.toCore, matchVal, patternRange, Const.legacy]
  | _ => simp_all [Pattern.toCore, matchVal, patternMatches]

/-- 整数の型の照合する値（型付けの網羅の判定から）: `Check.exhaustive` が通れば、整数のパターンを持たない選択肢の列には、
照合の条件が真になる選択肢がある。 -/
theorem reflectMatch_integer_covered_of_check {q : Check.Input} {view : CoverageView} {ps : List Pattern}
    (hc : CtorsComplete q.D.core q.formation.ctors)
    (h : Check.exhaustive q view (.base .integer) (ps.map Pattern.toCore) = true)
    (hno : ∀ p ∈ ps, p.reflectHasInteger = false) (B : ReflectBodyEnv) (s : Option Term) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B s (.base .integer) = some (g, bs) ∧ g.interpret ι η = true :=
  reflectMatch_integer_covered (CheckPatterns.exhaustiveWithView_sound hc h) hno B s

/-- 真偽値の型の照合する値（型付けの網羅の判定と数学の読みの意味から）: `Check.exhaustive` が通り、照合する値の項の
値が真偽値の型の数学の意味を満たせば、照合の条件が真になる選択肢がある。 -/
theorem reflectMatch_boolean_covered_of_check {cons : ConName → Option ConDecl} {q : Check.Input}
    {view : CoverageView} {ps : List Pattern} (hc : CtorsComplete q.D.core q.formation.ctors)
    (h : Check.exhaustive q view (.base .boolean) (ps.map Pattern.toCore) = true) (B : ReflectBodyEnv) {s : Term}
    (hm : MathMeaning cons ι η (.base .boolean) (s.interpret ι η)) :
    ∃ p ∈ ps, ∃ g bs, p.reflectMatch? B (some s) (.base .boolean) = some (g, bs) ∧ g.interpret ι η = true := by
  obtain ⟨ob, hob, hsort⟩ := hm.observed rfl
  cases ob <;> simp [Observation.sort] at hsort
  exact reflectMatch_boolean_covered (CheckPatterns.exhaustiveWithView_sound hc h) B hob

end CoverageMath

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

/-- 評価の guard `0 <= n` は呼出しを持たない。 -/
theorem guardCalls (cons : ConName → Option ConDecl) : table.GuardCallsStep cons := by
  intro f ts os d hd _ _ _ _ _ _
  obtain ⟨_, rfl⟩ := lookup_sumTo hd
  simp [row, nonNeg, Pred.CallsOk, Pred.atomCallsOk, Term.CallsOk]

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
      (ObservationEnvModel.ofArgs [some (.integer m)]) ⟨[], some (["sumTo"], .var 0), []⟩ :=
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
  have hr := LogicDefs.resultsHold_of_obligations wellFormed evalGuardOk (guardCalls cons) (decrease cons) covered
    (body cons)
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


/-! ## 多相の呼出しの型引数（代入の合成と閉じた型引数） -/

/-- 呼出しの型引数に呼ぶ側の閉じた型引数を代入した列は閉じていて、継続の型を持たない（`ArgsPre` の型引数の欄）。 -/
theorem typeArgs_subst_closed {ts as : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (hto : ∀ t ∈ ts, t.Ordinary)
    (has : ∀ a ∈ as, a.WF 0 ts.length 0) (hao : ∀ a ∈ as, a.Ordinary) :
    (∀ t ∈ as.map (·.subst ts []), t.WF 0 0 0) ∧ (∀ t ∈ as.map (·.subst ts []), t.Ordinary) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact Ty.subst_wf ts [] hts (by intro e he; cases he) hto a (has a ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact Ty.ordinary_bind (hao a ha) _ (typeEnvAt_ordinary 0 ts [] hto)

/-- 代入の合成: 呼ばれる側の仮引数の型に呼出しの型引数 `as` を代入し、さらに呼ぶ側の型引数 `ts` を代入した型は、
`as` に `ts` を代入した列を代入した型である（行の変数を持たない型）。 -/
theorem Ty.subst_subst_typeArgs {nt : Nat} {a : Ty} (hw : a.WF 0 nt 0) {as : List Ty} (hn : nt ≤ as.length)
    (hr : a.RowsIn (· < 0)) (ts : List Ty) :
    (a.subst as []).subst ts [] = a.subst (as.map (·.subst ts [])) [] :=
  Ty.subst_substAt hw as [] hn hr 0 ts []

end Benitoite.Release.Refinement
