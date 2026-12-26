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

閉じた型引数の列 `ts` には、型の代入の補題（`TypeSubst`）を通らず、代入した型の数学の意味（`MathMeaning`）の上で直接
示す形を取る。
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

end Surface

end Benitoite.Release.Refinement
