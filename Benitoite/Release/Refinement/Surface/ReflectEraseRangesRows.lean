import Benitoite.Release.Refinement.Surface.ReflectTypedSafe

/-!
# 定義の表の行の型と範囲の変数

定義の表の行（`Program.reflectDefRow?`）の引数・結果の型と停止の義務の型引数は、宣言の型から範囲の変数を消した型
（`Ty.eraseRanges`）である。ここでは、行の型が宣言の型と同じ sort の位置・篩の述語を持つこと、宣言の型が整形式なら
行の型は範囲の変数の無い文脈（`Ty.WF 0`）で整形式であること、範囲の変数の無い宣言では行の型が宣言の型と等しいことを示す。
-/

namespace Benitoite.Release.Refinement

theorem Ty.noTopApp_eraseRanges (a : Ty) : a.eraseRanges.NoTopApp ↔ a.NoTopApp := by
  show (∀ i as, a.eraseRanges.core ≠ .tapp i as) ↔ (∀ i as, a.core ≠ .tapp i as)
  rw [Ty.core_eraseRanges]
  generalize a.core = c
  cases c with
  | tapp i as => exact ⟨fun h => (h i (Ty.eraseRangesTys as) rfl).elim, fun h => (h i as rfl).elim⟩
  | _ => constructor <;> intro _ i as h <;> simp [Ty.eraseRanges] at h

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

/-- 停止の義務の条件は型引数を読まないので、範囲を消しても変わらない。 -/
theorem MetricObligation.argsSafe_eraseRanges (S : List SortSlot) (o : MetricObligation) :
    MetricObligation.ArgsSafe S o.eraseRanges ↔ MetricObligation.ArgsSafe S o := Iff.rfl

/-- 定義の表の行は、宣言の型から範囲の変数を消した型を持つ。 -/
theorem Program.reflectDefRow?_types {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d g o, p.defs f = some d ∧ guideOf f = some g ∧ p.reflectBodyOut? formation U f d g = some o ∧
      r.tparams = d.tparams.length ∧ r.params = d.params.map Ty.eraseRanges ∧ r.ret = d.ret.eraseRanges ∧
      r.obligations = o.obligations.map MetricObligation.eraseRanges := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact ⟨d, g, o, hd, hg, ho, rfl, rfl, rfl, rfl⟩

/-- 行の型の sort の位置と篩の述語は、宣言の型と同じである。 -/
theorem Program.reflectDefRow?_slots {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d, p.defs f = some d ∧ r.params.map Ty.reflectSlot = d.params.map Ty.reflectSlot ∧
      r.ret.reflectSlot = d.ret.reflectSlot ∧ r.ret.sort? = d.ret.sort? ∧
      r.params.map Ty.sort? = d.params.map Ty.sort? ∧
      r.ret.refinementPredicates = d.ret.refinementPredicates ∧
      r.params.map Ty.refinementPredicates = d.params.map Ty.refinementPredicates := by
  obtain ⟨d, _, _, hd, _, _, _, hp, hr, _⟩ := Program.reflectDefRow?_types h
  refine ⟨d, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, List.map_map]; exact List.map_congr_left (fun a _ => Ty.reflectSlot_eraseRanges a)
  · rw [hr, Ty.reflectSlot_eraseRanges]
  · rw [hr, Ty.sort?_eraseRanges]
  · rw [hp, List.map_map]; exact List.map_congr_left (fun a _ => Ty.sort?_eraseRanges a)
  · rw [hr, Ty.refinementPredicates_eraseRanges]
  · rw [hp, List.map_map]; exact List.map_congr_left (fun a _ => Ty.refinementPredicates_eraseRanges a)

/-- 行の引数の表（`LogicDef.argTable`）と結果の表は、宣言の型の sort の位置で読む表と同じである。 -/
theorem Program.reflectDefRow?_argTable {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d, p.defs f = some d ∧ r.argTable = ReflectTermEnv.paramTable d.params ∧
      r.resultTable = d.ret.reflectSlot :: ReflectTermEnv.paramTable d.params := by
  obtain ⟨d, hd, hp, hr, _⟩ := Program.reflectDefRow?_slots h
  have ha : r.argTable = ReflectTermEnv.paramTable d.params := by
    simp only [LogicDef.argTable, ReflectTermEnv.paramTable, List.map_reverse, hp]
  exact ⟨d, hd, ha, by simp only [LogicDef.resultTable, ha, hr]⟩

/-- 宣言の型が整形式なら、行の型（引数・結果・停止の義務の型引数）は範囲の変数の無い文脈で整形式である。
引数の値の変数の個数 `nv` は引数の位置ごとに与える。 -/
theorem Program.reflectDefRow?_wf {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d g o, p.defs f = some d ∧ guideOf f = some g ∧ p.reflectBodyOut? formation U f d g = some o ∧
      (∀ (nr nt : Nat) (nv : Nat → Nat), (∀ i (a : Ty), d.params[i]? = some a → a.WF nr nt (nv i)) →
        ∀ i (a : Ty), r.params[i]? = some a → a.WF 0 nt (nv i)) ∧
      (∀ nr nt nv, d.ret.WF nr nt nv → r.ret.WF 0 nt nv) ∧
      (∀ nr nt nv, (∀ ob ∈ o.obligations, ∀ t ∈ ob.typeArgs, t.WF nr nt nv) →
        ∀ ob ∈ r.obligations, ∀ t ∈ ob.typeArgs, t.WF 0 nt nv) := by
  obtain ⟨d, g, o, hd, hg, ho, _, hp, hr, hob⟩ := Program.reflectDefRow?_types h
  refine ⟨d, g, o, hd, hg, ho, ?_, ?_, ?_⟩
  · intro nr nt nv hw i a ha
    rw [hp, List.getElem?_map] at ha
    cases hb : d.params[i]? with
    | none => simp [hb] at ha
    | some b =>
      simp only [hb, Option.map_some, Option.some.injEq] at ha
      subst ha
      exact Ty.wf_eraseRanges b (hw i b hb)
  · intro nr nt nv hw
    rw [hr]; exact Ty.wf_eraseRanges d.ret hw
  · intro nr nt nv hw ob hm t ht
    rw [hob] at hm
    obtain ⟨ob', hm', rfl⟩ := List.mem_map.mp hm
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact Ty.wf_eraseRanges t' (hw ob' hm' t' ht')

/-- 範囲の変数の無い宣言（閉じた経路の関数の型）では、行の型は宣言の型と等しい。 -/
theorem Program.reflectDefRow?_closed {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) {d : Def}
    (hd : p.defs f = some d) (hp : ∀ a ∈ d.params, a.RangesScoped 0) (hr : d.ret.RangesScoped 0) :
    r.params = d.params ∧ r.ret = d.ret := by
  obtain ⟨d', _, _, hd', _, _, _, hp', hr', _⟩ := Program.reflectDefRow?_types h
  rw [hd] at hd'; cases hd'
  refine ⟨?_, ?_⟩
  · rw [hp']
    conv => rhs; rw [← List.map_id d.params]
    exact List.map_congr_left (fun a ha => Ty.eraseRanges_of_rangesScoped a (hp a ha))
  · rw [hr']; exact Ty.eraseRanges_of_rangesScoped d.ret hr

end Benitoite.Release.Refinement.Surface
