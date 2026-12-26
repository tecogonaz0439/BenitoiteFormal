import Benitoite.Release.Refinement.MathReadingResultStep

/-!
# 写しの定義の表の、読む位置の同じ成分の呼出しの対応

`LogicDefs.CallsCovered`（節の列の読む位置の同じ成分の呼出しが、行の停止の義務に対応する）を写しの定義の表
`Program.reflectDefsWith` の行について導くための道具を置く。

- 届く関数の閉包（`reflectReach_closed`・`reflectReach_subset`）と、同じ成分の同値（`reflectSameComponent_iff`・
  `_symm`・`_trans`）。表の二つの行の成分の番号が等しければ、本体の写しの `same` が真である
  （`Program.reflectDefsWith_same`）。
- 場合の列の読む位置の呼出しの条件 `ReflectCasesCallsAll` と、写しの組み立て（`reflectLive`・`guarded`・
  `reflectPredCases`・`reflectTermCases`・`reflectProduct`・`reflectCombineProd`・`reflectCombine`・
  `reflectCombinePred`）での保存、局所の環境の条件 `LocalsCallsAll` と局所の変数の場合。
- `@reflect` の関数の呼出しの写しの項の葉（`Program.callCovered_of_call`）と、呼出しの写しの `@reflect` の関数の枝
  （`Program.reflectCallOut?_reflect_callsAll`）。署名の一致は、篩を消した型が範囲の変数の消去で変わらないこと
  （`Ty.erase_eraseRanges`）から出す。
- 表の対応は、各行の本体の写しの場合の列の条件に帰着する（`Program.reflectDefsWith_callsCovered_of_body`）。
- 分岐の段（`reflectIte_callsAll`）、場合ごとに続きを写す段（`reflectGuardedMapM_callsAll`）、値を作る関数
  （構成子・欄の参照・record の更新・幅を広げる変換・組込み・比較・`String.charactersIn`）での保存、否定と短絡の
  連言・選言の段、局所の束縛を積む段、呼出しの写しの全ての枝（`Program.reflectCallOut?_callsAll`）。

本体の写しの全ての場合の同時の帰納（`Expr`・`Exprs`・`Arms`・`Block`）は、`reflectDefsWith_callsCovered_of_body` の
前提を示すものとして残る。
-/

namespace Benitoite.Release.Refinement.Surface

/-! ## 届く関数の閉包と、同じ成分の同値 -/

/-- 辿りの閉包: 燃料が足りれば、結果の関数の辺の先のうち名前の列にあるものも結果にある。辿った関数と、出発の列の
うち名前の列にあるものも結果にある。辿った関数の辺の先は、辿ったか出発の列にあることを仮定に置く。 -/
theorem reflectReach_closed (names : List FunName) (edges : FunName → List FunName) :
    ∀ (fuel : Nat) (visited frontier : List FunName),
      (names.filter (fun d => !visited.contains d)).length < fuel →
      (∀ x ∈ visited, ∀ y ∈ edges x, y ∈ names → y ∈ visited ∨ y ∈ frontier) →
      (∀ x ∈ reflectReach names edges fuel visited frontier, ∀ y ∈ edges x, y ∈ names →
          y ∈ reflectReach names edges fuel visited frontier) ∧
        (∀ x ∈ visited, x ∈ reflectReach names edges fuel visited frontier) ∧
        (∀ y ∈ frontier, y ∈ names → y ∈ reflectReach names edges fuel visited frontier)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, visited, frontier, h, hinv => by
    simp only [reflectReach]
    split
    · rename_i hemp
      have hfr : ∀ y ∈ frontier, y ∈ names → y ∈ visited := by
        intro y hy hn
        by_cases hv : y ∈ visited
        · exact hv
        exfalso
        have hm : y ∈ (frontier.filter (fun f => !visited.contains f && names.contains f)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hy, by simp [hv, hn]⟩)
        rw [List.isEmpty_iff] at hemp
        rw [hemp] at hm
        simp at hm
      refine ⟨?_, fun x hx => hx, hfr⟩
      intro x hx y hy hn
      rcases hinv x hx y hy hn with h1 | h1
      · exact h1
      · exact hfr y h1 hn
    · rename_i hne
      obtain ⟨x0, hx0, _, hx0p⟩ := reflectFresh_mem hne
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx0p
      have hlt := reflectUnvisited_lt (U := names) hx0 (by simpa using hx0p.2) hx0p.1
      have hfreshmem : ∀ y ∈ frontier, y ∈ names → y ∈ visited ∨
          y ∈ (frontier.filter (fun f => !visited.contains f && names.contains f)).eraseDups := by
        intro y hy hn
        by_cases hv : y ∈ visited
        · exact Or.inl hv
        · exact Or.inr (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hy, by simp [hv, hn]⟩))
      have ih := reflectReach_closed names edges fuel
        (visited ++ (frontier.filter (fun f => !visited.contains f && names.contains f)).eraseDups)
        (((frontier.filter (fun f => !visited.contains f && names.contains f)).eraseDups).flatMap edges)
        (by omega)
        (by
          intro x hx y hy hn
          rcases List.mem_append.mp hx with hx | hx
          · rcases hinv x hx y hy hn with h1 | h1
            · exact Or.inl (List.mem_append_left _ h1)
            · rcases hfreshmem y h1 hn with h2 | h2
              · exact Or.inl (List.mem_append_left _ h2)
              · exact Or.inl (List.mem_append_right _ h2)
          · exact Or.inr (List.mem_flatMap.mpr ⟨x, hx, hy⟩))
      refine ⟨ih.1, fun x hx => ih.2.1 x (List.mem_append_left _ hx), ?_⟩
      intro y hy hn
      rcases hfreshmem y hy hn with h1 | h1
      · exact ih.2.1 y (List.mem_append_left _ h1)
      · exact ih.2.1 y (List.mem_append_right _ h1)

/-- 辿りの結果は、辺で閉じていて、辿った関数と出発の列の名前を含む列に含まれる。 -/
theorem reflectReach_subset (names : List FunName) (edges : FunName → List FunName) (S : List FunName)
    (hS : ∀ x ∈ S, ∀ y ∈ edges x, y ∈ names → y ∈ S) :
    ∀ (fuel : Nat) (visited frontier : List FunName), (∀ x ∈ visited, x ∈ S) →
      (∀ y ∈ frontier, y ∈ names → y ∈ S) → ∀ x ∈ reflectReach names edges fuel visited frontier, x ∈ S
  | 0, _, _, hv, _ => hv
  | fuel + 1, visited, frontier, hv, hf => by
    simp only [reflectReach]
    split
    · exact hv
    · apply reflectReach_subset names edges S hS fuel
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hv x hx
        · obtain ⟨hxf, hxp⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hx)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxp
          exact hf x hxf (by simpa using hxp.2)
      · intro y hy hn
        obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
        obtain ⟨hxf, hxp⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hx)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxp
        exact hS x (hf x hxf (by simpa using hxp.2)) y hyx hn

/-- 届く関数は推移的である。 -/
theorem Program.reflectReachable_trans {p : Program} {U : ReflectUniverse} {f g h : FunName}
    (hfg : g ∈ p.reflectReachable U f) (hgh : h ∈ p.reflectReachable U g) : h ∈ p.reflectReachable U f := by
  simp only [Program.reflectReachable] at hfg hgh ⊢
  have hcl := reflectReach_closed p.reflectNames (p.reflectEdges U) (p.reflectNames.length + 1) []
    (p.reflectEdges U f)
    (by have := List.length_filter_le (fun d => !([] : List FunName).contains d) p.reflectNames; omega)
    (by intro x hx; simp at hx)
  refine reflectReach_subset p.reflectNames (p.reflectEdges U) _ hcl.1 (p.reflectNames.length + 1) []
    (p.reflectEdges U g) (by intro x hx; simp at hx) ?_ h hgh
  intro y hy hn
  exact hcl.1 g hfg y hy hn

theorem Program.reflectSameComponent_iff {p : Program} {U : ReflectUniverse} {f g : FunName} :
    p.reflectSameComponent U f g = true ↔
      f = g ∨ (g ∈ p.reflectReachable U f ∧ f ∈ p.reflectReachable U g) := by
  simp [Program.reflectSameComponent]

theorem Program.reflectSameComponent_symm {p : Program} {U : ReflectUniverse} {f g : FunName}
    (h : p.reflectSameComponent U f g = true) : p.reflectSameComponent U g f = true := by
  rw [Program.reflectSameComponent_iff] at h ⊢
  rcases h with rfl | ⟨a, b⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, a⟩

theorem Program.reflectSameComponent_trans {p : Program} {U : ReflectUniverse} {f g h : FunName}
    (h1 : p.reflectSameComponent U f g = true) (h2 : p.reflectSameComponent U g h = true) :
    p.reflectSameComponent U f h = true := by
  rw [Program.reflectSameComponent_iff] at h1 h2 ⊢
  rcases h1 with rfl | ⟨a1, b1⟩
  · exact h2
  · rcases h2 with rfl | ⟨a2, b2⟩
    · exact Or.inr ⟨a1, b1⟩
    · exact Or.inr ⟨Program.reflectReachable_trans a1 a2, Program.reflectReachable_trans b2 b1⟩

/-- 関数は、その成分の代表と同じ成分である。 -/
theorem Program.reflectSameComponent_representative (p : Program) (U : ReflectUniverse) (f : FunName) :
    p.reflectSameComponent U f (p.reflectRepresentative U f) = true := by
  unfold Program.reflectRepresentative
  cases hf : p.reflectNames.find? (p.reflectSameComponent U f) with
  | none => simp [Program.reflectSameComponent]
  | some r => simpa using List.find?_some hf

/-- 名前の列の二つの関数の成分の番号が等しければ、同じ成分である。 -/
theorem Program.reflectSameComponent_of_component {p : Program} {U : ReflectUniverse} {f g : FunName}
    (hf : f ∈ p.reflectNames) (hg : g ∈ p.reflectNames)
    (h : p.reflectComponent U f = p.reflectComponent U g) : p.reflectSameComponent U f g = true := by
  have hmem : ∀ x ∈ p.reflectNames, p.reflectRepresentative U x ∈ p.reflectComponents U := by
    intro x hx
    unfold Program.reflectComponents
    rw [List.mem_mergeSort]
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hrep : p.reflectRepresentative U f = p.reflectRepresentative U g := by
    unfold Program.reflectComponent at h
    have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem f hf))
    have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem g hg))
    rw [← e1, ← e2]
    simp only [h]
  have h1 := Program.reflectSameComponent_representative p U f
  have h2 := Program.reflectSameComponent_symm (Program.reflectSameComponent_representative p U g)
  rw [hrep] at h1
  exact Program.reflectSameComponent_trans h1 h2

/-- 定義の表の行の成分の番号は、関数の成分の番号である。 -/
theorem Program.reflectDefRow?_component {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    r.component = p.reflectComponent U f ∧ p.isReflectFun f = true := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · rename_i hadm
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    refine ⟨rfl, ?_⟩
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hadm
    unfold Program.reflectAdmitted at hadm
    rw [hd] at hadm
    simp only [Bool.and_eq_true] at hadm
    exact hadm.1.1.1.1

/-- 定義の表の同じ成分の二つの行の関数は、本体の写しの環境で停止の義務を作る呼出しの相手である
（`Program.reflectBodyEnv` の `same`）。 -/
theorem Program.reflectDefsWith_same {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f g : FunName} {d dg : LogicDef}
    (hf : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d)
    (hg : (p.reflectDefsWith formation guideOf U R choice).lookup g = some dg)
    (hc : dg.component = d.component) (formation' : CheckFormation.Input) :
    (p.reflectBodyEnv formation' U f).same g = true := by
  have mem : ∀ {x r}, (p.reflectDefsWith formation guideOf U R choice).lookup x = some r →
      (x, r) ∈ p.reflectDefsWith formation guideOf U R choice := by
    intro x r hx
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hx
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hfn, hfr⟩ := Program.reflectDefsWith_mem (mem hf)
  obtain ⟨hgn, hgr⟩ := Program.reflectDefsWith_mem (mem hg)
  obtain ⟨hcf, _⟩ := Program.reflectDefRow?_component hfr
  obtain ⟨hcg, hrg⟩ := Program.reflectDefRow?_component hgr
  have hsame := Program.reflectSameComponent_of_component (U := U) hfn hgn (by rw [← hcf, ← hcg, hc])
  simp only [Program.reflectBodyEnv, hrg, hsame, Bool.and_self]

end Benitoite.Release.Refinement.Surface


namespace Benitoite.Release.Refinement.Surface

/-! ## 写しの場合の列の読む位置の呼出し -/

section CasesCallsAll

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

/-- 真を省き偽を吸収する連言が真なら、両辺が真である。 -/
theorem reflectAnd_interpret {p q : Pred} (h : (reflectAnd p q).interpret ι η = true) :
    p.interpret ι η = true ∧ q.interpret ι η = true := by
  unfold reflectAnd at h
  split at h
  · exact ⟨by simp [Pred.interpret, Pred.atomValue], h⟩
  · exact ⟨h, by simp [Pred.interpret, Pred.atomValue]⟩
  · simp [Pred.interpret, Pred.atomValue] at h
  · simp [Pred.interpret, Pred.atomValue] at h
  · simp only [Pred.interpret, Bool.and_eq_true] at h
    exact h

/-- 経路に条件を足した列の条件が全て真なら、もとの経路の条件と足した条件が真である。 -/
theorem reflectPathWith_interpret {path : List Pred} {g : Pred}
    (h : ∀ p ∈ reflectPathWith path g, p.interpret ι η = true) :
    (∀ p ∈ path, p.interpret ι η = true) ∧ g.interpret ι η = true := by
  unfold reflectPathWith at h
  split at h
  · exact ⟨h, by simp [Pred.interpret, Pred.atomValue]⟩
  · exact ⟨fun p hp => h p (List.mem_append_left _ hp), h _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- 経路の条件が全て真で、足す条件も真なら、足した列の条件も全て真である。 -/
theorem reflectPathWith_of_interpret {path : List Pred} {g : Pred} (hp : ∀ p ∈ path, p.interpret ι η = true)
    (hg : g.interpret ι η = true) : ∀ p ∈ reflectPathWith path g, p.interpret ι η = true := by
  unfold reflectPathWith
  split
  · exact hp
  · intro p hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hp p hm
    · rw [List.mem_singleton.mp hm]; exact hg

/-- 場合の列の読む位置の呼出しの条件: 各場合の guard の読む位置の呼出しと、guard が真のときの値の項の呼出しが条件を
満たす（`reflectCasesPred?_callsAll` の前提と同じ形）。 -/
def ReflectCasesCallsAll (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) (cs : List ReflectSlotCase) :
    Prop :=
  ∀ c ∈ cs, c.1.CallsAll ι η Q ∧ (c.1.interpret ι η = true → ∀ t, c.2.1 = some t → t.CallsAll Q)

theorem ReflectCasesCallsAll.append {cs ds : List ReflectSlotCase} (h1 : ReflectCasesCallsAll ι η Q cs)
    (h2 : ReflectCasesCallsAll ι η Q ds) : ReflectCasesCallsAll ι η Q (cs ++ ds) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

theorem ReflectCasesCallsAll.flatMap {α : Type} {xs : List α} {f : α → List ReflectSlotCase}
    (h : ∀ x ∈ xs, ReflectCasesCallsAll ι η Q (f x)) : ReflectCasesCallsAll ι η Q (xs.flatMap f) := by
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
  exact h x hx c hc

theorem reflectLive_callsAll {cs : List ReflectSlotCase} (h : ReflectCasesCallsAll ι η Q cs) :
    ReflectCasesCallsAll ι η Q (reflectLive cs) :=
  fun c hc => h c (reflectLive_mem hc)

/-- 場合の列を条件で包む: 条件の読む位置の呼出しが条件を満たし、条件が真なら包む前の列が条件を満たせば、包んだ列も
満たす。 -/
theorem guarded_callsAll {p : Pred} {cs : List ReflectSlotCase} (hp : p.CallsAll ι η Q)
    (hcs : p.interpret ι η = true → ReflectCasesCallsAll ι η Q cs) :
    ReflectCasesCallsAll ι η Q (cs.map (ReflectSlotCase.guarded p)) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  refine ⟨ReflectSlotCase.guarded_callsAll hp (fun h => (hcs h c0 hc0).1), ?_⟩
  intro hg t ht
  have hg' := reflectAnd_interpret hg
  exact (hcs hg'.1 c0 hc0).2 hg'.2 t ht

/-- 述語の二つの場合は、guard と、guard が真のときの述語の読む位置の呼出しの条件から、条件を満たす。 -/
theorem reflectPredCases_callsAll {g P : Pred} (hg : g.CallsAll ι η Q) (hP : g.interpret ι η = true → P.CallsAll ι η Q) :
    ReflectCasesCallsAll ι η Q (reflectPredCases g P) := by
  apply reflectLive_callsAll
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨reflectAnd_callsAll hg hP, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  · exact ⟨reflectAnd_callsAll hg (fun h => reflectNot_callsAll (hP h)), fun _ t ht => by cases ht; simp [Term.CallsAll]⟩

/-- 値の場合は、guard と、guard が真のときの値の項の読む位置の呼出しの条件から、条件を満たす。 -/
theorem reflectTermCases_callsAll {g : Pred} {x : ReflectValue} (hg : g.CallsAll ι η Q)
    (hx : g.interpret ι η = true → ∀ t, x.1 = some t → t.CallsAll Q) :
    ReflectCasesCallsAll ι η Q (reflectTermCases g x) := by
  obtain ⟨t?, a⟩ := x
  cases t? with
  | none =>
    intro c hc
    simp only [reflectTermCases, List.mem_singleton] at hc
    subst hc
    exact ⟨hg, fun _ t ht => by cases ht⟩
  | some t =>
    simp only [reflectTermCases]
    split
    · exact reflectPredCases_callsAll hg (fun h => reflectBoolAtom_callsAll (hx h t rfl))
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨hg, fun h t' ht' => by cases ht'; exact hx h t rfl⟩

/-- 子の場合の列の直積の組は、guard の読む位置の呼出しと、guard が真のときの各値の項の呼出しが条件を満たす。 -/
theorem reflectProduct_callsAll : (css : List (List ReflectSlotCase)) → (∀ cs ∈ css, ReflectCasesCallsAll ι η Q cs) →
    ∀ x ∈ reflectProduct css, x.1.CallsAll ι η Q ∧
      (x.1.interpret ι η = true → ∀ v ∈ x.2, ∀ t, v.1 = some t → t.CallsAll Q)
  | [], _, x, hx => by
      simp only [reflectProduct, List.mem_singleton] at hx
      subst hx
      exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], fun _ v hv => by cases hv⟩
  | cs :: rest, hcs, x, hx => by
      simp only [reflectProduct] at hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨g, t, a⟩ := c
      obtain ⟨⟨g', xs⟩, hr, rfl⟩ := List.mem_map.mp hx
      have hc' := hcs cs List.mem_cons_self (g, t, a) hc
      have ih := reflectProduct_callsAll rest (fun cs' h => hcs cs' (List.mem_cons_of_mem _ h)) (g', xs) hr
      refine ⟨reflectAnd_callsAll hc'.1 (fun _ => ih.1), ?_⟩
      intro hgg v hv
      have hgg' := reflectAnd_interpret hgg
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hc'.2 hgg'.1
      · exact ih.2 hgg'.2 v hv

/-- 直積の各組から節点の項を作る: 組の guard が真のとき、作った値の項の呼出しが条件を満たせば、作った場合の列は条件を
満たす（作る関数は、組と guard の真に依ってよい。同じ成分の呼出しの対応は guard の真から出す）。 -/
theorem reflectCombineProd_callsAll {prod : List (Pred × List ReflectValue)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hprod : ∀ x ∈ prod, x.1.CallsAll ι η Q ∧
      (x.1.interpret ι η = true → ∀ v ∈ x.2, ∀ t, v.1 = some t → t.CallsAll Q))
    (hb : ∀ g xs v, (g, xs) ∈ prod → g.interpret ι η = true → (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) →
      build xs = some v → ∀ t, v.1 = some t → t.CallsAll Q)
    (h : reflectCombineProd prod build = some cs) : ReflectCasesCallsAll ι η Q cs := by
  unfold reflectCombineProd at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hgx := hprod (g, xs) hx
  exact reflectTermCases_callsAll hgx.1 (fun hg => hb g xs v hx hg (hgx.2 hg) hv) c hc

theorem reflectCombine_callsAll {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option ReflectValue} {cs : List ReflectSlotCase}
    (hcs : ∀ cs ∈ children, ReflectCasesCallsAll ι η Q cs)
    (hb : ∀ xs v, (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) → build xs = some v → ∀ t, v.1 = some t → t.CallsAll Q)
    (h : reflectCombine children build = some cs) : ReflectCasesCallsAll ι η Q cs :=
  reflectCombineProd_callsAll (reflectProduct_callsAll children hcs) (fun _ xs v _ _ hx hv => hb xs v hx hv) h

theorem reflectCombinePred_callsAll {children : List (List ReflectSlotCase)}
    {build : List ReflectValue → Option Pred} {cs : List ReflectSlotCase}
    (hcs : ∀ cs ∈ children, ReflectCasesCallsAll ι η Q cs)
    (hb : ∀ xs P, (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) → build xs = some P → P.CallsAll ι η Q)
    (h : reflectCombinePred children build = some cs) : ReflectCasesCallsAll ι η Q cs := by
  unfold reflectCombinePred at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨⟨g, xs⟩, hx, hl⟩ := reflectMapM_mem hls l hl
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hgx := reflectProduct_callsAll children hcs (g, xs) hx
  exact reflectPredCases_callsAll hgx.1 (fun hg => hb xs P (hgx.2 hg) hP) c hc

/-- 局所の環境の読む位置の呼出しの条件: 経路の条件が全て真なら、局所の列の全ての項の呼出しが条件を満たす。項は束縛の
位置の経路の条件の下で作られ、束縛を読む位置の経路は束縛の位置の経路を延ばしたものである。 -/
def ReflectTermEnv.LocalsCallsAll (ι : SymbolModel) (η : ObservationEnvModel) (Q : CallCond) (path : List Pred)
    (E : ReflectTermEnv) : Prop :=
  (∀ p ∈ path, p.interpret ι η = true) → ∀ x ∈ E.locals, ∀ t, x.1 = some t → t.CallsAll Q

/-- 場合の項を積む: 場合の guard を経路に足した位置で、局所の環境の条件は保たれる。 -/
theorem ReflectTermEnv.LocalsCallsAll.push {path : List Pred} {E : ReflectTermEnv} {c : ReflectSlotCase} {a : Ty}
    (hE : E.LocalsCallsAll ι η Q path) (hc : c.1.interpret ι η = true → ∀ t, c.2.1 = some t → t.CallsAll Q) :
    (E.push c.2.1 a).LocalsCallsAll ι η Q (reflectPathWith path c.1) := by
  intro hp x hx t ht
  obtain ⟨hpath, hg⟩ := reflectPathWith_interpret hp
  simp only [ReflectTermEnv.push, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hc hg t ht
  · exact hE hpath x hx t ht

/-- 経路を延ばしても、局所の環境の条件は保たれる。 -/
theorem ReflectTermEnv.LocalsCallsAll.extend {path : List Pred} {E : ReflectTermEnv} {g : Pred}
    (hE : E.LocalsCallsAll ι η Q path) : E.LocalsCallsAll ι η Q (reflectPathWith path g) :=
  fun hp => hE (reflectPathWith_interpret hp).1

/-- 局所の変数の式の写しは、局所の環境の条件から、経路の条件が真のとき条件を満たす。 -/
theorem Expr.reflectCases?_local_callsAll {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {i : Nat}
    {g : Check.Guide} {o : ReflectSlotOut} (hE : E.LocalsCallsAll ι η Q path)
    (h : (Expr.local i).reflectCases? B E path g = some o) (hp : ∀ p ∈ path, p.interpret ι η = true) :
    ReflectCasesCallsAll ι η Q o.cases := by
  rw [Expr.reflectCases?] at h
  obtain ⟨⟨t, a⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    apply reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    intro _ u hu
    exact hE hp (t, a) (List.mem_of_getElem? hi) u hu
  · cases h

/-- 写しの観測のある結果の節の列は、場合の列の条件から、節の列の読む位置の呼出しの条件を満たす。 -/
theorem clausesCallsAll_of_cases : (cs : List ReflectCase) →
    (∀ c ∈ cs, c.1.CallsAll ι η Q ∧ (c.1.interpret ι η = true → c.2.1.CallsAll Q)) →
    LogicDefs.ClausesCallsAll ι η Q (cs.map fun (g, t, _) => (⟨g, t⟩ : LogicClause))
  | [], _ => by simp [LogicDefs.ClausesCallsAll]
  | c :: cs, h => by
      simp only [List.map_cons, LogicDefs.ClausesCallsAll]
      have hc := h c List.mem_cons_self
      refine ⟨hc.1, ?_⟩
      split
      · rename_i hg; exact hc.2 hg
      · exact clausesCallsAll_of_cases cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- 観測のある結果に移しても、場合の列の条件は保たれる。 -/
theorem ReflectSlotOut.observed?_callsAll {o : ReflectSlotOut} {o' : ReflectOut} (h : o.observed? = some o')
    (hc : ReflectCasesCallsAll ι η Q o.cases) :
    ∀ c ∈ o'.cases, c.1.CallsAll ι η Q ∧ (c.1.interpret ι η = true → c.2.1.CallsAll Q) := by
  unfold ReflectSlotOut.observed? at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  intro c hc'
  obtain ⟨⟨g, t?, a⟩, hm, he⟩ := reflectMapM_mem hcs c hc'
  obtain ⟨t, rfl, rfl⟩ := Option.map_eq_some_iff.mp he
  have := hc _ hm
  exact ⟨this.1, fun hg => this.2 hg t rfl⟩

end CasesCallsAll

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement

/-! ## 篩を消した型は、範囲の変数を消しても変わらない -/

mutual
  theorem Ty.erase_eraseRanges : (a : Ty) → a.eraseRanges.erase = a.erase
    | .base _ => rfl
    | .opaque _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .data d as => by
        simp only [Ty.eraseRanges, Ty.erase]
        rw [Ty.eraseList_eraseRangesTys as]
    | .list a => by simp only [Ty.eraseRanges, Ty.erase, Ty.erase_eraseRanges a]
    | .fn _ _ _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .tvar _ => rfl
    | .reference _ => by simp [Ty.eraseRanges, Ty.erase]
    | .lazy _ => by simp [Ty.eraseRanges, Ty.erase]
    | .cont _ _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .map a b => by simp only [Ty.eraseRanges, Ty.erase, Ty.erase_eraseRanges a, Ty.erase_eraseRanges b]
    | .set a => by simp only [Ty.eraseRanges, Ty.erase, Ty.erase_eraseRanges a]
    | .bytes => rfl
    | .dict _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .tapp _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .ctor _ => rfl
    | .refined a _ => by simp only [Ty.eraseRanges, Ty.erase, Ty.erase_eraseRanges a]
    | .dependentFn _ => by simp [Ty.eraseRanges, Ty.erase]
    | .external _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .scoped _ _ _ => by simp [Ty.eraseRanges, Ty.erase]
    | .pathBases => rfl
    | .scopePattern _ => rfl
  theorem Ty.eraseList_eraseRangesTys : (as : List Ty) → Ty.eraseList (Ty.eraseRangesTys as) = Ty.eraseList as
    | [] => rfl
    | a :: as => by
        simp only [Ty.eraseRangesTys, Ty.eraseList]
        rw [Ty.erase_eraseRanges a, Ty.eraseList_eraseRangesTys as]
end

namespace Surface

/-- `@reflect` の関数の呼出しの写しの形: 署名があり、引数を仮引数の順に並べ、仮引数と結果の型を型引数で具体化できて、
値は署名を具体化した記号の適用である。 -/
theorem ReflectTermEnv.call?_app {E : ReflectTermEnv} {fn : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} (h : E.call? fn ts positions xs = some v) :
    ∃ sig ordered want res, E.sigOf fn = some sig ∧
      reflectArgsInOrder sig.params.length positions xs = some ordered ∧
      sig.params.mapM (fun a => a.erase.inst (ts.map Ty.erase)) = some want ∧
      sig.ret.erase.inst (ts.map Ty.erase) = some res ∧
      v = (some (.app (.defined fn) (reflectInstSig (ts.map Ty.erase) want res) (ordered.map Prod.fst)), res) := by
  unfold ReflectTermEnv.call? at h
  obtain ⟨sig, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨ordered, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨want, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨res, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact ⟨sig, ordered, want, res, hs, ho, hw, hr, rfl⟩
    · cases h
  · cases h

theorem mapM_map_eraseRanges {β : Type} (g : Ty → Option β) :
    (as : List Ty) → (as.map Ty.eraseRanges).mapM g = as.mapM (fun a => g a.eraseRanges)
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.mapM_cons, mapM_map_eraseRanges g as]

/-- 停止の義務の呼出しの署名は、範囲の変数を消した義務と、範囲の変数を消した呼ばれる側の行でも、呼出しの写しの署名で
ある。 -/
theorem MetricObligation.callSig?_eraseRanges {ob : MetricObligation} {dg : LogicDef} {sigP : List Ty} {sigR : Ty}
    {want : List ErasedTy} {res : ErasedTy}
    (hp : dg.params = sigP.map Ty.eraseRanges) (hr : dg.ret = sigR.eraseRanges)
    (hw : sigP.mapM (fun a => a.erase.inst (ob.typeArgs.map Ty.erase)) = some want)
    (hres : sigR.erase.inst (ob.typeArgs.map Ty.erase) = some res) :
    ob.eraseRanges.callSig? dg = some (reflectInstSig (ob.typeArgs.map Ty.erase) want res) := by
  have hes : ob.eraseRanges.typeArgs.map Ty.erase = ob.typeArgs.map Ty.erase := by
    simp only [MetricObligation.eraseRanges, List.map_map]
    congr 1
    funext a
    exact Ty.erase_eraseRanges a
  unfold MetricObligation.callSig?
  simp only [hes, hp, hr, Ty.erase_eraseRanges]
  rw [mapM_map_eraseRanges, show (fun a : Ty => a.eraseRanges.erase.inst (ob.typeArgs.map Ty.erase)) =
    (fun a : Ty => a.erase.inst (ob.typeArgs.map Ty.erase)) from funext fun a => by rw [Ty.erase_eraseRanges], hw]
  simp [hres]

/-- 定義の表の行の仮引数と結果の型は、宣言の型の範囲の変数を消したもので、呼出しの写しの署名は宣言の型である。 -/
theorem Program.reflectDefRow?_sig {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ d, p.defs f = some d ∧ r.params = d.params.map Ty.eraseRanges ∧ r.ret = d.ret.eraseRanges ∧
      p.reflectCallSig f = some { ntys := d.tparams.length, params := d.params, ret := d.ret } := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · rename_i hadm
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    have hrf : p.isReflectFun f = true := by
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hadm
      unfold Program.reflectAdmitted at hadm
      rw [hd] at hadm
      simp only [Bool.and_eq_true] at hadm
      exact hadm.1.1.1.1
    refine ⟨d, hd, rfl, rfl, ?_⟩
    simp only [Program.reflectCallSig, hd, hrf, ↓reduceIte]

end Surface

end Benitoite.Release.Refinement


namespace Benitoite.Release.Refinement.Surface

section CallCase

variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- `mapM` が成り立てば、元の列の各要素の像がある。 -/
theorem mapM_some_of_mem {α β : Type} {g : α → Option β} :
    {xs : List α} → {ys : List β} → xs.mapM g = some ys → ∀ x ∈ xs, ∃ y ∈ ys, g x = some y
  | [], _, _, x, hx => by cases hx
  | x :: xs, ys, h, x', hx' => by
    simp only [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some b =>
      cases hxs : xs.mapM g with
      | none => simp [hx, hxs] at h
      | some bs =>
        simp [hx, hxs] at h
        subst h
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact ⟨b, List.mem_cons_self, hx⟩
        · obtain ⟨y, hy, e⟩ := mapM_some_of_mem hxs x' hx'
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- 値の列の各項の呼出しが条件を満たせば、その項の列の読む位置の呼出しも満たす。 -/
theorem Term.slotsCallsAll_of_values {Q : CallCond} :
    (xs : List ReflectValue) → (∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q) →
      Term.SlotsCallsAll Q (xs.map Prod.fst)
  | [], _ => by simp [Term.SlotsCallsAll]
  | (none, _) :: xs, h => by
      simp only [List.map_cons, Term.SlotsCallsAll]
      exact Term.slotsCallsAll_of_values xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | (some t, _) :: xs, h => by
      simp only [List.map_cons, Term.SlotsCallsAll]
      exact ⟨h _ List.mem_cons_self t rfl, Term.slotsCallsAll_of_values xs (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- 同じ成分の呼出しの対応の葉: 定義の表の行 `d` の関数 `f` の本体の写しで、`@reflect` の関数 `fn` の呼出しの写しの
項は、呼出しの経路の条件と直積の guard が真で、呼出しが同じ成分なら作る義務（範囲の変数を消したもの）が行の義務の列に
あれば、読む位置の同じ成分の呼出しの対応を満たす。署名の一致は `MetricObligation.callSig?_eraseRanges`、成分の一致から
義務を作る相手であることは `Program.reflectDefsWith_same` による。 -/
theorem Program.callCovered_of_call {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {d : LogicDef} (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d)
    {E : ReflectTermEnv} (hE : E.sigOf = p.reflectCallSig) (formation' : CheckFormation.Input)
    {fn : FunName} {ts : List Ty} {positions : List Nat} {xs : List ReflectValue} {v : ReflectValue}
    {path : List Pred} {g : Pred}
    (hcall : E.call? fn ts positions xs = some v)
    (hob : (p.reflectBodyEnv formation' U f).same fn = true → ∀ sig ordered, E.sigOf fn = some sig →
        reflectArgsInOrder sig.params.length positions xs = some ordered →
        MetricObligation.eraseRanges
          { callee := fn, arguments := ordered.map Prod.fst, path := reflectPathWith path g, typeArgs := ts } ∈
          d.obligations)
    (hpath : ∀ q ∈ path, q.interpret ι η = true) (hg : g.interpret ι η = true) :
    ∃ s ordered, reflectArgsInOrder (((E.sigOf fn).map (·.params.length)).getD 0) positions xs = some ordered ∧
      v.1 = some (.app (.defined fn) s (ordered.map Prod.fst)) ∧
      (p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η fn s (ordered.map Prod.fst) := by
  obtain ⟨sig, ordered, want, res, hs, ho, hw, hr, rfl⟩ := ReflectTermEnv.call?_app hcall
  refine ⟨_, ordered, by simp [hs, ho], rfl, ?_⟩
  intro dg hdg hc
  have hsame := Program.reflectDefsWith_same hd hdg hc formation'
  have hmem := hob hsame sig ordered hs ho
  refine ⟨_, hmem, rfl, rfl, ?_, reflectPathWith_of_interpret hpath hg⟩
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hdg
  have hm : (fn, dg) ∈ p.reflectDefsWith formation guideOf U R choice := by
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_, hrow⟩ := Program.reflectDefsWith_mem hm
  obtain ⟨dd, _, hpp, hrr, hcs⟩ := Program.reflectDefRow?_sig hrow
  rw [hE, hcs, Option.some.injEq] at hs
  subst hs
  exact MetricObligation.callSig?_eraseRanges
    (ob := { callee := fn, arguments := ordered.map Prod.fst, path := reflectPathWith path g, typeArgs := ts })
    hpp hrr hw hr

/-- 呼出しの写しの、`@reflect` の関数の呼出しの枝: 子の場合の列が対応の条件を満たし、結果の義務（範囲の変数を消した
もの）が行の義務の列にあれば、結果の場合の列も対応の条件を満たす。子の義務は結果の義務に含まれる。 -/
theorem Program.reflectCallOut?_reflect_callsAll {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : LogicDef}
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d)
    {E : ReflectTermEnv} (hE : E.sigOf = p.reflectCallSig) {formation' : CheckFormation.Input}
    {path : List Pred} {fn : FunName} {ts : List Ty} {es : List Eff} {rs : List RangeIx} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} {o : ReflectSlotOut} {sig : ReflectCallSig}
    (hsig : E.sigOf fn = some sig)
    (h : reflectCallOut? (p.reflectBodyEnv formation' U f) E path (.funName fn ts es rs) positions srcs os = some o)
    (hos : ∀ o' ∈ os, ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)
      o'.cases)
    (hobs : ∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations)
    (hpath : ∀ q ∈ path, q.interpret ι η = true) :
    ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases ∧
      ∀ o' ∈ os, ∀ ob ∈ o'.obligations, ob ∈ o.obligations := by
  unfold reflectCallOut? at h
  simp only [reflectOuts, hsig] at h
  obtain ⟨out, hout, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hs, hhs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, fun o' ho' ob hob => List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', hob⟩)⟩
  apply reflectCombineProd_callsAll (reflectProduct_callsAll _ (by
    intro cs hcs
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hcs
    exact hos o' ho')) _ hout
  intro g xs v hgx hg hxs hv t ht
  obtain ⟨s, ordered, hord, hv1, hQ⟩ := Program.callCovered_of_call hd hE formation' hv
    (by
      intro hsame sig' ordered' hsig' hord'
      rw [hsig, Option.some.injEq] at hsig'
      subst hsig'
      apply hobs
      apply List.mem_append_left
      simp only [hsame, ↓reduceIte] at hhs
      obtain ⟨ob, hob, hob'⟩ := mapM_some_of_mem hhs (g, xs) hgx
      simp only [hord', Option.map_some, Option.some.injEq] at hob'
      rw [hob']
      exact hob)
    hpath hg
  rw [hv1, Option.some.injEq] at ht
  subst ht
  simp only [Term.CallsAll]
  have hsub := reflectArgsInOrder_mem hord
  exact ⟨Term.slotsCallsAll_of_values ordered (fun x hx => hxs x (hsub x hx)), hQ⟩

end CallCase

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

/-- 表の行の本体の写し: 行は、本体の場合の列を観測のある結果に移した節の列と、本体の義務の範囲の変数を消した列を持つ。 -/
theorem Program.reflectDefRow?_body {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ dd g o out, p.defs f = some dd ∧ guideOf f = some g ∧
      dd.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv dd) [] g = some o ∧
      o.observed? = some out ∧ r.clauses = out.cases.map (fun (g, t, _) => (⟨g, t⟩ : LogicClause)) ∧
      r.obligations = out.obligations.map MetricObligation.eraseRanges := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · obtain ⟨dd, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out, hout, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    unfold Program.reflectBodyOut? at hout
    split at hout
    · cases hout
    · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
      exact ⟨dd, g, o, out, hd, hg, ho, hobs, rfl, rfl⟩

/-- 観測のある結果に移しても、義務の列は変わらない。 -/
theorem ReflectSlotOut.observed?_obligations {o : ReflectSlotOut} {out : ReflectOut} (h : o.observed? = some out) :
    out.obligations = o.obligations := by
  unfold ReflectSlotOut.observed? at h
  obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- 定義の表の読む位置の同じ成分の呼出しの対応は、各行の本体の写しの場合の列が、その行の対応の条件を満たすことに
帰着する（本体の写しの全ての場合の帰納は、この前提を示す）。 -/
theorem Program.reflectDefsWith_callsCovered_of_body {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice}
    (hbody : ∀ f r, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r →
      ∀ dd g o, p.defs f = some dd → guideOf f = some g →
        dd.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv dd) [] g = some o →
        (∀ ob ∈ o.obligations, ob.eraseRanges ∈ r.obligations) →
        ∀ (ι : SymbolModel) (η : ObservationEnvModel),
          ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered r ι η) o.cases) :
    (p.reflectDefsWith formation guideOf U R choice).CallsCovered := by
  intro f r hl τs os
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hl
  have hm : (f, r) ∈ p.reflectDefsWith formation guideOf U R choice := by
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_, hrow⟩ := Program.reflectDefsWith_mem hm
  obtain ⟨dd, g, o, out, hd, hg, ho, hobs, hcl, hob⟩ := Program.reflectDefRow?_body hrow
  rw [hcl]
  apply clausesCallsAll_of_cases
  apply ReflectSlotOut.observed?_callsAll hobs
  apply hbody f r hl dd g o hd hg ho
  intro ob hmem
  rw [hob, ReflectSlotOut.observed?_obligations hobs]
  exact List.mem_map_of_mem hmem

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section Steps

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

/-- 分岐の段: 条件の場合の列と、条件が真（偽）のときの真（偽）の枝の場合の列が条件を満たせば、分岐の場合の列も満たす
（`if`・`else if` の写しの形）。 -/
theorem reflectIte_callsAll {cc ys ns : List ReflectSlotCase} {p : Pred} (hc : ReflectCasesCallsAll ι η Q cc)
    (hp : reflectCasesPred? cc = some p) (hy : p.interpret ι η = true → ReflectCasesCallsAll ι η Q ys)
    (hn : (reflectNot p).interpret ι η = true → ReflectCasesCallsAll ι η Q ns) :
    ReflectCasesCallsAll ι η Q
      (reflectLive (ys.map (ReflectSlotCase.guarded p) ++ ns.map (ReflectSlotCase.guarded (reflectNot p)))) := by
  have hpc : p.CallsAll ι η Q := reflectCasesPred?_callsAll hc hp
  exact reflectLive_callsAll ((guarded_callsAll hpc hy).append (guarded_callsAll (reflectNot_callsAll hpc) hn))

/-- 場合ごとに続きを写す段: 各場合の guard の読む位置の呼出しが条件を満たし、guard が真のとき続きの写しの場合の列が
条件を満たせば、場合ごとに guard で包んで並べた列も満たす（ブロックの束縛・`match` の照合する値の場合の形）。 -/
theorem reflectGuardedMapM_callsAll {cs : List ReflectSlotCase} {F : ReflectSlotCase → Option ReflectSlotOut}
    {rs : List (List ReflectSlotCase × List MetricObligation)}
    (h : cs.mapM (fun c => (F c).map fun o =>
      ((reflectLive (o.cases.map (ReflectSlotCase.guarded c.1)), o.obligations) :
        List ReflectSlotCase × List MetricObligation)) = some rs)
    (hcs : ∀ c ∈ cs, c.1.CallsAll ι η Q ∧
      ∀ o, F c = some o → c.1.interpret ι η = true → ReflectCasesCallsAll ι η Q o.cases) :
    ReflectCasesCallsAll ι η Q (rs.flatMap Prod.fst) := by
  apply ReflectCasesCallsAll.flatMap
  intro r hr
  obtain ⟨c, hc, he⟩ := reflectMapM_mem h r hr
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
  exact reflectLive_callsAll (guarded_callsAll (hcs c hc).1 ((hcs c hc).2 o ho))

/-- 場合ごとに続きを写す段の義務: 並べた義務の列の各義務は、ある場合の続きの写しの義務である。 -/
theorem reflectGuardedMapM_obligations {cs : List ReflectSlotCase} {F : ReflectSlotCase → Option ReflectSlotOut}
    {rs : List (List ReflectSlotCase × List MetricObligation)}
    (h : cs.mapM (fun c => (F c).map fun o =>
      ((reflectLive (o.cases.map (ReflectSlotCase.guarded c.1)), o.obligations) :
        List ReflectSlotCase × List MetricObligation)) = some rs) :
    ∀ ob ∈ rs.flatMap Prod.snd, ∃ c ∈ cs, ∃ o, F c = some o ∧ ob ∈ o.obligations := by
  intro ob hob
  obtain ⟨r, hr, hob⟩ := List.mem_flatMap.mp hob
  obtain ⟨c, hc, he⟩ := reflectMapM_mem h r hr
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨c, hc, o, ho, hob⟩

end Steps

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section Builders

variable {Q : CallCond}

/-- 値の読む位置の呼出しの条件: 値が項を持てば、その項の呼出しが条件を満たす。 -/
def ReflectValue.CallsAll (Q : CallCond) (x : ReflectValue) : Prop := ∀ t, x.1 = some t → t.CallsAll Q

/-- 構成子の構成は、欄の値の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.con?_callsAll {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {xs : List ReflectValue}
    {v : ReflectValue} (hxs : ∀ x ∈ xs, x.CallsAll Q) (h : E.con? c ts xs = some v) : v.CallsAll Q := by
  unfold ReflectTermEnv.con? at h
  cases hc : E.conOf c with
  | none => simp [hc] at h
  | some dnf =>
    obtain ⟨d, n, fields⟩ := dnf
    simp only [hc, Option.bind_some] at h
    split at h
    · cases hw : fields.mapM fun (a : Ty) => a.erase.inst (ts.map Ty.erase) with
      | none => simp [hw] at h
      | some want =>
        simp only [hw, Option.bind_some] at h
        split at h
        · cases h
          intro t ht
          cases ht
          exact Term.slotsCallsAll_of_values xs hxs
        · cases h
    · cases h

/-- 欄の値の生成は、受け手の項の呼出しの条件を保つ。 -/
theorem reflectFieldValue?_callsAll {d : DataName} {c : ConName} {k : Nat} {a : ErasedTy} {s : Term}
    {v : Option Term} (hs : s.CallsAll Q) (h : reflectFieldValue? d c k a s = some v) :
    ∀ t, v = some t → t.CallsAll Q := by
  unfold reflectFieldValue? at h
  revert h
  cases a.reflectSlot with
  | fixed so => intro h t ht; cases h; cases ht; exact hs
  | unobserved => intro h t ht; cases h; cases ht
  | tvar _ => intro h; cases h

/-- 欄の参照の関数の呼出しは、受け手の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.accessor?_callsAll {E : ReflectTermEnv} {f : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} (hxs : ∀ x ∈ xs, x.CallsAll Q)
    (h : E.accessor? f ts positions xs = some v) : v.CallsAll Q := by
  unfold ReflectTermEnv.accessor? at h
  cases hA : E.accessorOf f with
  | none => simp [hA] at h
  | some A =>
    obtain ⟨r, d, n, fty⟩ := A
    rw [hA] at h
    rcases positions with _ | ⟨_ | p, _ | ⟨p', ps⟩⟩ <;> try (simp at h; done)
    rcases xs with _ | ⟨⟨_ | b, bty⟩, _ | ⟨y, ys⟩⟩ <;> try (simp at h; done)
    have hb : b.CallsAll Q := hxs (some b, bty) List.mem_cons_self b rfl
    simp only at h
    split at h
    · split at h
      · obtain ⟨res, _, hv⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact reflectFieldValue?_callsAll hb hw
      · cases h
    · cases h

/-- record の更新は、元の値と書いた欄の値の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.recordUpdate?_callsAll {E : ReflectTermEnv} {c : ConName} {ts : List Ty} {n : Nat}
    {positions : List Nat} {b : ReflectValue} {xs : List ReflectValue} {v : ReflectValue}
    (hb : b.CallsAll Q) (hxs : ∀ x ∈ xs, x.CallsAll Q)
    (h : E.recordUpdate? c ts n positions b xs = some v) : v.CallsAll Q := by
  unfold ReflectTermEnv.recordUpdate? at h
  split at h
  · cases h
  · obtain ⟨bt, bty⟩ := b
    cases bt with
    | none => simp at h
    | some base =>
      simp only at h
      cases hc : E.conOf c with
      | none => simp [hc] at h
      | some dnf =>
        obtain ⟨d, m, fields⟩ := dnf
        simp only [hc, Option.bind_some] at h
        split at h
        · cases h
        · obtain ⟨ys, hys, hcon⟩ := Option.bind_eq_some_iff.mp h
          refine ReflectTermEnv.con?_callsAll (xs := ys) ?_ hcon
          intro y hy
          obtain ⟨⟨k, fty⟩, _, hk⟩ := reflectMapM_mem hys y hy
          simp only at hk
          split at hk
          · next j _ => exact hxs y (List.mem_iff_getElem?.mpr ⟨j, hk⟩)
          · obtain ⟨a, _, hv⟩ := Option.bind_eq_some_iff.mp hk
            obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
            exact reflectFieldValue?_callsAll (hb base rfl) hw

/-- 幅を広げる変換の項は、引数の項そのものである。 -/
theorem reflectWidenTerm?_callsAll {positions : List Nat} {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (hys : ∀ y ∈ ys, y.1.CallsAll Q) (h : reflectWidenTerm? positions ys = some (t, a)) : t.CallsAll Q := by
  unfold reflectWidenTerm? at h
  split at h
  · next x =>
    split at h
    · cases h; exact hys _ (by simp)
    · cases h
  · cases h

/-- 呼出しの写しの、署名の無い関数の枝（欄の参照と幅を広げる変換）は、引数の値の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.funCall?_callsAll_of_sigOf_none {E : ReflectTermEnv} {f : FunName} {ts : List Ty}
    {positions : List Nat} {xs : List ReflectValue} {v : ReflectValue} (hsig : E.sigOf f = none)
    (hxs : ∀ x ∈ xs, x.CallsAll Q) (h : E.funCall? f ts positions xs = some v) : v.CallsAll Q := by
  unfold ReflectTermEnv.funCall? at h
  split at h
  · next x hc =>
    unfold ReflectTermEnv.call? at hc
    simp [hsig] at hc
  · split at h
    · next x _ ha => cases h; exact ReflectTermEnv.accessor?_callsAll hxs ha
    · split at h
      · obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨t, a⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        intro t' ht'
        cases ht'
        refine reflectWidenTerm?_callsAll ?_ ht
        intro y hy
        obtain ⟨x, hx, hxy⟩ := reflectMapM_mem hys y hy
        obtain ⟨xt, xa⟩ := x
        cases xt with
        | none => simp [ReflectValue.observed?] at hxy
        | some u =>
          simp only [ReflectValue.observed?, Option.some.injEq] at hxy
          subst hxy
          exact hxs _ hx u rfl
      · cases h

end Builders

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section Connectives

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

/-- 真と偽を入れ替える否定の値は、元の値の否定である。 -/
theorem reflectNot_interpret (p : Pred) : (reflectNot p).interpret ι η = !p.interpret ι η := by
  unfold reflectNot
  split <;> simp [Pred.interpret, Pred.atomValue]

/-- 否定の段: 子の場合の列が条件を満たせば、否定の場合の列も満たす。 -/
theorem reflectNotCases_callsAll {cs : List ReflectSlotCase} {p : Pred} (hc : ReflectCasesCallsAll ι η Q cs)
    (hp : reflectCasesPred? cs = some p) :
    ReflectCasesCallsAll ι η Q (reflectPredCases .truth (reflectNot p)) :=
  reflectPredCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ => reflectNot_callsAll (reflectCasesPred?_callsAll hc hp))

/-- 短絡の連言の段: 左の場合の列が条件を満たし、左が真のとき右の場合の列が条件を満たせば、連言の場合の列も満たす。 -/
theorem reflectAndCases_callsAll {cl cr : List ReflectSlotCase} {pl pr : Pred} (hl : ReflectCasesCallsAll ι η Q cl)
    (hpl : reflectCasesPred? cl = some pl) (hr : pl.interpret ι η = true → ReflectCasesCallsAll ι η Q cr)
    (hpr : reflectCasesPred? cr = some pr) :
    ReflectCasesCallsAll ι η Q (reflectPredCases .truth (.and pl pr)) :=
  reflectPredCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ => ⟨reflectCasesPred?_callsAll hl hpl, fun h => reflectCasesPred?_callsAll (hr h) hpr⟩)

/-- 短絡の選言の段: 左の場合の列が条件を満たし、左の否定が真のとき右の場合の列が条件を満たせば、選言の場合の列も
満たす。 -/
theorem reflectOrCases_callsAll {cl cr : List ReflectSlotCase} {pl pr : Pred} (hl : ReflectCasesCallsAll ι η Q cl)
    (hpl : reflectCasesPred? cl = some pl) (hr : (reflectNot pl).interpret ι η = true → ReflectCasesCallsAll ι η Q cr)
    (hpr : reflectCasesPred? cr = some pr) :
    ReflectCasesCallsAll ι η Q (reflectPredCases .truth (.or pl pr)) :=
  reflectPredCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ => ⟨reflectCasesPred?_callsAll hl hpl, fun h =>
      reflectCasesPred?_callsAll (hr (by rw [reflectNot_interpret, h]; rfl)) hpr⟩)

end Connectives

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section PrimBuilders

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

/-- 長さ・大きさの measure の組込みの項は、引数の項の呼出しの条件を保つ。 -/
theorem reflectMeasureTerm?_callsAll {b : PrimName} {ts : List Ty} {positions : List Nat}
    {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy} (hys : ∀ y ∈ ys, y.1.CallsAll Q)
    (h : reflectMeasureTerm? b ts positions ys = some (t, a)) : t.CallsAll Q := by
  unfold reflectMeasureTerm? at h
  split at h
  · next m x _ =>
    simp only at h
    split at h <;> (try simp only at h) <;> split at h <;>
      first | (cases h; done) | (cases h; exact hys x List.mem_cons_self)
  · cases h

/-- 組込みの呼出しの項（観測を持つ引数）は、引数の項の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.primCallObserved?_callsAll {E : ReflectTermEnv} {b : PrimName} {ts : List Ty}
    {positions : List Nat} {srcs : List Expr} {ys : List (Term × ErasedTy)} {t : Term} {a : ErasedTy}
    (hys : ∀ y ∈ ys, y.1.CallsAll Q)
    (h : E.primCallObserved? b ts positions srcs ys = some (t, a)) : t.CallsAll Q := by
  unfold ReflectTermEnv.primCallObserved? at h
  split at h
  · cases h
  split at h
  · split at h
    · exact reflectWidenTerm?_callsAll hys h
    · cases h
  split at h
  · split at h
    · split at h
      · next tp pp ho =>
        split at h
        · cases h
          have htp := hys tp (reflectArgsInOrder_mem ho tp (by simp))
          have hpp := hys pp (reflectArgsInOrder_mem ho pp (by simp))
          simp only [regexMatchTerm, Term.CallsAll, Term.SlotsCallsAll]
          exact ⟨⟨htp, hpp, trivial⟩, trivial⟩
        · cases h
      · cases h
    · cases h
  split at h
  · split at h
    · split at h
      · cases h
        have hp := hys
        simp only [List.mem_singleton, forall_eq] at hp
        simp only [regexPatternTerm, Term.CallsAll, Term.SlotsCallsAll]
        exact ⟨⟨hp, trivial⟩, trivial⟩
      · cases h
    · cases h
  · exact reflectMeasureTerm?_callsAll hys h

/-- 観測を持つ値の列への移しは、値の呼出しの条件を項の呼出しの条件に移す。 -/
theorem ReflectValue.observed?_callsAll {xs : List ReflectValue} {ys : List (Term × ErasedTy)}
    (hxs : ∀ x ∈ xs, x.CallsAll Q) (h : xs.mapM ReflectValue.observed? = some ys) : ∀ y ∈ ys, y.1.CallsAll Q := by
  intro y hy
  obtain ⟨⟨xt, xa⟩, hx, hxy⟩ := reflectMapM_mem h y hy
  cases xt with
  | none => simp [ReflectValue.observed?] at hxy
  | some u =>
    simp only [ReflectValue.observed?, Option.some.injEq] at hxy
    subst hxy
    exact hxs _ hx u rfl

/-- 組込みの呼出しの値は、引数の値の呼出しの条件を保つ。 -/
theorem ReflectTermEnv.primCall?_callsAll {E : ReflectTermEnv} {b : PrimName} {ts : List Ty}
    {positions : List Nat} {srcs : List Expr} {xs : List ReflectValue} {v : ReflectValue}
    (hxs : ∀ x ∈ xs, x.CallsAll Q) (h : E.primCall? b ts positions srcs xs = some v) : v.CallsAll Q := by
  unfold ReflectTermEnv.primCall? at h
  obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨t, a⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  intro t' ht'
  cases ht'
  exact ReflectTermEnv.primCallObserved?_callsAll (ReflectValue.observed?_callsAll hxs hys) ht

/-- `String.charactersIn` の述語は、対象の項の呼出しの条件を保つ。 -/
theorem reflectCharactersIn?_callsAll {ts : List Ty} {positions : List Nat} {srcs : List Expr}
    {xs : List ReflectValue} {P : Pred} (hxs : ∀ x ∈ xs, x.CallsAll Q)
    (h : reflectCharactersIn? ts positions srcs xs = some P) : P.CallsAll ι η Q := by
  unfold reflectCharactersIn? at h
  split at h
  · cases h
  · split at h
    · next t ty _ _ _ lo hi ho _ =>
      split at h
      · split at h
        · cases h
          simp only [Pred.CallsAll, Pred.atomCallsAll]
          exact hxs _ (reflectArgsInOrder_mem ho _ List.mem_cons_self) t rfl
        · cases h
      · cases h
    · cases h

/-- 比較の述語は、二つの項の呼出しの条件を保つ。 -/
theorem reflectCompare_callsAll {op : BinOp} {s : ErasedTy} {a b : Term} {P : Pred} (ha : a.CallsAll Q)
    (hb : b.CallsAll Q) (h : reflectCompare op s a b = some P) : P.CallsAll ι η Q := by
  unfold reflectCompare at h
  split at h <;> (try (cases h; simp only [Pred.CallsAll, Pred.atomCallsAll]; first | exact ⟨ha, hb⟩ | exact ⟨hb, ha⟩))
  · split at h
    · obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Pred.CallsAll, Pred.atomCallsAll]
      exact ⟨ha, hb⟩
    · cases h
  · cases h

/-- 局所の束縛を左から積んでも、束縛の値の呼出しの条件から、局所の環境の条件は保たれる（積む経路は同じ）。 -/
theorem ReflectTermEnv.LocalsCallsAll.pushAll {path : List Pred} :
    {E : ReflectTermEnv} → (bs : List (Option Term × Ty)) → E.LocalsCallsAll ι η Q path →
      ((∀ p ∈ path, p.interpret ι η = true) → ∀ b ∈ bs, ∀ t, b.1 = some t → t.CallsAll Q) →
      (E.pushAll bs).LocalsCallsAll ι η Q path
  | _, [], hE, _ => hE
  | E, (t, a) :: bs, hE, hbs => by
      show ((E.push t a).pushAll bs).LocalsCallsAll ι η Q path
      apply ReflectTermEnv.LocalsCallsAll.pushAll bs
      · intro hp x hx u hu
        simp only [ReflectTermEnv.push, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hbs hp _ List.mem_cons_self u hu
        · exact hE hp x hx u hu
      · intro hp b hb
        exact hbs hp b (List.mem_cons_of_mem _ hb)

end PrimBuilders

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

/-- 呼出しの写しの全ての枝: 子の場合の列が対応の条件を満たし、結果の義務（範囲の変数を消したもの）が行の義務の列に
あれば、結果の場合の列も対応の条件を満たし、子の義務は結果の義務に含まれる。`@reflect` の関数の枝は
`reflectCallOut?_reflect_callsAll`、構成子の判定・欄の参照・幅を広げる変換・組込みの枝は値を作る関数の保存による。 -/
theorem Program.reflectCallOut?_callsAll {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {d : LogicDef} {ι : SymbolModel}
    {η : ObservationEnvModel}
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d)
    {E : ReflectTermEnv} (hE : E.sigOf = p.reflectCallSig) {formation' : CheckFormation.Input}
    {path : List Pred} {g : Expr} {positions : List Nat}
    {srcs : List Expr} {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (h : reflectCallOut? (p.reflectBodyEnv formation' U f) E path g positions srcs os = some o)
    (hos : ∀ o' ∈ os, ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)
      o'.cases)
    (hobs : ∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations)
    (hpath : ∀ q ∈ path, q.interpret ι η = true) :
    ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases ∧
      ∀ o' ∈ os, ∀ ob ∈ o'.obligations, ob ∈ o.obligations := by
  have hcs : ∀ cs ∈ os.map (·.cases),
      ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) cs := by
    intro cs hc
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
    exact hos o' ho'
  cases g with
  | funName fn ts es rs =>
    cases hsig : E.sigOf fn with
    | some sig => exact Program.reflectCallOut?_reflect_callsAll hd hE hsig h hos hobs hpath
    | none =>
      cases ht : (p.reflectBodyEnv formation' U f).testerOf fn with
      | some c =>
        unfold reflectCallOut? at h
        simp only [reflectOuts, ht, hsig] at h
        obtain ⟨cs, hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨?_, fun o' ho' ob hob => List.mem_flatMap.mpr ⟨o', ho', hob⟩⟩
        refine reflectCombinePred_callsAll hcs ?_ hcs'
        intro xs P hxs hP
        split at hP
        · next t _ =>
          split at hP
          · cases hP
            simp only [Pred.CallsAll, Pred.atomCallsAll]
            exact hxs _ List.mem_cons_self t rfl
          · cases hP
        · cases hP
      | none =>
        unfold reflectCallOut? at h
        simp only [reflectOuts, ht, hsig] at h
        obtain ⟨cs, hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨?_, fun o' ho' ob hob => List.mem_flatMap.mpr ⟨o', ho', hob⟩⟩
        exact reflectCombine_callsAll hcs
          (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) hcs'
  | primName b ts es rs =>
    unfold reflectCallOut? at h
    simp only [reflectOuts] at h
    split at h
    · obtain ⟨cs, hcs', rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨?_, fun o' ho' ob hob => List.mem_flatMap.mpr ⟨o', ho', hob⟩⟩
      exact reflectCombinePred_callsAll hcs (fun xs P hxs hP => reflectCharactersIn?_callsAll hxs hP) hcs'
    · obtain ⟨cs, hcs', rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨?_, fun o' ho' ob hob => List.mem_flatMap.mpr ⟨o', ho', hob⟩⟩
      exact reflectCombine_callsAll hcs (fun xs v hxs hv => ReflectTermEnv.primCall?_callsAll hxs hv) hcs'
  | _ => simp [reflectCallOut?] at h

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

/-! ## 義務の包含（場合の列の条件を前提に取らない形） -/

/-- 呼出しの写しの子の義務は、結果の義務に含まれる。子の場合の列の条件を前提に取らないので、子の写しに帰納の仮定を
当てる前に、子の義務が行の義務の列にあることを示すのに使える。 -/
theorem reflectCallOut?_obligations_sub {B : ReflectBodyEnv} {E : ReflectTermEnv} {path : List Pred} {g : Expr}
    {positions : List Nat} {srcs : List Expr} {os : List ReflectSlotOut} {o : ReflectSlotOut}
    (h : reflectCallOut? B E path g positions srcs os = some o) :
    ∀ o' ∈ os, ∀ ob ∈ o'.obligations, ob ∈ o.obligations := by
  intro o' ho' ob hob
  have hm : ob ∈ os.flatMap (·.obligations) := List.mem_flatMap.mpr ⟨o', ho', hob⟩
  cases g with
  | funName fn ts es rs =>
    unfold reflectCallOut? at h
    simp only [reflectOuts] at h
    split at h
    · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hm
    · obtain ⟨out, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hs, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_append_right _ hm
    · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hm
  | primName b ts es rs =>
    unfold reflectCallOut? at h
    simp only [reflectOuts] at h
    split at h
    · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hm
    · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hm
  | _ => simp [reflectCallOut?] at h

/-- 場合ごとに続きを写す段の義務（順方向）: ある場合の続きの写しの義務は、並べた義務の列にある。 -/
theorem reflectGuardedMapM_obligations_of_mem {cs : List ReflectSlotCase}
    {F : ReflectSlotCase → Option ReflectSlotOut} {rs : List (List ReflectSlotCase × List MetricObligation)}
    (h : cs.mapM (fun c => (F c).map fun o =>
      ((reflectLive (o.cases.map (ReflectSlotCase.guarded c.1)), o.obligations) :
        List ReflectSlotCase × List MetricObligation)) = some rs)
    {c : ReflectSlotCase} (hc : c ∈ cs) {o : ReflectSlotOut} (ho : F c = some o) {ob : MetricObligation}
    (hob : ob ∈ o.obligations) : ob ∈ rs.flatMap Prod.snd := by
  obtain ⟨r, hr, he⟩ := mapM_some_of_mem h c hc
  rw [ho, Option.map_some, Option.some.injEq] at he
  exact List.mem_flatMap.mpr ⟨r, hr, by rw [← he]; exact hob⟩

end Benitoite.Release.Refinement.Surface
