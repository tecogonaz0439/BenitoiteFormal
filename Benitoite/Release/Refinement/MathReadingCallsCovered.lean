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
- パターンの照合（`Pattern.reflectMatch?_callsAll` ほか）と腕の選択肢（`reflectAlternatives?_callsAll`・
  `reflectAltSelections?_callsAll`）、欄の位置の値を持つ式の値の写し（`Expr.reflectValue?_callsAll_of_fieldValue`）。
- 本体の写しの全ての場合の同時の帰納（`Expr.reflectCases?_callsCovered`・`Exprs.reflectCasesList?_callsCovered`・
  `Arms.reflectCases?_callsCovered`・`Block.reflectCases?_callsCovered`）で `reflectDefsWith_callsCovered_of_body` の
  前提を示し、写しの定義の表の対応を閉じる（`Program.reflectDefsWith_callsCovered`・`Program.reflectDefs_callsCovered`）。
  腕の guard の写しは、前の腕の除外とパターンの条件が真の経路で読むので、guard の述語の読む位置の呼出しは、除外と
  パターンの条件が真のときだけ求める（連言の短絡の順と同じ）。
- 行の measure の項（`Program.reflectDefRow?_measureTerm`・`Program.reflectDefRow?_measureAt`）。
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
  | unobserved =>
    intro h t ht; cases h; cases ht
    simp only [fieldProjTerm, Term.CallsAll, Term.SlotsCallsAll]
    exact ⟨⟨hs, trivial⟩, trivial⟩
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

namespace Benitoite.Release.Refinement.Surface

section PatternCalls

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

theorem reflectFieldTerm?_callsAll {d : DataName} {c : ConName} {k : Nat} {fty : Ty} {s : Term} {v : Option Term}
    (hs : s.CallsAll Q) (h : reflectFieldTerm? d c k fty (some s) = some v) : ∀ t, v = some t → t.CallsAll Q :=
  reflectFieldValue?_callsAll hs h

theorem reflectElemValue?_callsAll {e : Ty} {s k : Term} {rd : Option (DataName × ErasedTyList)} {v : Option Term}
    (hs : s.CallsAll Q) (hk : k.CallsAll Q) (h : reflectElemValue? e s k rd = some v) :
    ∀ t, v = some t → t.CallsAll Q := by
  unfold reflectElemValue? at h
  revert h
  cases (e.erase).reflectSlot with
  | fixed so =>
    intro h t ht; cases h; cases ht
    simp only [listAtTerm, Term.CallsAll, Term.SlotsCallsAll]
    exact ⟨⟨hs, hk, trivial⟩, trivial⟩
  | unobserved =>
    intro h t ht; cases h; cases ht
    simp only [listAtUnobservedTerm, Term.CallsAll, Term.SlotsCallsAll]
    exact ⟨⟨hs, hk, trivial⟩, trivial⟩
  | tvar _ => intro h; cases h

mutual
  theorem Pattern.reflectMatch?_callsAll (B : ReflectBodyEnv) :
      (q : Pattern) → (s : Option Term) → (a : Ty) → (r : Pred × List (Option Term × Ty)) →
      (∀ t, s = some t → t.CallsAll Q) → q.reflectMatch? B s a = some r →
      r.1.CallsAll ι η Q ∧ ∀ b ∈ r.2, ∀ t, b.1 = some t → t.CallsAll Q
    | .wild, s, a, r, _, h => by
        simp only [Pattern.reflectMatch?, Option.some.injEq] at h; subst h
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
    | .var, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?, Option.some.injEq] at h; subst h
        refine ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], ?_⟩
        intro b hb t ht
        simp only [List.mem_singleton] at hb
        subst hb
        exact hs t ht
    | .unit, s, a, r, _, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
    | .integer n, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨hs st hst, by simp [Term.CallsAll]⟩, by simp⟩
    | .negInt m, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨hs st hst, by simp [Term.CallsAll]⟩, by simp⟩
    | .boolean b, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨hs st hst, by simp [Term.CallsAll]⟩, by simp⟩
    | .character c, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨hs st hst, by simp [Term.CallsAll]⟩, by simp⟩
    | .string t, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨hs st hst, by simp [Term.CallsAll]⟩, by simp⟩
    | .range lo hi, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
        have hc := hs st hst
        split at h
        · cases h
          exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨⟨by simp [Term.CallsAll], hc⟩, fun _ =>
            ⟨hc, by simp [Term.CallsAll]⟩⟩, by simp⟩
        · cases h
          exact ⟨by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact ⟨⟨by simp [Term.CallsAll], hc⟩, fun _ =>
            ⟨hc, by simp [Term.CallsAll]⟩⟩, by simp⟩
        · cases h
    | .con _ c args, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨d, fs⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p, bs⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := Pattern.reflectMatchFields?_callsAll B st d c 0 fs args (p, bs) (hs st hst) hp
        exact ⟨reflectAnd_callsAll (by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact hs st hst) (fun _ => ih.1),
          ih.2⟩
    | .record c n positions args, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨d, fs⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨⟨p, bs⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
          have ih := Pattern.reflectMatchRecord?_callsAll B st d c fs positions args (p, bs) (hs st hst) hp
          refine ⟨reflectAnd_callsAll (by simp only [Pred.CallsAll, Pred.atomCallsAll]; exact hs st hst)
            (fun _ => ih.1), ?_⟩
          intro b hb t ht
          obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hb
          exact ih.2 x ((List.mergeSort_perm _ _).mem_iff.mp hx) b hbx t ht
        · cases h
    | .list before rest after, s, a, r, hs, h => by
        simp only [Pattern.reflectMatch?] at h
        obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
        have hc := hs st hst
        split at h
        · next e _ =>
          obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨p2, b2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
          have hlen : (Term.measure .listLength st).CallsAll Q := by simp only [Term.CallsAll]; exact hc
          have ih1 := Pattern.reflectMatchElems?_callsAll B e _ 0 before (p1, b1)
            (fun k v hv => reflectElemValue?_callsAll hc (by simp [Term.CallsAll]) hv) h1
          have ih2 := Pattern.reflectMatchElems?_callsAll B e _ 0 after (p2, b2)
            (fun k v hv => reflectElemValue?_callsAll hc
              (by simp only [Term.CallsAll]; exact ⟨hlen, trivial⟩) hv) h2
          refine ⟨reflectAnd_callsAll ?_ (fun _ => reflectAnd_callsAll ih1.1 (fun _ => ih2.1)), ?_⟩
          · split <;> simp only [Pred.CallsAll, Pred.atomCallsAll] <;>
              first | exact ⟨hlen, by simp [Term.CallsAll]⟩ | exact ⟨by simp [Term.CallsAll], hlen⟩
          · intro b hb t ht
            simp only [List.mem_append] at hb
            rcases hb with (hb | hb) | hb
            · exact ih1.2 b hb t ht
            · split at hb
              · simp only [List.mem_singleton] at hb
                subst hb
                cases ht
                simp only [listSliceTerm, Term.CallsAll, Term.SlotsCallsAll]
                exact ⟨⟨hc, by simp, ⟨hlen, by simp⟩, trivial⟩, trivial⟩
              · cases hb
            · exact ih2.2 b hb t ht
        · cases h

  theorem Pattern.reflectMatchFields?_callsAll (B : ReflectBodyEnv) (s : Term) (d : DataName) (c : ConName) :
      (k : Nat) → (ftys : List Ty) → (qs : List Pattern) → (r : Pred × List (Option Term × Ty)) →
      s.CallsAll Q → Pattern.reflectMatchFields? B s d c k ftys qs = some r →
      r.1.CallsAll ι η Q ∧ ∀ b ∈ r.2, ∀ t, b.1 = some t → t.CallsAll Q
    | _, [], [], r, _, h => by
        rw [Pattern.reflectMatchFields?, Option.some.injEq] at h; subst h
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
    | k, fty :: ftys, q :: qs, r, hs, h => by
        unfold Pattern.reflectMatchFields? at h
        try simp only at h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih2 := Pattern.reflectMatchFields?_callsAll B s d c (k + 1) ftys qs (p2, b2) hs h2
        have ih1 : p1.CallsAll ι η Q ∧ ∀ b ∈ b1, ∀ t, b.1 = some t → t.CallsAll Q := by
          cases q with
          | wild =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
          | _ =>
            obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
            exact Pattern.reflectMatch?_callsAll B _ t fty (p1, b1) (reflectFieldTerm?_callsAll hs ht) h1
        refine ⟨reflectAnd_callsAll ih1.1 (fun _ => ih2.1), ?_⟩
        intro b hb t ht
        rcases List.mem_append.mp hb with hb | hb
        · exact ih1.2 b hb t ht
        · exact ih2.2 b hb t ht
    | _, [], _ :: _, r, _, h => by simp [Pattern.reflectMatchFields?] at h
    | _, _ :: _, [], r, _, h => by simp [Pattern.reflectMatchFields?] at h

  theorem Pattern.reflectMatchRecord?_callsAll (B : ReflectBodyEnv) (s : Term) (d : DataName) (c : ConName)
      (fs : List Ty) :
      (ks : List Nat) → (qs : List Pattern) → (r : Pred × List (Nat × List (Option Term × Ty))) →
      s.CallsAll Q → Pattern.reflectMatchRecord? B s d c fs ks qs = some r →
      r.1.CallsAll ι η Q ∧ ∀ x ∈ r.2, ∀ b ∈ x.2, ∀ t, b.1 = some t → t.CallsAll Q
    | [], [], r, _, h => by
        rw [Pattern.reflectMatchRecord?, Option.some.injEq] at h; subst h
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
    | k :: ks, q :: qs, r, hs, h => by
        unfold Pattern.reflectMatchRecord? at h
        try simp only at h
        obtain ⟨fty, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih2 := Pattern.reflectMatchRecord?_callsAll B s d c fs ks qs (p2, b2) hs h2
        have ih1 : p1.CallsAll ι η Q ∧ ∀ b ∈ b1, ∀ t, b.1 = some t → t.CallsAll Q := by
          cases q with
          | wild =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
          | _ =>
            obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
            exact Pattern.reflectMatch?_callsAll B _ t fty (p1, b1) (reflectFieldTerm?_callsAll hs ht) h1
        refine ⟨reflectAnd_callsAll ih1.1 (fun _ => ih2.1), ?_⟩
        intro x hx b hb t ht
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ih1.2 b hb t ht
        · exact ih2.2 x hx b hb t ht
    | [], _ :: _, r, _, h => by simp [Pattern.reflectMatchRecord?] at h
    | _ :: _, [], r, _, h => by simp [Pattern.reflectMatchRecord?] at h

  theorem Pattern.reflectMatchElems?_callsAll (B : ReflectBodyEnv) (e : Ty) (atK : Nat → Option (Option Term)) :
      (k : Nat) → (qs : List Pattern) → (r : Pred × List (Option Term × Ty)) →
      (∀ k v, atK k = some v → ∀ t, v = some t → t.CallsAll Q) →
      Pattern.reflectMatchElems? B e atK k qs = some r →
      r.1.CallsAll ι η Q ∧ ∀ b ∈ r.2, ∀ t, b.1 = some t → t.CallsAll Q
    | _, [], r, _, h => by
        rw [Pattern.reflectMatchElems?, Option.some.injEq] at h; subst h
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
    | k, q :: qs, r, hat, h => by
        unfold Pattern.reflectMatchElems? at h
        try simp only at h
        obtain ⟨⟨p1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨p2, b2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih2 := Pattern.reflectMatchElems?_callsAll B e atK (k + 1) qs (p2, b2) hat h2
        have ih1 : p1.CallsAll ι η Q ∧ ∀ b ∈ b1, ∀ t, b.1 = some t → t.CallsAll Q := by
          cases q with
          | wild =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], by simp⟩
          | _ =>
            obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
            exact Pattern.reflectMatch?_callsAll B _ t e (p1, b1) (hat k t ht) h1
        refine ⟨reflectAnd_callsAll ih1.1 (fun _ => ih2.1), ?_⟩
        intro b hb t ht
        rcases List.mem_append.mp hb with hb | hb
        · exact ih1.2 b hb t ht
        · exact ih2.2 b hb t ht
end

end PatternCalls

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section AltCalls

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

theorem reflectSelectConds_snd_mem {β : Type} : (np : Pred) → (ms : List (Pred × β)) →
    ∀ x ∈ reflectSelectConds np ms, ∃ m ∈ ms, x.2 = m.2
  | _, [] => by simp [reflectSelectConds]
  | np, (m, b) :: rest => by
      intro x hx
      simp only [reflectSelectConds, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨(m, b), List.mem_cons_self, rfl⟩
      · obtain ⟨m', hm', he⟩ := reflectSelectConds_snd_mem _ rest x hx
        exact ⟨m', List.mem_cons_of_mem _ hm', he⟩

theorem reflectSelectConds_callsAll {β : Type} : (np : Pred) → (ms : List (Pred × β)) →
    np.CallsAll ι η Q → (∀ m ∈ ms, m.1.CallsAll ι η Q) → ∀ x ∈ reflectSelectConds np ms, x.1.CallsAll ι η Q
  | _, [], _, _ => by simp [reflectSelectConds]
  | np, (m, b) :: rest, hnp, hms => by
      intro x hx
      simp only [reflectSelectConds, List.mem_cons] at hx
      have hm := hms (m, b) List.mem_cons_self
      rcases hx with rfl | hx
      · exact reflectAnd_callsAll hm (fun _ => hnp)
      · exact reflectSelectConds_callsAll _ rest (reflectAnd_callsAll hnp (fun _ => reflectNot_callsAll hm))
          (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')) x hx

/-- 腕の選択肢の照合は、照合する値の項の条件から、条件と束縛の条件を保つ。 -/
theorem reflectAlternatives?_callsAll {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {r : Pred × List (Option Term × Ty)} (hs : ∀ t, s = some t → t.CallsAll Q)
    (h : reflectAlternatives? B s a alts = some r) :
    r.1.CallsAll ι η Q ∧ ∀ b ∈ r.2, ∀ t, b.1 = some t → t.CallsAll Q := by
  unfold reflectAlternatives? at h
  split at h
  · exact Pattern.reflectMatch?_callsAll B _ s a r hs h
  · obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      refine ⟨reflectOrList_callsAll _ ?_, by simp⟩
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨alt, _, he⟩ := reflectMapM_mem hrs x hx
      exact (Pattern.reflectMatch?_callsAll B _ s a x hs he).1
    · cases h

/-- 変数を束縛する選択肢の選ぶ条件と束縛は、照合する値の項の条件から、条件を保つ。 -/
theorem reflectAltSelections?_callsAll {B : ReflectBodyEnv} {s : Option Term} {a : Ty} {alts : List Alternative}
    {sel : List (Pred × List (Option Term × Ty))} (hs : ∀ t, s = some t → t.CallsAll Q)
    (h : reflectAltSelections? B s a alts = some sel) :
    ∀ x ∈ sel, x.1.CallsAll ι η Q ∧ ∀ b ∈ x.2, ∀ t, b.1 = some t → t.CallsAll Q := by
  unfold reflectAltSelections? at h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h
  have hall : ∀ m ∈ ms, m.1.CallsAll ι η Q ∧ ∀ b ∈ m.2, ∀ t, b.1 = some t → t.CallsAll Q := by
    intro m hm
    obtain ⟨alt, _, he⟩ := reflectMapM_mem hms m hm
    obtain ⟨⟨p, bs⟩, hpb, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨bs', hbs', rfl⟩ := Option.map_eq_some_iff.mp he
    have := Pattern.reflectMatch?_callsAll (ι := ι) (η := η) B _ s a (p, bs) hs hpb
    exact ⟨this.1, fun b hb t ht => this.2 b (Refinement.selectSlots_mem hbs' b hb) t ht⟩
  have hsel := reflectSelectConds_callsAll .truth ms (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun m hm => (hall m hm).1)
  intro x hx
  obtain ⟨m, hm, he⟩ := reflectSelectConds_snd_mem .truth ms x hx
  exact ⟨hsel x hx, fun b hb' t ht => (hall m hm).2 b (he ▸ hb') t ht⟩

end AltCalls

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section LeafCalls

variable {ι : SymbolModel} {η : ObservationEnvModel} {Q : CallCond}

theorem reflectConst_callsAll {g : Term → Option (Term × ErasedTy)}
    (hg : ∀ t, g t = t.reflectConstSort?.map fun s => (t, ErasedTy.sort s)) {t u : Term} {a : ErasedTy}
    (h : g t = some (u, a)) : u.CallsAll Q := by
  rw [hg] at h
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  cases t <;> simp [Term.reflectConstSort?] at hs <;> simp [Term.CallsAll]

/-- 定数の葉の値は、呼出しを持たない。 -/
theorem Expr.reflectValue?_leaf_callsAll {E : ReflectTermEnv} {e : Expr} (he : e.reflectLeaf = true)
    {x : ReflectValue} (hx : e.reflectValue? E = some x) : ∀ t, x.1 = some t → t.CallsAll Q := by
  intro t ht
  cases e <;> (try (simp [Expr.reflectLeaf] at he; done)) <;> simp only [Expr.reflectValue?] at hx
  case literal l =>
    split at hx
    · cases hx; cases ht; simp [Term.CallsAll]
    · obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨t', _, hc⟩ := Option.bind_eq_some_iff.mp hc
      cases ht
      exact reflectConst_callsAll (fun _ => rfl) hc
  case unit => cases hx; cases ht; simp [Term.CallsAll]
  all_goals first
    | (obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hx; cases ht; simp [Term.CallsAll])
    | (obtain ⟨⟨u, a⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
       obtain ⟨t', _, hc⟩ := Option.bind_eq_some_iff.mp hc
       cases ht
       exact reflectConst_callsAll (fun _ => rfl) hc)

/-- 定数の葉の写しの場合の列は、どの条件も満たす（呼出しを持たない）。 -/
theorem reflectTermOut?_leaf_callsAll {E : ReflectTermEnv} {e : Expr} (he : e.reflectLeaf = true)
    {o : ReflectSlotOut} (h : reflectTermOut? E e = some o) : ReflectCasesCallsAll ι η Q o.cases := by
  unfold reflectTermOut? at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
    (fun _ => Expr.reflectValue?_leaf_callsAll he hx)

end LeafCalls

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section ValueCalls

variable {Q : CallCond}

/-- 引数の位置の値を持つ式は、欄の位置の値も持つ。 -/
theorem Expr.fieldValueOf_isSome_of_argValueOf (e : Expr) (h : e.argValueOf?.isSome = true) :
    e.fieldValueOf?.isSome = true := by
  cases e
  case paren x =>
    simp only [Expr.argValueOf?, Expr.fieldValueOf?] at h ⊢
    exact Expr.fieldValueOf_isSome_of_argValueOf x h
  case list a es => simpa [Expr.argValueOf?, Expr.fieldValueOf?] using h
  case conCall => simp [Expr.argValueOf?] at h
  case record => simp [Expr.argValueOf?] at h
  all_goals
    simp only [Expr.argValueOf?] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    simp [Expr.fieldValueOf_of_valueOf hv]
termination_by structural e

mutual
/-- 欄の位置の値（`fieldValueOf?`）を持つ式の値の写しは、局所の列の項が条件を満たせば、条件を満たす（局所・定数の葉・
引数の無い構成子・欄が全て値の構成子の呼出しと record の構成・要素が全て値のリストと、その括弧。どれも利用者の関数を
呼ばない）。 -/
theorem Expr.reflectValue?_callsAll_of_fieldValue {E : ReflectTermEnv}
    (hE : ∀ x ∈ E.locals, ∀ t, x.1 = some t → t.CallsAll Q) (e : Expr) (h : e.fieldValueOf?.isSome = true) :
    ∀ x, e.reflectValue? E = some x → ∀ t, x.1 = some t → t.CallsAll Q := by
  intro x hx
  cases e
  case paren y =>
    simp only [Expr.fieldValueOf?] at h
    simp only [Expr.reflectValue?] at hx
    exact Expr.reflectValue?_callsAll_of_fieldValue hE y h x hx
  case «local» i =>
    simp only [Expr.reflectValue?] at hx
    obtain ⟨⟨t, b⟩, hi, hx⟩ := Option.bind_eq_some_iff.mp hx
    dsimp only at hx
    split at hx
    · cases hx
      exact hE _ (List.mem_of_getElem? hi)
    · cases hx
  case nullCon c ts =>
    simp only [Expr.reflectValue?] at hx
    exact ReflectTermEnv.con?_callsAll (fun _ h => by cases h) hx
  case conCall c ts args =>
    have hargs : args.fieldValues?.isSome = true := by
      simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
    simp only [Expr.reflectValue?] at hx
    obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
    exact ReflectTermEnv.con?_callsAll
      (Exprs.reflectValues?_callsAll_of_fieldValues hE args (Exprs.fieldValues_isSome_mem args hargs) xs hxs) hx
  case record c ts positions args =>
    have hargs : args.fieldValues?.isSome = true := by
      simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
    simp only [Expr.reflectValue?] at hx
    obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨⟨dn, n, fields⟩, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨ys, hys, hx⟩ := Option.bind_eq_some_iff.mp hx
    have hall := Exprs.reflectValues?_callsAll_of_fieldValues hE args (Exprs.fieldValues_isSome_mem args hargs) xs hxs
    exact ReflectTermEnv.con?_callsAll (fun y hy => hall y (reflectArgsInOrder_mem hys y hy)) hx
  case list a es =>
    have hes : es.elementValues?.isSome = true := by
      simp only [Expr.fieldValueOf?, Option.isSome_map] at h; exact h
    simp only [Expr.reflectValue?] at hx
    obtain ⟨xs, hxs, hx⟩ := Option.bind_eq_some_iff.mp hx
    have hall := Exprs.reflectValues?_callsAll_of_fieldValues hE es (Exprs.elementValues_isSome_mem es hes) xs hxs
    split at hx
    · cases hx
      intro t ht
      cases ht
      simp only [Term.CallsAll]
      exact Term.slotsCallsAll_of_values xs hall
    · cases hx
  all_goals first
    | (simp [Expr.fieldValueOf?] at h; done)
    | exact Expr.reflectValue?_leaf_callsAll rfl hx
termination_by structural e

/-- 欄の位置の値を持つ式の列の値の写しは、各値が条件を満たす。 -/
theorem Exprs.reflectValues?_callsAll_of_fieldValues {E : ReflectTermEnv}
    (hE : ∀ x ∈ E.locals, ∀ t, x.1 = some t → t.CallsAll Q) :
    (es : Exprs) → (∀ e ∈ es.reflectList, e.fieldValueOf?.isSome = true) →
    ∀ xs, es.reflectValues? E = some xs → ∀ x ∈ xs, ∀ t, x.1 = some t → t.CallsAll Q
  | .nil, _, xs, h => by
      simp only [Exprs.reflectValues?, Option.some.injEq] at h
      subst h
      intro x hx; cases hx
  | .cons e rest, hv, xs, h => by
      simp only [Exprs.reflectValues?] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Expr.reflectValue?_callsAll_of_fieldValue hE e (hv e (by simp [Exprs.reflectList])) x hy
      · exact Exprs.reflectValues?_callsAll_of_fieldValues hE rest
          (fun e' he' => hv e' (by simp [Exprs.reflectList, he'])) ys hys x hx
termination_by structural es _ => es
end

/-- 呼出しの引数の扱いの列の、置く項（`fixed`）は、利用者の関数を呼ばない（文字列のリテラル）。 -/
theorem reflectArgPlans_fixed_callsAll (fn : Expr) (positions : List Nat) (srcs : List Expr) :
    ∀ t a, ReflectArgPlan.fixed t a ∈ reflectArgPlans fn positions srcs → t.CallsAll Q := by
  intro t a hm
  unfold reflectArgPlans at hm
  split at hm
  · split at hm
    · obtain ⟨⟨k, e⟩, _, he⟩ := List.mem_map.mp hm
      dsimp only at he
      split at he
      · split at he
        · cases he; simp [Term.CallsAll]
        · cases he
      · cases he
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    cases he

end ValueCalls

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

section BodyCalls

variable {ι : SymbolModel} {η : ObservationEnvModel}

theorem reflectAnd_interpret_of {p q : Pred} (hp : p.interpret ι η = true) (hq : q.interpret ι η = true) :
    (reflectAnd p q).interpret ι η = true := by
  unfold reflectAnd
  split
  · exact hq
  · exact hp
  · simp [Pred.interpret, Pred.atomValue] at hp
  · simp [Pred.interpret, Pred.atomValue] at hq
  · simp only [Pred.interpret, Bool.and_eq_true]; exact ⟨hp, hq⟩

theorem ReflectTermEnv.pushAll_sigOf : (bs : List (Option Term × Ty)) → (E : ReflectTermEnv) →
    (E.pushAll bs).sigOf = E.sigOf
  | [], _ => rfl
  | (t, a) :: bs, E => by
      show ((E.push t a).pushAll bs).sigOf = E.sigOf
      rw [ReflectTermEnv.pushAll_sigOf bs]
      rfl

variable {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {p : Program}
  {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice} {f : FunName}
  {d : LogicDef} {formation' : CheckFormation.Input}

mutual
/-- 本体の写しの読む位置の同じ成分の呼出しの対応（式）: 局所の環境の条件の下で、写しの義務（範囲の変数を消したもの）が
行の義務の列にあれば、経路の条件が真のとき、写しの場合の列は対応の条件を満たす。 -/
theorem Expr.reflectCases?_callsCovered
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d) (e : Expr) :
    ∀ (E : ReflectTermEnv) (path : List Pred) (g : Check.Guide) (o : ReflectSlotOut),
      E.sigOf = p.reflectCallSig →
      E.LocalsCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) path →
      e.reflectCases? (p.reflectBodyEnv formation' U f) E path g = some o →
      (∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations) → (∀ q ∈ path, q.interpret ι η = true) →
      ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases := by
  intro E path g o hE hL h hobs hpath
  cases e
  case «local» i => exact Expr.reflectCases?_local_callsAll hL h hpath
  case paren x =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact Expr.reflectCases?_callsCovered hd x E path _ o hE hL h hobs hpath
  case returnE t x =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact Expr.reflectCases?_callsCovered hd x E path _ o hE hL h hobs hpath
  case block b =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact Block.reflectCases?_callsCovered hd b E path _ o hE hL h hobs hpath
  case constE t body =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact Expr.reflectCases?_callsCovered hd body E path _ _ hE hL ho' hobs hpath
    · cases h
  case neg t x =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · split at h
      · cases h
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
      · obtain ⟨o', ho', h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := Expr.reflectCases?_callsCovered hd x E path _ o' hE hL ho' hobs hpath
        refine reflectCombine_callsAll (fun c hc => by rw [List.mem_singleton.mp hc]; exact ih) ?_ hcs'
        intro xs v hxs hv
        split at hv
        · next b sb =>
          split at hv
          · cases hv
            intro t ht
            cases ht
            simp only [Term.CallsAll]
            exact hxs _ List.mem_cons_self b rfl
          · cases hv
        · cases hv
  case binary op t l r =>
    cases op
    all_goals
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [reflectComparison?] at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
         obtain ⟨orr, hor, h⟩ := Option.bind_eq_some_iff.mp h
         obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
         have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
           (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
         have ihr := Expr.reflectCases?_callsCovered hd r E path _ orr hE hL hor
           (fun ob h' => hobs ob (List.mem_append_right _ h')) hpath
         refine reflectCombinePred_callsAll (fun c hc => ?_) ?_ hcs
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
           rcases hc with rfl | rfl
           · exact ihl
           · exact ihr
         · intro xs P hxs hP
           split at hP
           · next a sa b sb =>
             split at hP
             · exact reflectCompare_callsAll (hxs _ List.mem_cons_self a rfl)
                 (hxs _ (List.mem_cons_of_mem _ List.mem_cons_self) b rfl) hP
             · cases hP
           · cases hP
         done)
      | skip
    case add | sub =>
      split at h
      · cases h
      · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orr, hor, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
        have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
          (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
        have ihr := Expr.reflectCases?_callsCovered hd r E path _ orr hE hL hor
          (fun ob h' => hobs ob (List.mem_append_right _ h')) hpath
        refine reflectCombine_callsAll (fun c hc => ?_) ?_ hcs
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ihl
          · exact ihr
        · intro xs v hxs hv
          split at hv
          · next a sa b sb =>
            have ha := hxs _ List.mem_cons_self a rfl
            have hb := hxs _ (List.mem_cons_of_mem _ List.mem_cons_self) b rfl
            split at hv
            · cases hv
              intro t' ht'
              cases ht'
              simp [Term.CallsAll, ha, hb]
            · cases hv
          · cases hv
    case mul =>
      split at h
      · cases h
      · split at h
        · obtain ⟨orr, hor, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
          have ihr := Expr.reflectCases?_callsCovered hd r E path _ orr hE hL hor hobs hpath
          refine reflectCombine_callsAll (fun c hc => by rw [List.mem_singleton.mp hc]; exact ihr) ?_ hcs
          intro xs v hxs hv
          split at hv
          · next b sb =>
            split at hv
            · cases hv
              intro t' ht'
              cases ht'
              simp only [Term.CallsAll]
              exact hxs _ List.mem_cons_self b rfl
            · cases hv
          · cases hv
        · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
          have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol hobs hpath
          refine reflectCombine_callsAll (fun c hc => by rw [List.mem_singleton.mp hc]; exact ihl) ?_ hcs
          intro xs v hxs hv
          split at hv
          · next a sa =>
            split at hv
            · cases hv
              intro t' ht'
              cases ht'
              simp only [Term.CallsAll]
              exact hxs _ List.mem_cons_self a rfl
            · cases hv
          · cases hv
        · cases h
    case intDiv | mod =>
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
            have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol hobs hpath
            refine reflectCombine_callsAll (fun c hc => by rw [List.mem_singleton.mp hc]; exact ihl) ?_ hcs
            intro xs v hxs hv
            split at hv
            · next a sa =>
              have ha := hxs _ List.mem_cons_self a rfl
              split at hv
              · cases hv
                intro t' ht'
                cases ht'
                simp [Term.CallsAll, Term.SlotsCallsAll, ha]
              · cases hv
            · cases hv
        · cases h
  case «not» x =>
    unfold Expr.reflectCases? at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pp, hpp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact reflectNotCases_callsAll (Expr.reflectCases?_callsCovered hd x E path _ o' hE hL ho' hobs hpath) hpp
  case «and» l r =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pl, hpl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨orr, hor, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
      (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
    exact reflectAndCases_callsAll ihl hpl (fun hp => Expr.reflectCases?_callsCovered hd r E (reflectPathWith path pl)
      _ orr hE hL.extend hor (fun ob h' => hobs ob (List.mem_append_right _ h'))
      (reflectPathWith_of_interpret hpath hp)) hpr
  case «or» l r =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pl, hpl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨orr, hor, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
      (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
    exact reflectOrCases_callsAll ihl hpl (fun hp => Expr.reflectCases?_callsCovered hd r E
      (reflectPathWith path (reflectNot pl)) _ orr hE hL.extend hor (fun ob h' => hobs ob (List.mem_append_right _ h'))
      (reflectPathWith_of_interpret hpath hp)) hpr
  case ite c yes no =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oc, hoc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oy, hoy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihc := Expr.reflectCases?_callsCovered hd c E path _ oc hE hL hoc
      (fun ob h' => hobs ob (List.mem_append_left _ (List.mem_append_left _ h'))) hpath
    exact reflectIte_callsAll ihc hpp
      (fun hp => Block.reflectCases?_callsCovered hd yes E (reflectPathWith path pp) _ oy hE hL.extend hoy
        (fun ob h' => hobs ob (List.mem_append_left _ (List.mem_append_right _ h')))
        (reflectPathWith_of_interpret hpath hp))
      (fun hn => Block.reflectCases?_callsCovered hd no E (reflectPathWith path (reflectNot pp)) _ on hE hL.extend hon
        (fun ob h' => hobs ob (List.mem_append_right _ h')) (reflectPathWith_of_interpret hpath hn))
  case elseIf c yes no =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oc, hoc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oy, hoy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨on, hon, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihc := Expr.reflectCases?_callsCovered hd c E path _ oc hE hL hoc
      (fun ob h' => hobs ob (List.mem_append_left _ (List.mem_append_left _ h'))) hpath
    exact reflectIte_callsAll ihc hpp
      (fun hp => Block.reflectCases?_callsCovered hd yes E (reflectPathWith path pp) _ oy hE hL.extend hoy
        (fun ob h' => hobs ob (List.mem_append_left _ (List.mem_append_right _ h')))
        (reflectPathWith_of_interpret hpath hp))
      (fun hn => Expr.reflectCases?_callsCovered hd no E (reflectPathWith path (reflectNot pp)) _ on hE hL.extend hon
        (fun ob h' => hobs ob (List.mem_append_right _ h')) (reflectPathWith_of_interpret hpath hn))
  case ifOnly c yes =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oc, hoc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oy, hoy, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihc := Expr.reflectCases?_callsCovered hd c E path _ oc hE hL hoc
      (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
    have hpc : pp.CallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) :=
      reflectCasesPred?_callsAll ihc hpp
    refine (reflectLive_callsAll (guarded_callsAll hpc (fun hp =>
      Block.reflectCases?_callsCovered hd yes E (reflectPathWith path pp) _ oy hE hL.extend hoy
        (fun ob h' => hobs ob (List.mem_append_right _ h')) (reflectPathWith_of_interpret hpath hp)))).append
      (reflectLive_callsAll ?_)
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨reflectNot_callsAll hpc, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  case matchE x s arms =>
    unfold Expr.reflectCases? at h
    split at h
    · rename_i hm gs ga _
      obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      have ihs := Expr.reflectCases?_callsCovered hd s E path gs os hE hL hos
        (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
      apply ReflectCasesCallsAll.flatMap
      intro r hr
      obtain ⟨⟨gsc, ts, ty⟩, hc, he⟩ := reflectMapM_mem hrs r hr
      dsimp only at he
      obtain ⟨oa, hoa, rfl⟩ := Option.map_eq_some_iff.mp he
      have hcC := ihs (gsc, ts, ty) hc
      exact reflectLive_callsAll (guarded_callsAll hcC.1 (fun hg =>
        Arms.reflectCases?_callsCovered hd arms (E.push ts (hm.ty 0)) (reflectPathWith path gsc) ts (hm.ty 0) .truth
          ga oa hE (ReflectTermEnv.LocalsCallsAll.push (c := (gsc, ts, ty)) hL hcC.2) (fun t ht => hcC.2 hg t ht)
          (by simp [Pred.CallsAll, Pred.atomCallsAll]) hoa
          (fun ob h' => hobs ob (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hr, h'⟩)))
          (reflectPathWith_of_interpret hpath hg)))
    · cases h
  case nullCon c ts =>
    unfold Expr.reflectCases? at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
      (fun _ => ReflectTermEnv.con?_callsAll (fun _ h => by cases h) hx)
  case conCall c ts args =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [reflectOuts] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihos := Exprs.reflectCasesList?_callsCovered hd args E path false [] _ os hE hL (fun _ _ h => by cases h)
      hos (fun o' ho' ob h' => hobs ob (List.mem_flatMap.mpr ⟨o', ho', h'⟩)) hpath
    refine reflectCombine_callsAll ?_ (fun xs v hxs hv => ReflectTermEnv.con?_callsAll hxs hv) hcs
    intro cs' hc
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
    exact ihos o' ho'
  case record c ts positions args =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [reflectOuts] at h
    obtain ⟨⟨dn, n, fields⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihos := Exprs.reflectCasesList?_callsCovered hd args E path false [] _ os hE hL (fun _ _ h => by cases h)
      hos (fun o' ho' ob h' => hobs ob (List.mem_flatMap.mpr ⟨o', ho', h'⟩)) hpath
    refine reflectCombine_callsAll ?_ ?_ hcs
    · intro cs' hc
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
      exact ihos o' ho'
    · intro xs v hxs hv
      obtain ⟨ys, hys, hv⟩ := Option.bind_eq_some_iff.mp hv
      exact ReflectTermEnv.con?_callsAll (fun y hy => hxs y (reflectArgsInOrder_mem hys y hy)) hv
  case recordUpdate c ts n positions base args =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ob, hob, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [reflectOuts] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihb := Expr.reflectCases?_callsCovered hd base E path _ ob hE hL hob
      (fun ob' h' => hobs ob' (List.mem_append_left _ h')) hpath
    have ihos := Exprs.reflectCasesList?_callsCovered hd args E path false [] _ os hE hL (fun _ _ h => by cases h)
      hos (fun o' ho' ob' h' => hobs ob' (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o', ho', h'⟩))) hpath
    refine reflectCombine_callsAll ?_ ?_ hcs
    · intro cs' hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihb
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
        exact ihos o' ho'
    · intro xs v hxs hv
      split at hv
      · next b xs' =>
        exact ReflectTermEnv.recordUpdate?_callsAll (hxs b List.mem_cons_self)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hv
      · cases hv
  case list a es =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [reflectOuts] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihos := Exprs.reflectCasesList?_callsCovered hd es E path false [] _ os hE hL (fun _ _ h => by cases h)
      hos (fun o' ho' ob h' => hobs ob (List.mem_flatMap.mpr ⟨o', ho', h'⟩)) hpath
    refine reflectCombine_callsAll ?_ ?_ hcs
    · intro cs' hc
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
      exact ihos o' ho'
    · intro xs v hxs hv
      split at hv
      · cases hv
        intro t ht
        cases ht
        simp only [Term.CallsAll]
        exact Term.slotsCallsAll_of_values xs hxs
      · cases hv
  case call fn lbl positions args =>
    unfold Expr.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    have hsub := reflectCallOut?_obligations_sub h
    have ihos := Exprs.reflectCasesList?_callsCovered hd args E path true
      (reflectArgPlans fn positions args.reflectList) _ os hE hL (reflectArgPlans_fixed_callsAll fn positions _) hos
      (fun o' ho' ob h' => hobs ob (hsub o' ho' ob h')) hpath
    exact (Program.reflectCallOut?_callsAll hd hE h ihos hobs hpath).1
  case pipe l rhs =>
    cases rhs
    case funName fn ts es rs =>
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      have hsub := reflectCallOut?_obligations_sub h
      have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
        (fun ob h' => hobs ob (hsub ol List.mem_cons_self ob h')) hpath
      exact (Program.reflectCallOut?_callsAll hd hE h
        (fun o' ho' => by rw [List.mem_singleton.mp ho']; exact ihl) hobs hpath).1
    case primName b ts es rs =>
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      have hsub := reflectCallOut?_obligations_sub h
      have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
        (fun ob h' => hobs ob (hsub ol List.mem_cons_self ob h')) hpath
      exact (Program.reflectCallOut?_callsAll hd hE h
        (fun o' ho' => by rw [List.mem_singleton.mp ho']; exact ihl) hobs hpath).1
    case call fn lbl positions args =>
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
      have hsub := reflectCallOut?_obligations_sub h
      have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
        (fun ob h' => hobs ob (hsub ol List.mem_cons_self ob h')) hpath
      have ihos := Exprs.reflectCasesList?_callsCovered hd args E path false
        (reflectArgPlans fn positions args.reflectList) _ os hE hL (reflectArgPlans_fixed_callsAll fn positions _) hos
        (fun o' ho' ob h' => hobs ob (hsub o' (List.mem_cons_of_mem _ ho') ob h')) hpath
      refine (Program.reflectCallOut?_callsAll hd hE h ?_ hobs hpath).1
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact ihl
      · exact ihos o' ho'
    case conCall c ts args =>
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [reflectOuts] at h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol
        (fun ob h' => hobs ob (List.mem_flatMap.mpr ⟨ol, List.mem_cons_self, h'⟩)) hpath
      have ihos := Exprs.reflectCasesList?_callsCovered hd args E path false [] _ os hE hL (fun _ _ h => by cases h)
        hos (fun o' ho' ob h' => hobs ob (List.mem_flatMap.mpr ⟨o', List.mem_cons_of_mem _ ho', h'⟩)) hpath
      refine reflectCombine_callsAll ?_ (fun xs v hxs hv => ReflectTermEnv.con?_callsAll hxs hv) hcs
      intro cs' hc
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact ihl
      · exact ihos o' ho'
    case conValue c ts x y =>
      unfold Expr.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ol, hol, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      have ihl := Expr.reflectCases?_callsCovered hd l E path _ ol hE hL hol hobs hpath
      exact reflectCombine_callsAll (fun c hc => by rw [List.mem_singleton.mp hc]; exact ihl)
        (fun xs v hxs hv => ReflectTermEnv.con?_callsAll hxs hv) hcs
    all_goals (unfold Expr.reflectCases? at h; simp at h)
  all_goals first
    | (rw [Expr.reflectCases?_leaf rfl] at h; exact reflectTermOut?_leaf_callsAll rfl h)
    | (unfold Expr.reflectCases? at h; simp [Expr.reflectLeaf] at h)
termination_by structural e

/-- 本体の写しの対応（式の列）。置く項（`fixed`）は条件を満たすこと。値を飛ばす経路の式は、引数の位置の値を持つ。 -/
theorem Exprs.reflectCasesList?_callsCovered
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d) (es : Exprs) :
    ∀ (E : ReflectTermEnv) (path : List Pred) (skipValues : Bool) (plans : List ReflectArgPlan) (g : Check.Guide)
      (os : List ReflectSlotOut),
      E.sigOf = p.reflectCallSig →
      E.LocalsCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) path →
      (∀ t a, ReflectArgPlan.fixed t a ∈ plans →
        t.CallsAll ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)) →
      es.reflectCasesList? (p.reflectBodyEnv formation' U f) E path skipValues plans g = some os →
      (∀ o ∈ os, ∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations) → (∀ q ∈ path, q.interpret ι η = true) →
      ∀ o ∈ os, ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)
        o.cases := by
  intro E path skipValues plans g os hE hL hplans h hobs hpath
  cases es
  case nil =>
    unfold Exprs.reflectCasesList? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    intro o ho; cases ho
  case cons e rest =>
    unfold Exprs.reflectCasesList? at h
    dsimp only at h
    have hplans' : ∀ t a, ReflectArgPlan.fixed t a ∈ plans.tail →
        t.CallsAll ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) :=
      fun t a hm => hplans t a (List.mem_of_mem_tail hm)
    have hfix : ∀ t a, ReflectArgPlan.headOf plans = .fixed t a →
        t.CallsAll ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) := by
      intro t a hh
      cases plans with
      | nil => cases hh
      | cons pl pls =>
        have hh' : pl = .fixed t a := hh
        subst hh'
        exact hplans _ _ List.mem_cons_self
    split at h
    · rename_i hsk
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
      have hrest := Exprs.reflectCasesList?_callsCovered hd rest E path skipValues plans.tail g os' hE hL hplans'
        hos (fun o' ho' => hobs o' (List.mem_cons_of_mem _ ho')) hpath
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · cases hh : ReflectArgPlan.headOf plans with
        | fixed t a =>
          rw [hh] at ho
          cases ho
          exact reflectTermCases_callsAll (g := .truth) (x := (some t, a))
            (by simp [Pred.CallsAll, Pred.atomCallsAll]) (fun _ u hu => (Option.some.inj hu) ▸ hfix t a hh)
        | translate =>
          rw [hh] at ho
          unfold reflectTermOut? at ho
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho
          have hval : e.argValueOf?.isSome = true := (Bool.and_eq_true _ _).mp hsk |>.2
          exact reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ => Expr.reflectValue?_callsAll_of_fieldValue (hL hpath) e
              (Expr.fieldValueOf_isSome_of_argValueOf e hval) x hx)
      · exact hrest o' ho'
    · obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨os', hos, rfl⟩ := Option.map_eq_some_iff.mp h
      have hrest := Exprs.reflectCasesList?_callsCovered hd rest E path skipValues plans.tail _ os' hE hL hplans'
        hos (fun o' ho' => hobs o' (List.mem_cons_of_mem _ ho')) hpath
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · cases hh : ReflectArgPlan.headOf plans with
        | fixed t a =>
          rw [hh] at ho
          cases ho
          exact reflectTermCases_callsAll (g := .truth) (x := (some t, a))
            (by simp [Pred.CallsAll, Pred.atomCallsAll]) (fun _ u hu => (Option.some.inj hu) ▸ hfix t a hh)
        | translate =>
          rw [hh] at ho
          exact Expr.reflectCases?_callsCovered hd e E path _ _ hE hL ho (hobs _ List.mem_cons_self) hpath
      · exact hrest o' ho'
termination_by structural es

/-- 本体の写しの対応（`match` の腕の列）。照合する値の項と、前の腕の除外の読む位置の呼出しが条件を満たすこと。 -/
theorem Arms.reflectCases?_callsCovered
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d) (arms : Arms) :
    ∀ (E : ReflectTermEnv) (path : List Pred) (s : Option Term) (a : Ty) (excl : Pred) (g : Check.Guide)
      (o : ReflectSlotOut),
      E.sigOf = p.reflectCallSig →
      E.LocalsCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) path →
      (∀ t, s = some t → t.CallsAll ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)) →
      excl.CallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) →
      arms.reflectCases? (p.reflectBodyEnv formation' U f) E path s a excl g = some o →
      (∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations) → (∀ q ∈ path, q.interpret ι η = true) →
      ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases := by
  intro E path s a excl g o hE hL hs hexcl h hobs hpath
  cases arms
  case nil =>
    unfold Arms.reflectCases? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc; cases hc
  case cons alts ge body rest =>
    cases ge with
    | none =>
      unfold Arms.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases halt : reflectAlternatives? (p.reflectBodyEnv formation' U f) s a alts with
      | some cb =>
        obtain ⟨c, bs⟩ := cb
        simp only [halt] at h
        obtain ⟨ob, hob, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        have hcb := reflectAlternatives?_callsAll (ι := ι) (η := η) hs halt
        have hhere := reflectAnd_callsAll hexcl (fun _ => hcb.1)
        have ihb := Block.reflectCases?_callsCovered hd body (E.pushAll bs) (reflectPathWith path (reflectAnd excl c)) _
          ob (by rw [ReflectTermEnv.pushAll_sigOf]; exact hE)
          (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hcb.2 b hb t ht)) hob
          (fun ob' h' => hobs ob' (List.mem_append_left _ h'))
        have ihr := Arms.reflectCases?_callsCovered hd rest E path s a (reflectAnd excl (reflectNot c)) _ orest hE hL
          hs (reflectAnd_callsAll hexcl (fun _ => reflectNot_callsAll hcb.1)) horest
          (fun ob' h' => hobs ob' (List.mem_append_right _ h')) hpath
        exact (reflectLive_callsAll (guarded_callsAll hhere
          (fun hh => ihb (reflectPathWith_of_interpret hpath hh)))).append ihr
      | none =>
        simp only [halt] at h
        obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        have hsel' := reflectAltSelections?_callsAll (ι := ι) (η := η) hs hsel
        have hrsC : ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)
            (rs.flatMap Prod.fst) := by
          apply ReflectCasesCallsAll.flatMap
          intro r hr
          obtain ⟨⟨si, bs⟩, hxm, he⟩ := reflectMapM_mem hrs r hr
          dsimp only at he
          obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp he
          have hsb := hsel' (si, bs) hxm
          have hhere := reflectAnd_callsAll hexcl (fun _ => hsb.1)
          have ihb := Block.reflectCases?_callsCovered hd body (E.pushAll bs)
            (reflectPathWith path (reflectAnd excl si)) _ ob (by rw [ReflectTermEnv.pushAll_sigOf]; exact hE)
            (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hsb.2 b hb t ht)) hob
            (fun ob' h' => hobs ob' (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hr, h'⟩)))
          exact reflectLive_callsAll (guarded_callsAll hhere (fun hh => ihb (reflectPathWith_of_interpret hpath hh)))
        have hnext := reflectAnd_callsAll hexcl (fun _ => reflectNot_callsAll (reflectOrList_callsAll _ (fun q hq => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          exact (hsel' x hx).1)))
        have ihr := Arms.reflectCases?_callsCovered hd rest E path s a _ _ orest hE hL hs hnext horest
          (fun ob' h' => hobs ob' (List.mem_append_right _ h')) hpath
        exact hrsC.append ihr
    | some ge =>
      unfold Arms.reflectCases? at h
      obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases halt : reflectAlternatives? (p.reflectBodyEnv formation' U f) s a alts with
      | some cb =>
        obtain ⟨c, bs⟩ := cb
        simp only [halt] at h
        obtain ⟨og, hog, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨pg, hpg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ob, hob, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        have hcb := reflectAlternatives?_callsAll (ι := ι) (η := η) hs halt
        have hE' : (E.pushAll bs).sigOf = p.reflectCallSig := by rw [ReflectTermEnv.pushAll_sigOf]; exact hE
        have ihg := Expr.reflectCases?_callsCovered hd ge (E.pushAll bs) (reflectPathWith path (reflectAnd excl c)) _
          og hE' (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hcb.2 b hb t ht)) hog
          (fun ob' h' => hobs ob' (List.mem_append_left _ (List.mem_append_left _ h')))
        have hpgC : excl.interpret ι η = true → c.interpret ι η = true →
            pg.CallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) := fun he hc =>
          reflectCasesPred?_callsAll (ihg (reflectPathWith_of_interpret hpath (reflectAnd_interpret_of he hc))) hpg
        have hcg := fun he => reflectAnd_callsAll hcb.1 (fun hc => hpgC he hc)
        have hhere := reflectAnd_callsAll hexcl hcg
        have ihb := Block.reflectCases?_callsCovered hd body (E.pushAll bs)
          (reflectPathWith path (reflectAnd excl (reflectAnd c pg))) _ ob hE'
          (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hcb.2 b hb t ht)) hob
          (fun ob' h' => hobs ob' (List.mem_append_left _ (List.mem_append_right _ h')))
        have ihr := Arms.reflectCases?_callsCovered hd rest E path s a (reflectAnd excl (reflectNot (reflectAnd c pg)))
          _ orest hE hL hs (reflectAnd_callsAll hexcl (fun he => reflectNot_callsAll (hcg he))) horest
          (fun ob' h' => hobs ob' (List.mem_append_right _ h')) hpath
        exact (reflectLive_callsAll (guarded_callsAll hhere
          (fun hh => ihb (reflectPathWith_of_interpret hpath hh)))).append ihr
      | none =>
        simp only [halt] at h
        obtain ⟨sel, hsel, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨orest, horest, rfl⟩ := Option.map_eq_some_iff.mp h
        have hsel' := reflectAltSelections?_callsAll (ι := ι) (η := η) hs hsel
        have key : ∀ r ∈ rs, (excl.interpret ι η = true →
            r.1.CallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η)) ∧
            ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) r.2.1 := by
          intro r hr
          obtain ⟨⟨si, bs⟩, hxm, he⟩ := reflectMapM_mem hrs r hr
          dsimp only at he
          obtain ⟨og, hog, he⟩ := Option.bind_eq_some_iff.mp he
          obtain ⟨pg, hpg, he⟩ := Option.bind_eq_some_iff.mp he
          obtain ⟨ob, hob, rfl⟩ := Option.map_eq_some_iff.mp he
          have hsb := hsel' (si, bs) hxm
          have hobsR : ∀ ob' ∈ og.obligations ++ ob.obligations, ob'.eraseRanges ∈ d.obligations := fun ob' h' =>
            hobs ob' (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hr, h'⟩))
          have hE' : (E.pushAll bs).sigOf = p.reflectCallSig := by rw [ReflectTermEnv.pushAll_sigOf]; exact hE
          have ihg := Expr.reflectCases?_callsCovered hd ge (E.pushAll bs) (reflectPathWith path (reflectAnd excl si))
            _ og hE' (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hsb.2 b hb t ht)) hog
            (fun ob' h' => hobsR ob' (List.mem_append_left _ h'))
          have hpgC : excl.interpret ι η = true → si.interpret ι η = true →
              pg.CallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) := fun he hc =>
            reflectCasesPred?_callsAll (ihg (reflectPathWith_of_interpret hpath (reflectAnd_interpret_of he hc))) hpg
          have hsg := fun he => reflectAnd_callsAll hsb.1 (fun hc => hpgC he hc)
          have hhere := reflectAnd_callsAll hexcl hsg
          have ihb := Block.reflectCases?_callsCovered hd body (E.pushAll bs)
            (reflectPathWith path (reflectAnd excl (reflectAnd si pg))) _ ob hE'
            (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun _ b hb t ht => hsb.2 b hb t ht)) hob
            (fun ob' h' => hobsR ob' (List.mem_append_right _ h'))
          exact ⟨hsg, reflectLive_callsAll (guarded_callsAll hhere
            (fun hh => ihb (reflectPathWith_of_interpret hpath hh)))⟩
        have hnext := reflectAnd_callsAll hexcl (fun he => reflectNot_callsAll (reflectOrList_callsAll _ (fun q hq => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          exact (key r hr).1 he)))
        have ihr := Arms.reflectCases?_callsCovered hd rest E path s a _ _ orest hE hL hs hnext horest
          (fun ob' h' => hobs ob' (List.mem_append_right _ h')) hpath
        exact (ReflectCasesCallsAll.flatMap (fun r hr => (key r hr).2)).append ihr
termination_by structural arms

/-- 本体の写しの対応（ブロック）。 -/
theorem Block.reflectCases?_callsCovered
    (hd : (p.reflectDefsWith formation guideOf U R choice).lookup f = some d) (b : Block) :
    ∀ (E : ReflectTermEnv) (path : List Pred) (g : Check.Guide) (o : ReflectSlotOut),
      E.sigOf = p.reflectCallSig →
      E.LocalsCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) path →
      b.reflectCases? (p.reflectBodyEnv formation' U f) E path g = some o →
      (∀ ob ∈ o.obligations, ob.eraseRanges ∈ d.obligations) → (∀ q ∈ path, q.interpret ι η = true) →
      ReflectCasesCallsAll ι η ((p.reflectDefsWith formation guideOf U R choice).CallCovered d ι η) o.cases := by
  intro E path g o hE hL h hobs hpath
  cases b
  case empty =>
    unfold Block.reflectCases? at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨by simp [Pred.CallsAll, Pred.atomCallsAll], fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  case last e =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact Expr.reflectCases?_callsCovered hd e E path _ o hE hL h hobs hpath
  case lastBind x t e =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := Expr.reflectCases?_callsCovered hd e E path _ o' hE hL ho' hobs hpath
    intro c hc
    obtain ⟨⟨cg, ct, ca⟩, hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨(ih _ hc').1, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  case lastDiscard e =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := Expr.reflectCases?_callsCovered hd e E path _ o' hE hL ho' hobs hpath
    intro c hc
    obtain ⟨⟨cg, ct, ca⟩, hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨(ih _ hc').1, fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  case bind x t e rest =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oe, hoe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihe := Expr.reflectCases?_callsCovered hd e E path _ oe hE hL hoe
      (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
    apply ReflectCasesCallsAll.flatMap
    intro r hr
    obtain ⟨⟨gc, te, ty⟩, hc, he⟩ := reflectMapM_mem hrs r hr
    dsimp only at he
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
    have hcC := ihe (gc, te, ty) hc
    exact reflectLive_callsAll (guarded_callsAll hcC.1 (fun hg =>
      Block.reflectCases?_callsCovered hd rest (E.push te t) (reflectPathWith path gc) _ o' hE
        (ReflectTermEnv.LocalsCallsAll.push (c := (gc, te, ty)) hL hcC.2) ho'
        (fun ob h' => hobs ob (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hr, h'⟩)))
        (reflectPathWith_of_interpret hpath hg)))
  case discard e rest =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oe, hoe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
    exact Block.reflectCases?_callsCovered hd rest E path _ o' hE hL ho'
      (fun ob h' => hobs ob (List.mem_append_right _ h')) hpath
  case seq e rest =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oe, hoe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp h
    exact Block.reflectCases?_callsCovered hd rest E path _ o' hE hL ho'
      (fun ob h' => hobs ob (List.mem_append_right _ h')) hpath
  case lastPat x pat t e =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oe, hoe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihe := Expr.reflectCases?_callsCovered hd e E path _ oe hE hL hoe hobs hpath
    intro c hc
    obtain ⟨⟨gc, te, ty⟩, hcm, he⟩ := reflectMapM_mem hcs c hc
    dsimp only at he
    obtain ⟨⟨m, bs⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp he
    have hcC := ihe (gc, te, ty) hcm
    exact ⟨reflectAnd_callsAll hcC.1 (fun hg => (Pattern.reflectMatch?_callsAll (ι := ι) (η := η) _ pat te t (m, bs)
      (hcC.2 hg) hm).1), fun _ t ht => by cases ht; simp [Term.CallsAll]⟩
  case bindPat x pat t e rest =>
    unfold Block.reflectCases? at h
    obtain ⟨gs, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oe, hoe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    have ihe := Expr.reflectCases?_callsCovered hd e E path _ oe hE hL hoe
      (fun ob h' => hobs ob (List.mem_append_left _ h')) hpath
    apply ReflectCasesCallsAll.flatMap
    intro r hr
    obtain ⟨⟨gc, te, ty⟩, hc, he⟩ := reflectMapM_mem hrs r hr
    dsimp only at he
    obtain ⟨⟨m, bs⟩, hm, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp he
    have hcC := ihe (gc, te, ty) hc
    have hmC := fun hg => Pattern.reflectMatch?_callsAll (ι := ι) (η := η) _ pat te t (m, bs) (hcC.2 hg) hm
    have hhere := reflectAnd_callsAll hcC.1 (fun hg => (hmC hg).1)
    exact reflectLive_callsAll (guarded_callsAll hhere (fun hh =>
      Block.reflectCases?_callsCovered hd rest (E.pushAll bs) (reflectPathWith path (reflectAnd gc m)) _ o'
        (by rw [ReflectTermEnv.pushAll_sigOf]; exact hE)
        (ReflectTermEnv.LocalsCallsAll.pushAll bs hL.extend (fun hp' b hb u hu =>
          (hmC (reflectAnd_interpret (reflectPathWith_interpret hp').2).1).2 b hb u hu)) ho'
        (fun ob h' => hobs ob (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hr, h'⟩)))
        (reflectPathWith_of_interpret hpath hh)))
  case builderBind x y =>
    unfold Block.reflectCases? at h
    cases h
termination_by structural b
end

end BodyCalls

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement.Surface

/-- 定義の引数の文脈の環境は、呼出しの写しの署名を宣言の型から読む。 -/
theorem Program.reflectTermEnv_sigOf (p : Program) (dd : Def) : (p.reflectTermEnv dd).sigOf = p.reflectCallSig := rfl

/-- 定義の引数の文脈の局所の列の項は引数の変数で、どの条件も満たす。 -/
theorem Program.reflectTermEnv_localsCallsAll (p : Program) (dd : Def) (ι : SymbolModel) (η : ObservationEnvModel)
    (Q : CallCond) (path : List Pred) : (p.reflectTermEnv dd).LocalsCallsAll ι η Q path := by
  intro _ x hx t ht
  simp only [Program.reflectTermEnv, Program.reflectTermDecls, ReflectTermEnv.paramLocals] at hx
  obtain ⟨⟨i, a⟩, _, rfl⟩ := List.mem_map.mp hx
  dsimp only at ht
  split at ht
  · cases ht
  · cases ht
    simp [Term.CallsAll]

/-- 写しの定義の表の行の節の列の、読む位置の同じ成分の呼出しは、行の停止の義務に対応する。 -/
theorem Program.reflectDefsWith_callsCovered {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} :
    (p.reflectDefsWith formation guideOf U R choice).CallsCovered := by
  apply Program.reflectDefsWith_callsCovered_of_body
  intro f r hl dd g o _ _ ho hobs ι η
  exact Block.reflectCases?_callsCovered hl dd.body (p.reflectTermEnv dd) [] g o
    (Program.reflectTermEnv_sigOf p dd) (Program.reflectTermEnv_localsCallsAll p dd ι η _ []) ho hobs
    (fun _ h => by cases h)

/-- 実入口の定義の表の、読む位置の同じ成分の呼出しの対応。 -/
theorem Program.reflectDefs_callsCovered (q : Check.Input) (p : Program) : (p.reflectDefs q).CallsCovered :=
  Program.reflectDefsWith_callsCovered

end Benitoite.Release.Refinement.Surface

namespace Benitoite.Release.Refinement

/-- 本体の検査の範囲の measure の項は、仮引数の型の範囲の変数を消しても変わらない（位置は `reflectSlot` で読む）。 -/
theorem LogicDef.measureTerm?_eraseRanges (as : List Ty) (k : MeasureKind) :
    LogicDef.measureTerm? (as.map Ty.eraseRanges).length (as.map Ty.eraseRanges) k =
      LogicDef.measureTerm? as.length as k := by
  cases k with
  | metric e => rfl
  | listLength i =>
    simp only [LogicDef.measureTerm?, List.length_map, List.getElem?_map]
    cases as[i]? with
    | none => rfl
    | some a => simp only [Option.map_some, Ty.reflectSlot_eraseRanges]
  | dataSize i =>
    simp only [LogicDef.measureTerm?, List.length_map, List.getElem?_map]
    cases as[i]? with
    | none => rfl
    | some a => simp only [Option.map_some, Ty.reflectSlot_eraseRanges]

namespace Surface

/-- 写しの定義の表の行には、本体の検査の範囲の measure の項がある（`decreases` の項、既定の選択の項、再帰しない関数の
`0`）。 -/
theorem Program.reflectDefRow?_measureTerm {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) :
    ∃ m, LogicDef.measureTerm? r.params.length r.params r.measure = some m := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mk, hmk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    show ∃ m, LogicDef.measureTerm? (d.params.map Ty.eraseRanges).length (d.params.map Ty.eraseRanges) mk = some m
    rw [LogicDef.measureTerm?_eraseRanges]
    unfold Program.reflectMeasure at hmk
    split at hmk
    · obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hmk
      exact ⟨e, rfl⟩
    · split at hmk
      · split at hmk
        · rename_i c _
          split at hmk
          · rename_i hfits
            cases hmk
            exact Option.isSome_iff_exists.mp (DefaultMeasureChoice.measureTerm?_isSome hfits)
          · cases hmk
        · cases hmk
      · cases hmk
        exact ⟨_, rfl⟩

/-- 行の measure から、帰納の一歩の中の範囲の成り立ち（`ScopeHoldsAt.of_fuelRank`）の `hrec` の二つ目の形: 写しの
定義の表の行には measure の項があり、代入した型の数学の意味を満たす引数で、その値は行の measure の値である。 -/
theorem Program.reflectDefRow?_measureAt {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r)
    {cons : ConName → Option ConDecl} {ι ι' : SymbolModel} {ts : List Ty} {os : List (Option Observation)}
    (hargs : MathArgs cons ι' (r.params.map (·.subst ts [])) os) :
    ∃ m, LogicDef.measureTerm? r.params.length r.params r.measure = some m ∧
      ∀ n : Int, m.interpret ι (ObservationEnvModel.ofArgs os) = some (.integer n) → r.measureAt ι os = some n := by
  obtain ⟨m, hm⟩ := Program.reflectDefRow?_measureTerm h
  exact ⟨m, hm, LogicDef.measureAt_of_measureTerm? hm hargs⟩

end Surface

end Benitoite.Release.Refinement
