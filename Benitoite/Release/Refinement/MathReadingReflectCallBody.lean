import Benitoite.Release.Refinement.MathReadingReflectCallDirect

/-!
# 呼出しの腕の、呼ばれる側の結果の篩の前提を本体の側で与える

`@reflect` の関数の呼出しの腕（`Surface.Expr.MathMeaningAt.callReflect`）は、呼ばれる側の結果の篩の行を、写しの場合の列が
満たす呼出しの条件 `Qr` と、`Qr` を満たす呼出しで結果の篩の行が成り立つこと（`hres`）として受ける。本体の意味の導出
（`Surface.Program.reflectDefsWith_bodyMeaning_of_cases` の前提）では、`Qr` を読む位置の同じ成分の呼出しの対応
（`LogicDefs.CallCovered`）とし、`hres` を順位の小さい適用の帰納法の仮定から与える。ここでは、そのための次を置く。

- `LogicDefs.resultHoldsAt_of_callCovered`: 本体の関数の行の前提と帰納法の仮定の下で、呼ばれる側の成分が本体の成分より前か
  同じなら、`CallCovered` を満たす呼出しで呼ばれる側の結果の篩の行が成り立つ。同じ成分では停止の義務の意味
  （`LogicDefs.ObligationsDecrease`）で順位が下がり、前の成分では成分の番号で下がる（`LogicDefs.resultStep_of_obligations`
  と同じ道）。
- 成分の順（`Surface.Program.reflectComponent_le_of_edge`）: 呼出しの辺の先の成分の番号は、呼ぶ側の番号以下である。
  別の成分なら、届く関数の代表の数（成分の順の鍵の一つ目）が厳密に小さく、成分の代表の列は鍵の順に整列しているので、
  番号が小さい。
- 本体の呼出しの辺（`Surface.Program.mem_reflectEdges_of_body`）: 本体の式に現れる `@reflect` の関数は、本体の関数の辺に
  ある（辺を集める data の辿りの成否に依らない）。
- 表の成分の順（`Surface.Program.reflectDefsWith_component_le_of_body`）: 表の行の関数の本体に現れる `@reflect` の関数の
  行の成分は、本体の関数の行の成分以下である。
-/

namespace Benitoite.Release.Refinement

/-- 本体の関数の行の前提と、順位の小さい適用の停止と結果の篩（帰納法の仮定）の下で、呼ばれる側の成分が本体の成分より前か
同じなら、読む位置の同じ成分の呼出しの対応を満たす呼出しで、sort の合う任意の型引数の列について、呼ばれる側の結果の篩の
行が成り立つ。 -/
theorem LogicDefs.resultHoldsAt_of_callCovered {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk) {fB : FunName} {dB : LogicDef} {ts : List Ty}
    {os : List (Option Observation)} (hdB : L.lookup fB = some dB) (hl : ts.length = dB.tparams)
    (hw : ∀ t ∈ ts, t.WF 0 0 0) (ho : ∀ t ∈ ts, t.Ordinary)
    (hargs : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (dB.params.map (·.subst ts [])) os)
    (hrefs : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts ts) os) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {f : FunName} {df : LogicDef} (hdf : L.lookup f = some df) (hle : df.component ≤ dB.component) :
    ∀ (s : SymbolSig) (args' : List (Option Term)),
      L.CallCovered dB (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) f s args' →
      ∀ ts'' : List Ty, Ty.typeArgSorts ts'' = s.resolvedTypeArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) →
      L.ResultHoldsAt cons L.standardModel f ts''
        (symArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) s.arguments
          args') := by
  intro s args' hcov ts'' hts
  have hev' := hev fB dB hdB _ _ hrefs
  have hearlier : ∀ g dg ts' os', L.lookup g = some dg → dg.component < dB.component →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os' :=
    fun g dg ts' os' hg hlt => IH g ts' os' (LogicDefs.fuelRank_lt_of_component hdB hg hlt)
  have hrank : RankLt (L.fuelRank f (Ty.typeArgSorts ts'')
      (symArgs (L.standardModel.withTypeArgs (Ty.typeArgSorts ts)) (ObservationEnvModel.ofArgs os) s.arguments args'))
      (L.fuelRank fB (Ty.typeArgSorts ts) os) := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact LogicDefs.fuelRank_lt_of_component hdB hdf hlt
    · obtain ⟨ob, hob, hcal, harg, hsig, hpath⟩ := hcov df hdf heq
      have hdf' : L.lookup ob.callee = some df := by rw [hcal]; exact hdf
      have hdecr := hdec fB dB ts os hdB hl hw ho hargs hev' hearlier ob hob df s hdf' hsig hpath
      rw [harg] at hdecr
      rw [hts]
      exact LogicDefs.fuelRank_lt_of_decreases hdB hdf heq hdecr
  exact (IH f ts'' _ hrank).2

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

/-- `eraseDups` の結果は同じ値を二度持たない。 -/
theorem nodup_eraseDups_of_lawful {α : Type} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups_of_lawful _⟩
      simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length
decreasing_by
  all_goals
    have := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]
    omega

section ComponentOrder

variable {p : Program} {U : ReflectUniverse}

/-- 呼出しの辺の先で名前の列にある関数には届く。 -/
theorem Program.reflectReachable_of_edge {f g : FunName} (he : g ∈ p.reflectEdges U f) (hg : g ∈ p.reflectNames) :
    g ∈ p.reflectReachable U f := by
  have hcl := reflectReach_closed p.reflectNames (p.reflectEdges U) (p.reflectNames.length + 1) []
    (p.reflectEdges U f)
    (by have := List.length_filter_le (fun d => !([] : List FunName).contains d) p.reflectNames; omega)
    (by intro x hx; simp at hx)
  exact hcl.2.2 g he hg

/-- 届く関数は名前の列にある。 -/
theorem Program.reflectReachable_names {f g : FunName} (h : g ∈ p.reflectReachable U f) : g ∈ p.reflectNames :=
  reflectReach_subset p.reflectNames (p.reflectEdges U) p.reflectNames (fun _ _ _ _ hy => hy) _ []
    (p.reflectEdges U f) (by intro x hx; simp at hx) (fun _ _ hy => hy) g h

/-- 同じ成分の関数は、同じ関数に届く。 -/
theorem Program.reflectReachable_of_same {f g h : FunName} (hs : p.reflectSameComponent U f g = true)
    (hh : h ∈ p.reflectReachable U g) : h ∈ p.reflectReachable U f := by
  rw [Program.reflectSameComponent_iff] at hs
  rcases hs with rfl | ⟨a, -⟩
  · exact hh
  · exact Program.reflectReachable_trans a hh

/-- 同じ成分の関数の代表は等しい。 -/
theorem Program.reflectRepresentative_eq_of_same {f g : FunName} (hf : f ∈ p.reflectNames)
    (hs : p.reflectSameComponent U f g = true) :
    p.reflectRepresentative U f = p.reflectRepresentative U g := by
  have hpred : p.reflectSameComponent U f = p.reflectSameComponent U g := by
    funext x
    cases hx : p.reflectSameComponent U g x with
    | true => exact Program.reflectSameComponent_trans hs hx
    | false =>
      cases hy : p.reflectSameComponent U f x with
      | false => rfl
      | true =>
        have := Program.reflectSameComponent_trans (Program.reflectSameComponent_symm hs) hy
        rw [hx] at this
        cases this
  unfold Program.reflectRepresentative
  rw [hpred]
  cases hfd : p.reflectNames.find? (p.reflectSameComponent U g) with
  | some r => rfl
  | none =>
    have := List.find?_eq_none.mp hfd f hf
    simp [Program.reflectSameComponent_symm hs] at this

/-- 名前の列の関数の代表は名前の列にある。 -/
theorem Program.reflectRepresentative_mem {f : FunName} (hf : f ∈ p.reflectNames) :
    p.reflectRepresentative U f ∈ p.reflectNames := by
  unfold Program.reflectRepresentative
  cases hfd : p.reflectNames.find? (p.reflectSameComponent U f) with
  | some r => exact List.mem_of_find?_eq_some hfd
  | none => exact hf

/-- 代表の代表は代表である。 -/
theorem Program.reflectRepresentative_idem {f : FunName} (hf : f ∈ p.reflectNames) :
    p.reflectRepresentative U (p.reflectRepresentative U f) = p.reflectRepresentative U f :=
  Program.reflectRepresentative_eq_of_same (Program.reflectRepresentative_mem hf)
    (Program.reflectSameComponent_symm (Program.reflectSameComponent_representative p U f))

/-- 成分の順の鍵の一つ目が数える、代表の届く関数の代表の列（代表そのものを除く）。 -/
def Program.reflectKeySet (p : Program) (U : ReflectUniverse) (r : FunName) : List FunName :=
  ((p.reflectReachable U r).map (p.reflectRepresentative U)).eraseDups.filter (· != r)

theorem Program.reflectComponentKey_fst (f : FunName) :
    (p.reflectComponentKey U f).1 = (p.reflectKeySet U (p.reflectRepresentative U f)).length := rfl

/-- 呼出しの辺の先が別の成分なら、成分の順の鍵の一つ目は厳密に小さい。 -/
theorem Program.reflectComponentKey_lt_of_edge {f g : FunName} (hf : f ∈ p.reflectNames) (hg : g ∈ p.reflectNames)
    (he : g ∈ p.reflectEdges U f) (hns : p.reflectSameComponent U f g = false) :
    (p.reflectComponentKey U g).1 < (p.reflectComponentKey U f).1 := by
  have hsf := Program.reflectSameComponent_representative p U f
  have hsg := Program.reflectSameComponent_representative p U g
  have hgR := Program.reflectReachable_of_edge he hg
  have hfg : f ∉ p.reflectReachable U g := by
    intro h
    have : p.reflectSameComponent U f g = true := Program.reflectSameComponent_iff.mpr (Or.inr ⟨hgR, h⟩)
    rw [hns] at this
    cases this
  have hsame_f : ∀ y, p.reflectSameComponent U y f = true → y ∈ p.reflectReachable U g → False := by
    intro y hy hyg
    rcases Program.reflectSameComponent_iff.mp hy with rfl | ⟨hfy, -⟩
    · exact hfg hyg
    · exact hfg (Program.reflectReachable_trans hyg hfy)
  have hne : p.reflectRepresentative U g ≠ p.reflectRepresentative U f := by
    intro h
    have hgf : p.reflectSameComponent U g f = true := by
      have h1 := hsg
      rw [h] at h1
      exact Program.reflectSameComponent_trans h1 (Program.reflectSameComponent_symm hsf)
    rcases Program.reflectSameComponent_iff.mp hgf with heq | ⟨hfg', -⟩
    · subst heq
      simp [Program.reflectSameComponent] at hns
    · exact hfg hfg'
  have hsub : ∀ z ∈ p.reflectKeySet U (p.reflectRepresentative U g),
      z ∈ (p.reflectKeySet U (p.reflectRepresentative U f)).erase (p.reflectRepresentative U g) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hz1)
    have hyg : y ∈ p.reflectReachable U g := Program.reflectReachable_of_same hsg hy
    have hyf : y ∈ p.reflectReachable U (p.reflectRepresentative U f) :=
      Program.reflectReachable_of_same (Program.reflectSameComponent_symm hsf) (Program.reflectReachable_trans hgR hyg)
    have hyne : p.reflectRepresentative U y ≠ p.reflectRepresentative U f := by
      intro h
      have hsy := Program.reflectSameComponent_representative p U y
      rw [h] at hsy
      exact hsame_f y (Program.reflectSameComponent_trans hsy (Program.reflectSameComponent_symm hsf)) hyg
    refine List.mem_erase_of_ne (by simpa using hz2) |>.mpr ?_
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨y, hyf, rfl⟩), by simpa using hyne⟩
  have hmem : p.reflectRepresentative U g ∈ p.reflectKeySet U (p.reflectRepresentative U f) := by
    refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g, ?_, rfl⟩), by simpa using hne⟩
    exact Program.reflectReachable_of_same (Program.reflectSameComponent_symm hsf) hgR
  have hnd : (p.reflectKeySet U (p.reflectRepresentative U g)).Nodup :=
    (nodup_eraseDups_of_lawful _).filter _
  have hle := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_erase_of_mem hmem] at hle
  have hpos := List.length_pos_of_mem hmem
  rw [Program.reflectComponentKey_fst, Program.reflectComponentKey_fst]
  omega

/-- 成分の代表の列は、成分の順の鍵の辞書式の順に整列している。 -/
theorem Program.reflectComponents_pairwise :
    (p.reflectComponents U).Pairwise fun a b =>
      ((p.reflectComponentKey U a).1 < (p.reflectComponentKey U b).1 ||
        ((p.reflectComponentKey U a).1 == (p.reflectComponentKey U b).1 &&
          (p.reflectComponentKey U a).2 <= (p.reflectComponentKey U b).2)) = true := by
  unfold Program.reflectComponents
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

/-- 名前の列の関数の代表は、成分の代表の列にある。 -/
theorem Program.reflectRepresentative_mem_components {f : FunName} (hf : f ∈ p.reflectNames) :
    p.reflectRepresentative U f ∈ p.reflectComponents U := by
  unfold Program.reflectComponents
  rw [List.mem_mergeSort]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- 呼出しの辺の先が別の成分なら、成分の番号は厳密に小さい。 -/
theorem Program.reflectComponent_lt_of_edge {f g : FunName} (hf : f ∈ p.reflectNames) (hg : g ∈ p.reflectNames)
    (he : g ∈ p.reflectEdges U f) (hns : p.reflectSameComponent U f g = false) :
    p.reflectComponent U g < p.reflectComponent U f := by
  have hkey := Program.reflectComponentKey_lt_of_edge hf hg he hns
  have hmf := Program.reflectRepresentative_mem_components (U := U) hf
  have hmg := Program.reflectRepresentative_mem_components (U := U) hg
  have hif := List.idxOf_lt_length_of_mem hmf
  have hig := List.idxOf_lt_length_of_mem hmg
  unfold Program.reflectComponent
  apply Nat.lt_of_not_le
  intro hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hp := List.pairwise_iff_getElem.mp (Program.reflectComponents_pairwise (p := p) (U := U)) _ _ hif hig hlt
    rw [List.getElem_idxOf, List.getElem_idxOf] at hp
    have e1 : p.reflectComponentKey U (p.reflectRepresentative U f) = p.reflectComponentKey U f := by
      unfold Program.reflectComponentKey
      simp only [Program.reflectRepresentative_idem hf]
    have e2 : p.reflectComponentKey U (p.reflectRepresentative U g) = p.reflectComponentKey U g := by
      unfold Program.reflectComponentKey
      simp only [Program.reflectRepresentative_idem hg]
    rw [e1, e2] at hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    omega
  · have h1 := List.getElem_idxOf hif
    have h2 := List.getElem_idxOf hig
    simp only [heq] at h1
    have hrep : p.reflectRepresentative U g = p.reflectRepresentative U f := h2.symm.trans h1
    have hgf : p.reflectSameComponent U g f = true := by
      have h3 := Program.reflectSameComponent_representative p U g
      rw [hrep] at h3
      exact Program.reflectSameComponent_trans h3
        (Program.reflectSameComponent_symm (Program.reflectSameComponent_representative p U f))
    rw [Program.reflectSameComponent_symm hgf] at hns
    cases hns

/-- 呼出しの辺の先の成分の番号は、呼ぶ側の番号以下である。 -/
theorem Program.reflectComponent_le_of_edge {f g : FunName} (hf : f ∈ p.reflectNames) (hg : g ∈ p.reflectNames)
    (he : g ∈ p.reflectEdges U f) : p.reflectComponent U g ≤ p.reflectComponent U f := by
  cases hs : p.reflectSameComponent U f g with
  | false => exact Nat.le_of_lt (Program.reflectComponent_lt_of_edge hf hg he hs)
  | true =>
    unfold Program.reflectComponent
    rw [Program.reflectRepresentative_eq_of_same hf hs]
    exact Nat.le_refl _

/-- 本体の式に現れる `@reflect` の関数は、本体の関数の辺にある（辺を集める data の辿りの成否に依らない）。 -/
theorem Program.mem_reflectEdges_of_body {fB f : FunName} {dd : Def} (hd : p.defs fB = some dd)
    (hf : f ∈ dd.body.reflectUses.funs) (hrf : p.isReflectFun f = true) : f ∈ p.reflectEdges U fB := by
  simp only [Program.reflectEdges, hd, Program.reflectCalls, Program.reflectTys]
  refine List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_, hrf⟩)
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  show f ∈ dd.body.reflectUses.funs ++ _
  exact List.mem_append_left _ hf

/-- 表の成分の順: 表の行の関数の本体に現れる `@reflect` の関数の行の成分は、本体の関数の行の成分以下である。 -/
theorem Program.reflectDefsWith_component_le_of_body {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {fB f : FunName} {dB df : LogicDef} {dd : Def}
    (hdB : (p.reflectDefsWith formation guideOf U R choice).lookup fB = some dB)
    (hdf : (p.reflectDefsWith formation guideOf U R choice).lookup f = some df) (hd : p.defs fB = some dd)
    (huse : f ∈ dd.body.reflectUses.funs) : df.component ≤ dB.component := by
  obtain ⟨hcB, hrB⟩ := Program.reflectDefsWith_lookup_component hdB
  obtain ⟨hcf, hrf⟩ := Program.reflectDefsWith_lookup_component hdf
  have hiB := (Program.reflectDefRow?_component hrB).2
  have hif := (Program.reflectDefRow?_component hrf).2
  have hnB : fB ∈ p.reflectNames := by
    unfold Program.isReflectFun at hiB
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hiB
    exact hiB.1
  have hnf : f ∈ p.reflectNames := by
    unfold Program.isReflectFun at hif
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hif
    exact hif.1
  rw [hcB, hcf]
  exact Program.reflectComponent_le_of_edge hnB hnf (Program.mem_reflectEdges_of_body hd huse hif)

end ComponentOrder

end Benitoite.Release.Refinement.Surface
