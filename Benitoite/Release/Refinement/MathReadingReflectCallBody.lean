import Benitoite.Release.Refinement.MathReadingReflectCallDirect
import Benitoite.Release.Refinement.MathReadingCallObligations

/-!
# 呼出しの腕の、呼ばれる側の結果の篩の前提を本体の側で与える

`@reflect` の関数の呼出しの腕（`Surface.Expr.MathMeaningAtIn.callReflect`）は、呼ばれる側の結果の篩の行を、写しの場合の列が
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
- 本体の入口: 表の行の仮引数の型の意味（`MathArgs`）を満たす観測の列の読みは、宣言の仮引数の型を順に足した文脈の、型引数を
  代入した意味を満たす（`ObservationEnvModel.MathCtxSubst.ofArgs_foldl`・`ObservationEnvModel.MathCtxSubst.ofArgs_eraseRanges`）。
  宣言の依存列での本体の検査は、その文脈での本体の検査である（`Surface.CheckDeclarations.checkBodyTel_signatureTel`）。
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

/-- 場合の列の意味は、呼出しの条件について単調である（本体の意味の導出で、呼ばれる側の前提と同じ成分の呼出しの対応の
連言から、呼ばれる側の前提へ戻すのに使う）。 -/
theorem ReflectCasesMeaning.mono_calls {ι : SymbolModel} {η : ObservationEnvModel} {Q Q' : CallCond}
    {M : Option Observation → Prop} {cs : List ReflectSlotCase} (h : ReflectCasesMeaning ι η Q M cs)
    (hQ : ∀ g s args, Q g s args → Q' g s args) : ReflectCasesMeaning ι η Q' M cs := by
  have hq : ∀ g s args, Q g s args → Q g s args → Q' g s args := fun g s args h _ => hQ g s args h
  refine ⟨fun c hc => ⟨Pred.CallsAll.mono₂ hq _ (h.1 c hc).1 (h.1 c hc).1, fun hg t ht => ?_⟩, h.2.1, h.2.2⟩
  have ht' := (h.1 c hc).2 hg t ht
  exact Term.CallsAll.mono₂ hq t ht' ht'

set_option maxHeartbeats 4000000 in
/-- 本体の写しの中の `@reflect` の関数の直接の呼出し（`Expr.MathMeaningAtIn.callReflect_ofAgree` を本体の意味の導出の形に
したもの）: 写しの義務の条件を、義務が本体の関数の行の停止の義務の列にあることとし、呼出しの条件を、呼ばれる側の前提と
読む位置の同じ成分の呼出しの対応（`LogicDefs.CallCovered`）の連言とする。呼出しの腕の `hcov` は義務の条件と経路の条件から
（`Expr.reflectCases?_callCovered_of_obligationsIn`）、`hres` は本体の関数の行の前提と帰納法の仮定から
（`LogicDefs.resultHoldsAt_of_callCovered`）出す。呼ばれる側の成分が本体の成分以下であることは、呼ばれる側の関数が本体の
`reflectUses` にあること（`huse`。構文の包含で、写しの場合の列に残るかに依らない）から出す。 -/
theorem Expr.MathMeaningAtIn.callReflect_inBody {cons : ConName → Option ConDecl}
    {formation formation' : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {prog : Program}
    {U : ReflectUniverse} {Rd : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    {η : ObservationEnvModel} (hη0 : η = ObservationEnvModel.ofArgs osB)
    {ts : List Ty} {E : ReflectTermEnv} (hE : E.sigOf = prog.reflectCallSig)
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (huse : f ∈ dd.body.reflectUses.funs)
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (hL : E.MathLocals ι η ηΓ Γ)
    (hQL : E.LocalsCallsAll ι η (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    (hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
        e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply) (hdp : d.params = fd.params.map Ty.eraseRanges)
    (hdret : d.ret = fd.ret.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range fd.params.length).zip fd.params).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv fd.params.length x.1)))))
    (htp : d.tparams = fd.tparams.length)
    (hnaP : ∀ p ∈ fd.params, p.NoTopApp)
    (hC : ∀ p ∈ C, p.kind = .value)
    (hτW : (∀ a ∈ ts', a.NoTapp) → ∀ (args : List ErasedTy) (res : ErasedTy),
      Ty.typeArgSorts (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) =
        (reflectInstSig (ts'.map Ty.erase) args res).resolvedTypeArgs ι)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ fd.params.length)
    (hdecl : ∀ (us : List (Option Observation)) w, MathMeaning cons ι (ηΓ.bindArgs us)
        (d.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs us)
        (fd.ret.subst (((ts'.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  subst hLt
  have hLc : E.LocalsCallsAll ι η ((prog.reflectDefsWith formation guideOf U Rd choice).CallCovered dB ι η) path :=
    fun hpp x hx t ht => Term.CallsAll.mono₂ (fun _ _ _ h _ => h.2) t (hQL hpp x hx t ht) (hQL hpp x hx t ht)
  refine Expr.MathMeaningAtIn.callReflect_ofAgree hr hD hcons hread hpar hagree hctx hfd hT has hasw hesp hxs hnl hw hn
    hrw hps hη hΦ hL hQL hp hcq hsound hes hlv ih hsig hwf hd hap hdp hdret hdr htp hnaP hC hτW hf (fun _ _ h1 h2 => ⟨h1, h2⟩)
    hretw (fun g₀ o₀ ho₀ hobs => Expr.reflectCases?_callCovered_of_obligationsIn hdB hE hLc ho₀ hobs hp) ?_ hdecl
  subst hι hη0
  exact LogicDefs.resultHoldsAt_of_callCovered hdec hev hdB hlB hwB hoB hargsB hrefsB IH hd
    (Program.reflectDefsWith_component_le_of_body hdB hd hdd huse)

/-- 表の行のある `@reflect` の関数の型付けの宣言の仮引数の型は、最上位が型の適用でない。表に入れる条件の署名の条件
（`FunDecl.reflectSignatureOk`）が全ての仮引数の型の `reflectSlot` が `unobserved` でないことを求め、写しの環境の署名と
型付けの宣言の仮引数の型は同じである（`ReflectDeclsAgree`）。 -/
theorem Program.reflectDefsWith_params_noTopApp {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {q : Check.Input} {B : ReflectBodyEnv} {E : ReflectTermEnv}
    (hagree : ReflectDeclsAgree q B E) (hE : E.sigOf = p.reflectCallSig) {f : FunName} {sig : ReflectCallSig}
    (hsig : E.sigOf f = some sig) {r : LogicDef} (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r)
    {fd : FunDecl} (hfd : q.D.funs f = some fd) : ∀ a ∈ fd.params, a.NoTopApp := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  obtain ⟨d, hd, -, -, hcs⟩ := Program.reflectDefRow?_sig hrow
  obtain ⟨hsok, -, -⟩ := Program.reflectAdmitted_def_ok hadm hd
  obtain ⟨fd', hfd', -, hpp, -⟩ := hagree.sigs f sig hsig
  rw [hfd] at hfd'
  cases hfd'
  rw [hE, hcs] at hsig
  cases hsig
  intro a ha
  rw [hpp] at ha
  unfold FunDecl.reflectSignatureOk at hsok
  simp only [Bool.and_eq_true] at hsok
  have h := List.all_eq_true.mp hsok.1.2 a ha
  exact Ty.noTopApp_of_reflectSlot a (by simpa [bne_iff_ne] using h)

/-- 表の行のある関数の宣言の型パラメータは、全て値の kind である（表に入れる条件の署名の条件
`FunDecl.reflectSignatureOk` から）。本体はこの型パラメータの文脈で検査する。 -/
theorem Program.reflectDefsWith_tparams_value {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {prog : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (hl : (prog.reflectDefsWith formation guideOf U R choice).lookup f = some r) {dd : Def}
    (hd : prog.defs f = some dd) : ∀ x ∈ dd.tparams, x.kind = .value := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : prog.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  obtain ⟨hsok, -, -⟩ := Program.reflectAdmitted_def_ok hadm hd
  exact Surface.FunDecl.reflectSignatureOk_tparams_value hsok

/-- 本体の中の呼出しの腕（宣言の対応から行の前提を出す形）: 呼ばれる側の行の仮引数の型・結果の型・引数の篩・型パラメータの
数を、写しの環境の署名と型付けの宣言の対応（`ReflectDeclsAgree`）と表の行の作り方（`Program.reflectDefsWith_declAgree`）
から出す。表の行の型は宣言の型の範囲の変数を消した型であり、その数学の意味はもとの型の意味と同じである
（`MathMeaning.subst_eraseRanges_iff`）。宣言の結果の型と表の行の結果の型の意味の対応（`hdecl`）と、行の結果の型の整形式
（`Ty.wf_eraseRanges`）もここから出す。写しの署名の型引数の sort（`hτW`）は、文脈の型引数が本体の型引数であり、書いた
型引数が型変数の適用を持たないとき、`reflectInstSig_resolvedTypeArgs_subst` から出す。仮引数の型の最上位（`hnaP`）は
`Program.reflectDefsWith_params_noTopApp` から出す。書いた型引数の数が宣言の型パラメータの数と同じことと、書いた型引数が
型変数の適用を持たないことは、呼出しの検査の成功から腕の中で出す（`Check.checkExprAt_callDirect_typeArgs`。後者は呼ぶ側の
型文脈の型パラメータが全て値の kind であることを使う）。呼ぶ側の型文脈は本体の関数の型パラメータ（`hCd`）で、それが全て
値の kind であることは表の行から出す（`Program.reflectDefsWith_tparams_value`）。 -/
theorem Expr.MathMeaningAtIn.callReflect_inBody_ofDecl {cons : ConName → Option ConDecl}
    {formation formation' : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {prog : Program}
    {U : ReflectUniverse} {Rd : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    {η : ObservationEnvModel} (hη0 : η = ObservationEnvModel.ofArgs osB)
    {ts : List Ty} {E : ReflectTermEnv} (hE : E.sigOf = prog.reflectCallSig)
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (huse : f ∈ dd.body.reflectUses.funs)
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hT : (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms))
    (has : Ty.SupportList (· ∈ q.formation.atoms) ts') (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hxs : CheckArguments.RangeSupport q.formation.atoms xs)
    (hnl : fd.params.length ≤ fd.names.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length nt 0) (hn : nt ≤ fd.tparams.length)
    (hrw : (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs))
    (hps : ∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (hL : E.MathLocals ι η ηΓ Γ)
    (hQL : E.LocalsCallsAll ι η (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons) (hsound : q.formation.Sound q.D.core)
    (hes : Check.ExprsSupport q args)
    (hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
        e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply)
    (hts : ts = tsB) (hCd : C = dd.tparams)
    (hf : fd.ret.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : fd.ret.WF nr nt₂ fd.params.length) :
    Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  subst hLt
  obtain ⟨fd', hfd', htp, hpp, hrr, harg⟩ := Program.reflectDefsWith_declAgree hagree.decls hE hsig hd
  rw [hfd] at hfd'
  cases hfd'
  exact Expr.MathMeaningAtIn.callReflect_inBody rfl hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hE huse
    hr hD hcons hread hpar hagree hctx hfd hT has hasw hesp hxs hnl hw hn hrw hps hη hΦ hL hQL hp hcq hsound hes hlv ih hsig hwf
    hd hap hpp hrr harg htp (Program.reflectDefsWith_params_noTopApp hagree.decls hE hsig hd hfd)
    (by rw [hCd]; exact Program.reflectDefsWith_tparams_value hdB hdd) (fun hτN _ _ => by
      rw [Ty.typeArgSorts_closeValues, Ty.typeArgSorts_eraseRanges, hι, hts, reflectInstSig_resolvedTypeArgs_subst _ _ _ _ _ hτN]) hf (nr := 0)
    (by rw [hrr]; exact Ty.wf_eraseRanges _ hretw)
    (fun _ _ h => by rw [hrr] at h; exact (MathMeaning.subst_eraseRanges_iff hread _ _ _).mp h)

end Benitoite.Release.Refinement.Surface

/-! ## 本体の入口 -/
namespace Benitoite.Release.Refinement

/-- 引数の列の読み（`ObservationEnvModel.ofArgs`）に観測を一つ後ろに足すと、その観測を 0 番に置いた環境になる。 -/
theorem ObservationEnvModel.ofArgs_concat (os : List (Option Observation)) (o : Option Observation) :
    ObservationEnvModel.ofArgs (os ++ [o]) = (ObservationEnvModel.ofArgs os).withSelf o := by
  funext i
  cases i with
  | zero => simp [ObservationEnvModel.ofArgs, ObservationEnvModel.withSelf]
  | succ i => simp [ObservationEnvModel.ofArgs, ObservationEnvModel.withSelf]

/-- 仮引数を前から足す帰納法の形: 前の観測の列 `pre` の読みが文脈 `Γ` の意味を満たし、残りの仮引数の型の各々が、前の観測の列と
残りの観測の列のその手前までの読みの下で意味を満たせば、全ての観測の列の読みは、残りの仮引数の型を足した文脈の意味を
満たす。 -/
theorem ObservationEnvModel.MathCtxSubst.ofArgs_foldl_aux {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} : (ps : List Ty) → (pre : List (Option Observation)) → (Γ : Ctx) → (os : List (Option Observation)) →
      ObservationEnvModel.MathCtxSubst cons ι ts (ObservationEnvModel.ofArgs pre) Γ → ps.length = os.length →
      (∀ i a o, (ps.map (·.subst ts []))[i]? = some a → os[i]? = some o →
        MathMeaning cons ι (ObservationEnvModel.ofArgs (pre ++ os.take i)) a o) →
      ObservationEnvModel.MathCtxSubst cons ι ts (ObservationEnvModel.ofArgs (pre ++ os)) (ps.foldl Ctx.extend Γ)
  | [], pre, Γ, [], hΓ, _, _ => by simpa using hΓ
  | [], _, _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, _, [], _, h, _ => by simp at h
  | a :: ps, pre, Γ, o :: os, hΓ, hl, h => by
    have h0 := h 0 (a.subst ts []) o (by simp) (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    have hΓ' := hΓ.extend h0
    rw [← ObservationEnvModel.ofArgs_concat] at hΓ'
    have := ObservationEnvModel.MathCtxSubst.ofArgs_foldl_aux ps (pre ++ [o]) (Γ.extend a) os hΓ'
      (by simpa using hl) (fun i b o' hb ho => by
        have hm := h (i + 1) b o' (by simpa using hb) (by simpa using ho)
        simpa [List.take_succ_cons, List.append_assoc] using hm)
    simpa [List.foldl_cons, List.append_assoc] using this

/-- 仮引数の型の列の意味（`MathArgs`。各引数を前の引数の読みの下で読む）を満たす観測の列の読みは、仮引数の型を順に
足した文脈の、型引数を代入した意味を満たす。 -/
theorem ObservationEnvModel.MathCtxSubst.ofArgs_foldl {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {ps : List Ty} {os : List (Option Observation)}
    (h : MathArgs cons ι (ps.map (·.subst ts [])) os) :
    ObservationEnvModel.MathCtxSubst cons ι ts (ObservationEnvModel.ofArgs os) (ps.foldl Ctx.extend []) := by
  have := ObservationEnvModel.MathCtxSubst.ofArgs_foldl_aux ps [] [] os ⟨hts, fun i a h => by simp at h⟩
    (by simpa using h.1) (fun i a o ha ho => by simpa using h.2 i a o ha ho)
  simpa using this

/-- 本体の入口: 表の行の仮引数の型（宣言の仮引数の型の範囲の変数を消した型）の意味を満たす観測の列の読みは、宣言の仮引数の
型を順に足した文脈（本体を検査する文脈）の、型引数を代入した意味を満たす。 -/
theorem ObservationEnvModel.MathCtxSubst.ofArgs_eraseRanges {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hread : ConsFieldsReadable cons) {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {ps : List Ty}
    {os : List (Option Observation)} (h : MathArgs cons ι ((ps.map Ty.eraseRanges).map (·.subst ts [])) os) :
    ObservationEnvModel.MathCtxSubst cons ι ts (ObservationEnvModel.ofArgs os) (ps.foldl Ctx.extend []) :=
  ObservationEnvModel.MathCtxSubst.ofArgs_foldl hts ((MathArgs.eraseRanges_iff hread _ _ _).mp h)

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface.CheckDeclarations

/-- 宣言の依存列（`signatureTel`）での本体の検査は、仮引数の型を順に足した文脈での本体の検査である（事実の列が空の場合）。 -/
theorem checkBodyTel_signatureTel {check : BlockChecker} {q : Check.Input} {rows : List Bool} {C : TypeCtx}
    {path : List Nat} {body : Block} {r : Ty} {e : Eff} :
    ∀ (ns : List String) (ps : List Ty) (Γ : Ctx), ps.length ≤ ns.length →
      checkBodyTel check q rows C Γ [] path (signatureTel ns ps r e) body =
        check q rows C (ps.foldl Ctx.extend Γ) [] path body r e
  | ns, [], Γ, _ => by cases ns <;> rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: ns, p :: ps, Γ, h => by
    simp only [signatureTel, checkBodyTel, List.map_nil, List.foldl_cons]
    exact checkBodyTel_signatureTel ns ps (Γ.extend p) (by simpa using h)

end Benitoite.Release.Refinement.Surface.CheckDeclarations
