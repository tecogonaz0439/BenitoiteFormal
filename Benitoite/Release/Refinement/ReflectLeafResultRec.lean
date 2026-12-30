import Benitoite.Release.Refinement.ReflectLeafResultSound
import Benitoite.Release.Refinement.DataSizeLeaf

/-!
# 再帰の結果の篩の葉の健全性

葉 `appResultRec` は、本体の検査の範囲の今の成分の関数の呼出しで、前件に measure の減少（`0 ≤ μ'` と `μ' < m`）を
足す。検査の範囲と導出の範囲を結ぶ条件は、今の成分の関数が全て導出の範囲で使えるか、導出の範囲の measure の項が
`m` の像であるかを与える。前者では `appResult` と同じく範囲の使える関数の成り立ちを使い、後者では範囲の成り立ちの
二つ目の成分を、measure の値の範囲で使う。

- 引数の意味の列から、引数の環境は具体化した引数の表に合う（`ReflectLeaf.wellSorted_ofArgs`）。measure の項は整数の
  sort を持つので値は整数である。
- measure の項の値は、呼ばれる側の行の measure の値（`LogicDef.measureAt`）に等しい（`ReflectLeaf.measureAt_of_term`）。
  `metric` は行の具体化の読み替えと型変数の割当の一致、`listLength`・`dataSize` は位置の引数の観測の sort から読む。
- 前件の `μ' < m` が真なので `m` の値は整数で、`m` の像の値に等しい。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-! ## 引数の観測 -/

/-- 引数の意味の列の位置の観測は、具体化した位置が読める sort を持つ。 -/
theorem arg_observed {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts_out : List Ty} {ts : List ErasedTy}
    {d : LogicDef} {os : List (Option Observation)}
    (hargs : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts_out))
      (d.params.map (·.subst (ReflectLeaf.witnesses ts_out ts) [])) os)
    (hbE : ∀ a ∈ d.params, a.erase.tvarsBelow? ts.length = true) {i : Nat} {p : Ty} {s : «Sort»}
    (hp : d.params[i]? = some p)
    (hs : (p.reflectSlot.substTypeAt 0 ts).resolve (ι.withTypeArgs (Ty.typeArgSorts ts_out)) = some s) :
    ∃ ob, (os[i]?).join = some ob ∧ ob.sort = s := by
  have hl : os.length = d.params.length := by have := hargs.1; simpa using this.symm
  have hi : i < os.length := hl ▸ (List.getElem?_eq_some_iff.mp hp).1
  have hm := hargs.2 i _ os[i] (by rw [List.getElem?_map, hp]; rfl) (List.getElem?_eq_getElem hi)
  rw [MathMeaning.subst_iff_rawBind] at hm
  obtain ⟨ob, hob, hs'⟩ := hm.observed
    (slot_sort ι p (fun k hk => reflectSlot_tvar_lt (hbE p (List.mem_of_getElem? hp)) hk) hs)
  exact ⟨ob, by rw [List.getElem?_eq_getElem hi, Option.join_some, hob], hs'⟩

/-- 引数の環境の番号 `n - 1 - i` は、位置 `i` の引数の観測である。 -/
theorem ofArgs_rev {os : List (Option Observation)} {i : Nat} (hi : i < os.length) :
    ObservationEnvModel.ofArgs os (os.length - 1 - i) = (os[i]?).join := by
  simp only [ObservationEnvModel.ofArgs]
  rw [List.getElem?_reverse (by omega)]
  congr 2
  omega

/-- 引数の意味の列の引数の環境は、具体化した引数の表に合う。 -/
theorem wellSorted_ofArgs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts_out : List Ty}
    {ts : List ErasedTy} {d : LogicDef} {os : List (Option Observation)}
    (hargs : MathArgs cons (ι.withTypeArgs (Ty.typeArgSorts ts_out))
      (d.params.map (·.subst (ReflectLeaf.witnesses ts_out ts) [])) os)
    (hbE : ∀ a ∈ d.params, a.erase.tvarsBelow? ts.length = true) :
    (ObservationEnvModel.ofArgs os).WellSorted (ι.withTypeArgs (Ty.typeArgSorts ts_out)) (d.instArgTable 0 ts) := by
  have hl : os.length = d.params.length := by have := hargs.1; simpa using this.symm
  intro j σ s hj hs
  simp only [LogicDef.instArgTable, LogicDef.argTable, List.map_map, List.getElem?_map] at hj
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hj
  have hjl : j < d.params.length := by simpa using (List.getElem?_eq_some_iff.mp hp).1
  rw [List.getElem?_reverse hjl] at hp
  obtain ⟨ob, hob, hs'⟩ := arg_observed hargs hbE hp hs
  refine ⟨ob, ?_, hs'⟩
  have h := ofArgs_rev (os := os) (i := d.params.length - 1 - j) (by omega)
  rw [hl, show d.params.length - 1 - (d.params.length - 1 - j) = j by omega] at h
  rw [h, hob]

/-! ## measure の値 -/

/-- 位置の引数の観測を sort `s` へそろえた値は、その sort を持つ観測そのものである。 -/
theorem observeAs_var_of_sort {ι : SymbolModel} {os : List (Option Observation)} {i : Nat} (hi : i < os.length)
    {ob : Observation} {s : «Sort»} (hob : (os[i]?).join = some ob) (hs : ob.sort = s) :
    observeAs ι (ObservationEnvModel.ofArgs os) s (.var (os.length - 1 - i)) = ob := by
  simp only [observeAs, Term.interpret, ofArgs_rev hi, hob, hs, ↓reduceIte]

/-- 葉の measure の項の値が整数 `k` なら、呼ばれる側の行の measure の値は、証人の列の割当で `k` である。 -/
theorem measureAt_of_term {cons : ConName → Option ConDecl} {ι₀ : SymbolModel} {ts_out : List Ty}
    {ts : List ErasedTy} {d : LogicDef} (hrow : d.LeafRowOk) (hlen : ts.length = d.tparams)
    {os : List (Option Observation)}
    (hargs : MathArgs cons (ι₀.withTypeArgs (Ty.typeArgSorts ts_out))
      (d.params.map (·.subst (ReflectLeaf.witnesses ts_out ts) [])) os)
    {μ : Term} (hμ : LogicDef.measureTerm? d.params.length d.params (d.instMeasure 0 ts) = some μ) {k : Int}
    (hv : μ.interpret (ι₀.withTypeArgs (Ty.typeArgSorts ts_out)) (ObservationEnvModel.ofArgs os) = some (.integer k))
    (ι' : SymbolModel) :
    d.measureAt ((ι₀.withTypeArgs (Ty.typeArgSorts ts_out)).withTypeArgs
      (Ty.typeArgSorts ((ReflectLeaf.witnesses ts_out ts).map (Ty.closeSigs ι')))) os = some k := by
  obtain ⟨hsafe, -, hbelow, -, -, -, -⟩ := hrow
  simp only [LogicDef.rowTVarsBelow?, Bool.and_eq_true, List.all_eq_true] at hbelow
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hbM⟩, hbE⟩, -⟩ := hbelow
  have hbE' : ∀ a ∈ d.params, a.erase.tvarsBelow? ts.length = true := fun a ha => hlen ▸ hbE a ha
  have hl : os.length = d.params.length := by have := hargs.1; simpa using this.symm
  cases hmk : d.measure with
  | metric e =>
    have hμe : μ = e.substTypeAt 0 ts := by
      simp only [LogicDef.instMeasure, hmk, MeasureKind.substTypeAt, LogicDef.measureTerm?, Option.some.injEq] at hμ
      exact hμ.symm
    subst hμe
    rw [hmk] at hbM
    simp only at hbM
    have hI := ((LogicDef.instRow_interpret hsafe (c := 0) (ts := ts)).1 (wellSorted_ofArgs hargs hbE')).2.2.2 e hmk
    rw [hI.2] at hv
    have hagT : ∀ j < d.tparams, ((ι₀.withTypeArgs (Ty.typeArgSorts ts_out)).substTypeAt 0 ts).tvarSort j =
        ((ι₀.withTypeArgs (Ty.typeArgSorts ts_out)).withTypeArgs
          (Ty.typeArgSorts ((ReflectLeaf.witnesses ts_out ts).map (Ty.closeSigs ι')))).tvarSort j := by
      intro j hj
      have hj' : j < ts.length := hlen ▸ hj
      show (ErasedTy.typeEnvAt 0 ts j).reflectSlot.resolve (ι₀.withTypeArgs (Ty.typeArgSorts ts_out)) =
        ((Ty.typeArgSorts ((ReflectLeaf.witnesses ts_out ts).map (Ty.closeSigs ι')))[j]?).join
      rw [Ty.typeArgSorts_closeSigs, ErasedTy.typeEnvAt_zero_of_lt hj']
      simp [Ty.typeArgSorts, ReflectLeaf.witnesses, List.getElem?_eq_getElem hj', Ty.sort?_closeValues,
        ErasedTy.sort?_closeWith ι₀]
    rw [Term.interpret_tvarsBelow (ι := (ι₀.withTypeArgs (Ty.typeArgSorts ts_out)).substTypeAt 0 ts)
      (ι' := (ι₀.withTypeArgs (Ty.typeArgSorts ts_out)).withTypeArgs
      (Ty.typeArgSorts ((ReflectLeaf.witnesses ts_out ts).map (Ty.closeSigs ι')))) rfl hagT
      (Term.sigsBelow_sound hbM)] at hv
    simp only [LogicDef.measureAt, hmk, hv]
  | listLength i =>
    simp only [LogicDef.instMeasure, hmk, MeasureKind.substTypeAt, LogicDef.measureTerm?] at hμ
    split at hμ
    · rename_i p hp
      split at hμ
      · rename_i hr
        simp only [Option.some.injEq] at hμ
        subst hμ
        have hi : i < os.length := hl ▸ (List.getElem?_eq_some_iff.mp hp).1
        obtain ⟨ob, hob, hs⟩ := arg_observed hargs hbE' hp (s := .list) (by rw [hr]; rfl)
        cases ob <;> simp [Observation.sort] at hs
        rename_i ys
        simp only [Term.interpret, ← hl, ofArgs_rev hi, hob, Option.bind_some, Observation.measure,
          Option.some.injEq] at hv
        simp only [LogicDef.measureAt, hmk, hob]
        simp_all
      · cases hμ
    · cases hμ
  | dataSize i =>
    simp only [LogicDef.instMeasure, hmk, MeasureKind.substTypeAt, LogicDef.measureTerm?] at hμ
    split at hμ
    · rename_i p hp
      have hi : i < os.length := hl ▸ (List.getElem?_eq_some_iff.mp hp).1
      split at hμ
      · rename_i hr
        simp only [Option.some.injEq] at hμ
        subst hμ
        obtain ⟨ob, hob, hs⟩ := arg_observed hargs hbE' hp (s := .data) (by rw [hr]; rfl)
        rw [← hl, DataSizeLeaf.interpret_size_some rfl, observeAs_var_of_sort hi hob hs] at hv
        cases ob <;> simp [Observation.sort] at hs
        simp only [LogicDef.measureAt, hmk, hob]
        simp_all
      · rename_i hr
        simp only [Option.some.injEq] at hμ
        subst hμ
        obtain ⟨ob, hob, hs⟩ := arg_observed hargs hbE' hp (s := .list) (by rw [hr]; rfl)
        rw [← hl, DataSizeLeaf.interpret_size_some rfl, observeAs_var_of_sort hi hob hs] at hv
        cases ob <;> simp [Observation.sort] at hs
        simp only [LogicDef.measureAt, hmk, hob]
        simp_all
      · cases hμ
    · cases hμ

/-! ## 葉の健全性 -/

/-- 葉 `appResultRec` の健全性: 本体の検査の範囲の今の成分の関数の結果の篩の葉。 -/
theorem appResultRec_sound {cons : ConName → Option ConDecl} {L : LogicDefs} (htab : L.LeafTableOk cons)
    {f : FunName} {d : LogicDef} (hd : L.lookup f = some d) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) {A₀ A : ResultScope}
    {ν : ObservationEnv} (hA : A₀.Linked ν A) {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S)
    {η : ObservationEnvModel} (hη : η.WellSorted ι S) (hscope : ScopeHoldsAt cons L ι η A)
    (hcl : ClaimsHoldAtSubst cons ι ts_out η A) {ts : List ErasedTy} {l : PreparedLeaf} {fs : List FunName}
    {m : Term} (hrec : A₀.recursion = some (fs, m)) (hf : fs.contains f = true)
    (h : resultCheck A₀ S₀ f d ts (recMeasure d ts m) l = true) :
    (predBind ν l.predicate).interpret ι η = true := by
  have hlen : ts.length = d.tparams := by
    unfold resultCheck at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  have hrow := htab.2.2.2 f d hd
  refine resultCheck_sound htab hd hout hι hA hν hη hcl (fun xs es he hesR hargs hes => ?_) h
  subst hι
  have hfm := List.contains_iff_mem.mp hf
  rcases hA.2.1 fs m hrec with hall | hArec
  · exact resultHoldsAt_withTypeArgs (hscope.1 f (hall f hfm) _ _)
  · unfold recMeasure at he
    cases hμ : LogicDef.measureTerm? d.params.length d.params (d.instMeasure 0 ts) with
    | none => simp [hμ] at he
    | some μ =>
      simp only [hμ, Option.bind_some] at he
      split at he
      · rename_i hck
        simp only [Option.some.injEq] at he
        subst he
        simp only [Bool.and_eq_true] at hck
        obtain ⟨hbt, hsi⟩ := hck
        have h0 := hes (.le (.integer 0) (termBind (argEnv xs) μ)) (by simp)
        have h1 := hes (.lt (termBind (argEnv xs) μ) m) (by simp)
        have hmr : m.readVarsIn? (SortSlot.observedAt? S₀) = true := by
          have := hesR (.lt (termBind (argEnv xs) μ) m) (by simp)
          simp only [Pred.readVarsObserved?, Pred.readVarsIn?, Bool.and_eq_true] at this
          exact this.2
        generalize hη₁ : ν.imageModel (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) η = η₁ at h0 h1 hargs
        have hbl := hrow.2.2.1
        simp only [LogicDef.rowTVarsBelow?, Bool.and_eq_true, List.all_eq_true] at hbl
        have hbE' : ∀ a ∈ d.params, a.erase.tvarsBelow? ts.length = true := fun a ha => hlen ▸ hbl.1.2 a ha
        -- measure の項の値
        have hμv : (termBind (argEnv xs) μ).interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) η₁ =
            μ.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out))
              (ObservationEnvModel.ofArgs (xs.map (fun x => x.bind (Term.interpret
                (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) η₁)))) := by
          rw [Term.interpret_bind (Term.readVarsIn_of_check _ hbt), ← ofArgs_map_interpret]
        obtain ⟨o, ho, hos⟩ := Term.interpret_sort_of_sortsAs (wellSorted_ofArgs hargs hbE') μ .integer
          ((Term.sortsAs?_iff _ _ _).mp hsi)
        cases o <;> simp [Observation.sort] at hos
        rename_i k
        rw [← hμv] at ho
        have hk0 : 0 ≤ k := by
          simp only [Pred.interpret, Pred.atomValue, decide_eq_true_eq] at h0
          rwa [DataSizeLeaf.integerAs_of_interpret ho, DataSizeLeaf.integerAs_of_interpret rfl] at h0
        simp only [Pred.interpret, Pred.atomValue, decide_eq_true_eq, DataSizeLeaf.integerAs_of_interpret ho,
          DataSizeLeaf.integerAs_eq_integerD] at h1
        cases hmv : m.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) η₁ with
        | none => rw [hmv] at h1; simp [Observation.integerD] at h1; omega
        | some om =>
          cases om
          case integer n =>
            rw [hmv] at h1
            simp only [Observation.integerD] at h1
            have hmη : (termBind ν m).interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) η =
                some (.integer n) := by
              rw [Term.interpret_bind_of_check hν hmr, hη₁, hmv]
            exact resultHoldsAt_withTypeArgs (hscope.2 fs (termBind ν m) hArec f hfm d hd _ _ k n
              (measureAt_of_term hrow hlen hargs hμ (by rw [← hμv]; exact ho) _) hmη hk0 h1)
          all_goals (rw [hmv] at h1; simp [Observation.integerD] at h1; omega)
      · simp at he

end ReflectLeaf
end Benitoite.Release.Refinement
