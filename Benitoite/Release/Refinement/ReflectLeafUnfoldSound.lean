import Benitoite.Release.Refinement.ReflectLeafUnfoldEnv

/-!
# 葉 `unfold` の健全性

葉 `unfold f ts k` は、範囲で展開してよい関数 `f` の適用の項の値が、具体化した引数の篩と前の節の guard の否定と節 `k`
の guard の下で、節 `k` の結果の項の値に等しいことである。記号の意味の適用が標準のモデルの適用であれば
（`ι.apply = L.standardModel.apply`）、範囲の展開の停止と表の評価の guard の条件から、葉は成り立つ
（`ReflectLeaf.unfoldCheck_sound`）。

- 置換 `ν` の像の値の環境 `η₁` は検査の表に合う（`ObservationEnv.imageModel_wellSorted`）。葉の述語は検査の表の観測の
  位置の変数だけを読むので、`η₁` で読む。
- 適用の引数の観測の列 `os` は、スロットの項の解釈の列で、呼ばれる側の引数の環境 `ofArgs os` は、スロットの置換の像の
  値の環境 `η₂` に等しい（`ReflectLeaf.symArgs_of_argSlotsOk`・`ofArgs_map_interpret`）。`η₂` は具体化した引数の表に
  合う。
- 具体化した引数の篩・節の guard・節の結果は、`η₂` で、代入から作った割当の下の元の述語と項と同じ値を持つ
  （`LogicDef.instRow_interpret`）。その割当と、適用の型引数の sort の列 `τs` の割当は、行の型パラメータの番号で
  等しいので、署名の型変数の番号が型パラメータの数より小さい述語と項は、標準のモデルに `τs` を置いた意味で同じ値を持つ
  （`Pred.interpret_tvarsBelow`）。
- 引数の篩の真から評価の guard の真（`LogicDefs.EvalGuardOk`）、展開の停止（`LogicDefs.ScopeUnfoldTerminates`）を
  得て、定義の式（`LogicDefs.standardModel_defining`）で適用の値を節の値として読む。前の節の guard が偽で節 `k` の
  guard が真なので、節の値は節 `k` の結果の値である。結果の項は具体化した結果の位置に合うので、結果の位置へのそろえは
  値を変えない。結論は反射的な原子で、二つの項の値が等しいので真である（`ReflectLeaf.reflexiveConcl_sound`）。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-- 検査の範囲で展開してよい関数は、結ばれる導出の範囲でも展開してよい。 -/
theorem unfoldable_of_linked {A₀ A : ResultScope} {ν : ObservationEnv} (hA : A₀.Linked ν A) {f : FunName}
    (h : unfoldable A₀ f = true) : unfoldable A f = true := by
  unfold unfoldable at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    rw [List.contains_iff_mem] at h ⊢
    exact hA.1 f h
  · cases hr : A₀.recursion with
    | none => rw [hr] at h; cases h
    | some p =>
      obtain ⟨fs, m⟩ := p
      rw [hr] at h
      simp only at h
      rcases hA.2.1 fs m hr with hall | hrec
      · left
        rw [List.contains_iff_mem] at h ⊢
        exact hall f h
      · right
        rw [hrec]
        exact h

/-- 行の引数の表の型変数の番号は、行の型パラメータの数より小さい。 -/
theorem argTable_tvar_lt {d : LogicDef} (hE : ∀ a ∈ d.params, a.erase.tvarsBelow? d.tparams = true) {i k : Nat}
    (hi : d.argTable[i]? = some (.tvar k)) : k < d.tparams := by
  simp only [LogicDef.argTable, List.getElem?_map] at hi
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hi
  have hm : a ∈ d.params := List.mem_reverse.mp (List.mem_of_getElem? ha)
  have hb := hE a hm
  rw [← ErasedTy.reflectSlot_erase] at he
  cases hx : a.erase with
  | tvar j =>
    rw [hx] at he hb
    simp only [ErasedTy.reflectSlot, SortSlot.tvar.injEq] at he
    subst he
    simpa [ErasedTy.tvarsBelow?] using hb
  | sort _ | data _ _ | list _ | map _ _ | set _ | other => rw [hx] at he; cases he

/-- 葉 `unfold` の健全性: 記号の意味の適用が標準のモデルの適用で、範囲の展開が停止し、表が評価の guard の条件を満たし、
行が葉の行の条件を満たせば、検査に通った葉の述語の置換の像は、置換が sort を保ち環境が sort の表に合うとき真である。 -/
theorem unfoldCheck_sound {L : LogicDefs} (hev : L.EvalGuardOk) {f : FunName} {d : LogicDef}
    (hd : L.lookup f = some d) (hrow : d.LeafRowOk) {A₀ A : ResultScope} {ν : ObservationEnv} (hA : A₀.Linked ν A)
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply)
    {η : ObservationEnvModel} (hη : η.WellSorted ι S) (hterm : L.ScopeUnfoldTerminates A) {ts : List ErasedTy}
    {k : Nat} {l : PreparedLeaf} (h : unfoldCheck A₀ S₀ f d ts k l = true) :
    (predBind ν l.predicate).interpret ι η = true := by
  unfold unfoldCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hunf, -⟩, -⟩, hread⟩, h⟩ := h
  rw [Pred.interpret_bind_of_check hν hread]
  have hη₁ := ObservationEnv.imageModel_wellSorted hν hη
  generalize ν.imageModel ι η = η₁ at hη₁ ⊢
  have hunfA := unfoldable_of_linked hA hunf
  obtain ⟨hsafe, -, hbelow, -, -, -, -⟩ := hrow
  simp only [LogicDef.rowTVarsBelow?, Bool.and_eq_true, List.all_eq_true] at hbelow
  obtain ⟨⟨⟨⟨⟨hbA, -⟩, hbC⟩, -⟩, hbE⟩, -⟩ := hbelow
  generalize l.arguments = args at h
  generalize l.predicate = P at h ⊢
  split at h
  · rename_i app pre c
    cases hx : appSlots? f (d.sig.substTypeAt 0 ts) app with
    | none => simp [hx] at h
    | some xs =>
      cases hcl : (d.instClauses 0 ts)[k]? with
      | none => simp [hx, hcl] at h
      | some cl =>
        simp only [hx, hcl, Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hargs⟩, hagree⟩, hres⟩, hrefs⟩, hguards⟩, hbres⟩, hpre⟩, hconcl⟩ := h
        simp only [rowSlotsAgree, Bool.and_eq_true, beq_iff_eq] at hagree
        obtain ⟨⟨hsa, -⟩, hst⟩ := hagree
        simp only [Pred.interpret, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hp : pre.interpret ι η₁ = true
        · right
          rw [(predEq_spec _ _).mp hpre, Pred.interpret_ofConjuncts_eq_true_iff] at hp
          -- 適用の引数の環境
          have hsym := symArgs_of_argSlotsOk hη₁ _ _ hargs
          obtain ⟨os, hosdef⟩ : ∃ os, symArgs ι η₁ (d.sig.substTypeAt 0 ts).arguments xs = os := ⟨_, rfl⟩
          have hos : ObservationEnvModel.ofArgs os = (argEnv xs).imageModel ι η₁ := by
            rw [← hosdef, hsym]; exact ofArgs_map_interpret ι η₁ xs
          have hinst : d.instArgTable 0 ts = (d.sig.substTypeAt 0 ts).arguments.reverse := by
            simp [LogicDef.instArgTable, LogicDef.argTable, SymbolSig.substTypeAt, hsa, List.map_reverse]
          have hη₂ : ((argEnv xs).imageModel ι η₁).WellSorted ι (d.instArgTable 0 ts) := by
            rw [hinst]; exact argEnv_wellSorted hη₁ hargs
          -- 型変数の割当
          have hagT : ∀ j < d.tparams, (ι.substTypeAt 0 ts).tvarSort j =
              (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι)).tvarSort j := by
            intro j hj
            have hτ : ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι)[j]? =
                some ((ErasedTy.typeEnvAt 0 ts j).reflectSlot.resolve ι) := by
              simp [SymbolSig.resolvedTypeArgs, SymbolSig.substTypeAt, hst, hj, SortSlot.substTypeAt,
                SortSlot.mapTVar]
            show _ = (((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι)[j]?).join
            rw [hτ]
            rfl
          have hapM : (ι.substTypeAt 0 ts).apply =
              (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι)).apply := hap
          generalize hM : L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι) = M
            at hagT hapM
          obtain ⟨⟨hrefsI, -⟩, hclI, -, -⟩ := (LogicDef.instRow_interpret hsafe (c := 0) (ts := ts)).1 hη₂
          -- 引数の篩と評価の guard
          have hrefM : ∀ p ∈ d.argumentRefinements, p.interpret M (ObservationEnvModel.ofArgs os) = true := by
            intro p hpm
            have hq := hp (predBind (argEnv xs) (p.substTypeAt 0 ts)) (by
              simp only [List.mem_append, List.mem_map, List.mem_singleton]
              exact .inl (.inl ⟨p.substTypeAt 0 ts, by simp [LogicDef.instArgumentRefinements]; exact ⟨p, hpm, rfl⟩,
                rfl⟩))
            have hb := hrefs (p.substTypeAt 0 ts) (by simp [LogicDef.instArgumentRefinements]; exact ⟨p, hpm, rfl⟩)
            rw [Pred.interpret_bind (Pred.readVarsIn_of_check _ hb), hrefsI p hpm,
              Pred.interpret_tvarsBelow hapM hagT (Pred.sigsBelow_sound (hbA p hpm))] at hq
            rw [hos]; exact hq
          have hguardM : d.evalGuard.interpret M (ObservationEnvModel.ofArgs os) = true :=
            hev f d hd M _ hrefM
          -- 停止
          have hτlen : ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι).length = d.tparams := by
            simp [SymbolSig.length_resolvedTypeArgs, SymbolSig.substTypeAt, hst]
          have hwsM : (ObservationEnvModel.ofArgs os).WellSorted M d.argTable := by
            rw [hos]
            have h1 : ((argEnv xs).imageModel ι η₁).WellSorted (ι.substTypeAt 0 ts) d.argTable :=
              ObservationEnvModel.wellSorted_substTypeAt_iff.mp hη₂
            refine h1.of_resolve (fun i σ hi => ?_)
            cases σ with
            | fixed _ => rfl
            | unobserved => rfl
            | tvar j => exact (hagT j (argTable_tvar_lt hbE hi)).symm
          subst hM
          have hn := hterm f hunfA _ os ⟨d, hd, hτlen, hwsM⟩
          have hdef := LogicDefs.standardModel_defining hd hguardM hn
          -- 節
          rw [LogicDef.instClauses, List.getElem?_map] at hcl
          obtain ⟨cl0, hcl0, rfl⟩ := Option.map_eq_some_iff.mp hcl
          have hc0 : cl0 ∈ d.clauses := List.mem_of_getElem? hcl0
          have hgT : ∀ c0 ∈ d.clauses, bindsPred (argEnv xs) (c0.substTypeAt 0 ts).guard = true →
              (predBind (argEnv xs) (c0.substTypeAt 0 ts).guard).interpret ι η₁ =
                c0.guard.interpret (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι))
                  (ObservationEnvModel.ofArgs os) := by
            intro c0 hc hb
            rw [Pred.interpret_bind (Pred.readVarsIn_of_check _ hb), (hclI c0 hc).1,
              Pred.interpret_tvarsBelow hapM hagT (Pred.sigsBelow_sound (by simp_all)), hos]
          have hprev : ∀ c ∈ d.clauses.take k, c.guard.interpret
              (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι))
              (ObservationEnvModel.ofArgs os) = false := by
            intro c hc
            have hcm : c ∈ d.clauses := List.mem_of_mem_take hc
            have hmem : c.substTypeAt 0 ts ∈ (d.instClauses 0 ts).take k := by
              rw [LogicDef.instClauses, ← List.map_take]
              exact List.mem_map_of_mem hc
            have hnot := hp (.not (predBind (argEnv xs) (c.substTypeAt 0 ts).guard)) (by
              simp only [List.mem_append, List.mem_map, List.mem_singleton]
              exact .inl (.inr ⟨c.substTypeAt 0 ts, hmem, rfl⟩))
            have hb := hguards (c.substTypeAt 0 ts) (List.take_subset_take_left _ (Nat.le_succ k) hmem)
            rw [← hgT c hcm hb]
            simpa [Pred.interpret] using hnot
          have hcur : cl0.guard.interpret
              (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι))
              (ObservationEnvModel.ofArgs os) = true := by
            have hmem : cl0.substTypeAt 0 ts ∈ (d.instClauses 0 ts).take (k + 1) := by
              rw [LogicDef.instClauses, ← List.map_take]
              exact List.mem_map_of_mem (List.mem_of_getElem?
                (show (d.clauses.take (k + 1))[k]? = some cl0 by simp [hcl0]))
            have hq := hp (predBind (argEnv xs) (cl0.substTypeAt 0 ts).guard) (by simp)
            rw [hgT cl0 hc0 (hguards _ hmem)] at hq
            exact hq
          have hval := LogicDefs.clausesValue_of_index d.clauses k cl0 hcl0 hprev hcur
          -- 結果
          have hresT : (termBind (argEnv xs) (cl0.substTypeAt 0 ts).result).interpret ι η₁ =
              cl0.result.interpret (L.standardModel.withTypeArgs ((d.sig.substTypeAt 0 ts).resolvedTypeArgs ι))
                (ObservationEnvModel.ofArgs os) := by
            rw [Term.interpret_bind (Term.readVarsIn_of_check _ hbres), (hclI cl0 hc0).2,
              Term.interpret_tvarsBelow hapM hagT (Term.sigsBelow_sound (by simp_all)), hos]
          have hal : Observation.alignTo ((d.sig.substTypeAt 0 ts).result.resolve ι)
              ((termBind (argEnv xs) (cl0.substTypeAt 0 ts).result).interpret ι η₁) =
              (termBind (argEnv xs) (cl0.substTypeAt 0 ts).result).interpret ι η₁ := by
            rw [Term.interpret_bind (Term.readVarsIn_of_check _ hbres)]
            cases hR : (d.sig.substTypeAt 0 ts).result.resolve ι with
            | none => rfl
            | some s =>
              obtain ⟨o, ho, hos'⟩ :=
                Term.interpret_sort_of_slotIn ((Term.slotIn?_iff _ _ _).mp hres) hη₂ hR
              simp [ho, Observation.alignTo, hos']
          have hc := reflexiveConcl_sound (ι := ι) (η := η₁) (ν := fun i => some (.var i)) hconcl (by
            simp only [termBind_id]
            rw [appSlots?_eq_some hx]
            simp only [Term.interpret, SymbolModel.applyRef]
            rw [hosdef, hap, hdef, hval, ← hresT, hal])
          simpa using hc
        · left
          simpa using hp
  · simp at h

end ReflectLeaf
end Benitoite.Release.Refinement
