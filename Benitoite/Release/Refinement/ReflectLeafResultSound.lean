import Benitoite.Release.Refinement.ReflectLeafResultArgs

/-!
# 結果の篩の葉の健全性

`appResult`・`appResultRec` の葉の検査 `ReflectLeaf.resultCheck` に通った葉の述語は、前件が真なら結論が真である
（`ReflectLeaf.resultCheck_sound`）。

- 前件の引数の篩から、呼ばれる側の引数の篩（`d.argumentRefinements`）が引数の環境で真であることを得る。具体化は、
  引数の篩の署名が型変数を持たないので読みを変えない（`Pred.interpret_substTypeAt_of_sigsClosed`）。
- スロットの検査から、証人の列を代入した仮引数の型の列の意味 `MathArgs` を得る（`ReflectLeaf.slotsOk_mathArgs`）。
- 範囲の成り立ち（引数で受ける `hres`）と割当の橋 `LogicDefs.ResultHoldsAt.closeSigs_math_of` から、適用の値は代入した
  結果の型の意味を満たす。結果の篩は結果の型の最上位の篩の連言なので、結論が真である。
- 適用の項の値は、引数の観測の列が位置の見方へのそろえで変わらず（`ReflectLeaf.symArgs_of_sorted`）、署名の型引数の sort
  の列が証人の列の sort の列で、結果の位置へのそろえが値を変えないので、`ResultHoldsAt` の適用の値に等しい。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-! ## 位置の sort -/

/-- 見方の sort を持つ位置は、その sort に読める。 -/
theorem viewSort_resolve {ι : SymbolModel} {σ : SortSlot} {s : «Sort»} (h : σ.viewSort = some s) :
    σ.resolve ι = some s := by
  cases σ with
  | fixed s' => cases s' <;> simp_all [SortSlot.viewSort, SortSlot.resolve]
  | tvar _ => simp [SortSlot.viewSort] at h
  | unobserved => simp [SortSlot.viewSort] at h

/-- 型変数の番号が `n` より小さい型の位置が型変数なら、その番号は `n` より小さい。 -/
theorem reflectSlot_tvar_lt {a : Ty} {n k : Nat} (hb : a.erase.tvarsBelow? n = true) (h : a.reflectSlot = .tvar k) :
    k < n := by
  rw [← ErasedTy.reflectSlot_erase] at h
  cases hx : a.erase with
  | tvar j =>
    rw [hx] at h hb
    simp only [ErasedTy.reflectSlot, SortSlot.tvar.injEq] at h
    subst h
    simpa [ErasedTy.tvarsBelow?] using hb
  | sort _ | data _ _ | list _ | map _ _ | set _ | other => rw [hx] at h; cases h

/-- 篩でも型変数でもない型の位置は、型の sort の位置で、代入で変わらない。 -/
theorem sortSlot_subst_resolve (ι : SymbolModel) (c : Nat) (ts : List ErasedTy) (a : Ty) :
    (a.sortSlot.substTypeAt c ts).resolve ι = a.sort? := by
  unfold Ty.sortSlot
  cases a.sort? <;> rfl

/-- 具体化した位置が sort に読めるなら、証人の列を生で代入した型はその sort を持つ。 -/
theorem slot_sort (ι : SymbolModel) {ts_out : List Ty} {ts : List ErasedTy} {s : «Sort»} :
    (p : Ty) → (∀ k, p.reflectSlot = .tvar k → k < ts.length) →
      (p.reflectSlot.substTypeAt 0 ts).resolve (ι.withTypeArgs (Ty.typeArgSorts ts_out)) = some s →
      (p.rawBind (witnessEnv ts_out ts)).sort? = some s
  | .refined b q, hk, h => by
    simp only [Ty.reflectSlot] at hk h
    simp only [Ty.rawBind, Ty.sort?]
    exact slot_sort ι b hk h
  | .tvar k, hk, h => by
    have hlt := hk k rfl
    simp only [Ty.reflectSlot, SortSlot.substTypeAt, SortSlot.mapTVar, ErasedTy.typeEnvAt_zero_of_lt hlt] at h
    simp only [Ty.rawBind, witnessEnv, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
    have hlen : (ReflectLeaf.witnesses ts_out ts).length = ts.length := by simp [ReflectLeaf.witnesses]
    have hk' : k < (ReflectLeaf.witnesses ts_out ts).length := by rw [hlen]; exact hlt
    simp only [hk', ↓reduceIte]
    have hw : (ReflectLeaf.witnesses ts_out ts)[k]? = some ((ts[k].closeWith ts_out).closeValues (fun _ => none)) := by
      simp [ReflectLeaf.witnesses, List.getElem?_eq_getElem hlt]
    rw [hw, Option.getD_some, Ty.sort?_closeValues, ErasedTy.sort?_closeWith ι]
    exact h
  | .base _, _, h | .opaque .., _, h | .data .., _, h | .list _, _, h | .fn .., _, h | .reference _, _, h
  | .lazy _, _, h | .cont .., _, h | .map .., _, h | .set _, _, h | .bytes, _, h | .dict .., _, h | .tapp .., _, h
  | .ctor _, _, h | .dependentFn _, _, h | .external .., _, h | .scoped .., _, h | .pathBases, _, h
  | .scopePattern _, _, h => by
    rw [show Ty.reflectSlot _ = Ty.sortSlot _ from rfl, sortSlot_subst_resolve] at h
    rw [Ty.sort?_rawBind_of_isSome _ _ (by rw [h]; rfl), h]

/-! ## 引数の観測の列と結果の環境 -/

/-- 見方の sort を持つ位置のスロットの解釈がその sort の観測なら、記号の引数の観測の列は、スロットの項の解釈の列である。 -/
theorem symArgs_of_sorted {ι : SymbolModel} {η : ObservationEnvModel} :
    (σs : List SortSlot) → (xs : List (Option Term)) →
      (∀ (i : Nat) (σ : SortSlot) (x : Option Term) (s : «Sort»), σs[i]? = some σ → xs[i]? = some x →
        σ.viewSort = some s →
        ∃ ob, x.bind (Term.interpret ι η) = some ob ∧ ob.sort = s) →
      symArgs ι η σs xs = xs.map (fun x => x.bind (Term.interpret ι η))
  | _, [], _ => by simp [symArgs]
  | [], x :: xs, _ => by
    have ih := symArgs_of_sorted (ι := ι) (η := η) [] xs (fun _ _ _ _ h => by simp at h)
    cases x <;> simp [symArgs, ih, Observation.alignTo]
  | σ :: σs, x :: xs, h => by
    have ih := symArgs_of_sorted σs xs (fun i σ' x' s hσ hx hv => h (i + 1) σ' x' s (by simpa using hσ)
      (by simpa using hx) hv)
    cases x with
    | none =>
      cases hv : σ.viewSort with
      | none => simp [symArgs, hv, ih]
      | some s =>
        obtain ⟨ob, hob, -⟩ := h 0 σ none s rfl rfl hv
        cases hob
    | some t =>
      have hal : Observation.alignTo σ.viewSort (t.interpret ι η) = t.interpret ι η := by
        cases hv : σ.viewSort with
        | none => rfl
        | some s =>
          obtain ⟨ob, hob, hs⟩ := h 0 σ (some t) s rfl rfl hv
          simp only [Option.bind_some] at hob
          simp [hob, Observation.alignTo, hs]
      simp only [symArgs, List.head?_cons, Option.bind_some, hal, List.tail_cons, ih, List.map_cons]

/-- 結果の篩を読む置換の像の値の環境は、引数の環境に適用の値を自己として置いたものである。 -/
theorem resultEnv_imageModel (ι : SymbolModel) (η : ObservationEnvModel) (app : Term) (xs : List (Option Term)) :
    (resultEnv app xs).imageModel ι η =
      (ObservationEnvModel.ofArgs (xs.map (fun x => x.bind (Term.interpret ι η)))).withSelf (app.interpret ι η) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show ((argEnv xs).imageModel ι η) i = _
    rw [← ofArgs_map_interpret]
    rfl

/-- 署名の閉じた述語の連言の署名は閉じている。 -/
theorem predSigsClosed_ofConjuncts : (ps : List Pred) → (∀ p ∈ ps, Surface.CheckVariance.predSigsClosed p = true) →
    Surface.CheckVariance.predSigsClosed (Pred.ofConjuncts ps) = true
  | [], _ => rfl
  | [p], h => h p (by simp)
  | p :: q :: ps, h => by
    simp only [Pred.ofConjuncts, Surface.CheckVariance.predSigsClosed, Bool.and_eq_true]
    exact ⟨h p (by simp), predSigsClosed_ofConjuncts (q :: ps) (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

/-- 署名の閉じた型の最上位の篩の述語の署名は閉じている。 -/
theorem predSigsClosed_of_mem_refinementPredicates : (p : Ty) → Surface.CheckVariance.tySigsClosed p = true →
    ∀ r ∈ p.refinementPredicates, Surface.CheckVariance.predSigsClosed r = true
  | .refined b q, h, r, hr => by
    simp only [Surface.CheckVariance.tySigsClosed, Bool.and_eq_true] at h
    simp only [Ty.refinementPredicates, List.mem_append] at hr
    rcases hr with hr | hr
    · exact predSigsClosed_of_mem_refinementPredicates b h.1 r hr
    · exact predSigsClosed_of_mem_conjuncts q h.2 r hr
  | .base _, _, _, hr | .opaque .., _, _, hr | .data .., _, _, hr | .list _, _, _, hr | .fn .., _, _, hr
  | .tvar _, _, _, hr | .reference _, _, _, hr | .lazy _, _, _, hr | .cont .., _, _, hr | .map .., _, _, hr
  | .set _, _, _, hr | .bytes, _, _, hr | .dict .., _, _, hr | .tapp .., _, _, hr | .ctor _, _, _, hr
  | .dependentFn _, _, _, hr | .external .., _, _, hr | .scoped .., _, _, hr | .pathBases, _, _, hr
  | .scopePattern _, _, _, hr => by simp [Ty.refinementPredicates] at hr

/-- 連言の述語が読む変数の検査に通れば、連言の各述語も通る。 -/
theorem readVarsIn?_of_mem_ofConjuncts {Q : Nat → Bool} : (ps : List Pred) →
    (Pred.ofConjuncts ps).readVarsIn? Q = true → ∀ p ∈ ps, p.readVarsIn? Q = true
  | [], _, p, hp => by simp at hp
  | [q], h, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact h
  | q :: r :: ps, h, p, hp => by
    simp only [Pred.ofConjuncts, Pred.readVarsIn?, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact readVarsIn?_of_mem_ofConjuncts (r :: ps) h.2 p hp

/-! ## 葉の健全性 -/

/-- 結果の篩の葉の健全性: 表が葉の条件を満たし、外の閉じた型引数 `ts_out` の割当を置いた標準のモデルで、環境が sort の
表に合い、検査の範囲の主張が成り立ち、前件の足しの原子が真なら呼ばれる側の結果の篩が成り立つ（`hres`）とき、検査に
通った葉の述語の置換の像は真である。 -/
theorem resultCheck_sound {cons : ConName → Option ConDecl} {L : LogicDefs} (htab : L.LeafTableOk cons) {f : FunName}
    {d : LogicDef} (hd : L.lookup f = some d) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0) {ι : SymbolModel}
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) {A₀ A : ResultScope} {ν : ObservationEnv}
    (hA : A₀.Linked ν A) {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {η : ObservationEnvModel}
    (hη : η.WellSorted ι S) (hcl : ClaimsHoldAtSubst cons ι ts_out η A) {ts : List ErasedTy}
    {extra : List (Option Term) → Option (List Pred)}
    (hres : ∀ xs es, extra xs = some es → (∀ e ∈ es, e.readVarsObserved? S₀ = true) →
      MathArgs cons ι (d.params.map (·.subst (ReflectLeaf.witnesses ts_out ts) []))
        (xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η)))) →
      (∀ e ∈ es, e.interpret ι (ν.imageModel ι η) = true) →
      L.ResultHoldsAt cons L.standardModel f ((ReflectLeaf.witnesses ts_out ts).map (Ty.closeSigs ι))
        (xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η)))))
    {l : PreparedLeaf} (h : resultCheck A₀ S₀ f d ts extra l = true) :
    (predBind ν l.predicate).interpret ι η = true := by
  obtain ⟨-, hread, hcons, hrows⟩ := htab
  obtain ⟨-, hdc, hbelow, hps, hrr, hpr, hrr'⟩ := hrows f d hd
  unfold resultCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hlen, -⟩, hrd⟩, h⟩ := h
  rw [Pred.interpret_bind_of_check hν hrd]
  have hdc' := hdc
  simp only [LogicDef.declSigsClosed?, Bool.and_eq_true, List.all_eq_true] at hdc'
  simp only [LogicDef.rowTVarsBelow?, Bool.and_eq_true, List.all_eq_true] at hbelow
  obtain ⟨⟨-, hbE⟩, hbR⟩ := hbelow
  have hpar : ∀ τs os, ι.apply (.param 0) τs os = none := by subst hι; exact fun _ _ => rfl
  generalize l.arguments = args at h
  generalize l.predicate = P at h hrd ⊢
  split at h
  · rename_i app pre c
    cases hx : appSlots? f (d.sig.substTypeAt 0 ts) app with
    | none => simp [hx] at h
    | some xs =>
      cases he : extra xs with
      | none => simp [hx, he] at h
      | some es =>
        simp only [hx, he, Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨hslots, hagree⟩, hrefsB⟩, hbres⟩, hpre⟩, hc⟩ := h
        simp only [rowSlotsAgree, Bool.and_eq_true, beq_iff_eq] at hagree
        obtain ⟨⟨hsa, hsr⟩, hst⟩ := hagree
        simp only [Pred.interpret, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hp : pre.interpret ι (ν.imageModel ι η) = true
        · right
          rw [(predEq_spec _ _).mp hpre, Pred.interpret_ofConjuncts_eq_true_iff] at hp
          simp only [Pred.readVarsObserved?, Pred.readVarsIn?, Bool.and_eq_true] at hrd
          rw [(predEq_spec _ _).mp hpre] at hrd
          have hesR : ∀ e ∈ es, e.readVarsObserved? S₀ = true :=
            fun e hm => readVarsIn?_of_mem_ofConjuncts _ hrd.1 e (List.mem_append_right _ hm)
          -- 引数の篩
          have hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι
              (ObservationEnvModel.ofArgs (xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η))))) = true := by
            intro p hpm
            have hmem : p.substTypeAt 0 ts ∈ d.instArgumentRefinements 0 ts := by
              simp only [LogicDef.instArgumentRefinements]; exact List.mem_map_of_mem hpm
            have hq := hp _ (List.mem_append_left _ (List.mem_map_of_mem hmem))
            rw [Pred.interpret_bind (Pred.readVarsIn_of_check _ (hrefsB _ hmem)),
              Pred.interpret_substTypeAt_of_sigsClosed (hdc'.2 p hpm), ← ofArgs_map_interpret] at hq
            exact hq
          have hes : ∀ e ∈ es, e.interpret ι (ν.imageModel ι η) = true :=
            fun e hm => hp e (List.mem_append_right _ hm)
          -- 引数の意味の列と結果の型の意味
          have hargs := slotsOk_mathArgs hread hpar hout hA hν hη hcl hdc hps hpr hslots hrefs
          have hR := hres xs es he hesR hargs hes
          generalize hos : xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η))) = os at hR hargs hrefs
          obtain ⟨hwl, hww, hwo⟩ := ReflectLeaf.witnesses_facts hout ts ι
          have hmath := LogicDefs.ResultHoldsAt.closeSigs_math_of hcons hread hd hdc (by subst hι; rfl)
            hR (by rw [hwl]; exact hlen) hww hwo hps hrr hargs hrefs
          -- 適用の項の値
          have hsym : symArgs ι (ν.imageModel ι η) (d.sig.substTypeAt 0 ts).arguments xs = os := by
            rw [← hos]
            refine symArgs_of_sorted _ _ (fun i σ x s hσ hxi hv => ?_)
            simp only [SymbolSig.substTypeAt, hsa, List.map_map, List.getElem?_map] at hσ
            obtain ⟨p, hpi, rfl⟩ := Option.map_eq_some_iff.mp hσ
            have hsort := slot_sort L.standardModel p
              (fun k hk => hlen ▸ reflectSlot_tvar_lt (hbE p (List.mem_of_getElem? hpi)) hk)
              (by rw [← hι]; exact viewSort_resolve hv)
            have hm := hargs.2 i _ _ (by rw [List.getElem?_map, hpi]; rfl)
              (by rw [← hos, List.getElem?_map, hxi]; rfl)
            rw [MathMeaning.subst_iff_rawBind] at hm
            obtain ⟨ob, hob, hs⟩ := hm.observed hsort
            exact ⟨ob, hob, hs⟩
          have hτ : (d.sig.substTypeAt 0 ts).resolvedTypeArgs ι = Ty.typeArgSorts (ReflectLeaf.witnesses ts_out ts) := by
            subst hι; exact ReflectLeaf.resolvedTypeArgs_witnesses hlen hst L.standardModel ts_out
          have hal : Observation.alignTo ((d.sig.substTypeAt 0 ts).result.resolve ι)
              (ι.apply (.defined f) (Ty.typeArgSorts (ReflectLeaf.witnesses ts_out ts)) os) =
              ι.apply (.defined f) (Ty.typeArgSorts (ReflectLeaf.witnesses ts_out ts)) os := by
            cases hR : (d.sig.substTypeAt 0 ts).result.resolve ι with
            | none => rfl
            | some s =>
              simp only [SymbolSig.substTypeAt, hsr] at hR
              have hsort := slot_sort L.standardModel d.ret
                (fun k hk => hlen ▸ reflectSlot_tvar_lt hbR hk) (by rw [← hι]; exact hR)
              have hm := hmath
              rw [MathMeaning.subst_iff_rawBind] at hm
              obtain ⟨ob, hob, hs⟩ := hm.observed hsort
              rw [hob]
              simp [Observation.alignTo, hs]
          have happ : app.interpret ι (ν.imageModel ι η) =
              ι.apply (.defined f) (Ty.typeArgSorts (ReflectLeaf.witnesses ts_out ts)) os := by
            rw [appSlots?_eq_some hx]
            simp only [Term.interpret, SymbolModel.applyRef]
            rw [hsym, hτ, hal]
          -- 結論
          rw [(predEq_spec _ _).mp hc, Pred.interpret_bind (Pred.readVarsIn_of_check _ hbres),
            LogicDef.instResultRefinement,
            Pred.interpret_substTypeAt_of_sigsClosed (by
              rw [hrr']
              exact predSigsClosed_ofConjuncts _ (predSigsClosed_of_mem_refinementPredicates d.ret hdc'.1.2)),
            resultEnv_imageModel, hos, happ, hrr', Pred.interpret_ofConjuncts_eq_true_iff]
          exact MathMeaning.subst_preds hmath
        · left
          simpa using hp
  · simp at h

/-- 範囲の成り立ちは、型引数の割当を置いた標準のモデルの範囲の結果の篩の成り立ちを、標準のモデルの成り立ちとして読む
（`ResultHoldsAt` は記号の意味の型引数の割当を読み替えるので、割当は読まない）。 -/
theorem resultHoldsAt_withTypeArgs {cons : ConName → Option ConDecl} {L : LogicDefs} {ι : SymbolModel}
    {τs : List (Option «Sort»)} {f : FunName} {ts : List Ty} {os : List (Option Observation)}
    (h : L.ResultHoldsAt cons (ι.withTypeArgs τs) f ts os) : L.ResultHoldsAt cons ι f ts os := h

/-- 葉 `appResult` の健全性: 範囲の使える関数の結果の篩の葉。 -/
theorem appResult_sound {cons : ConName → Option ConDecl} {L : LogicDefs} (htab : L.LeafTableOk cons) {f : FunName}
    {d : LogicDef} (hd : L.lookup f = some d) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0) {ι : SymbolModel}
    (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts ts_out)) {A₀ A : ResultScope} {ν : ObservationEnv}
    (hA : A₀.Linked ν A) {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) {η : ObservationEnvModel}
    (hη : η.WellSorted ι S) (hscope : ScopeHoldsAt cons L ι η A) (hcl : ClaimsHoldAtSubst cons ι ts_out η A)
    {ts : List ErasedTy} {l : PreparedLeaf} (hf : A₀.allowed.contains f = true)
    (h : resultCheck A₀ S₀ f d ts (fun _ => some []) l = true) :
    (predBind ν l.predicate).interpret ι η = true :=
  resultCheck_sound htab hd hout hι hA hν hη hcl (fun _ _ _ _ _ _ => by
    subst hι
    exact resultHoldsAt_withTypeArgs (hscope.1 f (hA.1 f (List.contains_iff_mem.mp hf)) _ _)) h

end ReflectLeaf
end Benitoite.Release.Refinement
