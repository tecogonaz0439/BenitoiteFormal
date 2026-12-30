import Benitoite.Release.Refinement.ReflectLeafFits

/-!
# 結果の篩の葉の引数の意味の列

`appResult`・`appResultRec` の葉のスロットの検査 `ReflectLeaf.slotsOk` に通った引数のスロットの列から、呼ばれる側の
仮引数の型の列（証人の列を代入した型）の数学の意味 `MathArgs` を得る。

- スロットごとに、具体化した仮引数の型の核の意味を得る（`ReflectLeaf.slot_sound`）。範囲の主張を求める位置は
  `ReflectLeaf.fits_top_sound`、主張を求めない位置は sort だけを読む（`ReflectLeaf.nonClaim_sound`）。
- 仮引数の型の最上位の篩は、前件の引数の篩（行の引数の篩は仮引数の型の最上位の篩を全ての引数の範囲へ写した列）から
  得る。全ての引数の範囲へ写す環境の像の値の環境は、前の引数の環境に自己を置いたものに等しい
  （`ReflectLeaf.argumentRefinementEnv_imageModel`）。
-/
namespace Benitoite.Release.Refinement
namespace ReflectLeaf

/-! ## 型の核と篩 -/

/-- 篩の無い、data でもリストでもない型の意味は、型の sort を観測が持てば成り立つ。 -/
theorem scalar_meaning {cons ι η o} {b : Ty} (hp : b.refinementPredicates = []) (hd : b.sort? ≠ some .data)
    (hl : b.sort? ≠ some .list) (ho : ∀ s, b.sort? = some s → ∃ ob, o = some ob ∧ ob.sort = s) :
    MathMeaning cons ι η b o := by
  cases hbs : b.sort? with
  | none => exact MathMeaning.of_unobserved hbs hp
  | some s =>
    obtain ⟨ob, rfl, hob⟩ := ho s hbs
    exact MathMeaning.of_scalar hbs (fun e => hd (by rw [hbs, e])) (fun e => hl (by rw [hbs, e])) hob (by simp [hp])

/-- 値の置換が恒等の生の代入: 核の型の意味と最上位の篩の連言の読みから、型の意味を得る。 -/
theorem rawBind_of_core {cons ι η o} {θ : SubstEnv} (hv : θ.values = (fun i => some (.var i))) :
    (p : Ty) → MathMeaning cons ι η (p.core.rawBind θ) o →
      (∀ r ∈ p.refinementPredicates, r.interpret ι (η.withSelf o) = true) → MathMeaning cons ι η (p.rawBind θ) o
  | .refined p' q, h, hr => by
    simp only [Ty.core] at h
    simp only [Ty.rawBind, hv, upValues_id, predBind_id]
    refine MathMeaning.refined_iff.mpr ⟨rawBind_of_core hv p' h fun r hm => hr r ?_, fun r hm => hr r ?_⟩
    · simp [Ty.refinementPredicates, hm]
    · simp [Ty.refinementPredicates, hm]
  | .base _, h, _ | .opaque .., h, _ | .data .., h, _ | .list _, h, _ | .fn .., h, _ | .tvar _, h, _
  | .reference _, h, _ | .lazy _, h, _ | .cont .., h, _ | .map .., h, _ | .set _, h, _ | .bytes, h, _
  | .dict .., h, _ | .tapp .., h, _ | .ctor _, h, _ | .dependentFn _, h, _ | .external .., h, _
  | .scoped .., h, _ | .pathBases, h, _ | .scopePattern _, h, _ => h

/-- 具体化は核と可換である。 -/
theorem instTy_core (ts : List ErasedTy) : (p : Ty) → (instTy ts p).core = instTy ts p.core
  | .refined p' _ => by simp only [instTy, Ty.core]; exact instTy_core ts p'
  | .base _ | .opaque .. | .data .. | .list _ | .fn .. | .reference _ | .lazy _ | .cont .. | .map .. | .set _
  | .bytes | .dict .. | .tapp .. | .ctor _ | .dependentFn _ | .external .. | .scoped .. | .pathBases
  | .scopePattern _ => rfl
  | .tvar k => by
    rw [core_of_not_refined _ (instTy_not_refined ts _ (by intro _ _ h; cases h))]
    rfl

/-- 型の核の署名の閉じ。 -/
theorem tySigsClosed_core : (p : Ty) → Surface.CheckVariance.tySigsClosed p = true →
    Surface.CheckVariance.tySigsClosed p.core = true
  | .refined p' _, h => by
    simp only [Surface.CheckVariance.tySigsClosed, Bool.and_eq_true] at h
    exact tySigsClosed_core p' h.1
  | .base _, h | .opaque .., h | .data .., h | .list _, h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h
  | .cont .., h | .map .., h | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h | .dependentFn _, h
  | .external .., h | .scoped .., h | .pathBases, h | .scopePattern _, h => h

/-- 型の核の読む位置。 -/
theorem readPredsAt_core {P : Ty → Pred → Prop} : (p : Ty) → p.ReadPredsAt P → p.core.ReadPredsAt P
  | .refined p' _, h => readPredsAt_core p' h.1
  | .base _, h | .opaque .., h | .data .., h | .list _, h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h
  | .cont .., h | .map .., h | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h | .dependentFn _, h
  | .external .., h | .scoped .., h | .pathBases, h | .scopePattern _, h => h

/-- 型の核は篩でない。 -/
theorem core_not_refined (p : Ty) : ∀ b q, p.core ≠ .refined b q := Ty.core_not_refined p

/-! ## 主張を求めない位置 -/

/-- 主張を求めない位置（list・data・型変数でない具体化した型）: 観測が具体化した型の sort を持てば、仮引数の型の意味
（証人の列の代入）が成り立つ。 -/
theorem nonClaim_sound {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
    {ts : List ErasedTy} {o : Option Observation} (hread : ConsFieldsReadable cons) :
    (p : Ty) → (∀ b q, p ≠ .refined b q) → p.ReadPredsAt (fun _ _ => True) → needsClaim (instTy ts p) = false →
      (∀ s, (instTy ts p).sort? = some s → ∃ ob, o = some ob ∧ ob.sort = s) →
      MathMeaning cons ι η (p.rawBind (witnessEnv ts_out ts)) o
  | .refined b q, hnr, _, _, _ => absurd rfl (hnr b q)
  | .tapp _ _, _, hrd, _, _ => hrd.elim
  | .list _, _, _, hn, _ | .data _ _, _, _, hn, _ => by simp [instTy, needsClaim] at hn
  | .tvar k, _, _, hn, ho => by
    simp only [Ty.rawBind, witnessEnv, typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftTypes_zero]
    simp only [instTy] at hn ho
    have hlen : (ReflectLeaf.witnesses ts_out ts).length = ts.length := by simp [ReflectLeaf.witnesses]
    cases hk : ts[k]? with
    | none =>
      have hk' : ¬ k < (ReflectLeaf.witnesses ts_out ts).length := by
        rw [hlen]; exact fun h => by rw [List.getElem?_eq_getElem h] at hk; cases hk
      simp only [hk', ↓reduceIte]
      exact MathMeaning.of_unobserved (by simp [Ty.sort?]) (by simp [Ty.refinementPredicates])
    | some e =>
      rw [hk] at hn ho
      simp only [Option.map_some, Option.getD_some] at hn ho
      have hlt : k < ts.length := (List.getElem?_eq_some_iff.mp hk).1
      have hk' : k < (ReflectLeaf.witnesses ts_out ts).length := by rw [hlen]; exact hlt
      simp only [hk', ↓reduceIte]
      have hw : (ReflectLeaf.witnesses ts_out ts)[k]? = some ((e.closeWith ts_out).closeValues (fun _ => none)) := by
        simp [ReflectLeaf.witnesses, hk]
      rw [hw, Option.getD_some]
      refine (MathMeaning.closeValues_none_iff hread hpar (ErasedTy.closeWith_wf hout e) o).mpr ?_
      cases e with
      | sort s =>
        cases s <;> simp only [openTy, «Sort».closedTy, needsClaim] at hn ho <;>
          (try cases hn) <;>
          exact scalar_meaning (by simp [ErasedTy.closeWith, «Sort».closedTy, Ty.refinementPredicates])
            (by simp [ErasedTy.closeWith, «Sort».closedTy, Ty.sort?]) (by simp [ErasedTy.closeWith, «Sort».closedTy, Ty.sort?])
            (fun s hs => ho s (by simp only [ErasedTy.closeWith, «Sort».closedTy] at hs; exact hs))
      | data _ _ | list _ | tvar _ => simp [openTy, needsClaim] at hn
      | map _ _ | set _ =>
        exact scalar_meaning (by simp [ErasedTy.closeWith, Ty.refinementPredicates])
          (by simp [ErasedTy.closeWith, Ty.sort?]) (by simp [ErasedTy.closeWith, Ty.sort?])
          (fun s hs => ho s (by simpa [openTy, ErasedTy.closeWith, Ty.sort?] using hs))
      | other =>
        simp only [ErasedTy.closeWith]
        exact closedNoObs_meaning o
  | .base b, _, _, _, ho => by
    exact scalar_meaning (by simp [Ty.rawBind, Ty.refinementPredicates]) (by cases b <;> simp [Ty.rawBind, Ty.sort?])
      (by cases b <;> simp [Ty.rawBind, Ty.sort?]) (fun s hs => ho s (by simpa [instTy, Ty.rawBind] using hs))
  | .opaque .., _, _, _, ho | .fn .., _, _, _, ho | .reference _, _, _, _, ho | .lazy _, _, _, _, ho
  | .cont .., _, _, _, ho | .map .., _, _, _, ho | .set _, _, _, _, ho | .bytes, _, _, _, ho | .dict .., _, _, _, ho
  | .ctor _, _, _, _, ho | .dependentFn _, _, _, _, ho | .external .., _, _, _, ho | .scoped .., _, _, _, ho
  | .pathBases, _, _, _, ho | .scopePattern _, _, _, _, ho => by
    exact scalar_meaning (by simp [Ty.rawBind, Ty.refinementPredicates]) (by simp [Ty.rawBind, Ty.sort?])
      (by simp [Ty.rawBind, Ty.sort?]) (fun s hs => ho s (by
        first
          | (simp [Ty.rawBind, Ty.sort?] at hs; done)
          | simpa [instTy, Ty.rawBind, Ty.sort?] using hs))

/-! ## 引数の篩の環境 -/

/-- 全ての引数の範囲へ写す環境の像の値の環境は、前の引数の環境に自己を置いたものである。 -/
theorem argumentRefinementEnv_imageModel (ι : SymbolModel) {os : List (Option Observation)} {i : Nat}
    (hi : i < os.length) :
    (Surface.argumentRefinementEnv os.length i).imageModel ι (ObservationEnvModel.ofArgs os) =
      (ObservationEnvModel.ofArgs (os.take i)).withSelf (os[i]?).join := by
  funext k
  simp only [ObservationEnv.imageModel, Surface.argumentRefinementEnv, Option.bind_some, Term.interpret,
    ObservationEnvModel.ofArgs, ObservationEnvModel.withSelf]
  rcases k with _ | k
  · simp only [↓reduceIte]
    rw [List.getElem?_reverse (by omega)]
    congr 2
    omega
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    by_cases hk : k < i
    · rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by simp; omega), List.length_take,
        List.getElem?_take]
      simp only [show min i os.length - 1 - k < i from by omega, ↓reduceIte]
      congr 2
      omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- 引数の篩が引数の環境で真なら、各仮引数の型の最上位の篩の連言は、前の引数の環境に自己を置いて真である。 -/
theorem paramRefinements_top {ι : SymbolModel} {d : LogicDef} {os : List (Option Observation)}
    (hlen : os.length = d.params.length)
    (h : ∀ p ∈ d.paramRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) {i : Nat} {p : Ty}
    (hp : d.params[i]? = some p) :
    ∀ r ∈ p.refinementPredicates,
      r.interpret ι ((ObservationEnvModel.ofArgs (os.take i)).withSelf (os[i]?).join) = true := by
  intro r hr
  have hi : i < d.params.length := (List.getElem?_eq_some_iff.mp hp).1
  have hmem : Pred.ofConjuncts (p.refinementPredicates.map (predBind (Surface.argumentRefinementEnv d.params.length i)))
      ∈ d.paramRefinements := by
    simp only [LogicDef.paramRefinements]
    refine List.mem_map.mpr ⟨(i, p), ?_, rfl⟩
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp [hi, (List.getElem?_eq_some_iff.mp hp).2]⟩
  have h1 := (Pred.interpret_ofConjuncts_eq_true_iff ι _ _).mp (h _ hmem) _ (List.mem_map_of_mem hr)
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun _ => rfl) r), ← hlen,
    argumentRefinementEnv_imageModel ι (by omega)] at h1
  exact h1

/-! ## スロットごとの意味 -/

/-- スロットの検査に通ったスロットの解釈は、前の引数の置換の像の環境で、仮引数の型の核の意味（証人の列の代入）を
満たす。 -/
theorem slot_sound {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
    {ts : List ErasedTy} {η : ObservationEnvModel} {A₀ A : ResultScope} {ν : ObservationEnv} (hA : A₀.Linked ν A)
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) (hη : η.WellSorted ι S)
    (hcl : ClaimsHoldAtSubst cons ι ts_out η A) {σ : ObservationEnv} {p : Ty}
    (hsc : Surface.CheckVariance.tySigsClosed p = true) (hrd : p.ReadPredsAt (fun _ _ => True))
    {x : Option Term} (hs : slotOk A₀ S₀ σ (instTy ts p) x = true) :
    MathMeaning cons ι (σ.imageModel ι (ν.imageModel ι η)) (p.core.rawBind (witnessEnv ts_out ts))
      (x.bind (Term.interpret ι (ν.imageModel ι η))) := by
  have hsc' : Surface.CheckVariance.tySigsClosed p.core = true := tySigsClosed_core p hsc
  have hrd' : p.core.ReadPredsAt (fun _ _ => True) := readPredsAt_core p hrd
  have hη₁ := ObservationEnv.imageModel_wellSorted hν hη
  cases x with
  | none =>
    simp only [slotOk, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, instTy_core] at hs
    exact nonClaim_sound hpar hout hread p.core (core_not_refined p) hrd' hs.1 (fun s h => by rw [hs.2] at h; cases h)
  | some t =>
    simp only [slotOk, instTy_core, Option.bind_some] at hs ⊢
    split at hs
    · rename_i hn
      simp only [Bool.and_eq_true, List.any_eq_true, Prod.exists] at hs
      obtain ⟨htr, u, a, hm, ⟨hut, hfit⟩, har⟩ := hs
      rw [termEq_spec] at hut
      subst hut
      have hc := ClaimsHoldAtSubst.of_linked hread hout hA hν hcl hm htr har
      rw [MathMeaning.subst_iff_rawBind] at hc
      exact fits_top_sound hread hpar hout p hsc hrd a _ hfit hc
    · rename_i hn
      simp only [Bool.not_eq_true] at hn
      refine nonClaim_sound hpar hout hread p.core (core_not_refined p) hrd' hn (fun s h => ?_)
      rw [h] at hs
      simp only [Bool.and_eq_true] at hs
      exact Term.interpret_sort_of_sortsAs hη₁ t s ((Term.sortsAs?_iff S₀ t s).mp hs.2)

/-! ## 引数の意味の列 -/

/-- スロットの検査に通った引数のスロットの列の解釈は、前件の引数の篩の下で、証人の列を代入した仮引数の型の列の数学の
意味を満たす。 -/
theorem slotsOk_mathArgs {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons) {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {ts_out : List Ty} (hout : ∀ t ∈ ts_out, t.WF 0 0 0)
    {ts : List ErasedTy} {η : ObservationEnvModel} {A₀ A : ResultScope} {ν : ObservationEnv} (hA : A₀.Linked ν A)
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) (hη : η.WellSorted ι S)
    (hcl : ClaimsHoldAtSubst cons ι ts_out η A) {d : LogicDef} (hdc : d.declSigsClosed? = true)
    (hrd : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) (hpr : d.argumentRefinements = d.paramRefinements)
    {xs : List (Option Term)} (hs : slotsOk A₀ S₀ d ts xs = true)
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι
      (ObservationEnvModel.ofArgs (xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η))))) = true) :
    MathArgs cons ι (d.params.map (·.subst (ReflectLeaf.witnesses ts_out ts) []))
      (xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η)))) := by
  simp only [slotsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨hlen, hall⟩ := hs
  simp only [LogicDef.declSigsClosed?, Bool.and_eq_true, List.all_eq_true] at hdc
  refine ⟨by simp [hlen], fun i a o ha ho => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha ho
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨x, hx, rfl⟩ := ho
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hmem : (i, x, p) ∈ (List.range xs.length).zip (xs.zip d.params) := by
    rw [List.mem_iff_getElem?]
    refine ⟨i, ?_⟩
    simp [hi, (List.getElem?_eq_some_iff.mp hx).2, (List.getElem?_eq_some_iff.mp hp).2, ← hlen]
  have hslot := slot_sound hread hpar hout hA hν hη hcl (hdc.1.1 p (List.mem_of_getElem? hp))
    (hrd p (List.mem_of_getElem? hp)) (hall _ hmem)
  rw [← ofArgs_map_interpret, List.map_take] at hslot
  have htop := paramRefinements_top (os := xs.map (fun x => x.bind (Term.interpret ι (ν.imageModel ι η))))
    (by simp [hlen]) (hpr ▸ hrefs) hp
  rw [List.getElem?_map, hx, Option.map_some, Option.join_some] at htop
  rw [MathMeaning.subst_iff_rawBind]
  exact rawBind_of_core rfl p hslot htop

end ReflectLeaf
end Benitoite.Release.Refinement
