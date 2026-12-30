import Benitoite.Release.Refinement.ReflectLeafCongrSound
import Benitoite.Release.Refinement.MathReadingTVarsBelow
import Benitoite.Release.Refinement.MathReadingReadVarsCheck

/-!
# 葉 `unfold` の健全性の土台: 引数の環境と型変数の割当

葉 `unfold` は、適用の項の値を、呼ばれる側の行の節の値として読む。そのための補題を置く。

- 型変数の割当の読み替え（`Pred.interpret_tvarsBelow`・`Term.interpret_tvarsBelow`）: 記号の適用の署名の型変数の
  番号が `n` より小さい述語と項は、適用の関数が同じで、番号 `n` より小さい型変数の割当が等しい二つの記号の意味で
  同じ値を持つ。割当で署名を閉じる写し（`SymbolSig.closeWith`）を介して示す。
- 置換の像の値の環境は、置換が sort を保てば、もとの表に合う（`ObservationEnv.imageModel_wellSorted`）。
- `unfold` のスロットの検査（`ReflectLeaf.argSlotsOk`）に通った実引数のスロットでは、記号の引数の観測の列は、スロットの
  項の解釈の列である（`ReflectLeaf.symArgs_of_argSlotsOk`）。そこで、呼ばれる側の引数の環境（`ofArgs`）は、引数の
  スロットの置換（`ReflectLeaf.argEnv`）の像の値の環境に等しく、署名の引数の位置の表を逆にした表に合う。
- 節の値は、前の節の guard が偽で節の guard が真なら、その節の結果の値である（`LogicDefs.clausesValue_of_index`）。
-/
namespace Benitoite.Release.Refinement

/-! ## 型変数の割当の読み替え -/

mutual
  /-- 項の署名が全て `P` を満たし、`P` を満たす署名で `F` と `G` が等しいなら、二つの写しは等しい。 -/
  theorem Term.mapSigs_congr_of {P : SymbolSig → Prop} {F G : SymbolSig → SymbolSig}
      (hFG : ∀ sig, P sig → F sig = G sig) : (t : Term) → t.AllSigs P → t.mapSigs F = t.mapSigs G
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => rfl
    | .listValue xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_congr_of hFG xs h]
    | .mapValue ks vs, h => by
      simp only [Term.mapSigs, Term.mapSigsSlots_congr_of hFG ks h.1, Term.mapSigsSlots_congr_of hFG vs h.2]
    | .setValue xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_congr_of hFG xs h]
    | .dataValue _ xs, h => by simp only [Term.mapSigs, Term.mapSigsSlots_congr_of hFG xs h]
    | .field _ a, h => by simp only [Term.mapSigs, Term.mapSigs_congr_of hFG a h]
    | .measure _ a, h => by simp only [Term.mapSigs, Term.mapSigs_congr_of hFG a h]
    | .add a b, h => by simp only [Term.mapSigs, Term.mapSigs_congr_of hFG a h.1, Term.mapSigs_congr_of hFG b h.2]
    | .neg a, h => by simp only [Term.mapSigs, Term.mapSigs_congr_of hFG a h]
    | .scale _ a, h => by simp only [Term.mapSigs, Term.mapSigs_congr_of hFG a h]
    | .app _ sig xs, h => by simp only [Term.mapSigs, hFG sig h.1, Term.mapSigsSlots_congr_of hFG xs h.2]
  theorem Term.mapSigsSlots_congr_of {P : SymbolSig → Prop} {F G : SymbolSig → SymbolSig}
      (hFG : ∀ sig, P sig → F sig = G sig) :
      (xs : List (Option Term)) → Term.AllSigsSlots P xs → Term.mapSigsSlots F xs = Term.mapSigsSlots G xs
    | [], _ => rfl
    | none :: xs, h => by simp only [Term.mapSigsSlots, Term.mapSigsSlots_congr_of hFG xs h]
    | some t :: xs, h => by
      simp only [Term.mapSigsSlots, Term.mapSigs_congr_of hFG t h.1, Term.mapSigsSlots_congr_of hFG xs h.2]
end

/-- 述語の版。 -/
theorem Pred.mapSigs_congr_of {P : SymbolSig → Prop} {F G : SymbolSig → SymbolSig}
    (hFG : ∀ sig, P sig → F sig = G sig) : (p : Pred) → p.AllSigs P → p.mapSigs F = p.mapSigs G
  | .truth, _ | .falsity, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
      simp only [Pred.mapSigs, Term.mapSigs_congr_of hFG a h.1, Term.mapSigs_congr_of hFG b h.2]
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => by simp only [Pred.mapSigs, Term.mapSigs_congr_of hFG a h]
  | .and p q, h | .or p q, h => by
      simp only [Pred.mapSigs, Pred.mapSigs_congr_of hFG p h.1, Pred.mapSigs_congr_of hFG q h.2]
  | .not p, h => by simp only [Pred.mapSigs, Pred.mapSigs_congr_of hFG p h]

/-- 番号 `n` より小さい型変数の割当が等しければ、番号が `n` より小さい位置を閉じる写しは等しい。 -/
theorem SortSlot.closeWith_congr_below {n : Nat} {ι ι' : SymbolModel} (hag : ∀ k < n, ι.tvarSort k = ι'.tvarSort k)
    {s : SortSlot} (hs : s.TVarBelow n) : s.closeWith ι = s.closeWith ι' := by
  cases s with
  | tvar i => simp only [SortSlot.closeWith, hag i (hs i rfl)]
  | fixed _ => rfl
  | unobserved => rfl

/-- 署名の版。 -/
theorem SymbolSig.closeWith_congr_below {n : Nat} {ι ι' : SymbolModel} (hag : ∀ k < n, ι.tvarSort k = ι'.tvarSort k)
    {sig : SymbolSig} (hs : sig.TVarsBelow n) : sig.closeWith ι = sig.closeWith ι' := by
  simp only [SymbolSig.closeWith, SortSlot.closeWith_congr_below hag hs.1]
  congr 1
  exact List.map_congr_left (fun s h => SortSlot.closeWith_congr_below hag (hs.2 s h))

/-- 署名の型変数の番号が `n` より小さい述語の解釈は、適用の関数が同じで番号 `n` より小さい型変数の割当が等しい二つの
記号の意味で等しい。 -/
theorem Pred.interpret_tvarsBelow {n : Nat} {ι ι' : SymbolModel} (hap : ι.apply = ι'.apply)
    (hag : ∀ k < n, ι.tvarSort k = ι'.tvarSort k) {p : Pred} (hp : p.AllSigs (SymbolSig.TVarsBelow n))
    (η : ObservationEnvModel) : p.interpret ι η = p.interpret ι' η := by
  have h1 := Pred.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι) (ι' := ι') hap.symm) η p
  have h2 := Pred.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι') (ι' := ι') rfl) η p
  rw [← h1, ← h2, Pred.mapSigs_congr_of (fun sig hs => SymbolSig.closeWith_congr_below hag hs) p hp]

/-- 項の版。 -/
theorem Term.interpret_tvarsBelow {n : Nat} {ι ι' : SymbolModel} (hap : ι.apply = ι'.apply)
    (hag : ∀ k < n, ι.tvarSort k = ι'.tvarSort k) {t : Term} (ht : t.AllSigs (SymbolSig.TVarsBelow n))
    (η : ObservationEnvModel) : t.interpret ι η = t.interpret ι' η := by
  have h1 := Term.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι) (ι' := ι') hap.symm) η t
  have h2 := Term.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι') (ι' := ι') rfl) η t
  rw [← h1, ← h2, Term.mapSigs_congr_of (fun sig hs => SymbolSig.closeWith_congr_below hag hs) t ht]

/-- 判定 `Pred.sigsBelow` は、署名の型変数の番号の条件を与える。 -/
theorem Pred.sigsBelow_sound {n : Nat} {p : Pred} (h : p.sigsBelow n = true) :
    p.AllSigs (SymbolSig.TVarsBelow n) :=
  Pred.allSigs_mono (fun _ hs => SymbolSig.tvarsBelow_of_check hs) p (Pred.allSigs_of_check p h)

/-- 項の版。 -/
theorem Term.sigsBelow_sound {n : Nat} {t : Term} (h : t.sigsBelow n = true) :
    t.AllSigs (SymbolSig.TVarsBelow n) :=
  Term.allSigs_mono (fun _ hs => SymbolSig.tvarsBelow_of_check hs) t (Term.allSigs_of_check t h)

/-- 環境が表に合うことは、表の各位置を読む割当が等しい記号の意味へ移る。 -/
theorem ObservationEnvModel.WellSorted.of_resolve {ι ι' : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot}
    (h : η.WellSorted ι S) (hr : ∀ (i : Nat) (σ : SortSlot), S[i]? = some σ → σ.resolve ι' = σ.resolve ι) : η.WellSorted ι' S :=
  fun i σ s hi hs => h i σ s hi (by rw [← hr i σ hi]; exact hs)

/-! ## 置換の像の値の環境 -/

/-- 置換が sort を保てば、像の値の環境はもとの表に合う。 -/
theorem ObservationEnv.imageModel_wellSorted {ι : SymbolModel} {η : ObservationEnvModel} {ν : ObservationEnv}
    {S₀ S : List SortSlot} (hν : ν.SortPreserving S₀ S) (hη : η.WellSorted ι S) :
    (ν.imageModel ι η).WellSorted ι S₀ := by
  intro i σ s hi hs
  have hσ : σ ≠ .unobserved := by
    intro he
    subst he
    simp [SortSlot.resolve] at hs
  obtain ⟨u, hu, hslot⟩ := hν i σ hi hσ
  simp only [ObservationEnv.imageModel, hu, Option.bind_some]
  exact Term.interpret_sort_of_slotIn hslot hη hs

namespace ReflectLeaf

/-- `unfold` のスロットの検査に通った列は、位置の数とスロットの数が等しく、位置ごとに、観測の無い位置か、項が位置に
合う。 -/
theorem argSlotsOk_facts {S : List SortSlot} : (σs : List SortSlot) → (xs : List (Option Term)) →
    argSlotsOk S σs xs = true → σs.length = xs.length ∧
      ∀ (j : Nat) (σ : SortSlot) (x : Option Term), σs[j]? = some σ → xs[j]? = some x →
        σ = .unobserved ∨ ∃ t : Term, x = some t ∧ t.slotIn? S σ = true
  | [], [], _ => ⟨rfl, fun j σ x h => by simp at h⟩
  | [], _ :: _, h => by simp [argSlotsOk] at h
  | _ :: _, [], h => by simp [argSlotsOk] at h
  | σ :: σs, x :: xs, h => by
    simp only [argSlotsOk, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    obtain ⟨hl, ih⟩ := argSlotsOk_facts σs xs hrest
    refine ⟨by simp [hl], ?_⟩
    intro j τ y hj hy
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hy
      subst hj hy
      split at h0
      · exact .inl rfl
      · rename_i t _
        simp only [Bool.and_eq_true] at h0
        exact .inr ⟨t, rfl, h0.2⟩
      · cases h0
    | succ j => exact ih j τ y (by simpa using hj) (by simpa using hy)

/-- 位置に合う項の解釈は、位置の見方へそろえても変わらない。 -/
theorem alignTo_viewSort_of_slotIn {ι : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot}
    (hη : η.WellSorted ι S) {σ : SortSlot} {t : Term} (ht : t.slotIn? S σ = true) :
    Observation.alignTo σ.viewSort (t.interpret ι η) = t.interpret ι η := by
  cases hv : σ.viewSort with
  | none => rfl
  | some s =>
    have hσ : σ = .fixed s := by
      cases σ with
      | fixed s' =>
        cases s' <;> simp_all [SortSlot.viewSort]
      | tvar _ => simp [SortSlot.viewSort] at hv
      | unobserved => simp [SortSlot.viewSort] at hv
    subst hσ
    have hs : t.SortsAs S s := (Term.sortsAs?_iff S t s).mp ht
    obtain ⟨o, ho, hos⟩ := Term.interpret_sort_of_sortsAs hη t s hs
    simp [ho, Observation.alignTo, hos]

/-- `unfold` のスロットの検査に通った列では、記号の引数の観測の列は、スロットの項の解釈の列である。 -/
theorem symArgs_of_argSlotsOk {ι : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot}
    (hη : η.WellSorted ι S) : (σs : List SortSlot) → (xs : List (Option Term)) → argSlotsOk S σs xs = true →
    symArgs ι η σs xs = xs.map (fun x => x.bind (Term.interpret ι η))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [argSlotsOk] at h
  | _ :: _, [], h => by simp [argSlotsOk] at h
  | σ :: σs, x :: xs, h => by
    simp only [argSlotsOk, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    have ih := symArgs_of_argSlotsOk hη σs xs hrest
    cases x with
    | none =>
      cases σ with
      | unobserved => simp [symArgs, SortSlot.viewSort, ih]
      | fixed _ => simp at h0
      | tvar _ => simp at h0
    | some t =>
      have hal : Observation.alignTo σ.viewSort (t.interpret ι η) = t.interpret ι η := by
        cases σ with
        | unobserved => rfl
        | fixed s =>
          simp only [Bool.and_eq_true] at h0
          exact alignTo_viewSort_of_slotIn hη h0.2
        | tvar _ => rfl
      simp only [symArgs, List.head?_cons, Option.bind_some, hal, List.tail_cons, ih, List.map_cons]

/-- 呼ばれる側の引数の環境は、スロットの項の解釈の列から作ると、スロットの置換の像の値の環境である。 -/
theorem ofArgs_map_interpret (ι : SymbolModel) (η : ObservationEnvModel) (xs : List (Option Term)) :
    ObservationEnvModel.ofArgs (xs.map (fun x => x.bind (Term.interpret ι η))) = (argEnv xs).imageModel ι η := by
  funext i
  simp only [ObservationEnvModel.ofArgs, ObservationEnv.imageModel, argEnv, ← List.map_reverse, List.getElem?_map]
  cases xs.reverse[i]? with
  | none => rfl
  | some x => cases x <;> rfl

/-- スロットの置換の像の値の環境は、スロットの検査に通った位置の列を逆にした表に合う。 -/
theorem argEnv_wellSorted {ι : SymbolModel} {η : ObservationEnvModel} {S : List SortSlot} (hη : η.WellSorted ι S)
    {σs : List SortSlot} {xs : List (Option Term)} (h : argSlotsOk S σs xs = true) :
    ((argEnv xs).imageModel ι η).WellSorted ι σs.reverse := by
  obtain ⟨hl, hf⟩ := argSlotsOk_facts σs xs h
  intro i σ s hi hs
  have hi' : i < σs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa using this
  rw [List.getElem?_reverse hi'] at hi
  have hix : i < xs.length := hl ▸ hi'
  obtain ⟨x, hx⟩ : ∃ x, xs[xs.length - 1 - i]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rcases hf _ σ x hi (by rw [hl]; exact hx) with he | ⟨t, rfl, ht⟩
  · subst he
    simp [SortSlot.resolve] at hs
  · have hslot : t.SlotIn S σ := (Term.slotIn?_iff S t σ).mp ht
    simp only [ObservationEnv.imageModel, argEnv, List.getElem?_reverse hix, hx, Option.join_some,
      Option.bind_some]
    exact Term.interpret_sort_of_slotIn hslot hη hs

end ReflectLeaf

/-! ## 節の値 -/

/-- 前の節の guard が全て偽で、番号 `k` の節の guard が真なら、節の値はその節の結果の値である。 -/
theorem LogicDefs.clausesValue_of_index {M : SymbolModel} {E : ObservationEnvModel} :
    (cls : List LogicClause) → (k : Nat) → (cl : LogicClause) → cls[k]? = some cl →
    (∀ c ∈ cls.take k, c.guard.interpret M E = false) → cl.guard.interpret M E = true →
    LogicDefs.clausesValue M E cls = cl.result.interpret M E
  | [], _, _, h, _, _ => by simp at h
  | c :: cs, 0, cl, h, _, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [LogicDefs.clausesValue, hg]
  | c :: cs, k + 1, cl, h, hpre, hg => by
    have hc : c.guard.interpret M E = false := hpre c (by simp)
    simp only [LogicDefs.clausesValue, hc, Bool.false_eq_true, ↓reduceIte]
    exact LogicDefs.clausesValue_of_index cs k cl (by simpa using h)
      (fun c' hc' => hpre c' (by simp [List.take_succ_cons, hc'])) hg

end Benitoite.Release.Refinement
