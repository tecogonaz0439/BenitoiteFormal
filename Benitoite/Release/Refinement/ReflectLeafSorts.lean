import Benitoite.Release.Refinement.ReflectLeafScope

/-!
# 位置に合う項の観測の sort

葉の健全性（`ReflectLeaf.check` の検査に通った行）は、適用の項の引数のスロットが署名の位置に合うこと
（`Term.SlotIn`）から、呼ばれる側の引数の観測が行の引数の表に合うこと（停止の前提 `LogicDefs.ArgsWellSorted`）や、
観測の見方の無い位置の値の等しさを読む。ここでは、環境が sort の表に合うとき、位置に合う項の解釈がその位置の sort の
観測を持つことを示す。

- 射影の列の解釈（`interpretPath`）は、空でない列なら、最外の欄の結果の sort の観測を持つ（`interpretPath_sort_of_ne`）。
  射影の列の解釈は項の解釈に射影の列を当てた値なので（`interpretPath_eq_projectPath`）、観測の射影の補題で足りる。
- 固定の sort を持つ項（`Term.SortsAs`）の解釈は、その sort の観測を持つ（`Term.interpret_sort_of_sortsAs`）。記号の
  適用は署名の結果の sort へそろえるので、引数の観測を問わない。
- 位置に合う項（`Term.SlotIn`）の解釈は、位置を割当で読んだ sort の観測を持つ（`Term.interpret_sort_of_slotIn`）。
  型変数の位置は `Term.interpret_sort_of_slotIn_tvar` による。
-/
namespace Benitoite.Release.Refinement

/-- 空でない射影の列で観測を射影した値は、最外の欄の結果の sort の観測である。 -/
theorem projectPath_sort_of_ne : (rs : List FieldRef) → rs ≠ [] → (o : Option Observation) →
    ∃ v, projectPath rs o = some v ∧ v.sort = fieldPathLastResult rs
  | [], h, _ => absurd rfl h
  | [r], _, o => by
      refine ⟨_, rfl, ?_⟩
      cases o with
      | none => exact Observation.default_sort r.result
      | some v => exact Observation.projectField_sort v r
  | r :: r' :: rs, _, o => by
      obtain ⟨v, hv, hs⟩ := projectPath_sort_of_ne (r' :: rs) (by simp) (some (match o with
        | some v => v.projectField r
        | none => Observation.default r.result))
      exact ⟨v, hv, by rw [hs]; rfl⟩

section
variable {ι : SymbolModel} {η : ObservationEnvModel}

/-- 空でない射影の列の解釈は、最外の欄の結果の sort の観測を持つ。 -/
theorem interpretPath_sort_of_ne (rs : List FieldRef) (h : rs ≠ []) (t : Term) :
    ∃ o, interpretPath ι η rs t = some o ∧ o.sort = fieldPathLastResult rs := by
  rw [interpretPath_eq_projectPath]
  exact projectPath_sort_of_ne rs h _

/-- 環境が sort の表に合うなら、固定の sort `s` を持つ項の解釈は sort `s` の観測を持つ。 -/
theorem Term.interpret_sort_of_sortsAs {S : List SortSlot} (hη : η.WellSorted ι S) :
    (t : Term) → (s : «Sort») → t.SortsAs S s → ∃ o, t.interpret ι η = some o ∧ o.sort = s
  | .var i, s, h => hη i (.fixed s) s h rfl
  | .integer _, _, h | .character _, _, h | .float64 _, _, h | .float32 _, _, h | .decimal _ _, _, h
  | .boolean _, _, h | .unitValue, _, h | .string _, _, h | .listValue _, _, h | .bytesValue _, _, h
  | .mapValue _ _, _, h | .setValue _, _, h | .dataValue _ _, _, h | .targetValue _ _, _, h => by
      simp only [Term.SortsAs] at h
      subst h
      exact ⟨_, rfl, rfl⟩
  | .field r t, s, h => by
      obtain ⟨o, ho, hs⟩ := interpretPath_sort_of_ne (ι := ι) (η := η) [r] (by simp) t
      exact ⟨o, ho, by rw [hs, h.2]; rfl⟩
  | .measure m t, s, h => by
      refine ⟨_, rfl, ?_⟩
      rw [h.2]
      cases hm : (t.interpret ι η).bind (Observation.measure m) with
      | none => rfl
      | some v =>
        obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.mp hm
        exact Observation.measure_some_sort ho
  | .add _ _, s, h => ⟨_, rfl, h.2.2.symm⟩
  | .neg _, s, h | .scale _ _, s, h => ⟨_, rfl, h.2.symm⟩
  | .app f sig xs, s, h => by
      simp only [Term.SortsAs] at h
      simp only [Term.interpret, h, SortSlot.resolve]
      cases ι.applyRef f sig (symArgs ι η sig.arguments xs) with
      | none => exact ⟨_, rfl, Observation.default_sort s⟩
      | some o =>
        by_cases ho : o.sort = s
        · exact ⟨o, by simp [Observation.alignTo, ho], ho⟩
        · exact ⟨_, by simp [Observation.alignTo, ho], Observation.default_sort s⟩

/-- 環境が sort の表に合うなら、位置 `σ` に合う項の解釈は、`σ` を割当で読んだ sort の観測を持つ。 -/
theorem Term.interpret_sort_of_slotIn {S : List SortSlot} {t : Term} {σ : SortSlot} {s : «Sort»}
    (ht : t.SlotIn S σ) (hη : η.WellSorted ι S) (hs : σ.resolve ι = some s) :
    ∃ o, t.interpret ι η = some o ∧ o.sort = s := by
  cases σ with
  | fixed s' =>
    simp only [SortSlot.resolve, Option.some.injEq] at hs
    subst hs
    exact Term.interpret_sort_of_sortsAs hη t s' ht
  | tvar k => exact Term.interpret_sort_of_slotIn_tvar ht hη hs
  | unobserved => simp [SortSlot.resolve] at hs

end

end Benitoite.Release.Refinement
