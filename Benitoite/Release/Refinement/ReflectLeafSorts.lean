import Benitoite.Release.Refinement.ReflectLeafScope

/-!
# 位置に合う項の観測の sort

葉の健全性（`ReflectLeaf.check` の検査に通った行）は、適用の項の引数のスロットが署名の位置に合うこと
（`Term.SlotIn`）から、呼ばれる側の引数の観測が行の引数の表に合うこと（停止の前提 `LogicDefs.ArgsWellSorted`）や、
観測の見方の無い位置の値の等しさを読む。ここでは、環境が sort の表に合うとき、位置に合う項の解釈がその位置の sort の
観測を持つことを示す。

- 射影の列の解釈（`interpretPath`）は、空でない列なら、最外の欄の結果の sort の観測を持つ（`interpretPath_sort_of_ne`）。
  受け手が構成子の値の項なら欄の項を読み、sort が合わなければ既定値に落ちる。
- 固定の sort を持つ項（`Term.SortsAs`）の解釈は、その sort の観測を持つ（`Term.interpret_sort_of_sortsAs`）。記号の
  適用は署名の結果の sort へそろえるので、引数の観測を問わない。
- 位置に合う項（`Term.SlotIn`）の解釈は、位置を割当で読んだ sort の観測を持つ（`Term.interpret_sort_of_slotIn`）。
  型変数の位置は `Term.interpret_sort_of_slotIn_tvar` による。
-/
namespace Benitoite.Release.Refinement

/-- 空でない射影の列の最外の欄の結果の sort は、内側に射影を一つ足しても変わらない。 -/
theorem fieldPathLastResult_cons_of_ne {r : FieldRef} {rs : List FieldRef} (h : rs ≠ []) :
    fieldPathLastResult (r :: rs) = fieldPathLastResult rs := by
  cases rs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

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

mutual
  /-- 空でない射影の列の解釈は、最外の欄の結果の sort の観測を持つ。 -/
  theorem interpretPath_sort_of_ne (rs : List FieldRef) (h : rs ≠ []) (t : Term) :
      ∃ o, interpretPath ι η rs t = some o ∧ o.sort = fieldPathLastResult rs := by
    cases t with
    | field r t =>
      obtain ⟨o, ho, hs⟩ := interpretPath_sort_of_ne (r :: rs) (by simp) t
      exact ⟨o, by simp only [interpretPath]; exact ho, by rw [hs, fieldPathLastResult_cons_of_ne h]⟩
    | dataValue c xs =>
      cases rs with
      | nil => exact absurd rfl h
      | cons r rs =>
        by_cases hc : c = r.constructor
        · simp only [interpretPath, hc, ↓reduceIte]
          cases hs : interpretPathSlot ι η (r :: rs) xs r.position with
          | none => exact ⟨_, rfl, Observation.default_sort _⟩
          | some res =>
            obtain ⟨o, ho, hos⟩ := interpretPathSlot_sort_of_ne r rs xs r.position res hs
            exact ⟨o, ho, hos⟩
        · simp only [interpretPath, hc, ↓reduceIte]
          exact ⟨_, rfl, Observation.default_sort _⟩
    | var i => simp only [interpretPath]; exact projectPath_sort_of_ne rs h _
    | integer _ | character _ | float64 _ | float32 _ | decimal _ _ | boolean _ | unitValue | string _
    | listValue _ | bytesValue _ | mapValue _ _ | setValue _ | targetValue _ _ | add _ _ | measure _ _
    | neg _ | scale _ _ | app _ _ _ =>
      simp only [interpretPath]; exact projectPath_sort_of_ne rs h _
  termination_by structural t

  /-- 射影の列の欄の読みが値を持てば、その値は最外の欄の結果の sort の観測である。 -/
  theorem interpretPathSlot_sort_of_ne (r : FieldRef) (rs : List FieldRef) (xs : List (Option Term)) (i : Nat)
      (res : Option Observation) (h : interpretPathSlot ι η (r :: rs) xs i = some res) :
      ∃ o, res = some o ∧ o.sort = fieldPathLastResult (r :: rs) := by
    cases xs with
    | nil => simp [interpretPathSlot] at h
    | cons x xs =>
      cases x with
      | none =>
        cases i with
        | zero => simp [interpretPathSlot] at h
        | succ i =>
          simp only [interpretPathSlot] at h
          exact interpretPathSlot_sort_of_ne r rs xs i res h
      | some a =>
        cases i with
        | succ i =>
          simp only [interpretPathSlot] at h
          exact interpretPathSlot_sort_of_ne r rs xs i res h
        | zero =>
          simp only [interpretPathSlot, Option.some.injEq] at h
          subst h
          cases ha : a.interpret ι η with
          | none => exact ⟨_, rfl, Observation.default_sort _⟩
          | some x =>
            by_cases hx : x.sort = r.result
            · simp only [hx, ↓reduceIte]
              cases rs with
              | nil => exact ⟨x, by rw [interpretPath_nil, ha], hx⟩
              | cons r' rs' =>
                obtain ⟨o, ho, hos⟩ := interpretPath_sort_of_ne (r' :: rs') (by simp) a
                exact ⟨o, ho, by rw [hos]; rfl⟩
            · simp only [hx, ↓reduceIte]
              exact ⟨_, rfl, Observation.default_sort _⟩
  termination_by structural xs
end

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
