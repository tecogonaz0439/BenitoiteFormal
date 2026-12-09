import Benitoite.Release.Refinement.StandardModelSignatures
import Benitoite.Release.Refinement.RangeBuiltinResponses
import Benitoite.Release.Refinement.RangeScopeBasic
import Benitoite.Release.Refinement.RangeListResponses
import Benitoite.Release.Refinement.RangeCollectionResponses

/-! # コレクションの実プロバイダの範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

private theorem replace_rangesScoped {source : List StandardCollections.MapEntry}
    {ys : List Val} {output : List StandardCollections.MapEntry}
    (keys : ∀ e ∈ source, e.key.RangesScoped 0)
    (values : Val.RangesScopedList 0 ys)
    (h : StandardMapReplaceValues.replace source ys = some output) :
    ∀ e ∈ output, e.key.RangesScoped 0 ∧ e.value.RangesScoped 0 := by
  induction source generalizing ys output with
  | nil =>
    cases ys with
    | nil => cases Option.some.inj h; simp
    | cons y ys => simp [StandardMapReplaceValues.replace] at h
  | cons e source ih =>
    cases ys with
    | nil => simp [StandardMapReplaceValues.replace] at h
    | cons y ys =>
      obtain ⟨rest, hr, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨keys e List.mem_cons_self, values.1⟩
      · exact ih (fun x hx => keys x (List.mem_cons_of_mem _ hx)) values.2 hr entry he

/-- 値だけを置き換える実補助δも、元の鍵と置換値の範囲閉性を保つ。 -/
theorem StandardMapReplaceValues.delta_rangesClosed {cs name ts es rs ws out}
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (hw : Val.RangesScopedList 0 ws)
    (h : StandardMapReplaceValues.delta cs name ts es rs ws = some out) :
    out.RangesClosed := by
  unfold StandardMapReplaceValues.delta at h
  split at h
  next a middle b ks vs ys =>
    obtain ⟨source, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨output, hr, h⟩ := Option.bind_eq_some_iff.mp h
    have good := replace_rangesScoped
      (fun e he => hw.1.1.mem (StandardCollections.normalized_map_members hn e he).1)
      hw.2.1 hr
    apply StandardCollections.mapDelta_rangesClosed (ws := [.list (StandardMapReplaceValues.pairs a b output)])
      (fun t ht' => ht t (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht' ⊢
        rcases ht' with rfl | rfl <;> simp)) _ h
    constructor
    · apply Val.rangesScopedList_iff.mpr
      intro v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact ⟨by simpa using And.intro (ht a (by simp)) (ht b (by simp)),
        (good e he).1, (good e he).2, True.intro⟩
    · trivial
  next => simp at h

/-- 精密なコレクション表の実δは、選択された実装の範囲閉性を継承する。 -/
theorem StandardModel.precisionProvider_delta_rangesClosed :
    DeltaRangesClosed StandardModel.precisionProvider.delta := by
  intro name ts es rs ws out ht he hw h
  change (if name = "%Map.replaceValues" ∨ name = "Map.replaceValues" then
    StandardMapReplaceValues.delta StandardModel.constructorNames "%Map.replaceValues" ts es rs ws
    else if name = "Map.fromList" ∨ name = "Map.toList" then
      StandardCollections.mapDelta StandardModel.constructorNames name ts es rs ws
    else StandardCollections.setDelta StandardModel.constructorNames name ts es rs ws) = some out at h
  split at h
  · exact StandardMapReplaceValues.delta_rangesClosed ht hw h
  · split at h
    · exact StandardCollections.mapDelta_rangesClosed ht hw h
    · exact StandardCollections.setDelta_rangesClosed ht hw h

/-- 通常のMap/Set表も、選択された実δの範囲閉性を継承する。 -/
theorem StandardModel.collectionProvider_delta_rangesClosed :
    DeltaRangesClosed StandardModel.collectionProvider.delta := by
  intro name ts es rs ws out ht he hw h
  change (if name.startsWith "Map." then
    StandardCollections.mapDelta StandardModel.constructorNames name ts es rs ws
    else StandardCollections.setDelta StandardModel.constructorNames name ts es rs ws) = some out at h
  split at h
  · exact StandardCollections.mapDelta_rangesClosed ht hw h
  · exact StandardCollections.setDelta_rangesClosed ht hw h

/-- 先頭・末尾・結合の元の実表は、各リストδの範囲閉性を継承する。 -/
theorem StandardHeadTail.builtins_delta_rangesClosed :
    DeltaRangesClosed StandardHeadTail.builtins.delta := by
  intro name ts es rs ws out ht he hw h
  change (if name = "List.head" then
    StandardListRemainingResponse.delta .head name ts es rs ws
    else if name = "List.tail" then
      StandardListRemainingResponse.delta .tail name ts es rs ws
    else StandardCollections.insertDelta name ts es rs ws) = some out at h
  split at h
  · exact StandardListRemainingResponse.delta_rangesClosed .head ht hw h
  · split at h
    · exact StandardListRemainingResponse.delta_rangesClosed .tail ht hw h
    · exact StandardCollections.insertDelta_rangesClosed hw h

end
end Benitoite.Release.Refinement
