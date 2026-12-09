import Benitoite.Release.Refinement.StandardListRemainingResponse
import Benitoite.Release.Refinement.RangePureResults

/-! # リストの通常応答の範囲閉性 -/
namespace Benitoite.Release.Refinement.StandardListRemainingResponse
noncomputable section
open StandardCollections

/-- Option の注釈と、存在する保持値の両方から範囲閉性を得る。 -/
theorem optionValue_rangesScoped {a : Ty} (ha : a.RangesScoped 0) (value : Option Val)
    (hv : ∀ v, value = some v → v.RangesScoped 0) :
    (optionValue a value).RangesScoped 0 := by
  have types : ∀ t ∈ [a], t.RangesScoped 0 := by
    intro t ht
    cases List.mem_singleton.mp ht
    exact ha
  cases value with
  | none => exact ⟨types, trivial⟩
  | some v => exact ⟨types, hv v rfl, trivial⟩

 theorem head_rangesScoped {xs : List Val} (hw : Val.RangesScopedList 0 xs) :
    ∀ v, xs.head? = some v → v.RangesScoped 0 := by
  cases xs with
  | nil => intro v h; cases h
  | cons x xs =>
    intro v h
    cases Option.some.inj h
    exact hw.1

 theorem tail_rangesScoped {xs : List Val} (hw : Val.RangesScopedList 0 xs) :
    ∀ v, tail? xs = some v → v.RangesScoped 0 := by
  cases xs with
  | nil => intro v h; cases h
  | cons x xs =>
    intro v h
    cases Option.some.inj h
    exact hw.2

 theorem at_rangesScoped {xs : List Val} (hw : Val.RangesScopedList 0 xs)
    (n : Benitoite.Release.Integer64Value) :
    ∀ v, at? xs n = some v → v.RangesScoped 0 := by
  intro v h
  unfold at? at h
  split at h
  · exact hw.mem (List.mem_of_getElem? h)
  · cases h

 theorem sortReply_rangesClosed {xs : List Val} (hw : Val.RangesScopedList 0 xs) :
    (sortReply xs).RangesClosed := by
  unfold sortReply
  split
  · exact Val.rangesScopedList_iff.mpr
      (fun v hv => hw.mem ((List.mergeSort_perm xs sortLE).mem_iff.mp hv))
  · trivial

 theorem containsReply_rangesClosed (xs : List Val) (x : Val) :
    (containsReply xs x).RangesClosed := by
  unfold containsReply
  split <;> trivial

 theorem rangeReply_rangesClosed (start stop : Benitoite.Release.Integer64Value) :
    (rangeReply start stop).RangesClosed :=
  StandardPureResults.reply_rangesClosed (.list .integer) (rangePayload start stop)

/-- 型注釈と実引数が閉じていれば、通常リストの実際の応答も閉じる。 -/
theorem delta_rangesClosed (api : API) {b ts es rs ws out}
    (ht : ∀ a ∈ ts, a.RangesScoped 0) (hw : Val.RangesScopedList 0 ws)
    (h : delta api b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h
  all_goals first
    | exact optionValue_rangesScoped ht _ (head_rangesScoped hw.1)
    | exact optionValue_rangesScoped (a := .list _) ht _ (tail_rangesScoped hw.1)
    | exact optionValue_rangesScoped ht _ (at_rangesScoped hw.1 _)
    | exact sortReply_rangesClosed hw.1
    | exact containsReply_rangesClosed _ _
    | exact Val.rangesScopedList_iff.mpr
        (fun v hv => hw.1.mem (List.mem_of_mem_take hv))
    | exact Val.rangesScopedList_iff.mpr
        (fun v hv => hw.1.mem (List.mem_of_mem_drop hv))

/-- 整数列は共通の閉じた符号化だけで構成される。 -/
theorem rangeDelta_rangesClosed {b ts es rs ws out}
    (h : rangeDelta b ts es rs ws = some out) : out.RangesClosed := by
  unfold rangeDelta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h
  all_goals exact rangeReply_rangesClosed _ _

end
end Benitoite.Release.Refinement.StandardListRemainingResponse
