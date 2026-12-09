import Benitoite.Release.Refinement.RefinementCheck
import Benitoite.Release.Refinement.RangeScopeBasic
import Benitoite.Release.Refinement.RangeResponse

/-! # 一般の篩検査の実返却の範囲閉性 -/
namespace Benitoite.Release.Refinement.RefinementCheck
noncomputable section

theorem errorValue_rangesScoped (expected : String) : (errorValue expected).RangesScoped 0 := by
  simp [errorValue,Val.RangesScoped,Val.RangesScopedList]

theorem ok_rangesScoped {u v} (hu : u.RangesScoped 0) (hv : v.RangesScoped 0) :
    (ok u v).RangesScoped 0 := by
  refine ⟨?_,hv,trivial⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hu
  · cases List.mem_singleton.mp ht
    trivial

theorem rejected_rangesScoped {u} (hu : u.RangesScoped 0) (expected : String) :
    (rejected u expected).RangesScoped 0 := by
  refine ⟨?_,errorValue_rangesScoped expected,trivial⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hu
  · cases List.mem_singleton.mp ht
    trivial

theorem run_rangesClosed (render : Ty → String) (t : Ty) {u v}
    (hu : u.RangesScoped 0) (hv : v.RangesScoped 0) : (run render t u v).RangesClosed := by
  unfold run
  split
  · exact ok_rangesScoped hu hv
  · exact rejected_rangesScoped hu _

theorem delta_rangesClosed {render b ts es rs ws out}
    (ht : ∀ t ∈ ts, t.RangesScoped 0) (hw : Val.RangesScopedList 0 ws)
    (h : delta render b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  · split at h
    · rename_i t u v
      cases h
      exact run_rangesClosed _ _ (ht _ (by simp)) hw.1
    · cases h
  · cases h

end
end Benitoite.Release.Refinement.RefinementCheck
