import Benitoite.Release.Refinement.StandardCollections
import Benitoite.Release.Refinement.RangeResponse
import Benitoite.Release.Refinement.RangeScopeBasic

/-! # 有限列の長さ・挿入・並べ替えの実応答の範囲閉性 -/
namespace Benitoite.Release.Refinement.StandardCollections
noncomputable section

theorem countReply_rangesClosed (n : Nat) : (countReply n).RangesClosed := by
  unfold countReply
  split <;> trivial

/-- 長さの正常応答は定数であり、入力の注釈を返却値へ複製しない。 -/
theorem lengthDelta_rangesClosed {name ts es rs ws out}
    (h : lengthDelta name ts es rs ws = some out) : out.RangesClosed := by
  unfold lengthDelta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h <;> first | exact countReply_rangesClosed _ | trivial

theorem insertDelta_rangesClosed {name ts es rs ws out}
    (hw : Val.RangesScopedList 0 ws)
    (h : insertDelta name ts es rs ws = some out) : out.RangesClosed := by
  unfold insertDelta at h
  split at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals cases h
  all_goals first
    | exact ⟨hw.2.1,hw.1⟩
    | exact Val.RangesScopedList.append hw.1 ⟨hw.2.1,trivial⟩

theorem sequenceDelta_rangesClosed {name ts es rs ws out}
    (hw : Val.RangesScopedList 0 ws)
    (h : sequenceDelta name ts es rs ws = some out) : out.RangesClosed := by
  unfold sequenceDelta at h
  split at h
  all_goals simp_all
  all_goals cases h
  all_goals first
    | exact Val.RangesScopedList.append hw.1 hw.2.1
    | exact Val.rangesScopedList_iff.mpr (fun v hv => Val.RangesScopedList.mem hw.1 (List.mem_reverse.mp hv))

end
end Benitoite.Release.Refinement.StandardCollections
