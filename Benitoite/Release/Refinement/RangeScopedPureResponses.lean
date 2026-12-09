import Benitoite.Release.Refinement.ScopeResponse
import Benitoite.Release.Refinement.RangeScopeGround
import Benitoite.Release.Refinement.RangeResponse

/-! # 範囲付きの純粋な実応答の範囲閉性 -/
namespace Benitoite.Release.Refinement
noncomputable section

namespace ScopeDelta

theorem resultValue_rangesScoped {a e v} (ok : Bool)
    (ha : a.RangesScoped 0) (he : e.RangesScoped 0) (hv : v.RangesScoped 0) :
    (resultValue ok a e v).RangesScoped 0 := by
  refine ⟨?_,hv,trivial⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ha
  · cases List.mem_singleton.mp ht
    exact he

theorem errorValue_rangesScoped (pattern target : String) (lo hi port : Integer64Value)
    (err : Checked.Scope.ScopeError) (reason : String := text.PATH_PATTERN) :
    (errorValue pattern target lo hi port err reason).RangesScoped 0 := by
  cases err <;> simp [errorValue,Val.RangesScoped,Val.RangesScopedList]

theorem ok_rangesClosed {r v} (hv : v.RangesScoped 0) : (ok r v).RangesClosed :=
  resultValue_rangesScoped true trivial trivial hv

theorem error_rangesClosed {r v} (hv : v.RangesScoped 0) : (error r v).RangesClosed :=
  resultValue_rangesScoped false trivial trivial hv

theorem invalidTarget_rangesScoped (raw reason : String) :
    (invalidTarget raw reason).RangesScoped 0 := by
  simp [invalidTarget,Val.RangesScoped,Val.RangesScopedList]

theorem invalidPattern_rangesScoped (raw : String) (reason : String := text.PATH_PATTERN) :
    (invalidPattern raw reason).RangesScoped 0 := errorValue_rangesScoped _ _ _ _ _ _ _

theorem staticError_rangesScoped (pattern target : String)
    (p : Scope.Domain.PathPattern) (t : Scope.Domain.Word) :
    (staticError pattern target p t).RangesScoped 0 := errorValue_rangesScoped _ _ _ _ _ _

theorem run_rangesClosed (r : RangeExpr) (ws : List Val) :
    (run r ws).RangesClosed := by
  unfold run
  repeat' split
  all_goals first
    | exact error_rangesClosed (invalidPattern_rangesScoped _)
    | exact error_rangesClosed (invalidTarget_rangesScoped _ _)
    | exact error_rangesClosed (errorValue_rangesScoped _ _ _ _ _ _)
    | exact error_rangesClosed (staticError_rangesScoped _ _ _ _)
    | exact ok_rangesClosed trivial

theorem delta_rangesClosed {b ts es rs ws out}
    (h : delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  repeat' split at h
  all_goals cases h
  all_goals exact run_rangesClosed _ _

theorem pathValueRun_rangesClosed (ws : List Val) : (pathValueRun ws).RangesClosed := by
  unfold pathValueRun
  repeat' split
  all_goals trivial

theorem widenRun_rangesClosed {ws : List Val} (hws : Val.RangesScopedList 0 ws) :
    (widenRun ws).RangesClosed := by
  unfold widenRun
  split
  · exact hws.1
  · trivial

theorem valueDelta_rangesClosed {b ts es rs ws out}
    (hws : Val.RangesScopedList 0 ws) (h : valueDelta b ts es rs ws = some out) :
    out.RangesClosed := by
  unfold valueDelta at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact pathValueRun_rangesClosed _
    | exact widenRun_rangesClosed hws

end ScopeDelta

namespace RequestDelta

theorem invalidUrl_rangesScoped : invalidUrl.RangesScoped 0 := by
  simp [invalidUrl,Val.RangesScoped,Val.RangesScopedList]

theorem scopeError_rangesScoped {v} (hv : v.RangesScoped 0) :
    (scopeError v).RangesScoped 0 := by
  refine ⟨?_,hv,trivial⟩
  intro t ht
  cases ht

theorem ok_rangesClosed {r v} (hv : v.RangesScoped 0) : (ok r v).RangesClosed :=
  ScopeDelta.resultValue_rangesScoped true trivial trivial hv

theorem error_rangesClosed {r v} (hv : v.RangesScoped 0) : (error r v).RangesClosed :=
  ScopeDelta.resultValue_rangesScoped false trivial trivial hv

private theorem checkedRequest_rangesScoped {target req}
    (hg : groundVal req = true) : (Val.checkedRequest target req).RangesScoped 0 := by
  change req.RangesScoped 0
  exact groundVal_rangesScoped hg

theorem run_rangesClosed (r : RangeExpr) (ws : List Val) :
    (run r ws).RangesClosed := by
  unfold run
  repeat' split
  all_goals first
    | exact error_rangesClosed invalidUrl_rangesScoped
    | exact error_rangesClosed (scopeError_rangesScoped (ScopeDelta.invalidPattern_rangesScoped _ _))
    | exact error_rangesClosed (scopeError_rangesScoped (ScopeDelta.invalidTarget_rangesScoped _ _))
    | exact error_rangesClosed (scopeError_rangesScoped (ScopeDelta.errorValue_rangesScoped _ _ _ _ _ _))
    | exact ok_rangesClosed (checkedRequest_rangesScoped (by assumption))
    | exact error_rangesClosed (scopeError_rangesScoped (RequestDelta.staticError_rangesScoped _ _ _ _ _ _ _))
    | (apply error_rangesClosed; apply scopeError_rangesScoped
       first
       | exact ScopeDelta.errorValue_rangesScoped _ _ _ _ _ _
       | (cases (show Scope.Domain.Range from by assumption)
          
          all_goals first
            | exact ScopeDelta.errorValue_rangesScoped _ _ _ _ _ _
            | (split <;> exact ScopeDelta.errorValue_rangesScoped _ _ _ _ _ _)))

theorem delta_rangesClosed {b ts es rs ws out}
    (h : delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  split at h
  · repeat' split at h
    all_goals cases h
    all_goals exact run_rangesClosed _ _
  · exact ScopeDelta.delta_rangesClosed h

end RequestDelta

private theorem defaultRequest_rangesScoped :
    (embedVal Benitoite.Release.ModelHttp.defaultRequest).RangesScoped 0 := by
  simp [Benitoite.Release.ModelHttp.defaultRequest,embedVal,embedVals,
    Val.RangesScoped,Val.RangesScopedList]

theorem ModelHttp.valueRun_rangesClosed (ws : List Val) : (ModelHttp.valueRun ws).RangesClosed := by
  unfold ModelHttp.valueRun
  repeat' split
  all_goals first
    | exact groundVal_rangesScoped (by assumption)
    | exact defaultRequest_rangesScoped

theorem RequestDelta.valueDelta_rangesClosed {b ts es rs ws out}
    (hws : Val.RangesScopedList 0 ws) (h : RequestDelta.valueDelta b ts es rs ws = some out) :
    out.RangesClosed := by
  unfold RequestDelta.valueDelta at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact ModelHttp.valueRun_rangesClosed _
    | exact ScopeDelta.widenRun_rangesClosed hws

/-- 実装した七つの純粋応答の同じ返却値について、型注釈と保存要求の範囲閉性を保つ。 -/
theorem ScopeResponse.delta_rangesClosed {b ts es rs ws out}
    (hts : ∀ a ∈ ts, a.RangesScoped 0) (hws : Val.RangesScopedList 0 ws)
    (h : ScopeResponse.delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold ScopeResponse.delta at h
  split at h
  · exact ScopeDelta.delta_rangesClosed h
  · split at h
    · exact RequestDelta.delta_rangesClosed h
    · split at h
      · exact ScopeDelta.valueDelta_rangesClosed hws h
      · split at h
        · exact RequestDelta.valueDelta_rangesClosed hws h
        · split at h
          · exact AtDelta.delta_rangesClosed h
          · cases h

end
end Benitoite.Release.Refinement
