import Benitoite.Release.Refinement.SafeCheckErasureExamples

namespace RefinementCheckExchange
open Benitoite.Release.Refinement
open RefinementCheck

private def integer : Ty := .base .integer
private def positive : Ty := .refined integer (.lt (.integer 0) (.var 0))
private def bounded (n : Term) : Ty := .refined integer (.lt (.var 0) n)
private def four : Val := .const (.integer ⟨4, by decide⟩)
private def zero : Val := .const (.integer ⟨0, by decide⟩)
private def five : Val := .const (.integer ⟨5, by decide⟩)
private def three : Val := .const (.integer ⟨3, by decide⟩)
private def render (_ : Ty) : String := "Integer{x | 0 < x}"

theorem closed_ok :
    delta render "Refinement.check" [integer,positive] [] [] [four] =
      some (.val (ok positive four)) := by
  change some (run render integer positive four) = _
  rw [run_ok (t := integer) (u := positive) (v := four) rfl (by decide)]

theorem closed_error :
    delta render "Refinement.check" [integer,positive] [] [] [zero] =
      some (.val (rejected positive (render positive))) := by
  change some (run render integer positive zero) = _
  rw [run_rejected (by decide)]

theorem standard_closed_error :
    delta StandardModel.checkExpectedText "Refinement.check" [integer,positive] [] [] [zero] =
      some (.val (rejected positive "expected refinement")) := by
  change some (run StandardModel.checkExpectedText integer positive zero) = _
  rw [run_rejected (by decide)]
  rfl

theorem close_primitive :
    closeVal (Capture.empty.extendMany [five,zero,four])
      (.prim "Refinement.check" [integer,bounded (.var 3)] [] []) =
      .prim "Refinement.check" [integer,bounded (.integer 5)] [] [] := rfl

theorem close_value :
    closeVal (Capture.empty.extendMany [five,zero,four]) (.var 0) = four := rfl

theorem captured_ok :
    delta render "Refinement.check" [integer,bounded (.integer 5)] [] [] [four] =
      some (.val (ok (bounded (.integer 5)) four)) := by
  change some (run render integer (bounded (.integer 5)) four) = _
  rw [run_ok (t := integer) (u := bounded (.integer 5)) (v := four) rfl (by decide)]

theorem smaller_capture_error :
    closeVal (Capture.empty.extendMany [three,zero,four])
      (.prim "Refinement.check" [integer,bounded (.var 3)] [] []) =
      .prim "Refinement.check" [integer,bounded (.integer 3)] [] [] ∧
    delta render "Refinement.check" [integer,bounded (.integer 3)] [] [] [four] =
      some (.val (rejected (bounded (.integer 3)) (render (bounded (.integer 3))))) := by
  refine ⟨rfl,?_⟩
  change some (run render integer (bounded (.integer 3)) four) = _
  rw [run_rejected (by decide)]

private theorem bare_site : SafeCheckErasure.Site integer integer four where
  expectedWF := by simp [integer, Ty.WF]
  normalSource := rfl
  normalExpected := rfl
  core := rfl
  accepts := rfl
  stable := ⟨(by intro cap; exact ⟨rfl,rfl⟩),
    (by intro ν ρ; exact ⟨rfl,rfl⟩),
    (by intro c ts es; exact ⟨rfl,rfl⟩),
    (by intro ρ; exact ⟨rfl,rfl⟩)⟩

theorem bare_erased :
    SafeCheckErasure.erase (CheckErasure.call integer integer four) = .ret (ok integer four) := by
  simp [CheckErasure.call, SafeCheckErasure.erase, PublicNames.checkName, bare_site]

private theorem positive_site : SafeCheckErasure.Site integer positive four where
  expectedWF := by simp [positive, integer, Ty.WF, Pred.WF, Pred.VarsIn, Term.VarsIn, Ty.NotContCore, Ty.core]
  normalSource := rfl
  normalExpected := rfl
  core := rfl
  accepts := by decide
  stable := ⟨(by intro cap; exact ⟨rfl,rfl⟩),
    (by intro ν ρ; exact ⟨rfl,rfl⟩),
    (by intro c ts es; exact ⟨rfl,rfl⟩),
    (by intro ρ; exact ⟨rfl,rfl⟩)⟩

theorem positive_erased :
    SafeCheckErasure.erase (CheckErasure.call integer positive four) = .ret (ok positive four) := by
  simp [CheckErasure.call, SafeCheckErasure.erase, PublicNames.checkName, positive_site]

theorem failed_retained :
    SafeCheckErasure.erase (CheckErasure.call integer positive zero) =
      CheckErasure.call integer positive zero := by
  have h : ¬ SafeCheckErasure.Site integer positive zero := by
    intro site
    have no : accepts zero positive = false := by decide
    have accepted := site.accepts
    rw [no] at accepted
    cases accepted
  simp [CheckErasure.call, SafeCheckErasure.erase, PublicNames.checkName, h]

theorem bare_lambda_result :
    ((Closure.pure (.ret (ok integer (.var 0)))).apply [four]).view =
      .ret (ok integer four) := rfl

end RefinementCheckExchange
