import Benitoite.Release.Refinement.Surface.CheckProgramSound
import Benitoite.Release.Refinement.Surface.CheckAcceptBase
import Benitoite.Release.Refinement.Surface.ReflectBody

/-! 型付けの検査と、全本体の必須の判定の受理と、`@reflect` の宣言の検査を行う入口。 -/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckAccept
open CheckTables CheckDeclarations ScopeAccept

inductive EntryError where
  | typing (error : Check.Error)
  | cover (key : Benitoite.Interval.OperationKey) (reason : CoverFailure)
  deriving Repr

/-- `@reflect` の検査（宣言の検査 `Program.reflectDeclsOkFor`、整数のパターンを除いた網羅
`Program.reflectCoverageOk`、本体から作る定義の表の検査 `Program.reflectTableOk`）に通らないときの型付けの拒否。 -/
def reflectDeclarationsError : Check.Error :=
  { path := [], reason := "@reflect declarations rejected" }

/-- 型付けに成功した同じプログラムの全本体で、必須の判定の範囲を受理し、`@reflect` の宣言を検査する。 -/
def checkProgramAccepted (q : Check.Input) (A : AcceptInput) (p : Program) : Except EntryError Unit :=
  match checkProgram q p with
  | .error error => .error (.typing error)
  | .ok () => match acceptProgram A q p with
    | .error (key, reason) => .error (.cover key reason)
    | .ok () => if p.reflectAcceptOk q then .ok () else .error (.typing reflectDeclarationsError)

private theorem checkProgramAccepted_ok_all {q A p} (h : checkProgramAccepted q A p = .ok ()) :
    checkProgram q p = .ok () ∧ acceptProgram A q p = .ok () ∧ p.reflectAcceptOk q = true := by
  unfold checkProgramAccepted at h
  split at h
  · cases h
  · next hc =>
    split at h
    · cases h
    · next ha =>
      split at h
      · next hr => exact ⟨hc, ha, hr⟩
      · cases h

theorem checkProgramAccepted_ok {q A p} (h : checkProgramAccepted q A p = .ok ()) :
    checkProgram q p = .ok () ∧ acceptProgram A q p = .ok () :=
  ⟨(checkProgramAccepted_ok_all h).1, (checkProgramAccepted_ok_all h).2.1⟩

/-- 入口の成功は `@reflect` の検査の成功を含む。 -/
theorem checkProgramAccepted_reflect_entry {q A p} (h : checkProgramAccepted q A p = .ok ()) :
    p.reflectEntryOk q = true := Program.reflectEntryOk_of_accept (checkProgramAccepted_ok_all h).2.2

/-- 入口の成功は、本体から作る定義の表の検査の成功を含む。 -/
theorem checkProgramAccepted_reflect_table {q A p} (h : checkProgramAccepted q A p = .ok ()) :
    p.reflectTableOk q = true := (Bool.and_eq_true_iff.mp (checkProgramAccepted_ok_all h).2.2).2

/-- 入口の成功は `@reflect` の宣言の検査の成功を含む。 -/
theorem checkProgramAccepted_reflect {q A p} (h : checkProgramAccepted q A p = .ok ()) :
    p.reflectDeclsOkFor q = true := Program.reflectDeclsOkFor_of_entry (checkProgramAccepted_reflect_entry h)

/-- `@reflect` の宣言の検査に通らないプログラムを、入口は断る。 -/
theorem checkProgramAccepted_reflect_error {q A p} (h : p.reflectDeclsOkFor q = false) :
    checkProgramAccepted q A p ≠ .ok () := fun hok => by
  rw [checkProgramAccepted_reflect hok] at h
  cases h

/-- 型付けと必須の判定に通ったプログラムが `@reflect` の検査（`Program.reflectAcceptOk`）に通らなければ、入口は
その拒否を返す（型付けや必須の判定の拒否と区別できる）。 -/
theorem checkProgramAccepted_accept_rejected {q A p} (hc : checkProgram q p = .ok ())
    (ha : acceptProgram A q p = .ok ()) (hr : p.reflectAcceptOk q = false) :
    checkProgramAccepted q A p = .error (.typing reflectDeclarationsError) := by
  unfold checkProgramAccepted
  rw [hc]
  simp only
  rw [ha]
  simp only [hr]
  rfl

/-- 宣言の検査と網羅（`Program.reflectEntryOk`）が偽の場合の同じ拒否。 -/
theorem checkProgramAccepted_reflect_rejected {q A p} (hc : checkProgram q p = .ok ())
    (ha : acceptProgram A q p = .ok ()) (hr : p.reflectEntryOk q = false) :
    checkProgramAccepted q A p = .error (.typing reflectDeclarationsError) :=
  checkProgramAccepted_accept_rejected hc ha (by simp [Program.reflectAcceptOk, hr])

/-- 本体から作る定義の表の検査が偽の場合の同じ拒否。 -/
theorem checkProgramAccepted_table_rejected {q A p} (hc : checkProgram q p = .ok ())
    (ha : acceptProgram A q p = .ok ()) (hr : p.reflectTableOk q = false) :
    checkProgramAccepted q A p = .error (.typing reflectDeclarationsError) :=
  checkProgramAccepted_accept_rejected hc ha (by simp [Program.reflectAcceptOk, hr])

/-- 宣言の検査が偽の場合の同じ拒否。 -/
theorem checkProgramAccepted_declarations_rejected {q A p} (hc : checkProgram q p = .ok ())
    (ha : acceptProgram A q p = .ok ()) (hr : p.reflectDeclsOkFor q = false) :
    checkProgramAccepted q A p = .error (.typing reflectDeclarationsError) :=
  checkProgramAccepted_reflect_rejected hc ha (Program.reflectEntryOk_of_decls hr)

/-- 受理の入口も、型付けの unknown を本体の実際の打ち切りまで追跡できる。 -/
theorem checkProgramAccepted_unknown {q A p error}
    (h : checkProgramAccepted q A p = .error (.typing error)) (hu : error.kind = .unknown) :
    CheckTables.ProgramStopped (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program := by
  unfold checkProgramAccepted at h
  cases hc : checkProgram q p with
  | error err =>
    simp only [hc, Except.error.injEq, EntryError.typing.injEq] at h
    exact CheckTables.checkProgram_unknown (h ▸ hc) hu
  | ok value =>
    cases value
    simp only [hc] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.error.injEq, EntryError.typing.injEq] at h
        subst h
        simp [reflectDeclarationsError] at hu

/-- 全プログラムでの型付けと必須の判定の受理を、同じ入口の成功から得る。 -/
theorem checkProgramAccepted_sound {q : Check.Input} {A : AcceptInput} {p : Program}
    (hq : (CheckPreparation.prepare q p).input.Sound) (hn : CheckTables.NamesComplete (CheckPreparation.prepare q p).input (CheckPreparation.prepare q p).program)
    (hd : ∀ n d, (CheckPreparation.prepare q p).program.defs n = some d → DefSupport (CheckPreparation.prepare q p).input d)
    (hi : ∀ n id, (CheckPreparation.prepare q p).program.impls n = some id → ImplSupport (CheckPreparation.prepare q p).input id)
    (him : ∀ n id, (CheckPreparation.prepare q p).program.impls n = some id → ImplNamesComplete (CheckPreparation.prepare q p).input id)
    (hext : Extends (CheckPreparation.prepare q p).input.D (CheckPreparation.prepare q p).program.declarations) (ha : NamesComplete q p)
    (h : checkProgramAccepted q A p = .ok ()) : CheckedUnder (CheckPreparation.prepare q p).program (CheckPreparation.prepare q p).input ∧ Accepted A q p := by
  obtain ⟨hc, haccept⟩ := checkProgramAccepted_ok h
  exact ⟨checkProgram_sound hq hn hd hi him hext hc, acceptProgram_sound ha haccept⟩

/-- 宣言の補完が不要なとき、自身の表の下での型付けと受理を同時に得る。 -/
theorem checkProgramAccepted_empty {q : Check.Input} {A : AcceptInput} {p : Program}
    (hq : (CheckPreparation.prepare q p).input.Sound) (hn : CheckTables.NamesComplete (CheckPreparation.prepare q p).input (CheckPreparation.prepare q p).program)
    (hd : ∀ n d, (CheckPreparation.prepare q p).program.defs n = some d → DefSupport (CheckPreparation.prepare q p).input d)
    (hi : ∀ n id, (CheckPreparation.prepare q p).program.impls n = some id → ImplSupport (CheckPreparation.prepare q p).input id)
    (him : ∀ n id, (CheckPreparation.prepare q p).program.impls n = some id → ImplNamesComplete (CheckPreparation.prepare q p).input id)
    (hD : (CheckPreparation.prepare q p).input.D = (CheckPreparation.prepare q p).program.declarations) (ha : NamesComplete q p)
    (h : checkProgramAccepted q A p = .ok ()) : (CheckPreparation.prepare q p).program.WellTyped (CheckPreparation.prepare q p).input.B (CheckPreparation.prepare q p).input.opPrim ∧ Accepted A q p := by
  obtain ⟨hc, haccept⟩ := checkProgramAccepted_ok h
  exact ⟨checkProgram_empty hq hn hd hi him hD hc, acceptProgram_sound ha haccept⟩

/-- `decreases` も既定の measure の選択も無い再帰の関数 `spin`（`@reflect function spin(n: Integer) -> Integer` の
`return spin(n: n)`）を、入口は選択の無い全ての入力の下で断る。表から除くだけでなく、入口が `.error` を返す。 -/
example (q : Check.Input) (A : AcceptInput) (hc : q.reflectMeasures "spin" = none) :
    checkProgramAccepted q A ReflectDeclarationsExamples.spinProgram ≠ .ok () :=
  checkProgramAccepted_reflect_error (ReflectDeclarationsExamples.spin_declarations_fail _ _ _ hc _)

end Benitoite.Release.Refinement.Surface.CheckAccept
