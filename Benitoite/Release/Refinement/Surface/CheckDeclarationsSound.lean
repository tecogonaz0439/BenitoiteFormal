import Benitoite.Release.Refinement.Surface.CheckDeclarations
import Benitoite.Release.Refinement.Surface.CheckSound

/-! 関数・実装の検査の成功は、表層の定義の型付けと実名の契約を導く。 -/
namespace Benitoite.Release.Refinement.Surface.CheckDeclarations

private theorem bodyChecker_sound : BlockCheckerSound bodyChecker := by
  intro q rows C Γ Φ path body a e hq hΓ hb ha he h
  cases hs : (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | error err => simp only [bodyChecker, bodyResult, hs, Except.toBool] at h; cases h
  | ok result =>
    have hc : Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
        (CheckFinite.guide q.formation.atoms result.guide) = true := by
      by_cases hc : Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
          (CheckFinite.guide q.formation.atoms result.guide) = true
      · exact hc
      · simp [bodyChecker, bodyResult, hs, hc, Except.toBool] at h
    exact Check.checkBlockAt_sound hq (by intro i k h; cases i <;> cases h)
      hΓ ha hb ha he (CheckFinite.guide_support _ _) hc

theorem checkDef_sound {q path d} (hq : q.Sound) (hd : DefSupport q d)
    (hc : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (h : checkDef q path d = .ok ()) : d.WellTyped q.D q.B q.opPrim := by
  by_cases hk : d.rangeParams = [] ∧ RangeClauseSource.block d.body = false
  · exact checkDefWith_sound (q := definitionInput q d) bodyChecker_sound
      (hq.withDefReading (d.proofSteps.getD q.proofSteps) _) ⟨hd.signature, definitionInput_blockSupport.mpr hd.body⟩ (checkDef_ok hk.1 hk.2 h)
  · unfold checkDef at h
    generalize hv : Check.require path "proof step limit must be positive" _ = guard at h
    cases guard with
    | error err => simp only [Except.bind] at h; cases h
    | ok value =>
      exact CheckOpenDeclarations.checkDef_sound hq hd hc
        (by simpa only [Except.bind, hk, ite_false] using h)

/-- 範囲のない関数では、元の健全性の条件だけで同じ結論を得る。 -/
theorem checkDef_no_ranges_sound {q path d} (hq : q.Sound) (hd : DefSupport q d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (h : checkDef q path d = .ok ()) : d.WellTyped q.D q.B q.opPrim :=
  checkDefWith_sound (q := definitionInput q d) bodyChecker_sound
    (hq.withDefReading (d.proofSteps.getD q.proofSteps) _) ⟨hd.signature, definitionInput_blockSupport.mpr hd.body⟩ (checkDef_ok hk hb h)

private theorem methodBodyTel_open_sound {q rows C Γ Φ path t body}
    (hk : ¬ (q.formation.rangeKinds = [] ∧ RangeClauseSource.block body = false)) (hq : q.Sound)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ)
    (ht : t.Support (· ∈ q.formation.atoms)) (hb : Check.BlockSupport q body)
    (h : checkBodyTel methodBodyChecker q rows C Γ Φ path t body = true) :
    OpenSurface.BodyTy q.D q.B q.formation.rangeKinds q.opPrim (CheckAdmissible.NoFailCtxOf rows) C Γ Φ t body := by
  cases t with
  | done a e =>
    have hc : methodBodyResult q rows C Γ Φ path body a e = .ok () := by
      cases hr : methodBodyResult q rows C Γ Φ path body a e with
      | error err => simp only [checkBodyTel, methodBodyChecker, hr, Except.toBool, Bool.false_eq_true] at h
      | ok value => cases value; rfl
    simp only [methodBodyResult, hk, ite_false] at hc
    cases hg : Check.require path "constructor annotations contain free ranges" (CheckOpen.constructorsClosed q) with
    | error err => simp only [hg, Except.bind] at hc; cases hc
    | ok value =>
      have hclosed : CheckOpen.constructorsClosed q = true := by
        unfold Check.require at hg
        split at hg
        · assumption
        · cases hg
      exact .done (CheckOpenDeclarations.bodyResult_sound ⟨hq, hcomplete, hclosed⟩ hΓ hb ht.1 ht.2
        (by simpa only [hg, Except.bind] using hc))
  | param n a rest => exact .param (methodBodyTel_open_sound hk hq hcomplete (hΓ.extend ht.1) ht.2 hb h)

private theorem methodBodyTel_sound : RangeBodyCheckerSound methodBodyChecker := by
  intro q rows C Γ Φ path t body hq hcomplete hΓ ht hb h
  by_cases hk : q.formation.rangeKinds = [] ∧ RangeClauseSource.block body = false
  · have hc : checkBodyTel bodyChecker q rows C Γ Φ path t body = true := by
      rw [← checkBodyTel_congr (f := methodBodyChecker) (g := bodyChecker)
        (fun Γ Φ a e => by simp only [methodBodyChecker, methodBodyResult, hk.1, hk.2, and_self, ite_true, bodyChecker]) t Γ Φ]
      exact h
    rw [hk.1]
    exact (checkBodyTel_sound bodyChecker_sound hq hΓ ht hb hc).toBodyTyR
  · exact BodyTyR.of_open (methodBodyTel_open_sound hk hq hcomplete hΓ ht hb h)

theorem checkImpl_sound {q i path id views} (hq : q.Sound) (hi : ImplSupport q id)
    (hn : ImplNamesComplete q id)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (h : checkImpl q i path id views = .ok ()) : id.WellTyped q.D q.B q.opPrim views :=
  checkImplWith_ranges_sound methodBodyTel_sound hq hi hn hcomplete (checkImpl_ranges_ok h)

/-- 空種類の実装は、従来の閉じた検査の条件だけから型付ける。 -/
theorem checkImpl_no_ranges_sound {q i path id views} (hq : q.Sound) (hi : ImplSupport q id)
    (hn : ImplNamesComplete q id)
    (hk : ∀ cd, q.D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms → ms.rkinds = [])
    (hik : id.rparams = [])
    (hb : ∀ m body, id.methods m = some body → RangeClauseSource.block body = false)
    (h : checkImpl q i path id views = .ok ()) : id.WellTyped q.D q.B q.opPrim views :=
  checkImplWith_sound bodyChecker_sound hq hi hn hk hik (checkImpl_ok hk hik hb h)

theorem checkImpl_contracts {q i path id views} (hn : ImplNamesComplete q id)
    (h : checkImpl q i path id views = .ok ()) : ContractsMatch q i id :=
  checkImplWith_contracts hn (checkImpl_ranges_ok h)

end Benitoite.Release.Refinement.Surface.CheckDeclarations
