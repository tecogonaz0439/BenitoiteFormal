import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckOpenInfer
import Benitoite.Release.Refinement.Surface.CheckOpenSound
import Benitoite.Release.Refinement.Surface.CheckFinite
import Benitoite.Release.Refinement.Surface.CheckDeclarationBase

/-! # 範囲パラメータを持つ関数の本体の推論と有限な検査 -/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckOpenDeclarations
open Check CheckAdmissible

def definitionInput (q : Check.Input) (d : Def) : Check.Input :=
  { q with
    formation := { q.formation with rangeKinds := d.rangeParams, reading := Check.defReading d.reflect.isSome }
    proofSteps := d.proofSteps.getD q.proofSteps }

/-- 開いた定義の入力は、本体のソースの有限支持を変えない。 -/
theorem definitionInput_blockSupport {q : Check.Input} {d : Def} {b : Block} :
    Check.BlockSupport (definitionInput q d) b ↔ Check.BlockSupport q b :=
  (CheckSource.blockSupport_rangeKinds (q := {q.formation with reading := Check.defReading d.reflect.isSome})).trans
    CheckSource.blockSupport_reading

private theorem input_sound {q d} (h : q.Sound) : (definitionInput q d).Sound := by
  exact ⟨⟨h.formation.ctors, h.formation.fields⟩, h.tables, h.sat, h.admits, h.ranges, h.operators⟩

private theorem require_ok {path reason ok} (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

/-- 本体の期待型と効果を署名から取り、ソースから案内を計算して再検査する。 -/
def bodyResult (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (body : Block) (a : Ty) (e : Eff) : Check.Result Unit :=
  match (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | .error err => .error err
  | .ok result =>
    let g := CheckFinite.guide q.formation.atoms result.guide
    if CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e g then .ok ()
    else .error (Check.proofFailure path q.proofSteps g)

private def bodyTelResult (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Check.Result Unit
  | .done a e, body => bodyResult q rows C Γ Φ path body a e
  | .param _ a rest, body => bodyTelResult q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

theorem bodyResult_sound {q rows C Γ Φ path body a e}
    (hq : CheckOpen.OpenSound q) (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hb : Check.BlockSupport q body) (ha : a.Support (· ∈ q.formation.atoms))
    (he : e.Support (· ∈ q.formation.atoms)) (h : bodyResult q rows C Γ Φ path body a e = .ok ()) :
    OpenSurface.HasBlockQ q.D q.B q.formation.rangeKinds q.opPrim (NoFailCtxOf rows) [] C Γ Φ
      (some a) .tail body a e := by
  cases hs : (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | error err => simp only [bodyResult, hs] at h; cases h
  | ok result =>
    have hc : CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
        (CheckFinite.guide q.formation.atoms result.guide) = true := by
      by_cases hc : CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
          (CheckFinite.guide q.formation.atoms result.guide) = true
      · exact hc
      · simp [bodyResult, hs, hc] at h
    exact CheckOpen.checkBlockAt_sound hq (by intro i k h; cases i <;> cases h)
      hΓ ha hb ha he (CheckFinite.guide_support _ _) hc

private theorem bodyTelResult_sound {q rows C Γ Φ path t body}
    (hq : CheckOpen.OpenSound q) (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ)
    (ht : t.Support (· ∈ q.formation.atoms)) (hb : Check.BlockSupport q body)
    (h : bodyTelResult q rows C Γ Φ path t body = .ok ()) :
    OpenSurface.BodyTy q.D q.B q.formation.rangeKinds q.opPrim (NoFailCtxOf rows) C Γ Φ t body := by
  cases t with
  | done a e => exact .done (bodyResult_sound hq hΓ hb ht.1 ht.2 h)
  | param name a rest => exact .param (bodyTelResult_sound hq (hΓ.extend ht.1) ht.2 hb h)

/-- 宣言の構文形成と全構成子の範囲閉性を確認してから本体を検査する。 -/
def checkDef (q : Check.Input) (path : List Nat) (d : Def) : Check.Result Unit :=
  let input := definitionInput q d
  Except.bind (Check.require path "function declaration is invalid"
    (CheckOpen.constructorsClosed input &&
      (decide (NamesWF d.coreNames d.coreParams) &&
        (rowsTelCheck input.formation.atoms d.neffs d.toFunDecl.tel &&
          (CheckFormation.kindTy input.formation input.D.core (TypeCtx.kinds d.tparams) (.dependentFn d.toFunDecl.tel) .value &&
            CheckOpen.annotation input d.tparams [] (path ++ [0]) (.dependentFn d.toFunDecl.tel))))))
    (fun _ => bodyTelResult input (telQ d.neffs d.toFunDecl.tel) d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body)

/-- 依存列の検査の成功は、引数を宣言順に束縛した後の末尾の文脈・事実・結果の型・効果での本体の検査の成功である。
`tail` は束縛の末尾を返す関数で、二つの等式は `bodyTelResult` の束縛（文脈を引数の型で拡げ、事実を一つ持ち上げる）を
表す。 -/
private theorem bodyTelResult_tail {q rows C path}
    (tail : Ctx → List Pred → Tel → Ctx × List Pred × Ty × Eff)
    (hdone : ∀ Γ Φ a e, tail Γ Φ (.done a e) = (Γ, Φ, a, e))
    (hparam : ∀ Γ Φ x a rest, tail Γ Φ (.param x a rest) = tail (Γ.extend a) (Φ.map Pred.lift) rest) :
    (t : Tel) → (Γ : Ctx) → (Φ : List Pred) → (body : Block) →
    bodyTelResult q rows C Γ Φ path t body = .ok () →
    bodyResult q rows C (tail Γ Φ t).1 (tail Γ Φ t).2.1 path body (tail Γ Φ t).2.2.1 (tail Γ Φ t).2.2.2 = .ok ()
  | .done a e, Γ, Φ, body, h => by
    rw [hdone]
    simpa only [bodyTelResult] using h
  | .param x a rest, Γ, Φ, body, h => by
    rw [hparam]
    exact bodyTelResult_tail tail hdone hparam rest (Γ.extend a) (Φ.map Pred.lift) body
      (by simpa only [bodyTelResult] using h)

/-- 開いた定義の検査が成功すれば、依存列の引数を宣言順に束縛した末尾の文脈・事実・結果の型・効果で、本体の検査
（`bodyResult`）が成功する。`tail` は束縛の末尾を返す関数で、二つの等式は検査の束縛と同じ束縛を表す。判定は変えない。 -/
theorem checkDef_bodyResult {q path d}
    (tail : Ctx → List Pred → Tel → Ctx × List Pred × Ty × Eff)
    (hdone : ∀ Γ Φ a e, tail Γ Φ (.done a e) = (Γ, Φ, a, e))
    (hparam : ∀ Γ Φ x a rest, tail Γ Φ (.param x a rest) = tail (Γ.extend a) (Φ.map Pred.lift) rest)
    (h : checkDef q path d = .ok ()) :
    bodyResult (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams (tail [] [] d.toFunDecl.tel).1
      (tail [] [] d.toFunDecl.tel).2.1 (path ++ [1]) d.body (tail [] [] d.toFunDecl.tel).2.2.1
      (tail [] [] d.toFunDecl.tel).2.2.2 = .ok () := by
  unfold checkDef at h
  dsimp only at h
  generalize hguard : Check.require path "function declaration is invalid" _ = guard at h
  cases guard with
  | error err => simp only [Except.bind] at h; cases h
  | ok value =>
    exact bodyTelResult_tail tail hdone hparam _ _ _ _ (by simpa only [Except.bind] using h)

/-- 成功した開いた定義は、一度の表層の本体の導出を持つ。 -/
theorem checkDef_sound {q path d} (hq : q.Sound) (hd : CheckDeclarations.DefSupport q d)
    (hc : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (h : checkDef q path d = .ok ()) : d.WellTyped q.D q.B q.opPrim := by
  have hinput := input_sound (d := d) hq
  have hh : CheckOpen.constructorsClosed (definitionInput q d) = true ∧
      NamesWF d.coreNames d.coreParams ∧
      rowsTelCheck q.formation.atoms d.neffs d.toFunDecl.tel = true ∧
      CheckFormation.kindTy (definitionInput q d).formation q.D.core (TypeCtx.kinds d.tparams)
        (.dependentFn d.toFunDecl.tel) .value = true ∧
      CheckOpen.annotation (definitionInput q d) d.tparams [] (path ++ [0]) (.dependentFn d.toFunDecl.tel) = true ∧
      bodyTelResult (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams [] []
        (path ++ [1]) d.toFunDecl.tel d.body = .ok () := by
    unfold checkDef at h
    dsimp only at h
    generalize hguard : Check.require path "function declaration is invalid" _ = guard at h
    cases guard with
    | error err => simp only [Except.bind] at h; cases h
    | ok value =>
      have ht := require_ok hguard
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2, by simpa only [Except.bind] using h⟩
  have hopen : CheckOpen.OpenSound (definitionInput q d) := ⟨hinput, hc, hh.1⟩
  have hrows := (rowsTelCheck_spec d.neffs d.toFunDecl.tel hd.signature).mp hh.2.2.1
  have hQ : NoFailCtxOf (telQ d.neffs d.toFunDecl.tel) = QTel d.toFunDecl.tel :=
    funext fun i => propext (telQ_scoped hrows i)
  refine ⟨hh.2.1, CheckFormation.kindTy_sound hinput.formation.ctors hh.2.2.2.1,
    CheckOpen.annotation_sound hopen (Check.CtxSupport.empty _) hd.signature hh.2.2.2.2.1, ?_⟩
  apply BodyTyR.of_open
  rw [← hQ]
  exact bodyTelResult_sound hopen (Check.CtxSupport.empty _) hd.signature (definitionInput_blockSupport.mpr hd.body) hh.2.2.2.2.2

/-- 同じ開いた本体で、推論又は生成した証明書の会計が実際に停止した。 -/
def InferenceStopped (q : Check.Input) (r : CheckInfer.Result CheckOpenInfer.Synth) : Prop :=
  (∃ path reason, r = .error (.stopped path reason)) ∨
    ∃ s, r = .ok s ∧ ∃ c ∈ CheckDiagnostics.guideQueries (CheckFinite.guide q.formation.atoms s.guide),
      CheckDiagnostics.StoppedQuery q.proofSteps c

def BodyTelStopped (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Prop
  | .done a e, body => InferenceStopped q
      (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e)
  | .param _ a rest, body => BodyTelStopped q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

theorem bodyResult_unknown {q rows C Γ Φ path body a e error}
    (h : bodyResult q rows C Γ Φ path body a e = .error error) (hu : error.kind = .unknown) :
    InferenceStopped q
      (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e) := by
  cases hr : (CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | error err =>
    simp only [bodyResult, hr] at h
    cases h
    exact Or.inl (CheckInfer.Result.toCheck_unknown hr hu)
  | ok s =>
    simp only [bodyResult, hr] at h
    split at h
    · cases h
    · cases h
      exact Or.inr ⟨s, CheckInfer.Result.toCheck_ok.mp hr, Check.proofFailure_unknown hu⟩

private theorem bodyTelResult_unknown {q rows C Γ Φ path t body error}
    (h : bodyTelResult q rows C Γ Φ path t body = .error error) (hu : error.kind = .unknown) :
    BodyTelStopped q rows C Γ Φ path t body := by
  cases t with
  | done a e => exact bodyResult_unknown h hu
  | param name a rest => exact bodyTelResult_unknown (Γ := Γ.extend a) (Φ := Φ.map Pred.lift) h hu

/-- 開いた関数の unknown は、宣言の本体における実際の打ち切りに由来する。 -/
theorem checkDef_unknown {q path d error} (h : checkDef q path d = .error error)
    (hu : error.kind = .unknown) :
    BodyTelStopped (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams [] []
      (path ++ [1]) d.toFunDecl.tel d.body := by
  unfold checkDef at h
  dsimp only at h
  generalize hguard : Check.require path "function declaration is invalid" _ = guard at h
  cases guard with
  | error err =>
    simp only [Except.bind, Except.error.injEq] at h
    subst err
    unfold Check.require at hguard
    split at hguard
    · cases hguard
    · cases hguard; cases hu
  | ok value => exact bodyTelResult_unknown (by simpa only [Except.bind] using h) hu

/-- 開いた側の本番のブロック入口でも、旧演算子の候補の受理を保つ。 -/
theorem bodyResult_operatorLegacy (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (body : Block) (a : Ty) (e : Eff)
    (legacy : CheckOpenInfer.Synth)
    (hl : CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates,operatorRelations := false}
      rows [] C Γ Φ (some a) .tail path body a e = .ok legacy)
    (hc : CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    bodyResult q rows C Γ Φ path body a e = .ok () := by
  obtain ⟨s,hs,checked⟩ := CheckOpenInfer.inferBlockExpected_operatorLegacy q {logic := q.logicCertificates}
    rows [] C Γ Φ (some a) .tail path body a e legacy rfl hl hc
  simp only [bodyResult,hs,CheckInfer.Result.toCheck,Except.mapError]
  simpa only [checked,ite_true]

/-- 開いた側の式の本体は、同じブロック入口のlastの場合である。 -/
theorem expressionBodyResult_operatorLegacy (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (body : Expr) (a : Ty) (e : Eff)
    (legacy : CheckOpenInfer.Synth)
    (hl : CheckOpenInfer.inferBlockExpected q {logic := q.logicCertificates,operatorRelations := false}
      rows [] C Γ Φ (some a) .tail path (.last body) a e = .ok legacy)
    (hc : CheckOpen.checkBlockAt q rows [] C Γ Φ (some a) .tail path (.last body) a e
      (CheckFinite.guide q.formation.atoms legacy.guide) = true) :
    bodyResult q rows C Γ Φ path (.last body) a e = .ok () :=
  bodyResult_operatorLegacy q rows C Γ Φ path (.last body) a e legacy hl hc

end Benitoite.Release.Refinement.Surface.CheckOpenDeclarations
