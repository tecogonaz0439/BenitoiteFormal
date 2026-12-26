import Benitoite.Release.Refinement.Surface.CheckEntrypoints
import Benitoite.Release.Refinement.Surface.CheckDeclarationBase
import Benitoite.Release.Refinement.Surface.CheckOpenDeclarations
import Benitoite.Release.Refinement.Surface.RangeClauseSource

/-! 関数と型クラスの実装を、宣言の署名と本体の表層の規則で検査する。 -/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckDeclarations
open CheckAdmissible

private def rangeCoverageFailure (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (body : Block) (a : Ty) (allowed : Eff) : Bool :=
  let atoms := q.formation.atoms
  let hasBound := atoms.any fun atom => match atom with
    | .name _ (.fixed index) => index != .top && allowed.test atom
    | _ => false
  hasBound && match CheckInfer.inferBlock q {logic := q.logicCertificates} rows [] C Γ Φ
      (some a) .tail path body with
    | .error _ => false
    | .ok actual =>
      let inferred := (Check.finiteSynth q actual).effect
      let uncoveredRange := atoms.any fun atom => match atom with
        | .name name _ => inferred.test atom &&
          atoms.any (fun upper => match upper with
            | .name label _ => name == label && allowed.test upper
            | .rho _ => false) &&
          !atoms.any (fun upper => allowed.test upper && decide (upper.Covers atom))
        | .rho _ => false
      uncoveredRange &&
        match CheckInfer.inferBlockExpected q {logic := q.logicCertificates}
            rows [] C Γ Φ (some a) .tail path body a inferred with
        | .error _ => false
        | .ok s => Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a inferred
            (CheckFinite.guide atoms s.guide)

/-- 範囲の診断を付けるのは、推論した効果で型と証明書の再検査が通る場合である。 -/
private def bodyFailure (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx)
    (Φ : List Pred) (path : List Nat) (body : Block) (a : Ty) (e : Eff) (g : Check.Guide) : Check.Error :=
  let original := Check.proofFailure path q.proofSteps g
  if original.kind = .rejected ∧ rangeCoverageFailure q rows C Γ Φ path body a e = true then
    ⟨path, "declared effect range does not cover the inferred range", .rejected⟩
  else original

/-- 依存列の末尾で、推論と再検査の診断を保持する。 -/
def bodyResult (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (body : Block) (a : Ty) (e : Eff) : Check.Result Unit :=
  match (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | .error err => .error err
  | .ok result =>
    let g := CheckFinite.guide q.formation.atoms result.guide
    if Check.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e g then .ok ()
    else .error (bodyFailure q rows C Γ Φ path body a e g)

/-- 依存列の末尾における、表層のブロックの実際の検査。 -/
def bodyChecker : BlockChecker := fun q rows C Γ Φ path body a e =>
  (bodyResult q rows C Γ Φ path body a e).toBool

private def bodyTelResult (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Check.Result Unit
  | .done a e, body => bodyResult q rows C Γ Φ path body a e
  | .param _ a rest, body => bodyTelResult q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

/-- 依存列の束縛の下で、実際の本体の推論又は証明書の会計が停止した。 -/
def BodyTelStopped (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Prop
  | .done a e, body => Check.InferenceStopped q
      (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e)
  | .param _ a rest, body => BodyTelStopped q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

/-- 空の種類は従来の閉じた検査、非空は宣言した範囲文脈で一度検査する。 -/
def methodBodyResult (q : Check.Input) (rows : List Bool) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred)
    (path : List Nat) (body : Block) (a : Ty) (e : Eff) : Check.Result Unit :=
  if q.formation.rangeKinds = [] ∧ RangeClauseSource.block body = false then bodyResult q rows C Γ Φ path body a e
  else Except.bind (Check.require path "constructor annotations contain free ranges"
    (CheckOpen.constructorsClosed q)) (fun _ => CheckOpenDeclarations.bodyResult q rows C Γ Φ path body a e)

def methodBodyChecker : BlockChecker := fun q rows C Γ Φ path body a e =>
  (methodBodyResult q rows C Γ Φ path body a e).toBool

def methodBodyTelResult (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Check.Result Unit
  | .done a e, body => methodBodyResult q rows C Γ Φ path body a e
  | .param _ a rest, body => methodBodyTelResult q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

def MethodBodyTelStopped (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) (t : Tel) (body : Block) : Prop :=
  if q.formation.rangeKinds = [] ∧ RangeClauseSource.block body = false then BodyTelStopped q rows C Γ Φ path t body
  else CheckOpenDeclarations.BodyTelStopped q rows C Γ Φ path t body

private def methodsResult (q : Check.Input) (i : ImplName) (path : List Nat)
    (id : ImplDecl) (cd : ClassDecl) (views : MethName → CoverageView) : List MethName → Check.Result Unit
  | [] => .ok ()
  | m :: rest => Except.bind (match cd.methods m, id.methods m with
    | some ms, some body =>
      let bodyQ := methodInput q i m ms (views m) id.rparams
      methodBodyTelResult bodyQ (telQ ms.neffs ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
        (path ++ [q.methods.idxOf m]) (methodTel q id ms) body
    | _, _ => .ok ()) (fun _ => methodsResult q i path id cd views rest)

/-- 実装のいずれかのメソッドで、宣言どおりの文脈における本体の検査が停止した。 -/
def MethodsStopped (q : Check.Input) (i : ImplName) (path : List Nat)
    (id : ImplDecl) (cd : ClassDecl) (views : MethName → CoverageView) : Prop :=
  ∃ m ∈ q.methods, ∃ ms body, cd.methods m = some ms ∧ id.methods m = some body ∧
    MethodBodyTelStopped (methodInput q i m ms (views m) id.rparams)
      (telQ ms.neffs ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
      (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
      (path ++ [q.methods.idxOf m]) (methodTel q id ms) body

private def structuralChecker : BlockChecker := fun _ _ _ _ _ _ _ _ _ => true

/-- 成功を変更せず、失敗時だけ詳細な本体の診断を求める。 -/
private def diagnosed (base : Check.Result Unit) (details : Unit → Check.Result Unit) : Check.Result Unit :=
  match base with
  | .ok () => .ok ()
  | .error original => match details () with
    | .ok () => .error original
    | .error err => .error err

private theorem diagnosed_ok {base details} (h : diagnosed base details = .ok ()) : base = .ok () := by
  cases base with
  | ok value => cases value; rfl
  | error err => cases hd : details () <;> simp [diagnosed, hd] at h

private theorem diagnosed_unknown {base details error}
    (h : diagnosed base details = .error error) (hu : error.kind = .unknown)
    (hb : ∀ err, base = .error err → err.kind = .rejected) : details () = .error error := by
  cases hbase : base with
  | ok value => cases value; simp [diagnosed, hbase] at h
  | error original =>
    cases hd : details () with
    | ok value =>
      cases value
      simp only [diagnosed, hbase, hd, Except.error.injEq] at h
      subst error
      rw [hb original hbase] at hu
      cases hu
    | error err =>
      simp only [diagnosed, hbase, hd, Except.error.injEq] at h
      cases h
      rfl

private theorem require_rejected {path reason test error}
    (h : Check.require path reason test = .error error) : error.kind = .rejected := by
  unfold Check.require at h
  split at h
  · cases h
  · cases h; rfl

/-- 関数の指定は、呼出し側の既定の証明の上限より優先する。 -/
def definitionInput (q : Check.Input) (d : Def) : Check.Input :=
  { q with
    proofSteps := d.proofSteps.getD q.proofSteps
    formation := {q.formation with reading := Check.defReading d.reflect.isSome} }

/-- 定義の入力は、本体のソースの有限支持を変えない。 -/
theorem definitionInput_blockSupport {q : Check.Input} {d : Def} {b : Block} :
    Check.BlockSupport (definitionInput q d) b ↔ Check.BlockSupport q b :=
  CheckSource.blockSupport_reading

private def definitionDetails (q : Check.Input) (path : List Nat) (d : Def) : Check.Result Unit :=
  if (checkDefWith structuralChecker q path d).toBool then
    bodyTelResult q (telQ d.neffs d.toFunDecl.tel) d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body
  else .ok ()

/-- 関数の署名の依存列で、本体の型と効果を照合する。証明の上限の明示指定は正である。 -/
def checkDef (q : Check.Input) (path : List Nat) (d : Def) : Check.Result Unit :=
  Except.bind (Check.require path "proof step limit must be positive"
    (match d.proofSteps with | none => true | some n => decide (0 < n)))
    (fun _ => if d.rangeParams = [] ∧ RangeClauseSource.block d.body = false then
      diagnosed (checkDefWith bodyChecker (definitionInput q d) path d)
        (fun _ => definitionDetails (definitionInput q d) path d)
      else CheckOpenDeclarations.checkDef q path d)


private def implementationDetails (q : Check.Input) (i : ImplName) (path : List Nat)
    (id : ImplDecl) (views : MethName → CoverageView) : Check.Result Unit :=
  if (checkImplWith structuralChecker q i path id views).toBool then
    match q.D.classes id.cls with
    | none => .ok ()
    | some cd => methodsResult q i (path ++ [1]) id cd views q.methods
  else .ok ()

/-- 実装の全メソッド・上位の辞書と、メソッドの実名を照合する。 -/
def checkImpl (q : Check.Input) (i : ImplName) (path : List Nat) (id : ImplDecl)
    (views : MethName → CoverageView := fun _ => q.D.view) : Check.Result Unit :=
  diagnosed (checkImplWith methodBodyChecker q i path id views)
    (fun _ => implementationDetails q i path id views)

/-- 詳細な診断を付けた関数検査の成功は、署名と本体の検査の成功を保つ。 -/
theorem checkDef_ok {q path d} (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) (h : checkDef q path d = .ok ()) :
    checkDefWith bodyChecker (definitionInput q d) path d = .ok () := by
  unfold checkDef at h
  cases hv : Check.require path "proof step limit must be positive"
      (match d.proofSteps with | none => true | some n => decide (0 < n)) with
  | error err => simp [hv, Except.bind] at h
  | ok value => exact diagnosed_ok (by simpa only [hv, Except.bind, hk, hb, and_self, ite_true] using h)

/-- 詳細な診断を付けた実装検査の成功は、署名と本体の検査の成功を保つ。 -/
theorem checkImpl_ranges_ok {q i path id views} (h : checkImpl q i path id views = .ok ()) :
    checkImplWith methodBodyChecker q i path id views = .ok () := diagnosed_ok h

/-- 全ての対象メソッドの種類が空なら、元の閉じた本体検査へ戻る。 -/
theorem checkImpl_ok {q i path id views}
    (hk : ∀ cd, q.D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms → ms.rkinds = [])
    (hik : id.rparams = [])
    (hb : ∀ m body, id.methods m = some body → RangeClauseSource.block body = false)
    (h : checkImpl q i path id views = .ok ()) :
    checkImplWith bodyChecker q i path id views = .ok () := by
  have hbase := checkImpl_ranges_ok h
  have hmethods : ∀ cd, q.D.classes id.cls = some cd →
      checkMethods methodBodyChecker q i (path ++ [1]) id cd views =
        checkMethods bodyChecker q i (path ++ [1]) id cd views := by
    intro cd hc
    apply congrArg (List.all q.methods)
    funext m
    cases hm : cd.methods m <;> cases hbody : id.methods m <;> try rfl
    rename_i ms body
    have hk' := hk cd hc m ms hm
    have he := checkBodyTel_congr (q := methodInput q i m ms (views m) id.rparams)
      (rows := telQ ms.neffs ms.tel) (C := ms.tparams ++ TypeCtx.values id.tparams)
      (path := path ++ [1] ++ [q.methods.idxOf m]) (body := body)
      (f := methodBodyChecker) (g := bodyChecker)
      (fun Γ Φ a e => by simp only [methodBodyChecker, methodBodyResult, methodInput, implMethodRanges, hik, hk', hb m body hbody, and_self, ite_true, bodyChecker])
      (methodTel q id ms)
      (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
    simp only [he]

  unfold checkImplWith at hbase ⊢
  cases hc : q.D.classes id.cls with
  | none => simpa only [hc] using hbase
  | some cd => simpa only [hc, ← hmethods cd hc] using hbase

private theorem bodyResult_unknown {q rows C Γ Φ path body a e error}
    (h : bodyResult q rows C Γ Φ path body a e = .error error) (hu : error.kind = .unknown) :
    Check.InferenceStopped q
      (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e) := by
  cases hr : (CheckInfer.inferBlockExpected q {logic := q.logicCertificates} rows [] C Γ Φ (some a) .tail path body a e).toCheck with
  | error err =>
    simp only [bodyResult, hr] at h
    cases h
    exact Or.inl (CheckInfer.Result.toCheck_unknown hr hu)
  | ok s =>
    simp only [bodyResult, hr] at h
    split at h
    · cases h
    · cases h
      dsimp only [bodyFailure] at hu
      split at hu
      · cases hu
      · exact Or.inr ⟨s, CheckInfer.Result.toCheck_ok.mp hr, Check.proofFailure_unknown hu⟩

private theorem bodyTelResult_unknown {q rows C Γ Φ path t body error}
    (h : bodyTelResult q rows C Γ Φ path t body = .error error) (hu : error.kind = .unknown) :
    BodyTelStopped q rows C Γ Φ path t body := by
  cases t with
  | done a e => exact bodyResult_unknown h hu
  | param name a rest =>
    exact bodyTelResult_unknown (Γ := Γ.extend a) (Φ := Φ.map Pred.lift) (t := rest) h hu

private theorem methodBodyResult_unknown {q rows C Γ Φ path body a e error}
    (h : methodBodyResult q rows C Γ Φ path body a e = .error error) (hu : error.kind = .unknown) :
    MethodBodyTelStopped q rows C Γ Φ path (.done a e) body := by
  by_cases hk : q.formation.rangeKinds = [] ∧ RangeClauseSource.block body = false
  · simp only [methodBodyResult, hk, ite_true] at h
    simpa only [MethodBodyTelStopped, hk.1, hk.2, and_self, ite_true] using
      (show BodyTelStopped q rows C Γ Φ path (.done a e) body from bodyResult_unknown h hu)
  · simp only [MethodBodyTelStopped, hk, ite_false, CheckOpenDeclarations.BodyTelStopped]
    simp only [methodBodyResult, hk, ite_false] at h
    cases hc : Check.require path "constructor annotations contain free ranges" (CheckOpen.constructorsClosed q) with
    | error err =>
      simp only [hc, Except.bind, Except.error.injEq] at h
      subst err
      rw [require_rejected hc] at hu
      cases hu
    | ok value => exact CheckOpenDeclarations.bodyResult_unknown (by simpa only [hc, Except.bind] using h) hu

private theorem methodBodyTelResult_unknown {q rows C Γ Φ path t body error}
    (h : methodBodyTelResult q rows C Γ Φ path t body = .error error) (hu : error.kind = .unknown) :
    MethodBodyTelStopped q rows C Γ Φ path t body := by
  cases t with
  | done a e => exact methodBodyResult_unknown h hu
  | param name a rest => exact methodBodyTelResult_unknown (t := rest) h hu

private theorem methodsResult_unknown {q i path id cd views methods error}
    (h : methodsResult q i path id cd views methods = .error error) (hu : error.kind = .unknown) :
    ∃ m ∈ methods, ∃ ms body, cd.methods m = some ms ∧ id.methods m = some body ∧
      MethodBodyTelStopped (methodInput q i m ms (views m) id.rparams)
        (telQ ms.neffs ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
        (path ++ [q.methods.idxOf m]) (methodTel q id ms) body := by
  cases methods with
  | nil => cases h
  | cons m rest =>
    simp only [methodsResult] at h
    cases hm : cd.methods m <;> cases hbody : id.methods m <;> simp only [hm, hbody] at h
    · obtain ⟨n, hn, data⟩ := methodsResult_unknown h hu
      exact ⟨n, List.mem_cons_of_mem _ hn, data⟩
    · obtain ⟨n, hn, data⟩ := methodsResult_unknown h hu
      exact ⟨n, List.mem_cons_of_mem _ hn, data⟩
    · obtain ⟨n, hn, data⟩ := methodsResult_unknown h hu
      exact ⟨n, List.mem_cons_of_mem _ hn, data⟩
    · rename_i ms body
      cases hc : methodBodyTelResult (methodInput q i m ms (views m) id.rparams)
          (telQ ms.neffs ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
          (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
          (path ++ [q.methods.idxOf m]) (methodTel q id ms) body with
      | error err =>
        simp only [hc, Except.bind, Except.error.injEq] at h
        subst err
        exact ⟨m, List.mem_cons_self, ms, body, hm, hbody, methodBodyTelResult_unknown hc hu⟩
      | ok value =>
        simp only [hc, Except.bind] at h
        obtain ⟨n, hn, data⟩ := methodsResult_unknown h hu
        exact ⟨n, List.mem_cons_of_mem _ hn, data⟩

/-- 関数入口のunknownには、依存列の末尾での実際の打ち切りがある。 -/
private theorem checkDef_closed_unknown {q path d error} (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false) (h : checkDef q path d = .error error)
    (hu : error.kind = .unknown) :
    BodyTelStopped (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams [] []
      (path ++ [1]) d.toFunDecl.tel d.body := by
  unfold checkDef at h
  cases hv : Check.require path "proof step limit must be positive"
      (match d.proofSteps with | none => true | some n => decide (0 < n)) with
  | error err =>
    simp only [hv, Except.bind, Except.error.injEq] at h
    subst err
    rw [require_rejected hv] at hu
    cases hu
  | ok value =>
    simp only [hv, Except.bind, hk, hb, and_self, ite_true] at h
    have hd := diagnosed_unknown h hu (fun _ hh => require_rejected hh)
    unfold definitionDetails at hd
    split at hd
    · exact bodyTelResult_unknown hd hu
    · cases hd

/-- 関数の宣言した範囲の有無に従う、本体の打ち切りの記録。 -/
def DefinitionStopped (q : Check.Input) (path : List Nat) (d : Def) : Prop :=
  if d.rangeParams = [] ∧ RangeClauseSource.block d.body = false then
    BodyTelStopped (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams [] []
      (path ++ [1]) d.toFunDecl.tel d.body
  else CheckOpenDeclarations.BodyTelStopped (CheckOpenDeclarations.definitionInput q d)
    (telQ d.neffs d.toFunDecl.tel) d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body

/-- 関数入口の unknown は、同じ範囲文脈の本体での実際の打ち切りに由来する。 -/
theorem checkDef_unknown {q path d error} (h : checkDef q path d = .error error)
    (hu : error.kind = .unknown) : DefinitionStopped q path d := by
  by_cases hk : d.rangeParams = [] ∧ RangeClauseSource.block d.body = false
  · simpa only [DefinitionStopped, hk.1, hk.2, and_self, ite_true] using checkDef_closed_unknown hk.1 hk.2 h hu
  · simp only [DefinitionStopped, hk, ite_false]
    unfold checkDef at h
    cases hv : Check.require path "proof step limit must be positive"
        (match d.proofSteps with | none => true | some n => decide (0 < n)) with
    | error err =>
      simp only [hv, Except.bind, Except.error.injEq] at h
      subst err
      rw [require_rejected hv] at hu
      cases hu
    | ok value =>
      exact CheckOpenDeclarations.checkDef_unknown
        (by simpa only [hv, Except.bind, hk, ite_false] using h) hu

/-- 範囲のない定義では、元の本体の打ち切りの言明を返す。 -/
theorem checkDef_no_ranges_unknown {q path d error} (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (h : checkDef q path d = .error error) (hu : error.kind = .unknown) :
    BodyTelStopped (definitionInput q d) (telQ d.neffs d.toFunDecl.tel) d.tparams [] []
      (path ++ [1]) d.toFunDecl.tel d.body := by
  simpa only [DefinitionStopped, hk, hb, and_self, ite_true] using checkDef_unknown h hu

/-- 実装入口のunknownには、一覧にあるメソッド本体の実際の打ち切りがある。 -/
theorem checkImpl_unknown {q i path id views error} (h : checkImpl q i path id views = .error error)
    (hu : error.kind = .unknown) :
    ∃ cd, q.D.classes id.cls = some cd ∧ MethodsStopped q i (path ++ [1]) id cd views := by
  have hd := diagnosed_unknown h hu (fun _ hh => require_rejected hh)
  unfold implementationDetails at hd
  split at hd
  · cases hc : q.D.classes id.cls with
    | none => simp [hc] at hd
    | some cd => exact ⟨cd, rfl, methodsResult_unknown (by simpa only [hc] using hd) hu⟩
  · cases hd

end Benitoite.Release.Refinement.Surface.CheckDeclarations
