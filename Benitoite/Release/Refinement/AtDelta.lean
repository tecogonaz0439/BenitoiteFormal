import Benitoite.Release.Refinement.ScopeDelta
import Benitoite.Release.Refinement.AtSound
import Benitoite.Release.Refinement.ClosedCapture
import Benitoite.Release.Refinement.RangeResponse

/-! # 公開のパス At の純粋応答

準備は閉じた入力と固定の表だけを読み、実行の環境は引数に取らない。
-/
namespace Benitoite.Release.Refinement
local macro "unfoldAtPreparation" : tactic => do
  let prepare := Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Release.Refinement.AtPrepare
    `Benitoite.Release.Refinement.prepareCore)
  let finish := Lean.mkIdent (Lean.mkPrivateNameCore `Benitoite.Release.Refinement.AtPrepare
    `Benitoite.Release.Refinement.finishPreparation)
  `(tactic| simp only [AtPrepare, $prepare:ident, $finish:ident])


/-- 準備が読む表の二欄が同じなら、全入力の準備と九欄は同じである。 -/
theorem AtPrepare.table_congr {B D : Builtins} {cap kind name bases pattern input index}
    (hk : B.valKind name = D.valKind name) (hc : B.valContent name = D.valContent name) :
    AtPrepare B cap kind name bases pattern input index =
      AtPrepare D cap kind name bases pattern input index := by
  cases index <;> unfoldAtPreparation <;> simp only [hk,hc]

namespace AtDelta
open Scope.Domain ScopeDeclarations

def preparationTable : Builtins :=
  ScopeSignatures.builtins (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => False)

def error (r : RangeExpr) (detail : AtError) : Outcome :=
  .val (.con "Result.Error" [.opaque "Scope.PathIn" (.fixed r),atErrorType] [.atError detail])

def ok (r : RangeExpr) (snapshot : Option PathEnv) (target : Target) : Outcome :=
  .val (.con "Result.Ok" [.opaque "Scope.PathIn" (.fixed r),atErrorType]
    [.checkedAt r snapshot target none])

noncomputable def run (index : RangeIx) (bases pattern input : Val) : Outcome :=
  match AtPrepare preparationTable Capture.empty .path "Scope.PathIn"
      (some bases) pattern input index with
  | .error detail => error (match index with | .fixed r => r | .rvar _ => .top) detail
  | .ok (snapshot, pat, target, bound) =>
    match checkAt snapshot .path pat target bound with
    | .ok t => ok bound snapshot t
    | .error detail => error bound
        (AtError.fromCheck (closeVal Capture.empty pattern)
          (closeVal Capture.empty input) snapshot pat target detail)

/-- 九欄の診断を包む Error は、全入力について同じ型と閉性を持つ。 -/
theorem error_safe {P B Ψ r ws} (hp : HasHttp P) (hr : r.WF ∧ r.Canonical) (detail : AtError) :
    Outcome.Typed P B Ψ (ScopeDelta.error r (.atError detail))
        (.data "Result" (ScopeDelta.checkTys r)) ∧
      AdequateResult ws (ScopeDelta.error r (.atError detail)) ∧
      (ScopeDelta.resultValue false (.opaque "Scope.PathIn" (.fixed r)) atErrorType
        (.atError detail)).Ground ∧
      ∀ n, ScopeDelta.error r (.atError detail) ≠ .exit n := by
  have hs := (ScopeDelta.result_declared hp).standard.2.1
  exact ScopeDelta.result_safe hp.file false (ScopeDelta.checked_annotation _ _ hr).1
    ⟨trivial,trivial,⟨⟨0,hs,rfl⟩,trivial⟩⟩ trivial ⟨TyCon.arity_data hs,trivial⟩
    rfl rfl (by intro b c d h; cases h) (by intro b c d h; cases h)
    (HasTypeVQ.V_AtError (ScopeDelta.result_declared hp)) trivial
    (by intro σ _ _; trivial)

/-- 準備が成功した snapshot は、渡された起点の値から得られ、有効である。 -/
theorem prepared_snapshot {index bases pattern input snapshot pat target bound}
    (h : AtPrepared preparationTable Capture.empty .path "Scope.PathIn"
      (some bases) pattern input index snapshot pat target bound) :
    ∃ ρ, closeVal Capture.empty bases = .pathBases ρ ∧ ρ.Valid ∧ snapshot = some ρ := by
  rcases h.origins.2 with ⟨h,_⟩ | ⟨b,ρ,hb,hc,hv,hs⟩
  · cases h
  · cases hb
    exact ⟨ρ,hc,hv,hs⟩

/-- 全ての閉じた固定添字と入力で、At の実応答は型・適格性・閉性を満たす。 -/
theorem run_safe {P B Ψ} (hp : HasHttp P)
    (hk : B.valKind "Scope.PathIn" = some .path)
    (hc : B.valContent "Scope.PathIn" = none)
    (r : RangeExpr) (bases pattern input : Val) (hr : r.WF ∧ r.Canonical) :
    Outcome.Typed P B Ψ (run (.fixed r) bases pattern input)
        (.data "Result" (ScopeDelta.checkTys r)) ∧
      AdequateResult [bases,pattern,input] (run (.fixed r) bases pattern input) ∧
      (∀ v, run (.fixed r) bases pattern input = .val v → v.Ground) ∧
      ∀ n, run (.fixed r) bases pattern input ≠ .exit n := by
  have err (d : AtError) := error_safe (B := B) (Ψ := Ψ) (r := r)
    (ws := [bases,pattern,input]) hp hr d
  unfold run
  split
  · rename_i d _
    exact ⟨(err d).1,(err d).2.1,by intro v hv; cases hv; exact (err d).2.2.1,(err d).2.2.2⟩
  · rename_i snapshot pat target bound hp'
    have prep : AtPrepared preparationTable Capture.empty .path "Scope.PathIn"
        (some bases) pattern input (.fixed r) snapshot pat target bound := hp'
    have eq : r = bound := RangeIx.fixed.inj prep.fixed_index
    subst bound
    obtain ⟨ρ,hbases,hvalid,rfl⟩ := prepared_snapshot prep
    split
    · rename_i t hat
      have hm := (checkAt.sound (fun σ he => Option.some.inj he ▸ hvalid) hat).2
      have witness : CheckedWitness P B Ψ "Scope.PathIn" .path r (some ρ) t none :=
        .plain hk hc hm.kind hm (checkAt.wf hat)
      have typed : HasTypeVQ P B Ψ Qempty [] [] [] (.checkedAt r (some ρ) t none)
          (.opaque "Scope.PathIn" (.fixed r)) :=
        .V_Sub₀ (.V_CheckedAt witness hr) .scoped_forget hr trivial trivial
      have adequate : AdequateResult [bases,pattern,input] (.val (.checkedAt r (some ρ) t none)) := by
        intro σ _ hs
        have hb := closeVal_adequate (cap := Capture.empty) (by trivial) (hs bases (by simp))
        rw [hbases] at hb
        exact ⟨hb,trivial⟩
      have hs := (ScopeDelta.result_declared hp).standard.2.1
      have safe := ScopeDelta.result_safe (a := .opaque "Scope.PathIn" (.fixed r))
        (e := atErrorType) hp.file true (ScopeDelta.checked_annotation _ _ hr).1
        ⟨trivial,trivial,⟨⟨0,hs,rfl⟩,trivial⟩⟩ trivial ⟨TyCon.arity_data hs,trivial⟩
        rfl rfl (by intro b c d h; cases h) (by intro b c d h; cases h)
        typed (by trivial) adequate
      exact ⟨safe.1,safe.2.1,by intro v hv; cases hv; exact safe.2.2.1,safe.2.2.2⟩
    · rename_i detail _
      exact ⟨(err _).1,(err _).2.1,by intro v hv; cases hv; exact (err _).2.2.1,(err _).2.2.2⟩

/-- 三つの閉じた値に特殊化した準備。既存の準備との等号を下で証明する。 -/
def prepareClosed (ρ : PathEnv) (pattern input : String) (r : RangeExpr) :
    Except AtError (Option PathEnv × RangeExpr × TargetInput × RangeExpr) :=
  let p := Val.const (.string pattern)
  let t := Val.const (.string input)
  match parseAtPattern .path p with
  | none => .error (AtError.save p t none none none .invalidPattern)
  | some pat => match parseAtInput .path t with
    | none => .error (AtError.save p t none (some pat) none .invalidTarget)
    | some target =>
      if ρ.Valid then
        if r.FitsKind .path ∧ r.WF ∧ r.Canonical then .ok (some ρ,pat,target,r)
        else .error (AtError.save p t (some ρ) (some pat) (some target) .invalidPattern)
      else .error (AtError.save p t none (some pat) (some target) .invalidTarget)

theorem prepareClosed_eq (ρ : PathEnv) (p t : String) (r : RangeExpr) :
    prepareClosed ρ p t r = AtPrepare preparationTable Capture.empty .path "Scope.PathIn"
      (some (.pathBases ρ)) (.const (.string p)) (.const (.string t)) (.fixed r) := by
  unfoldAtPreparation
  have hk : preparationTable.valKind "Scope.PathIn" = some .path := rfl
  have hc : preparationTable.valContent "Scope.PathIn" = none := rfl
  simp only [closeVal,hk,hc]
  cases hp : parseAtPattern .path (.const (.string p)) <;>
    cases hi : parseAtInput .path (.const (.string t)) <;>
    by_cases hv : ρ.Valid <;> by_cases hr : r.FitsKind .path ∧ r.WF ∧ r.Canonical <;>
    simp [prepareClosed,hp,hi,hv,hr,Except.bind] <;> rfl

def runClosed (r : RangeExpr) (ρ : PathEnv) (p t : String) : Outcome :=
  match prepareClosed ρ p t r with
  | .error detail => error r detail
  | .ok (snapshot,pat,target,bound) => match checkAt snapshot .path pat target bound with
    | .ok target' => ok bound snapshot target'
    | .error detail => error bound
        (AtError.fromCheck (.const (.string p)) (.const (.string t)) snapshot pat target detail)

theorem runClosed_eq (r : RangeExpr) (ρ : PathEnv) (p t : String) :
    runClosed r ρ p t = run (.fixed r) (.pathBases ρ) (.const (.string p)) (.const (.string t)) := by
  simp only [runClosed,prepareClosed_eq,run,closeVal]

/-- 署名の三引数の値の形を照合する。型付き入力では、この失敗枝には入らない。 -/
def runArgs (r : RangeExpr) : List Val → Outcome
  | [.pathBases ρ, .const (.string p), .const (.string t)] =>
    runClosed r ρ p t
  | _ => .err "InvalidArguments"

theorem runArgs_safe {P B Ψ} (hp : HasHttp P)
    (hk : B.valKind "Scope.PathIn" = some .path)
    (hc : B.valContent "Scope.PathIn" = none) (r : RangeExpr) (ws : List Val) (hr : r.WF ∧ r.Canonical) :
    Outcome.Typed P B Ψ (runArgs r ws) (.data "Result" (ScopeDelta.checkTys r)) ∧
      AdequateResult ws (runArgs r ws) ∧
      (∀ v, runArgs r ws = .val v → v.Ground) ∧ ∀ n, runArgs r ws ≠ .exit n := by
  unfold runArgs
  split
  · rw [runClosed_eq]
    exact run_safe hp hk hc r _ _ _ hr
  · refine ⟨trivial,?_,?_,?_⟩
    · intro σ _ _; trivial
    · intro v h; cases h
    · intro n h; cases h

/-- 正常な成功応答は、同じ準備と検査の対象・snapshot・固定上限を保持する。 -/
theorem run_ok {r bases pattern input v}
    (h : run (.fixed r) bases pattern input = ScopeDelta.ok r v) :
    ∃ snapshot pat target t,
      AtPrepared preparationTable Capture.empty .path "Scope.PathIn"
        (some bases) pattern input (.fixed r) snapshot pat target r ∧
      checkAt snapshot .path pat target r = .ok t ∧
      SnapshotMem snapshot .path r t ∧ v = .checkedAt r snapshot t none := by
  unfold run at h
  split at h
  · simp [error,ok,ScopeDelta.error,ScopeDelta.ok,ScopeDelta.resultValue] at h
  · rename_i snapshot pat target bound hp
    have prep : AtPrepared preparationTable Capture.empty .path "Scope.PathIn"
        (some bases) pattern input (.fixed r) snapshot pat target bound := hp
    have eq : r = bound := RangeIx.fixed.inj prep.fixed_index
    subst bound
    split at h
    · rename_i t hat
      have hv : v = .checkedAt r snapshot t none := by
        simpa [ok,ScopeDelta.ok,ScopeDelta.resultValue] using h.symm
      obtain ⟨ρ,_,hvalid,hs⟩ := prepared_snapshot prep
      have hm := (checkAt.sound (fun σ he => by cases hs.symm.trans he; exact hvalid) hat).2
      exact ⟨snapshot,pat,target,t,prep,hat,hm,hv⟩
    · simp [error,ok,ScopeDelta.error,ScopeDelta.ok,ScopeDelta.resultValue] at h

theorem run_rangesClosed (r : RangeExpr) (bases pattern input : Val) :
    (run (.fixed r) bases pattern input).RangesClosed := by
  unfold run
  split
  · refine ⟨?_,trivial,trivial⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · trivial
    · cases List.mem_singleton.mp ha; trivial
  · split
    all_goals refine ⟨?_,trivial,trivial⟩
    all_goals intro a ha
    all_goals rcases List.mem_cons.mp ha with rfl | ha
    all_goals first | trivial | (cases List.mem_singleton.mp ha; trivial)

theorem runArgs_rangesClosed (r : RangeExpr) (ws : List Val) :
    (runArgs r ws).RangesClosed := by
  unfold runArgs
  split
  · rw [runClosed_eq]
    exact run_rangesClosed r _ _ _
  · trivial


def delta (b : PrimName) (ts : List Ty) (es : List Eff) (rs : List RangeExpr)
    (ws : List Val) : Option Outcome :=
  if b = "Scope.checkPathInAt" ∧ ts = [] ∧ es = [] then
    match rs with | [r] => some (runArgs r ws) | _ => none
  else none

private theorem instantiated (r : RangeExpr) :
    instantiatedTel (Tel.instR [r] ScopeSignatures.checkPathInAt.tel) [] [] =
      Ty.toTel ["bases","pattern","path"] [.pathBases,.base .string,.base .string]
        (.data "Result" (ScopeDelta.checkTys r)) Eff.empty := by
  have emptyRange : mapRangeAtoms (rangeAt 0 [r]) (fun _ => false) = (fun _ => false) := by
    funext x; cases x <;> simp [mapRangeAtoms]
  simp [emptyRange,ScopeSignatures.checkPathInAt,ScopeSignatures.pureIn,PrimSig.tel,signatureTel,
    instantiatedTel,Tel.instR,Tel.substRAt,Tel.mapRanges,Tel.rawMapRanges,
    Ty.rawMapRanges,Eff.rawMapRanges,Tel.bind,Tel.rawBind,Ty.rawBind,Eff.rawBind,
    Tel.norm,Ty.norm,Ty.normTys,Ty.toTel,Ty.shiftV,Eff.shiftV,Eff.norm,Eff.empty,
    typeEnvAt,SubstEnv.up,substAtoms_nil,instAtoms_nil,rowFails,ScopeDelta.checkTys,atErrorType,
    mapIx,rangeAt,RangeIx.inst]

/-- 全 BuiltinArgs に対する本番の応答。任意の表に新しい仮定を課さない。 -/
theorem response {P B Ψ ts es rs ws a e} (hp : HasHttp P)
    (hk : B.valKind "Scope.PathIn" = some .path) (hc : B.valContent "Scope.PathIn" = none)
    (args : BuiltinArgs P B Ψ "Scope.checkPathInAt" ScopeSignatures.checkPathInAt ts es rs ws a e) :
    ∃ out, delta "Scope.checkPathInAt" ts es rs ws = some out ∧
      (∀ n, out ≠ .exit n) ∧ Outcome.Typed P B Ψ out a ∧ AdequateResult ws out ∧
      ∀ v, out = .val v → v.Ground := by
  have ts0 : ts = [] := List.length_eq_zero_iff.mp args.admissible.typeCount
  have es0 : es = [] := List.length_eq_zero_iff.mp args.admissible.rowCount
  obtain ⟨r,rfl⟩ : ∃ r, rs = [r] := by
    have count := args.ranges.1
    cases rs with
    | nil => cases count
    | cons r rs => cases rs with
      | nil => exact ⟨r,rfl⟩
      | cons r' rs => cases count
  subst ts; subst es
  have values := args.arguments
  rw [instantiated] at values
  have all := values.toTelValues (by simp [NamesWF])
  have ar : a = .data "Result" (ScopeDelta.checkTys r) := args.result.2.symm.trans all.2.1
  subst a
  have h := runArgs_safe (Ψ := Ψ) hp hk hc r ws (args.ranges.2.2.1 r (by simp))
  exact ⟨runArgs r ws,by simp [delta],h.2.2.2,h.1,h.2.1,h.2.2.1⟩

theorem delta_rangesClosed {b ts es rs ws out}
    (h : delta b ts es rs ws = some out) : out.RangesClosed := by
  unfold delta at h
  repeat' split at h
  all_goals cases h
  all_goals exact runArgs_rangesClosed _ _

end AtDelta
end Benitoite.Release.Refinement
