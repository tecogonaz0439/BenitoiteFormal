import Benitoite.Release.Refinement.Surface.AtScopeState
import Benitoite.Release.Refinement.AtDelta

/-! # 公開のパス At の有限の規則と健全性 -/
namespace Benitoite.Release.Refinement.Surface.ScopeState
open AtScopeState

/-- 交換入力から任意の転送関数を受け取らない。 -/
inductive AtScopeRule where
  | checkPath
  deriving DecidableEq, Repr

def AtScopeRule.name : AtScopeRule → String
  | .checkPath => "Scope.checkPathInAt"

def AtScopeRule.transfer (_ : AtScopeRule) (key : Benitoite.Scope.Inference.Key) (ix : RangeIx) : AtFact :=
  .result ⟨key,ix⟩

/-- 具体化は RangeExpr のまま δ に渡し、絶対形への変換を挟まない。 -/
def AtScopeRule.run (rule : AtScopeRule) (r : RangeExpr) (vs : List Refinement.Val) : Option Refinement.Val :=
  match AtDelta.delta rule.name [] [] [r] vs with
  | some (.val v) => some v
  | _ => none

/-- 同じ選択添字を閉じた r で実行した応答だけに、その由来の事実を付ける。 -/
def AtScopeRule.Sound (rule : AtScopeRule) : Prop :=
  ∀ (ok : ConName), ok ≠ "Result.Error" →
    ∀ θ key ix r vs v, AtScopeState.close θ ix = some r → rule.run r vs = some v →
      factModel ok θ (rule.transfer key ix) 0 v

private theorem run_resultModels {ok θ key ix r bases pattern input v}
    (hne : ok ≠ "Result.Error") (hi : AtScopeState.close θ ix = some r)
    (hrun : AtDelta.run (.fixed r) bases pattern input = .val v) :
    AtResultModels ok θ ⟨key,ix⟩ v := by
  intro w hw
  unfold AtDelta.run at hrun
  split at hrun
  · simp only [AtDelta.error,Outcome.val.injEq] at hrun
    subst v
    simp only [okPayload] at hw
    split at hw
    · next he => exact False.elim (hne he.symm)
    · cases hw
  · rename_i snapshot pat target bound hp
    have prep : AtPrepared AtDelta.preparationTable Capture.empty .path "Scope.PathIn"
        (some bases) pattern input (.fixed r) snapshot pat target bound := hp
    have he : r = bound := RangeIx.fixed.inj prep.fixed_index
    subst bound
    obtain ⟨ρ,_,hv,rfl⟩ := AtDelta.prepared_snapshot prep
    split at hrun
    · rename_i t ht
      simp only [AtDelta.ok,Outcome.val.injEq] at hrun
      subst v
      simp only [okPayload] at hw
      split at hw
      · cases hw
        have hm := (checkAt.sound (fun σ he => Option.some.inj he ▸ hv) ht).2
        exact ⟨r,ρ,r,t,hi,rfl,hm.2,hv⟩
      · cases hw
    · simp only [AtDelta.error,Outcome.val.injEq] at hrun
      subst v
      simp only [okPayload] at hw
      split at hw
      · next he => exact False.elim (hne he.symm)
      · cases hw

theorem AtScopeRule.production_sound : AtScopeRule.Sound .checkPath := by
  intro ok hne θ key ix r vs v hi hr
  change AtResultModels ok θ ⟨key,ix⟩ v
  unfold AtScopeRule.run at hr
  split at hr
  · next value hd =>
    cases hr
    have he : AtDelta.runArgs r vs = .val v := by
      simpa only [AtScopeRule.name,AtDelta.delta,and_self,↓reduceIte,Option.some.injEq] using hd
    unfold AtDelta.runArgs at he
    split at he
    · rw [AtDelta.runClosed_eq] at he
      exact run_resultModels hne hi he
    · cases he
  · cases hr

end Benitoite.Release.Refinement.Surface.ScopeState
