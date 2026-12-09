import Benitoite.Release.Refinement.Surface.OpenScopeAccept
import Benitoite.Release.Refinement.Surface.ScopeSound
import Benitoite.Release.Refinement.AtDeltaCore
import Benitoite.Release.Refinement.ScopeValueDelta

/-! # At の規則、専用の核、射影・拡大の実応答の対応 -/
namespace Benitoite.Release.Refinement.Surface
open AtScopeState ScopeState

namespace AtScopeState

/-- 旧の閉じ方と同一定義であり、未束縛の変数を Top へ変えない。 -/
theorem close_eq (θ : List RangeExpr) (ix : RangeIx) :
    close θ ix = OpenScopeAccept.close θ ix := rfl

theorem okPayload_eq (ok : ConName) (v : Refinement.Val) :
    okPayload ok v = ScopeState.okPayload ok v := rfl

/-- 被覆は記号だけを読み、snapshot を引数に取らない。 -/
def AtCovers (outer inner : RangeIx) : Bool := OpenScopeAccept.covers outer inner

theorem covers_close {outer inner : RangeIx} (h : AtCovers outer inner = true)
    {θ : List RangeExpr} {r : RangeExpr} (hi : close θ inner = some r) :
    ∃ s, close θ outer = some s ∧ s.Covers r :=
  OpenScopeAccept.covers_close h hi

/-- 拡大は同じ値を保持し、同じ snapshot に対する所属だけを拡大する。 -/
theorem widen_models {θ o v destination key}
    (h : AtCheckedModels θ o v) (hc : AtCovers destination o.index = true) :
    AtCheckedModels θ ⟨key,destination⟩ v := by
  obtain ⟨r,ρ,stored,t,hr,rfl,hm,hv⟩ := h
  obtain ⟨s,hs,hcover⟩ := covers_close hc hr
  exact ⟨s,ρ,stored,t,hs,rfl,hcover.mem ρ hm,hv⟩

end AtScopeState

theorem ScopeState.Rules.lookupAt_sound {R : Rules} {M rule d}
    (hR : R.Sound M) (h : R.lookupAt d = some rule) : rule.Sound := by
  unfold Rules.lookupAt at h
  split at h
  · cases h; exact hR.2.2.2.2.2.2
  · cases h

/-- 型付きで適格な同じ入力では、規則の実行と専用の核の一歩が同じ payload を返す。 -/
theorem ScopeState.AtScopeRule.core_agrees {P B Ψ σ bases pattern input r k μ}
    (hk : B.valKind "Scope.PathIn" = some .path)
    (hc : B.valContent "Scope.PathIn" = none)
    (hb : HasTypeVQ P B Ψ Qempty [] [] [] bases .pathBases)
    (hp : HasTypeVQ P B Ψ Qempty [] [] [] pattern (.base .string))
    (hi : HasTypeVQ P B Ψ Qempty [] [] [] input (.base .string))
    (had : bases.Adequate σ) :
    ∃ c payload,
      AtScopeRule.checkPath.run r [bases,pattern,input] =
        some (.con c (ScopeDelta.checkTys r) [payload]) ∧
      Refinement.Step P B σ (.run (.pure (PublicNames.checkPathInAt bases pattern input (.fixed r))) k μ) none
        (.run (.pure (.ret (.con c [.scoped "Scope.PathIn" .path (.fixed r),atErrorType] [payload]))) k μ) := by
  obtain ⟨c,payload,hd,hs⟩ := AtDelta.core_agrees (r := r) (k := k) (μ := μ) hk hc hb hp hi had
  exact ⟨c,payload,by simp only [AtScopeRule.run,AtScopeRule.name,hd],hs⟩

/-- 成功値の射影は、保存した絶対対象を返す。現在の起点環境を読み直さない。 -/
theorem AtScopeState.project_models {θ o v} (h : AtCheckedModels θ o v) :
    ∃ path, v.target? = some (.path path) ∧
      ScopeDelta.pathValueRun [v] =
        .val (.const (.string ("/" ++ String.intercalate "/" path))) := by
  obtain ⟨r,ρ,stored,t,_,rfl,hm,_⟩ := h
  have hk := hm.1
  cases t with
  | path path => exact ⟨path,rfl,rfl⟩
  | _ => cases hk

/-- 実際の拡大が返した同じ値に、新しい bind の成功値番号を付ける。 -/
theorem AtScopeState.widen_run_models {ok θ o v destination key sid id w}
    (h : AtScopeState.factModel ok θ (.checked o sid) id v)
    (hc : AtCovers destination o.index = true)
    (hr : ScopeDelta.widenRun [v] = .val w) (newId : Nat) :
    AtScopeState.factModel ok θ (.checked ⟨key,destination⟩ newId) newId w := by
  have he : v = w := Outcome.val.inj hr
  subst w
  exact ⟨rfl,widen_models h.2 hc⟩

end Benitoite.Release.Refinement.Surface
