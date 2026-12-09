import Benitoite.Release.Refinement.Surface.ScopeState
import Benitoite.Release.Refinement.ScopeCoverage
import Benitoite.Release.Refinement.Adequate

/-! # At の局所の由来と値の対応

選択済みの添字を呼び出しの出現に結び、保存した Result と同じ成功値だけを追跡する。
型の注釈から局所の事実を復元しない。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeState
open Benitoite.Scope.Inference (Key)
open Scope.Domain

structure AtOrigin where
  key : Key
  index : RangeIx
  deriving DecidableEq

inductive AtFact where
  | result (origin : AtOrigin)
  | checked (origin : AtOrigin) (successId : Nat)
  deriving DecidableEq

/-- 循環参照を避けるための閉じ方。旧 close との等号は AtScopeSound で示す。 -/
def close (rs : List RangeExpr) : RangeIx → Option RangeExpr
  | .fixed r => some r
  | .rvar i => rs[i]?

/-- 旧 okPayload と同じ形で Result を読む。等号は AtScopeSound で示す。 -/
def okPayload (ok : ConName) : Refinement.Val → Option Refinement.Val
  | .con c _ [w] => if c = ok then some w else none
  | _ => none

/-- stored は作成時の上限であり、明示拡大後の index と等しいとは限らない。 -/
def AtCheckedModels (θ : List RangeExpr) (o : AtOrigin) (v : Refinement.Val) : Prop :=
  ∃ r ρ stored t, close θ o.index = some r ∧
    v = .checkedAt stored (some ρ) t none ∧ r.Mem ρ .path t ∧ ρ.Valid

def AtResultModels (ok : ConName) (θ : List RangeExpr) (o : AtOrigin) (v : Refinement.Val) : Prop :=
  ∀ w, okPayload ok v = some w → AtCheckedModels θ o w

def factModel (ok : ConName) (θ : List RangeExpr) : AtFact → Nat → Refinement.Val → Prop
  | .result o, _, v => AtResultModels ok θ o v
  | .checked o sid, id, v => sid = id ∧ AtCheckedModels θ o v

/-- Ok 腕で得た payload の事実は、新しい成功値番号にだけ有効である。 -/
theorem ok_models {ok θ o v w sid}
    (h : AtResultModels ok θ o v) (hw : okPayload ok v = some w) :
    factModel ok θ (.checked o sid) sid w := ⟨rfl,h w hw⟩

/-- 読む位置が違えば、同じ型の値でも成功の事実は使えない。 -/
theorem checked_wrong_id {ok θ o v sid id} (hne : sid ≠ id) :
    ¬ factModel ok θ (.checked o sid) id v := fun h => hne h.1

/-- 現在の環境との一致は、既存の値の適格性から導く。 -/
theorem checked_current {θ o v σ} (h : AtCheckedModels θ o v) (ha : v.Adequate σ) :
    ∃ r ρ stored t, close θ o.index = some r ∧
      v = .checkedAt stored (some ρ) t none ∧ ρ = σ ∧ r.Mem σ .path t ∧ σ.Valid := by
  obtain ⟨r,ρ,stored,t,hr,rfl,hm,hv⟩ := h
  have he := Val.adequate_checkedAt_current ha ρ rfl
  subst ρ
  exact ⟨r,σ,stored,t,hr,rfl,rfl,hm,hv⟩

end Benitoite.Release.Refinement.Surface.AtScopeState
