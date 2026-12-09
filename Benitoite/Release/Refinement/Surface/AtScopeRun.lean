import Benitoite.Release.Refinement.Surface.AtScopeSound
import Benitoite.Release.Refinement.Surface.ScopeLower

/-! # At の状態、一段の転送、独立した予算

旧六規則の Run は変更しない。値の位置と出現番号だけを共有し、At の事実は別の列に置く。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeLower
open Benitoite.Scope.Inference (Key)
open AtScopeState
open ScopeState (Limits Budget LimitFailure)

structure State where
  scope : Interval.BindingScope
  facts : List (Option AtFact)
  deriving DecidableEq

abbrev Locals := List (Option Refinement.Val)

def State.Models (ok : ConName) (θ : List RangeExpr) (st : State) (env : Locals) : Prop :=
  ∀ i f, st.facts[i]? = some (some f) →
    ∃ id v, st.scope.idAt i = some id ∧ env[i]? = some (some v) ∧ factModel ok θ f id v

def State.empty (scope : Interval.BindingScope) : State :=
  ⟨scope,List.replicate scope.positions.length none⟩

def State.extend (st : State) (f : Option AtFact) : State := ⟨st.scope.fresh,f :: st.facts⟩
def State.forgetAll (st : State) : State := ⟨st.scope,st.facts.map (fun _ => none)⟩

def State.checked? (st : State) (i : Nat) : Option AtOrigin := do
  let some (.checked o sid) ← st.facts[i]? | none
  let id ← st.scope.idAt i
  if sid = id then some o else none

theorem State.empty_models (ok θ scope env) : (State.empty scope).Models ok θ env := by
  intro i f h
  simp only [State.empty,List.getElem?_replicate] at h
  split at h <;> simp_all

theorem State.forgetAll_models (ok θ) (st : State) (env) : st.forgetAll.Models ok θ env := by
  intro i f h
  simp [State.forgetAll] at h

theorem State.extend_models {ok θ st env} (hm : State.Models ok θ st env) {f v}
    (head : ∀ g, f = some g → ∃ w, v = some w ∧ factModel ok θ g st.scope.nextId w) :
    (st.extend f).Models ok θ (v :: env) := by
  intro i g h
  cases i with
  | zero =>
    simp only [State.extend,List.getElem?_cons_zero,Option.some.injEq] at h
    obtain ⟨w,rfl,hw⟩ := head g h
    exact ⟨st.scope.nextId,w,rfl,rfl,hw⟩
  | succ i =>
    obtain ⟨id,w,hi,hv,hf⟩ := hm i g h
    exact ⟨id,w,hi,hv,hf⟩

theorem State.checked_models {ok θ st env i o v} (hm : State.Models ok θ st env)
    (hf : st.checked? i = some o) (hv : env[i]? = some (some v)) : AtCheckedModels θ o v := by
  unfold State.checked? at hf
  cases hg : st.facts[i]? with
  | none => simp [hg] at hf
  | some g =>
    cases g with
    | none => simp [hg] at hf
    | some g =>
      cases g with
      | result _ => simp [hg] at hf
      | checked origin sid =>
        cases hi : st.scope.idAt i with
        | none => simp [hg,hi] at hf
        | some id =>
          simp only [hg,hi,Option.bind_eq_bind,Option.bind_some] at hf
          split at hf
          · cases hf
            obtain ⟨id',w,hi',hv',hm'⟩ := hm i _ hg
            rw [hi] at hi'; cases hi'
            rw [hv] at hv'; cases hv'
            exact hm'.2
          · cases hf

/-- At だけの転送。unknown は番号だけを作り、別名もここに含める。 -/
inductive Action where
  | unknown
  | check (key : Key) (index : RangeIx) (args : List ScopeState.Arg)
  | widen (key : Key) (destination : RangeIx) (source : Nat)
  | okArm (source : Nat)
  | join
  deriving DecidableEq

def transfer (st : State) : Action → Option AtFact
  | .unknown | .join => none
  | .check key ix _ => some (.result ⟨key,ix⟩)
  | .widen key ix i => do
      let o ← st.checked? i
      if AtCovers ix o.index then some (.checked ⟨key,ix⟩ st.scope.nextId) else none
  | .okArm i =>
      match st.facts[i]? with
      | some (some (.result o)) => some (.checked o st.scope.nextId)
      | _ => none

/-- 明示の忘却は位置を増やさない。その他の一段は新しい位置を一つ作る。 -/
def absAction (st : State) : Action → State
  | .join => st.forgetAll
  | a => st.extend (transfer st a)

def blindAction (st : State) : Action → State
  | .join => st.forgetAll
  | _ => st.extend none

def heldItems (st : State) : Nat := st.facts.countP Option.isSome

def readCost (st : State) (i : Nat) : Nat :=
  1 + match st.facts[i]? with | some (some (.checked _ _)) => 1 | _ => 0

def argCost (st : State) : ScopeState.Arg → Nat
  | .loc i => readCost st i
  | .proj _ i => readCost st i + 1
  | _ => 0

/-- 使用地点の記録・一般の束縛と、事実を作らない拡大・Ok 腕には At の操作数を課さない。 -/
def actionCost (st : State) (a : Action) : Nat :=
  match a with
  | .unknown => 0
  | .join => heldItems st
  | .check _ _ args => 1 + (args.map (argCost st)).sum + 1
  | .widen _ _ i => if (transfer st a).isSome then 1 + readCost st i + 1 else 0
  | .okArm _ => if (transfer st a).isSome then 2 else 0

inductive Run where
  | running (st : State) (budget : Budget)
  | stopped (failure : LimitFailure) (st : State) (budget : Budget)

def Run.state : Run → State
  | .running st _ | .stopped _ st _ => st

def Run.budget : Run → Budget
  | .running _ b | .stopped _ _ b => b

def Run.exceeded : Run → Option LimitFailure
  | .running _ _ => none
  | .stopped f _ _ => some f

/-- 超過した一段から事実を消し、後続の転送も実行しない。 -/
def Run.step (L : Limits) : Run → Action → Run
  | .running st b, a =>
      let next := absAction st a
      match b.checkLimit L (actionCost st a) (heldItems next) with
      | .ok b' => .running next b'
      | .error f => .stopped f (blindAction st.forgetAll a) b
  | .stopped f st b, a => .stopped f (blindAction st a) b

def Run.enter (scope : Interval.BindingScope) : Run → Run
  | .running st b => .running (State.empty scope) (b.enter (heldItems st))
  | .stopped f st b =>
      if f.scope = .whole then .stopped f (State.empty scope) b
      else .running (State.empty scope) (b.enter (heldItems st))

def Run.leave (outer inner : Run) : Run :=
  match inner with
  | .stopped f _ ib =>
      if f.scope = .whole then .stopped f outer.state.forgetAll (outer.budget.leave ib)
      else
        match outer with
        | .running st b => .running st (b.leave ib)
        | .stopped g st b => .stopped g st (b.leave ib)
  | .running _ ib =>
      match outer with
      | .running st b => .running st (b.leave ib)
      | .stopped g st b => .stopped g st (b.leave ib)

def rejoin (outer inner : Run) : Run :=
  match inner with
  | .running _ b =>
      match outer with
      | .running st _ => .running st b
      | .stopped f st _ => .stopped f st b
  | .stopped f _ b => .stopped f outer.state.forgetAll b

/-- 具体の一段は抽象状態・予算に依存しない。check は同じ θ で閉じた添字の実 δ を使う。 -/
inductive ActionEval (ok : ConName) (θ : List RangeExpr) : Locals → Action → Locals → Prop where
  | unknown {env v} : ActionEval ok θ env .unknown (v :: env)
  | join {env} : ActionEval ok θ env .join env
  | check {env key ix args r vs v} : close θ ix = some r →
      ScopeState.AtScopeRule.checkPath.run r vs = some v →
      ActionEval ok θ env (.check key ix args) (some v :: env)
  | widen {env key ix i v} : env[i]? = some (some v) →
      ActionEval ok θ env (.widen key ix i) (some v :: env)
  | okArm {env i v w} : env[i]? = some (some v) → okPayload ok v = some w →
      ActionEval ok θ env (.okArm i) (some w :: env)

theorem transfer_models {ok θ st env env' a} (hne : ok ≠ "Result.Error")
    (hm : State.Models ok θ st env) (he : ActionEval ok θ env a env') :
    (absAction st a).Models ok θ env' := by
  cases he with
  | join => exact State.forgetAll_models _ _ _ _
  | unknown => exact State.extend_models hm (by simp [transfer])
  | check hi hr =>
    refine State.extend_models hm ?_
    intro g hg
    cases hg
    exact ⟨_,rfl,ScopeState.AtScopeRule.production_sound ok hne _ _ _ _ _ _ hi hr⟩
  | widen hv =>
    rename_i key ix i v
    apply State.extend_models hm
    intro g hg
    simp only [transfer] at hg
    cases hc : st.checked? i with
    | none => simp [hc] at hg
    | some o =>
      simp only [hc,Option.bind_eq_bind,Option.bind_some] at hg
      split at hg
      · next cover =>
        cases hg
        exact ⟨v,rfl,rfl,widen_models (State.checked_models hm hc hv) cover⟩
      · cases hg
  | okArm hv hw =>
    rename_i i v w
    apply State.extend_models hm
    intro g hg
    cases hf : st.facts[i]? with
    | none => simp [transfer,hf] at hg
    | some f =>
      cases f with
      | none => simp [transfer,hf] at hg
      | some f =>
        cases f with
        | checked _ _ => simp [transfer,hf] at hg
        | result o =>
          simp only [transfer,hf,Option.some.injEq] at hg
          subst g
          obtain ⟨id,v',_,hv',hf'⟩ := hm i _ hf
          rw [hv] at hv'; cases hv'
          exact ⟨w,rfl,ok_models hf' hw⟩

theorem Run.step_models {ok θ} {r : Run} {env env' a} (hne : ok ≠ "Result.Error") (L : Limits)
    (hm : r.state.Models ok θ env) (he : ActionEval ok θ env a env') :
    (r.step L a).state.Models ok θ env' := by
  cases r with
  | running st b =>
    simp only [Run.step]
    split
    · exact transfer_models hne hm he
    · cases he <;> first
        | exact State.extend_models (State.forgetAll_models _ _ _ _) (by simp)
        | exact State.forgetAll_models _ _ _ _
  | stopped f st b =>
    cases he <;> first
      | exact State.extend_models hm (by simp)
      | exact State.forgetAll_models _ _ _ _

theorem Run.enter_models (ok θ scope r env) : (Run.enter scope r).state.Models ok θ env := by
  cases r with
  | running => exact State.empty_models _ _ _ _
  | stopped f st b =>
    simp only [Run.enter]
    split <;> exact State.empty_models _ _ _ _

theorem Run.leave_models {ok θ outer env} (hm : outer.state.Models ok θ env) (inner) :
    (Run.leave outer inner).state.Models ok θ env := by
  cases inner with
  | running => cases outer <;> exact hm
  | stopped f st b =>
    simp only [Run.leave]
    split
    · exact State.forgetAll_models _ _ _ _
    · cases outer <;> exact hm

theorem rejoin_models {ok θ outer env} (hm : outer.state.Models ok θ env) (inner) :
    (rejoin outer inner).state.Models ok θ env := by
  cases inner with
  | running => cases outer <;> exact hm
  | stopped => exact State.forgetAll_models _ _ _ _

/-- 予算で停止した状態が保持する全ての事実は未知である。 -/
def State.FactFree (st : State) : Prop := ∀ i : Nat, st.facts[i]?.join = none

theorem State.forgetAll_factFree (st : State) : st.forgetAll.FactFree := by
  intro i
  simp only [State.forgetAll,List.getElem?_map]
  cases st.facts[i]? <;> rfl

theorem State.empty_factFree (s) : (State.empty s).FactFree := by
  intro i
  simp only [State.empty,List.getElem?_replicate]
  split <;> rfl

theorem State.extend_none_factFree {st : State} (h : st.FactFree) : (st.extend none).FactFree := by
  intro i
  cases i with | zero => rfl | succ i => exact h i

def Run.Clean : Run → Prop
  | .running _ _ => True
  | .stopped _ st _ => st.FactFree

theorem Run.step_clean (L : Limits) {r : Run} (h : r.Clean) (a : Action) : (r.step L a).Clean := by
  cases r with
  | running st b =>
    simp only [Run.step]
    split
    · trivial
    · cases a <;> first
        | exact State.extend_none_factFree st.forgetAll_factFree
        | exact State.forgetAll_factFree _
  | stopped =>
    cases a <;> first
      | exact State.extend_none_factFree h
      | exact State.forgetAll_factFree _

theorem Run.stopped_no_revive (L : Limits) (f st b a) (h : State.FactFree st) :
    (Run.step L (.stopped f st b) a).state.FactFree := by
  cases a <;> first
    | exact State.extend_none_factFree h
    | exact State.forgetAll_factFree _

/-- 通常の束縛は At の費用を加算せず、事実を作らない。 -/
theorem unknown_cost (st : State) : actionCost st .unknown = 0 ∧ transfer st .unknown = none := ⟨rfl,rfl⟩

/-- 忘却は位置を保ち、束縛を作る段は共有の fresh を一回だけ進める。 -/
theorem Run.step_scope (L : Limits) (r : Run) (a : Action) :
    (r.step L a).state.scope = if a = .join then r.state.scope else r.state.scope.fresh := by
  cases r with
  | running st b =>
    simp only [Run.step]
    split <;> cases a <;> rfl
  | stopped => cases a <;> rfl

end Benitoite.Release.Refinement.Surface.AtScopeLower
