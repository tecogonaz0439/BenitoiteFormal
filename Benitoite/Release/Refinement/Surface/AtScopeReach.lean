import Benitoite.Release.Refinement.Surface.AtScopeLower

/-! # At の追加の到達関係と全記録の健全性

中間の木の具体の評価は、解析の状態・予算を参照しない。表層の本体から lowerBlock で作った木へ
到達関係を適用する。旧 ReachAtBlock と核の全実行との一般の一致を仮定しない。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeLower
open Benitoite.Scope.Inference (Key)
open AtScopeState
open ScopeState (Limits)

/-- 正常に終えた走査部分の具体の局所。enter の入口は任意の値と新しい範囲の front を持つ。 -/
inductive Eval (ok : ConName) : List RangeExpr → Locals → Plan → Locals → Prop where
  | skip {θ env} : Eval ok θ env .skip env
  | read {θ env site} : Eval ok θ env (.read site) env
  | act {θ env env' a} : ActionEval ok θ env a env' → Eval ok θ env (.act a) env'
  | seq {θ env env' env'' p q} : Eval ok θ env p env' → Eval ok θ env' q env'' →
      Eval ok θ env (.seq p q) env''
  | restore {θ env env' p} : Eval ok θ env p env' → Eval ok θ env (.restore p) env
  | enter {θ env env0 env' n nr p front} : front.length = nr →
      Eval ok (front ++ θ) env0 p env' → Eval ok θ env (.enter n nr p) env

/-- 使用地点の具体の到達。分岐の先へは前部分の正常評価が必要であり、型から事実を仮定しない。 -/
inductive Reach (ok : ConName) :
    List RangeExpr → Locals → Plan → List RangeExpr → Locals → Site → Prop where
  | here {θ env site} : Reach ok θ env (.read site) θ env site
  | left {θ env p q θ' env' site} : Reach ok θ env p θ' env' site →
      Reach ok θ env (.seq p q) θ' env' site
  | right {θ env envA p q θ' env' site} : Eval ok θ env p envA → Reach ok θ envA q θ' env' site →
      Reach ok θ env (.seq p q) θ' env' site
  | restore {θ env p θ' env' site} : Reach ok θ env p θ' env' site →
      Reach ok θ env (.restore p) θ' env' site
  | enter {θ env env0 n nr p front θ' env' site} : front.length = nr →
      Reach ok (front ++ θ) env0 p θ' env' site → Reach ok θ env (.enter n nr p) θ' env' site

abbrev AtScopeReach (ok : ConName) (resolve : Resolve) (key : Key) (θ : List RangeExpr)
    (env : Locals) (body : Block) := Reach ok θ env (lowerBlock ok resolve .normal key body)

theorem eval_models {ok θ env p env'} (hne : ok ≠ "Result.Error") (L : Limits)
    (h : Eval ok θ env p env') {r : Run} (hm : r.state.Models ok θ env) :
    (analyze L p r).1.state.Models ok θ env' := by
  induction h generalizing r with
  | skip | read => exact hm
  | act he => exact Run.step_models hne L hm he
  | seq _ _ ihp ihq => exact ihq (ihp hm)
  | restore _ _ => exact rejoin_models hm _
  | enter _ _ _ => exact Run.leave_models hm _

/-- 各使用地点の記録は、その地点へ到達した全ての具体の局所に対応する。 -/
theorem reach_sound {ok θ env p θ' env' site} (hne : ok ≠ "Result.Error") (L : Limits)
    (h : Reach ok θ env p θ' env' site) {r : Run} (hm : r.state.Models ok θ env) :
    ∃ rec, rec ∈ (analyze L p r).2 ∧ rec.site = site ∧ rec.state.Models ok θ' env' := by
  induction h generalizing r with
  | @here θ env site => exact ⟨⟨site,r.state,r.exceeded⟩,by simp [analyze],rfl,hm⟩
  | left _ ih =>
    obtain ⟨rec,hr,hs,hmod⟩ := ih hm
    exact ⟨rec,List.mem_append_left _ hr,hs,hmod⟩
  | right he _ ih =>
    obtain ⟨rec,hr,hs,hmod⟩ := ih (eval_models hne L he hm)
    exact ⟨rec,List.mem_append_right _ hr,hs,hmod⟩
  | restore _ ih => exact ih hm
  | enter _ _ ih => exact ih (Run.enter_models _ _ _ _ _)

theorem analyzeBody_sound {ok resolve key θ env body θ' env' site scope}
    (hne : ok ≠ "Result.Error") (L : Limits)
    (h : AtScopeReach ok resolve key θ env body θ' env' site) :
    ∃ rec, rec ∈ (analyzeBody ok resolve L key scope body).2 ∧ rec.site = site ∧
      rec.state.Models ok θ' env' :=
  reach_sound hne L h (State.empty_models _ _ _ _)

/-- 記録が同じ成功値を指すなら、同じ snapshot での静的上限への所属が得られる。 -/
theorem analyzeBody_checked {ok resolve key θ env body θ' env' site scope}
    (hne : ok ≠ "Result.Error") (L : Limits)
    (h : AtScopeReach ok resolve key θ env body θ' env' site) :
    ∃ rec, rec ∈ (analyzeBody ok resolve L key scope body).2 ∧ rec.site = site ∧
      ∀ i o v, rec.state.checked? i = some o → env'[i]? = some (some v) → AtCheckedModels θ' o v := by
  obtain ⟨rec,hr,hs,hm⟩ := analyzeBody_sound (scope := scope) hne L h
  exact ⟨rec,hr,hs,fun _ _ _ hf hv => State.checked_models hm hf hv⟩

/-! ## 予算超過後の全記録の忘却 -/

theorem Run.enter_clean (scope) {r : Run} : (r.enter scope).Clean := by
  cases r with
  | running => trivial
  | stopped f st b =>
    simp only [Run.enter]
    split
    · exact State.empty_factFree _
    · trivial

theorem Run.leave_clean {r : Run} (h : r.Clean) (inner : Run) : (r.leave inner).Clean := by
  cases inner with
  | running => cases r <;> exact h
  | stopped f st b =>
    simp only [Run.leave]
    split
    · exact State.forgetAll_factFree _
    · cases r <;> exact h

theorem rejoin_clean {r : Run} (h : r.Clean) (inner : Run) : (rejoin r inner).Clean := by
  cases inner with
  | running => cases r <;> exact h
  | stopped => exact State.forgetAll_factFree _

def Record.Clean (rec : Record) : Prop := rec.exceeded.isSome = true → rec.state.FactFree

theorem analyze_clean (L : Limits) (p : Plan) {r : Run} (h : r.Clean) :
    (analyze L p r).1.Clean ∧ ∀ rec ∈ (analyze L p r).2, rec.Clean := by
  induction p generalizing r with
  | skip => exact ⟨h,by simp [analyze]⟩
  | read s =>
    refine ⟨h,?_⟩
    intro rec hr
    simp only [analyze,List.mem_singleton] at hr
    subst rec
    cases r with
    | running => simp [Record.Clean,Run.exceeded]
    | stopped => exact fun _ => h
  | act a => exact ⟨Run.step_clean L h a,by simp [analyze]⟩
  | seq p q ihp ihq =>
    obtain ⟨hp,hpr⟩ := ihp h
    obtain ⟨hq,hqr⟩ := ihq hp
    refine ⟨hq,?_⟩
    intro rec hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hpr rec hr
    · exact hqr rec hr
  | restore p ih =>
    obtain ⟨_,hr⟩ := ih h
    exact ⟨rejoin_clean h _,hr⟩
  | enter n nr p ih =>
    obtain ⟨_,hr⟩ := ih (Run.enter_clean _)
    exact ⟨Run.leave_clean h _,hr⟩

theorem analyzeBody_budget_forget (ok resolve L key scope body) :
    ∀ rec ∈ (analyzeBody ok resolve L key scope body).2,
      rec.exceeded.isSome = true → rec.state.FactFree :=
  (analyze_clean L _ (r := .running (State.empty scope) .initial) trivial).2

/-- 全体超過は本体への出入りで回復しない。 -/
theorem whole_enter_stopped {f : ScopeState.LimitFailure} (hf : f.scope = .whole) (scope st b) :
    (Run.enter scope (.stopped f st b)).exceeded = some f := by
  simp [Run.enter,hf,Run.exceeded]

/-- 節の front の後に、外側の範囲番号を同じ順で置く。 -/
theorem close_outer_shift (front θ : List RangeExpr) (i : Nat) :
    close (front ++ θ) (.rvar (front.length + i)) = close θ (.rvar i) := by
  simp [close,List.getElem?_append,show ¬ front.length + i < front.length by omega]

/-- 新しく導入した範囲の番号は、同じ front の中だけを読む。 -/
theorem close_clause_local (front θ : List RangeExpr) (i : Nat) (hi : i < front.length) :
    close (front ++ θ) (.rvar i) = front[i]? := by
  simp [close,List.getElem?_append,hi]

/-- 通常の検査器が節へ型を移す shiftIndex と同じ番号の移し方である。 -/
theorem close_checkRangeShift (front θ : List RangeExpr) (i : Nat) :
    close (front ++ θ) (.rvar (shiftIndex front.length 0 i)) = close θ (.rvar i) := by
  simpa [shiftIndex,Nat.add_comm] using close_outer_shift front θ i

end Benitoite.Release.Refinement.Surface.AtScopeLower
