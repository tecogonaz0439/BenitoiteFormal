import Benitoite.Release.Refinement.Surface.AtScopeReach

/-! # At の走査と元の先行順の番号の照合 -/
namespace Benitoite.Release.Refinement.Surface.AtScopeLower
open Benitoite.Scope.Inference (Key)
open scoped List
set_option maxHeartbeats 2000000
open ScopeLower (advance argsKey blockSize guardSize)

/-- 記録の静的な出現列。転送と本体の境界は新しい式の番号を使わない。 -/
def Plan.trace : Plan → List (Key × Expr)
  | .skip | .act _ => []
  | .read s => [(s.key,s.expression)]
  | .seq p q => p.trace ++ q.trace
  | .restore p | .enter _ _ p => p.trace

def numbered (key : Key) (es : List Expr) : List (Key × Expr) :=
  es.zipIdx key.surfacePreorder |>.map fun (e,i) => (⟨key.definition,i⟩,e)

theorem numbered_cons (key e es) :
    numbered key (e :: es) = (key,e) :: numbered (advance key 1) es := by
  simp [numbered,advance,List.zipIdx_cons]

theorem numbered_append (key es fs) :
    numbered key (es ++ fs) = numbered key es ++ numbered (advance key es.length) fs := by
  simp [numbered,advance,List.zipIdx_append]

theorem advance_add (key : Key) (n m : Nat) : advance (advance key n) m = advance key (n + m) := by
  simp [advance,Nat.add_assoc]

private theorem action_trace (n : Nat) (a : Plan) (ha : a.trace = []) :
    ((List.replicate n a).foldr Plan.seq .skip).trace = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Plan.trace,ha,ih]

private theorem unknown_actions_trace (n : Nat) :
    ((List.replicate n (Plan.act .unknown)).foldr Plan.seq .skip).trace = [] :=
  action_trace n (Plan.act .unknown) rfl

private theorem arm_trace (ok sc alts) : (armAction ok sc alts).trace = [] := by
  unfold armAction
  split
  · split <;> rfl
  · exact action_trace _ _ rfl

mutual
  /-- 走査した各式は、元の Identity の先行順の同じ番号にあり、順序も保つ。
  埋め込んだ定数本体だけを辿らないので、等号ではなく部分列で述べる。 -/
  theorem lowerExpr_numbered (ok resolve key e ordinary pipe) :
      (lowerExpr ok resolve key e ordinary pipe).trace <+ numbered key (Identity.surfacePreorder e) := by
    rw [lowerExpr.eq_def]
    cases e <;> (try simp only [Plan.trace]) <;> rw [Identity.surfacePreorder.eq_def,numbered_cons]
    all_goals try simp only [List.singleton_append,List.append_nil]
    all_goals apply List.Sublist.cons_cons
    all_goals first
      | exact List.nil_sublist _
      | exact lowerExpr_numbered _ _ _ _ _ _
      | exact lowerExprs_numbered _ _ _ _ _
      | exact lowerHoles_numbered _ _ _ _
      | exact lowerBlock_numbered _ _ _ _ _
      | skip
    all_goals try simp only [numbered_append,List.nil_append,
      advance_add,Identity.surfaceSize,blockSize,argsKey,Nat.add_assoc]
    all_goals first
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerExpr_numbered _ _ _ _ _ _)
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerExprs_numbered _ _ _ _ _)
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerHoles_numbered _ _ _ _)
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerBlock_numbered _ _ _ _ _)
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerArms_numbered _ _ _ _ _ _)
      | exact (lowerBlock_numbered _ _ _ _ _).append (lowerBlock_numbered _ _ _ _ _)
      | exact (lowerBlock_numbered _ _ _ _ _).append (lowerClauses_numbered _ _ _ _)
      | exact (lowerExprs_numbered _ _ _ _ _).append (lowerExprs_numbered _ _ _ _ _)
      | skip
    all_goals try simp only [List.length_append,List.append_assoc]
    all_goals repeat' first
      | exact lowerExpr_numbered _ _ _ _ _ _
      | exact lowerExprs_numbered _ _ _ _ _
      | exact lowerBlock_numbered _ _ _ _ _
      | apply List.Sublist.append
    all_goals split <;> first
      | exact List.Sublist.refl _
      | exact lowerExpr_numbered _ _ _ _ _ _

  termination_by sizeOf e
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem lowerExprs_numbered (ok resolve key es ordinary) :
      (lowerExprs ok resolve key es ordinary).trace <+ numbered key (Identity.preorderExprs es) := by
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [lowerExprs,Plan.trace,Identity.preorderExprs,numbered_append]
      exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerExprs_numbered _ _ _ _ _)

  termination_by sizeOf es
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem lowerHoles_numbered (ok resolve key es) :
      (lowerHoles ok resolve key es).trace <+ numbered key (Identity.preorderHoles es) := by
    cases es with
    | nil => exact .refl _
    | hole _ _ _ rest => exact lowerHoles_numbered _ _ _ rest
    | expr _ _ e rest =>
      simp only [lowerHoles,Plan.trace,Identity.preorderHoles,numbered_append]
      exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerHoles_numbered _ _ _ _)

  termination_by sizeOf es
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem lowerBlock_numbered (ok resolve mode key body) :
      (lowerBlock ok resolve mode key body).trace <+ numbered key (Identity.preorderBlock body) := by
    cases body <;> simp only [lowerBlock,Plan.trace,Identity.preorderBlock,numbered_append,
      List.nil_append,unknown_actions_trace]
    all_goals first
      | exact .refl _
      | exact lowerBlock_numbered _ _ _ _ _
      | exact lowerExpr_numbered _ _ _ _ _ _
      | exact (lowerExpr_numbered _ _ _ _ _ _).append (lowerBlock_numbered _ _ _ _ _)

  termination_by sizeOf body
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem lowerArms_numbered (ok resolve mode sc key arms) :
      (lowerArms ok resolve mode sc key arms).trace <+ numbered key (Identity.preorderArms arms) := by
    cases arms with
    | nil => exact .refl _
    | cons alts guard body rest =>
      cases guard <;> simp only [lowerArms,Plan.trace,Identity.preorderArms,arm_trace,
        numbered_append,guardSize,List.nil_append,advance,Identity.surfaceSize,blockSize,
        List.length_append,Nat.add_zero,Nat.zero_add]
      all_goals first
        | exact (lowerBlock_numbered _ _ _ _ _).append (lowerArms_numbered _ _ _ _ _ _)
        | exact ((lowerExpr_numbered _ _ _ _ _ _).append (lowerBlock_numbered _ _ _ _ _)).append
            (lowerArms_numbered _ _ _ _ _ _)

  termination_by sizeOf arms
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

  theorem lowerClauses_numbered (ok resolve key clauses) :
      (lowerClauses ok resolve key clauses).trace <+ numbered key (Identity.preorderClauses clauses) := by
    cases clauses with
    | nil => exact .refl _
    | cons =>
      simp only [lowerClauses,Plan.trace,Identity.preorderClauses,numbered_append]
      exact (lowerBlock_numbered _ _ _ _ _).append (lowerClauses_numbered _ _ _ _)
  termination_by sizeOf clauses
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)

end

/-- 抽象状態や予算によらず、記録の出現列は走査の静的な出現列と一致する。 -/
theorem analyze_trace (L : ScopeState.Limits) (p : Plan) (r : Run) :
    ((analyze L p r).2.map fun rec => (rec.site.key,rec.site.expression)) = p.trace := by
  induction p generalizing r with
  | skip | read | act => rfl
  | seq p q ihp ihq => simp only [analyze,List.map_append,ihp,ihq,Plan.trace]
  | restore p ih => exact ih r
  | enter n nr p ih => exact ih _

/-- At の全記録は元の出現一覧の同じ番号にあり、パイプでも再採番しない。 -/
theorem analyzeBody_occurrences {ok resolve L key scope body rec}
    (h : rec ∈ (analyzeBody ok resolve L key scope body).2) :
    (rec.site.key,rec.site.expression) ∈ ScopeAccept.occurrences key body := by
  have hm : (rec.site.key,rec.site.expression) ∈
      ((analyzeBody ok resolve L key scope body).2.map fun rec => (rec.site.key,rec.site.expression)) :=
    List.mem_map.mpr ⟨rec,h,rfl⟩
  unfold analyzeBody at hm
  rw [analyze_trace] at hm
  exact (lowerBlock_numbered ok resolve .normal key body).subset hm

/-- 到達関係も同じ元の出現の番号を使う。 -/
theorem reach_occurrences {ok resolve key θ env body θ' env' site}
    (hne : ok ≠ "Result.Error") (h : AtScopeReach ok resolve key θ env body θ' env' site) :
    (site.key,site.expression) ∈ ScopeAccept.occurrences key body := by
  let L : ScopeState.Limits := ⟨⟨0,0⟩,⟨0,0⟩⟩
  obtain ⟨rec,hr,hs,_⟩ := analyzeBody_sound (scope := ⟨[],0⟩) hne L h
  simpa only [hs] using analyzeBody_occurrences hr

end Benitoite.Release.Refinement.Surface.AtScopeLower
