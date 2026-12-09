import Benitoite.Release.Refinement.Surface.CheckPreparation
import Benitoite.Release.Refinement.Surface.PredicateProjectionCalls

/-!
# 準備の変換とソースの有限支持

正規名の準備は、形成した本体に内部の述語の解決（`PredicateProjectionCalls.resolveBlock`）を施し、組み込みの表に
内部の述語の行を加える。原子の一覧が同じで、加えた行の署名の範囲の像が一覧に収まるなら、ソースの有限支持
（`CheckSource.BlockSupport`）は表を替えても保たれる。解決は呼出し一つを内部の形に写すだけなので、呼出しの解決が
支持を保てば本体全体の支持も保たれる（設計書 07-04「Scope of the formalization with refinements」）。
-/
namespace Benitoite.Release.Refinement.Surface.CheckSource
open CheckArguments

section Transport
set_option linter.unusedSectionVars false
variable {q₁ q₂ : CheckFormation.Input} {B₁ B₂ : Builtins}
  (atoms : q₁.atoms = q₂.atoms)
  (sigs : ∀ b s, B₂.sig b = some s → B₁.sig b = some s ∨
    ∀ rs, (Tel.rawMapRanges (rangeAt 0 rs) s.tel).Support (· ∈ q₂.atoms))
include atoms sigs

/-- 呼出しの頭の具体化の支持は、同じ原子の一覧と、範囲の像の支持を持つ署名へ移る。 -/
theorem headInputsSupport_transport (e : Expr) :
    HeadInputsSupport q₁ B₁ e → HeadInputsSupport q₂ B₂ e := by
  cases e
  case primName b ts es xs =>
    intro h
    simp only [HeadInputsSupport] at h ⊢
    refine ⟨atoms ▸ h.1, atoms ▸ h.2.1, ?_⟩
    intro rs hrs s hs
    rcases sigs b s hs with old | added
    · exact atoms ▸ h.2.2 rs hrs s old
    · exact added rs
  all_goals simp only [HeadInputsSupport]
  all_goals repeat' first
    | exact id
    | exact fun h => atoms ▸ h
    | apply And.imp

mutual
  theorem exprSupport_transport (x : Expr) : ExprSupport q₁ B₁ x → ExprSupport q₂ B₂ x := by
    cases x <;> simp only [ExprSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem exprsSupport_transport (x : Exprs) : ExprsSupport q₁ B₁ x → ExprsSupport q₂ B₂ x := by
    cases x <;> simp only [ExprsSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem messageSupport_transport (x : Option Expr) : MessageSupport q₁ B₁ x → MessageSupport q₂ B₂ x := by
    cases x <;> simp only [MessageSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem holesSupport_transport (x : HoleArgs) : HolesSupport q₁ B₁ x → HolesSupport q₂ B₂ x := by
    cases x <;> simp only [HolesSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem armsSupport_transport (x : Arms) : ArmsSupport q₁ B₁ x → ArmsSupport q₂ B₂ x := by
    cases x <;> simp only [ArmsSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem clausesSupport_transport (x : Clauses) : ClausesSupport q₁ B₁ x → ClausesSupport q₂ B₂ x := by
    cases x <;> simp only [ClausesSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem blockSupport_transport (x : Block) : BlockSupport q₁ B₁ x → BlockSupport q₂ B₂ x := by
    cases x <;> simp only [BlockSupport]
    all_goals repeat' first
      | exact id
      | exact fun h => atoms ▸ h
      | apply And.imp
      | exact headInputsSupport_transport atoms sigs _
      | (intro h rs hrs s hs
         rcases sigs _ s hs with old | added
         · exact atoms ▸ h rs hrs s old
         · exact added rs)
      | apply exprSupport_transport
      | apply exprsSupport_transport
      | apply messageSupport_transport
      | apply holesSupport_transport
      | apply armsSupport_transport
      | apply clausesSupport_transport
      | apply blockSupport_transport
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end
end Transport

end Benitoite.Release.Refinement.Surface.CheckSource

namespace Benitoite.Release.Refinement.Surface.PredicateCalls
open CheckSource CheckArguments

section Resolve
set_option linter.unusedSectionVars false
variable {q : CheckFormation.Input} {B : Builtins}
  (r : PrimName → List (Option String) → List Nat → Exprs → Expr)
  (rOK : ∀ n ls ps args, ExprsSupport q B args → ExprSupport q B (r n ls ps args))
include rOK

mutual
  theorem resolveExprWith_support (x : Expr) : ExprSupport q B x → ExprSupport q B (resolveExprWith r x) := by
    cases x
    case call f labels positions args =>
      cases f
      case primName name ts es rs =>
        cases ts <;> cases es <;> cases rs <;> simp only [resolveExprWith, ExprSupport, MessageSupport]
        all_goals repeat' first
          | exact id
          | apply And.imp
          | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
          | apply resolveExprWith_support
          | apply resolveExprsWith_support
          | apply resolveHolesWith_support
          | apply resolveArmsWith_support
          | apply resolveClausesWith_support
          | apply resolveBlockWith_support
          | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
      all_goals simp only [resolveExprWith, ExprSupport, MessageSupport]
      all_goals repeat' first
        | exact id
        | apply And.imp
        | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
        | apply resolveExprWith_support
        | apply resolveExprsWith_support
        | apply resolveHolesWith_support
        | apply resolveArmsWith_support
        | apply resolveClausesWith_support
        | apply resolveBlockWith_support
        | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
    case tryResultDie ty ok err dict showMethod exit e msg =>
      cases msg <;> simp only [resolveExprWith, ExprSupport, MessageSupport]
      all_goals repeat' first
        | exact id
        | apply And.imp
        | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
        | apply resolveExprWith_support
        | apply resolveExprsWith_support
        | apply resolveHolesWith_support
        | apply resolveArmsWith_support
        | apply resolveClausesWith_support
        | apply resolveBlockWith_support
        | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
    case tryOptionDie ty someCon noneCon exit e msg =>
      cases msg <;> simp only [resolveExprWith, ExprSupport, MessageSupport]
      all_goals repeat' first
        | exact id
        | apply And.imp
        | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
        | apply resolveExprWith_support
        | apply resolveExprsWith_support
        | apply resolveHolesWith_support
        | apply resolveArmsWith_support
        | apply resolveClausesWith_support
        | apply resolveBlockWith_support
        | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
    all_goals simp only [resolveExprWith, ExprSupport]
    all_goals repeat' first
      | exact id
      | apply And.imp
      | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
      | apply resolveExprWith_support
      | apply resolveExprsWith_support
      | apply resolveHolesWith_support
      | apply resolveArmsWith_support
      | apply resolveClausesWith_support
      | apply resolveBlockWith_support
      | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem resolveExprsWith_support (x : Exprs) : ExprsSupport q B x → ExprsSupport q B (resolveExprsWith r x) := by
    cases x <;> simp only [resolveExprsWith, ExprsSupport]
    all_goals repeat' first
      | exact id
      | apply And.imp
      | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
      | apply resolveExprWith_support
      | apply resolveExprsWith_support
      | apply resolveHolesWith_support
      | apply resolveArmsWith_support
      | apply resolveClausesWith_support
      | apply resolveBlockWith_support
      | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem resolveHolesWith_support (x : HoleArgs) : HolesSupport q B x → HolesSupport q B (resolveHolesWith r x) := by
    cases x <;> simp only [resolveHolesWith, HolesSupport]
    all_goals repeat' first
      | exact id
      | apply And.imp
      | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
      | apply resolveExprWith_support
      | apply resolveExprsWith_support
      | apply resolveHolesWith_support
      | apply resolveArmsWith_support
      | apply resolveClausesWith_support
      | apply resolveBlockWith_support
      | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem resolveClausesWith_support (x : Clauses) : ClausesSupport q B x → ClausesSupport q B (resolveClausesWith r x) := by
    cases x <;> simp only [resolveClausesWith, ClausesSupport]
    all_goals repeat' first
      | exact id
      | apply And.imp
      | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
      | apply resolveExprWith_support
      | apply resolveExprsWith_support
      | apply resolveHolesWith_support
      | apply resolveArmsWith_support
      | apply resolveClausesWith_support
      | apply resolveBlockWith_support
      | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem resolveBlockWith_support (x : Block) : BlockSupport q B x → BlockSupport q B (resolveBlockWith r x) := by
    cases x <;> simp only [resolveBlockWith, BlockSupport]
    all_goals repeat' first
      | exact id
      | apply And.imp
      | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
      | apply resolveExprWith_support
      | apply resolveExprsWith_support
      | apply resolveHolesWith_support
      | apply resolveArmsWith_support
      | apply resolveClausesWith_support
      | apply resolveBlockWith_support
      | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
  theorem resolveArmsWith_support (x : Arms) : ArmsSupport q B x → ArmsSupport q B (resolveArmsWith r x) := by
    cases x with
    | nil => exact id
    | cons alts guard body rest =>
      cases guard <;> simp only [resolveArmsWith, ArmsSupport, MessageSupport]
      all_goals repeat' first
        | exact id
        | apply And.imp
        | (intro h; exact rOK _ _ _ _ (resolveExprsWith_support _ h.2))
        | apply resolveExprWith_support
        | apply resolveExprsWith_support
        | apply resolveHolesWith_support
        | apply resolveArmsWith_support
        | apply resolveClausesWith_support
        | apply resolveBlockWith_support
        | (intro h; refine resolveExprWith_support _ ?_; simp only [ExprSupport]; exact h)
  termination_by sizeOf x
  decreasing_by all_goals (subst_vars; simp_wf <;> omega)
end
end Resolve

end Benitoite.Release.Refinement.Surface.PredicateCalls

namespace Benitoite.Release.Refinement.Surface.PredicateProjectionCalls
open CheckSource CheckArguments PredicateRows

private theorem stripParens_support {q B} (e : Expr) (h : ExprSupport q B e) :
    ExprSupport q B (PredicateCalls.stripParens e) := by
  cases e <;> try exact h
  case paren e => exact stripParens_support e h
termination_by structural e

private theorem argument_support {q B} (args : Exprs) (h : ExprsSupport q B args) :
    ∀ e ∈ PredicateCalls.expressions args, ExprSupport q B e := by
  cases args with
  | nil => intro e h; cases h
  | cons e args => exact List.forall_mem_cons.mpr ⟨h.1, argument_support args h.2⟩
termination_by structural args

private theorem fieldAt_mem {α : Type} {n : Nat} (positions : List Nat) (values : List α) :
    ∀ v, fieldAt n positions values = some v → v ∈ values := by
  induction positions generalizing values with
  | nil => intro v h; cases h
  | cons p ps ih =>
    cases values with
    | nil => intro v h; cases h
    | cons a as =>
      intro v h
      simp only [fieldAt] at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih as v h)

private theorem recordField_support {q B args} (h : ExprsSupport q B args) (n : Nat) (positions : List Nat) :
    ∀ e ∈ recordFields n positions (PredicateCalls.expressions args) .unit, ExprSupport q B e := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  cases selected : fieldAt i positions (PredicateCalls.expressions args) with
  | none => simp [selected, ExprSupport]
  | some selectedExpr =>
    simpa only [selected, Option.getD_some] using
      argument_support args h selectedExpr (fieldAt_mem positions _ selectedExpr selected)

private theorem identified_support {q B api args entry target}
    (h : PredicateCalls.identify api args = some (entry, target))
    (supported : ∀ e ∈ args, ExprSupport q B e) : ExprSupport q B target := by
  have shape := PredicateCalls.identify_spec h
  have member : target ∈ args.map PredicateCalls.stripParens := by
    generalize args.map PredicateCalls.stripParens = xs at *
    cases shape <;> simp
  obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp member
  exact stripParens_support arg (supported arg ha)

private theorem resolved_support {q B p e root value term steps}
    (h : PredicateAccessorTargets.Resolved p e root value term steps)
    (he : ExprSupport q B e) :
    ExprSupport q B root ∧ ∀ step ∈ steps, Ty.SupportList (· ∈ q.atoms) step.types := by
  induction h with
  | value => exact ⟨he, by simp⟩
  | paren _ _ ih => exact ih he
  | accessor _ _ _ _ _ _ _ _ ih =>
    have supported := ih he.2.1
    exact ⟨supported.1, fun step h => by
      rcases List.mem_append.mp h with old | new
      · exact supported.2 step old
      · have e := List.mem_singleton.mp new
        subst step
        exact he.1.1⟩

private theorem candidate_support {q : CheckFormation.Input} {p source entry projection types}
    {target : PredicateAccessorTargets.Parsed p source}
    (h : candidate target entry = some (projection, types))
    (hs : ∀ step ∈ target.steps, Ty.SupportList (· ∈ q.atoms) step.types) :
    Ty.SupportList (· ∈ q.atoms) types := by
  cases found : target.steps with
  | nil => simp [candidate, found] at h
  | cons first rest =>
    simp only [candidate, found] at h
    split at h
    · cases h
      exact hs first (by rw [found]; exact List.mem_cons_self)
    · cases h

private theorem scalarResult_support (atoms : List Atom) (entry : Entry) (term : Term) :
    (entry.result term).Support (· ∈ atoms) := by
  unfold Entry.result
  exact True.intro

private theorem projectionResult_support (atoms : List Atom) (projection : PredicateProjection.Projection)
    (term : Term) : (projection.result term).Support (· ∈ atoms) := by
  exact scalarResult_support atoms projection.entry _


private theorem scalar_support {q B D name entry target resolved}
    (table : HeadTableSupport q.atoms D B)
    (h : PredicateCalls.resolvedCall name entry target = some resolved)
    (ht : ExprSupport q B target) : ExprSupport q B resolved := by
  unfold PredicateCalls.resolvedCall at h
  obtain ⟨value, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨term, ht', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨primitive_empty_support table trivial, ⟨stripParens_support target ht, trivial⟩,
    scalarResult_support q.atoms entry _, ⟨by simp [Eff.empty], trivial⟩⟩

private theorem projection_support {q B D rows p entry source output}
    (table : HeadTableSupport q.atoms D B)
    (h : resolve rows p entry source = some output)
    (hs : ExprSupport q B source) : ExprSupport q B output := by
  unfold resolve at h
  obtain ⟨target, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨projection, types⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨name, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨term, ht, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ht' := resolved_support target.sound hs
  exact ⟨primitive_empty_support table (candidate_support hc ht'.2),
    ⟨ht'.1, hs, trivial⟩, projectionResult_support q.atoms projection _, ⟨by simp [Eff.empty], trivial⟩⟩

/-- 公開の判定の呼出し一つの解決は、引数の支持から結果の式の支持を得る。 -/
theorem resolveCall_support {q B D rows p name labels positions args}
    (table : HeadTableSupport q.atoms D B) (ha : ExprsSupport q B args) :
    ExprSupport q B (resolveCall rows p name labels positions args) := by
  have fallback : ExprSupport q B (.call (.primName name [] [] []) labels positions args) :=
    ⟨primitive_empty_support table trivial, ha⟩
  unfold resolveCall
  split
  · exact fallback
  · rename_i api hap
    split
    · split
      · exact fallback
      · rename_i entry target hid
        have hs := identified_support hid (recordField_support ha api.inputs.length positions)
        cases found : resolve rows p entry target with
        | some output =>
          simpa only [found, Option.orElse_some, Option.getD_some] using projection_support table found hs
        | none =>
          simp only [found, Option.orElse_none]
          cases nameFound : scalarName rows entry with
          | none => simpa only [nameFound, Option.bind_none, Option.getD_none] using fallback
          | some key =>
            simp only [nameFound, Option.bind_some]
            cases result : PredicateCalls.resolvedCall key entry target with
            | none => simpa only [result, Option.getD_none] using fallback
            | some output =>
              simpa only [result, Option.getD_some] using scalar_support table result hs
    · exact fallback

/-- 欄と値の判定の解決は、関数と節の本体の支持を保つ。 -/
theorem resolveBlock_support {q : CheckFormation.Input} {B D rows p} (table : HeadTableSupport q.atoms D B)
    (b : Block) (h : BlockSupport q B b) : BlockSupport q B (resolveBlock rows p b) :=
  PredicateCalls.resolveBlockWith_support (resolveCall rows p)
    (fun _ _ _ _ ha => resolveCall_support table ha) b h

end Benitoite.Release.Refinement.Surface.PredicateProjectionCalls
