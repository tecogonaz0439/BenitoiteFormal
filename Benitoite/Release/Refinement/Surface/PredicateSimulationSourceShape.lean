import Benitoite.Release.Refinement.Surface.PredicateSimulationProjectionInputs

/-! # 実際の解決が保つ、呼出しの頭と直接値の構文 -/
namespace Benitoite.Release.Refinement.Surface.PredicateSimulation
noncomputable section

private theorem projected_no_head {rows source entry expression output}
    (resolved : PredicateProjectionCalls.resolve rows source entry expression = some output) :
    directCallee output = none ∧ output.valueOf? = none ∧ output.fieldValueOf? = none := by
  unfold PredicateProjectionCalls.resolve at resolved
  obtain ⟨parsed, parse, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨pair, candidate, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  rcases pair with ⟨projection, types⟩
  obtain ⟨key, lookup, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨term, observed, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  cases resolved
  exact ⟨rfl, rfl, rfl⟩

private theorem scalar_no_head {key entry expression output}
    (resolved : PredicateCalls.resolvedCall key entry expression = some output) :
    directCallee output = none ∧ output.valueOf? = none ∧ output.fieldValueOf? = none := by
  obtain ⟨value, term, parsed, observed, encoded, rest⟩ := PredicateCalls.resolvedCall_desugar resolved (fun _ _ => none) .other
  cases encoded
  exact ⟨rfl, rfl, rfl⟩

/-- 元の公開呼出しを解決しても、裸の頭や直接値の構文は新しく作らない。 -/
theorem resolveCall_no_head (rows : PredicateProjection.Table.Rows) (source : Program) (name : PrimName)
    (labels : List (Option String)) (positions : List Nat) (arguments : Exprs) :
    directCallee (PredicateProjectionCalls.resolveCall rows source name labels positions arguments) = none ∧
      (PredicateProjectionCalls.resolveCall rows source name labels positions arguments).valueOf? = none ∧
      (PredicateProjectionCalls.resolveCall rows source name labels positions arguments).fieldValueOf? = none := by
  unfold PredicateProjectionCalls.resolveCall
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · rename_i entry target identified
        cases projected : PredicateProjectionCalls.resolve rows source entry target with
        | some output =>
          simpa only [Option.orElse, Option.getD] using projected_no_head projected
        | none =>
          cases selectedKey : PredicateProjectionCalls.scalarName rows entry with
          | none => simp only [Option.orElse, Option.bind, Option.getD]; exact ⟨rfl, rfl, rfl⟩
          | some key =>
            cases scalar : PredicateCalls.resolvedCall key entry target with
            | none => simp only [Option.orElse, Option.bind, Option.getD, scalar]; exact ⟨rfl, rfl, rfl⟩
            | some output => simpa only [Option.orElse, Option.bind, Option.getD, scalar] using scalar_no_head scalar
    · exact ⟨rfl, rfl, rfl⟩

/-- 再帰的な解決は、通常の脱糖が選ぶ直接の呼出しの頭を保つ。 -/
theorem resolveExpr_directCallee (rows : PredicateProjection.Table.Rows) (source : Program) (expression : Expr) :
    directCallee (PredicateProjectionCalls.resolveExpr rows source expression) = directCallee expression := by
  cases expression <;> try rfl
  case tryResultDie type ok err dict showMethod exit inner message => cases message <;> rfl
  case tryOptionDie type someCon noneCon exit inner message => cases message <;> rfl
  case call head labels positions arguments =>
    cases head <;> try rfl
    case primName name types effects ranges =>
      cases types <;> cases effects <;> cases ranges <;> try rfl
      exact (resolveCall_no_head rows source name labels positions _).1

mutual
  theorem resolveExpr_fieldValueOf (rows : PredicateProjection.Table.Rows) (source : Program)
      (expression : Expr) :
      (PredicateProjectionCalls.resolveExpr rows source expression).fieldValueOf? =
        expression.fieldValueOf? := by
    cases expression with
    | paren e =>
      change (Expr.paren (PredicateProjectionCalls.resolveExpr rows source e)).fieldValueOf? =
        (Expr.paren e).fieldValueOf?
      simp only [Expr.fieldValueOf?]
      exact resolveExpr_fieldValueOf rows source e
    | conCall c ts args =>
      simp only [PredicateProjectionCalls.resolveExpr, PredicateCalls.resolveExprWith,
        Expr.fieldValueOf?]
      congr 1
      exact resolveExprsWith_fieldValues rows source args
    | record c ts positions args =>
      simp only [PredicateProjectionCalls.resolveExpr, PredicateCalls.resolveExprWith,
        Expr.fieldValueOf?]
      congr 1
      exact resolveExprsWith_fieldValues rows source args
    | list ty es =>
      simp only [PredicateProjectionCalls.resolveExpr, PredicateCalls.resolveExprWith,
        Expr.fieldValueOf?]
      congr 1
      exact resolveExprsWith_elementValues rows source es
    | tryResultDie _ _ _ _ _ _ _ message => cases message <;> rfl
    | tryOptionDie _ _ _ _ _ message => cases message <;> rfl
    | call head labels positions arguments =>
      cases head <;> try rfl
      case primName name types effects ranges =>
        cases types <;> cases effects <;> cases ranges <;> try rfl
        exact (resolveCall_no_head rows source name labels positions _).2.2
    | _ => rfl
  termination_by structural expression

  theorem resolveExprsWith_fieldValues (rows : PredicateProjection.Table.Rows) (source : Program)
      (expressions : Exprs) :
      (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source)
        expressions).fieldValues? = expressions.fieldValues? := by
    cases expressions with
    | nil => rfl
    | cons e es =>
      simp only [PredicateCalls.resolveExprsWith, Exprs.fieldValues?]
      rw [show PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows source) e =
          PredicateProjectionCalls.resolveExpr rows source e from rfl,
        resolveExpr_fieldValueOf rows source e, resolveExprsWith_fieldValues rows source es]
  termination_by structural expressions

  theorem resolveExprsWith_elementValues (rows : PredicateProjection.Table.Rows) (source : Program)
      (expressions : Exprs) :
      (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source)
        expressions).elementValues? = expressions.elementValues? := by
    cases expressions with
    | nil => rfl
    | cons e es =>
      simp only [PredicateCalls.resolveExprsWith, Exprs.elementValues?]
      rw [show PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows source) e =
          PredicateProjectionCalls.resolveExpr rows source e from rfl,
        resolveExpr_valueOf rows source e, resolveExprsWith_elementValues rows source es]
  termination_by structural expressions

  /-- 再帰的な解決は、valueOf?が直接読む元の値を保つ。括弧は中の式の解決で保つ。 -/
  theorem resolveExpr_valueOf (rows : PredicateProjection.Table.Rows) (source : Program)
      (expression : Expr) :
      (PredicateProjectionCalls.resolveExpr rows source expression).valueOf? =
        expression.valueOf? := by
    cases expression with
    | paren e =>
      change (Expr.paren (PredicateProjectionCalls.resolveExpr rows source e)).valueOf? =
        (Expr.paren e).valueOf?
      simp only [Expr.valueOf?]
      exact resolveExpr_valueOf rows source e
    | conCall c ts args =>
      simp only [PredicateProjectionCalls.resolveExpr, PredicateCalls.resolveExprWith,
        Expr.valueOf?]
      congr 1
      exact resolveExprsWith_fieldValues rows source args
    | record c ts positions args =>
      simp only [PredicateProjectionCalls.resolveExpr, PredicateCalls.resolveExprWith,
        Expr.valueOf?]
      congr 1
      exact resolveExprsWith_fieldValues rows source args
    | tryResultDie _ _ _ _ _ _ _ message => cases message <;> rfl
    | tryOptionDie _ _ _ _ _ message => cases message <;> rfl
    | call head labels positions arguments =>
      cases head <;> try rfl
      case primName name types effects ranges =>
        cases types <;> cases effects <;> cases ranges <;> try rfl
        exact (resolveCall_no_head rows source name labels positions _).2.1
    | _ => rfl
  termination_by structural expression
end

private theorem projected_no_argValue {rows source entry expression output}
    (resolved : PredicateProjectionCalls.resolve rows source entry expression = some output) :
    output.argValueOf? = none := by
  unfold PredicateProjectionCalls.resolve at resolved
  obtain ⟨parsed, parse, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨pair, candidate, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  rcases pair with ⟨projection, types⟩
  obtain ⟨key, lookup, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨term, observed, resolved⟩ := Option.bind_eq_some_iff.mp resolved
  cases resolved
  rfl

private theorem scalar_no_argValue {key entry expression output}
    (resolved : PredicateCalls.resolvedCall key entry expression = some output) :
    output.argValueOf? = none := by
  obtain ⟨value, term, parsed, observed, encoded, rest⟩ := PredicateCalls.resolvedCall_desugar resolved (fun _ _ => none) .other
  cases encoded
  rfl

/-- 元の公開呼出しを解決しても、引数の位置の値の構文（括弧とリストのリテラルを含む）を新しく作らない。 -/
theorem resolveCall_no_argValue (rows : PredicateProjection.Table.Rows) (source : Program) (name : PrimName)
    (labels : List (Option String)) (positions : List Nat) (arguments : Exprs) :
    (PredicateProjectionCalls.resolveCall rows source name labels positions arguments).argValueOf? = none := by
  unfold PredicateProjectionCalls.resolveCall
  split
  · rfl
  · split
    · split
      · rfl
      · rename_i entry target identified
        cases projected : PredicateProjectionCalls.resolve rows source entry target with
        | some output =>
          simpa only [Option.orElse, Option.getD] using projected_no_argValue projected
        | none =>
          cases selectedKey : PredicateProjectionCalls.scalarName rows entry with
          | none => simp only [Option.orElse, Option.bind, Option.getD]; rfl
          | some key =>
            cases scalar : PredicateCalls.resolvedCall key entry target with
            | none => simp only [Option.orElse, Option.bind, Option.getD, scalar]; rfl
            | some output => simpa only [Option.orElse, Option.bind, Option.getD, scalar] using scalar_no_argValue scalar
    · rfl

/-- 再帰的な解決は、リストのリテラルの要素の値を保つ。 -/
theorem resolveExprs_elementValues (rows : PredicateProjection.Table.Rows) (source : Program) (args : Exprs) :
    (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args).elementValues? =
      args.elementValues? := by
  cases args with
  | nil => rfl
  | cons e es =>
    simp only [PredicateCalls.resolveExprsWith, Exprs.elementValues?, ← resolveExprs_elementValues rows source es]
    rw [show (PredicateCalls.resolveExprWith (PredicateProjectionCalls.resolveCall rows source) e).valueOf? = e.valueOf?
      from resolveExpr_valueOf rows source e]
termination_by structural args

/-- 再帰的な解決は、引数の位置の値を保つ。 -/
theorem resolveExpr_argValueOf (rows : PredicateProjection.Table.Rows) (source : Program) (expression : Expr) :
    (PredicateProjectionCalls.resolveExpr rows source expression).argValueOf? = expression.argValueOf? := by
  cases expression
  case paren e =>
    change (Expr.paren (PredicateProjectionCalls.resolveExpr rows source e)).argValueOf? = (Expr.paren e).argValueOf?
    simp only [Expr.argValueOf?]
    exact resolveExpr_argValueOf rows source e
  case list ty args =>
    change (Expr.list ty (PredicateCalls.resolveExprsWith (PredicateProjectionCalls.resolveCall rows source) args)).argValueOf? =
      (Expr.list ty args).argValueOf?
    simp only [Expr.argValueOf?, resolveExprs_elementValues]
  case tryResultDie type ok err dict showMethod exit inner message => cases message <;> rfl
  case tryOptionDie type someCon noneCon exit inner message => cases message <;> rfl
  case call head labels positions arguments =>
    cases head <;> try rfl
    case primName name types effects ranges =>
      cases types <;> cases effects <;> cases ranges <;> try rfl
      exact resolveCall_no_argValue rows source name labels positions _
  all_goals rfl
termination_by structural expression

end
end Benitoite.Release.Refinement.Surface.PredicateSimulation
