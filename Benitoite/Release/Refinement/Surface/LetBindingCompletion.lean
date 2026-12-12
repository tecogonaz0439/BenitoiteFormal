import Benitoite.Release.Refinement.Surface.LetBindingSource

/-! # 本体の形と位置を保つ束縛型の補完 -/
namespace Benitoite.Release.Refinement.Surface.LetBindingSource

mutual
  def completeExpr (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : Expr → Expr
    | .constE a e => .constE a e
    | .paren e => .paren (completeExpr cs table (path ++ [0]) e)
    | .block b => .block (completeBlock cs table (path ++ [0]) b)
    | .builderOp op i es k => .builderOp op i (completeExprs cs table (path ++ [0]) es) k
    | .conCall c ts es => .conCall c ts (completeExprs cs table (path ++ [0]) es)
    | .record c ts positions es => .record c ts positions (completeExprs cs table (path ++ [0]) es)
    | .recordUpdate c ts n positions e es => .recordUpdate c ts n positions (completeExpr cs table (path ++ [0]) e) (completeExprs cs table (path ++ [1]) es)
    | .call f labels positions es => .call (completeExpr cs table (path ++ [0]) f) labels positions (completeExprs cs table (path ++ [1]) es)
    | .pipe e f => .pipe (completeExpr cs table (path ++ [0]) e) (completeExpr cs table (path ++ [1]) f)
    | .partialCall f names args ret eff => .partialCall (completeExpr cs table (path ++ [0]) f) names (completeHoles cs table (path ++ [1]) args) ret eff
    | .partialCon c ts args => .partialCon c ts (completeHoles cs table (path ++ [0]) args)
    | .binary op t e f => .binary op t (completeExpr cs table (path ++ [0]) e) (completeExpr cs table (path ++ [1]) f)
    | .neg t e => .neg t (completeExpr cs table (path ++ [0]) e)
    | .not e => .not (completeExpr cs table (path ++ [0]) e)
    | .and e f => .and (completeExpr cs table (path ++ [0]) e) (completeExpr cs table (path ++ [1]) f)
    | .or e f => .or (completeExpr cs table (path ++ [0]) e) (completeExpr cs table (path ++ [1]) f)
    | .list t es => .list t (completeExprs cs table (path ++ [0]) es)
    | .listSpread t f before e after => .listSpread t (completeExpr cs table (path ++ [0]) f) (completeExprs cs table (path ++ [1]) before) (completeExpr cs table (path ++ [2]) e) (completeExprs cs table (path ++ [3]) after)
    | .interpolation parts es fs => .interpolation parts (completeExprs cs table (path ++ [0]) es) (completeExprs cs table (path ++ [1]) fs)
    | .lam ns ps r ef b => .lam ns ps r ef (completeBlock cs table (path ++ [0]) b)
    | .ite e b c => .ite (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) b) (completeBlock cs table (path ++ [2]) c)
    | .elseIf e b f => .elseIf (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) b) (completeExpr cs table (path ++ [2]) f)
    | .ifOnly e b => .ifOnly (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) b)
    | .matchE t e arms => .matchE t (completeExpr cs table (path ++ [0]) e) (completeArms cs table (path ++ [1]) arms)
    | .returnE t e => .returnE t (completeExpr cs table (path ++ [0]) e)
    | .tryResult ts ok err e => .tryResult ts ok err (completeExpr cs table (path ++ [0]) e)
    | .tryOption ts someCon noneCon e => .tryOption ts someCon noneCon (completeExpr cs table (path ++ [0]) e)
    | .tryResultDie t ok err d m exit e message => .tryResultDie t ok err d m exit (completeExpr cs table (path ++ [0]) e) (match message with | none => none | some m => some (completeExpr cs table (path ++ [1]) m))
    | .tryOptionDie t someCon noneCon exit e message => .tryOptionDie t someCon noneCon exit (completeExpr cs table (path ++ [0]) e) (match message with | none => none | some m => some (completeExpr cs table (path ++ [1]) m))
    | .withE o e b => .withE o (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) b)
    | .lazyE b => .lazyE (completeBlock cs table (path ++ [0]) b)
    | .handleE b clauses => .handleE (completeBlock cs table (path ++ [0]) b) (completeClauses cs table (path ++ [1]) clauses)
    | .handleFail t r b c => .handleFail t r (completeBlock cs table (path ++ [0]) b) (completeBlock cs table (path ++ [1]) c)
    | .resume k e => .resume k (completeExpr cs table (path ++ [0]) e)
    | e => e

  def completeExprs (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : Exprs → Exprs
    | .nil => .nil
    | .cons e es => .cons (completeExpr cs table (path ++ [0]) e) (completeExprs cs table (path ++ [1]) es)

  def completeHoles (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : HoleArgs → HoleArgs
    | .nil => .nil
    | .expr l i e rest => .expr l i (completeExpr cs table (path ++ [0]) e) (completeHoles cs table (path ++ [1]) rest)
    | .hole l i t rest => .hole l i t (completeHoles cs table (path ++ [0]) rest)

  def completeArms (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : Arms → Arms
    | .nil => .nil
    | .cons alts none body rest => .cons alts none (completeBlock cs table (path ++ [0]) body)
        (completeArms cs table (path ++ [1]) rest)
    | .cons alts (some guard) body rest => .cons alts (some (completeExpr cs table (path ++ [0]) guard))
        (completeBlock cs table (path ++ [1]) body) (completeArms cs table (path ++ [2]) rest)

  def completeClauses (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : Clauses → Clauses
    | .nil => .nil
    | .cons op n nt body rest nd nr => .cons op n nt (completeBlock cs table (path ++ [0]) body)
        (completeClauses cs table (path ++ [1]) rest) nd nr

  def completeBlock (cs : DataName → List ConName) (table : LetSourceTable) (path : List Nat) : Block → Block
    | .builderBind k rest => .builderBind k (completeBlock cs table (path ++ [0]) rest)
    | .empty => .empty
    | .last e => .last (completeExpr cs table (path ++ [0]) e)
    | .lastBind k a e => .lastBind k (completeLetType cs (sourceAt table path) a e) (completeExpr cs table (path ++ [0]) e)
    | .lastDiscard e => .lastDiscard (completeExpr cs table (path ++ [0]) e)
    | .bind k a e rest => .bind k (completeLetType cs (sourceAt table path) a e)
        (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) rest)
    | .discard e rest => .discard (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) rest)
    | .seq e rest => .seq (completeExpr cs table (path ++ [0]) e) (completeBlock cs table (path ++ [1]) rest)
    | .lastPat k pat a e => .lastPat k pat a (completeExpr cs table (path ++ [0]) e)
    | .bindPat k pat a e rest => .bindPat k pat a (completeExpr cs table (path ++ [0]) e)
        (completeBlock cs table (path ++ [1]) rest)
end

/-- ソースの由来は関数・実装メソッドごとの有限な表として受ける。 -/
structure ProgramSource where
  functions : FunName → LetSourceTable := fun _ => []
  methods : ImplName → MethName → LetSourceTable := fun _ _ => []

/-- 署名・定数・宣言表を保ち、本体の型付き入力だけを補完する。 -/
def completeProgram (info : ProgramSource) (p : Program) : Program :=
  {p with
    defs := fun f => (p.defs f).map fun d =>
      {d with body := completeBlock p.dataConstructors (info.functions f) [] d.body}
    impls := fun i => (p.impls i).map fun d =>
      {d with methods := fun m => (d.methods m).map (completeBlock p.dataConstructors (info.methods i m) [])}}

mutual
  theorem completeExpr_fieldValueOf (cs table path e) :
      (completeExpr cs table path e).fieldValueOf? = e.fieldValueOf? := by
    cases e with
    | paren e =>
      simp only [completeExpr, Expr.fieldValueOf?]
      exact completeExpr_fieldValueOf cs table _ e
    | conCall c ts args =>
      simp only [completeExpr, Expr.fieldValueOf?]
      congr 1
      exact completeExprs_fieldValues cs table (path ++ [0]) args
    | record c ts positions args =>
      simp only [completeExpr, Expr.fieldValueOf?]
      congr 1
      exact completeExprs_fieldValues cs table (path ++ [0]) args
    | list t es =>
      simp only [completeExpr, Expr.fieldValueOf?]
      congr 1
      exact completeExprs_elementValues cs table (path ++ [0]) es
    | tryResultDie _ _ _ _ _ _ _ message => cases message <;> rfl
    | tryOptionDie _ _ _ _ _ message => cases message <;> rfl
    | _ => rfl
  termination_by structural e

  theorem completeExprs_fieldValues (cs table path es) :
      (completeExprs cs table path es).fieldValues? = es.fieldValues? := by
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [completeExprs, Exprs.fieldValues?, completeExpr_fieldValueOf,
        completeExprs_fieldValues cs table _ es]
  termination_by structural es

  theorem completeExpr_valueOf (cs table path e) :
      (completeExpr cs table path e).valueOf? = e.valueOf? := by
    cases e with
    | paren e =>
      simp only [completeExpr, Expr.valueOf?]
      exact completeExpr_valueOf cs table _ e
    | conCall c ts args =>
      simp only [completeExpr, Expr.valueOf?]
      congr 1
      exact completeExprs_fieldValues cs table (path ++ [0]) args
    | record c ts positions args =>
      simp only [completeExpr, Expr.valueOf?]
      congr 1
      exact completeExprs_fieldValues cs table (path ++ [0]) args
    | tryResultDie _ _ _ _ _ _ _ message => cases message <;> rfl
    | tryOptionDie _ _ _ _ _ message => cases message <;> rfl
    | _ => rfl
  termination_by structural e

  theorem completeExprs_elementValues (cs table path es) :
      (completeExprs cs table path es).elementValues? = es.elementValues? := by
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [completeExprs, Exprs.elementValues?, completeExpr_valueOf,
        completeExprs_elementValues cs table _ es]
  termination_by structural es
end

/-- 補完は、引数の位置の値（括弧と、値の要素だけのリストのリテラルを含む）を保つ。 -/
theorem completeExpr_argValueOf (cs table path e) :
    (completeExpr cs table path e).argValueOf? = e.argValueOf? := by
  cases e
  case paren e =>
    simp only [completeExpr, Expr.argValueOf?]
    exact completeExpr_argValueOf cs table _ e
  case list t es => simp only [completeExpr, Expr.argValueOf?, completeExprs_elementValues]
  all_goals first | rfl | (rename_i message; cases message <;> rfl)
termination_by structural e

theorem completeExpr_directCallee (cs table path e) :
    directCallee (completeExpr cs table path e) = directCallee e := by
  cases e <;> try rfl
  all_goals rename_i message; cases message <;> rfl

end Benitoite.Release.Refinement.Surface.LetBindingSource
