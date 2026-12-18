import Benitoite.Exchange.Syntax

/-! 交換の本体の `.ite`・`.elseIf` に書かれた結合の型の案内を、検査器と同じ経路の番号で集める。
経路の番号は `CheckOpenInfer` の子の番号（`child path n`）に合わせる。 -/
namespace Benitoite.Exchange.JoinGuides

open Benitoite.Exchange

private def child (path : List Nat) (i : Nat) : List Nat := path ++ [i]

private def directHead : Expr → Bool
  | .funName .. | .funDicts .. | .methName .. | .primName .. | .externalName ..
  | .opName .. | .opDicts .. => true
  | _ => false

mutual
  partial def expr (path : List Nat) : Expr → List (List Nat × Ty)
    | .ite cond yes no join =>
        (match join with | some ty => [(path, ty)] | none => []) ++
          expr (child path 0) cond ++ block (child path 1) yes ++ block (child path 2) no
    | .elseIf cond yes no join =>
        (match join with | some ty => [(path, ty)] | none => []) ++
          expr (child path 0) cond ++ block (child path 1) yes ++ expr (child path 2) no
    | .builderOp _ _ args _ => exprs (child path 0) args
    | .paren inner => expr (child path 0) inner
    | .block body => block (child path 0) body
    | .record _ _ _ args => exprs (child path 0) args
    | .recordUpdate _ _ _ _ base args =>
        expr (child path 0) base ++ exprs (child path 1) args
    | .conCall _ _ args => exprs (child path 0) args
    | .call callee _ _ args =>
        if directHead callee then exprs (child path 0) args
        else expr (child path 0) callee ++ exprs (child path 1) args
    | .pipe lhs rhs => expr (child path 0) lhs ++ pipeRhs path rhs
    | .partialCon _ _ args => holes (child path 0) args
    | .partialCall (.primName _ _ _ _) [] [.expr none 0 _, .expr none 1 source] _ _ =>
        expr (child path 0) source
    | .partialCall f _ args _ _ =>
        if directHead f then holes (child path 0) args
        else expr (child path 0) f ++ holes (child path 1) args
    | .binary _ _ lhs rhs => expr (child path 0) lhs ++ expr (child path 1) rhs
    | .neg _ inner => expr (child path 0) inner
    | .not inner => expr (child path 0) inner
    | .and lhs rhs | .or lhs rhs =>
        expr (child path 0) lhs ++ expr (child path 1) rhs
    | .list _ elems => exprs (child path 0) elems
    | .listSpread _ _ before spread after =>
        exprs (child path 0) before ++ expr (child path 1) spread ++ exprs (child path 2) after
    | .interpolation _ es _ => exprs (child path 0) es
    | .lam _ _ _ _ body => block (child path 0) body
    | .ifOnly cond yes => expr (child path 0) cond ++ block (child path 1) yes
    | .matchE _ scrutinee armList =>
        expr (child path 0) scrutinee ++ arms (child path 1) armList
    | .returnE _ inner => expr (child path 0) inner
    | .tryResult _ _ _ inner | .tryOption _ _ _ inner
    | .tryResultReturn _ _ _ inner | .tryOptionReturn _ _ _ inner =>
        expr (child path 0) inner
    | .tryResultDie _ _ _ _ _ _ inner message | .tryOptionDie _ _ _ _ inner message =>
        expr (child path 0) inner ++
          (match message with | some m => expr (child path 1) m | none => [])
    | .withE _ bound body => expr (child path 0) bound ++ block (child path 1) body
    | .lazyE body => block (child path 0) body
    | .handleFail _ _ body clause =>
        block (child path 0) body ++ block (child path 1) clause
    | .handleE body clauseList =>
        block (child path 0) body ++ clauses (child path 1) clauseList
    | .resume _ inner => expr (child path 0) inner
    | _ => []

  partial def pipeRhs (path : List Nat) : Expr → List (List Nat × Ty)
    | .conCall _ _ args => exprs (child path 1) args
    | .conValue .. => []
    | .call f _ _ args =>
        if directHead f then exprs (child path 1) args
        else expr (child path 1) f ++ exprs (child path 2) args
    | rhs => if directHead rhs then [] else expr (child path 1) rhs

  partial def exprs (path : List Nat) : List Expr → List (List Nat × Ty)
    | [] => []
    | e :: rest => expr (child path 0) e ++ exprs (child path 1) rest

  partial def holes (path : List Nat) : List HoleArg → List (List Nat × Ty)
    | [] => []
    | .hole _ _ _ :: rest => holes (child path 0) rest
    | .expr _ _ e :: rest => expr (child path 0) e ++ holes (child path 1) rest

  partial def arms (path : List Nat) : List Arm → List (List Nat × Ty)
    | [] => []
    | .mk _ guard body :: rest =>
        match guard with
        | none => block (child path 0) body ++ arms (child path 1) rest
        | some g =>
            expr (child path 0) g ++ block (child path 1) body ++ arms (child path 2) rest

  partial def clauses (path : List Nat) : List SurfaceClause → List (List Nat × Ty)
    | [] => []
    | .mk _ _ _ body _ _ _ :: rest =>
        block (child path 0) body ++ clauses (child path 1) rest

  partial def block (path : List Nat) : Block → List (List Nat × Ty)
    | .empty => []
    | .last e | .lastBind _ _ e | .lastDiscard e | .lastPat _ _ _ e =>
        expr (child path 0) e
    | .builderBind _ rest => block (child path 0) rest
    | .bind _ _ e rest | .discard e rest | .seq e rest | .bindPat _ _ _ e rest =>
        expr (child path 0) e ++ block (child path 1) rest
end

end Benitoite.Exchange.JoinGuides
