import Benitoite.Exchange.Syntax

/-! 交換の本体の式を、検査器の子の番号付けで歩く共用の走査。

直接の呼出しは値の引数を除いた `args.evaluated` を子 0 で辿る。
篩付きの `and`・`or` の右辺は、検査器が位置 26 で推論し直すが、収集では
通常の右辺の位置 1 にだけ置き、参照する側で接尾の 26 を 1 に読み替える。 -/
namespace Benitoite.Exchange.BodyWalk

open Benitoite.Exchange

private def child (path : List Nat) (i : Nat) : List Nat := path ++ [i]

-- Convert の変換後に directCallee が受ける、裸の頭の形。
private def direct : Expr → Bool
  | .funName .. | .funDicts .. | .methName .. | .primName .. | .externalName ..
  | .opName .. | .opDicts .. => true
  | _ => false

private def value : Expr → Bool
  | .paren e => value e
  | .local .. | .literal .. | .constantString .. | .negFloat .. | .negDecimal .. | .negInteger8 ..
  | .negInteger16 .. | .negInteger32 .. | .negFloat32 .. | .unit | .nullCon .. => true
  | _ => false

mutual
  -- 表層の `Expr.valueOf?` と同じ判定。全ての引数が欄の位置の値である構成子の呼出しと
  -- record の構成も値とする。
  private partial def termValue : Expr → Bool
    | .paren e => termValue e
    | .conCall _ _ es | .record _ _ _ es => es.all fieldValue
    | e => value e

  -- 表層の `Expr.fieldValueOf?` と同じ判定。全ての要素が値であるリストも欄の位置の値とする。
  private partial def fieldValue : Expr → Bool
    | .paren e => fieldValue e
    | .list _ es => es.all termValue
    | e => termValue e
end

-- 直接呼出しの混在する引数列は、値を除いた args.evaluated で検査する。
-- 表層の `Expr.argValueOf?` と同じ判定で、要素が全て `termValue` のリストを値とし、
-- 頂上の構成子の呼出しと record の構成は値としない。
def argumentValue (e : Expr) : Bool :=
  match e with
  | .paren inner => argumentValue inner
  | .list _ es => es.all termValue
  | _ => value e

/-- 根（定義 `[0, n, 1]` 又はメソッド `[1, i, 1, m]`）を除いた接尾の、全ての 26 を 1 に読み替える。
検査器が篩付きの `and`・`or` の右辺を位置 26 で推論し直す位置を、収集した通常の右辺の位置へ戻す。 -/
def normalizePath (path : List Nat) : List Nat :=
  let rootLength := if path.head? == some 1 then 4 else 3
  path.take rootLength ++ (path.drop rootLength).map (fun i => if i == 26 then 1 else i)

/-- 走査の節点での取り出し。 -/
structure Handlers (α : Type) where
  join : List Nat → Option Ty → List α := fun _ _ => []
  constant : List Nat → String → List α := fun _ _ => []
  constantBody : String → Option Expr := fun _ => none

mutual
  partial def expr (h : Handlers α) (path : List Nat) : Expr → List α
    | .constName name =>
      h.constant path name ++
        (match h.constantBody name with
        | some body => expr h (child path 0) body
        | none => [])
    | .constantString _ => []
    | .paren e | .neg _ e | .not e | .resume _ e | .returnE _ e
    | .tryResult _ _ _ e | .tryOption _ _ _ e | .tryResultReturn _ _ _ e
    | .tryOptionReturn _ _ _ e => expr h (child path 0) e
    | .block b | .lazyE b | .lam _ _ _ _ b => block h (child path 0) b
    | .builderOp _ _ es _ | .conCall _ _ es | .record _ _ _ es | .list _ es
    | .interpolation _ es _ => exprs h (child path 0) es
    | .recordUpdate _ _ _ _ e es =>
      expr h (child path 0) e ++ exprs h (child path 1) es
    | .call f _ _ es =>
      if direct f then exprs h (child path 0) (es.filter (fun e => !(argumentValue e)))
      else expr h (child path 0) f ++ exprs h (child path 1) es
    | .pipe lhs rhs =>
      expr h (child path 0) lhs ++ (match rhs with
        | .conCall _ _ es => exprs h (child path 1) es
        | .call f _ _ es =>
          if direct f then exprs h (child path 1) es
          else expr h (child path 1) f ++ exprs h (child path 2) es
        | _ => expr h (child path 1) rhs)
    | .partialCall (.primName ..) [] [.expr none 0 _, .expr none 1 source] _ _ =>
      expr h (child path 0) source
    | .partialCall (.primName ..) [] [.expr none 0 _] _ _ => []
    | .partialCall f _ es _ _ =>
      if direct f then holes h (child path 0) es
      else expr h (child path 0) f ++ holes h (child path 1) es
    | .partialCon _ _ es => holes h (child path 0) es
    | .binary _ _ a b | .and a b | .or a b =>
      expr h (child path 0) a ++ expr h (child path 1) b
    | .listSpread _ _ before spread after =>
      exprs h (child path 0) before ++ expr h (child path 1) spread ++
        exprs h (child path 2) after
    | .ite c y n join =>
      h.join path join ++ expr h (child path 0) c ++
        block h (child path 1) y ++ block h (child path 2) n
    | .elseIf c y n join =>
      h.join path join ++ expr h (child path 0) c ++
        block h (child path 1) y ++ expr h (child path 2) n
    | .ifOnly c y | .withE _ c y =>
      expr h (child path 0) c ++ block h (child path 1) y
    | .matchE _ e as => expr h (child path 0) e ++ arms h (child path 1) as
    | .tryResultDie _ _ _ _ _ _ e message | .tryOptionDie _ _ _ _ e message =>
      expr h (child path 0) e ++
        (match message with | some m => expr h (child path 1) m | none => [])
    | .handleE b cs => block h (child path 0) b ++ clauses h (child path 1) cs
    | .handleFail _ _ b c => block h (child path 0) b ++ block h (child path 1) c
    | _ => []

  partial def exprs (h : Handlers α) (path : List Nat) : List Expr → List α
    | [] => []
    | e :: es => expr h (child path 0) e ++ exprs h (child path 1) es

  partial def holes (h : Handlers α) (path : List Nat) : List HoleArg → List α
    | [] => []
    | .expr _ _ e :: es => expr h (child path 0) e ++ holes h (child path 1) es
    | .hole .. :: es => holes h (child path 0) es

  partial def arms (h : Handlers α) (path : List Nat) : List Arm → List α
    | [] => []
    | .mk _ none b :: rest => block h (child path 0) b ++ arms h (child path 1) rest
    | .mk _ (some e) b :: rest =>
      expr h (child path 0) e ++ block h (child path 1) b ++ arms h (child path 2) rest

  partial def clauses (h : Handlers α) (path : List Nat) :
      List SurfaceClause → List α
    | [] => []
    | .mk _ _ _ b _ _ _ :: rest => block h (child path 0) b ++ clauses h (child path 1) rest

  partial def block (h : Handlers α) (path : List Nat) : Block → List α
    | .empty => []
    | .builderBind _ b => block h (child path 0) b
    | .last e | .lastBind _ _ e | .lastDiscard e | .lastPat _ _ _ e => expr h (child path 0) e
    | .bind _ _ e b | .discard e b | .seq e b | .bindPat _ _ _ e b =>
      expr h (child path 0) e ++ block h (child path 1) b
end

end Benitoite.Exchange.BodyWalk
