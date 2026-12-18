import Benitoite.Exchange.Syntax
import Std.Data.HashMap

/-! # 定数の展開位置と宣言元の上限

検査器と推論器の子の番号を用いる。名前を展開した位置に宣言元の上限を置き、
初期値の中の参照は子 0 以下で別の宣言として扱う。表層の式は変更しない。
-/
namespace Benitoite.Exchange.ConstantProofSteps

abbrev Occurrences := List (List Nat × Option Nat)

private def firstIndex {α β : Type} [BEq α] [Hashable α] (rows : List (α × β)) :
    Std.HashMap α β :=
  rows.foldr (fun row index => index.insert row.1 row.2) ∅

private abbrev Constants := Std.HashMap String ConstantEntry

private def child (path : List Nat) (i : Nat) : List Nat := path ++ [i]

-- Convert の変換後に directCallee が受ける、裸の頭の形。
private def direct : Expr → Bool
  | .funName .. | .funDicts .. | .methName .. | .primName .. | .externalName ..
  | .opName .. | .opDicts .. => true
  | _ => false

private def value : Expr → Bool
  | .paren e => value e
  | .local .. | .literal .. | .negFloat .. | .negDecimal .. | .negInteger8 ..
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
private def argumentValue : Expr → Bool
  | .paren e => argumentValue e
  | .list _ es => es.all termValue
  | e => value e

mutual
  private partial def expr (table : Constants) (path : List Nat) : Expr → Occurrences
    | .constName name =>
      match table[name]? with
      | none => []
      | some c => (path, c.effectiveProofSteps) :: expr table (child path 0) c.body
    | .paren e | .neg _ e | .not e | .resume _ e | .returnE _ e
    | .tryResult _ _ _ e | .tryOption _ _ _ e | .tryResultReturn _ _ _ e
    | .tryOptionReturn _ _ _ e => expr table (child path 0) e
    | .block b | .lazyE b | .lam _ _ _ _ b => block table (child path 0) b
    | .builderOp _ _ es _ | .conCall _ _ es | .record _ _ _ es | .list _ es
    | .interpolation _ es _ => exprs table (child path 0) es
    | .recordUpdate _ _ _ _ e es =>
      expr table (child path 0) e ++ exprs table (child path 1) es
    | .call f _ _ es =>
      if direct f then exprs table (child path 0) (es.filter (fun e => !(argumentValue e)))
      else expr table (child path 0) f ++ exprs table (child path 1) es
    | .pipe lhs rhs =>
      expr table (child path 0) lhs ++ (match rhs with
        | .conCall _ _ es => exprs table (child path 1) es
        | .call f _ _ es =>
          if direct f then exprs table (child path 1) es
          else expr table (child path 1) f ++ exprs table (child path 2) es
        | _ => expr table (child path 1) rhs)
    | .partialCall (.primName ..) [] [.expr none 0 _, .expr none 1 source] _ _ =>
      expr table (child path 0) source
    | .partialCall (.primName ..) [] [.expr none 0 _] _ _ => []
    | .partialCall f _ es _ _ =>
      if direct f then holes table (child path 0) es
      else expr table (child path 0) f ++ holes table (child path 1) es
    | .partialCon _ _ es => holes table (child path 0) es
    | .binary _ _ a b | .and a b | .or a b =>
      expr table (child path 0) a ++ expr table (child path 1) b
    | .listSpread _ _ before spread after =>
      exprs table (child path 0) before ++ expr table (child path 1) spread ++
        exprs table (child path 2) after
    | .ite c y n _ =>
      expr table (child path 0) c ++ block table (child path 1) y ++ block table (child path 2) n
    | .elseIf c y n _ =>
      expr table (child path 0) c ++ block table (child path 1) y ++ expr table (child path 2) n
    | .ifOnly c y | .withE _ c y =>
      expr table (child path 0) c ++ block table (child path 1) y
    | .matchE _ e as => expr table (child path 0) e ++ arms table (child path 1) as
    | .tryResultDie _ _ _ _ _ _ e message | .tryOptionDie _ _ _ _ e message =>
      expr table (child path 0) e ++ (message.map (expr table (child path 1))).getD []
    | .handleE b cs => block table (child path 0) b ++ clauses table (child path 1) cs
    | .handleFail _ _ b c => block table (child path 0) b ++ block table (child path 1) c
    | _ => []

  private partial def exprs (table : Constants) (path : List Nat) : List Expr → Occurrences
    | [] => []
    | e :: es => expr table (child path 0) e ++ exprs table (child path 1) es

  private partial def holes (table : Constants) (path : List Nat) : List HoleArg → Occurrences
    | [] => []
    | .expr _ _ e :: es => expr table (child path 0) e ++ holes table (child path 1) es
    | .hole .. :: es => holes table (child path 0) es

  private partial def arms (table : Constants) (path : List Nat) : List Arm → Occurrences
    | [] => []
    | .mk _ none b :: rest => block table (child path 0) b ++ arms table (child path 1) rest
    | .mk _ (some e) b :: rest =>
      expr table (child path 0) e ++ block table (child path 1) b ++ arms table (child path 2) rest

  private partial def clauses (table : Constants) (path : List Nat) :
      List SurfaceClause → Occurrences
    | [] => []
    | .mk _ _ _ b _ _ _ :: rest => block table (child path 0) b ++ clauses table (child path 1) rest

  private partial def block (table : Constants) (path : List Nat) : Block → Occurrences
    | .empty => []
    | .builderBind _ b => block table (child path 0) b
    | .last e | .lastBind _ _ e | .lastDiscard e | .lastPat _ _ _ e => expr table (child path 0) e
    | .bind _ _ e b | .discard e b | .seq e b | .bindPat _ _ _ e b =>
      expr table (child path 0) e ++ block table (child path 1) b
end

/-- 展開が循環・欠落なしと確認された後で、検査器と同じ一覧から本体の開始位置を選ぶ。 -/
def collect (input : Input) (bodyKey : String → Except String String)
    (defs impls methods : List String) : Except String Occurrences := do
  if input.constants.isEmpty then return []
  for c in input.constants do
    if let some n := c.effectiveProofSteps then
      unless 0 < n && n ≤ 18446744073709551615 do
        throw s!"effective proof step limit must be in 1..u64::MAX: {c.name}"
  let constants := firstIndex (input.constants.map fun c => (c.name, c))
  let defIndices := firstIndex defs.zipIdx
  let implIndices := firstIndex impls.zipIdx
  let methodIndices := firstIndex methods.zipIdx
  let entries : List Occurrences ← input.definitions.mapM fun row => do
    let .inScope source _ := row.scope | return []
    let path ← match source.implementation, source.method with
      | none, none => do
        let key ← bodyKey row.name
        pure (defIndices[key]?.map fun n => [0, n, 1])
      | some i, some m => pure (do
        let n ← implIndices[i]?
        let j ← methodIndices[m]?
        some [1, n, 1, j])
      | _, _ => pure none
    return (path.map (fun p => block constants p source.body)).getD []
  return entries.flatten

/-- 篩付きの and の右辺を再推論する位置 26 は、再検査では通常の右辺の位置 1 になる。
本体の番号にはこの変換を適用しない。 -/
def lookup (rows : Occurrences) : List Nat → Option (Option Nat) :=
  if rows.isEmpty then fun _ => none
  else
    let index := firstIndex rows
    fun path =>
      match index[path]? with
      | some steps => some steps
      | none =>
        let rootLength := if path.head? == some 1 then 4 else 3
        let suffix := path.drop rootLength
        if suffix.contains 26 then
          let actual := path.take rootLength ++ suffix.map (fun i => if i == 26 then 1 else i)
          index[actual]?
        else none

end Benitoite.Exchange.ConstantProofSteps
