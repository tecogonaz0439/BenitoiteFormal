import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 期待の型を if・match の枝へ渡す形と、and の条件の行の実入口の局所確認

処理系は、期待の型がある位置（篩付きの結果型の `return`、注釈付きの束縛、呼び出しの引数）の `if`・`else if`・`match`
の各枝を期待の型で検査し（表層の規則 `E_If`・`E_ElseIf`・`E_Match` の `exprAs`）、条件の位置の `and` の左辺の事実の下で
右辺を推論する（`CheckInfer .and`）。ここでは、処理系の試験の表がこの二つで受理へ変えた6行、探りの3形
（注釈の無い比較の束縛を and に置く形、引数の位置の if、スロットを参照する篩の引数の位置の if）とその対照、
ラムダの `return` で if の枝へ期待の型を渡す形を、実入口 `CheckAccept.checkProgramAccepted` へ渡して判断する
（設計書 01-12「Surface checking and acceptance with refinements」）。

各入力は、検査する証明書を渡さない入力と、核（`Certificate.check`）が再検査した証明書だけを渡す入力の二通りで判断する。
宣言表と証明書の探索は `AndConditionEntryExamples`・`DependentValueMergeEntryExamples` と同じである（非公開なので写した）。
-/
namespace Benitoite.Release.Refinement.Surface.ExpectedBranchEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

private theorem le_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.lessOrEqual.refined" =
      some StandardModel.Primitive.p406.signature := rfl
private theorem lt_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.less.refined" =
      some StandardModel.Primitive.p405.signature := rfl
private theorem ge_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.greaterOrEqual.refined" =
      some StandardModel.Primitive.p408.signature := rfl
private theorem add_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.add.refined" =
      some StandardModel.Primitive.p447.signature := rfl
private theorem sub_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.subtract.refined" =
      some StandardModel.Primitive.p448.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] le_lookup lt_lookup ge_lookup add_lookup sub_lookup StandardModel.length_signature

private def unit : Ty := .base .unit
private def int : Ty := .base .integer
private def ints : Ty := .list int
private def boolean : Ty := .base .boolean
private def ne : Ty := nonemptyType int

/-- 安全な入口は公開名の表の合成側、衝突18名は精密側の本体（`publicTarget`）、他は同名の行を引く。 -/
private def standardKey (name : String) : String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some { composed := some key, .. } => key
  | _ => FunctionNames.publicTarget name

private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (standardKey name)
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

/-! ## 入力の部品 -/

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def call (name : String) (labels : List (Option String)) (es : List Expr) : Expr :=
  .call (.funName name [] []) labels (List.range es.length) (args es)

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

private def zero : Expr := .literal (.integer ⟨0, by decide⟩)
private def one : Expr := .literal (.integer ⟨1, by decide⟩)
private def five : Expr := .literal (.integer ⟨5, by decide⟩)

private def le (a b : Expr) : Expr := .binary .le int a b
private def lt (a b : Expr) : Expr := .binary .lt int a b
private def ge (a b : Expr) : Expr := .binary .ge int a b

/-- `Integer{v | 0 <= v}`（`.var 0` は v）。 -/
private def nonnegTy : Ty := .refined int (.le (.integer 0) (.var 0))

/-! ## 入力の定義

### (A) 処理系の property_library の "if expression"・"else if expression"

`function expression(x: Integer) -> Integer{v | 0 <= v}`。本体の局所は x が 0。`return e` は末尾の式 `e` で書く
（`AndConditionEntryExamples` と同じ）。 -/

/-- (A if) `return if x >= 0 then x else 0 end if`。 -/
private def ifExprDef : Def :=
  definition ["x"] [int] nonnegTy (.last (.ite (ge (.local 0) zero) (.last (.local 0)) (.last zero)))

/-- (A else if) `return if x >= 0 then x else if x < 0 then 0 else 0 end if`。 -/
private def elseIfExprDef : Def :=
  definition ["x"] [int] nonnegTy (.last (.elseIf (ge (.local 0) zero) (.last (.local 0))
    (.ite (lt (.local 0) zero) (.last zero) (.last zero))))

/-- (A 対照 偽の枝) `return if x >= 0 then 0 else x end if`。 -/
private def ifExprElseDef : Def :=
  definition ["x"] [int] nonnegTy (.last (.ite (ge (.local 0) zero) (.last zero) (.last (.local 0))))

/-- (A 対照 事実なし) `function f(b: Boolean, x: Integer) -> Integer{v | 0 <= v}`、
`return if b then x else 0 end if`。局所は x が 0、b が 1。 -/
private def ifNoFactDef : Def :=
  definition ["b", "x"] [boolean, int] nonnegTy (.last (.ite (.local 1) (.last (.local 0)) (.last zero)))

/-- (A 対照 match) `function f(x: Integer) -> Integer{v | 0 <= v}`、
`return match x with case 0 -> 0 case k -> k end match`。腕の中の局所は、束縛の無い腕で対象が 0、x が 1、
`case k` の腕で k が 0、対象が 1、x が 2。 -/
private def matchNoFactDef : Def :=
  definition ["x"] [int] nonnegTy (.last (.matchE nonnegTy (.local 0)
    (.cons [⟨.integer ⟨0, by decide⟩, []⟩] none (.last zero)
      (.cons [⟨.var, [0]⟩] none (.last (.local 0)) .nil))))

/-- return の値の match に、関数の結果型を付けた交換入力に対応する。 -/
private def returnedMatchDef (second : Expr) : Def :=
  definition ["b"] [boolean] nonnegTy (.last (.returnE unit (.matchE nonnegTy (.local 0)
    (.cons [⟨.boolean true, []⟩] none (.last zero)
      (.cons [⟨.boolean false, []⟩] none (.last second) .nil)))))

/-! ### (B) 処理系の refinement_domains の "annotated binding and nested else if"・
"call argument expects a refined match result"

`NonEmptyList[Integer]` は展開済みの `List[Integer]{xs | 0 < List.length(xs)}`（`nonemptyType`）で書く。
`function f(b: Boolean, xs: NonEmptyList[Integer]) …` の本体の局所は xs が 0、b が 1。 -/

private def optionTy (a : Ty) : Ty := .data "Option" [a]
private def some' (a : Ty) (e : Expr) : Expr := .conCall "Option.Some" [a] (args [e])
private def none' (a : Ty) : Expr := .nullCon "Option.None" [a]

/-- (B 束縛) `bind r: Option[NonEmptyList[Integer]] <- if b then Option.None else if b then Option.Some(xs)
else Option.None end if`、`return r`。`param` は xs の型（対照では List[Integer]）。 -/
private def annotatedElseIfDef (param : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] (optionTy ne)
    (.bind .bind (optionTy ne)
      (.elseIf (.local 1) (.last (none' ne)) (.ite (.local 1) (.last (some' ne (.local 0))) (.last (none' ne))))
      (.last (.local 0)))

/-- `function need(r: Option[NonEmptyList[Integer]]) -> Unit`、`()`。 -/
private def needOptionDef : Def := definition ["r"] [optionTy ne] unit (.last .unit)

/-- (B 引数) `function f(b: Boolean, xs: …) -> Unit`、
`need(match b with case true -> Option.None case false -> Option.Some(xs) end match)`。照合の結果型は
期待の型 `Option[NonEmptyList[Integer]]`（処理系が選ぶ宣言された結果型）。腕の中の局所は対象が 0、xs が 1、
b が 2。 -/
private def argumentMatchDef (param : Ty) : Def :=
  definition ["b", "xs"] [boolean, param] unit
    (.last (call "need" [none] [.matchE (optionTy ne) (.local 1)
      (.cons [⟨.boolean true, []⟩] none (.last (none' ne))
        (.cons [⟨.boolean false, []⟩] none (.last (some' ne (.local 1))) .nil))]))

/-! ### (C) 処理系の refinement_domains の "nested left facts check right operand"・"conjunction in else if"

`function probe(xs: List[Integer], i: Integer) -> Integer` に、`bind n <- List.length(xs: xs)` の後の本体を置く
（`AndConditionEntryExamples` と同じ）。束縛の後の局所は n が 0、i が 1、xs が 2。 -/

private def lengthCall (e : Expr) : Expr :=
  .call (.primName "List.length" [int] [] []) [some "xs"] [0] (args [e])

private def atCall (xs i : Expr) : Expr :=
  .call (.funName "List.at" [int] []) [some "xs", some "i"] [0, 1] (args [xs, i])

/-- 注釈の無い `bind n <- List.length(xs: xs)` が書き出す型。`.var 0` は n、`.var 2` は xs。 -/
private def lengthBoundType : Ty := .refined int (.eq (.var 0) (InternalContracts.length (.var 2)))

private def atDef (body : Block) : Def := definition ["xs", "i"] [ints, int] int body
private def boundDef (rest : Block) : Def := atDef (.bind .bind lengthBoundType (lengthCall (.local 1)) rest)

private def boundAnd : Expr := .and (le zero (.local 1)) (lt (.local 1) (.local 0))
private def boundAt : Expr := atCall (.local 2) (.local 1)

/-- (C 左の事実) `return if (0 <= i and i < n) and 0 <= List.at(xs: xs, i: i) then 0 else 0 end if`。 -/
private def leftFactsDef : Def :=
  boundDef (.last (.ite (.and (.paren boundAnd) (le zero boundAt)) (.last zero) (.last zero)))

/-- (C 左の事実 括弧なし) 内側の括弧を構文に残さない同じ形。 -/
private def leftFactsBareDef : Def :=
  boundDef (.last (.ite (.and boundAnd (le zero boundAt)) (.last zero) (.last zero)))

/-- (C 対照 右だけ) 左辺の事実の無い `return if 0 <= List.at(xs: xs, i: i) and (0 <= i and i < n) then 0 else 0 end if`。 -/
private def rightFirstDef : Def :=
  boundDef (.last (.ite (.and (le zero boundAt) (.paren boundAnd)) (.last zero) (.last zero)))

/-- (C else if) `return if i < 0 then 0 else if 0 <= i and i < n then List.at(xs: xs, i: i) else 0 end if`。 -/
private def andInElseIfDef : Def :=
  boundDef (.last (.elseIf (lt (.local 1) zero) (.last zero) (.ite boundAnd (.last boundAt) (.last zero))))

/-- (C 対照 else if の偽の枝) `return if i < 0 then 0 else if 0 <= i and i < n then 0 else List.at(xs: xs, i: i) end if`。 -/
private def andInElseIfFalseDef : Def :=
  boundDef (.last (.elseIf (lt (.local 1) zero) (.last zero) (.ite boundAnd (.last zero) (.last boundAt))))

/-- (C else if 事実なし) 外側の条件を事実の無い真偽の引数にした形。`function probe(xs: List[Integer], i: Integer, b: Boolean)`、
`return if b then 0 else if 0 <= i and i < n then List.at(xs: xs, i: i) else 0 end if`。束縛の後の局所は n が 0、
b が 1、i が 2、xs が 3。 -/
private def andInElseIfPlainDef : Def :=
  definition ["xs", "i", "b"] [ints, int, boolean] int
    (.bind .bind (.refined int (.eq (.var 0) (InternalContracts.length (.var 3)))) (lengthCall (.local 2))
      (.last (.elseIf (.local 1) (.last zero)
        (.ite (.and (le zero (.local 2)) (lt (.local 2) (.local 0))) (.last (atCall (.local 3) (.local 2))) (.last zero)))))

/-- (C 入れ子) 外側の if の真の枝に and の条件の if を置く形。
`return if 0 <= n then if 0 <= i and i < n then List.at(xs: xs, i: i) else 0 end if else 0 end if`。 -/
private def andInThenDef : Def :=
  boundDef (.last (.ite (le zero (.local 0)) (.last (.ite boundAnd (.last boundAt) (.last zero))) (.last zero)))

/-! ### (D) 探り1: 注釈の無い比較の束縛を and に置く形

`bind n <- List.length(xs: xs)`、`bind ok <- 0 <= i`、`return if ok and i < n then List.at(xs: xs, i: i) else 0 end if`。
ok の束縛の後の局所は ok が 0、n が 1、i が 2、xs が 3。ok の型は、同じ文脈で `0 <= i` を推論した型
（`okBoundType`。`inferredAs` の `#guard` で一致を確かめる）。 -/

/-- 比較 `0 <= i` の推論の型（p406 の結果の篩を開いたもの。`.var 0` は ok、`.var 2` は i）。 -/
private def okBoundType : Ty :=
  .refined boolean (.or (.and (boolCond (.var 0) true) (.le (.integer 0) (.var 2)))
    (.and (.not (boolCond (.var 0) true)) (.not (.le (.integer 0) (.var 2)))))

private def okDef (bound : Ty) (rest : Block) : Def :=
  boundDef (.bind .bind bound (le zero (.local 1)) rest)

/-- (D) 本体。 -/
private def okAndDef : Def :=
  okDef okBoundType (.last (.ite (.and (.local 0) (lt (.local 2) (.local 1)))
    (.last (atCall (.local 3) (.local 2))) (.last zero)))

/-- (D 対照 偽の枝) 同じ束縛で `return if ok and i < n then 0 else List.at(xs: xs, i: i) end if`。 -/
private def okAndElseDef : Def :=
  okDef okBoundType (.last (.ite (.and (.local 0) (lt (.local 2) (.local 1)))
    (.last zero) (.last (atCall (.local 3) (.local 2)))))

/-- (D 対照 篩なし) ok を `bind ok: Boolean <- 0 <= i` と注釈した同じ本体。 -/
private def okPlainDef : Def :=
  okDef boolean (.last (.ite (.and (.local 0) (lt (.local 2) (.local 1)))
    (.last (atCall (.local 3) (.local 2))) (.last zero)))

/-! ### (E) 探り2: 引数の位置の if

`function need(k: Integer{v | 0 <= v}) -> Integer`、`return k`。`function f(x: Integer) -> Integer`、
`return need(k: if x >= 0 then x else 0 end if)`。 -/

private def needNonnegDef : Def := definition ["k"] [nonnegTy] int (.last (.local 0))

private def argIfDef : Def :=
  definition ["x"] [int] int (.last (call "need" [some "k"]
    [.ite (ge (.local 0) zero) (.last (.local 0)) (.last zero)]))

/-- (E 対照 偽の枝) `return need(k: if x >= 0 then 0 else x end if)`。 -/
private def argIfElseDef : Def :=
  definition ["x"] [int] int (.last (call "need" [some "k"]
    [.ite (ge (.local 0) zero) (.last zero) (.last (.local 0))]))

/-- (E 束縛) 同じ if を注釈付きの束縛に置いてから渡す。
`bind t: Integer{v | 0 <= v} <- if x >= 0 then x else 0 end if`、`return need(k: t)`。束縛の後の局所は t が 0、x が 1。 -/
private def argBoundDef : Def :=
  definition ["x"] [int] int (.bind .bind nonnegTy (.ite (ge (.local 0) zero) (.last (.local 0)) (.last zero))
    (.last (call "need" [some "k"] [.local 0])))

/-! ### (F) 探り3: スロットを参照する篩の引数の位置の if

`function need2(n: Integer, k: Integer{v | v < n}) -> Integer`、`return k`（k の篩の `.var 1` は n）。
`function f(m: Integer, x: Integer) -> Integer` の局所は x が 0、m が 1。 -/

private def need2Def : Def :=
  definition ["n", "k"] [int, .refined int (.lt (.var 0) (.var 1))] int (.last (.local 0))

private def need2Call (n k : Expr) : Expr := call "need2" [some "n", some "k"] [n, k]

private def slotDef (n cond no : Expr) : Def :=
  definition ["m", "x"] [int, int] int (.last (need2Call n (.ite cond (.last (.local 0)) (.last no))))

private def mMinusOne : Expr := .binary .sub int (.local 1) one

/-- (F) c07: `return need2(n: m, k: if x < m then x else m - 1 end if)`。 -/
private def slotOkDef : Def := slotDef (.local 1) (lt (.local 0) (.local 1)) mMinusOne
/-- (F 対照 条件が弱い) c08: `if x < m + 5 then x else m - 1 end if`。 -/
private def slotWeakDef : Def :=
  slotDef (.local 1) (lt (.local 0) (.binary .add int (.local 1) five)) mMinusOne
/-- (F 対照 else 0) c09: `if x < m then x else 0 end if`。 -/
private def slotZeroDef : Def := slotDef (.local 1) (lt (.local 0) (.local 1)) zero
/-- (F 対照 n: 0) c11: `need2(n: 0, k: if x < m then x else m - 1 end if)`。 -/
private def slotWrongNDef : Def := slotDef zero (lt (.local 0) (.local 1)) mMinusOne

/-! ### (G) ラムダの `return` の if の枝

`function f(x: Integer) -> Integer`、`bind g <- lambda(y: Integer) -> Integer{v | 0 <= v} return if y >= 0 then y
else 0 end if end lambda`、`return g(y: x)`。ラムダの本体の局所は y が 0。g の束縛の後の局所は g が 0、x が 1。
ラムダの末尾の `return` は末尾の式で書いた形と、`returnE` で書いた形の両方を置く。 -/

private def lambdaFnTy : Ty := .fn ["y"] [int] nonnegTy Eff.empty

private def lambdaBody (wrap : Expr → Expr) : Block :=
  .last (wrap (.ite (ge (.local 0) zero) (.last (.local 0)) (.last zero)))

private def lambdaExpr (wrap : Expr → Expr) : Expr := .lam ["y"] [int] nonnegTy Eff.empty (lambdaBody wrap)

private def lambdaDef (wrap : Expr → Expr) : Def :=
  definition ["x"] [int] int (.bind .bind lambdaFnTy (lambdaExpr wrap)
    (.last (.call (.local 0) [some "y"] [0] (args [.local 1]))))

/-- (G 対照 偽の枝) `return if y >= 0 then 0 else y end if`。 -/
private def lambdaElseDef : Def :=
  definition ["x"] [int] int (.bind .bind lambdaFnTy
    (.lam ["y"] [int] nonnegTy Eff.empty (.last (.ite (ge (.local 0) zero) (.last zero) (.last (.local 0)))))
    (.last (.call (.local 0) [some "y"] [0] (args [.local 1]))))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def arithmetic (name : String) : Bool :=
  name == "%Integer.lessOrEqual.refined" || name == "%Integer.less.refined" ||
  name == "%Integer.greaterOrEqual.refined" || name == "%Integer.add.refined" ||
  name == "%Integer.subtract.refined"

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => (arithmetic name && ts.isEmpty) || (name == "List.length" && ts.length == 1)
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual.refined", [])
    | .binary .lt, .base .integer => some ("%Integer.less.refined", [])
    | .binary .ge, .base .integer => some ("%Integer.greaterOrEqual.refined", [])
    | .binary .add, .base .integer => some ("%Integer.add.refined", [])
    | .binary .sub, .base .integer => some ("%Integer.subtract.refined", [])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! ## 証明書の探索

`DependentValueMergeEntryExamples` の探索（係数1の事実の結合を三つまで、閉じた述語の葉 `closed`、
`listValueLength` の葉）に、`CheckPropositional` の真偽の葉 `booleanApart`（`t = true` と `t = false` は両立しない）を
加えた。比較の条件の偽の枝の事実（`not (0 <= x)` など）は、比較の結果の篩を `false` で開いた命題の場合分けで
この葉を要する。証明書は核の `Certificate.check` を通ったものだけを渡す。 -/

private def combineConflict (keys : KeyTable) (facts : List NNF) (ids : List Nat) : Option Refutation := do
  let terms := ids.map (·, 1)
  let sum ← linearCombination keys.length facts terms
  if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
    some (.derive (.combine terms sum) (.closeLinear facts.length))
  else none

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let pairs := facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else combineConflict keys facts [i, j]
  let closed := facts.zipIdx.findSome? fun (fact, i) => match fact with
    | .literal p true => if p.closedTrue then some (.builtin ⟨p, .closed, [], []⟩
        (.consume (.closeAtom facts.length i))) else none
    | .literal p false => if (Pred.not p).closedTrue then some (.builtin ⟨.not p, .closed, [], []⟩
        (.consume (.closeAtom i facts.length))) else none
    | _ => none
  -- 同じ真偽の項の `t = true` と `t = false` は、登録済みの補題 booleanApart で閉じる（`CheckPropositional` と同じ形）。
  let apart := facts.zipIdx.findSome? fun (p, i) => facts.zipIdx.findSome? fun (q, j) =>
    match p, q with
    | .literal (.compare .boolean .eq t (.boolean b)) false,
      .literal (.compare .boolean .eq u (.boolean c)) false =>
        if termEq t u && decide (b ≠ c) then
          some (.builtin ⟨.not (.and (.compare .boolean .eq t (.boolean b)) (.compare .boolean .eq u (.boolean c))),
              .booleanApart, [t], []⟩
            (.cases (.consume (.closeAtom i facts.length)) (.consume (.closeAtom j facts.length))))
        else none
    | _, _ => none
  match (pairs.orElse (fun _ => closed)).orElse (fun _ => apart) with
  | some proof => some proof
  | none =>
    let n := facts.length
    (List.range n).findSome? fun i => (List.range n).findSome? fun j =>
      if i < j then (List.range n).findSome? fun k =>
        if j < k then combineConflict keys facts [i, j, k] else none
      else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => none
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def literalLeaves (keys : KeyTable) : List PreparedLeaf :=
  let lists := keys.filterMap fun t => match t with
    | .measure .listLength (.listValue slots) => some slots
    | _ => none
  (lists.foldl (fun acc slots => if acc.any (· == slots) then acc else acc ++ [slots]) []).map fun slots =>
    ⟨.eq (.measure .listLength (.listValue slots)) (.integer slots.length), .listValueLength, [.listValue slots], []⟩

private def refuteWith (query : CheckSubtyping.LogicQuery) (leaves : List PreparedLeaf) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let todo ← (leaves.reverse.mapM fun l => normalize keys l.predicate false).map (· ++ [nnf])
  let proof ← proofSearch keys (todo.foldl (fun n q => n + nnfWeight q) 1) todo []
  let c : Certificate := .refute (leaves.foldr Refutation.builtin proof)
  if c.check [] .empty [] query.premises query.goal then some c else none

private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  (refuteWith query []).orElse fun _ =>
    let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
    match literalLeaves (premise.linearKeys ++ query.goal.linearKeys) with
    | [] => none
    | leaves => refuteWith query leaves

private def bodyQueries (q : Check.Input) (certs : CheckInfer.Certificates) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q certs rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q certs rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 問い合わせを集めるための仮の証明書（`AndConditionEntryExamples` と同じ）。核の検査を通らないので受理に使わない。 -/
private def probeLogic : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate :=
  fun _ index => some { certificate := .use index, actions := [] }

/-- 準備の段の後の入力と本体で推論し、各論理の問い合わせを位置・番号とともに集める。 -/
private def probedQueries (defs : List (String × Def)) : List (List Nat × Nat × CheckSubtyping.LogicQuery) :=
  let ready := CheckPreparation.prepare (input defs) (source defs)
  (defs.zipIdx.flatMap fun ((name, _), i) => match ready.program.defs name with
    | none => []
    | some d => bodyQueries ready.input { logic := probeLogic } (CheckAdmissible.telQ d.neffs d.toFunDecl.tel)
        d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap fun c => match c.certificate, c.query with
    | .use index, some query => some (query.path, index, query)
    | _, _ => none

private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  (probedQueries defs).map fun (_, _, query) => query

/-- 同じ位置と番号の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := probedQueries defs
  { q with logicCertificates := fun path index =>
      let here := (queries.filter fun (p, k, _) => p == path && k == index).map fun (_, _, query) => query
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def entry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then certifiedInput defs else input defs) accept (source defs)

private def accepted (certified : Bool) (defs : List (String × Def)) : Bool := (entry certified defs).toBool

/-- 推論の成功の後の義務の再検査（`Check.proofFailure`）で断る。 -/
private def obligationRejected (certified : Bool) (defs : List (String × Def)) : Bool :=
  match entry certified defs with
  | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

/-- 推論が求めた問い合わせの全ての位置と番号に、核の検査を通らない証明書（`.use 99`）を渡して断る。
証明書のある行が、渡した証明書を読むことを確かめる対照。 -/
private def brokenRejected (defs : List (String × Def)) : Bool :=
  let q := input defs
  let queries := probedQueries defs
  let supply : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate := fun path index =>
    if queries.any (fun (p, k, _) => p == path && k == index) then
      some { certificate := .use 99, actions := [] } else none
  let broken := { q with logicCertificates := supply }
  !queries.isEmpty &&
  (match CheckAccept.checkProgramAccepted broken accept (source defs) with
  | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false)

/-- 証明書の有無のどちらでも義務の段で断り、推論が求めた問い合わせの中に核の検査を通る証明書を持たないものがある。 -/
private def proofRejected (defs : List (String × Def)) : Bool :=
  obligationRejected false defs && obligationRejected true defs &&
  (requestedQueries defs).any (fun query => (queryCertificate query).isNone)

/-- 同じ位置と番号を共有する問い合わせの位置・番号・数。 -/
private def sharedSlots (defs : List (String × Def)) : List (List Nat × Nat × Nat) :=
  let queries := probedQueries defs
  (queries.filterMap fun ((path, index, _) : List Nat × Nat × CheckSubtyping.LogicQuery) =>
    let n := (queries.filter fun (p, k, _) => p == path && k == index).length
    if 2 ≤ n then some (path, index, n) else none).eraseDups

/-- 注釈の無い束縛が書き出す型が、同じ文脈で束縛の式を推論した型と一致する。 -/
private def inferredAs (defs : List (String × Def)) (Γ : Ctx) (e : Expr) (expected : Ty) : Bool :=
  match CheckInfer.inferExpr (input defs) {} [] [] [] Γ [] none .other [] e with
  | .ok s => CheckCompare.rawTyEq StandardSupport.atoms s.type expected
  | .error _ => false

/-- 引数の文脈。後の引数ほど番号が小さい。 -/
private def paramCtx (ps : List Ty) : Ctx := ps.foldl Ctx.extend []

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`AndConditionEntryExamples` と同じ形）。 -/
elab "expected_branch% " label:str "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. =>
    Lean.logInfo m!"{label.getString}: {e}"
    return e
  | .step value .. =>
    Lean.logInfo m!"{label.getString}: {value}"
    return value

elab "#expected_branch_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 判断

拒否は全て、推論が成功した後の義務の再検査（`reason = "type or certificate check failed"`）での拒否である。
`proofRejected` は、証明書の有無の両方でこの段で断り、推論が求めた問い合わせの中に核の検査を通る証明書を
持たないものがあることまで確かめる。 -/

/-! ### (A) property_library "if expression"・"else if expression" -/

-- (A) の二つは、真の枝の事実が比較そのもの（比較の同値の篩を極性で簡約して開いた事実）なので、
-- 推論の自前の探索が証明書なしで示して受理する。
#guard expected_branch% "(A if) 受理（証明書なし）" (accepted false [("expression", ifExprDef)])
#guard expected_branch% "(A if) 受理（証明書あり）" (accepted true [("expression", ifExprDef)])
#guard expected_branch% "(A if) 壊した証明書を断る" (brokenRejected [("expression", ifExprDef)])
#guard expected_branch% "(A else if) 受理（証明書なし）" (accepted false [("expression", elseIfExprDef)])
#guard expected_branch% "(A else if) 受理（証明書あり）" (accepted true [("expression", elseIfExprDef)])
#guard expected_branch% "(A 対照 偽の枝) 拒否" (proofRejected [("expression", ifExprElseDef)])
#guard expected_branch% "条件から非負の事実を得られない if を拒否" (proofRejected [("f", ifNoFactDef)])
#guard expected_branch% "非負と分からない値を返す match を拒否" (proofRejected [("f", matchNoFactDef)])
#guard expected_branch% "(A return match) 両腕が結果型を満たす" (accepted false [("f", returnedMatchDef zero)])
#guard expected_branch% "(A return match 対照) 偽の腕が結果型を満たさない"
  (proofRejected [("f", returnedMatchDef (.negInt ⟨1, by decide⟩))])

/-! ### (B) refinement_domains "annotated binding and nested else if"・"call argument expects a refined match result" -/

#guard expected_branch% "(B 束縛) 受理（証明書なし）" (accepted false [("f", annotatedElseIfDef ne)])
#guard expected_branch% "(B 束縛) 受理（証明書あり）" (accepted true [("f", annotatedElseIfDef ne)])
#guard expected_branch% "(B 束縛 対照) xs: List[Integer] の拒否" (proofRejected [("f", annotatedElseIfDef ints)])
#guard expected_branch% "(B 引数) 受理（証明書なし）" (accepted false [("need", needOptionDef), ("f", argumentMatchDef ne)])
#guard expected_branch% "(B 引数) 受理（証明書あり）" (accepted true [("need", needOptionDef), ("f", argumentMatchDef ne)])
#guard expected_branch% "(B 引数 対照) xs: List[Integer] の拒否"
  (proofRejected [("need", needOptionDef), ("f", argumentMatchDef ints)])

/-! ### (C) refinement_domains "nested left facts check right operand"・"conjunction in else if" -/

#guard expected_branch% "(C 左の事実) 拒否（証明書なし）" (obligationRejected false [("probe", leftFactsDef)])
#guard expected_branch% "(C 左の事実) 受理（証明書あり）" (accepted true [("probe", leftFactsDef)])
#guard expected_branch% "(C 左の事実 括弧なし) 受理（証明書あり）" (accepted true [("probe", leftFactsBareDef)])
#guard expected_branch% "(C 対照 右だけ) 左辺の事実の無い List.at の拒否" (proofRejected [("probe", rightFirstDef)])
#guard expected_branch% "(C else if) 拒否（証明書なし）" (obligationRejected false [("probe", andInElseIfDef)])
#guard expected_branch% "(C else if) 受理（証明書あり）" (accepted true [("probe", andInElseIfDef)])
#guard expected_branch% "(C else if) 同じ位置と番号を共有する問い合わせが無い" ((sharedSlots [("probe", andInElseIfDef)]).isEmpty)
#guard expected_branch% "(C else if 事実なし) 外側の条件に事実が無ければ受理（証明書あり）"
  (accepted true [("probe", andInElseIfPlainDef)])
#guard expected_branch% "(C 入れ子) 拒否（証明書なし）" (obligationRejected false [("probe", andInThenDef)])
#guard expected_branch% "(C 入れ子) 受理（証明書あり）" (accepted true [("probe", andInThenDef)])
#guard expected_branch% "(C 入れ子) 同じ位置と番号を共有する問い合わせが無い" ((sharedSlots [("probe", andInThenDef)]).isEmpty)
#guard expected_branch% "(C 対照 else if の偽の枝) 拒否" (proofRejected [("probe", andInElseIfFalseDef)])

/-! ### (D) 探り1: 注釈の無い比較の束縛を and に置く形 -/

#guard expected_branch% "(D) ok の束縛の型は推論した型"
  (inferredAs [("probe", okAndDef)] ((paramCtx [ints, int]).extend lengthBoundType) (le zero (.local 1)) okBoundType)
#guard expected_branch% "(D) 拒否（証明書なし）" (obligationRejected false [("probe", okAndDef)])
#guard expected_branch% "(D) 受理（証明書あり）" (accepted true [("probe", okAndDef)])
#guard expected_branch% "(D 対照 偽の枝) 拒否" (proofRejected [("probe", okAndElseDef)])
#guard expected_branch% "(D 対照 篩なし) bind ok: Boolean の拒否" (proofRejected [("probe", okPlainDef)])

/-! ### (E) 探り2: 引数の位置の if

直接の呼び出しの値でない引数は、期待の型なしで推論して新しい値として束縛し（`inferExprsFuel .related`）、束縛した型を
引数の型と比べる。if の型は枝の合流（`joinType`）の `Integer` であり、枝の事実を持たない。 -/

#guard expected_branch% "引数位置の if を期待型なしに推論すると非負を示せない" (proofRejected [("need", needNonnegDef), ("f", argIfDef)])
#guard expected_branch% "(E 対照 偽の枝) 拒否" (proofRejected [("need", needNonnegDef), ("f", argIfElseDef)])
#guard expected_branch% "(E 束縛) 受理（証明書なし）" (accepted false [("need", needNonnegDef), ("f", argBoundDef)])
#guard expected_branch% "(E 束縛) 受理（証明書あり）" (accepted true [("need", needNonnegDef), ("f", argBoundDef)])

/-! ### (F) 探り3: スロットを参照する篩の引数の位置の if -/

#guard expected_branch% "依存する引数位置の if の合流で上限を示せない" (proofRejected [("need2", need2Def), ("f", slotOkDef)])
#guard expected_branch% "真の枝の条件が依存する上限より弱ければ拒否" (proofRejected [("need2", need2Def), ("f", slotWeakDef)])
#guard expected_branch% "偽の枝の 0 が依存する上限未満と分からなければ拒否" (proofRejected [("need2", need2Def), ("f", slotZeroDef)])
#guard expected_branch% "条件に使った値と先行する実引数が異なれば拒否" (proofRejected [("need2", need2Def), ("f", slotWrongNDef)])

/-! ### (G) ラムダの return の if の枝 -/

private def incrementLambda (ret signature : Ty) : Def :=
  let body := .binary .add int (.local 0) one
  definition [] [] signature (.last (.lam ["n"] [int] ret Eff.empty (.last (.returnE ret body))))

#guard expected_branch% "整数を返す加算のラムダを受理"
  (accepted false [("probe", incrementLambda int (.fn ["n"] [int] int Eff.empty))])

#guard expected_branch% "加算の結果が引数に等しいとする篩を拒否"
  (let ret := Ty.refined int (.eq (.var 0) (.var 1))
   obligationRejected false [("probe", incrementLambda ret (.dependentFn (.param "n" int (.done ret Eff.empty))))])

#guard expected_branch% "(G) g の束縛の型は推論した型"
  (inferredAs [("f", lambdaDef id)] (paramCtx [int]) (lambdaExpr id) lambdaFnTy)
-- (G) の二つは、真の枝の事実が比較そのもの（比較の同値の篩を極性で簡約して開いた事実）なので、
-- 推論の自前の探索が証明書なしで示して受理する。
#guard expected_branch% "(G 末尾) 受理（証明書なし）" (accepted false [("f", lambdaDef id)])
#guard expected_branch% "(G 末尾) 受理（証明書あり）" (accepted true [("f", lambdaDef id)])
#guard expected_branch% "(G returnE) 受理（証明書なし）" (accepted false [("f", lambdaDef (.returnE nonnegTy))])
#guard expected_branch% "(G returnE) 受理（証明書あり）" (accepted true [("f", lambdaDef (.returnE nonnegTy))])
#guard expected_branch% "(G 対照 偽の枝) 拒否" (proofRejected [("f", lambdaElseDef)])


/-! ### 案内の型を使う形（`Exchange.JoinGuides` が作る経路の表を実入口へ渡す）

経路の番号は、Exchange の変換（`JoinGuides.block` と `CheckInput.joinGuideEntries`）が
`argIfDef` の `.ite` に付ける `[0,1,1,0,0,0]` である。処理系は候補の結合で `join` を書き、
Lean はその案内を `joinChoice` で引いて受理する。 -/

private def guideArgIfDef : Def := argIfDef

private def argIfBindDef : Def :=
  definition ["x"] [int] int (.last (call "need" [some "k"]
    [.ite (ge (.local 0) zero)
      (.bind .bind int (.local 0) (.last (.local 0))) (.last zero)]))

private def normalizedGuidePath (path : List Nat) : List Nat :=
  let rootLength := if path.head? == some 1 then 4 else 3
  path.take rootLength ++ (path.drop rootLength).map (fun i => if i == 26 then 1 else i)

private def guidedInput (guides : List (List Nat × Ty)) (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let find (path : List Nat) := (guides.find? fun entry => entry.1 == path).map Prod.snd
  { q with joinGuides := fun path =>
      match find path with
      | some guide => some guide
      | none => find (normalizedGuidePath path) }

private def guidedResult (guides : List (List Nat × Ty)) (defs : List (String × Def)) :=
  CheckAccept.checkProgramAccepted (guidedInput guides defs) accept (source defs)

private def guidedRejected (guides : List (List Nat × Ty)) (defs : List (String × Def)) : Bool :=
  match guidedResult guides defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

private def guidedRejectedFor (guides : List (List Nat × Ty)) (defs : List (String × Def))
    (reason : String) : Bool :=
  match guidedResult guides defs with
  | .error (.typing e) => e.kind == .rejected && e.reason == reason
  | _ => false

private def argIfPath : List Nat := [0, 1, 1, 0, 0, 0]

/-- 案内 `Integer{v | 0 <= v}` で `need(k: if x >= 0 then x else 0 end if)` を受理する。 -/
def argIfGuideAccepted : Bool := (guidedResult [(argIfPath, nonnegTy)]
  [("need", needNonnegDef), ("f", guideArgIfDef)]).toBool

/-- 枝が案内の篩を満たさない入力を断る。 -/
def argIfGuideBranchRejected : Bool := guidedRejected [(argIfPath, nonnegTy)]
  [("need", needNonnegDef), ("f", argIfElseDef)]

/-- 枝の中の束縛を参照する案内を、形成の検査で断る。 -/
def argIfGuideFormationRejected : Bool := guidedRejectedFor
  [(argIfPath, Ty.refined int (.lt (.integer 0) (.var 2)))]
  [("need", needNonnegDef), ("f", argIfBindDef)] "join guide is not a valid type"

/-- 効果の行を持つ型の案内を断る。 -/
def argIfGuideEffectRejected : Bool := guidedRejectedFor
  [(argIfPath, .fn ["y"] [int] int Eff.empty)]
  [("need", needNonnegDef), ("f", guideArgIfDef)] "join guide type is not supported"

#guard expected_branch% "argIfGuideAccepted" (argIfGuideAccepted)
#guard expected_branch% "argIfGuideBranchRejected" (argIfGuideBranchRejected)
#guard expected_branch% "argIfGuideFormationRejected" (argIfGuideFormationRejected)
#guard expected_branch% "argIfGuideEffectRejected" (argIfGuideEffectRejected)


private def zeroTy : Ty := .refined int (.eq (.var 0) (.integer 0))

private def need2NonnegDef : Def :=
  definition ["a", "k"] [int, nonnegTy] int (.last (.local 0))

private def need3NonnegDef : Def :=
  definition ["a", "k", "m"] [int, nonnegTy, zeroTy] int (.last (.local 0))

private def argAfterValueDef : Def :=
  definition ["x"] [int] int (.last (call "need2" [some "a", some "k"]
    [.local 0, .ite (ge (.local 0) zero) (.last (.local 0)) (.last zero)]))

private def twoIfsArgDef : Def :=
  definition ["x"] [int] int (.last (call "need3" [some "a", some "k", some "m"]
    [.local 0,
     .ite (ge (.local 0) zero) (.last (.local 0)) (.last zero),
     .ite (ge (.local 0) zero) (.last zero) (.last zero)]))

private def isNonnegGuideDef : Def :=
  definition ["k"] [nonnegTy] boolean (.last (.literal (.boolean true)))

private def andRightGuideDef : Def :=
  definition ["x", "y", "c"] [int, int, boolean] int
    (.last (.ite (.and (.and (le zero (.local 2)) (le zero (.local 1)))
      (call "isNonneg" [some "k"] [.ite (.local 0) (.last one) (.last zero)]))
      (.last zero) (.last zero)))

private def orRightGuideDef : Def :=
  definition ["x", "y", "c"] [int, int, boolean] int
    (.last (.ite (.or (le zero (.local 2))
      (call "isNonneg" [some "k"] [.ite (.local 0) (.last one) (.last zero)]))
      (.last zero) (.last zero)))

/-- 値の引数の後ろの `if` に案内を引く。 -/
def argAfterValueGuideAccepted : Bool := (guidedResult [(argIfPath, nonnegTy)]
  [("need2", need2NonnegDef), ("f", argAfterValueDef)]).toBool

/-- 値の引数の後ろの二つの `if` に、それぞれの案内を引く。 -/
def twoIfsGuideAccepted : Bool := (guidedResult
  [(argIfPath, nonnegTy), ([0,1,1,0,0,1,0], zeroTy)]
  [("need3", need3NonnegDef), ("f", twoIfsArgDef)]).toBool

/-- 篩付きの `and` の右辺の内側の `if` に案内を引く。 -/
def andRightGuideAccepted : Bool := (guidedResult
  [([0,1,1,0,0,1,0,0], nonnegTy)]
  [("isNonneg", isNonnegGuideDef), ("f", andRightGuideDef)]).toBool

/-- 篩付きの `or` の右辺の内側の `if` に案内を引く。 -/
def orRightGuideAccepted : Bool := (guidedResult
  [([0,1,1,0,0,1,0,0], nonnegTy)]
  [("isNonneg", isNonnegGuideDef), ("f", orRightGuideDef)]).toBool

#guard expected_branch% "argAfterValueGuideAccepted" (argAfterValueGuideAccepted)
#guard expected_branch% "twoIfsGuideAccepted" (twoIfsGuideAccepted)
#guard expected_branch% "andRightGuideAccepted" (andRightGuideAccepted)
#guard expected_branch% "orRightGuideAccepted" (orRightGuideAccepted)

/-! ## 拒否の行の失敗した問い合わせ -/

private def failedQueries (defs : List (String × Def)) :=
  ((probedQueries defs).filter (fun (_, _, query) => (queryCertificate query).isNone)).map
    (fun (path, _, query) => (path, query.goal))

#expected_branch_result "(E) 失敗した問い合わせ" (failedQueries [("need", needNonnegDef), ("f", argIfDef)])
#expected_branch_result "(F) 失敗した問い合わせ" (failedQueries [("need2", need2Def), ("f", slotOkDef)])

/-! ## 固定した証明書を読む位置と番号

ここで使う鍵と証明書は手書きで与える。実入口は前提とゴールを組み立て直し、同じ標準表で各対を検査する。 -/

private def positiveTy : Ty := .refined int (.lt (.integer 0) (.var 0))

private def leafDefs : List (String × Def) :=
  [("probe", definition ["x"] [positiveTy] nonnegTy (.last (.local 0)))]

private def reflexiveBool (t : Term) : Pred := .compare .boolean .eq t t

private def branchDefs : List (String × Def) :=
  [("probe", definition ["b", "ys", "zs"]
    [.refined boolean (reflexiveBool (.var 0)), .list positiveTy, .list nonnegTy] unit
    (.lastDiscard (.ite (.local 2) (.last (.local 1)) (.last (.local 0)))))]

/-- 数値の事実とゴールの否定の和は `0 ≤ -2`。前提の順で読む番号を各例で指定する。 -/
private def nonnegativeProof (consumes positive negative : Nat) : Certificate :=
  .refute (Nat.rec
    (.derive (.combine [(positive, 1), (negative, 1)] ⟨[0, 0, 0, 0], -2⟩)
      (.closeLinear (negative + 1)))
    (fun _ proof => .consume proof) consumes)

private def fixedEntry (defs : List (String × Def))
    (proofs : List (List Nat × Nat × Certificate)) : Except CheckAccept.EntryError Unit :=
  let q := input defs
  let proof path index := (proofs.find? fun (p, i, _) => p == path && i == index).map
    fun (_, _, c) => { certificate := c, actions := [] }
  CheckAccept.checkProgramAccepted {q with logicCertificates := proof} accept (source defs)

private def fixedRejected (defs : List (String × Def))
    (proofs : List (List Nat × Nat × Certificate)) : Bool :=
  match fixedEntry defs proofs with
  | .error (.typing e) =>
      e.path == [0,0,1] && e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

private def fixedBranches (trueIndex falseIndex : Nat) (joinPath : List Nat) :
    List (List Nat × Nat × Certificate) :=
  [([0,0,1,0], trueIndex, .leaf ⟨reflexiveBool (.boolean true), .closed, [], []⟩),
   ([0,0,1,0], falseIndex, .leaf ⟨reflexiveBool (.boolean false), .closed, [], []⟩),
   (joinPath, 0, nonnegativeProof 9 0 4),
   ([0,0,1,0,1,0,20], 0, nonnegativeProof 11 0 5)]

#guard expected_branch% "固定葉を受理"
  ((fixedEntry leafDefs [([0,0,1,0], 0, nonnegativeProof 7 2 3)]).isOk)
#guard expected_branch% "固定葉が無ければ拒否" (fixedRejected leafDefs [])
#guard expected_branch% "固定葉の番号だけを移すと拒否"
  (fixedRejected leafDefs [([0,0,1,0], 1, nonnegativeProof 7 2 3)])
#guard expected_branch% "真・偽の枝と合流の固定鍵で受理"
  ((fixedEntry branchDefs (fixedBranches 1 2 [0,0,1,0,3])).isOk)
-- 枝の事実は構造的な証明書で示し、`[0,0,1,0]` の鍵を読まない。真・偽の番号を交換しても受理する。
#guard expected_branch% "真・偽の番号を交換しても、枝の事実の鍵を読まずに受理"
  ((fixedEntry branchDefs (fixedBranches 2 1 [0,0,1,0,3])).isOk)
#guard expected_branch% "合流の位置だけを条件の位置へ移すと拒否"
  (fixedRejected branchDefs (fixedBranches 1 2 [0,0,1,0]))
#print axioms brokenRejected

#print axioms positiveTy
#print axioms leafDefs
#print axioms reflexiveBool
#print axioms branchDefs
#print axioms nonnegativeProof
#print axioms fixedEntry
#print axioms fixedRejected
#print axioms fixedBranches

#print axioms certifiedInput
#print axioms accepted
#print axioms obligationRejected
#print axioms proofRejected
#print axioms inferredAs

/-! ## record の構築と結果の包含

欄の型は Integer なので、record の構築・更新の篩は truth になる。結果の篩は外側の x が非負であることを求める。
包含の証明書を構築の義務へ渡すと拒否される。二重の篩の例では、更新元の構築と結果型の内側の比較が旧鍵を共有する。 -/

private def recordDecl : RecordDecl := ⟨"Pos", 0, [("n", int)]⟩

private def recordProbe (nested update opened : Bool) : Materials :=
  let target := Ty.refined (.data "Pos" []) (.le (.integer 0) (.var 1))
  let result := if nested then Ty.refined target .truth else target
  let base := Expr.record "Pos" [] [0] (args [.local 0])
  let expr := if update then .recordUpdate "Pos" [] 1 [0] base (args [.local 0]) else base
  let d := definition ["x"] [positiveTy] result (.last expr)
  { defs := [("probe", if opened then {d with rangeParams := [.endpoint]} else d)]
    cons := [("Pos", recordDecl.conDecl)]
    conFields := [("Pos", ["n"])]
    records := [("Pos", recordDecl)] }

private def recordEntry (nested update opened : Bool) (key : List Nat) (index : Nat) : Except CheckAccept.EntryError Unit :=
  let m := recordProbe nested update opened
  let base := m.input (input m.defs)
  let cert : CheckSubtyping.ExchangeCertificate :=
    {certificate := nonnegativeProof 7 2 3, actions := []}
  let q := {base with logicCertificates := fun path proofIndex =>
    if path == key && proofIndex == index then Option.some cert else Option.none}
  CheckAccept.checkProgramAccepted q accept m.program

private def recordRejected (nested update opened : Bool) (key : List Nat) (index : Nat) : Bool :=
  match recordEntry nested update opened key index with
  | .error (.typing e) =>
      e.path == [0,0,1] && e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

-- record の構築は値の項になり、篩の型への包含は値の項の証明（`E_Refine`）で示す。
-- その証明は record 自身の篩の証明と鍵がぶつからないよう番号 1 に置く（`substitutedIndex`）。
-- 旧来の包含の鍵（`path ++ [20]` の番号 0）と、代入の証明の旧い番号 0 はどちらも拒否する。
#guard expected_branch% "record の構築と包含を別鍵で受理"
  ((recordEntry false false false [0,0,1,0] 1).isOk)
#guard expected_branch% "record の構築と包含の旧鍵を拒否"
  (recordRejected false false false [0,0,1,0] 0)
#guard expected_branch% "record の構築と包含の旧い包含鍵を拒否"
  (recordRejected false false false [0,0,1,0,20] 0)
#guard expected_branch% "record の更新と包含を別鍵で受理"
  ((recordEntry false true false [0,0,1,0,20] 0).isOk)
#guard expected_branch% "record の更新と包含の旧鍵を拒否"
  (recordRejected false true false [0,0,1,0] 0)
#guard expected_branch% "二重の篩を使う record の更新を別鍵で受理"
  ((recordEntry true true false [0,0,1,0,20,0] 0).isOk)
#guard expected_branch% "二重の篩を使う record の更新の旧鍵を拒否"
  (recordRejected true true false [0,0,1,0,0] 0)
#guard expected_branch% "範囲を開いた入口で二重の篩を使う record の更新を受理"
  ((recordEntry true true true [0,0,1,0,20,0] 0).isOk)
#guard expected_branch% "範囲を開いた入口で二重の篩を使う record の更新の旧鍵を拒否"
  (recordRejected true true true [0,0,1,0,0] 0)

#print axioms recordDecl
#print axioms recordProbe
#print axioms recordEntry
#print axioms recordRejected

/-! ## 二つの実引数列と採否前の事実の位置 -/

private def splitSpreadDefs : List (String × Def) :=
  let lengthOne := Ty.refined ints (.eq (.measure .listLength (.var 0)) (.integer 1))
  [("join", definition ["xs", "ys"] [lengthOne, ints] lengthOne (.last (.local 1))),
   ("probe", definition ["xs", "x"] [ints, int] ints
      (.last (.listSpread int (.funName "join" [] []) (args [.local 0]) (.local 1) (args [.local 0]))))]

/-- 前置リストは束縛した値を一つ持つ。二度目の呼出しの先頭の値は一度目の結果である。 -/
private def prefixLengthProof : Certificate :=
  let xs := Term.listValue [some (.var 2)]
  .leaf ⟨.eq (.measure .listLength xs) (.integer 1), .listValueLength, [xs], []⟩

private def splitFactDefs : List (String × Def) :=
  let eqBool (u v : Term) := Pred.compare .boolean .eq u v
  let p := eqBool (.var 0) (.var 2)
  let q := Pred.or (eqBool (.var 0) (.var 1)) (.le (.integer 0) (.var 3))
  let cond := Ty.refined (.refined boolean p) q
  let target := Ty.refined boolean (Pred.or (eqBool (.var 0) (.var 1)) (.le (.integer 0) (.var 2)))
  [("need", definition ["x", "z", "value"] [int, boolean, target] unit (.last .unit)),
   ("probe", definition ["x", "y", "z", "b"] [positiveTy, boolean, boolean, cond] unit
      (.last (.ifOnly (.local 0) (.last (call "need" [some "x", some "z", some "value"]
        [.local 3, .local 1, .literal (.boolean true)])))))]

/-- 二番目の事実は、最初の六つの仮定を使わず、x の正値とゴールの否定から閉じる。 -/
private def secondFactProof : Certificate :=
  let contradiction := Refutation.derive
    (.combine [(0, 1), (1, 1)] ⟨List.replicate 6 0, -2⟩) (.closeLinear 2)
  let rest := Refutation.consume (.consume (.discardTodo (.consume (.discardTodo (.consume contradiction)))))
  .refute (.consume (Nat.rec rest (fun _ c => .consume (.discardTodo c)) 6))

private def rejectedSecondDef (defs : List (String × Def))
    (proofs : List (List Nat × Nat × Certificate)) : Bool :=
  match fixedEntry defs proofs with
  | .error (.typing e) =>
      e.path == [0,1,1] && e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

#guard expected_branch% "前置と後置の実引数を別の位置で受理"
  ((fixedEntry splitSpreadDefs [([0,1,1,0,22,1], 0, prefixLengthProof)]).isOk)
#guard expected_branch% "前置と後置の実引数が共有した旧鍵を拒否"
  (rejectedSecondDef splitSpreadDefs [([0,1,1,0,1], 0, prefixLengthProof)])
#guard expected_branch% "最初の事実を採らず、二番目の元の番号で受理"
  ((fixedEntry splitFactDefs [([0,1,1,0], 2, secondFactProof)]).isOk)
-- 条件の二つの篩の事実は、どちらも構造的な証明書で示し、`[0,1,1,0]` の鍵を読まない。
-- 番号を詰めた旧鍵も、証明書の欠落も受理する（元の番号で読む規則は、構造的な証明書を組めずに
-- 照会へ戻る事実に残る）。
#guard expected_branch% "二番目の番号を詰めた旧鍵でも、枝の事実の鍵を読まずに受理"
  ((fixedEntry splitFactDefs [([0,1,1,0], 1, secondFactProof)]).isOk)
#guard expected_branch% "二番目の証明書が無くても、枝の事実の鍵を読まずに受理"
  ((fixedEntry splitFactDefs []).isOk)

#print axioms splitSpreadDefs
#print axioms prefixLengthProof
#print axioms splitFactDefs
#print axioms secondFactProof
#print axioms rejectedSecondDef

/-! ## 構造的な証明書を組めずに照会へ戻る枝の事実

条件の篩 `listLength([v]) = n` を値で開いた事実 `listLength([true]) = n` は、`v` を値に替える合同を
要するので、構造的な証明書（`CheckStructural.leafFact`）を組めない。そのとき枝の事実は従来の照会
（`branchProofs`）に戻り、採否の前の候補の番号（真の枝は 1）で証明書を読み、示せない事実を落とす。

- `fallbackDefs`: `n` の篩 `listLength([true]) = n` から、検査器の既定の探索が事実を示す。番号 1 に
  示せない証明書を渡すと読んで断り、同じ証明書を番号 2 に置くと読まずに既定の探索で受理する。
- `unprovedDefs`: `n` に篩が無く、事実は既定の探索で示せない。証明書が無ければ事実を落とし、
  その事実（前提の 3 番目）を `use` する本体の義務を断る。 -/

private def lengthOfTrue : Pred := .eq (.measure .listLength (.listValue [some (.boolean true)])) (.var 0)
private def lengthOfSelf : Pred := .eq (.measure .listLength (.listValue [some (.var 0)])) (.var 1)

private def needLengthDef : Def :=
  definition ["n", "xs"] [int, .refined (.list boolean) (.eq (.measure .listLength (.var 0)) (.var 1))] unit
    (.last .unit)

private def fallbackProbe (n : Ty) : List (String × Def) :=
  [("need", needLengthDef),
   ("probe", definition ["n", "b"] [n, .refined boolean lengthOfSelf] unit
      (.last (.ifOnly (.local 0) (.last (call "need" [some "n", some "xs"]
        [.local 1, .list boolean (args [.literal (.boolean true)])])))))]

private def fallbackDefs : List (String × Def) := fallbackProbe (.refined int lengthOfTrue)
private def unprovedDefs : List (String × Def) := fallbackProbe int

private def fallbackProofs (fact : Option (Nat × Nat)) (use : Nat) : List (List Nat × Nat × Certificate) :=
  (match fact with | some (i, j) => [([0,1,1,0], i, .use j)] | none => []) ++
  [([0,1,1,0,1,0,2,1], 0, .use use)]

#guard expected_branch% "照会へ戻る枝の事実を、候補の番号の証明書で受理"
  ((fixedEntry fallbackDefs (fallbackProofs (some (1, 4)) 4)).isOk)
#guard expected_branch% "照会へ戻る枝の事実の番号に示せない証明書を渡すと拒否"
  (rejectedSecondDef fallbackDefs (fallbackProofs (some (1, 0)) 4))
#guard expected_branch% "示せない証明書を別の番号へ移すと読まず、既定の探索で受理"
  ((fixedEntry fallbackDefs (fallbackProofs (some (2, 0)) 4)).isOk)
#guard expected_branch% "照会へ戻る示せない事実は、証明書が無ければ落として、それを使う義務を拒否"
  (rejectedSecondDef unprovedDefs (fallbackProofs none 3))

#print axioms lengthOfTrue
#print axioms lengthOfSelf
#print axioms needLengthDef
#print axioms fallbackProbe
#print axioms fallbackProofs

end
end Benitoite.Release.Refinement.Surface.ExpectedBranchEntryExamples
