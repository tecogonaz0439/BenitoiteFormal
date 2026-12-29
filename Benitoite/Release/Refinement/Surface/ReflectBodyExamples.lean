import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 本体から定義の表への写しの例

`@reflect` の関数の本体を節と停止の義務の列へ写し、定義の表（`Program.reflectDefsWith`）を作る例。`match` を持たない
本体は案内を `.unknown` にし（型を読むのは `match` だけである）、`match` を持つ本体は照合する値の型を持つ案内を手で
与える。実入口の例は `ReflectCoverageExamples.lean` にある。 -/

namespace Benitoite.Release.Refinement.Surface.ReflectBodyExamples
open Check

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def one (e : Expr) : Exprs := .cons e .nil
private def call (f : FunName) (label : String) (e : Expr) : Expr :=
  .call (.funName f [] []) [some label] [0] (one e)
private def decl (name : String) (param ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := noEff, reflect := some {},
    body := body }
private def ret (a : Ty) (e : Expr) : Block := .last (.returnE a e)
private def formation : CheckFormation.Input := { atoms := [], ctors := fun d => if d = "Tree" then ["Leaf", "Node"] else [] }
private def univ : ReflectUniverse := { dataNames := ["Tree"], ctors := formation.ctors }

/-- 型を読まない本体の案内。 -/
private def noGuide : FunName → Option Guide := fun _ => some .unknown
/-- `return match … end match` の案内（照合する値の型だけを持つ）。 -/
private def matchGuide (a : Ty) : Guide :=
  .node .B_Last {} [.node .E_ReturnTail {} [.node .E_Match { types := [a] } [.unknown, .unknown]]]

private def table (p : Program) (guides : FunName → Option Guide := noGuide)
    (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : LogicDefs :=
  p.reflectDefsWith formation guides univ (.ofProgramWithWidening p) choice

private def bodyOut (p : Program) (f : FunName) (g : Guide := .unknown) : Option ReflectOut :=
  (p.defs f).bind fun d => p.reflectBodyOut? formation univ f d g

/-! ## `sumTo`・`three` -/

/-- `sumTo(n: Integer{v | 0 <= v})` の `return if n <= 0 then 0 else n + sumTo(n: n - 1) end if`。 -/
private def sumTo : Def := decl "n" (.refined int nonNegative) int
  (ret int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
    (.last (.binary .add int (.local 0) (call "sumTo" "n" (.binary .sub int (.local 0) (lit 1)))))))
/-- `three() -> Integer` の `return 3`。 -/
private def three : Def :=
  { tparams := [], neffs := 0, names := [], params := [], ret := int, eff := noEff, reflect := some {}, body := ret int (lit 3) }

private def basic : Program where
  defs := fun f => if f = "sumTo" then some sumTo else if f = "three" then some three else none
  cons := fun _ => none
  reflectNames := ["sumTo", "three"]

private def basicChoice : FunName → Option DefaultMeasureChoice := fun f => if f = "sumTo" then some (.integerArg 0) else none

-- `sumTo` の二つの節、measure は引数 `n`、義務は `n - 1` の呼出し一つ（経路は `¬(n <= 0)`）。`three` は節一つで義務なし。
#guard match table basic noGuide basicChoice with
  | [("sumTo", { clauses := [⟨.le (.var 0) (.integer 0), .integer 0⟩, ⟨.not (.le (.var 0) (.integer 0)), .add (.var 0) (.app (.defined "sumTo") _ [some (.add (.var 0) (.neg (.integer 1)))])⟩], measure := .metric (.var 0), obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], typeArgs := [] }], .. }), ("three", { clauses := [⟨.truth, .integer 3⟩], measure := .metric (.integer 0), obligations := [], .. })] => true
  | _ => false
-- 成分は `three` が前（`sumTo` も `three` も互いを呼ばない。番号は成分の順）。
#guard ((table basic noGuide basicChoice).map fun (f, r) => (f, r.component)) = [("sumTo", 0), ("three", 1)] ||
  ((table basic noGuide basicChoice).map fun (f, r) => (f, r.component)) = [("sumTo", 1), ("three", 0)]
#guard LogicDefs.reflectWellFormedOk (table basic noGuide basicChoice)
-- 処理系の選択が無ければ `sumTo` は表に入らない。
#guard ((table basic).lookup "sumTo").isNone

/-! ## `down(x, n)` と処理系の選択 -/

/-- `down(x: Integer{v | 0 <= v}, n: Integer{v | 0 <= v})` の `return if n <= 0 then 0 else down(x: x, n: n - 1) end if`。 -/
private def down : Def :=
  { tparams := [], neffs := 0, names := ["x", "n"], params := [.refined int nonNegative, .refined int nonNegative],
    ret := int, eff := noEff, reflect := some {},
    body := ret int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "down" [] []) [some "x", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil))))) }
private def downProg : Program where
  defs := fun f => if f = "down" then some down else none
  cons := fun _ => none
  reflectNames := ["down"]

-- 選択 `integerArg 1` の measure は `n`（番号 0）、義務は `n - 1` の呼出し一つ（引数は仮引数の順 `[x, n - 1]`）。
#guard match table downProg noGuide (fun _ => some (.integerArg 1)) with
  | [("down", { measure := .metric (.var 0), obligations := [{ callee := "down", arguments := [some (.var 1), some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. })] => true
  | _ => false

/-! ## 真偽値の等号と分岐する部分式 -/

/-- `choose(b: Boolean)` の `return if b then 1 else 0 end if`。 -/
private def choose : Def := decl "b" bool int (ret int (.ite (.local 0) (.last (lit 1)) (.last (lit 0))))
/-- `f(n: Integer)` の本体（`decreases` は使わない。義務の列だけを見る）。 -/
private def fOf (body : Block) : Def := decl "n" int int body
private def branches (f : Def) : Program where
  defs := fun g => if g = "choose" then some choose else if g = "f" then some f else none
  cons := fun _ => none
  reflectNames := ["choose", "f"]

-- 真偽値の局所の条件は `.compare .boolean .eq b true`（整数の等号 `.eq` ではない）。
#guard match bodyOut (branches (fOf (ret int (lit 0)))) "choose" with
  | some { cases := [(.compare .boolean .eq (.var 0) (.boolean true), .integer 1, _), (.not (.compare .boolean .eq (.var 0) (.boolean true)), .integer 0, _)], obligations := [] } => true
  | _ => false

-- `else if` の下の呼出しの義務が落ちない: `if n <= 0 then 0 else if n <= 5 then f(n - 1) else f(n - 2)`。
private def elseIfBody : Block :=
  ret int (.elseIf (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
    (.ite (.binary .le int (.local 0) (lit 5)) (.last (call "f" "n" (.binary .sub int (.local 0) (lit 1))))
      (.last (call "f" "n" (.binary .sub int (.local 0) (lit 2))))))
#guard match bodyOut (branches (fOf elseIfBody)) "f" with
  | some { cases := [_, _, _], obligations := [{ callee := "f", path := [.not (.le (.var 0) (.integer 0)), .le (.var 0) (.integer 5)], .. }, { callee := "f", path := [.not (.le (.var 0) (.integer 0)), .not (.le (.var 0) (.integer 5))], .. }] } => true
  | _ => false

-- `bind` の後の呼出しの義務が落ちない: `bind m = 0; return f(n: n)`（`n` は束縛の下で番号 1、項は `.var 0`）。
private def bindCallBody : Block := .bind .bind int (lit 0) (ret int (call "f" "n" (.local 1)))
#guard match bodyOut (branches (fOf bindCallBody)) "f" with
  | some { cases := [(.truth, .app (.defined "f") _ [some (.var 0)], _)], obligations := [{ callee := "f", arguments := [some (.var 0)], path := [], .. }] } => true
  | _ => false

-- 外の呼出しの義務を先に、引数の中の呼出しの義務を後に並べる: `f(n: f(n: n))`。
#guard match bodyOut (branches (fOf (ret int (call "f" "n" (call "f" "n" (.local 0)))))) "f" with
  | some { obligations := [{ arguments := [some (.app (.defined "f") _ _)], .. }, { arguments := [some (.var 0)], .. }], .. } => true
  | _ => false

-- 位置の不正な呼出し（一つの仮引数の関数へ位置 `1`）の本体は写せず、表に入らない。
private def badPosition : Block := ret int (.call (.funName "f" [] []) [some "n"] [1] (one (.local 0)))
#guard (bodyOut (branches (fOf badPosition)) "f").isNone
#guard ((table (branches (fOf badPosition))).lookup "f").isNone
#guard ((table (branches (fOf badPosition))).lookup "choose").isSome

-- `bind b = n < 0; return if b then 1 else 2 end if`: 束縛した比較の二つの場合ごとに条件を代入する。
private def bindCompare : Block :=
  .bind .bind bool (.binary .lt int (.local 0) (lit 0)) (ret int (.ite (.local 0) (.last (lit 1)) (.last (lit 2))))
#guard match bodyOut (branches (fOf bindCompare)) "f" with
  | some { cases := [(.lt (.var 0) (.integer 0), .integer 1, _), (.not (.lt (.var 0) (.integer 0)), .integer 2, _)], .. } => true
  | _ => false

-- `bind m = if b then 1 else 2 end if; return m + 1`（`b` は真偽値の引数）。
private def bindIf : Def := decl "b" bool int
  (.bind .bind int (.ite (.local 0) (.last (lit 1)) (.last (lit 2))) (ret int (.binary .add int (.local 0) (lit 1))))
#guard match bodyOut { branches (fOf (ret int (lit 0))) with defs := fun g => if g = "f" then some bindIf else none, reflectNames := ["f"] } "f" with
  | some { cases := [(.compare .boolean .eq (.var 0) (.boolean true), .add (.integer 1) (.integer 1), _), (.not (.compare .boolean .eq (.var 0) (.boolean true)), .add (.integer 2) (.integer 1), _)], .. } => true
  | _ => false

-- 真偽値を返す関数の末尾の比較は二つの節: `return 0 < n`。
#guard match bodyOut (branches (decl "n" int bool (ret bool (.binary .lt int (lit 0) (.local 0))))) "f" with
  | some { cases := [(.lt (.integer 0) (.var 0), .boolean true, _), (.not (.lt (.integer 0) (.var 0)), .boolean false, _)], .. } => true
  | _ => false

/-! ## 相互再帰 -/

/-- `isEven(n)` の `return if n <= 0 then true else isOdd(n: n - 1) end if` と、`isOdd` の対。 -/
private def parity (_self other : FunName) (base : Bool) : Def := decl "n" int bool
  (ret bool (.ite (.binary .le int (.local 0) (lit 0)) (.last (.literal (.boolean base)))
    (.last (call other "n" (.binary .sub int (.local 0) (lit 1))))))
private def mutualProg : Program where
  defs := fun f => if f = "isEven" then some (parity "isEven" "isOdd" true)
    else if f = "isOdd" then some (parity "isOdd" "isEven" false) else none
  cons := fun _ => none
  reflectNames := ["isEven", "isOdd"]

-- 同じ成分の二つの行。義務は相手の関数の呼出し一つ。末尾の真偽値の呼出しは二つの節に分ける。
#guard match table mutualProg noGuide (fun _ => some (.integerArg 0)) with
  | [("isEven", { component := c1, clauses := [⟨.le (.var 0) (.integer 0), .boolean true⟩, _, _], obligations := [{ callee := "isOdd", .. }], .. }), ("isOdd", { component := c2, clauses := [⟨.le (.var 0) (.integer 0), .boolean false⟩, _, _], obligations := [{ callee := "isEven", .. }], .. })] => c1 == c2
  | _ => false
#guard LogicDefs.reflectWellFormedOk (table mutualProg noGuide (fun _ => some (.integerArg 0)))
-- 片方の measure が無ければ（選択が `isEven` だけ）、成分の全ての関数が表に入らない。
#guard (table mutualProg noGuide (fun f => if f = "isEven" then some (.integerArg 0) else none)).isEmpty

/-! ## `match`: `size`・`sizeAll`・`total` -/

private def treeTy : Ty := .data "Tree" []
private def arm1 (q : Pattern) (body : Block) (rest : Arms) : Arms := .cons [⟨q, []⟩] none body rest

/-- `size(t: Tree)` の `return match t with case Leaf => 0 case Node(l, r) => 1 + size(t: l) + size(t: r) end match`
（`Node(l, r)` の `r` が番号 0、`l` が番号 1）。 -/
private def size : Def := decl "t" treeTy int (ret int (.matchE int (.local 0)
  (arm1 (.con none "Leaf" []) (.last (lit 0))
    (arm1 (.con none "Node" [.var, .var])
      (.last (.binary .add int (.binary .add int (lit 1) (call "size" "t" (.local 1))) (call "size" "t" (.local 0))))
      .nil))))
/-- `sizeAll(ts: List[Tree])` の `return match ts with case [] => 0 case [t, ..rest] => size(t: t) + sizeAll(ts: rest) end match`。 -/
private def sizeAll : Def := decl "ts" (.list treeTy) int (ret int (.matchE int (.local 0)
  (arm1 (.list [] none []) (.last (lit 0))
    (arm1 (.list [.var] (some .bind) [])
      (.last (.binary .add int (call "size" "t" (.local 1)) (call "sizeAll" "ts" (.local 0)))) .nil))))
/-- `total(xs: List[Integer])` の `return match xs with case [] => 0 case [x, ..rest] => x + total(xs: rest) end match`。 -/
private def total : Def := decl "xs" (.list int) int (ret int (.matchE int (.local 0)
  (arm1 (.list [] none []) (.last (lit 0))
    (arm1 (.list [.var] (some .bind) []) (.last (.binary .add int (.local 1) (call "total" "xs" (.local 0)))) .nil))))

private def trees : Program where
  defs := fun f => if f = "size" then some size else if f = "sizeAll" then some sizeAll
    else if f = "total" then some total else none
  cons := fun c => if c = "Leaf" then some ⟨"Tree", 0, []⟩ else if c = "Node" then some ⟨"Tree", 0, [treeTy, treeTy]⟩
    else none
  dataConstructors := fun d => if d = "Tree" then ["Leaf", "Node"] else []
  reflectNames := ["size", "sizeAll", "total"]

private def treeGuides : FunName → Option Guide := fun f =>
  if f = "size" then some (matchGuide treeTy) else if f = "sizeAll" then some (matchGuide (.list treeTy))
  else if f = "total" then some (matchGuide (.list int)) else none
private def treeChoice : FunName → Option DefaultMeasureChoice := fun f =>
  if f = "size" then some (.dataArg 0) else if f = "sizeAll" || f = "total" then some (.listArg 0) else none

private def nodeField (k : Nat) : Term := .field ⟨"Tree", "Node", k, .data⟩ (.var 0)
private def lenTs : Term := .measure .listLength (.var 0)
private def restTs : Term := listSliceTerm (.var 0) (.integer 1) (.add lenTs (.integer 0))

-- `size`: 腕の条件は構成子の判定で、二つ目の腕は前の腕の除外を持つ。義務は `l` の呼出し、`r` の呼出しの順。
#guard match (table trees treeGuides treeChoice).lookup "size" with
  | some { clauses := [⟨.constructorIs (.var 0) "Leaf", .integer 0⟩, ⟨.and (.not (.constructorIs (.var 0) "Leaf")) (.constructorIs (.var 0) "Node"), _⟩], measure := .dataSize 0, obligations := [{ callee := "size", arguments := [some (.field ⟨"Tree", "Node", 0, .data⟩ (.var 0))], .. }, { callee := "size", arguments := [some (.field ⟨"Tree", "Node", 1, .data⟩ (.var 0))], .. }], .. } => true
  | _ => false
-- `sizeAll`: `size` は前の成分なので義務を作らず、`sizeAll(rest)` の義務だけ。残りは `listSlice ts 1 (len - 0)`。
#guard match (table trees treeGuides treeChoice).lookup "sizeAll" with
  | some { clauses := [⟨.eq (.measure .listLength (.var 0)) (.integer 0), .integer 0⟩, _], measure := .listLength 0, obligations := [{ callee := "sizeAll", arguments := [some (.app (.builtin .listSlice) _ [some (.var 0), some (.integer 1), _])], .. }], .. } => true
  | _ => false
#guard match (table trees treeGuides treeChoice).lookup "total" with
  | some { clauses := [_, ⟨_, .add (.app (.builtin .listAt) _ [some (.var 0), some (.integer 0)]) _⟩], obligations := [{ callee := "total", .. }], .. } => true
  | _ => false
-- `size` の成分は `sizeAll` より前。
#guard match (table trees treeGuides treeChoice).lookup "size", (table trees treeGuides treeChoice).lookup "sizeAll" with
  | some r1, some r2 => r1.component < r2.component
  | _, _ => false
#guard LogicDefs.reflectWellFormedOk (table trees treeGuides treeChoice)
-- 照合する値の型を案内から読めなければ（案内が無ければ）写さない。
#guard ((table trees noGuide treeChoice).lookup "size").isNone

/-! ## 多分木の相互再帰: `size`・`sizeAll`

`Rose` の構成子 `Node(value: Integer, children: List[Rose])` の `size` と `sizeAll` は互いを呼ぶので一つの成分になる。
data の構造の再帰を含む成分では、リストの関数 `sizeAll` の既定の measure も `dataSize` にする（両方に `.dataArg 0`）。
義務 `dataSize(cs) < dataSize(t)`・`dataSize(first) < dataSize(ts)`・`dataSize(rest) < dataSize(ts)` の値の例は
`MathReadingScopeHolds.lean` の `RoseSizeExample` にある。 -/

private def roseTy : Ty := .data "Rose" []
private def roseFormation : CheckFormation.Input := { atoms := [], ctors := fun d => if d = "Rose" then ["Node"] else [] }
private def roseUniv : ReflectUniverse := { dataNames := ["Rose"], ctors := roseFormation.ctors }
private def roseTable (p : Program) (guides : FunName → Option Guide) (choice : FunName → Option DefaultMeasureChoice) :
    LogicDefs :=
  p.reflectDefsWith roseFormation guides roseUniv (.ofProgramWithWidening p) choice

/-- `size(t: Rose)` の `return match t with case Node(value, cs) => 1 + sizeAll(ts: cs) end match`（`cs` が番号 0）。 -/
private def roseSize : Def := decl "t" roseTy int (ret int (.matchE int (.local 0)
  (arm1 (.con none "Node" [.var, .var]) (.last (.binary .add int (lit 1) (call "sizeAll" "ts" (.local 0)))) .nil)))
/-- `sizeAll(ts: List[Rose])` の `return match ts with case [] => 0 case [first, ..rest] => size(t: first) +
sizeAll(ts: rest) end match`。 -/
private def roseSizeAll : Def := decl "ts" (.list roseTy) int (ret int (.matchE int (.local 0)
  (arm1 (.list [] none []) (.last (lit 0))
    (arm1 (.list [.var] (some .bind) [])
      (.last (.binary .add int (call "size" "t" (.local 1)) (call "sizeAll" "ts" (.local 0)))) .nil))))

private def roses : Program where
  defs := fun f => if f = "size" then some roseSize else if f = "sizeAll" then some roseSizeAll else none
  cons := fun c => if c = "Node" then some ⟨"Rose", 0, [int, .list roseTy]⟩ else none
  dataConstructors := fun d => if d = "Rose" then ["Node"] else []
  reflectNames := ["size", "sizeAll"]

private def roseGuides : FunName → Option Guide := fun f =>
  if f = "size" then some (matchGuide roseTy) else if f = "sizeAll" then some (matchGuide (.list roseTy)) else none
private def roseChoice : FunName → Option DefaultMeasureChoice := fun f =>
  if f = "size" || f = "sizeAll" then some (.dataArg 0) else none

-- 二つは同じ成分で、measure はどちらも `dataSize` の引数 0。`size` の義務は欄 `children` の `sizeAll` の呼出し、
-- `sizeAll` の義務は `size(first)` と `sizeAll(rest)` の二つ。
#guard match (roseTable roses roseGuides roseChoice).lookup "size", (roseTable roses roseGuides roseChoice).lookup "sizeAll" with
  | some { component := c1, measure := .dataSize 0, obligations := [{ callee := "sizeAll", arguments := [some (.field ⟨"Rose", "Node", 1, .list⟩ (.var 0))], .. }], .. },
    some { component := c2, measure := .dataSize 0, obligations := [{ callee := "size", .. }, { callee := "sizeAll", arguments := [some (.app (.builtin .listSlice) _ [some (.var 0), some (.integer 1), _])], .. }], .. } => c1 == c2
  | _, _ => false
#guard (roseTable roses roseGuides roseChoice).length == 2
#guard LogicDefs.reflectWellFormedOk (roseTable roses roseGuides roseChoice)
-- 整数の引数に `.dataArg` は選べない（`ReflectDeclarations.lean` の `down` と同じ）。リストの引数の `.listArg` も
-- 前と同じく選べる。
#guard match (roseTable roses roseGuides (fun f => if f = "size" then some (.dataArg 0) else if f = "sizeAll" then
    some (.listArg 0) else none)).lookup "sizeAll" with
  | some { measure := .listLength 0, .. } => true
  | _ => false

/-! ## 多相の呼出しの義務の型引数 -/

/-- `walk<A>(x: A, n: Integer)` の `return if n <= 0 then 0 else walk<A>(x: x, n: n - 1) end if`。 -/
private def walk : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "n"], params := [.tvar 0, int], ret := int,
    eff := noEff, reflect := some {},
    body := ret int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "walk" [.tvar 0] []) [some "x", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil))))) }
private def walkProg : Program where
  defs := fun f => if f = "walk" then some walk else none
  cons := fun _ => none
  reflectNames := ["walk"]

#guard match table walkProg noGuide (fun _ => some (.integerArg 1)) with
  | [("walk", { obligations := [{ callee := "walk", typeArgs := [.tvar 0], .. }], .. })] => true
  | _ => false

/-! ## 実入口: 写せない本体の拒否

型付けと必須の判定と宣言の検査（網羅を含む）に通り、本体を定義の表へ写せない `@reflect` の関数を、入口は `@reflect`
の拒否で断る（`CheckAccept.checkProgramAccepted_table_rejected` の具体の例）。写せない形は、型変数の型の欄を束縛する
`unbox<A>(b: Box[A]) -> A` の `case Box(x) => x` である（論理の欄の参照の結果の sort は固定の sort しか持てない）。
変数を束縛する選択肢を複数持つ腕 `case Pair(x, true) | Pair(x, false) => x` は、選択肢ごとに写して受ける。 -/

private def pairTy : Ty := .data "Pair" []

private def entryBuiltins : Builtins where
  sig := fun _ => none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => False
  refGet := "get"
  refSet := "set"

private def pairCons : ConName → Option ConDecl := fun c => if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩ else none
private def pairCtors : DataName → List ConName := fun d => if d = "Pair" then ["Pair"] else []

private def entryInput : Check.Input where
  D := { funs := fun _ => none, cons := pairCons, dataConstructors := pairCtors }
  builtinSource := .custom entryBuiltins
  opPrim := fun _ _ => none
  formation := { atoms := [], ctors := pairCtors }
  admitsDec := fun _ _ _ => true
  proofSteps := 10
  defs := ["f"]
  dataNames := ["Pair"]

private def accept : CheckAccept.AcceptInput where
  ok := "Ok"
  rules := fun _ => none
  limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩
  methodKey := fun i m => i ++ "." ++ m

private def entryProgram (body : Block) : Program where
  defs := fun f => if f = "f" then some { decl "p" pairTy int body with eff := Eff.empty } else none
  cons := pairCons
  dataConstructors := pairCtors
  reflectNames := ["f"]

/-- `return match p with case Pair(x, true) | Pair(x, false) => x end match`（選択肢ごとに写す）。 -/
private def orBindBody : Block := ret int (.matchE int (.local 0)
  (.cons [⟨.con none "Pair" [.var, .boolean true], [0]⟩, ⟨.con none "Pair" [.var, .boolean false], [0]⟩] none
    (.last (.local 0)) .nil))
/-- `return match p with case Pair(x, _) => x end match`（写せる）。 -/
private def oneBindBody : Block := ret int (.matchE int (.local 0)
  (.cons [⟨.con none "Pair" [.var, .wild], [0]⟩] none (.last (.local 0)) .nil))

-- 変数を束縛する二つの選択肢: 二つ目の選択肢の節は一つ目の照合の否定を持つ。
#guard (CheckAccept.checkProgramAccepted entryInput accept (entryProgram orBindBody)).toBool
#guard match ((entryProgram orBindBody).reflectDefs entryInput).lookup "f" with
  | some { clauses := [
      ⟨.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean true)),
        .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩,
      ⟨.and (.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean false)))
          (.not (.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean true)))),
        .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩], .. } => true
  | _ => false

/-- `Box<A>` の欄 `value: A`。 -/
private def boxCons : ConName → Option ConDecl := fun c =>
  if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩ else if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩ else none
private def boxCtors : DataName → List ConName := fun d =>
  if d = "Pair" then ["Pair"] else if d = "Box" then ["Box"] else []
private def boxInfo : DataName → Option DataVarianceDecl := fun d =>
  if d = "Box" then some ⟨1, [.covariant], [], []⟩ else if d = "Pair" then some ⟨0, [], [], []⟩ else none
private def boxDecls : Declarations where
  funs := fun _ => none
  cons := boxCons
  dataConstructors := boxCtors
  dataInfo := boxInfo
private def boxInput : Check.Input :=
  { entryInput with D := boxDecls, formation := { atoms := [], ctors := boxCtors }, dataNames := ["Pair", "Box"], ctorNames := ["Pair", "Box"] }
/-- `unbox<A>(b: Box[A]) -> A` の `return match b with case Box(x) => x end match`。 -/
private def unbox : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["b"], params := [.data "Box" [.tvar 0]], ret := .tvar 0,
    eff := Eff.empty, reflect := some {},
    body := ret (.tvar 0) (.matchE (.tvar 0) (.local 0) (.cons [⟨.con none "Box" [.var], [0]⟩] none (.last (.local 0)) .nil)) }
private def unboxProgram : Program where
  defs := fun f => if f = "f" then some unbox else none
  cons := boxCons
  dataConstructors := boxCtors
  dataInfo := boxInfo
  reflectNames := ["f"]

-- 型付けと宣言の検査に通り、表の検査で断る。
#guard (CheckTables.checkProgram boxInput unboxProgram).toBool
#guard unboxProgram.reflectEntryOk boxInput
#guard !unboxProgram.reflectTableOk boxInput
#guard match CheckAccept.checkProgramAccepted boxInput accept unboxProgram with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false
-- 選択肢が一つの腕は入口に通り、表の行の節は欄の参照一つ。
#guard (CheckAccept.checkProgramAccepted entryInput accept (entryProgram oneBindBody)).toBool
#guard match ((entryProgram oneBindBody).reflectDefs entryInput).lookup "f" with
  | some { clauses := [⟨.constructorIs (.var 0) "Pair", .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩], measure := .metric (.integer 0), obligations := [], .. } => true
  | _ => false

/-! ## 照合する値の局所（腕の前に照合する値を積む） -/

private def decl2 (a b : String) (pa pb r : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := [a, b], params := [pa, pb], ret := r, eff := noEff, reflect := some {},
    body := body }
private def progOf (ds : List (FunName × Def)) (cons : ConName → Option ConDecl := fun _ => none)
    (accessors : FunName → Option (ConName × Nat) := fun _ => none) : Program where
  defs := fun f => ds.lookup f
  cons := cons
  accessors := accessors
  reflectNames := ds.map Prod.fst
private def wildArm (body : Block) : Arms := .cons [⟨.wild, []⟩] none body .nil

/-- `pick(x: Integer, y: Integer)` の `return match x with case _ => y end match`（腕の中で `y` は番号 1）。 -/
private def pick (armBody : Expr) : Def := decl2 "x" "y" int int int (ret int (.matchE int (.local 1) (wildArm (.last armBody))))
#guard match bodyOut (progOf [("pick", pick (.local 1))]) "pick" (matchGuide int) with
  | some { cases := [(.truth, .var 0, _)], obligations := [] } => true
  | _ => false
-- 腕から外側の `x`（腕の中で番号 2）を返す形。
#guard match bodyOut (progOf [("pick", pick (.local 2))]) "pick" (matchGuide int) with
  | some { cases := [(.truth, .var 1, _)], obligations := [] } => true
  | _ => false
-- 腕の中の番号 0 は照合する値（`x`）。
#guard match bodyOut (progOf [("pick", pick (.local 0))]) "pick" (matchGuide int) with
  | some { cases := [(.truth, .var 1, _)], obligations := [] } => true
  | _ => false

/-- `loop(x: Integer, n: Integer)` の `return match x with case _ => loop(x: 0, n: n) end match`。 -/
private def loopDef : Def := decl2 "x" "n" int int int (ret int (.matchE int (.local 1) (wildArm (.last
  (.call (.funName "loop" [] []) [some "x", some "n"] [0, 1] (.cons (lit 0) (.cons (.local 1) .nil)))))))
#guard match bodyOut (progOf [("loop", loopDef)]) "loop" (matchGuide int) with
  | some { obligations := [{ callee := "loop", arguments := [some (.integer 0), some (.var 0)], .. }], .. } => true
  | _ => false

/-- `addY(p: PI, y: Integer)` の `return match p with case PI(a, _) => a + y end match`（腕の中で `a` は 0、`y` は 2）。 -/
private def piCons : ConName → Option ConDecl := fun c =>
  if c = "PI" then some ⟨"PI", 0, [int, int]⟩ else if c = "T3" then some ⟨"T3", 0, [int, int, int]⟩ else none
private def piTy : Ty := .data "PI" []
private def addY : Def := decl2 "p" "y" piTy int int (ret int (.matchE int (.local 1)
  (.cons [⟨.con none "PI" [.var, .wild], [0]⟩] none (.last (.binary .add int (.local 0) (.local 2))) .nil)))
#guard match bodyOut (progOf [("addY", addY)] piCons) "addY" (matchGuide piTy) with
  | some { cases := [(.constructorIs (.var 1) "PI", .add (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.var 0), _)], .. } => true
  | _ => false

/-! ## 変数を束縛する複数の選択肢 -/

/-- `case PI(0, x) | PI(x, 1) if x = 0 => 10 case _ => 20`（`PI(0, 1)` は一つ目の選択肢で照合し guard が偽なので 20）。 -/
private def guardedAlts : Def := decl "p" piTy int (ret int (.matchE int (.local 0)
  (.cons [⟨.con none "PI" [.integer ⟨0, by decide⟩, .var], [0]⟩, ⟨.con none "PI" [.var, .integer ⟨1, by decide⟩], [0]⟩]
    (some (.binary .eq int (.local 0) (lit 0))) (.last (lit 10)) (wildArm (.last (lit 20))))))
#guard match bodyOut (progOf [("g", guardedAlts)] piCons) "g" (matchGuide piTy) with
  | some { cases := [
      (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
          (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0)), .integer 10, _),
      (.and (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 1)))
            (.not (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))))
          (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)), .integer 10, _),
      (.not (.or
        (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
          (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0)))
        (.and (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 1)))
            (.not (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))))
          (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))), .integer 20, _)], .. } => true
  | _ => false

/-- 変数の出る順が選択肢で違う腕: `case T3(0, a, b) | T3(1, b, a) => a - b`（二つ目の選択肢の `slots` は `[1, 0]`）。 -/
private def swapAlts : Def := decl "t" (.data "T3" []) int (ret int (.matchE int (.local 0)
  (.cons [⟨.con none "T3" [.integer ⟨0, by decide⟩, .var, .var], [0, 1]⟩, ⟨.con none "T3" [.integer ⟨1, by decide⟩, .var, .var], [1, 0]⟩]
    none (.last (.binary .sub int (.local 1) (.local 0))) .nil)))
#guard match bodyOut (progOf [("s", swapAlts)] piCons) "s" (matchGuide (.data "T3" [])) with
  | some { cases := [
      (_, .add (.field ⟨"T3", "T3", 1, .integer⟩ (.var 0)) (.neg (.field ⟨"T3", "T3", 2, .integer⟩ (.var 0))), _),
      (_, .add (.field ⟨"T3", "T3", 2, .integer⟩ (.var 0)) (.neg (.field ⟨"T3", "T3", 1, .integer⟩ (.var 0))), _)], .. } => true
  | _ => false

/-! ## 多相のリストのパターン -/

private def listA : Ty := .list (.tvar 0)
/-- `empty<A>(xs: List[A]) -> Boolean` の `return match xs with case [] => true case _ => false end match`。 -/
private def emptyA : Def :=
  { decl "xs" listA bool (ret bool (.matchE bool (.local 0)
      (.cons [⟨.list [] none [], []⟩] none (.last (.literal (.boolean true))) (wildArm (.last (.literal (.boolean false))))))) with
    tparams := [TypeCtx.valueParam] }
#guard match bodyOut (progOf [("empty", emptyA)]) "empty" (matchGuide listA) with
  | some { cases := [(.eq (.measure .listLength (.var 0)) (.integer 0), .boolean true, _),
      (.not (.eq (.measure .listLength (.var 0)) (.integer 0)), .boolean false, _)], .. } => true
  | _ => false
/-- `count<A>(xs: List[A])` の `return match xs with case [] => 0 case [_, ..rest] => 1 + List.length<A>(rest) end match`。 -/
private def countA : Def :=
  { decl "xs" listA int (ret int (.matchE int (.local 0)
      (.cons [⟨.list [] none [], []⟩] none (.last (lit 0))
        (.cons [⟨.list [.wild] (some .bind) [], [0]⟩] none
          (.last (.binary .add int (lit 1) (.call (.primName "List.length" [.tvar 0] [] []) [some "xs"] [0] (one (.local 0)))))
          .nil)))) with
    tparams := [TypeCtx.valueParam] }
#guard match bodyOut (progOf [("count", countA)]) "count" (matchGuide listA) with
  | some { cases := [_, (_, .add (.integer 1) (.measure .listLength (.app (.builtin .listSlice) _ [some (.var 0), some (.integer 1), _])), _)], .. } => true
  | _ => false
-- 要素を束縛する形（要素の型が型変数）は写さない。
private def headA : Def :=
  { decl "xs" listA (.tvar 0) (ret (.tvar 0) (.matchE (.tvar 0) (.local 0)
      (.cons [⟨.list [.var] (some .skip) [], [0]⟩] none (.last (.local 0)) .nil))) with tparams := [TypeCtx.valueParam] }
#guard (bodyOut (progOf [("head", headA)]) "head" (matchGuide listA)).isNone

/-! ## 要素が data のリストのパターン -/

private def boxConsL : ConName → Option ConDecl := fun c => if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩ else none
private def boxList : Ty := .list (.data "Box" [int])
/-- `hb(xs: List[Box[Integer]])` の `return match xs with case [Box(x), .._] => x case _ => 0 end match`。 -/
private def hbDef : Def := decl "xs" boxList int (ret int (.matchE int (.local 0)
  (.cons [⟨.list [.con none "Box" [.var]] (some .skip) [], [0]⟩] none (.last (.local 0)) (wildArm (.last (lit 0))))))
/-- 受け手の項: 要素の項の署名に data の名前と消した型引数を持つ。 -/
private def boxAt0 : Term := listAtTerm .data (.var 0) (.integer 0) (some ("Box", .ofList [.sort .integer]))
#guard match bodyOut (progOf [("hb", hbDef)] boxConsL) "hb" (matchGuide boxList) with
  | some { cases := [(.and (.le (.integer 1) (.measure .listLength (.var 0)))
        (.constructorIs (.app (.builtin .listAt) sig [some (.var 0), some (.integer 0)]) "Box"),
      .field ⟨"Box", "Box", 0, .integer⟩ (.app (.builtin .listAt) sig' [some (.var 0), some (.integer 0)]), _),
      (_, .integer 0, _)], obligations := [] } =>
    sig == listAtSig .data (some ("Box", .ofList [.sort .integer])) && sig' == sig
  | _ => false
/-- 受け手の項は、署名の data の情報で `Term.HasData` を満たす。 -/
example (P : Refinement.Program) (Γ : Ctx) : Term.HasData P Γ boxAt0 "Box" [int] :=
  .app rfl ⟨by first | exact rfl | decide | simp [ErasedTy.Fits, Ty.HasSort, Ty.sort?, int], trivial⟩

/-! ## 文字列の三つの組込み -/

private def str : Ty := .base .string
private def chr (c : Char) : Expr := .literal (.character c)
private def charsIn (lo hi : Expr) : Expr :=
  .call (.primName "String.charactersIn" [] [] []) [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (.cons (.local 0) (.cons lo (one hi)))
private def matchesOf (pat : Expr) : Expr :=
  .call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1] (.cons (.local 0) (one pat))
private def strFun (e : Expr) : Def := decl "t" str bool (ret bool e)
private def strBody (e : Expr) : Option ReflectOut := bodyOut (progOf [("d", strFun e)]) "d"

-- `digits(t: String)` の `return String.charactersIn(text: t, minimum: '0', maximum: '9')`。
#guard match strBody (charsIn (chr '0') (.paren (chr '9'))) with
  | some { cases := [(.charactersIn (.var 0) '0' '9', .boolean true, _), (.not (.charactersIn (.var 0) '0' '9'), .boolean false, _)], .. } => true
  | _ => false
-- `String.matches(text: t, pattern: "[0-9]+")`。
#guard match strBody (matchesOf (.literal (.string "[0-9]+"))) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")]) (.boolean true),
      .boolean true, _), _], .. } => true
  | _ => false
-- `String.isPattern(text: t)`。
#guard match strBody (.call (.primName "String.isPattern" [] [] []) [some "text"] [0] (one (.local 0))) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexPattern) _ [some (.var 0)]) (.boolean true), .boolean true, _), _],
      .. } => true
  | _ => false
-- 断片の判定: 端が局所の `charactersIn` と、パターンが局所か `if` の `matches` を断る。
private def strOk (e : Expr) : Bool := (ret bool e).reflectOk (.ofProgram (progOf [("d", strFun e)])) true
#guard strOk (charsIn (chr '0') (chr '9'))
#guard !strOk (charsIn (.local 0) (chr '9'))
#guard strOk (matchesOf (.literal (.string "[0-9]+")))
#guard !strOk (matchesOf (.local 0))
#guard !strOk (matchesOf (.ite (.literal (.boolean true)) (.last (.literal (.string "a"))) (.last (.literal (.string "b")))))
-- パターンが定数の式（文字列の連結）の `String.matches(text: t, pattern: "[0-9]" + "+")`: 断片の判定はパターンの位置で
-- 子の判定をせず定数であることだけを求め、写しは定数の値 `"[0-9]+"` を文字列の項にする。
private def digitsPlus : Expr :=
  .binary .add str (.literal (.string "[0-9]")) (.literal (.string "+"))
#guard strOk (matchesOf digitsPlus)
#guard match strBody (matchesOf digitsPlus) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")]) (.boolean true),
      .boolean true, _), (.not (.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")])
      (.boolean true)), .boolean false, _)], obligations := [] } => true
  | _ => false
-- パイプの形 `t |> String.matches(pattern: "[0-9]" + "+")` も同じ。
#guard strOk (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one digitsPlus)))
#guard match strBody (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one digitsPlus))) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")]) (.boolean true),
      .boolean true, _), _], .. } => true
  | _ => false
-- パターンでない引数（`text`）の位置の文字列の連結は、今までどおり断る。
#guard !strOk (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1]
  (.cons digitsPlus (one (.literal (.string "a")))))
#guard (strBody (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1]
  (.cons digitsPlus (one (.literal (.string "a")))))).isNone
-- パターンが文字列の補間 `"a#{"b"}"`（変換関数の無い文字列の段）の定数の式: 断片の判定が受け、写しは `"ab"`。
private def interpPat : Expr := .interpolation [.text "a", .stringExpr] (one (.literal (.string "b"))) .nil
#guard PatternValues.constantString? interpPat == some "ab"
#guard interpPat.reflectPatternConstant? == some "ab"
#guard strOk (matchesOf interpPat)
#guard match strBody (matchesOf interpPat) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "ab")]) (.boolean true),
      .boolean true, _), (.not (.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "ab")])
      (.boolean true)), .boolean false, _)], obligations := [] } => true
  | _ => false
#guard strOk (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one interpPat)))
#guard match strBody (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one interpPat))) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "ab")]) (.boolean true),
      .boolean true, _), _], obligations := [] } => true
  | _ => false
-- 変換する段の補間 `"#{4}"`: 標準の変換関数 `Integer.toString` なら定数 `"4"`。型付けは変換関数の署名だけを確かめ、
-- 定数の評価は変換関数を読まないので、標準でない変換関数（整数を受けて文字列を返す利用者の関数 `different`、型の違う
-- 標準の変換関数）の補間はパターンの定数にせず、断片の判定も写しも断る。
private def interpInt (conv : Expr) : Expr := .interpolation [.converted int] (one (lit 4)) (one conv)
private def stdConv : Expr := .primName "Integer.toString" [] [] []
private def userConv : Expr := .funName "different" [] []
#guard (interpInt stdConv).reflectPatternConstant? == some "4"
#guard strOk (matchesOf (interpInt stdConv))
#guard match strBody (matchesOf (interpInt stdConv)) with
  | some { cases := [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "4")]) (.boolean true),
      .boolean true, _), _], obligations := [] } => true
  | _ => false
#guard PatternValues.constantString? (interpInt userConv) == some "4"
#guard (interpInt userConv).reflectPatternConstant?.isNone
#guard (interpInt (.primName "Float.toString" [] [] [])).reflectPatternConstant?.isNone
#guard !strOk (matchesOf (interpInt userConv))
#guard (strBody (matchesOf (interpInt userConv))).isNone
#guard !strOk (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one (interpInt userConv))))
#guard (strBody (.pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1]
  (one (interpInt userConv))))).isNone
-- 連結の中の補間も同じ判定を辿る。
#guard (Expr.binary .add str (.literal (.string "x")) (interpInt userConv)).reflectPatternConstant?.isNone
#guard (Expr.binary .add str (.literal (.string "x")) (interpInt stdConv)).reflectPatternConstant? == some "x4"
-- 段の型と段の値の型が食い違う補間（`.converted Integer` の段に Boolean のリテラル、変換関数は標準の `Integer.toString`）:
-- 定数の評価は値の種類で表示を決めて `"true"` を作るが、パターンの定数にせず、断片の判定も写しも断る。段の型と値の型が
-- 合う `.converted Boolean` の段は受ける。
private def interpBoolAsInt : Expr := .interpolation [.converted int] (one (.literal (.boolean true))) (one stdConv)
#guard PatternValues.constantString? interpBoolAsInt == some "true"
#guard interpBoolAsInt.reflectPatternConstant?.isNone
#guard !strOk (matchesOf interpBoolAsInt)
#guard (strBody (matchesOf interpBoolAsInt)).isNone
#guard (Expr.interpolation [.converted bool] (one (.literal (.boolean true)))
  (one (.primName "%Boolean.toString" [] [] []))).reflectPatternConstant? == some "true"
-- 変換する段の値の表示（処理系の文字列への変換の規則と同じ）: 幅の端の整数、Boolean、制御文字・バックスラッシュ・
-- 非 ASCII の文字（引用符もエスケープも加えない）、末尾の零を残す Decimal、Float の負の零と通常の十進表記・指数表記の
-- 境目、Float32 の最小の正の非正規化数と最小の正の正規化数。浮動小数はビット列で与える。
private def interpOf (t : BaseTy) (conv : PrimName) (e : Expr) : Expr :=
  .interpolation [.converted (.base t)] (one e) (one (.primName conv [] [] []))
private def float64Of (bits : UInt64) : Expr := .literal (.float (Float.ofBits bits))
#guard (interpOf .integer8 "Integer8.toString" (.negInteger8 128)).reflectPatternConstant? == some "-128"
#guard (interpOf .unsignedInteger64 "UnsignedInteger64.toString"
  (.literal (.unsignedInteger64 18446744073709551615))).reflectPatternConstant? == some "18446744073709551615"
#guard (interpOf .boolean "%Boolean.toString" (.literal (.boolean false))).reflectPatternConstant? == some "false"
#guard (interpOf .character "Character.toString" (chr '\n')).reflectPatternConstant? == some "\n"
#guard (interpOf .character "Character.toString" (chr '\\')).reflectPatternConstant? == some "\\"
#guard (interpOf .character "Character.toString" (chr 'é')).reflectPatternConstant? == some "é"
#guard (interpOf .decimal "Decimal.toString" (.literal (.decimal 100 2))).reflectPatternConstant? == some "1.00"
#guard (interpOf .float "Float.toString" (.negFloat 0.0)).reflectPatternConstant? == some "-0.0"
#guard (interpOf .float "Float.toString" (float64Of 0x3EE4F8B588E368F1)).reflectPatternConstant? == some "0.00001"
#guard (interpOf .float "Float.toString" (float64Of 0x3EB0C6F7A0B5ED8D)).reflectPatternConstant? == some "1.0e-6"
#guard (interpOf .float "Float.toString" (float64Of 0x4415AF1D78B58C40)).reflectPatternConstant? ==
  some "100000000000000000000.0"
#guard (interpOf .float "Float.toString" (float64Of 0x444B1AE4D6E2EF50)).reflectPatternConstant? == some "1.0e+21"
#guard (interpOf .float32 "Float32.toString" (.literal (.float32 0x00000001))).reflectPatternConstant? == some "1.0e-45"
#guard (interpOf .float32 "Float32.toString" (.literal (.float32 0x00800000))).reflectPatternConstant? ==
  some "1.1754944e-38"
-- 表示の境界の値: Decimal の末尾の零と負号（`-0.0100` は符号反転前の係数 100 と位取り 4）と、係数 0 の位取りを保つ
-- `0.00`。Float の `1e-5`（`0x3EE4F8B588E368F1`）と `1e21`（`0x444B1AE4D6E2EF50`）の直前・直後のビット列: 零でない
-- 有限値は、最短の十進表記の指数が -5 未満または 21 以上なら指数の形、それ以外なら小数の形になる（ちょうど `1e21` は
-- 指数が 21 なので指数の形）。Float32 の負の零（符号反転前のビット列 0）。
#guard (interpOf .decimal "Decimal.toString" (.literal (.decimal 1 2))).reflectPatternConstant? == some "0.01"
#guard (interpOf .decimal "Decimal.toString" (.negDecimal 100 4)).reflectPatternConstant? == some "-0.0100"
#guard (interpOf .decimal "Decimal.toString" (.literal (.decimal 0 2))).reflectPatternConstant? == some "0.00"
-- Decimal の負の零 `-0.00m`（符号反転前の係数 0 と位取り 2）は、負号を付けず `0.00` と表示する（係数は整数なので零の
-- 符号は残らない。Float・Float32 の負の零とは違う）。
#guard (interpOf .decimal "Decimal.toString" (.negDecimal 0 2)).reflectPatternConstant? == some "0.00"
#guard (interpOf .float "Float.toString" (float64Of 0x3EE4F8B588E368F0)).reflectPatternConstant? ==
  some "9.999999999999999e-6"
#guard (interpOf .float "Float.toString" (float64Of 0x3EE4F8B588E368F2)).reflectPatternConstant? ==
  some "0.000010000000000000003"
#guard (interpOf .float "Float.toString" (float64Of 0x444B1AE4D6E2EF4F)).reflectPatternConstant? ==
  some "999999999999999900000.0"
#guard (interpOf .float "Float.toString" (float64Of 0x444B1AE4D6E2EF51)).reflectPatternConstant? ==
  some "1.0000000000000001e+21"
#guard (interpOf .float32 "Float32.toString" (.negFloat32 0x00000000)).reflectPatternConstant? == some "-0.0"
-- 段の型と値の種類の境界。変換する段の型は篩の層を全て外して読む: 二重の篩を付けた Integer の段は Integer の値を受け、
-- Integer8 の値を断る。変換関数の無い文字列の段（`stringExpr`）と、書式付きの String の段は、文字列の値だけを受ける
-- （Boolean の値は断る）。書式付きの段の型が篩を付けた String なら、今の定数の評価は断る。
private def twiceInt : Ty := .refined (.refined int nonNegative) nonNegative
private def fmtConv : Expr := .primName "%Format.String" [] [] []
private def strLit (s : String) : Expr := .literal (.string s)
#guard (Expr.interpolation [.converted twiceInt] (one (lit 4)) (one stdConv)).reflectPatternConstant? == some "4"
#guard (Expr.interpolation [.converted twiceInt] (one (.negInteger8 128)) (one stdConv)).reflectPatternConstant?.isNone
#guard (Expr.interpolation [.stringExpr] (one (.literal (.boolean true))) .nil).reflectPatternConstant?.isNone
#guard (Expr.interpolation [.stringExpr] (one (strLit "s")) .nil).reflectPatternConstant? == some "s"
#guard (Expr.interpolation [.formatted str {}] (one (.literal (.boolean true))) (one fmtConv)).reflectPatternConstant?.isNone
#guard (Expr.interpolation [.formatted str {}] (one (strLit "f")) (one fmtConv)).reflectPatternConstant? == some "f"
#guard (Expr.interpolation [.formatted (.refined str (.eq (.var 0) (.var 0))) {}] (one (strLit "f"))
  (one fmtConv)).reflectPatternConstant?.isNone
-- 四種の段を混ぜた補間 `"x#{"s"}#{4}#{"f":}y"`: 値の列は値を持つ三つの段で進み、変換関数の列は変換する段と書式付きの
-- 段の二つで進む。変換関数の順を入れ替えた形と、値の順を入れ替えた形は断る。
private def mixedParts : List InterpPart := [.text "x", .stringExpr, .converted int, .formatted str {}, .text "y"]
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (.cons (lit 4) (one (strLit "f"))))
  (.cons stdConv (one fmtConv))).reflectPatternConstant? == some "xs4fy"
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (.cons (lit 4) (one (strLit "f"))))
  (.cons fmtConv (one stdConv))).reflectPatternConstant?.isNone
#guard (Expr.interpolation mixedParts (.cons (lit 4) (.cons (strLit "s") (one (strLit "f"))))
  (.cons stdConv (one fmtConv))).reflectPatternConstant?.isNone
-- 列の長さの境界: 値が一つ足りない・一つ余る形と、変換関数が一つ足りない・一つ余る形は断る。
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (one (lit 4)))
  (.cons stdConv (one fmtConv))).reflectPatternConstant?.isNone
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (.cons (lit 4) (.cons (strLit "f") (one (strLit "g")))))
  (.cons stdConv (one fmtConv))).reflectPatternConstant?.isNone
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (.cons (lit 4) (one (strLit "f"))))
  (one stdConv)).reflectPatternConstant?.isNone
#guard (Expr.interpolation mixedParts (.cons (strLit "s") (.cons (lit 4) (one (strLit "f"))))
  (.cons stdConv (.cons fmtConv (one fmtConv)))).reflectPatternConstant?.isNone

/-! ## 観測の無い型の値

data `Holder` の構成子 `Hold(g: (function(x: Integer) -> Integer), n: Integer)` の欄 `g` は観測を持たない。観測を持たない欄の
値（パターンの欄・record の更新で書かない欄）は欄の射影 `fieldProj` の項で、構成子の欄の列は位置と長さを保つ。 -/

private def fnTy : Ty := .fn ["x"] [int] int noEff
private def holderTy : Ty := .data "Holder" []
private def holdCons : ConName → Option ConDecl := fun c => if c = "Hold" then some ⟨"Holder", 0, [fnTy, int]⟩ else none
private def holdProg (ds : List (FunName × Def)) : Program :=
  { progOf ds holdCons with dataConstructors := fun d => if d = "Holder" then ["Hold"] else [] }
private def holdArm (body : Block) : Arms := .cons [⟨.con none "Hold" [.var, .var], [0, 1]⟩] none body .nil
/-- `copy(h: Holder) -> Holder` の `return match h with case Hold(g, n) => Hold(g, n) end match`（腕の中で `n` は番号 0、
`g` は番号 1）。 -/
private def copyDef : Def := decl "h" holderTy holderTy (ret holderTy (.matchE holderTy (.local 0)
  (holdArm (.last (.conCall "Hold" [] (.cons (.local 1) (one (.local 0))))))))
#guard match bodyOut (holdProg [("copy", copyDef)]) "copy" (matchGuide holderTy) with
  | some { cases := [(.constructorIs (.var 0) "Hold", .dataValue "Hold" [some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 0)]), some (.field ⟨"Holder", "Hold", 1, .integer⟩ (.var 0))],
      _)], obligations := [] } => true
  | _ => false
/-- `reset(h: Holder) -> Holder` の `return { h with n = 0 }`。書かない欄 `g` は元の値の欄の射影の項で、位置を保つ。 -/
private def resetH : Def := decl "h" holderTy holderTy (ret holderTy (.recordUpdate "Hold" [] 2 [1] (.local 0) (one (lit 0))))
#guard match bodyOut (holdProg [("reset", resetH)]) "reset" with
  | some { cases := [(.truth, .dataValue "Hold" [some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 0)]), some (.integer 0)], _)], obligations := [] } => true
  | _ => false
#guard match bodyOut (holdProg [("reset", resetH)]) "reset" with
  | some { cases := [(_, .dataValue "Hold" [some (.integer 0)], _)], .. } => false
  | _ => true
-- 書いた値の位置の検査は、観測の無い値を含む全体の列で行う（位置の数と値の数が違えば断る）。
#guard (bodyOut (holdProg [("reset", { resetH with body := ret holderTy (.recordUpdate "Hold" [] 2 [1] (.local 0)
  (.cons (lit 0) (one (lit 1)))) })]) "reset").isNone
-- 観測の無い欄に観測の無い値を渡す更新 `{ h with g = k }`（`k` は腕で束縛した観測の無い値で、欄の射影の項）。
private def swapG : Def := decl "h" holderTy holderTy (ret holderTy (.matchE holderTy (.local 0)
  (holdArm (.last (.recordUpdate "Hold" [] 2 [0] (.local 2) (one (.local 1)))))))
#guard match bodyOut (holdProg [("swap", swapG)]) "swap" (matchGuide holderTy) with
  | some { cases := [(_, .dataValue "Hold" [some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 0)]), some (.field ⟨"Holder", "Hold", 1, .integer⟩ (.var 0))], _)], .. } => true
  | _ => false
/-- `cnt(h: Holder, n: Integer) -> Integer` の
`return match h with case Hold(g, m) => bind k = if cnt(h: h, n: n - 1) <= 0 then g else g; m end match`。束縛する式 `k` は
観測を持たないが、その中の分岐と停止の義務を集める（`n` は番号 0、`h` は番号 1 の引数）。 -/
private def cntCall : Expr :=
  .call (.funName "cnt" [] []) [some "h", some "n"] [0, 1] (.cons (.local 4) (one (.binary .sub int (.local 3) (lit 1))))
private def cntDef : Def :=
  { tparams := [], neffs := 0, names := ["h", "n"], params := [holderTy, int], ret := int, eff := noEff, reflect := some {},
    body := ret int (.matchE int (.local 1) (holdArm
      (.bind .bind fnTy (.ite (.binary .le int cntCall (lit 0)) (.last (.local 1)) (.last (.local 1))) (.last (.local 1))))) }
#guard match bodyOut (holdProg [("cnt", cntDef)]) "cnt" (matchGuide holderTy) with
  | some { cases := [(_, .field ⟨"Holder", "Hold", 1, .integer⟩ (.var 1), _), (_, .field ⟨"Holder", "Hold", 1, .integer⟩ (.var 1), _)], obligations := [{ callee := "cnt", arguments := [some (.var 1), some (.add (.var 0) (.neg (.integer 1)))], path := [.constructorIs (.var 1) "Hold"], typeArgs := [] }] } => true
  | _ => false
/-- `br(h: Holder, n: Integer) -> Integer` の
`return match h with case Hold(g, m) => bind k = if n <= 0 then g else bind z = br(h: h, n: n - 1); g end if; m end match`。
観測の無い値を作る `if` の片方の枝の中の再帰の呼出しの義務は、経路に枝の条件（`¬(n <= 0)`）を持つ。腕の中の番号は、
照合する値を腕の前に積むので、`m` が 0、`g` が 1、照合する値が 2、`n` が 3、`h` が 4（枝の束縛 `z` の後は一つずつ増える）。 -/
private def brCall : Expr :=
  .call (.funName "br" [] []) [some "h", some "n"] [0, 1] (.cons (.local 4) (one (.binary .sub int (.local 3) (lit 1))))
private def brDef : Def :=
  { tparams := [], neffs := 0, names := ["h", "n"], params := [holderTy, int], ret := int, eff := noEff, reflect := some {},
    body := ret int (.matchE int (.local 1) (holdArm
      (.bind .bind fnTy (.ite (.binary .le int (.local 3) (lit 0)) (.last (.local 1))
          (.bind .bind int brCall (.last (.local 2))))
        (.last (.local 1))))) }
#guard match bodyOut (holdProg [("br", brDef)]) "br" (matchGuide holderTy) with
  | some { cases := [(_, .field ⟨"Holder", "Hold", 1, .integer⟩ (.var 1), _), (_, .field ⟨"Holder", "Hold", 1, .integer⟩ (.var 1), _)],
           obligations := [{ callee := "br", arguments := [some (.var 1), some (.add (.var 0) (.neg (.integer 1)))],
                             path := [.constructorIs (.var 1) "Hold", .not (.le (.var 0) (.integer 0))], typeArgs := [] }] } => true
  | _ => false
/-- `setN(h: Holder, n: Integer) -> Holder` の `return match h with case Hold(g, m) => { h with n = n, g = g } end match`
（書いた順は観測のある欄 `n`、観測の無い欄 `g`。`positions = [1, 0]`）。結果は宣言の順の `[g の欄の射影, some n]`。 -/
private def setNDef : Def :=
  { tparams := [], neffs := 0, names := ["h", "n"], params := [holderTy, int], ret := holderTy, eff := noEff,
    reflect := some {},
    body := ret holderTy (.matchE holderTy (.local 1) (holdArm
      (.last (.recordUpdate "Hold" [] 2 [1, 0] (.local 4) (.cons (.local 3) (one (.local 1))))))) }
#guard match bodyOut (holdProg [("setN", setNDef)]) "setN" (matchGuide holderTy) with
  | some { cases := [(.constructorIs (.var 1) "Hold", .dataValue "Hold" [some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 1)]), some (.var 0)], _)], obligations := [] } => true
  | _ => false
/-- `pair(h: Holder) -> List[(function(x: Integer) -> Integer)]` の
`return match h with case Hold(g, m) => [g, g] end match`。関数の型の要素は欄の射影の項で、長さは二のまま。 -/
private def pairDef : Def := decl "h" holderTy (.list fnTy) (ret (.list fnTy) (.matchE (.list fnTy) (.local 0)
  (holdArm (.last (.list fnTy (.cons (.local 1) (one (.local 1))))))))
#guard match bodyOut (holdProg [("pair", pairDef)]) "pair" (matchGuide holderTy) with
  | some { cases := [(_, .listValue [some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 0)]), some (.app (.builtin (.fieldProj "Holder" "Hold" 0)) _ [some (.var 0)])], _)], obligations := [] } => true
  | _ => false
/-- `two(xs: List[(function(x: Integer) -> Integer)], n: Integer) -> Integer` の
`return match xs with case [a, b] => n case _ => 0 end match`。腕の中で `b` が 0、`a` が 1、照合する値が 2、`n` が 3、`xs` が 4。
観測の無い要素の束縛の後も、外側の局所 `n` は引数の番号 0 の項になる。 -/
private def twoDef : Def :=
  { tparams := [], neffs := 0, names := ["xs", "n"], params := [.list fnTy, int], ret := int, eff := noEff, reflect := some {},
    body := ret int (.matchE int (.local 1)
      (.cons [⟨.list [.var, .var] none [], [0, 1]⟩] none (.last (.local 3)) (wildArm (.last (lit 0))))) }
#guard match bodyOut (progOf [("two", twoDef)]) "two" (matchGuide (.list fnTy)) with
  | some { cases := [(.eq (.measure .listLength (.var 1)) (.integer 2), .var 0, _), (_, .integer 0, _)], obligations := [] } => true
  | _ => false
-- 結果の型が観測を持たない `@reflect` は宣言の署名の条件で断る（`getG(h: Holder) -> (function(x: Integer) -> Integer)`）。
private def getG : Def := decl "h" holderTy fnTy (ret fnTy (.matchE fnTy (.local 0) (holdArm (.last (.local 1)))))
#guard !getG.toFunDecl.reflectSignatureOk univ
#guard copyDef.toFunDecl.reflectSignatureOk univ
-- 本体の写しも、結果の型が観測を持たない関数を入口で断る。
#guard (bodyOut (holdProg [("getG", getG)]) "getG" (matchGuide holderTy)).isNone
/-- `id[A](x: A) -> A` の `return x`。 -/
private def idA : Def := { decl "x" (.tvar 0) (.tvar 0) (ret (.tvar 0) (.local 0)) with tparams := [TypeCtx.valueParam] }
/-- `useId(h: Holder) -> (function(x: Integer) -> Integer)` の
`return match h with case Hold(g, n) => id[(function(x: Integer) -> Integer)](x: g) end match`。多相の `@reflect` の関数を
関数の型に具体化した呼出しは、観測を持たない型でも記号の適用の項を保持する（引数の `g` は観測を持たない欄の射影 `fieldProj` の項）。 -/
private def useId : Def := decl "h" holderTy fnTy (ret fnTy (.matchE fnTy (.local 0)
  (holdArm (.last (.call (.funName "id" [fnTy] []) [some "x"] [0] (one (.local 1)))))))
private def useIdProg : Program := holdProg [("useId", useId), ("id", idA)]
-- 本体の場合の写しは項を持つ（項の有無だけでは断れない）が、`reflectBodyOut?` は結果の型で断る。
#guard match (useId.body.reflectCases? (useIdProg.reflectBodyEnv formation univ "useId") (useIdProg.reflectTermEnv useId) []
    (matchGuide holderTy)).bind ReflectSlotOut.observed? with
  | some { cases := [(_, .app (.defined "id") _ [some (.app (.builtin (.fieldProj _ _ 0)) _ [some _])], _)], .. } => true
  | _ => false
#guard (bodyOut useIdProg "useId" (matchGuide holderTy)).isNone
#guard !useId.toFunDecl.reflectSignatureOk univ

/-! ### 観測を持たない欄の写しは欄の観測を運ぶ

前の版の写しは、観測を持たない欄（`Lazy` の欄・関数の型の欄など）の値を定数の `none` にした。欄の型の篩が自己の観測を
記号の型変数の位置で読む（`Box(x: Lazy[Integer]{v | g(v) = 0})` のような形）と、欄の観測 `some ob` では真でも、
写しの値 `none` では偽になりうる。今の写しは欄の射影 `fieldProj` の項で、その解釈は欄の観測そのものなので、この形は
起きない。 -/

-- 写しの欄の値は、欄の型が観測を持たなければ欄の射影の項である（定数の `none` でない）。
example : reflectFieldValue? "Box" "Box" 0 (Ty.lazy int).erase (.var 0) =
    some (some (fieldProjTerm "Box" "Box" 0 (.var 0))) := by
  have h : (Ty.lazy int).erase.reflectSlot = .unobserved := by rw [ErasedTy.reflectSlot_erase]; rfl
  simp only [reflectFieldValue?, h]
example : reflectFieldValue? "Holder" "Hold" 0 fnTy.erase (.var 0) =
    some (some (fieldProjTerm "Holder" "Hold" 0 (.var 0))) := by
  have h : fnTy.erase.reflectSlot = .unobserved := by rw [ErasedTy.reflectSlot_erase]; rfl
  simp only [reflectFieldValue?, h]
-- 欄の射影の項の解釈は、記号の模型と環境に依らず、受け手の構成子の値の欄の観測そのものである。
example (ι : SymbolModel) (η : ObservationEnvModel) (ob : Observation)
    (hη : η 0 = some (.dataValue "Box" [some ob])) :
    (fieldProjTerm "Box" "Box" 0 (.var 0)).interpret ι η = some ob := by
  rw [fieldProjTerm_interpret (fs := [some ob]) (by simp [Term.interpret, hη])]
  simp
-- 観測の無い欄は `none` のままで、別の構成子の値では値を持たない。
example (ι : SymbolModel) (η : ObservationEnvModel) (hη : η 0 = some (.dataValue "Box" [none])) :
    (fieldProjTerm "Box" "Box" 0 (.var 0)).interpret ι η = none := by
  rw [fieldProjTerm_interpret (fs := [none]) (by simp [Term.interpret, hη])]
  simp
example (ι : SymbolModel) (η : ObservationEnvModel) (ob : Observation)
    (hη : η 0 = some (.dataValue "Other" [some ob])) :
    (fieldProjTerm "Box" "Box" 0 (.var 0)).interpret ι η = none :=
  fieldProjTerm_interpret_of_ne (fun fs h => by simp [Term.interpret, hη] at h)
-- 観測を持たない要素の写しも、結果の位置が `unobserved` の `listAt` の項である。
example : reflectElemValue? fnTy (.var 0) (.integer 0) none = some (some (listAtUnobservedTerm (.var 0) (.integer 0))) := by
  have h : fnTy.erase.reflectSlot = .unobserved := by rw [ErasedTy.reflectSlot_erase]; rfl
  simp only [reflectElemValue?, h]

/-! ## `decreases` と本体で共有する写し -/

-- 欄の参照の sort は具体化した欄の型の sort: `Box[Boolean]` の `value`。
private def boxV : Program := progOf [] (fun c => if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩ else none)
  (fun f => if f = "value" then some ("Box", 0) else none)
private def termIn (p : Program) (d : Def) (e : Expr) : Option (Term × ErasedTy) := e.reflectTerm? (p.reflectTermEnv d)
private def valueOf (t : Ty) : Expr := .call (.funName "value" [t] []) [some "value"] [0] (one (.local 0))
#guard match termIn boxV (decl "b" (.data "Box" [bool]) int (ret int (lit 0))) (valueOf bool) with
  | some (.field ⟨"Box", "Box", 0, .boolean⟩ (.var 0), .sort .boolean) => true
  | _ => false
-- `Box[List[Integer]]` の欄を `List.length` に渡す `decreases`。
private def boxL : Def := decl "b" (.data "Box" [.list int]) int (ret int (lit 0))
#guard match boxV.reflectDecreasesTerm? boxL (.call (.primName "List.length" [int] [] []) [some "xs"] [0] (one (valueOf (.list int)))) with
  | some t => CheckFormation.termSortCheck? (boxL.params.reverse.map some) t == some .integer
  | none => false
-- 型変数のままの欄は写さない。
#guard (termIn boxV { decl "b" (.data "Box" [.tvar 0]) int (ret int (lit 0)) with tparams := [TypeCtx.valueParam] }
  (valueOf (.tvar 0))).isNone

-- 幅を広げる組込みに型引数を渡す形を、`decreases` でも本体でも断る。
private def wb : Def := decl "x" (.base .byte) int (ret int (lit 0))
private def widenB (ts : List Ty) : Expr :=
  .call (.primName "Byte.toInteger.refined" ts [] []) [some "b"] [0] (one (.local 0))
#guard match (progOf [("wb", wb)]).reflectDecreasesTerm? wb (widenB []) with | some (.var 0) => true | _ => false
#guard ((progOf [("wb", wb)]).reflectDecreasesTerm? wb (widenB [bool])).isNone
#guard (bodyOut (progOf [("wb", { wb with body := ret int (widenB [bool]) })]) "wb").isNone

-- 型引数の型変数は呼出し元の型パラメータの範囲にあること。
private def lenNil (i : Nat) : Expr :=
  .call (.primName "List.length" [.tvar i] [] []) [some "xs"] [0] (one (.list (.tvar i) .nil))
#guard ((progOf [("wb", wb)]).reflectDecreasesTerm? wb (lenNil 99)).isNone
#guard match (progOf [("wb", wb)]).reflectDecreasesTerm? { wb with tparams := [TypeCtx.valueParam] } (lenNil 0) with
  | some (.measure .listLength (.listValue [])) => true | _ => false

-- パイプの右辺の組込みと欄の参照、record の更新を `decreases` で写す。
private def rCons : ConName → Option ConDecl := fun c => if c = "R" then some ⟨"R", 0, [int]⟩ else none
private def frDef : Def := decl "r" (.data "R" []) int (ret int (lit 0))
-- record の更新は、更新の先が構成子一つの data であることを宣言の構成子の列（`dataConstructors`）で確かめる。
private def rProg : Program :=
  { progOf [("fr", frDef)] rCons (fun f => if f = "v" then some ("R", 0) else none) with
    dataConstructors := fun d => if d = "R" then ["R"] else [] }
private def xsDef : Def := decl "xs" (.list int) int (ret int (lit 0))
#guard match (progOf [("xs", xsDef)]).reflectDecreasesTerm? xsDef (.pipe (.local 0) (.call (.primName "List.length" [int] [] []) [] [] .nil)) with
  | some (.measure .listLength (.var 0)) => true | _ => false
#guard match rProg.reflectDecreasesTerm? frDef (.pipe (.local 0) (.call (.funName "v" [] []) [] [] .nil)) with
  | some (.field ⟨"R", "R", 0, .integer⟩ (.var 0)) => true | _ => false
#guard match rProg.reflectDecreasesTerm? frDef
    (.call (.funName "fr" [] []) [some "r"] [0] (one (.recordUpdate "R" [] 1 [0] (.local 0) (one (lit 2))))) with
  | some (.app (.defined "fr") _ [some (.dataValue "R" [some (.integer 2)])]) => true | _ => false
-- record の更新の位置と値の列: 範囲の外の位置、重複した位置、位置に対応しない余りの値を断る。
private def frUpdate (positions : List Nat) (args : Exprs) : Expr :=
  .call (.funName "fr" [] []) [some "r"] [0] (one (.recordUpdate "R" [] 1 positions (.local 0) args))
#guard (rProg.reflectDecreasesTerm? frDef (frUpdate [1] (one (lit 2)))).isNone
#guard (rProg.reflectDecreasesTerm? frDef (frUpdate [0, 0] (.cons (lit 2) (one (lit 7))))).isNone
#guard (rProg.reflectDecreasesTerm? frDef (frUpdate [0] (.cons (lit 2) (one (lit 7))))).isNone
-- 更新の先が構成子の二つある data の構成子なら断る（構成子の作り直しにしない）。
private def rTwo : Program := { rProg with dataConstructors := fun d => if d = "R" then ["R", "R2"] else [] }
#guard (rTwo.reflectDecreasesTerm? frDef (frUpdate [0] (one (lit 2)))).isNone

/-! ## `decreases` の定数のパターン

`@reflect` の関数 `score(b: Boolean) -> Integer` に `String.matches` の結果を渡す `decreases`。パターンの位置の定数の式は
本体の写しと同じ扱い（`reflectArgPlans`）で文字列の項になり、リテラルと連結が同じ measure の項になる。 -/

private def scoreDef : Def := decl "b" bool int (ret int (lit 0))
private def scoredDef : Def := decl "t" str int (ret int (lit 0))
private def scoreProg : Program := progOf [("score", scoreDef), ("scored", scoredDef)]
private def scoreOf (m : Expr) : Expr := .call (.funName "score" [] []) [some "b"] [0] (one m)
private def pipeMatches (pat : Expr) : Expr :=
  .pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one pat))
private def scoreIs (pat : String) : Option Term → Bool
  | some (.app (.defined "score") _ [some (.app (.builtin .regexMatch) _ [some (.var 0), some (.string p)])]) => p == pat
  | _ => false
#guard scoreIs "[0-9]+" (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf (.literal (.string "[0-9]+")))))
#guard scoreIs "[0-9]+" (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf digitsPlus)))
#guard scoreIs "[0-9]+" (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (pipeMatches (.literal (.string "[0-9]+")))))
#guard scoreIs "[0-9]+" (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (pipeMatches digitsPlus)))
#guard scoreIs "ab" (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf interpPat)))
-- パターンが局所なら断る（直接の呼出しとパイプ）。
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf (.local 0)))).isNone
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (pipeMatches (.local 0)))).isNone
-- 標準でない変換関数の補間のパターンは断る。
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf (interpInt userConv)))).isNone
-- 段の型と段の値の型が食い違う補間のパターンも断る。
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (matchesOf interpBoolAsInt))).isNone
-- `text` の位置の文字列の連結は断る（直接の呼出しとパイプの左辺）。
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"]
  [0, 1] (.cons digitsPlus (one (.literal (.string "a"))))))).isNone
#guard (scoreProg.reflectDecreasesTerm? scoredDef (scoreOf (.pipe digitsPlus
  (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (one (.literal (.string "a"))))))).isNone

/-! ## パターンを先に書いた `String.matches` と同じ成分の呼出し

`m(n: Integer) -> Boolean` の `return String.matches(pattern: "[0-9]" + "+", text: produce(n: n))`（書いた順はパターン、
本文。`positions = [1, 0]`）。`produce(n: Integer) -> String` の `return if n <= 0 then "" else if m(n: n - 1) then "a"
else "b" end if end if` は `m` と同じ成分である。記号の引数は署名の順（本文、パターン）に並び、パターンは定数の文字列の項に
なり、`produce(n: n)` の停止の義務が一つ残る。案内は、二つの引数の子（パターン・本文の順）と本文の呼出しの子を持つ。 -/

private def produceCall : Expr := .call (.funName "produce" [] []) [some "n"] [0] (one (.local 0))
private def mDef : Def := decl "n" int bool (ret bool (.call (.primName "String.matches" [] [] []) [some "pattern", some "text"]
  [1, 0] (.cons digitsPlus (one produceCall))))
private def produceDef : Def := decl "n" int str (ret str (.ite (.binary .le int (.local 0) (lit 0)) (.last (.literal (.string "")))
  (.last (.ite (.call (.funName "m" [] []) [some "n"] [0] (one (.binary .sub int (.local 0) (lit 1))))
    (.last (.literal (.string "a"))) (.last (.literal (.string "b")))))))
private def mProg : Program := progOf [("m", mDef), ("produce", produceDef)]
/-- 本文の呼出し `produce(n: n)` の案内（引数は局所で値なので、全ての引数が値の呼出しの規則で子を持たない）。 -/
private def produceGuide : Guide := .node .E_CallDirectValues {} []
/-- パターン `"[0-9]" + "+"` の案内（二つのリテラルの連結）。 -/
private def patternGuide : Guide := .node .E_Binary {} [.node .E_Literal {} [], .node .E_Literal {} []]
/-- 値でない引数の子を `first`・`second` の順に並べた `return String.matches(…)` の案内。 -/
private def mGuideWith (first second : Guide) : Guide := .node .B_Last {} [.node .E_ReturnTail {} [.node .E_CallDirect {}
  [.node .Types_cons {} [first, .node .Types_cons {} [second, .node .Types_nil {} []]]]]]
/-- `return String.matches(pattern: …, text: produce(n: n))` の案内。値でない引数の子が書いた順（パターン、本文）に並ぶ。 -/
private def mGuide : Guide := mGuideWith patternGuide produceGuide
#guard (bodyOut mProg "m" mGuide).isSome
#guard match ((bodyOut mProg "m" mGuide).map (·.cases) : Option (List ReflectCase)) with
  | some [(.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.app (.defined "produce") _ [some (.var 0)]),
      some (.string "[0-9]+")]) (.boolean true), .boolean true, _),
      (.not (.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.app (.defined "produce") _ [some (.var 0)]),
      some (.string "[0-9]+")]) (.boolean true)), .boolean false, _)] => true
  | _ => false
#guard match ((bodyOut mProg "m" mGuide).map (·.obligations) : Option (List MetricObligation)) with
  | some [{ callee := "produce", arguments := [some (.var 0)], path := [], typeArgs := [] }] => true
  | _ => false
-- 案内の子の数が違えば断る（本文の子を欠く）。
#guard (bodyOut mProg "m" (.node .B_Last {} [.node .E_ReturnTail {} [.node .E_CallDirect {}
  [.node .Types_cons {} [patternGuide, .node .Types_nil {} []]]]])).isNone
-- 二つの子を逆にした案内（本文の子が先）でも断る。
#guard (bodyOut mProg "m" (mGuideWith produceGuide patternGuide)).isNone

/-! ## 相互再帰の別の関数を呼ぶ義務

`ping(n: Integer) -> Integer` の `return if n <= 0 then 0 else pong(n: n - 1) end if` と、`pong(n: Integer) -> Integer` の
`return if n <= 0 then 1 else ping(n: n - 1) end if`。`ping` の義務の呼ばれる側は `pong` で、節の記号の署名は整数の引数一つと
整数の結果である。 -/

private def pingPong (other : FunName) (base : Expr) : Def :=
  decl "n" int int (ret int (.ite (.binary .le int (.local 0) (lit 0)) (.last base)
    (.last (.call (.funName other [] []) [some "n"] [0] (one (.binary .sub int (.local 0) (lit 1)))))))
private def ppProg : Program := progOf [("ping", pingPong "pong" (lit 0)), ("pong", pingPong "ping" (lit 1))]
private def intToIntSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }
#guard match bodyOut ppProg "ping" with
  | some { cases := [(.le (.var 0) (.integer 0), .integer 0, _),
      (.not (.le (.var 0) (.integer 0)), .app (.defined "pong") sig [some (.add (.var 0) (.neg (.integer 1)))], _)],
           obligations := [{ callee := "pong", arguments := [some (.add (.var 0) (.neg (.integer 1)))],
                             path := [.not (.le (.var 0) (.integer 0))], typeArgs := [] }] } => sig == intToIntSig
  | _ => false
#guard match bodyOut ppProg "pong" with
  | some { obligations := [{ callee := "ping", .. }], .. } => true
  | _ => false

/-! ## 表の整形式: 停止の義務の中の呼出しと型引数の数 -/

private def intSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }
private def rowWith (o : MetricObligation) : LogicDef :=
  { sig := intSig, tparams := 0, params := [int], ret := int, argumentRefinements := [], evalGuard := .truth,
    resultRefinement := .truth, clauses := [⟨.truth, .integer 0⟩], component := 0, measure := .metric (.var 0),
    obligations := [o] }
-- `bind _ = f(n: g(n: n)); return 0` の義務: 引数の中にしか残らない `g` が表に無ければ偽。
#guard LogicDefs.reflectWellFormedOk [("f", rowWith { callee := "f", arguments := [some (.var 0)], path := [] })]
#guard !LogicDefs.reflectWellFormedOk
  [("f", rowWith { callee := "f", arguments := [some (.app (.defined "g") intSig [some (.var 0)])], path := [] })]
#guard !LogicDefs.reflectWellFormedOk
  [("f", rowWith { callee := "f", arguments := [some (.var 0)], path := [.eq (.app (.defined "g") intSig [some (.var 0)]) (.integer 0)] })]
-- 型引数の数が呼ばれる側の型パラメータの数と違えば偽。
#guard !LogicDefs.reflectWellFormedOk [("f", rowWith { callee := "f", arguments := [some (.var 0)], path := [], typeArgs := [int] })]

/-! ## 本体の帰納法が使う写しの性質

本体の意味の導出は、腕の言明を写しの義務の条件（義務が行の停止の義務の列にあること）の下で使い、呼出しの腕の結果の篩の
前提を、読む位置の同じ成分の呼出しの対応と、呼ばれる側の成分が本体の成分以下であることから与える。次の四つの本体で、
その前提に当たる写しの性質を確かめる。

- 条件分岐の偽の枝の再帰呼出しの義務は、経路に条件の否定を持ち、本体の写しの義務と行の義務は同じである。
- 束縛の右辺の再帰呼出しの項は、続きの局所の列に入り、続きの値の項に現れる。義務は束縛の位置の経路を持つ。
- 別の成分の関数の呼出しの引数の中の再帰呼出しは、義務を持つ。別の成分の関数の呼出しは義務を持たない。
- 捨てる文の右辺の、別の成分の関数の呼出しは、写しの場合の列にも義務の列にも残らないが、本体の関数の辺にあり、
  呼ばれる側の成分は本体の成分より前である（成分の順は構文の辺から出す）。 -/

private def recCond : Expr := .binary .le int (.local 0) (lit 0)
private def recArg : Expr := .binary .sub int (.local 0) (lit 1)
/-- `idInt(x: Integer) -> Integer` の `return x`。 -/
private def idInt : Def := decl "x" int int (ret int (.local 0))
/-- `helper(n: Integer) -> Integer` の `return n`。 -/
private def helperDef : Def := decl "n" int int (ret int (.local 0))
/-- 本体 `b` の `sumTo(n: Integer{v | 0 <= v})` と、`idInt`・`helper` の組。 -/
private def recProg (b : Block) : Program where
  defs := fun f => if f = "sumTo" then some (decl "n" (.refined int nonNegative) int b)
    else if f = "idInt" then some idInt else if f = "helper" then some helperDef else none
  cons := fun _ => none
  reflectNames := ["sumTo", "idInt", "helper"]
private def recChoice : FunName → Option DefaultMeasureChoice :=
  fun f => if f = "sumTo" then some (.integerArg 0) else none

/-- `return if n <= 0 then 0 else n + sumTo(n: n - 1) end if`。 -/
private def recPlus : Block :=
  ret int (.ite recCond (.last (lit 0)) (.last (.binary .add int (.local 0) (call "sumTo" "n" recArg))))
#guard match bodyOut (recProg recPlus) "sumTo", (table (recProg recPlus) noGuide recChoice).lookup "sumTo" with
  | some { obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. }, some { obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. } => true
  | _, _ => false

/-- `return if n <= 0 then 0 else (bind prev = sumTo(n: n - 1); prev + 1) end if`。 -/
private def recBind : Block :=
  ret int (.ite recCond (.last (lit 0))
    (.bind .bind int (call "sumTo" "n" recArg) (.last (.binary .add int (.local 0) (lit 1)))))
#guard match bodyOut (recProg recBind) "sumTo", (table (recProg recBind) noGuide recChoice).lookup "sumTo" with
  | some { cases := [(.le (.var 0) (.integer 0), .integer 0, _), (.not (.le (.var 0) (.integer 0)), .add (.app (.defined "sumTo") _ [some (.add (.var 0) (.neg (.integer 1)))]) (.integer 1), _)], obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }] }, some { obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. } => true
  | _, _ => false

/-- `return if n <= 0 then 0 else idInt(x: sumTo(n: n - 1)) end if`。 -/
private def recArgCall : Block :=
  ret int (.ite recCond (.last (lit 0)) (.last (call "idInt" "x" (call "sumTo" "n" recArg))))
#guard match bodyOut (recProg recArgCall) "sumTo", (table (recProg recArgCall) noGuide recChoice).lookup "sumTo" with
  | some { obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. }, some { obligations := [{ callee := "sumTo", arguments := [some (.add (.var 0) (.neg (.integer 1)))], path := [.not (.le (.var 0) (.integer 0))], .. }], .. } => true
  | _, _ => false

/-- `return if n <= 0 then 0 else (discard helper(n: n - 1); 0) end if`。 -/
private def recDiscard : Block :=
  ret int (.ite recCond (.last (lit 0)) (.discard (call "helper" "n" recArg) (.last (lit 0))))
#guard match bodyOut (recProg recDiscard) "sumTo" with
  | some { cases := [(.le (.var 0) (.integer 0), .integer 0, _), (.not (.le (.var 0) (.integer 0)), .integer 0, _)], obligations := [] } => true
  | _ => false
#guard (recProg recDiscard).reflectEdges univ "sumTo" = ["helper"]
#guard match (table (recProg recDiscard) noGuide recChoice).lookup "helper", (table (recProg recDiscard) noGuide recChoice).lookup "sumTo" with
  | some dh, some ds => decide (dh.component < ds.component)
  | _, _ => false

end Benitoite.Release.Refinement.Surface.ReflectBodyExamples
