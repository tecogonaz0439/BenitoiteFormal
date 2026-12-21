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
の拒否で断る（`CheckAccept.checkProgramAccepted_table_rejected` の具体の例）。写せない形は、変数を束縛する選択肢を
複数持つ腕 `case Pair(x, true) | Pair(x, false) => x` である（選択肢ごとに同じ変数の項が違うので、一つの束縛に写せない）。 -/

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

/-- `return match p with case Pair(x, true) | Pair(x, false) => x end match`（写せない）。 -/
private def orBindBody : Block := ret int (.matchE int (.local 0)
  (.cons [⟨.con none "Pair" [.var, .boolean true], [0]⟩, ⟨.con none "Pair" [.var, .boolean false], [0]⟩] none
    (.last (.local 0)) .nil))
/-- `return match p with case Pair(x, _) => x end match`（写せる）。 -/
private def oneBindBody : Block := ret int (.matchE int (.local 0)
  (.cons [⟨.con none "Pair" [.var, .wild], [0]⟩] none (.last (.local 0)) .nil))

#guard (CheckTables.checkProgram entryInput (entryProgram orBindBody)).toBool
#guard (entryProgram orBindBody).reflectEntryOk entryInput
#guard !(entryProgram orBindBody).reflectTableOk entryInput
#guard match CheckAccept.checkProgramAccepted entryInput accept (entryProgram orBindBody) with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false
-- 選択肢が一つの腕は入口に通り、表の行の節は欄の参照一つ。
#guard (CheckAccept.checkProgramAccepted entryInput accept (entryProgram oneBindBody)).toBool
#guard match ((entryProgram oneBindBody).reflectDefs entryInput).lookup "f" with
  | some { clauses := [⟨.constructorIs (.var 0) "Pair", .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩], measure := .metric (.integer 0), obligations := [], .. } => true
  | _ => false

end Benitoite.Release.Refinement.Surface.ReflectBodyExamples
