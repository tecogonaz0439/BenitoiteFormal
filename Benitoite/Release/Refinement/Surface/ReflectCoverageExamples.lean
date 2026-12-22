import Benitoite.Release.Refinement.Surface.ReflectCoverage
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 整数のパターンを除いた網羅の例

型付けの入力を作り、`@reflect` の定義を型付け（`CheckDeclarations.checkDef`）と網羅の判定（`Def.reflectCoverageOk`）に
通す。受理の例は型付けにも網羅の判定にも通り、拒否の例は網羅の判定が断る（型付けの網羅も断る例は、そう書く）。 -/

namespace Benitoite.Release.Refinement.Surface.ReflectCoverageExamples
open Check

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def unit : Ty := .base .unit
private def pairTy : Ty := .data "Pair" []
private def optTy (a : Ty) : Ty := .data "Option" [a]

private def makePair : FunDecl where
  tparams := []
  neffs := 0
  names := ["n"]
  params := [int]
  ret := pairTy
  eff := Eff.empty

private def declarations : Declarations where
  funs := fun f => if f = "makePair" then some makePair else none
  cons := fun c =>
    if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩
    else if c = "Some" then some ⟨"Option", 1, [.tvar 0]⟩
    else if c = "None" then some ⟨"Option", 1, []⟩
    else none
  dataConstructors := fun d =>
    if d = "Pair" then ["Pair"] else if d = "Option" then ["Some", "None"] else []

private def builtins : Builtins where
  sig := fun _ => none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => False
  refGet := "get"
  refSet := "set"

private def input : Check.Input where
  D := declarations
  builtinSource := .custom builtins
  opPrim := fun _ _ => none
  formation := { atoms := [], ctors := fun d =>
    if d = "Pair" then ["Pair"] else if d = "Option" then ["Some", "None"] else [] }
  admitsDec := fun _ _ _ => true
  proofSteps := 10
  defs := ["f"]

private def pInt (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Pattern := .integer ⟨n, h⟩
private def vMin : Integer64Value := Integer64Magnitude.negValue ⟨9223372036854775808, by decide⟩
private def vMax : Integer64Value := Integer64Literal.toValue ⟨9223372036854775807, by decide⟩
private def vZero : Integer64Value := Integer64Literal.toValue ⟨0, by decide⟩
private def vMinusOne : Integer64Value := Integer64Magnitude.negValue ⟨1, by decide⟩

/-- 腕の本体は `()`。`slots` はパターンの変数の番号。 -/
private def arm (q : Pattern) (rest : Arms) (g : Option Expr := none) (slots : List Nat := []) : Arms :=
  .cons [⟨q, slots⟩] g (.last .unit) rest

/-- `@reflect function f(x: a) -> Unit` の本体 `match x with … end match`（照合する値を替えられる）。 -/
private def matchDef (a : Ty) (arms : Arms) (scrutinee : Expr := .local 0) : Def where
  tparams := []
  neffs := 0
  names := ["x"]
  params := [a]
  ret := unit
  eff := Eff.empty
  reflect := some {}
  body := .last (.matchE unit scrutinee arms)

private def typed (d : Def) : Bool := (CheckDeclarations.checkDef input [0, 0] d).toBool
private def covered (d : Def) : Bool := d.reflectCoverageOk input [0, 0]

/-! ## 受理 -/

-- `Pair(5, _)`・`Pair(_, true)`・`Pair(_, false)`: 整数の腕を除いた二つの腕が全ての値を覆う。
private def pairArms : Arms :=
  arm (.con none "Pair" [pInt 5, .wild]) (arm (.con none "Pair" [.wild, .boolean true])
    (arm (.con none "Pair" [.wild, .boolean false]) .nil))
#guard typed (matchDef pairTy pairArms)
#guard covered (matchDef pairTy pairArms)

-- 照合する値が関数の呼出しの結果でも、案内の型で同じく受ける（`match makePair(n: x) with …`）。
private def callScrutinee : Expr := .call (.funName "makePair" [] []) [some "n"] [0] (.cons (.local 0) .nil)
#guard typed (matchDef int pairArms callScrutinee)
#guard covered (matchDef int pairArms callScrutinee)

-- `Some(Some(5))`・`Some(Some(_))`・`Some(None)`・`None`。
private def nestedArms : Arms :=
  arm (.con none "Some" [.con none "Some" [pInt 5]]) (arm (.con none "Some" [.con none "Some" [.wild]])
    (arm (.con none "Some" [.con none "None" []]) (arm (.con none "None" []) .nil)))
#guard typed (matchDef (optTy (optTy int)) nestedArms)
#guard covered (matchDef (optTy (optTy int)) nestedArms)

-- `Some(5)`・`Some(_)`・`None`。
private def someArms : Arms :=
  arm (.con none "Some" [pInt 5]) (arm (.con none "Some" [.wild]) (arm (.con none "None" []) .nil))
#guard typed (matchDef (optTy int) someArms)
#guard covered (matchDef (optTy int) someArms)

-- 最上位の `5`・`x`。
private def topArms : Arms := arm (pInt 5) (arm .var .nil none [0])
#guard typed (matchDef int topArms)
#guard covered (matchDef int topArms)

-- `[5, ..r]`・`[]`・`[_, ..r]`。
private def listArms : Arms :=
  arm (.list [pInt 5] (some .bind) []) (arm (.list [] none []) (arm (.list [.wild] (some .bind) []) .nil none [0])) none [0]
#guard typed (matchDef (.list int) listArms)
#guard covered (matchDef (.list int) listArms)

-- 整数のパターンを持たない `match` は見ない。
private def boolArms : Arms := arm (.boolean true) (arm (.boolean false) .nil)
#guard typed (matchDef bool boolArms)
#guard covered (matchDef bool boolArms)

/-! ## 拒否 -/

-- `Some(MIN..MAX)`・`None`: 型付けは担い手の範囲で網羅とするが、整数のパターンを除くと `Some` が覆われない。
private def someRangeArms : Arms :=
  arm (.con none "Some" [.range (.integer vMin) (.integer vMax)]) (arm (.con none "None" []) .nil)
#guard typed (matchDef (optTy int) someRangeArms)
#guard !covered (matchDef (optTy int) someRangeArms)

-- 最上位の `MIN..-1`・`0..MAX`。
private def splitArms : Arms :=
  arm (.range (.integer vMin) (.integer vMinusOne)) (arm (.range (.integer vZero) (.integer vMax)) .nil)
#guard typed (matchDef int splitArms)
#guard !covered (matchDef int splitArms)

-- `Some(_) if c`・`Some(1)`・`None`（型付けの網羅も、guard の腕を数えないので断る）。
private def guardedArms : Arms :=
  arm (.con none "Some" [.wild]) (arm (.con none "Some" [pInt 1]) (arm (.con none "None" []) .nil))
    (some (.literal (.boolean true)))
#guard !typed (matchDef (optTy int) guardedArms)
#guard !covered (matchDef (optTy int) guardedArms)

-- `5`・`_ if c`（型付けも断る）。
private def guardedTopArms : Arms := arm (pInt 5) (arm .wild .nil (some (.literal (.boolean true))))
#guard !typed (matchDef int guardedTopArms)
#guard !covered (matchDef int guardedTopArms)

-- `Some(5)`・`None`（型付けも断る）。
private def someFiveArms : Arms := arm (.con none "Some" [pInt 5]) (arm (.con none "None" []) .nil)
#guard !typed (matchDef (optTy int) someFiveArms)
#guard !covered (matchDef (optTy int) someFiveArms)

-- `bind Pair(a, 5) <- x`（型付けも断る）と、`bind Pair(a, _) <- x`（受ける）。
private def bindDef (pat : Pattern) : Def :=
  { matchDef pairTy .nil with body := .bindPat .bind pat pairTy (.local 0) (.last .unit) }
#guard !typed (bindDef (.con none "Pair" [.var, pInt 5]))
#guard !covered (bindDef (.con none "Pair" [.var, pInt 5]))
#guard typed (bindDef (.con none "Pair" [.var, .wild]))
#guard covered (bindDef (.con none "Pair" [.var, .wild]))

/-! ## 断片の形の判定から移した網羅の例（期待は同じ） -/

-- 整数の全域を `0..MAX` の範囲の腕だけで覆う `match` は断り、腕を `case _` にすれば受ける。
#guard !covered (matchDef int (arm (.range (.integer vZero) (.integer vMax)) .nil))
#guard covered (matchDef int (arm .wild .nil))
-- `Pair(5, _)`・`Pair(_, _)` と、最上位の `0`・`_` は受ける。
#guard covered (matchDef pairTy (arm (.con none "Pair" [pInt 5, .wild]) (arm (.con none "Pair" [.wild, .wild]) .nil)))
#guard covered (matchDef int (arm (pInt 0) (arm .wild .nil)))
-- 整数のパターンの無い腕の列は、この判定では見ない（guard つきの `_` だけの列は型付けが断る）。
#guard covered (matchDef int (arm .wild .nil (some (.literal (.boolean true)))))
#guard !typed (matchDef int (arm .wild .nil (some (.literal (.boolean true)))))
-- `bind 0..MAX の範囲 <- x` は断る。
private def bindIntDef (a : Ty) (pat : Pattern) : Def :=
  { matchDef a .nil with body := .bindPat .bind pat a (.local 0) (.last .unit) }
#guard !covered (bindIntDef int (.range (.integer vZero) (.integer vMax)))
-- 空の型では、整数のパターンを除いた空の行列も網羅である（整数のパターンの有無だけでは断らない）。
#guard covered (bindIntDef (.refined int .falsity) (pInt 5))

/-! ## 実入口の網羅の判定 -/

private def program (d : Def) : Program where
  defs := fun f => if f = "f" then some d else none
  cons := declarations.cons
  reflectNames := ["f"]

#guard (program (matchDef pairTy pairArms)).reflectCoverageOk input
#guard !(program (matchDef (optTy int) someRangeArms)).reflectCoverageOk input
-- `reflectNames` が空のプログラム（今の交換の入力の全て）は見ない。
#guard ({ program (matchDef (optTy int) someRangeArms) with reflectNames := [] } : Program).reflectCoverageOk input

/-! ## 入口の拒否

型付けと必須の判定に通り、`@reflect` の検査だけが断るプログラムを、入口は `@reflect` の拒否で断る
（`CheckAccept.checkProgramAccepted_reflect_rejected` の具体の例）。 -/

/-- 入口の入力。宣言の検査が辿る data の名前の列を与える（交換は全ての data の名前を渡す）。 -/
private def entryInput : Check.Input := { input with dataNames := ["Pair", "Option"] }

private def accept : CheckAccept.AcceptInput where
  ok := "Ok"
  rules := fun _ => none
  limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩
  methodKey := fun i m => i ++ "." ++ m

private def typedProgram (p : Program) : Bool := match CheckTables.checkProgram entryInput p with
  | .ok () => true
  | .error _ => false

private def acceptedProgram (p : Program) : Bool := match CheckAccept.acceptProgram accept entryInput p with
  | .ok () => true
  | .error _ => false

private def reflectRejected (p : Program) : Bool := match CheckAccept.checkProgramAccepted entryInput accept p with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false

private def reflectRejected' (p : Program) : Bool := match CheckAccept.checkProgramAccepted input accept p with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false

private def entryOk (p : Program) : Bool := match CheckAccept.checkProgramAccepted entryInput accept p with
  | .ok () => true
  | .error _ => false

-- 整数の範囲のパターン `Some(MIN..MAX)` と `None` の網羅: 型付けと必須の判定に通り、入口は `@reflect` の拒否を返す。
#guard typedProgram (program (matchDef (optTy int) someRangeArms))
#guard acceptedProgram (program (matchDef (optTy int) someRangeArms))
#guard reflectRejected (program (matchDef (optTy int) someRangeArms))
-- 整数を含まない網羅の例は入口に通る。
#guard entryOk (program (matchDef pairTy pairArms))
-- data の名前の列に無い data を引数に持つ `@reflect` の関数は、宣言の検査が断る。
#guard reflectRejected' (program (matchDef pairTy pairArms))
-- `@reflect` の無い同じプログラムは入口に通る。
#guard entryOk ({ program (matchDef (optTy int) someRangeArms) with
  defs := fun f => if f = "f" then some { matchDef (optTy int) someRangeArms with reflect := none } else none,
  reflectNames := [] } : Program)

/-! ## 入口の宣言の検査の拒否 -/

-- 名前の重複: 型付けと必須の判定に通り、入口は `@reflect` の拒否を返す。
private def duplicateNames : Program := { program (matchDef pairTy pairArms) with reflectNames := ["f", "f"] }
#guard typedProgram duplicateNames
#guard acceptedProgram duplicateNames
#guard reflectRejected duplicateNames

-- 名前の欠落: `reflect` を持つ定義が名前の列に無い。網羅の判定は名前の列が空なら見ないので、宣言の検査が断る。
private def missingNames : Program := { program (matchDef pairTy pairArms) with reflectNames := [] }
#guard missingNames.reflectCoverageOk entryInput
#guard typedProgram missingNames
#guard acceptedProgram missingNames
#guard reflectRejected missingNames

/-! ## `@reflect` の関数の呼出しの結果の照合 -/

/-- `@reflect function makePair(n: Integer) -> Pair` の `return Pair(n, true)`。 -/
private def makePairDef : Def where
  tparams := []
  neffs := 0
  names := ["n"]
  params := [int]
  ret := pairTy
  eff := Eff.empty
  reflect := some {}
  body := .last (.returnE pairTy (.conCall "Pair" [] (.cons (.local 0) (.cons (.literal (.boolean true)) .nil))))

private def callProgram : Program where
  defs := fun f => if f = "f" then some (matchDef int pairArms callScrutinee)
    else if f = "makePair" then some makePairDef else none
  cons := declarations.cons
  reflectNames := ["makePair", "f"]

private def callInput : Check.Input := { entryInput with defs := ["makePair", "f"] }

-- `match makePair(n: x) with case Pair(5, _) … case Pair(_, true) … case Pair(_, false) …` は型付けと実入口に通る。
#guard (CheckTables.checkProgram callInput callProgram).toBool
#guard (CheckAccept.checkProgramAccepted callInput accept callProgram).toBool
#guard callProgram.reflectEntryOk callInput
-- 同じ形で整数の腕だけが覆う `Some(MIN..MAX)` の類に替えると断る（呼出しの結果の型から網羅を読む）。
private def callRangeProgram : Program :=
  { callProgram with defs := fun f => if f = "f" then some (matchDef int
      (arm (.con none "Pair" [.range (.integer vMin) (.integer vMax), .wild]) .nil) callScrutinee)
    else if f = "makePair" then some makePairDef else none }
#guard (CheckTables.checkProgram callInput callRangeProgram).toBool
#guard !callRangeProgram.reflectEntryOk callInput

/-! ## `String.matches` のパターンの位置の定数の式

網羅の判定は、パターンの位置（仮引数の位置 `1`）の定数の式（`Expr.reflectPatternConstant?`）の子の判定を省き、案内の列の
位置は進める。ここでは省いた子の案内を `.unknown` にし（辿れば偽になる）、省いたことを確かめる。 -/

private def strTy : Ty := .base .string
private def oneE (e : Expr) : Exprs := .cons e .nil
private def matchesWith (pat : Expr) : Expr :=
  .call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1] (.cons (.local 0) (oneE pat))
private def pipeWith (pat : Expr) : Expr :=
  .pipe (.local 0) (.call (.primName "String.matches" [] [] []) [some "pattern"] [1] (oneE pat))
/-- 評価する引数が一つの直接の呼出しの案内（`.local 0` は値の引数で案内を持たない）。 -/
private def callGuide (g : Guide) : Guide := .node .E_CallDirect {} [.node .Types_cons {} [g, .node .Types_nil {} []]]
private def pipeGuide (g : Guide) : Guide :=
  .node .E_PipeCallDirect {} [.node .E_Local {} [], .node .Types_cons {} [g, .node .Types_nil {} []]]
private def interpPat : Expr := .interpolation [.text "a", .stringExpr] (oneE (.literal (.string "b"))) .nil
private def interpInt (conv : Expr) : Expr :=
  .interpolation [.converted int] (oneE (.literal (.integer ⟨4, by decide⟩))) (oneE conv)
private def concatPat : Expr := .binary .add strTy (.literal (.string "[0-9]")) (.literal (.string "+"))

#guard Expr.reflectCoveredWith input (matchesWith interpPat) (callGuide .unknown)
#guard Expr.reflectCoveredWith input (pipeWith interpPat) (pipeGuide .unknown)
#guard Expr.reflectCoveredWith input (matchesWith concatPat) (callGuide .unknown)
#guard Expr.reflectCoveredWith input (pipeWith concatPat) (pipeGuide .unknown)
#guard Expr.reflectCoveredWith input (matchesWith (interpInt (.primName "Integer.toString" [] [] []))) (callGuide .unknown)
-- 標準でない変換関数の補間は定数のパターンでないので子の判定を省かない（`.unknown` の案内で偽）。
#guard !Expr.reflectCoveredWith input (matchesWith (interpInt (.funName "different" [] []))) (callGuide .unknown)
#guard !Expr.reflectCoveredWith input (pipeWith (interpInt (.funName "different" [] []))) (pipeGuide .unknown)
-- 段の型（`Integer`）と段の値の型（Boolean）が食い違う補間も定数のパターンでない。
#guard !Expr.reflectCoveredWith input (matchesWith (.interpolation [.converted int] (oneE (.literal (.boolean true)))
  (oneE (.primName "Integer.toString" [] [] [])))) (callGuide .unknown)
-- `text` の位置（仮引数の位置 `0`）の連結は省かない。
#guard !Expr.reflectCoveredWith input
  (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1]
    (.cons concatPat (oneE (.literal (.string "a"))))) (callGuide .unknown)
-- ほかの組込みの位置 `1` の連結も省かない。
#guard !Expr.reflectCoveredWith input
  (.call (.primName "String.startsWith" [] [] []) [some "text", some "prefix"] [0, 1] (.cons (.local 0) (oneE concatPat)))
  (callGuide .unknown)

end Benitoite.Release.Refinement.Surface.ReflectCoverageExamples
