import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.CheckMaterials

/-! # プレースホルダの引数の中の `return`・`try`・`resume` を実入口で拒否する例

呼出しの引数に `_` を置くと、その呼出しは関数を作る。`_` でない引数も、作った関数の中で評価する
（設計書 01-02「Placeholders for partial application」）。したがって、`_` でない引数の中の `return` と `try` は
作った関数から戻り、作った関数の戻り値の型で検査する。`resume` は handle の節の直下でだけ使えるので、作った関数の
中では使えない。検査器は `_` でない引数を、作った関数の戻り値の型を戻り先にし、継続を隠した文脈で推論する
（`CheckInfer.inferPartialFuel` の `hideConts`）。

処理系の検査の golden の入力 `testdata/types/todo178-placeholder-return-error.bnt`・
`testdata/types/todo178-placeholder-try-error.bnt`・`testdata/handlers/todo178-placeholder-resume-error.bnt`
（診断 E0401・E0441・E0509）と同じ意味のプログラムを表層の構文で書き、篩付きの表層の検査器の実入口
`CheckAccept.checkProgramAccepted` が型検査の `rejected` として拒否すること、拒否の位置と理由を固定する。
対照として、同じ引数を `_` の無い呼出しに置いた形と、`_` を持つ呼出しに普通の値を置いた形は受理する。

定義の展開による証明（`rfl`・`decide`・`with_unfolding_all rfl`・`decide +kernel`）は、演算子と呼出しの実引数の
推論 `CheckInfer.inferArg` の整礎再帰で止まる（docs/todo の TODO-331）。`cbv` は定義の等式の補題で書き換えて
評価するので整礎再帰の関数も展開でき、実入口の結果を定理として示せる。同じ事実を `#guard` でも確かめる。 -/
namespace Benitoite.Release.Refinement.Surface.PlaceholderControlEntryExamples
open CheckTables

private def intTy : Ty := .base .integer
private def strTy : Ty := .base .string
private def unitTy : Ty := .base .unit
private def optionTy : Ty := .data "Option" [intTy]

private def int (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)

/-- `a + b` の演算子の組み込みと `Integer.toString`。 -/
private def addSignature : PrimSig where
  tparams := []
  neffs := 0
  names := ["left", "right"]
  params := [intTy, intTy]
  ret := intTy
  eff := Eff.empty
  admits := fun _ _ => True
  kind := .pure
  opEff := none

private def toStringSignature : PrimSig where
  tparams := []
  neffs := 0
  names := ["value"]
  params := [intTy]
  ret := strTy
  eff := Eff.empty
  admits := fun _ _ => True
  kind := .pure
  opEff := none

private def builtins : Builtins where
  sig := fun b =>
    if b = "%Integer.add" then some addSignature
    else if b = "Integer.toString" then some toStringSignature
    else none
  delta := fun _ _ _ _ _ => none
  ioResponse := fun _ _ _ _ _ _ => False
  releaseResponse := fun _ _ => False
  isResource := fun _ => false
  effects := fun _ => none
  sat := fun _ _ _ => False
  refGet := "get"
  refSet := "set"

private def select : OpPrim
  | .binary .add, .base .integer => some ("%Integer.add", [])
  | _, _ => none

/-- `function add(a: Integer, b: Integer) -> Integer`、本体は `return a + b`（`b` が番号 0、`a` が番号 1）。 -/
private def addDef : Def where
  tparams := []
  neffs := 0
  names := ["a", "b"]
  params := [intTy, intTy]
  ret := intTy
  eff := Eff.empty
  body := .last (.returnE intTy (.binary .add intTy (.local 1) (.local 0)))

/-- `function main() -> Unit`、本体は空。 -/
private def mainDef : Def where
  tparams := []
  neffs := 0
  names := []
  params := []
  ret := unitTy
  eff := Eff.empty
  body := .empty

/-- 引数の無い関数。 -/
private def nullary (ret : Ty) (body : Block) : Def where
  tparams := []
  neffs := 0
  names := []
  params := []
  ret := ret
  eff := Eff.empty
  body := body

/-- `effect Ask` の `function ask() -> Integer`。 -/
private def askDecl : OpDecl where
  eff := "Ask"
  tparams := []
  names := []
  params := []
  ret := intTy

/-- `add(a: <e>, b: _)`。作る関数は `function(b: Integer) -> Integer`。 -/
private def holeRight (e : Expr) : Expr :=
  .partialCall (.funName "add" [] []) ["a", "b"] (.expr (some "a") 0 e (.hole (some "b") 1 intTy .nil)) intTy Eff.empty

/-- `add(a: _, b: <e>)`。作る関数は `function(a: Integer) -> Integer`。 -/
private def holeLeft (e : Expr) : Expr :=
  .partialCall (.funName "add" [] []) ["a", "b"] (.hole (some "a") 0 intTy (.expr (some "b") 1 e .nil)) intTy Eff.empty

/-- `add(a: <e>, b: <f>)`（`_` の無い呼出し）。 -/
private def fullAdd (e f : Expr) : Expr :=
  .call (.funName "add" [] []) [some "a", some "b"] [0, 1] (.cons e (.cons f .nil))

/-- 作った関数の型。 -/
private def madeTy (name : String) : Ty := .fn [name] [intTy] intTy Eff.empty

/-- 番号 `i` の局所の関数に `1` を渡す呼出し `f(1)`。 -/
private def applyOne (i : Nat) : Expr := .call (.local i) [none] [0] (.cons (int 1) .nil)

private def toStringCall (e : Expr) : Expr :=
  .call (.primName "Integer.toString" [] [] []) [none] [0] (.cons e .nil)

private def program (defs : List (FunName × Def)) : CheckTables.Materials where
  defs := ("add", addDef) :: defs ++ [("main", mainDef)]
  cons := [("Option.Some", ⟨"Option", 1, [.tvar 0]⟩), ("Option.None", ⟨"Option", 1, []⟩)]
  ops := [("Ask.ask", askDecl)]
  effects := [("Ask", ["Ask.ask"])]

/-! ## 三形のプログラム -/

/-- (1) `return`。golden の `todo178-placeholder-return-error.bnt` と同じ意味である。
```
function make() -> String
  bind g <- add(a: return "escaped", b: _)
  return Integer.toString(g(1))
end function
```
`return` の位置の型は引数 `a` の型 `Integer` とする。 -/
private def makeWith (call : Expr) (ty : Ty) (use : Expr) : CheckTables.Materials :=
  program [("make", nullary strTy
    (.bind .bind ty call (.last (.returnE strTy (toStringCall use)))))]

private def escaped : Expr := .returnE intTy (.literal (.string "escaped"))

private def returnInHole : CheckTables.Materials := makeWith (holeRight escaped) (madeTy "b") (applyOne 0)

/-- (2) `try`。golden の `todo178-placeholder-try-error.bnt` と同じ意味である。
```
function probe() -> Option[Integer]
  bind f <- add(a: try Option.None, b: _)
  bind _ <- Integer.toString(f(1))
  return Option.Some(1)
end function
```
`try` の持つ戻り値の型引数は、囲む関数 `probe` の戻り値 `Option[Integer]` の `[Integer]` とする。 -/
private def probeWith (call : Expr) (ty : Ty) (next : Expr) : CheckTables.Materials :=
  program [("probe", nullary optionTy
    (.bind .bind ty call (.discard next
      (.last (.returnE optionTy (.conCall "Option.Some" [intTy] (.cons (int 1) .nil)))))))]

private def tried : Expr := .tryOption [intTy] "Option.Some" "Option.None" (.nullCon "Option.None" [intTy])

private def tryInHole : CheckTables.Materials :=
  probeWith (holeRight tried) (madeTy "b") (toStringCall (applyOne 0))

/-- (3) `resume`。golden の `todo178-placeholder-resume-error.bnt` の二つの関数と同じ意味である。
```
function first() -> Integer
  return handle ask() + 2 with
    case ask() ->
      bind f <- add(a: resume(10), b: _)
      f(1)
  end handle
end function
```
`second` は `add(a: _, b: resume(10))` とする。節の局所の番号 0 が継続である。 -/
private def handled (clause : Block) : Expr :=
  .handleE (.last (.binary .add intTy (.call (.opName "Ask.ask" []) [] [] .nil) (int 2)))
    (.cons (.user "Ask.ask") 0 0 clause .nil)

private def resumed : Expr := .resume 0 (int 10)

private def handlerWith (name : String) (clause : Block) : CheckTables.Materials :=
  program [(name, nullary intTy (.last (.returnE intTy (handled clause))))]

private def resumeInHole (left : Bool) : CheckTables.Materials :=
  handlerWith (if left then "second" else "first")
    (.bind .bind (madeTy (if left then "a" else "b")) (if left then holeLeft resumed else holeRight resumed)
      (.last (applyOne 0)))

/-! ## 受理する近い形 -/

/-- `return` を `_` の無い呼出しの引数に置く。`return` は `make` から戻る。 -/
private def returnInCall : CheckTables.Materials := makeWith (fullAdd escaped (int 2)) intTy (.local 0)

/-- `_` を持つ呼出しの引数の中の `return 5`。作った関数の戻り値の型 `Integer` に合うので受理する。`return` の値は
作った関数の戻り値の型で検査し、囲む関数 `make` の `String` では検査しない。 -/
private def returnIntegerInHole : CheckTables.Materials :=
  makeWith (holeRight (.returnE intTy (int 5))) (madeTy "b") (applyOne 0)

/-- `try` を `_` の無い呼出しの引数に置く。`try` は `probe` から戻る。 -/
private def tryInCall : CheckTables.Materials := probeWith (fullAdd tried (int 2)) intTy (toStringCall (.local 0))

/-- `resume` を `_` の無い呼出しの引数に置く。節の直下の呼出しなので、継続を使える。 -/
private def resumeInCall (left : Bool) : CheckTables.Materials :=
  handlerWith (if left then "second" else "first")
    (.bind .bind intTy (if left then fullAdd (int 2) resumed else fullAdd resumed (int 2)) (.last (.local 0)))

/-- `_` を持つ呼出しに普通の値を置く。三形と同じ宣言・個数・型で受理する。 -/
private def plainInHole : CheckTables.Materials := makeWith (holeRight (int 10)) (madeTy "b") (applyOne 0)

/-- `try` の形 `probe` の中で、`_` を持つ呼出しに普通の値を置く。`try` を除いた同じ本体を受理するので、
`tryInHole` の拒否は `_` でない引数の中の `try` による。 -/
private def plainInProbe : CheckTables.Materials :=
  probeWith (holeRight (int 10)) (madeTy "b") (toStringCall (applyOne 0))

/-! ## 実入口 -/

private def input (m : CheckTables.Materials) : Check.Input := m.input {
  D := m.declarations, builtinSource := .custom builtins, opPrim := select,
  formation := {atoms := [.name "Ask" (.fixed .top)], ctors := fun _ => []},
  admitsDec := fun _ _ _ => true, proofSteps := 100 }

private def required : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

private def entry (m : CheckTables.Materials) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (input m) required m.program

/-- 受理されるか。 -/
private def accepts (m : CheckTables.Materials) : Bool := (entry m).toBool

/-- 型検査の `rejected` で、位置 `path` と理由 `reason` の誤りとして拒否されるか（予算不足の `unknown` と被覆の段の
拒否は数えない）。 -/
private def rejectsAt (m : CheckTables.Materials) (path : List Nat) (reason : String) : Bool :=
  match entry m with
  | .error (.typing error) => error == { path, reason, kind := .rejected }
  | _ => false

private def rejectedAt (path : List Nat) (reason : String) : Except CheckAccept.EntryError Unit :=
  .error (.typing { path, reason, kind := .rejected })

/-! ## 拒否の位置と理由

`return` と `try` は、推論が成功した後の義務の再検査で拒否する（理由 `type or certificate check failed`）。位置は
関数 `make`・`probe`（材料の定義の 1 番目）の本体 `[0, 1, 1]` である。`resume` は、継続を隠した文脈で
`resume` の継続の番号を読む所で拒否する（理由 `continuation is missing or hidden`）。位置は節の本体の束縛の式の、
`_` でない引数の `resume` である。 -/

/-- (1) `_` を持つ呼出しの引数の中の `return "escaped"` は、作った関数の戻り値の型 `Integer` で検査して拒否する。 -/
theorem return_in_placeholder_rejected :
    CheckAccept.checkProgramAccepted (input returnInHole) required returnInHole.program =
      rejectedAt [0, 1, 1] "type or certificate check failed" := by
  cbv

/-- (2) `_` を持つ呼出しの引数の中の `try Option.None` は、作った関数が Option を返さないので拒否する。 -/
theorem try_in_placeholder_rejected :
    CheckAccept.checkProgramAccepted (input tryInHole) required tryInHole.program =
      rejectedAt [0, 1, 1] "type or certificate check failed" := by
  cbv

/-- (3) `_` を持つ呼出しの引数の中の `resume(10)` は、`_` が右（`first`）でも左（`second`）でも拒否する。 -/
theorem resume_in_placeholder_rejected :
    CheckAccept.checkProgramAccepted (input (resumeInHole false)) required (resumeInHole false).program =
      rejectedAt [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] "continuation is missing or hidden" ∧
    CheckAccept.checkProgramAccepted (input (resumeInHole true)) required (resumeInHole true).program =
      rejectedAt [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0] "continuation is missing or hidden" := by
  constructor <;> cbv

/-- 対照: 同じ引数を `_` の無い呼出しに置いた形、`_` を持つ呼出しに `return 5` と普通の値を置いた形（`make` と
`probe` の本体）は受理する。拒否は、`_` でない引数の中の三形に限る。 -/
theorem placeholder_controls_accepted :
    CheckAccept.checkProgramAccepted (input returnInCall) required returnInCall.program = .ok () ∧
    CheckAccept.checkProgramAccepted (input returnIntegerInHole) required returnIntegerInHole.program = .ok () ∧
    CheckAccept.checkProgramAccepted (input tryInCall) required tryInCall.program = .ok () ∧
    CheckAccept.checkProgramAccepted (input (resumeInCall false)) required (resumeInCall false).program = .ok () ∧
    CheckAccept.checkProgramAccepted (input (resumeInCall true)) required (resumeInCall true).program = .ok () ∧
    CheckAccept.checkProgramAccepted (input plainInHole) required plainInHole.program = .ok () ∧
    CheckAccept.checkProgramAccepted (input plainInProbe) required plainInProbe.program = .ok () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

/-! ## コンパイルした検査器での実行

同じ事実を、コンパイルした検査器を実行して確かめる。上の定理は `cbv` が検査器の等式の補題で書き換えて示し、
カーネルが検査する。`#guard` は実行の結果だけを確かめ、定理を残さない。 -/

#guard rejectsAt returnInHole [0, 1, 1] "type or certificate check failed"
#guard rejectsAt tryInHole [0, 1, 1] "type or certificate check failed"
#guard rejectsAt (resumeInHole false) [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] "continuation is missing or hidden"
#guard rejectsAt (resumeInHole true) [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0] "continuation is missing or hidden"
#guard accepts returnInCall && accepts returnIntegerInHole && accepts tryInCall &&
  accepts (resumeInCall false) && accepts (resumeInCall true) && accepts plainInHole && accepts plainInProbe

/-! ## 入力の判定と組み込みの表

実入口の健全性の定理の前提 `Check.Input.Sound` のうち、入力の判定と組み込みの表の対応の二つの欄を示す。充足の
判定は既定の値（常に偽）なので健全である。許容の判定は常に真を返すが、表の二つの署名の許容はどちらも常に
成り立つので健全である。 -/

private theorem input_sat_sound (m : CheckTables.Materials) :
    CheckArguments.SatSound (input m).B (input m).satDec := by
  intro C a p h
  cases h

private theorem input_admits_sound (m : CheckTables.Materials) :
    CheckArguments.AdmitsSound (input m).formation.atoms (input m).B (input m).admitsDec := by
  intro b signature C ts h _ _
  change (if b = "%Integer.add" then some addSignature
    else if b = "Integer.toString" then some toStringSignature else none) = some signature at h
  split at h
  · cases h; trivial
  · split at h
    · cases h; trivial
    · cases h

end Benitoite.Release.Refinement.Surface.PlaceholderControlEntryExamples
