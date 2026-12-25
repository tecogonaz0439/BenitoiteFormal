import Benitoite.Release.Refinement.Surface.Monad2Examples
import Benitoite.Release.Refinement.Surface.CheckAccept

/-! # 二引数の型構成子のクラスのプログラムを、篩付きの表層の検査器の実入口が受理する

`Monad2Examples` のプログラム（三つの二引数のクラス `Functor2`・`Applicative2`・`Monad2`、二つの data 型 `Result`・
`UserResult` へのそれぞれ三つ、合わせて六つの実装、汎用の関数 `genericMap`）を、篩付きの表層の検査器の実入口
`CheckAccept.checkProgramAccepted` が受理することを証明の中で示す。`Monad2Examples` は表層の型付けの導出を直接
与えるが、検査器がこのプログラムを受理することは述べない。

検査器の定義の形は変えない。値の実引数の推論 `CheckInfer.inferArg` は整礎再帰で定義されており、定義の展開による
証明（`rfl`・`with_unfolding_all rfl`・`decide +kernel`）は整礎再帰の展開で止まる。`cbv` は定義の等式の補題で
書き換えて評価するので、整礎再帰の関数も展開でき、カーネルがその書き換えの証明を検査する（docs/todo の TODO-331）。 -/
namespace Benitoite.Release.Refinement.Surface.Monad2CheckedExamples
open Monad2Examples

/-- 六つの実装の名前。 -/
private def implNames : List String :=
  [functorName "Result", applicativeName "Result", monadName "Result",
    functorName "UserResult", applicativeName "UserResult", monadName "UserResult"]

/-- メソッドの値の引数の実名（宣言の `names` と同じ）。 -/
private def paramNames : String → String → List String := fun _ m =>
  if m = "map" then mapSig.names else if m = "pure" then pureSig.names
  else if m = "apply" then applySig.names else if m = "flatMap" then flatMapSig.names else []

/-- プログラム自身の宣言の表と、宣言と本体に現れる名前の全一覧を持つ検査の入力。組み込みの表は空である。 -/
private def input : Check.Input where
  D := program.declarations
  builtinSource := .custom builtins
  opPrim := op
  formation := { atoms := [.rho 0], ctors := ctors }
  satDec := fun _ _ _ => true
  admitsDec := fun _ _ _ => true
  proofSteps := 100
  defs := ["genericMap"]
  impls := implNames
  methods := ["map", "pure", "apply", "flatMap"]
  supers := ["Functor2", "Applicative2"]
  ctorNames := (consOf "Result" ++ consOf "UserResult").map Prod.fst
  methodParamNames := paramNames

/-- 必須の範囲の判定を持たない受理の入力。 -/
private def required : CheckAccept.AcceptInput := {
  ok := "Ok", rules := fun _ => none, limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩,
  methodKey := fun i m => i ++ "." ++ m }

/-- 実入口は、六つの実装の四つのメソッドの本体（照合の入れ子と値の頭の呼出し）と汎用の関数を型検査し、受理する。 -/
theorem program_checked : CheckAccept.checkProgramAccepted input required program = .ok () := by
  cbv

end Benitoite.Release.Refinement.Surface.Monad2CheckedExamples
