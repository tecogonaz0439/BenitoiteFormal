import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # record の構築と更新の位置の例

record の構築の位置の条件 `RecordBuildPositionsOk`（値の数と同じ数で、全ての欄をちょうど一度書く）と、更新の位置の
条件 `RecordUpdatePositionsOk`（空でない、重複しない、欄の数より小さい、値の数と同じ数）を、規則の前提の述語と、交換を
通らない内部の入口（型付け `CheckTables.checkProgram` と実入口 `CheckAccept.checkProgramAccepted`）で照らす。欄に `Unit`
を持つ構成子では、前は既定の `()` で欄を補えたので、書き漏れ・重複・範囲の外・値の過不足が型付けを通り得た。
入力の作りは `RecordPositionExamples` と同じである。
-/
namespace Benitoite.Release.Refinement.Surface.RecordBuildPositionExamples
open CheckTables InternalContracts Check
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
private theorem add_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.add.refined" =
      some StandardModel.Primitive.p447.signature := rfl
private theorem eq_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.equal.refined" =
      some StandardModel.Primitive.p468.signature := rfl
private theorem characters_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.charactersIn" =
      some (PredicateResponse.API.signature .characters) := rfl
private theorem isPattern_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.isPattern" = some StandardModel.Primitive.p506.signature := rfl
private theorem matches_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.matches" = some StandardModel.Primitive.p507.signature := rfl
/-- 準備が内部の述語の呼出しの候補を引く表（`PredicateCalls.apiOfName`）に、正規表現の二つの組込みは無い。`cbv` は
表の文字列のリテラルとの照合に外れるごとに文字列の等しさを否定するので、全ての行に外れる名前の評価は重い。計算の
結果をこの補題で与える（この二つの名前に対応する行を表に足すと `rfl` が通らなくなる）。 -/
private theorem isPattern_api : PredicateCalls.apiOfName "String.isPattern" = none := rfl
private theorem matches_api : PredicateCalls.apiOfName "String.matches" = none := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] le_lookup lt_lookup add_lookup eq_lookup characters_lookup isPattern_lookup matches_lookup
  StandardModel.length_signature isPattern_api matches_api

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`AndConditionEntryExamples` と同じ形）。 -/
elab "reflect_entry% " label:str "(" e:term ")" : term => do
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

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def unit : Ty := .base .unit
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def strE : Expr := .literal (.string "str")
private def boolE (b : Bool) : Expr := .literal (.boolean b)
private def one (e : Expr) : Exprs := .cons e .nil
private def two (e f : Expr) : Exprs := .cons e (one f)

private def standardKey (name : String) : String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some { composed := some key, .. } => key
  | _ => FunctionNames.publicTarget name

private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (standardKey name)
  pure { tparams := d.tparams, neffs := d.neffs, names := d.names, params := d.params, ret := d.ret, eff := d.eff,
         rangeParams := d.rkinds }

/-! ## 利用者の data

record の宣言を持たない構成子 `RU(a: Integer, b: Unit)`・`RV(a: Unit)`・`RI(a: Integer)`・`RW(inner: RU)`（構築は
`E_Record`、更新は `E_RecordUpdate` を通る）と、record の宣言を持つ `RQ(a: Integer, b: Unit)`・`R2(v: Integer, flag: Boolean)`
（構築は `E_RecordRefined`、更新は `E_RecordUpdateRefined` を通る。全体の篩は truth）。 -/

private def userCons : ConName → Option ConDecl := fun c =>
  if c = "RU" then some ⟨"RU", 0, [int, unit]⟩
  else if c = "RV" then some ⟨"RV", 0, [unit]⟩
  else if c = "RI" then some ⟨"RI", 0, [int]⟩
  else if c = "RQ" then some ⟨"RQ", 0, [int, unit]⟩
  else if c = "R2" then some ⟨"R2", 0, [int, bool]⟩
  else if c = "RW" then some ⟨"RW", 0, [.data "RU" []]⟩
  else none
private def userNames : List String := ["RU", "RV", "RI", "RQ", "R2", "RW"]
private def userCtors : DataName → List ConName := fun d => if d ∈ userNames then [d] else []
private def userInfo : DataName → Option DataVarianceDecl := fun d =>
  if d ∈ userNames then some ⟨0, [], [], []⟩ else none

private def lookup (defs : List (String × Def)) (f : FunName) : Option Def := (defs.find? (·.1 == f)).map (·.2)

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => (userCons c).or ((StandardModel.program []).cons c)
    conFields := fun c => if c = "RU" || c = "RQ" then some ["a", "b"] else if c = "RV" || c = "RI" then some ["a"]
      else if c = "R2" then some ["v", "flag"] else if c = "RW" then some ["inner"] else none
    records := fun c => if c = "RQ" then some ⟨"RQ", 0, [("a", int), ("b", unit)]⟩
      else if c = "R2" then some ⟨"R2", 0, [("v", int), ("flag", bool)]⟩ else none
    dataConstructors := fun name => match userCtors name with
      | [] => (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
      | cs => cs
    dataInfo := fun d => (userInfo d).or ((StandardModel.program []).dataInfo d)
    reflectNames := [] }

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => (name == "%Integer.lessOrEqual.refined" && ts.isEmpty) ||
    (name == "%Integer.less.refined" && ts.isEmpty) || (name == "%Integer.add.refined" && ts.isEmpty) ||
    (name == "%Integer.equal.refined" && ts.length == 1) || (name == "List.length" && ts.length == 1) ||
    (name == "String.charactersIn" && ts.isEmpty) || (name == "String.isPattern" && ts.isEmpty) ||
    (name == "String.matches" && ts.isEmpty)
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual.refined", [])
    | .binary .lt, .base .integer => some ("%Integer.less.refined", [])
    | .binary .add, .base .integer => some ("%Integer.add.refined", [])
    | .binary .eq, .base .integer => some ("%Integer.equal.refined", [int])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst
  dataNames := userNames
  ctorNames := userNames
  reflectMeasures := fun _ => none

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

private def typed (defs : List (String × Def)) : Bool :=
  (CheckTables.checkProgram (input defs) (source defs)).toBool
private def accepted (defs : List (String × Def)) : Bool :=
  (CheckAccept.checkProgramAccepted (input defs) accept (source defs)).toBool

/-- `f(x: param) -> r { e }`。`opened` なら範囲パラメータを一つ持ち、開いた検査器（`CheckOpen`）を通る。 -/
private def fdecl (param r : Ty) (e : Expr) (opened : Bool := false) : List (String × Def) :=
  let d : Def :=
    { tparams := [], neffs := 0, names := ["x"], params := [param], ret := r, eff := Eff.empty,
      body := .last e }
  [("f", if opened then { d with rangeParams := [.endpoint] } else d)]
private def ty (c : String) : Ty := .data c []

/-! ## 断る形

どれも規則の前提の述語が偽で、型付けと実入口が断る。比べるために、同じ構成子の正しい形が通ることも確かめる。 -/

-- `Unit` の欄の書き漏れの補い: 位置 `[0, 0]`、値 `[1, "str"]`（二つ目の欄 `b` を既定の `()` で補い、`"str"` を捨てる）。
private def missDefs := fdecl int (ty "RU") (.record "RU" [] [0, 0] (two (lit 1) strE))
-- 構築の範囲の外: 欄 `a: Unit` に位置 `[99]`、値 `[42]`。
private def outDefs := fdecl int (ty "RV") (.record "RV" [] [99] (one (lit 42)))
-- 引数の不足: 位置 `[0, 1]`、値 `[1]`。
private def fewDefs := fdecl int (ty "RU") (.record "RU" [] [0, 1] (one (lit 1)))
-- 引数の過剰: 位置 `[0]`、値 `[1, "str"]`。
private def manyDefs := fdecl int (ty "RI") (.record "RI" [] [0] (two (lit 1) strE))
-- 空の更新、更新の重複、更新の範囲の外。
private def updEmptyDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [] (.local 0) .nil)
private def updDupDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [0, 0] (.local 0) (two (lit 1) strE))
private def updOutDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [2] (.local 0) (one strE))
-- 更新の位置と値の数だけが違う形: 位置 `[0]` に値 0 個と値 2 個。
private def updFewDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [0] (.local 0) .nil)
private def updManyDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [0] (.local 0) (two (lit 1) strE))
-- 更新に記した欄の数だけが宣言と違う形: 共有の判定は真で、規則の `n = cd.args.length` が偽になる。
private def updArityDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 3 [0] (.local 0) (one (lit 1)))
-- 更新する値の中の誤った構築: `r with inner: <位置 [0, 0]・値 [1, "str"] の RU>`。
private def updInnerBadDefs := fdecl (ty "RW") (ty "RW")
  (.recordUpdate "RW" [] 1 [0] (.local 0) (one (.record "RU" [] [0, 0] (two (lit 1) strE))))
-- record の宣言を持つ構成子（`E_RecordRefined`・`E_RecordUpdateRefined`）の誤り。
private def missQDefs := fdecl int (ty "RQ") (.record "RQ" [] [0, 0] (two (lit 1) strE))
private def updDupQDefs := fdecl (ty "RQ") (ty "RQ") (.recordUpdate "RQ" [] 2 [0, 0] (.local 0) (two (lit 1) strE))
-- 開いた検査器の誤り。
private def missOpenDefs := fdecl int (ty "RU") (.record "RU" [] [0, 0] (two (lit 1) strE)) (opened := true)
private def updOutOpenDefs :=
  fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [2] (.local 0) (one strE)) (opened := true)

-- 規則の前提（`E_Record`・`E_RecordRefined` は `cd.args.length` と値の型の数、更新は `n` と値の型の数を渡す）。
example : ¬ RecordBuildPositionsOk 2 [0, 0] 2 := fun h =>
  absurd (h.2.nodup_iff.mpr List.nodup_range) (by decide)
example : ¬ RecordBuildPositionsOk 1 [99] 1 := fun h => by
  have := h.2.symm.subset (List.mem_range.mpr (by decide : 0 < 1))
  simp at this
example : ¬ RecordBuildPositionsOk 2 [0, 1] 1 := fun h => absurd h.1 (by decide)
example : ¬ RecordBuildPositionsOk 1 [0] 2 := fun h => absurd h.1 (by decide)
example : ¬ RecordUpdatePositionsOk 2 [] 0 := by decide
example : ¬ RecordUpdatePositionsOk 2 [0, 0] 2 := by decide
example : ¬ RecordUpdatePositionsOk 2 [2] 1 := by decide
example : ¬ RecordUpdatePositionsOk 2 [0] 0 := by decide
example : ¬ RecordUpdatePositionsOk 2 [0] 2 := by decide
-- 検査器が呼ぶ共有の判定。
#guard !recordBuildPositionsOkB 2 [0, 0] 2
#guard !recordBuildPositionsOkB 1 [99] 1
#guard !recordBuildPositionsOkB 2 [0, 1] 1
#guard !recordBuildPositionsOkB 1 [0] 2
#guard !recordUpdatePositionsOkB 2 [] 0
#guard !recordUpdatePositionsOkB 2 [0, 0] 2
#guard !recordUpdatePositionsOkB 2 [2] 1
#guard !recordUpdatePositionsOkB 2 [0] 0
#guard !recordUpdatePositionsOkB 2 [0] 2
-- 欄の数だけが違う更新では、共有の判定は真である（断るのは規則の `n = cd.args.length` と検査器の同じ判定）。
#guard recordUpdatePositionsOkB 3 [0] 1
-- 前の規則では、`recordFields` の結果の長さは位置の数に等しい。
-- 次の二例では位置の数が宣言の欄の数と合うため、`ValsTys` の長さの条件だけでは誤りを断れない。
#guard (recordFields 2 [0, 0] (boundVars 2) (.const .unit)).length == 2
#guard (recordFields 1 [99] (boundVars 1) (.const .unit)).length == 1
-- 長さは値の数ではなく位置の数に従う: 値が一つでも、位置が二つなら二つ並ぶ。
#guard (recordFields 1 [0] (boundVars 1) (.const .unit)).length == 1
#guard (recordFields 2 [0, 1] (boundVars 1) (.const .unit)).length == 2

#guard reflect_entry% "miss typed" (!typed missDefs)
#guard reflect_entry% "miss accepted" (!accepted missDefs)
#guard reflect_entry% "out typed" (!typed outDefs)
#guard reflect_entry% "out accepted" (!accepted outDefs)
#guard reflect_entry% "few typed" (!typed fewDefs)
#guard reflect_entry% "few accepted" (!accepted fewDefs)
#guard reflect_entry% "many typed" (!typed manyDefs)
#guard reflect_entry% "many accepted" (!accepted manyDefs)
#guard reflect_entry% "update empty typed" (!typed updEmptyDefs)
#guard reflect_entry% "update empty accepted" (!accepted updEmptyDefs)
#guard reflect_entry% "update dup typed" (!typed updDupDefs)
#guard reflect_entry% "update dup accepted" (!accepted updDupDefs)
#guard reflect_entry% "update out typed" (!typed updOutDefs)
#guard reflect_entry% "update out accepted" (!accepted updOutDefs)
#guard reflect_entry% "update few typed" (!typed updFewDefs)
#guard reflect_entry% "update few accepted" (!accepted updFewDefs)
#guard reflect_entry% "update many typed" (!typed updManyDefs)
#guard reflect_entry% "update many accepted" (!accepted updManyDefs)
#guard reflect_entry% "update arity typed" (!typed updArityDefs)
#guard reflect_entry% "update arity accepted" (!accepted updArityDefs)
#guard reflect_entry% "update inner bad typed" (!typed updInnerBadDefs)
#guard reflect_entry% "update inner bad accepted" (!accepted updInnerBadDefs)
#guard reflect_entry% "refined miss typed" (!typed missQDefs)
#guard reflect_entry% "refined miss accepted" (!accepted missQDefs)
#guard reflect_entry% "refined update dup typed" (!typed updDupQDefs)
#guard reflect_entry% "refined update dup accepted" (!accepted updDupQDefs)
#guard reflect_entry% "open miss accepted" (!accepted missOpenDefs)
#guard reflect_entry% "open update out accepted" (!accepted updOutOpenDefs)

/-! ## 通る形

全ての欄を宣言の順に書く構築、書いた順と宣言の順が違う構築、一部の欄の更新、record の宣言を持つ構成子の構築と
更新。 -/

private def okDefs := fdecl int (ty "RU") (.record "RU" [] [0, 1] (two (lit 1) .unit))
private def swapDefs := fdecl int (ty "RU") (.record "RU" [] [1, 0] (two .unit (lit 1)))
private def swap2Defs := fdecl int (ty "R2") (.record "R2" [] [1, 0] (two (boolE true) (lit 1)))
private def updDefs := fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [0] (.local 0) (one (lit 5)))
private def upd2Defs := fdecl (ty "R2") (ty "R2") (.recordUpdate "R2" [] 2 [1] (.local 0) (one (boolE false)))
private def okQDefs := fdecl int (ty "RQ") (.record "RQ" [] [1, 0] (two .unit (lit 1)))
private def okOpenDefs := fdecl int (ty "RU") (.record "RU" [] [1, 0] (two .unit (lit 1))) (opened := true)
-- 更新する値の中の正しい構築: `r with inner: RU(a: 1, b: ())`。
private def updInnerDefs := fdecl (ty "RW") (ty "RW")
  (.recordUpdate "RW" [] 1 [0] (.local 0) (one (.record "RU" [] [0, 1] (two (lit 1) .unit))))
private def updOpenDefs :=
  fdecl (ty "RU") (ty "RU") (.recordUpdate "RU" [] 2 [0] (.local 0) (one (lit 5))) (opened := true)

example : RecordBuildPositionsOk 2 [1, 0] 2 := ⟨rfl, List.Perm.swap 0 1 []⟩
example : RecordBuildPositionsOk 2 [0, 1] 2 := ⟨rfl, List.Perm.refl _⟩
example : RecordBuildPositionsOk 1 [0] 1 := ⟨rfl, List.Perm.refl _⟩
example : RecordUpdatePositionsOk 2 [0] 1 := by decide
example : RecordUpdatePositionsOk 2 [1] 1 := by decide
example : RecordUpdatePositionsOk 1 [0] 1 := by decide
#guard recordBuildPositionsOkB 2 [1, 0] 2
#guard recordBuildPositionsOkB 2 [0, 1] 2
#guard recordUpdatePositionsOkB 2 [0] 1
-- 新しい前提から、書いた値の数が宣言の欄の数に等しいことが導ける。
example {positions : List Nat} {count : Nat} (h : RecordBuildPositionsOk 3 positions count) : count = 3 :=
  h.count_eq

#guard reflect_entry% "ok typed" (typed okDefs)
#guard reflect_entry% "ok accepted" (accepted okDefs)
#guard reflect_entry% "swap typed" (typed swapDefs)
#guard reflect_entry% "swap accepted" (accepted swapDefs)
#guard reflect_entry% "swap2 typed" (typed swap2Defs)
#guard reflect_entry% "swap2 accepted" (accepted swap2Defs)
#guard reflect_entry% "update typed" (typed updDefs)
#guard reflect_entry% "update accepted" (accepted updDefs)
#guard reflect_entry% "update2 typed" (typed upd2Defs)
#guard reflect_entry% "update2 accepted" (accepted upd2Defs)
#guard reflect_entry% "refined ok typed" (typed okQDefs)
#guard reflect_entry% "refined ok accepted" (accepted okQDefs)
#guard reflect_entry% "open ok accepted" (accepted okOpenDefs)
#guard reflect_entry% "open update accepted" (accepted updOpenDefs)
#guard reflect_entry% "update inner typed" (typed updInnerDefs)
#guard reflect_entry% "update inner accepted" (accepted updInnerDefs)

end
end Benitoite.Release.Refinement.Surface.RecordBuildPositionExamples
