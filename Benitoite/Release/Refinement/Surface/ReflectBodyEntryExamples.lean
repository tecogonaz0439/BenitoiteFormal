import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 本体から定義の表への写しの実入口の例

標準の組込みを使う実入口の入力で、本物の型付けの案内（`Program.reflectGuideFor?`）から定義の表
（`Program.reflectDefs`）を作り、表の節と停止の義務の中身を照らす。型付け（`CheckTables.checkProgram`）、宣言の検査と
網羅（`Program.reflectEntryOk`）、実入口 `CheckAccept.checkProgramAccepted` も確かめる。入力の作りは
`AndConditionEntryExamples` と同じである（標準の宣言表、組込みの署名を cbv で引く補題）。利用者の data は入力の構成子と
data の情報に足す。
-/
namespace Benitoite.Release.Refinement.Surface.ReflectBodyEntryExamples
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
private theorem add8_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer8.add" =
      some StandardModel.Primitive.p066.signature := rfl
private theorem neg8_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer8.negate" =
      some StandardModel.Primitive.p074.signature := rfl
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
attribute [local cbv_eval] le_lookup lt_lookup add_lookup add8_lookup neg8_lookup eq_lookup characters_lookup isPattern_lookup matches_lookup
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
private def str : Ty := .base .string
private def ints : Ty := .list int
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def one (e : Expr) : Exprs := .cons e .nil

private def standardKey (name : String) : String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some { composed := some key, .. } => key
  | _ => FunctionNames.publicTarget name

private def standardDecl (name : String) : Option FunDecl := do
  let d ← (StandardModel.program []).defs (standardKey name)
  pure { tparams := d.tparams, neffs := d.neffs, names := d.names, params := d.params, ret := d.ret, eff := d.eff,
         rangeParams := d.rkinds }

/-! ## 利用者の data

`Pair(Integer, Boolean)`、`PI(Integer, Integer)`、`Box<A>(A)`、record `R(v: Integer)`・`R2(v: Integer, flag: Boolean)`・
`RS(name: String)`・`RW(inner: RS)`（欄の参照の関数 `v`・`name`・`inner`）、`Sh` の構成子 `Sh.A`・`Sh.B`（判定の関数 `Sh.isA`）。 -/

private def userCons : ConName → Option ConDecl := fun c =>
  if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩
  else if c = "PI" then some ⟨"PI", 0, [int, int]⟩
  else if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩
  else if c = "R" then some ⟨"R", 0, [int]⟩
  else if c = "R2" then some ⟨"R2", 0, [int, bool]⟩
  else if c = "RS" then some ⟨"RS", 0, [str]⟩
  else if c = "RW" then some ⟨"RW", 0, [.data "RS" []]⟩
  else if c = "Sh.A" then some ⟨"Sh", 0, []⟩
  else if c = "Sh.B" then some ⟨"Sh", 0, []⟩
  else none
private def userCtors : DataName → List ConName := fun d =>
  if d = "Pair" then ["Pair"] else if d = "PI" then ["PI"] else if d = "Box" then ["Box"] else if d = "R" then ["R"]
  else if d = "R2" then ["R2"] else if d = "RS" then ["RS"] else if d = "RW" then ["RW"] else if d = "Sh" then ["Sh.A", "Sh.B"]
  else []
private def userInfo : DataName → Option DataVarianceDecl := fun d =>
  if d = "Box" then some ⟨1, [.covariant], [], []⟩
  else if d = "Pair" || d = "PI" || d = "R" || d = "R2" || d = "RS" || d = "RW" || d = "Sh" then some ⟨0, [], [], []⟩
  else none
private def userData : List DataName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "Sh"]
private def userCtorNames : List ConName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "Sh.A", "Sh.B"]

private def lookup (defs : List (String × Def)) (f : FunName) : Option Def := (defs.find? (·.1 == f)).map (·.2)

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => (userCons c).or ((StandardModel.program []).cons c)
    conFields := fun c => if c = "R" then some ["v"] else if c = "R2" then some ["v", "flag"]
      else if c = "RS" then some ["name"] else if c = "RW" then some ["inner"] else none
    records := fun c => if c = "R" then some ⟨"R", 0, [("v", int)]⟩
      else if c = "R2" then some ⟨"R2", 0, [("v", int), ("flag", bool)]⟩
      else if c = "RS" then some ⟨"RS", 0, [("name", str)]⟩
      else if c = "RW" then some ⟨"RW", 0, [("inner", .data "RS" [])]⟩ else none
    accessors := fun f => if f = "v" then some ("R", 0) else if f = "name" then some ("RS", 0)
      else if f = "inner" then some ("RW", 0) else none
    testers := fun f => if f = "Sh.isA" then some "Sh.A" else none
    dataConstructors := fun name => match userCtors name with
      | [] => (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
      | cs => cs
    dataInfo := fun d => (userInfo d).or ((StandardModel.program []).dataInfo d)
    reflectNames := defs.map Prod.fst }

private def testerDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "Sh" []], ret := bool, eff := Eff.empty }
private def accessorDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "R" []], ret := int, eff := Eff.empty }
private def nameDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "RS" []], ret := str, eff := Eff.empty }
private def innerDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "RW" []], ret := .data "RS" [], eff := Eff.empty }

private def input (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) :
    Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or
      (if name = "Sh.isA" then some testerDecl else if name = "v" then some accessorDecl
        else if name = "name" then some nameDecl else if name = "inner" then some innerDecl else standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => (name == "%Integer.lessOrEqual.refined" && ts.isEmpty) ||
    (name == "%Integer.less.refined" && ts.isEmpty) || (name == "%Integer.add.refined" && ts.isEmpty) ||
    (name == "%Integer.equal.refined" && ts.length == 1) || (name == "List.length" && ts.length == 1) ||
    (name == "String.charactersIn" && ts.isEmpty) || (name == "String.isPattern" && ts.isEmpty) ||
    (name == "String.matches" && ts.isEmpty) || (name == "%Integer8.add" && ts.isEmpty) ||
    (name == "%Integer8.negate" && ts.isEmpty)
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual.refined", [])
    | .binary .lt, .base .integer => some ("%Integer.less.refined", [])
    | .binary .add, .base .integer => some ("%Integer.add.refined", [])
    | .binary .eq, .base .integer => some ("%Integer.equal.refined", [int])
    | .binary .add, .base .integer8 => some ("%Integer8.add", [])
    | .neg, .base .integer8 => some ("%Integer8.negate", [])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst
  dataNames := userData
  ctorNames := userCtorNames
  reflectMeasures := choice

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

private def rdecl (name : String) (param ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := Eff.empty, reflect := some {},
    body := body }
private def rdecl2 (a b : String) (pa pb r : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := [a, b], params := [pa, pb], ret := r, eff := Eff.empty, reflect := some {},
    body := body }
private def ret (a : Ty) (e : Expr) : Block := .last (.returnE a e)

private def typed (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Bool :=
  (CheckTables.checkProgram (input defs choice) (source defs)).toBool
private def entryOk (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Bool :=
  (source defs).reflectEntryOk (input defs choice)
private def accepted (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Bool :=
  (CheckAccept.checkProgramAccepted (input defs choice) accept (source defs)).toBool
private def rowOf (defs : List (String × Def)) (f : FunName)
    (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Option LogicDef :=
  ((source defs).reflectDefs (input defs choice)).lookup f
private def clausesOf (defs : List (String × Def)) (f : FunName)
    (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Option (List LogicClause) :=
  (rowOf defs f choice).map (·.clauses)

/-! ## 本体の形 -/

private def bLocal : Def := rdecl "n" int int (ret int (.local 0))
private def bIf : Def := rdecl "n" int int (ret int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0)) (.last (.local 0))))
private def bCmp : Def := rdecl "n" int bool (ret bool (.binary .lt int (.local 0) (lit 0)))
private def bAdd : Def := rdecl "n" int int (ret int (.binary .add int (.local 0) (lit 1)))
private def bCall : Def := rdecl "n" int int (ret int (.call (.funName "fLocal" [] []) [some "n"] [0] (one (.local 0))))
private def bBind : Def := rdecl "n" int int (.bind .bind int (.local 0) (ret int (.local 0)))
private def bAnd : Def := rdecl "n" int bool (ret bool (.and (.binary .le int (lit 0) (.local 0)) (.binary .lt int (.local 0) (lit 9))))
private def bElseIf : Def := rdecl "n" int int (ret int (.elseIf (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
  (.ite (.binary .le int (.local 0) (lit 5)) (.last (lit 1)) (.last (lit 2)))))
private def bOr : Def := rdecl "n" int bool (ret bool (.or (.binary .lt int (.local 0) (lit 0)) (.binary .lt int (lit 9) (.local 0))))
private def bNot : Def := rdecl "n" int bool (ret bool (.not (.binary .lt int (.local 0) (lit 0))))
private def bPipe : Def := rdecl "n" int int (ret int (.pipe (.local 0) (.funName "fLocal" [] [])))
private def bList : Def := rdecl "n" int ints (ret ints (.list int (.cons (.local 0) (one (lit 1)))))
/-- `match xs with case [] => 0 case [x, ..rest] => x end match`（腕の中で `rest` が 0、`x` が 1、照合する値が 2）。 -/
private def bMatchList : Def := rdecl "xs" ints int (ret int (.matchE int (.local 0)
  (.cons [⟨.list [] none [], []⟩] none (.last (lit 0))
    (.cons [⟨.list [.var] (some .bind) [], [0, 1]⟩] none (.last (.local 1)) .nil))))
private def bCallCond : Def := rdecl "n" int int (ret int (.ite (.binary .le int (.call (.funName "fLocal" [] []) [some "n"] [0] (one (.local 0))) (lit 0)) (.last (lit 0)) (.last (lit 1))))
/-- `return List.length(xs)`（組込みの引数の名前は `xs`）。 -/
private def bLen : Def := rdecl "xs" ints int (ret int (.call (.primName "List.length" [int] [] []) [some "xs"] [0] (one (.local 0))))

private def one1 (d : Def) : List (String × Def) := [("f", d)]
private def withLocal (d : Def) : List (String × Def) := [("fLocal", bLocal), ("f", d)]

#guard reflect_entry% "bLocal" (accepted (one1 bLocal) && (rowOf (one1 bLocal) "f").isSome)
#guard reflect_entry% "bCmp" (accepted (one1 bCmp) && (rowOf (one1 bCmp) "f").isSome)
#guard reflect_entry% "bAdd" (accepted (one1 bAdd) && (rowOf (one1 bAdd) "f").isSome)

/-- 固定幅の整数の加算と符号の反転は型付けに通り、整数の項に写る（`Integer8` の値の sort は整数）。 -/
private def i8 : Ty := .base .integer8
private def bAdd8 : Def := rdecl2 "a" "b" i8 i8 i8 (ret i8 (.binary .add i8 (.local 1) (.local 0)))
private def bNeg8 : Def := rdecl "n" i8 i8 (ret i8 (.neg i8 (.local 0)))
#guard reflect_entry% "bAdd8" (typed (one1 bAdd8) && entryOk (one1 bAdd8) && match clausesOf (one1 bAdd8) "f" with
  | some [⟨.truth, .add (.var 1) (.var 0)⟩] => true
  | _ => false)
#guard reflect_entry% "bNeg8" (typed (one1 bNeg8) && entryOk (one1 bNeg8) && match clausesOf (one1 bNeg8) "f" with
  | some [⟨.truth, .neg (.var 0)⟩] => true
  | _ => false)
#guard reflect_entry% "bCall" (accepted (withLocal bCall) && (rowOf (withLocal bCall) "f").isSome)
#guard reflect_entry% "bElseIf" (accepted (one1 bElseIf) && (rowOf (one1 bElseIf) "f").isSome)
#guard reflect_entry% "bOr" (accepted (one1 bOr) && (rowOf (one1 bOr) "f").isSome)
#guard reflect_entry% "bNot" (accepted (one1 bNot) && (rowOf (one1 bNot) "f").isSome)
#guard reflect_entry% "bPipe" (accepted (withLocal bPipe) && match clausesOf (withLocal bPipe) "f" with
  | some [⟨.truth, .app (.defined "fLocal") _ [some (.var 0)]⟩] => true
  | _ => false)
#guard reflect_entry% "bList" (accepted (one1 bList) && (rowOf (one1 bList) "f").isSome)
#guard reflect_entry% "bCallCond" (accepted (withLocal bCallCond) && match clausesOf (withLocal bCallCond) "f" with
  | some [⟨.le (.app (.defined "fLocal") _ [some (.var 0)]) (.integer 0), .integer 0⟩,
      ⟨.not (.le (.app (.defined "fLocal") _ [some (.var 0)]) (.integer 0)), .integer 1⟩] => true
  | _ => false)

-- 節の中身: `if`、束縛、`and`、リストの `match`、`List.length`。
#guard reflect_entry% "bIf" (accepted (one1 bIf) && match clausesOf (one1 bIf) "f" with
  | some [⟨.le (.var 0) (.integer 0), .integer 0⟩, ⟨.not (.le (.var 0) (.integer 0)), .var 0⟩] => true
  | _ => false)
#guard reflect_entry% "bBind" (accepted (one1 bBind) && match clausesOf (one1 bBind) "f" with
  | some [⟨.truth, .var 0⟩] => true
  | _ => false)
/-- `bind z = n + 1; return z`（束縛した項を読む）。 -/
private def bBind2 : Def := rdecl "n" int int (.bind .bind int (.binary .add int (.local 0) (lit 1)) (ret int (.local 0)))
#guard reflect_entry% "bBind2" (accepted (one1 bBind2) && match clausesOf (one1 bBind2) "f" with
  | some [⟨.truth, .add (.var 0) (.integer 1)⟩] => true
  | _ => false)
#guard reflect_entry% "bAnd" (accepted (one1 bAnd) && match clausesOf (one1 bAnd) "f" with
  | some [⟨.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (.integer 9)), .boolean true⟩,
      ⟨.not (.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (.integer 9))), .boolean false⟩] => true
  | _ => false)
#guard reflect_entry% "bMatchList" (accepted (one1 bMatchList) && match clausesOf (one1 bMatchList) "f" with
  | some [⟨.eq (.measure .listLength (.var 0)) (.integer 0), .integer 0⟩,
      ⟨.and (.not (.eq (.measure .listLength (.var 0)) (.integer 0))) (.le (.integer 1) (.measure .listLength (.var 0))),
        .app (.builtin .listAt) sig [some (.var 0), some (.integer 0)]⟩] => sig == listAtSig .integer
  | _ => false)
#guard reflect_entry% "bLen" (accepted (one1 bLen) && match clausesOf (one1 bLen) "f" with
  | some [⟨.truth, .measure .listLength (.var 0)⟩] => true
  | _ => false)

/-! ## `match` の腕の局所

型付けは腕の前に照合する値を局所に一つ積む（`Γ.extend se.type`）。写しも同じ番号で外側の変数を読む。 -/

/-- `pick(x: Integer, y: Integer)` の `return match x with case _ => <腕> end match`（腕の中で照合する値が 0、`y` が 1、`x` が 2）。 -/
private def pick (arm : Expr) : Def := rdecl2 "x" "y" int int int (ret int (.matchE int (.local 1)
  (.cons [⟨.wild, []⟩] none (.last arm) .nil)))
#guard reflect_entry% "pick y" (accepted (one1 (pick (.local 1))) && match clausesOf (one1 (pick (.local 1))) "f" with
  | some [⟨.truth, .var 0⟩] => true
  | _ => false)
#guard reflect_entry% "pick x" (accepted (one1 (pick (.local 2))) && match clausesOf (one1 (pick (.local 2))) "f" with
  | some [⟨.truth, .var 1⟩] => true
  | _ => false)

/-- `loop(x: Integer, n: Integer)` の `return match x with case _ => loop(x: 0, n: n) end match`（処理系の選択は `n`）。 -/
private def loopDef : Def := rdecl2 "x" "n" int int int (ret int (.matchE int (.local 1)
  (.cons [⟨.wild, []⟩] none
    (.last (.call (.funName "f" [] []) [some "x", some "n"] [0, 1] (.cons (lit 0) (.cons (.local 1) .nil)))) .nil)))
private def loopChoice : FunName → Option DefaultMeasureChoice := fun _ => some (.integerArg 1)
#guard reflect_entry% "loop" (typed (one1 loopDef) loopChoice && entryOk (one1 loopDef) loopChoice &&
  match rowOf (one1 loopDef) "f" loopChoice with
  | some { obligations := [{ callee := "f", arguments := [some (.integer 0), some (.var 0)], .. }], .. } => true
  | _ => false)
-- 行の measure・義務の経路と型引数・節（節と義務は同じ引数の呼出し）。停止の証明書の検査はまだつながないので、実入口は
-- 受理する。
#guard reflect_entry% "loop accepted" (accepted (one1 loopDef) loopChoice)
#guard reflect_entry% "loop row" (match rowOf (one1 loopDef) "f" loopChoice with
  | some r => match r.measure, r.obligations, r.clauses with
    | .metric (.var 0), [{ callee := "f", arguments := [some (.integer 0), some (.var 0)], path := [], typeArgs := [] }],
        [⟨.truth, .app (.defined "f") _ [some (.integer 0), some (.var 0)]⟩] => true
    | _, _, _ => false
  | none => false)

/-- `addY(p: PI, y: Integer)` の `return match p with case PI(a, _) => a + y end match`（腕の中で `a` が 0、`y` が 2）。 -/
private def addY : Def := rdecl2 "p" "y" (.data "PI" []) int int (ret int (.matchE int (.local 1)
  (.cons [⟨.con none "PI" [.var, .wild], [0]⟩] none (.last (.binary .add int (.local 0) (.local 2))) .nil)))
#guard reflect_entry% "addY" (accepted (one1 addY) && match clausesOf (one1 addY) "f" with
  | some [⟨.constructorIs (.var 1) "PI", .add (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.var 0)⟩] => true
  | _ => false)

/-- guard から外側の変数を読む腕: `match x with case _ if y < 0 => y case _ => x end match`。 -/
private def guardOuter : Def := rdecl2 "x" "y" int int int (ret int (.matchE int (.local 1)
  (.cons [⟨.wild, []⟩] (some (.binary .lt int (.local 1) (lit 0))) (.last (.local 1))
    (.cons [⟨.wild, []⟩] none (.last (.local 2)) .nil))))
#guard reflect_entry% "guardOuter" (accepted (one1 guardOuter) && match clausesOf (one1 guardOuter) "f" with
  | some [⟨.lt (.var 0) (.integer 0), .var 0⟩, ⟨.not (.lt (.var 0) (.integer 0)), .var 1⟩] => true
  | _ => false)
/-- 入れ子の `match`: `match x with case _ => match y with case _ => <b> end match end match`（内の腕で `x` が 3、`y` が 2）。 -/
private def nested (b : Expr) : Def := rdecl2 "x" "y" int int int (ret int (.matchE int (.local 1)
  (.cons [⟨.wild, []⟩] none (.last (.matchE int (.local 1) (.cons [⟨.wild, []⟩] none (.last b) .nil))) .nil)))
#guard reflect_entry% "nested x" (accepted (one1 (nested (.local 3))) && match clausesOf (one1 (nested (.local 3))) "f" with
  | some [⟨.truth, .var 1⟩] => true
  | _ => false)
#guard reflect_entry% "nested y" (match clausesOf (one1 (nested (.local 2))) "f" with
  | some [⟨.truth, .var 0⟩] => true
  | _ => false)
/-- 腕の中の束縛: `match x with case _ => bind z = y + 1; z + x end match`。 -/
private def bindArm : Def := rdecl2 "x" "y" int int int (ret int (.matchE int (.local 1)
  (.cons [⟨.wild, []⟩] none
    (.bind .bind int (.binary .add int (.local 1) (lit 1)) (.last (.binary .add int (.local 0) (.local 3)))) .nil)))
#guard reflect_entry% "bindArm" (accepted (one1 bindArm) && match clausesOf (one1 bindArm) "f" with
  | some [⟨.truth, .add (.add (.var 0) (.integer 1)) (.var 1)⟩] => true
  | _ => false)

/-! ## 変数を束縛する複数の選択肢 -/

/-- `case Pair(x, true) | Pair(x, false) => x`。 -/
private def orBind : Def := rdecl "p" (.data "Pair" []) int (ret int (.matchE int (.local 0)
  (.cons [⟨.con none "Pair" [.var, .boolean true], [0]⟩, ⟨.con none "Pair" [.var, .boolean false], [0]⟩] none
    (.last (.local 0)) .nil)))
#guard reflect_entry% "orBind" (accepted (one1 orBind) && match clausesOf (one1 orBind) "f" with
  | some [⟨.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean true)),
        .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩,
      ⟨.and (.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean false)))
          (.not (.and (.constructorIs (.var 0) "Pair") (.compare .boolean .eq (.field ⟨"Pair", "Pair", 1, .boolean⟩ (.var 0)) (.boolean true)))),
        .field ⟨"Pair", "Pair", 0, .integer⟩ (.var 0)⟩] => true
  | _ => false)

/-! ## 多相のリストのパターン -/

/-- `empty<A>(xs: List[A]) -> Boolean` の `return match xs with case [] => true case _ => false end match`。 -/
private def emptyA : Def :=
  { rdecl "xs" (.list (.tvar 0)) bool (ret bool (.matchE bool (.local 0)
      (.cons [⟨.list [] none [], []⟩] none (.last (.literal (.boolean true)))
        (.cons [⟨.wild, []⟩] none (.last (.literal (.boolean false))) .nil)))) with tparams := [TypeCtx.valueParam] }
#guard reflect_entry% "emptyA" (accepted (one1 emptyA) && match clausesOf (one1 emptyA) "f" with
  | some [⟨.eq (.measure .listLength (.var 0)) (.integer 0), .boolean true⟩,
      ⟨.not (.eq (.measure .listLength (.var 0)) (.integer 0)), .boolean false⟩] => true
  | _ => false)

/-! ## record の構成と更新、構成子の判定、`else` の無い `if` -/

/-- `make(n: Integer) -> R` の `return R(v: n)`。 -/
private def makeR : Def := rdecl "n" int (.data "R" []) (ret (.data "R" []) (.record "R" [] [0] (one (.local 0))))
#guard reflect_entry% "makeR" (accepted (one1 makeR) && match clausesOf (one1 makeR) "f" with
  | some [⟨.truth, .dataValue "R" [some (.var 0)]⟩] => true
  | _ => false)
/-- `reset(r: R) -> R` の `return r の v を 0 に替えた record の更新`。 -/
private def resetR : Def := rdecl "r" (.data "R" []) (.data "R" [])
  (ret (.data "R" []) (.recordUpdate "R" [] 1 [0] (.local 0) (one (lit 0))))
#guard reflect_entry% "resetR" (accepted (one1 resetR) && match clausesOf (one1 resetR) "f" with
  | some [⟨.truth, .dataValue "R" [some (.integer 0)]⟩] => true
  | _ => false)
/-- `isA(s: Sh) -> Boolean` の `return Sh.isA(s)`。 -/
private def isADef : Def := rdecl "s" (.data "Sh" []) bool
  (ret bool (.call (.funName "Sh.isA" [] []) [some "value"] [0] (one (.local 0))))
#guard reflect_entry% "isA" (accepted (one1 isADef) && match clausesOf (one1 isADef) "f" with
  | some [⟨.constructorIs (.var 0) "Sh.A", .boolean true⟩, ⟨.not (.constructorIs (.var 0) "Sh.A"), .boolean false⟩] => true
  | _ => false)
/-- `check(n: Integer) -> Unit` の `if n <= 0 then () end if`。 -/
private def ifOnlyDef : Def := rdecl "n" int unit (.last (.ifOnly (.binary .le int (.local 0) (lit 0)) (.last .unit)))
#guard reflect_entry% "ifOnly" (accepted (one1 ifOnlyDef) && match clausesOf (one1 ifOnlyDef) "f" with
  | some [⟨.le (.var 0) (.integer 0), .unitValue⟩, ⟨.not (.le (.var 0) (.integer 0)), .unitValue⟩] => true
  | _ => false)

/-- `reset2(r: R2) -> R2` の、欄が二つの record の `v` だけを 0 に替えた更新（書かない欄 `flag` は元の値の欄の参照）。 -/
private def resetR2 : Def := rdecl "r" (.data "R2" []) (.data "R2" [])
  (ret (.data "R2" []) (.recordUpdate "R2" [] 2 [0] (.local 0) (one (lit 0))))
#guard reflect_entry% "resetR2" (accepted (one1 resetR2) && match clausesOf (one1 resetR2) "f" with
  | some [⟨.truth, .dataValue "R2" [some (.integer 0), some (.field ⟨"R2", "R2", 1, .boolean⟩ (.var 0))]⟩] => true
  | _ => false)

/-! ## 整数の等号と guard 付きの選択肢 -/

/-- `return x = 0`。 -/
private def eqRet : Def := rdecl "x" int bool (ret bool (.binary .eq int (.local 0) (lit 0)))
#guard reflect_entry% "eqRet" (accepted (one1 eqRet) && match clausesOf (one1 eqRet) "f" with
  | some [⟨.eq (.var 0) (.integer 0), .boolean true⟩, ⟨.not (.eq (.var 0) (.integer 0)), .boolean false⟩] => true
  | _ => false)
/-- `case PI(0, x) if x = 0 => 10 case _ => 20`。 -/
private def guardOne : Def := rdecl "p" (.data "PI" []) int (ret int (.matchE int (.local 0)
  (.cons [⟨.con none "PI" [.integer ⟨0, by decide⟩, .var], [0]⟩]
    (some (.binary .eq int (.local 0) (lit 0))) (.last (lit 10))
    (.cons [⟨.wild, []⟩] none (.last (lit 20)) .nil))))
#guard reflect_entry% "guardOne" (accepted (one1 guardOne) && match clausesOf (one1 guardOne) "f" with
  | some [⟨.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
          (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0)), .integer 10⟩,
      ⟨.not (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
          (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0))), .integer 20⟩] => true
  | _ => false)
/-- `case PI(0, x) | PI(x, 1) if x = 0 => 10 case _ => 20`。二つ目の選択肢の条件は一つ目が照合しないことを含むので、
`PI(0, 1)` は一つ目の選択肢で照合し、guard（`1 = 0`）が偽で次の腕の 20 になる。 -/
private def guardedAlts : Def := rdecl "p" (.data "PI" []) int (ret int (.matchE int (.local 0)
  (.cons [⟨.con none "PI" [.integer ⟨0, by decide⟩, .var], [0]⟩, ⟨.con none "PI" [.var, .integer ⟨1, by decide⟩], [0]⟩]
    (some (.binary .eq int (.local 0) (lit 0))) (.last (lit 10))
    (.cons [⟨.wild, []⟩] none (.last (lit 20)) .nil))))
#guard reflect_entry% "guardedAlts" (accepted (one1 guardedAlts) && match clausesOf (one1 guardedAlts) "f" with
  | some [⟨.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
          (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0)), .integer 10⟩,
      ⟨.and (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 1)))
            (.not (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))))
          (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)), .integer 10⟩,
      ⟨.not (.or
          (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))
            (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 0)))
          (.and (.and (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 0)) (.integer 1)))
              (.not (.and (.constructorIs (.var 0) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))))
            (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 0)) (.integer 0)))), .integer 20⟩] => true
  | _ => false)

/-- guard 付きの選択肢の停止の義務。`f(p: PI, y: Integer)` の
`case PI(0, x) | PI(x, 1) if f(p: PI(0, 0), y: x) <= 0 => f(p: PI(1, 1), y: x) case _ => f(p: PI(2, 2), y: y)`
（一つ目の腕の中で `x` が 0、照合する値が 1、`y` が 2。二つ目の腕の中で `y` が 1）。義務は選択肢ごとに guard の呼出し（経路 Sᵢ）と本体の呼出し（経路
Sᵢ ∧ Gᵢ）、最後に次の腕の呼出し（経路 ¬⋁(Sᵢ ∧ Gᵢ)。前の腕の束縛を読まない）。 -/
private def piOf (a b : Nat) (ha : a ≤ 9223372036854775807 := by decide) (hb : b ≤ 9223372036854775807 := by decide) : Expr :=
  .conCall "PI" [] (.cons (lit a ha) (one (lit b hb)))
private def fCall (p y : Expr) : Expr := .call (.funName "f" [] []) [some "p", some "y"] [0, 1] (.cons p (one y))
private def guardAltObl : Def := rdecl2 "p" "y" (.data "PI" []) int int (ret int (.matchE int (.local 1)
  (.cons [⟨.con none "PI" [.integer ⟨0, by decide⟩, .var], [0]⟩, ⟨.con none "PI" [.var, .integer ⟨1, by decide⟩], [0]⟩]
    (some (.binary .le int (fCall (piOf 0 0) (.local 0)) (lit 0))) (.last (fCall (piOf 1 1) (.local 0)))
    (.cons [⟨.wild, []⟩] none (.last (fCall (piOf 2 2) (.local 1))) .nil))))
#guard reflect_entry% "guardAltObl" (typed (one1 guardAltObl) loopChoice && entryOk (one1 guardAltObl) loopChoice &&
  match rowOf (one1 guardAltObl) "f" loopChoice with
  | some { obligations := [
      { callee := "f", arguments := [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1))], path := [(.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0)))], .. },
      { callee := "f", arguments := [some (.dataValue "PI" [some (.integer 1), some (.integer 1)]), some (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1))], path := [.and (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0))) (.le (.app (.defined "f") _ [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1))]) (.integer 0))], .. },
      { callee := "f", arguments := [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1))], path := [(.and (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1)) (.integer 1))) (.not (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0)))))], .. },
      { callee := "f", arguments := [some (.dataValue "PI" [some (.integer 1), some (.integer 1)]), some (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1))], path := [.and (.and (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1)) (.integer 1))) (.not (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0))))) (.le (.app (.defined "f") _ [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1))]) (.integer 0))], .. },
      { callee := "f", arguments := [some (.dataValue "PI" [some (.integer 2), some (.integer 2)]), some (.var 0)],
        path := [.not (.or (.and (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0))) (.le (.app (.defined "f") _ [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1))]) (.integer 0))) (.and (.and (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 1, .integer⟩ (.var 1)) (.integer 1))) (.not (.and (.constructorIs (.var 1) "PI") (.eq (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.integer 0))))) (.le (.app (.defined "f") _ [some (.dataValue "PI" [some (.integer 0), some (.integer 0)]), some (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1))]) (.integer 0))))], .. }], .. } => true
  | _ => false)

/-! ## 文字列の三つの組込み `String.charactersIn`・`String.isPattern`・`String.matches` -/

private def charsInOf (target : Expr) : Expr :=
  .call (.primName "String.charactersIn" [] [] []) [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (.cons target (.cons (.literal (.character '0')) (one (.literal (.character '9')))))
/-- `digits(t: String)` の `return String.charactersIn(text: t, minimum: '0', maximum: '9')`（準備で対象の値を直接渡す内部の
述語の呼出しになる）。 -/
private def digits : Def := rdecl "t" str bool (ret bool (charsInOf (.local 0)))
#guard reflect_entry% "digits" (accepted (one1 digits) && match clausesOf (one1 digits) "f" with
  | some [⟨.charactersIn (.var 0) '0' '9', .boolean true⟩, ⟨.not (.charactersIn (.var 0) '0' '9'), .boolean false⟩] => true
  | _ => false)
/-- record の文字列の欄を対象にする `String.charactersIn(text: name(value: r), …)`（準備で欄を対象にする内部の述語の
呼出しになる）。 -/
private def digitsField : Def := rdecl "r" (.data "RS" []) bool (ret bool
  (charsInOf (.call (.funName "name" [] []) [some "value"] [0] (one (.local 0)))))
#guard reflect_entry% "digitsField" (accepted (one1 digitsField) && match clausesOf (one1 digitsField) "f" with
  | some [⟨.charactersIn (.field ⟨"RS", "RS", 0, .string⟩ (.var 0)) '0' '9', .boolean true⟩,
      ⟨.not (.charactersIn (.field ⟨"RS", "RS", 0, .string⟩ (.var 0)) '0' '9'), .boolean false⟩] => true
  | _ => false)
/-- 対象が `@reflect` の関数の呼出しで、内部の述語に替わらない形（`ident(t: String) -> String` の `return t`）。 -/
private def identS : Def := rdecl "t" str str (ret str (.local 0))
private def digitsCall : Def := rdecl "t" str bool (ret bool
  (charsInOf (.call (.funName "ident" [] []) [some "t"] [0] (one (.local 0)))))
#guard reflect_entry% "digitsCall" (accepted [("ident", identS), ("f", digitsCall)] &&
  match clausesOf [("ident", identS), ("f", digitsCall)] "f" with
  | some [⟨.charactersIn (.app (.defined "ident") _ [some (.var 0)]) '0' '9', .boolean true⟩,
      ⟨.not (.charactersIn (.app (.defined "ident") _ [some (.var 0)]) '0' '9'), .boolean false⟩] => true
  | _ => false)

/-- 二段の欄と括弧を対象にし、`text` より先に `minimum` を書く形
`String.charactersIn(minimum: '0', text: ((name(value: inner(value: r)))), maximum: '9')`（位置 `[1, 0, 2]`）。 -/
private def digitsNested : Def := rdecl "r" (.data "RW" []) bool (ret bool
  (.call (.primName "String.charactersIn" [] [] []) [some "minimum", some "text", some "maximum"] [1, 0, 2]
    (.cons (.literal (.character '0')) (.cons (.paren (.paren (.call (.funName "name" [] []) [some "value"] [0]
      (one (.call (.funName "inner" [] []) [some "value"] [0] (one (.local 0))))))) (one (.literal (.character '9')))))))
#guard reflect_entry% "digitsNested" (accepted (one1 digitsNested) && match clausesOf (one1 digitsNested) "f" with
  | some [⟨.charactersIn (.field ⟨"RS", "RS", 0, .string⟩ (.field ⟨"RW", "RW", 0, .data⟩ (.var 0))) '0' '9', .boolean true⟩,
      ⟨.not (.charactersIn (.field ⟨"RS", "RS", 0, .string⟩ (.field ⟨"RW", "RW", 0, .data⟩ (.var 0))) '0' '9'),
        .boolean false⟩] => true
  | _ => false)
-- 準備の後の案内は、内部の述語の呼出しの `E_PredicateProject` である。
-- 篩と包摂の層は写しと同じく外して読む（`Guide.reflectPeel`）。
private def predicateProjectGuide : Option Guide → Bool
  | some g => match g.reflectPeel with
    | .node .B_Last _ [r] => match r.reflectPeel with
      | .node .E_ReturnTail _ [c] => match c.reflectPeel with
        | .node .E_PredicateProject _ [_] => true
        | _ => false
      | _ => false
    | _ => false
  | none => false
#guard reflect_entry% "digitsNested guide"
  (predicateProjectGuide ((source (one1 digitsNested)).reflectGuideFor? (input (one1 digitsNested)) "f"))

/-- `isPat(t: String)` の `return String.isPattern(text: t)`。 -/
private def isPatternDef : Def := rdecl "t" str bool (ret bool
  (.call (.primName "String.isPattern" [] [] []) [some "text"] [0] (one (.local 0))))
#guard reflect_entry% "isPattern typed" (typed (one1 isPatternDef))
#guard reflect_entry% "isPattern entryOk" (entryOk (one1 isPatternDef))
#guard reflect_entry% "isPattern clauses" (match clausesOf (one1 isPatternDef) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexPattern) _ [some (.var 0)]) (.boolean true), .boolean true⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexPattern) _ [some (.var 0)]) (.boolean true)), .boolean false⟩] => true
  | _ => false)
#guard reflect_entry% "isPattern accepted" (accepted (one1 isPatternDef))
-- 二つの節の適用の署名は、標準の `regexPatternSig` である。
#guard reflect_entry% "isPattern signature" (match clausesOf (one1 isPatternDef) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexPattern) s1 _) _, _⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexPattern) s2 _) _), _⟩] =>
      s1 == regexPatternSig && s2 == regexPatternSig
  | _ => false)
/-- `m(t: String)` の `return String.matches(text: t, pattern: pat)`。 -/
private def matchesWith (pat : String) : Def := rdecl "t" str bool (ret bool
  (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1]
    (.cons (.local 0) (one (.literal (.string pat))))))
#guard reflect_entry% "matches a typed" (typed (one1 (matchesWith "a")))
#guard reflect_entry% "matches a entryOk" (entryOk (one1 (matchesWith "a")))
#guard reflect_entry% "matches a clauses" (match clausesOf (one1 (matchesWith "a")) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "a")]) (.boolean true), .boolean true⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "a")]) (.boolean true)),
        .boolean false⟩] => true
  | _ => false)
#guard reflect_entry% "matches a accepted" (accepted (one1 (matchesWith "a")))
-- 二つの節の適用の署名は、標準の `regexMatchSig` である。
#guard reflect_entry% "matches a signature" (match clausesOf (one1 (matchesWith "a")) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexMatch) s1 _) _, _⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexMatch) s2 _) _), _⟩] =>
      s1 == regexMatchSig && s2 == regexMatchSig
  | _ => false)
#guard reflect_entry% "matches digits typed" (typed (one1 (matchesWith "[0-9]+")))
#guard reflect_entry% "matches digits entryOk" (entryOk (one1 (matchesWith "[0-9]+")))
#guard reflect_entry% "matches digits clauses" (match clausesOf (one1 (matchesWith "[0-9]+")) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")]) (.boolean true),
        .boolean true⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string "[0-9]+")]) (.boolean true)),
        .boolean false⟩] => true
  | _ => false)
#guard reflect_entry% "matches digits accepted" (accepted (one1 (matchesWith "[0-9]+")))
-- `"[0-9]+"` の二つの節の適用の署名も、標準の `regexMatchSig` である。
#guard reflect_entry% "matches digits signature" (match clausesOf (one1 (matchesWith "[0-9]+")) "f" with
  | some [⟨.compare .boolean .eq (.app (.builtin .regexMatch) s1 _) _, _⟩,
      ⟨.not (.compare .boolean .eq (.app (.builtin .regexMatch) s2 _) _), _⟩] =>
      s1 == regexMatchSig && s2 == regexMatchSig
  | _ => false)

/-! ## 要素が data のリストの末尾の要素

`lastBox(xs: List[Box[Integer]]) -> Integer` の `return match xs with case [.._, Box(x)] => x case _ => 0 end match`。
一つ目の腕の要素の位置は `List.length(xs) - 1` で、要素の記号の署名は `Box[Integer]` の data の情報を持つ。二つ目の腕の
guard は一つ目の条件の否定である。 -/

private def boxInts : Ty := .list (.data "Box" [int])
private def lastBox : Def := rdecl "xs" boxInts int (ret int (.matchE int (.local 0)
  (.cons [⟨.list [] (some .skip) [.con none "Box" [.var]], [0]⟩] none (.last (.local 0))
    (.cons [⟨.wild, []⟩] none (.last (lit 0)) .nil))))
private def lastAt : Term → Bool
  | .app (.builtin .listAt) sig [some (.var 0), some (.add (.measure .listLength (.var 0)) (.integer (-1)))] =>
    sig == listAtSig .data (some ("Box", .cons (.sort .integer) .nil))
  | _ => false
#guard reflect_entry% "lastBox" (accepted (one1 lastBox) && match clausesOf (one1 lastBox) "f" with
  | some [⟨.and (.le (.integer 1) (.measure .listLength (.var 0))) (.constructorIs a "Box"), .field ⟨"Box", "Box", 0, .integer⟩ b⟩,
      ⟨.not (.and (.le (.integer 1) (.measure .listLength (.var 0))) (.constructorIs c "Box")), .integer 0⟩] =>
    lastAt a && lastAt b && lastAt c
  | _ => false)

/-! ## 実入口の拒否: 型変数の型の欄の束縛

`unbox<A>(b: Box[A]) -> A` の `return match b with case Box(x) => x end match` は、型付けと宣言の検査（網羅を含む）に
通り、表の検査で断る（論理の欄の参照の結果の sort は固定の sort しか持てない）。 -/

private def unbox : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["b"], params := [.data "Box" [.tvar 0]], ret := .tvar 0,
    eff := Eff.empty, reflect := some {},
    body := ret (.tvar 0) (.matchE (.tvar 0) (.local 0) (.cons [⟨.con none "Box" [.var], [0]⟩] none (.last (.local 0)) .nil)) }
#guard reflect_entry% "unbox typed" (typed (one1 unbox) && entryOk (one1 unbox))
#guard reflect_entry% "unbox rejected" (!(source (one1 unbox)).reflectTableOk (input (one1 unbox)) &&
  match CheckAccept.checkProgramAccepted (input (one1 unbox)) accept (source (one1 unbox)) with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false)

/-! ## 多相の関数の署名

`idT<A>(x: A) -> A` の `return x`、`mkBox<A>(x: A) -> Box[A]` の `return Box<A>(x)`、`useId(n: Integer)` の
`return idT<Integer>(n)`、`useBox(n: Integer) -> Box[Integer]` の `return mkBox<Integer>(n)`。定義の表の宣言の署名は
型パラメータの番号の列と、結果の data の型変数を持ち、節の中の適用の署名は具体化した型引数と結果の data を持つ。 -/

private def polyIdT : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .tvar 0,
    eff := Eff.empty, reflect := some {}, body := ret (.tvar 0) (.local 0) }
private def polyMkBox : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .data "Box" [.tvar 0],
    eff := Eff.empty, reflect := some {}, body := ret (.data "Box" [.tvar 0]) (.conCall "Box" [.tvar 0] (one (.local 0))) }
private def polyUseId : Def := rdecl "n" int int (ret int (.call (.funName "idT" [int] []) [some "x"] [0] (one (.local 0))))
private def polyUseBox : Def := rdecl "n" int (.data "Box" [int])
  (ret (.data "Box" [int]) (.call (.funName "mkBox" [int] []) [some "x"] [0] (one (.local 0))))
private def polyDefs : List (String × Def) :=
  [("idT", polyIdT), ("mkBox", polyMkBox), ("useId", polyUseId), ("useBox", polyUseBox)]

#guard reflect_entry% "poly accepted" (accepted polyDefs)
#guard reflect_entry% "poly declaration signatures" (match rowOf polyDefs "idT", rowOf polyDefs "mkBox" with
  | some r1, some r2 =>
    r1.sig == { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] } &&
    r2.sig == { arguments := [.tvar 0], result := .fixed .data, resultData := some ("Box", .cons (.tvar 0) .nil),
                typeArgs := [.tvar 0] }
  | _, _ => false)
#guard reflect_entry% "poly clause signatures" (match clausesOf polyDefs "useId", clausesOf polyDefs "useBox" with
  | some [⟨.truth, .app (.defined "idT") s1 [some (.var 0)]⟩], some [⟨.truth, .app (.defined "mkBox") s2 [some (.var 0)]⟩] =>
    s1 == { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [.fixed .integer] } &&
    s2 == { arguments := [.fixed .integer], result := .fixed .data, resultData := some ("Box", .cons (.sort .integer) .nil),
            typeArgs := [.fixed .integer] }
  | _, _ => false)


/-! ## 多相の関数の具体化と、宣言の篩の型変数の位置の照合

`wrap<A>(x: A) -> Box[A]` の `return Box<A>(idT<A>(x))` を、`idT`・`wrap` と、`wrap<Integer>` を呼ぶ `useWrapI(n: Integer)`、
`wrap<Box[Integer]>` を呼ぶ `useWrapB(b: Box[Integer])` と並べる。型付け、宣言の検査と網羅、本体の案内、定義の表の行、表の
検査、実入口を順に確かめる。`wrap` の節の結果は `Box(idT<A>(x))` で、欄の項は結果が型変数 0 の `idT` の適用である。この項は
行の引数の表（`[A]`）で型変数の位置の条件を満たし、結果の位置（data）に合う。 -/

private def wrapId : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .data "Box" [.tvar 0],
    eff := Eff.empty, reflect := some {},
    body := ret (.data "Box" [.tvar 0])
      (.conCall "Box" [.tvar 0] (one (.call (.funName "idT" [.tvar 0] []) [some "x"] [0] (one (.local 0))))) }
private def boxInt : Ty := .data "Box" [int]
private def useWrapI : Def :=
  rdecl "n" int boxInt (ret boxInt (.call (.funName "wrap" [int] []) [some "x"] [0] (one (.local 0))))
private def useWrapB : Def := rdecl "b" boxInt (.data "Box" [boxInt])
  (ret (.data "Box" [boxInt]) (.call (.funName "wrap" [boxInt] []) [some "x"] [0] (one (.local 0))))
private def wrapDefs : List (String × Def) :=
  [("idT", polyIdT), ("wrap", wrapId), ("useWrapI", useWrapI), ("useWrapB", useWrapB)]
private def idSigE : SymbolSig := { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }

#guard reflect_entry% "wrap typed and declarations" (typed wrapDefs && entryOk wrapDefs)
#guard reflect_entry% "wrap guide" (((source wrapDefs).reflectGuideFor? (input wrapDefs) "wrap").isSome)
#guard reflect_entry% "wrap rows" ((((source wrapDefs).reflectDefs (input wrapDefs)).map Prod.fst) ==
  ["idT", "wrap", "useWrapI", "useWrapB"])
#guard reflect_entry% "wrap table and accepted" ((source wrapDefs).reflectTableOk (input wrapDefs) && accepted wrapDefs)
#guard reflect_entry% "wrap clause" (match clausesOf wrapDefs "wrap" with
  | some [⟨.truth, .dataValue "Box" [some (.app (.defined "idT") s [some (.var 0)])]⟩] => s == idSigE
  | _ => false)
-- 節の結果の型変数の位置の条件と、結果の位置への適合（`ReflectValue.Safe` の二つの条件）。
#guard reflect_entry% "wrap clause safe" (match rowOf wrapDefs "wrap" with
  | some r => r.argTable == [.tvar 0] && r.clauses.all fun c => c.result.tvarArgsSafe? r.argTable &&
      c.result.slotIn? r.argTable r.ret.reflectSlot && c.guard.tvarArgsSafe? r.argTable
  | none => false)
-- 具体化: `wrap<Integer>` と `wrap<Box[Integer]>` の節の適用の署名。
#guard reflect_entry% "wrap instances" (match clausesOf wrapDefs "useWrapI", clausesOf wrapDefs "useWrapB" with
  | some [⟨.truth, .app (.defined "wrap") s1 [some (.var 0)]⟩], some [⟨.truth, .app (.defined "wrap") s2 [some (.var 0)]⟩] =>
    s1 == { arguments := [.fixed .integer], result := .fixed .data, resultData := some ("Box", .cons (.sort .integer) .nil),
            typeArgs := [.fixed .integer] } &&
    s2 == { arguments := [.fixed .data], result := .fixed .data,
            resultData := some ("Box", .cons (.data "Box" (.cons (.sort .integer) .nil)) .nil), typeArgs := [.fixed .data] }
  | _, _ => false)
#guard reflect_entry% "wrap rows safe" (((source wrapDefs).reflectDefs (input wrapDefs)).all fun (_, r) => r.declTVarArgsSafe?)

/-- `wrap` の節の欄の項（`idT<A>(x)`）。 -/
private def wrapField : Term := .app (.defined "idT") idSigE [some (.var 0)]
/-- 欄の項は、宣言の型引数 `[A]` での欄の照合（`Term.SlotFits` の型変数の欄型）に、どの構成子でも合わない。 -/
theorem wrapField_not_slotFits (P : Refinement.Program) (Γ : Ctx) : ¬ Term.SlotFits P Γ wrapField (.tvar 0) := by
  intro h
  cases h <;> simp_all [wrapField, idSigE, Ty.norm, Ty.core, Ty.HasSort, Ty.sort?, Ty.ObsFlexible, Ty.observationType]

/-! ## 宣言の篩の照合の実入口

照合を足す前の構文の整形式（`LogicDefs.reflectWellFormedOk` から `LogicDef.declTVarArgsSafe?` を除いた写し）を
`wellFormedBefore` に置き、照合の前と後の結果を並べる。

- `keep<A>(x: A, n: Integer{v | size<A>(x) <= v}) -> Integer{v | size<A>(x) <= v}`（`return n`）: 型付け、宣言の検査、
  照合を足す前の表の検査、照合に通る。篩で署名に型変数を持つ記号 `size<A>` を適用するので、表の検査は署名の条件
  （`LogicDef.declSigsClosed?`）で断り、実入口も断る。
- `keepT<A>(x: A) -> A{v | size<A>(v) = size<A>(x)}`（`return x`）: 宣言の検査と照合を足す前の表の検査に通るが、型付けが
  通らない（型付けは照合を読まない）。表の検査は署名の条件で断る。
- `keepArg<A>(x: A, n: Integer{v | size<A>(true) <= v}) -> Integer`（`return 0`）: 型付けと宣言の検査と照合の前の整形式に
  通り、照合で表の検査が断る。実入口は `@reflect` の検査の拒否を返す。 -/

private def wellFormedBefore (L : LogicDefs) : Bool :=
  let comp (g : FunName) : Option Nat := (L.lookup g).map (·.component)
  let earlierOrSame (c : Nat) (g : FunName) : Bool := match comp g with | some c' => c' ≤ c | none => false
  (L.map Prod.fst).eraseDups.length == L.length &&
  L.all fun (_, r) =>
    r.obligations.all (fun o => match L.lookup o.callee with
      | some r' => r'.component == r.component && o.arguments.length == r'.params.length &&
          o.typeArgs.length == r'.tparams &&
          o.arguments.all (fun a => match a with
            | some t => t.reflectCalls.all (earlierOrSame r.component)
            | none => true) &&
          o.path.all (fun p => p.reflectCalls.all (earlierOrSame r.component))
      | none => false) &&
    r.clauses.all (fun c => (c.guard.reflectCalls ++ c.result.reflectCalls).all (earlierOrSame r.component)) &&
    r.evalGuard.reflectCalls.all (earlierOrSame r.component) &&
    (match r.measure with
      | .metric t => t.reflectCalls.all fun g => match comp g with | some c' => c' < r.component | none => false
      | _ => true)
/-- 照合を足す前の表の検査。 -/
private def tableBefore (defs : List (String × Def)) : Bool :=
  let L := (source defs).reflectDefs (input defs)
  (source defs).reflectNames.all (fun f => (L.lookup f).isSome) && wellFormedBefore L
/-- 表の行は作れて、署名の条件（`LogicDef.declSigsClosed?`。篩の中の記号の適用の署名が型変数を持たない）で断られる。 -/
private def sigsRejected (defs : List (String × Def)) (f : FunName) : Bool :=
  match rowOf defs f with
  | some r => !r.declSigsClosed?
  | none => false

private def sizeSigE : SymbolSig :=
  { arguments := [.tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }
private def sizeE (t : Term) : Term := .app (.defined "size") sizeSigE [some t]
private def sizeD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := int,
    eff := Eff.empty, reflect := some {}, body := ret int (lit 0) }
private def keepRet : Ty := .refined int (.le (sizeE (.var 2)) (.var 0))
private def keepD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "n"],
    params := [.tvar 0, .refined int (.le (sizeE (.var 1)) (.var 0))], ret := keepRet,
    eff := Eff.empty, reflect := some {}, body := ret keepRet (.local 0) }
private def keepTRet : Ty := .refined (.tvar 0) (.eq (sizeE (.var 0)) (sizeE (.var 1)))
private def keepTD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := keepTRet,
    eff := Eff.empty, reflect := some {}, body := ret keepTRet (.local 0) }
private def keepArgD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "n"],
    params := [.tvar 0, .refined int (.le (sizeE (.boolean true)) (.var 0))], ret := int,
    eff := Eff.empty, reflect := some {}, body := ret int (lit 0) }
private def keepDefs : List (String × Def) := [("size", sizeD), ("keep", keepD)]
private def keepTDefs : List (String × Def) := [("size", sizeD), ("keepT", keepTD)]
private def keepArgDefs : List (String × Def) := [("size", sizeD), ("keepArg", keepArgD)]

#guard reflect_entry% "keep rejected by signatures" (typed keepDefs && entryOk keepDefs && tableBefore keepDefs &&
  !(source keepDefs).reflectTableOk (input keepDefs) && sigsRejected keepDefs "keep" && !accepted keepDefs)
#guard reflect_entry% "keep row" (match rowOf keepDefs "keep" with
  | some r => r.argTable == [.fixed .integer, .tvar 0] && r.declTVarArgsSafe? &&
      !r.resultRefinement.tvarArgsSafe? r.argTable
  | none => false)
#guard reflect_entry% "keepT typing" (!typed keepTDefs && entryOk keepTDefs && tableBefore keepTDefs &&
  !(source keepTDefs).reflectTableOk (input keepTDefs) && sigsRejected keepTDefs "keepT")
#guard reflect_entry% "keepArg rejected" (typed keepArgDefs && entryOk keepArgDefs && tableBefore keepArgDefs &&
  !(source keepArgDefs).reflectTableOk (input keepArgDefs) &&
  match rowOf keepArgDefs "keepArg" with
  | some r => !r.declTVarArgsSafe?
  | none => false)
#guard reflect_entry% "keepArg entry error" (match CheckAccept.checkProgramAccepted (input keepArgDefs) accept (source keepArgDefs) with
  | .error (.typing e) => e == CheckAccept.reflectDeclarationsError
  | _ => false)

/-! ## 型変数の値を篩の型の結果へ入れる例の型付け

`keepT<A>(x: A) -> A{v | size<A>(v) = size<A>(x)}` の `return x` では、署名の形成（`kindTy`）と注釈の検査
（`annotation`）は通る。本体の案内は `B_Last`・`E_ReturnTail` の下に、局所の `x`（型 `A`）を篩の型へ入れる `E_Refine` を
置き、その基の型は `A`（`.tvar 0`）である。`E_Refine` の検査は基の型の固定の sort（`Ty.sort?`）を求め、`.tvar 0` では
`none` なので通らない。対照の `keepR<A>(x: A{v | 0 <= size<A>(v)}) -> A{v | 0 <= size<A>(v)}` の `return x` は、引数が
既に同じ篩を持ち、案内に `E_Refine` が無く、型付け、宣言の検査、照合を足す前の表の検査に通る。表の検査は、篩で署名に
型変数を持つ記号を適用するので署名の条件で断り、実入口も断る。 -/

/-- 案内の木の形（規則と、型と述語の欄）。 -/
private inductive GuideShape where
  | other
  | node (rule : Check.Rule) (tys : List Ty) (preds : List Pred) (children : List GuideShape)
private def guideShape : Nat → Guide → GuideShape
  | 0, _ => .other
  | _, .unknown => .other
  | _, .failure _ => .other
  | k + 1, .node r h cs => .node r h.types h.predicates (cs.map (guideShape k))
private def guideShapeOf (defs : List (String × Def)) (f : FunName) : Option GuideShape :=
  ((source defs).reflectGuideFor? (input defs) f).map (guideShape 4)
/-- 準備した後の定義の署名の形成と注釈の検査。実際の検査（`CheckTables.checkPreparedProgram`）と同じく、関数ごとの view と
証明の上限を置いた入力を `CheckDeclarations.definitionInput` に渡し、注釈の位置は定義の番号 `i` の `[0, i, 0]` である。 -/
private def signatureOk (defs : List (String × Def)) (f : FunName) : Bool :=
  let ready := CheckPreparation.prepare (input defs) (source defs)
  match ready.input.defs.idxOf? f, ready.program.defs f with
  | some i, some d =>
    let views := ready.program.functionViews f
    let q0 : Check.Input := { ready.input with D := ready.input.D.withView views, proofSteps := ready.input.functionSteps f }
    let q := CheckDeclarations.definitionInput q0 d
    CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds d.tparams) (.dependentFn d.toFunDecl.tel) .value &&
      Check.annotation q d.tparams [] [0, i, 0] (.dependentFn d.toFunDecl.tel)
  | _, _ => false

#guard reflect_entry% "keepT signature" (signatureOk keepTDefs "keepT")
#guard reflect_entry% "keepT refine guide" (match guideShapeOf keepTDefs "keepT" with
  | some (.node .B_Last _ _ [.node .E_ReturnTail _ _ [.node .E_Refine [.tvar 0] [p] [.node .E_Local _ _ _]]]) =>
    (Ty.tvar 0).sort?.isNone && predEq p (.eq (sizeE (.var 0)) (sizeE (.var 1)))
  | _ => false)
#guard reflect_entry% "keepT body rejected" (match CheckTables.checkProgram (input keepTDefs) (source keepTDefs) with
  | .error e => e.path == [0, 1, 1]
  | .ok _ => false)
#guard reflect_entry% "keepT entry rejected" (match CheckAccept.checkProgramAccepted (input keepTDefs) accept (source keepTDefs) with
  | .error (.typing e) => e.path == [0, 1, 1]
  | _ => false)

private def keepRTy : Ty := .refined (.tvar 0) (.le (.integer 0) (sizeE (.var 0)))
private def keepRD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [keepRTy], ret := keepRTy,
    eff := Eff.empty, reflect := some {}, body := ret keepRTy (.local 0) }
private def keepRDefs : List (String × Def) := [("size", sizeD), ("keepR", keepRD)]
#guard reflect_entry% "keepR rejected by signatures" (typed keepRDefs && signatureOk keepRDefs "keepR" &&
  entryOk keepRDefs && tableBefore keepRDefs && !(source keepRDefs).reflectTableOk (input keepRDefs) &&
  sigsRejected keepRDefs "keepR" && !accepted keepRDefs)
#guard reflect_entry% "keepR guide" (match guideShapeOf keepRDefs "keepR" with
  | some (.node .B_Last _ _ [.node .E_ReturnTail _ _ [.node .E_Local _ _ _]]) => true
  | _ => false)

/-! ## 多相の宣言の段ごとの結果

段は、型付け（`typed`）、宣言の検査と網羅（`entryOk`）、表の行の生成、照合を足す前の表の検査（`tableBefore`）、表の
検査（`reflectTableOk`）、実入口（`accepted`）の順である。

- `nested<A>(x: A) -> Integer{v | v = size<A>(idT<A>(x))}` の `return size<A>(idT<A>(x))` と、
  `swapped<A, B>(x: A, y: B) -> Integer{v | v = choose<B, A>(y, x)}` の `return choose<B, A>(y, x)` は、今の型付けに
  通らない。宣言の検査、行の生成、照合を足す前の表の検査、照合は通る。結果を篩の無い `Integer` にした同じ本体は、全ての段に
  通る。原因は、`@reflect` の関数の呼出しの結果とその記号の論理の適用を結ぶ等式（呼出しの結果の自己の等式。関数の定義の
  展開とは別の事実）を今の型付けが使わないことと見込むが、各例で落ちる規則と証明書の検査までは切り分けていない。
- 篩で署名に型変数を持つ記号を適用する `nested`・`swapped`・下の `g`・`mid` は、表の検査を署名の条件
  （`LogicDef.declSigsClosed?`）で断る。そのため表の検査と実入口の段は偽である。
- 結果の篩の内側の実引数を Boolean にした `nested`、実引数を入れ替えた `swapped` は、照合を足す前の表の検査に通り、
  照合で断られる。
- `hasBox<A>(xs: List[Box[A]]) -> Integer` の `match` は、実際の型付けの案内で全ての段に通り、節の判定は `resultData` が
  `Box<tvar 0>` の `listAt` の構成子の判定である。 -/

private def predsEq (ps qs : List Pred) : Bool :=
  ps.length == qs.length && (ps.zip qs).all fun (p, q) => predEq p q
private def clausesEq (cs : List LogicClause) (ds : List LogicClause) : Bool :=
  cs.length == ds.length && (cs.zip ds).all fun (c, d) => predEq c.guard d.guard && termEq c.result d.result
private def stages (defs : List (String × Def)) (f : FunName) : List Bool :=
  [typed defs, entryOk defs, (rowOf defs f).isSome, tableBefore defs, (source defs).reflectTableOk (input defs), accepted defs]

private def idTE (t : Term) : Term := .app (.defined "idT") idSigE [some t]
private def nestedBody : Expr := .call (.funName "size" [.tvar 0] []) [some "x"] [0]
  (one (.call (.funName "idT" [.tvar 0] []) [some "x"] [0] (one (.local 0))))
private def nestedWith (r : Ty) : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := r,
    eff := Eff.empty, reflect := some {}, body := ret r nestedBody }
private def nestedDefsWith (r : Ty) : List (String × Def) := [("idT", polyIdT), ("size", sizeD), ("nested", nestedWith r)]
private def nestedRet (t : Term) : Ty := .refined int (.eq (.var 0) (sizeE (idTE t)))

#guard reflect_entry% "nested stages" (stages (nestedDefsWith (nestedRet (.var 1))) "nested" ==
  [false, true, true, true, false, false] && sigsRejected (nestedDefsWith (nestedRet (.var 1))) "nested")
#guard reflect_entry% "nested row" (match rowOf (nestedDefsWith (nestedRet (.var 1))) "nested" with
  | some r => r.argTable == [.tvar 0] && predEq r.resultRefinement (.eq (.var 0) (sizeE (idTE (.var 1)))) &&
      clausesEq r.clauses [⟨.truth, sizeE (idTE (.var 0))⟩] && r.declTVarArgsSafe?
  | none => false)
#guard reflect_entry% "nested negative" (stages (nestedDefsWith (nestedRet (.boolean true))) "nested" ==
  [false, true, true, true, false, false])
#guard reflect_entry% "nested plain" (stages (nestedDefsWith int) "nested" == [true, true, true, true, true, true])
-- 対照: 単相の `mono(x: Integer) -> Integer{v | v = sizeI(x)}` の `return sizeI(x)` も、今の型付けに通らない（落ちる規則は
-- 切り分けていない）。
private def sizeSigI : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [] }
private def monoRet : Ty := .refined int (.eq (.var 0) (.app (.defined "sizeI") sizeSigI [some (.var 1)]))
private def monoDefs : List (String × Def) :=
  [("sizeI", rdecl "x" int int (ret int (lit 0))),
   ("mono", rdecl "x" int monoRet (ret monoRet (.call (.funName "sizeI" [] []) [some "x"] [0] (one (.local 0)))))]
#guard reflect_entry% "mono stages" (stages monoDefs "mono" == [false, true, true, true, true, false])

private def chooseD : Def :=
  { tparams := [TypeCtx.valueParam, TypeCtx.valueParam], neffs := 0, names := ["x", "y"], params := [.tvar 0, .tvar 1],
    ret := int, eff := Eff.empty, reflect := some {}, body := ret int (lit 0) }
private def chooseSigBA : SymbolSig :=
  { arguments := [.tvar 1, .tvar 0], result := .fixed .integer, resultData := none, typeArgs := [.tvar 1, .tvar 0] }
private def chooseBA (a b : Term) : Term := .app (.defined "choose") chooseSigBA [some a, some b]
private def swappedBody : Expr := .call (.funName "choose" [.tvar 1, .tvar 0] []) [some "x", some "y"] [0, 1]
  (.cons (.local 0) (one (.local 1)))
private def swappedWith (r : Ty) : Def :=
  { tparams := [TypeCtx.valueParam, TypeCtx.valueParam], neffs := 0, names := ["x", "y"], params := [.tvar 0, .tvar 1],
    ret := r, eff := Eff.empty, reflect := some {}, body := ret r swappedBody }
private def swappedDefsWith (r : Ty) : List (String × Def) := [("choose", chooseD), ("swapped", swappedWith r)]
private def swappedRet (a b : Term) : Ty := .refined int (.eq (.var 0) (chooseBA a b))

-- 引数の表は `[B, A]`（`y` が 0、`x` が 1）。結果の篩では結果自身が 0 なので `y` が 1、`x` が 2 である。
#guard reflect_entry% "swapped stages" (stages (swappedDefsWith (swappedRet (.var 1) (.var 2))) "swapped" ==
  [false, true, true, true, false, false] && sigsRejected (swappedDefsWith (swappedRet (.var 1) (.var 2))) "swapped")
#guard reflect_entry% "swapped row" (match rowOf (swappedDefsWith (swappedRet (.var 1) (.var 2))) "swapped" with
  | some r => r.argTable == [.tvar 1, .tvar 0] && predEq r.resultRefinement (.eq (.var 0) (chooseBA (.var 1) (.var 2))) &&
      clausesEq r.clauses [⟨.truth, chooseBA (.var 0) (.var 1)⟩] && r.declTVarArgsSafe?
  | none => false)
#guard reflect_entry% "swapped negative" (stages (swappedDefsWith (swappedRet (.var 2) (.var 1))) "swapped" ==
  [false, true, true, true, false, false])
#guard reflect_entry% "swapped plain" (stages (swappedDefsWith int) "swapped" == [true, true, true, true, true, true])

private def boxT : Ty := .data "Box" [.tvar 0]
/-- `hasBox<A>(xs: List[Box[A]]) -> Integer` の `return match xs with case [Box(_), .._] => 1 case _ => 0 end match`。 -/
private def hasBoxD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["xs"], params := [.list boxT], ret := int, eff := Eff.empty,
    reflect := some {},
    body := .last (.returnE int (.matchE int (.local 0)
      (.cons [⟨.list [.con none "Box" [.wild]] (some .skip) [], []⟩] none (.last (lit 1))
        (.cons [⟨.wild, []⟩] none (.last (lit 0)) .nil)))) }
private def hasBoxDefs : List (String × Def) := [("hasBox", hasBoxD)]
#guard reflect_entry% "hasBox stages" (stages hasBoxDefs "hasBox" == [true, true, true, true, true, true])
#guard reflect_entry% "hasBox clause" (match clausesOf hasBoxDefs "hasBox" with
  | some [⟨.and (.le (.integer 1) (.measure .listLength (.var 0)))
        (.constructorIs (.app (.builtin .listAt) sig [some (.var 0), some (.integer 0)]) "Box"), .integer 1⟩, ⟨_, .integer 0⟩] =>
    sig == listAtSig .data (some ("Box", .cons (.tvar 0) .nil))
  | _ => false)
-- 照合する値の案内の型は、元の引数の型に関係の篩を足した型で、sort の位置は元の型と同じである。
#guard reflect_entry% "hasBox scrutinee" (match guideShapeOf hasBoxDefs "hasBox" with
  | some (.node .B_Last _ _ [.node .E_ReturnTail _ _ [.node .E_Match [t] _ _]]) =>
    (match t.core with | .list (.data "Box" [.tvar 0]) => true | _ => false) &&
      t.reflectSlot == (Ty.list boxT).reflectSlot
  | _ => false)
-- 足した篩の中身: 長さの等しさと観測の等しさ（番号 0 が照合する値、1 が元の引数 `xs`）。
#guard reflect_entry% "hasBox scrutinee refinement" (match guideShapeOf hasBoxDefs "hasBox" with
  | some (.node .B_Last _ _ [.node .E_ReturnTail _ _ [.node .E_Match [.refined (.list (.data "Box" [.tvar 0])) p] _ _]]) =>
    predEq p (.and (.eq (.measure .listLength (.var 0)) (.measure .listLength (.var 1))) (.obsEq .list (.var 0) (.var 1)))
  | _ => false)

/-! ## 評価の guard と同じ成分の呼出し（自己再帰の引数の篩）

`g<A>(x: A, n: Integer{v | 0 <= v and 0 <= g<A>(x, v)}) -> Integer`（`return 0`）。`g` は自身と同じ成分で、引数の篩は
二つの連言の項のまま残り、評価の guard は前の項 `0 <= v` だけである。後の項の `g` の実引数 `x` を Boolean にした負例では、
評価の guard の照合は真のまま、行の照合と表の検査が断る（照合を足す前の表の検査には通る）。 -/

private def gSig : SymbolSig :=
  { arguments := [.tvar 0, .fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }
private def gApp (a b : Term) : Term := .app (.defined "g") gSig [some a, some b]
private def gWith (t : Term) : List (String × Def) :=
  [("g", { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "n"],
           params := [.tvar 0, .refined int (.and (.le (.integer 0) (.var 0)) (.le (.integer 0) (gApp t (.var 0))))],
           ret := int, eff := Eff.empty, reflect := some {}, body := ret int (lit 0) })]

#guard reflect_entry% "evalGuard same component" ((source (gWith (.var 1))).reflectSameComponent
  (.ofInput (input (gWith (.var 1)))) "g" "g")
#guard reflect_entry% "evalGuard stages" (stages (gWith (.var 1)) "g" == [true, true, true, true, false, false] &&
  sigsRejected (gWith (.var 1)) "g")
#guard reflect_entry% "evalGuard row" (match rowOf (gWith (.var 1)) "g" with
  | some r => r.argTable == [.fixed .integer, .tvar 0] &&
      predsEq r.argumentRefinements [.truth, .and (.le (.integer 0) (.var 0)) (.le (.integer 0) (gApp (.var 1) (.var 0)))] &&
      predEq r.evalGuard (.le (.integer 0) (.var 0)) && r.declTVarArgsSafe?
  | none => false)
#guard reflect_entry% "evalGuard negative" (stages (gWith (.boolean true)) "g" == [true, true, true, true, false, false] &&
  match rowOf (gWith (.boolean true)) "g" with
  | some r => r.evalGuard.tvarArgsSafe? r.argTable && !r.declTVarArgsSafe?
  | none => false)

/-! ## 途中の引数の篩のずらし

`mid<A, B>(x: A, n: Integer{v | size<A>(x) <= v}, y: B) -> Integer`（`return 0`）。引数の表は `[B, Integer, A]` で、全ての
引数の範囲へ写した中央の篩は `size<A>(.var 2) <= .var 1` である。`size<B>(x)` にした負例は照合で断られる。 -/

private def sizeSigB : SymbolSig :=
  { arguments := [.tvar 1], result := .fixed .integer, resultData := none, typeArgs := [.tvar 1] }
private def midD (t : Term) : Def :=
  { tparams := [TypeCtx.valueParam, TypeCtx.valueParam], neffs := 0, names := ["x", "n", "y"],
    params := [.tvar 0, .refined int (.le t (.var 0)), .tvar 1], ret := int,
    eff := Eff.empty, reflect := some {}, body := ret int (lit 0) }
private def midWith (t : Term) : List (String × Def) := [("size", sizeD), ("mid", midD t)]

#guard reflect_entry% "mid row" (stages (midWith (sizeE (.var 1))) "mid" == [true, true, true, true, false, false] &&
  sigsRejected (midWith (sizeE (.var 1))) "mid" &&
  match rowOf (midWith (sizeE (.var 1))) "mid" with
  | some r => r.argTable == [.tvar 1, .fixed .integer, .tvar 0] &&
      predsEq r.argumentRefinements [.truth, .le (sizeE (.var 2)) (.var 1), .truth] && r.declTVarArgsSafe?
  | none => false)
#guard reflect_entry% "mid negative" (stages (midWith (.app (.defined "size") sizeSigB [some (.var 1)])) "mid" ==
  [true, true, true, true, false, false])

/-! ## 担い手の事実に頼る本体

`@reflect function idUpper(n: Integer) -> Integer{r | r <= 2^63 − 1} { return n }` は、実行時の読みでは
`n` の担い手の事実（64 ビットの範囲）から戻りの篩が出るが、数学の整数の読みでは出ない。`@reflect` の関数の本体は
数学の読みで一度だけ型付けるので、型付けで断る。同じ本体を `@reflect` 無しで書けば、実行時の読みで通る。 -/

private def int64Upper : Ty := .refined int (.le (.var 0) (.integer 9223372036854775807))
private def bIdUpper : Def := rdecl "n" int int64Upper (ret int64Upper (.local 0))

#guard reflect_entry% "idUpper reflect" (!typed [("idUpper", bIdUpper)])
#guard reflect_entry% "idUpper reflect accepted" (!accepted [("idUpper", bIdUpper)])
#guard reflect_entry% "idUpper runtime" (typed [("idUpper", { bIdUpper with reflect := none })])

end
end Benitoite.Release.Refinement.Surface.ReflectBodyEntryExamples
