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
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] le_lookup lt_lookup add_lookup eq_lookup characters_lookup isPattern_lookup matches_lookup
  StandardModel.length_signature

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

`Pair(Integer, Boolean)`、`PI(Integer, Integer)`、`Box<A>(A)`、record `R(v: Integer)`、`Sh` の構成子 `Sh.A`・`Sh.B`
（判定の関数 `Sh.isA`）。 -/

private def userCons : ConName → Option ConDecl := fun c =>
  if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩
  else if c = "PI" then some ⟨"PI", 0, [int, int]⟩
  else if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩
  else if c = "R" then some ⟨"R", 0, [int]⟩
  else if c = "Sh.A" then some ⟨"Sh", 0, []⟩
  else if c = "Sh.B" then some ⟨"Sh", 0, []⟩
  else none
private def userCtors : DataName → List ConName := fun d =>
  if d = "Pair" then ["Pair"] else if d = "PI" then ["PI"] else if d = "Box" then ["Box"] else if d = "R" then ["R"]
  else if d = "Sh" then ["Sh.A", "Sh.B"] else []
private def userInfo : DataName → Option DataVarianceDecl := fun d =>
  if d = "Box" then some ⟨1, [.covariant], [], []⟩
  else if d = "Pair" || d = "PI" || d = "R" || d = "Sh" then some ⟨0, [], [], []⟩ else none
private def userData : List DataName := ["Pair", "PI", "Box", "R", "Sh"]
private def userCtorNames : List ConName := ["Pair", "PI", "Box", "R", "Sh.A", "Sh.B"]

private def lookup (defs : List (String × Def)) (f : FunName) : Option Def := (defs.find? (·.1 == f)).map (·.2)

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => (userCons c).or ((StandardModel.program []).cons c)
    conFields := fun c => if c = "R" then some ["v"] else none
    records := fun c => if c = "R" then some ⟨"R", 0, [("v", int)]⟩ else none
    accessors := fun f => if f = "v" then some ("R", 0) else none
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

private def input (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) :
    Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or
      (if name = "Sh.isA" then some testerDecl else if name = "v" then some accessorDecl else standardDecl name) }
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
#guard reflect_entry% "bCall" (accepted (withLocal bCall) && (rowOf (withLocal bCall) "f").isSome)
#guard reflect_entry% "bElseIf" (accepted (one1 bElseIf) && (rowOf (one1 bElseIf) "f").isSome)
#guard reflect_entry% "bOr" (accepted (one1 bOr) && (rowOf (one1 bOr) "f").isSome)
#guard reflect_entry% "bNot" (accepted (one1 bNot) && (rowOf (one1 bNot) "f").isSome)
#guard reflect_entry% "bPipe" (accepted (withLocal bPipe) && (rowOf (withLocal bPipe) "f").isSome)
#guard reflect_entry% "bList" (accepted (one1 bList) && (rowOf (one1 bList) "f").isSome)
#guard reflect_entry% "bCallCond" (accepted (withLocal bCallCond) && (rowOf (withLocal bCallCond) "f").isSome)

-- 節の中身: `if`、束縛、`and`、リストの `match`、`List.length`。
#guard reflect_entry% "bIf" (accepted (one1 bIf) && match clausesOf (one1 bIf) "f" with
  | some [⟨.le (.var 0) (.integer 0), .integer 0⟩, ⟨.not (.le (.var 0) (.integer 0)), .var 0⟩] => true
  | _ => false)
#guard reflect_entry% "bBind" (accepted (one1 bBind) && match clausesOf (one1 bBind) "f" with
  | some [⟨.truth, .var 0⟩] => true
  | _ => false)
#guard reflect_entry% "bAnd" (accepted (one1 bAnd) && match clausesOf (one1 bAnd) "f" with
  | some [⟨.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (.integer 9)), .boolean true⟩,
      ⟨.not (.and (.le (.integer 0) (.var 0)) (.lt (.var 0) (.integer 9))), .boolean false⟩] => true
  | _ => false)
#guard reflect_entry% "bMatchList" (accepted (one1 bMatchList) && match clausesOf (one1 bMatchList) "f" with
  | some [⟨.eq (.measure .listLength (.var 0)) (.integer 0), .integer 0⟩,
      ⟨.and (.not (.eq (.measure .listLength (.var 0)) (.integer 0))) (.le (.integer 1) (.measure .listLength (.var 0))),
        .app (.builtin .listAt) _ [some (.var 0), some (.integer 0)]⟩] => true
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

/-- `addY(p: PI, y: Integer)` の `return match p with case PI(a, _) => a + y end match`（腕の中で `a` が 0、`y` が 2）。 -/
private def addY : Def := rdecl2 "p" "y" (.data "PI" []) int int (ret int (.matchE int (.local 1)
  (.cons [⟨.con none "PI" [.var, .wild], [0]⟩] none (.last (.binary .add int (.local 0) (.local 2))) .nil)))
#guard reflect_entry% "addY" (accepted (one1 addY) && match clausesOf (one1 addY) "f" with
  | some [⟨.constructorIs (.var 1) "PI", .add (.field ⟨"PI", "PI", 0, .integer⟩ (.var 1)) (.var 0)⟩] => true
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

end
end Benitoite.Release.Refinement.Surface.ReflectBodyEntryExamples
