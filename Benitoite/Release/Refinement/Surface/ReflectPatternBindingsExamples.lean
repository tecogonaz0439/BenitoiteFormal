import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.ReflectPatternBindings

/-! # パターンの束縛の対応の例

本体の写しのパターンの束縛と型付けの束縛型の対応（`ReflectPatternBindings`）を、具体の入力で照らす。

- 構成子の宣言と record の宣言の欄の型が食い違う内部の入力で、写しの値の欄の型は構成子の宣言の欄であり、型付けと同じ
  sort を読む。record の宣言の欄の篩の中の呼出しは、別に辺として集める。
- 照合する型の型引数が外側の値変数を参照する篩型のとき、`match` の腕の型付け（`k = 1`）の欄の型は、写しの欄の型の自由な
  値変数を一つずらした型である。
- 腕の選択肢: 一つの選択肢、束縛の無い二つの選択肢、異なる順の束縛、重複した位置、範囲の外の位置、同じ sort の二つの束縛。
- 定数の式の中で局所を読む関数は、型付けが断る。

入力の作りは `RecordPositionExamples` と同じである（利用者の data に `AB.A(Integer, Boolean)`・`AB.B(Boolean, Integer)` を
足し、record `R` の宣言の欄の型を引数にした）。
-/
namespace Benitoite.Release.Refinement.Surface.ReflectPatternBindingsExamples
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
  else if c = "AB.A" then some ⟨"AB", 0, [int, bool]⟩
  else if c = "AB.B" then some ⟨"AB", 0, [bool, int]⟩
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
  else if d = "AB" then ["AB.A", "AB.B"]
  else []
private def userInfo : DataName → Option DataVarianceDecl := fun d =>
  if d = "Box" then some ⟨1, [.covariant], [], []⟩
  else if d = "Pair" || d = "PI" || d = "R" || d = "R2" || d = "RS" || d = "RW" || d = "Sh" || d = "AB" then some ⟨0, [], [], []⟩
  else none
private def userData : List DataName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "Sh", "AB"]
private def userCtorNames : List ConName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "Sh.A", "Sh.B", "AB.A", "AB.B"]

private def lookup (defs : List (String × Def)) (f : FunName) : Option Def := (defs.find? (·.1 == f)).map (·.2)

private def source (defs : List (String × Def)) (rv : Ty := .base .integer) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => (userCons c).or ((StandardModel.program []).cons c)
    conFields := fun c => if c = "R" then some ["v"] else if c = "R2" then some ["v", "flag"]
      else if c = "RS" then some ["name"] else if c = "RW" then some ["inner"] else none
    records := fun c => if c = "R" then some ⟨"R", 0, [("v", rv)]⟩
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
    reflectNames := (defs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }

private def testerDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "Sh" []], ret := bool, eff := Eff.empty }
private def accessorDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "R" []], ret := int, eff := Eff.empty }
private def nameDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "RS" []], ret := str, eff := Eff.empty }
private def innerDecl : FunDecl :=
  { tparams := [], neffs := 0, names := ["value"], params := [.data "RW" []], ret := .data "RS" [], eff := Eff.empty }

private def input (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none)
    (rv : Ty := .base .integer) : Check.Input where
  D := { (source defs rv).declarations with
    funs := fun name => ((source defs rv).declarations.funs name).or
      (if name = "Sh.isA" then some testerDecl else if name = "v" then some accessorDecl
        else if name = "name" then some nameDecl else if name = "inner" then some innerDecl else standardDecl name) }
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
  formation := { atoms := StandardSupport.atoms, ctors := (source defs rv).dataConstructors }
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

private def typed (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none)
    (rv : Ty := .base .integer) : Bool :=
  (CheckTables.checkProgram (input defs choice rv) (source defs rv)).toBool
private def entryOk (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) : Bool :=
  (source defs).reflectEntryOk (input defs choice)
private def accepted (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none)
    (rv : Ty := .base .integer) : Bool :=
  (CheckAccept.checkProgramAccepted (input defs choice rv) accept (source defs rv)).toBool

/-- `@reflect` の無い関数（一般の検査だけを通す）。 -/
private def pdecl (param r : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := ["x"], params := [param], ret := r, eff := Eff.empty, body := body }
private def one1 (d : Def) : List (String × Def) := [("f", d)]
private def rTy : Ty := .data "R" []
private def r2Ty : Ty := .data "R2" []
private def rwTy : Ty := .data "RW" []
/-- `let pat = x; rest`（`x` は `.local 0`）。 -/
private def bindBody (pat : Pattern) (ty : Ty) (rest : Block) : Block := .bindPat .bind pat ty (.local 0) rest
/-- 型の等しさ（`tyCompare` は等しいときだけ `.eq`）。 -/
private def tyIs (a b : Ty) : Bool := tyCompare a b == .eq
private def tysAre (as bs : List Ty) : Bool := as.length == bs.length && (as.zip bs).all fun x => tyIs x.1 x.2
private def rowOf (defs : List (String × Def)) (f : FunName) (rv : Ty := .base .integer) : Option LogicDef :=
  ((source defs rv).reflectDefs (input defs (fun _ => none) rv)).lookup f
private def clausesOf (defs : List (String × Def)) (f : FunName) (rv : Ty := .base .integer) :
    Option (List LogicClause) :=
  (rowOf defs f rv).map (·.clauses)
private def benv (defs : List (String × Def)) (rv : Ty := .base .integer) : ReflectBodyEnv :=
  (source defs rv).reflectBodyEnv (input defs (fun _ => none) rv).formation (.ofInput (input defs (fun _ => none) rv)) "f"
private def tdecls (defs : List (String × Def)) (rv : Ty := .base .integer) : ReflectTermEnv :=
  (source defs rv).reflectTermDecls []
private def okPat : Pattern := .record "R" 1 [0] [.var]
private def slotInt : SortSlot := .fixed .integer
private def slotBool : SortSlot := .fixed .boolean
private def tyPat (defs : List (String × Def)) (rv : Ty) (p : Pattern) (a : Ty) : Option (List SortSlot) :=
  (CheckPatterns.surfacePatTy (input defs (fun _ => none) rv).formation (input defs (fun _ => none) rv).D p a).map
    (·.map Ty.reflectSlot)
private def reflPat (defs : List (String × Def)) (rv : Ty) (p : Pattern) (a : Ty) : Option (List SortSlot) :=
  (p.reflectMatch? (benv defs rv) (some (.var 0)) a).map (·.2.map (·.2.reflectSlot))

/-! ## 二つの宣言の表が食い違う内部の入力

`R` の構成子の宣言の欄は `[Integer]`、record の宣言の欄は `v: Boolean` とする。この例は、二つの宣言の不一致を言語として
認めるものではない（通常の宣言では、二つの表は同じ record の宣言に由来する）。内部の表が独立でも、写しが型付けと同じ値の型
（構成子の宣言の欄）を読むことを確かめる。 -/

/-- `let R(v: x) = x; x`（`@reflect`、返す型は `Integer`）。 -/
private def fRecDefs : List (String × Def) :=
  one1 (rdecl "x" rTy int (.bindPat .bind okPat rTy (.local 0) (.last (.local 0))))
/-- 結果が `R` の欄の位置 0 の、整数の欄の項（`.field r (.var 0)`）か。 -/
private def isIntegerFieldOfVar0 : Option (List LogicClause) → Bool
  | some [c] =>
    match c.result with
    | .field r (.var 0) => r.owner == "R" && r.constructor == "R" && r.position == 0 && r.result == .integer
    | _ => false
  | _ => false

-- 写しの環境の欄の型（値の型）は構成子の宣言の欄。
#guard reflect_entry% "mismatch fieldTys"
  (tysAre ((benv fRecDefs bool).fieldTys "R") [Ty.base .integer])
-- 式を項へ写す環境の構成子の欄も構成子の宣言の欄。
#guard reflect_entry% "mismatch conOf"
  (match (tdecls fRecDefs bool).conOf "R" with
    | some ("R", 0, [Ty.base .integer]) => true
    | _ => false)
-- 篩の中の呼出しを集める欄の型は record の宣言の欄（ここでは `Boolean`）。
#guard reflect_entry% "mismatch conFieldTys"
  (tysAre ((source fRecDefs bool).conFieldTys "R") [Ty.base .boolean])
-- パターンの型付けと写しの束縛の sort の列は、どちらも構成子の宣言の欄の `integer`。
#guard reflect_entry% "mismatch typing slots" (tyPat fRecDefs bool okPat rTy == some [slotInt])
#guard reflect_entry% "mismatch reflect slots" (reflPat fRecDefs bool okPat rTy == some [slotInt])
-- `bindPat` の結果の項は、`R` の位置 0 の整数の欄の項。
#guard reflect_entry% "mismatch typed" (typed fRecDefs (rv := bool))
#guard reflect_entry% "mismatch row" ((rowOf fRecDefs "f" bool).isSome)
#guard reflect_entry% "mismatch bindPat field" (isIntegerFieldOfVar0 (clausesOf fRecDefs "f" bool))
-- 宣言が一致する入力でも同じ項。
#guard reflect_entry% "agree bindPat field" (isIntegerFieldOfVar0 (clausesOf fRecDefs "f"))
-- 返す型を `Boolean`（record の宣言の欄の型）にした同じ本体は、型付けが断る。
#guard reflect_entry% "mismatch bool result rejected"
  (!typed (one1 (rdecl "x" rTy bool (.bindPat .bind okPat rTy (.local 0) (.last (.local 0))))) (rv := bool))

/-! ## 篩を持つ record の欄の型の二つの出所

`Pair(left: Integer, right: Integer{v | v = g(n: left)})` を構成する関数 `f` と、`f` を呼ぶ関数 `g`。写しが値の型として
読む欄は構成子の宣言の欄（篩の無い `Integer`）で、篩の中の呼出しを集める欄は record の宣言の欄（篩を含む）である。篩の
中の `g` の呼出しは `f` の辺になり、`f` と `g` は同じ成分である。 -/

private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def intSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }
private def callTerm (f : FunName) (t : Term) : Term := .app (.defined f) intSig [some t]
private def call1 (f : FunName) (label : String) (e : Expr) : Expr :=
  .call (.funName f [] []) [some label] [0] (one e)
private def decl1 (name : String) (param ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := noEff, reflect := some {},
    body := body }
private def rightTy : Ty := .refined int (.eq (.var 0) (callTerm "g" (.var 1)))
private def refinedRecord : Program where
  defs := fun f =>
    if f = "f" then some (decl1 "n" (.refined int nonNegative) int
      (.last (.returnE int (call1 "Pair.left" "pair"
        (.record "Pair" [] [0, 1] (.cons (.local 0) (.cons (.local 0) .nil)))))))
    else if f = "g" then some (decl1 "n" (.refined int nonNegative) int (.last (.returnE int (call1 "f" "n" (.local 0)))))
    else none
  cons := fun c => if c = "Pair" then some ⟨"Pair", 0, [int, int]⟩ else none
  records := fun c => if c = "Pair" then some ⟨"Pair", 0, [("left", int), ("right", rightTy)]⟩ else none
  accessors := fun f => if f = "Pair.left" then some ("Pair", 0) else none
  reflectNames := ["f", "g"]

#guard reflect_entry% "refined value fields" (tysAre (refinedRecord.reflectValueFieldTys "Pair") [int, int])
#guard reflect_entry% "refined record fields" (tysAre (refinedRecord.conFieldTys "Pair") [int, rightTy])
#guard reflect_entry% "refined record fields differ" (!tysAre (refinedRecord.conFieldTys "Pair") [int, int])
#guard (refinedRecord.reflectEdges {} "f").contains "g"
#guard (refinedRecord.reflectEdges {} "g").contains "f"
#guard refinedRecord.reflectSameComponent {} "f" "g"

/-! ## 照合する型のずらし（`k = 0` と `k = 1`）

`Box<A>(A)` を `Box[Integer{v | v = x}]` に当てる。`x` は照合する値を文脈に積む前からある局所（篩の中で番号 1、篩の
束縛変数 `v` が番号 0）である。写しの欄の型はその篩型で、`match` の腕の型付け（照合する型は `sr.shiftV 1 0`）の欄の型は、
自由な値変数（`x`）の番号だけが一つ増え、篩の束縛変数の番号は変わらない。`bindPat` の型付け（`k = 0`）は写しと同じ型。 -/

private def eqX : Ty := .refined int (.eq (.var 0) (.var 1))
private def boxEqX : Ty := .data "Box" [eqX]
private def fq : CheckFormation.Input := (input fRecDefs).formation
private def boxVarPat : Pattern := .con none "Box" [.var]

-- 写しの欄の型（照合する型 `boxEqX` の型引数で具体化）は篩型 `eqX`。
#guard reflect_entry% "k1 reflect field"
  (match (benv fRecDefs).conFields? "Box" boxEqX with
    | some ("Box", fs) => tysAre fs [eqX]
    | _ => false)
-- `k = 1` の型付けの欄の型: 自由な値変数が番号 2 に、篩の束縛変数は番号 0 のまま。
#guard reflect_entry% "k1 typing field"
  (tyIs (CheckFormation.substTy fq [eqX.shiftV 1 0] [] (.tvar 0)) (.refined int (.eq (.var 0) (.var 2))))
-- 一般の定理の等式の具体の場合。
#guard reflect_entry% "k1 shift commutes"
  (tyIs (CheckFormation.substTy fq [eqX.shiftV 1 0] [] (.tvar 0)) ((CheckFormation.substTy fq [eqX] [] (.tvar 0)).shiftV 1 0))
-- ずらしは型を実際に変える。
#guard reflect_entry% "k1 shift changes" (!tyIs (eqX.shiftV 1 0) eqX)
-- `k = 0` の型付けの欄の型は写しの欄の型そのもの。
#guard reflect_entry% "k0 typing field" (tyIs (CheckFormation.substTy fq [eqX] [] (.tvar 0)) eqX)
-- 束縛の型: 写しは `eqX`、型付けは `k = 1` で番号 2 を読む型、`k = 0` で `eqX`。sort の位置はどれも `integer`。
#guard reflect_entry% "k1 reflect binding"
  (match (boxVarPat.reflectMatch? (benv fRecDefs) (some (.var 0)) boxEqX).map (·.2.map (·.2)) with
    | some ts => tysAre ts [eqX]
    | none => false)
#guard reflect_entry% "k1 typing binding"
  (match CheckPatterns.surfacePatTy fq (input fRecDefs).D boxVarPat (boxEqX.shiftV 1 0) with
    | some ts => tysAre ts [.refined int (.eq (.var 0) (.var 2))]
    | none => false)
#guard reflect_entry% "k0 typing binding"
  (match CheckPatterns.surfacePatTy fq (input fRecDefs).D boxVarPat boxEqX with
    | some ts => tysAre ts [eqX]
    | none => false)
#guard reflect_entry% "k1 slots" (tyPat fRecDefs int boxVarPat (boxEqX.shiftV 1 0) == some [slotInt])
#guard reflect_entry% "k0 slots" (tyPat fRecDefs int boxVarPat boxEqX == reflPat fRecDefs int boxVarPat boxEqX)

/-! ## 腕の選択肢

型付けの腕の束縛型（`CheckPatterns.altsTy`。照合する型は `sr.shiftV 1 0`）と、写しの選択肢の束縛
（`reflectAlternatives?`・`reflectAltSelections?`）の sort の位置の列を比べる。 -/

private def abTy : Ty := .data "AB" []
private def piTy : Ty := .data "PI" []
private def altsTyOf (alts : List Alternative) (a : Ty) : Option (List Ty) :=
  CheckPatterns.altsTy fq (input fRecDefs).D.core (Alternative.toCoreList alts) (a.shiftV 1 0)
private def altsSlots (alts : List Alternative) (a : Ty) : Option (List SortSlot) :=
  (altsTyOf alts a).map (·.map Ty.reflectSlot)
private def oneSlots (alts : List Alternative) (a : Ty) : Option (List SortSlot) :=
  (reflectAlternatives? (benv fRecDefs) (some (.var 0)) a alts).map (·.2.map (·.2.reflectSlot))
private def selSlots (alts : List Alternative) (a : Ty) : Option (List (List SortSlot)) :=
  (reflectAltSelections? (benv fRecDefs) (some (.var 0)) a alts).map (·.map (·.2.map (·.2.reflectSlot)))

/-- 一つの選択肢 `AB.A(i, b)`。 -/
private def oneAlt : List Alternative := [⟨.con none "AB.A" [.var, .var], [0, 1]⟩]
/-- 束縛の無い二つの選択肢 `1 | 2`。 -/
private def constAlts : List Alternative := [⟨.integer ⟨1, by decide⟩, []⟩, ⟨.integer ⟨2, by decide⟩, []⟩]
/-- 異なる順の束縛 `AB.A(i, b) | AB.B(b, i)`（選択肢の束縛の位置は `[0, 1]` と `[1, 0]`）。 -/
private def swapAlts : List Alternative :=
  [⟨.con none "AB.A" [.var, .var], [0, 1]⟩, ⟨.con none "AB.B" [.var, .var], [1, 0]⟩]
/-- 重複した位置 `[0, 0]`。 -/
private def dupAlts : List Alternative :=
  [⟨.con none "AB.A" [.var, .var], [0, 1]⟩, ⟨.con none "AB.B" [.var, .var], [0, 0]⟩]
/-- 範囲の外の位置 `[1, 5]`。 -/
private def outAlts : List Alternative :=
  [⟨.con none "AB.A" [.var, .var], [0, 1]⟩, ⟨.con none "AB.B" [.var, .var], [1, 5]⟩]
/-- 同じ sort の二つの束縛 `PI(a, b) | PI(b, a)`。 -/
private def piAlts : List Alternative :=
  [⟨.con none "PI" [.var, .var], [0, 1]⟩, ⟨.con none "PI" [.var, .var], [1, 0]⟩]
/-- 選んだ束縛の項の欄の位置の列。 -/
private def selPositions (alts : List Alternative) (a : Ty) : Option (List (List Nat)) :=
  (reflectAltSelections? (benv fRecDefs) (some (.var 0)) a alts).map (·.map (·.2.map fun b =>
    match b.1 with
    | some (.field r _) => r.position
    | _ => 99))

#guard reflect_entry% "one alt typing" (altsSlots oneAlt abTy == some [slotInt, slotBool])
#guard reflect_entry% "one alt reflect" (oneSlots oneAlt abTy == some [slotInt, slotBool])
#guard reflect_entry% "const alts typing" (altsSlots constAlts int == some [])
#guard reflect_entry% "const alts reflect" (oneSlots constAlts int == some [])
-- 束縛のある複数の選択肢は `reflectAlternatives?` では写さず、`reflectAltSelections?` で選ぶ。
#guard reflect_entry% "swap alts one none" ((reflectAlternatives? (benv fRecDefs) (some (.var 0)) abTy swapAlts).isNone)
#guard reflect_entry% "swap alts typing" (altsSlots swapAlts abTy == some [slotInt, slotBool])
#guard reflect_entry% "swap alts reflect" (selSlots swapAlts abTy == some [[slotInt, slotBool], [slotInt, slotBool]])
-- 重複した位置は型付けが断る（`Perm`）。写しは選べる（並べ替えの条件は型付けの側にある）。
#guard reflect_entry% "dup alts typing" ((altsTyOf dupAlts abTy).isNone)
#guard reflect_entry% "dup alts reflect" (selSlots dupAlts abTy == some [[slotInt, slotBool], [slotBool, slotBool]])
-- 範囲の外の位置は、型付けも写しも断る。
#guard reflect_entry% "out alts typing" ((altsTyOf outAlts abTy).isNone)
#guard reflect_entry% "out alts reflect" ((selSlots outAlts abTy).isNone)
-- 同じ sort の二つの束縛: sort の列は同じで、選んだ項の欄の位置は選択肢ごとに入れ替わる。
#guard reflect_entry% "pi alts typing" (altsSlots piAlts piTy == some [slotInt, slotInt])
#guard reflect_entry% "pi alts reflect" (selSlots piAlts piTy == some [[slotInt, slotInt], [slotInt, slotInt]])
#guard reflect_entry% "pi alts positions" (selPositions piAlts piTy == some [[0, 1], [1, 0]])
-- 空の選択肢の列: 写しは計算上は成功し得るが、型付けが断る。
#guard reflect_entry% "empty alts reflect" ((reflectAlternatives? (benv fRecDefs) (some (.var 0)) abTy []).isSome)
#guard reflect_entry% "empty alts typing" ((altsTyOf [] abTy).isNone)

/-- 異なる順の束縛の選択肢に guard を付けた腕: `case AB.A(i, b) | AB.B(b, i) if b => i case _ => 0`。腕の中では `b` が
局所 0、`i` が局所 1。一つ目の選択肢で照合して guard が偽の値（`AB.A(1, false)`）は、二つ目の選択肢を試さずに次の腕へ進む:
写しの三つ目の節の条件は、二つの選択肢の「照合 ∧ guard」の和の否定である。各選択肢の節の結果は、その選択肢の構成子の
`i` の欄（`AB.A` の位置 0、`AB.B` の位置 1）。 -/
private def guardSwap : Def := rdecl "x" abTy int (ret int (.matchE int (.local 0)
  (.cons swapAlts (some (.local 0)) (.last (.local 1)) (.cons [⟨.wild, []⟩] none (.last (lit 0)) .nil))))
private def gsClauses : Option (List LogicClause) := clausesOf (one1 guardSwap) "f"
#guard reflect_entry% "guard swap typed" (typed (one1 guardSwap))
#guard reflect_entry% "guard swap accepted" (accepted (one1 guardSwap))
#guard reflect_entry% "guard swap three clauses" ((gsClauses.map List.length) == some 3)
#guard reflect_entry% "guard swap first field"
  (match gsClauses with
    | some (c :: _) => match c.result with
      | .field r _ => r.constructor == "AB.A" && r.position == 0 && r.result == .integer
      | _ => false
    | _ => false)
#guard reflect_entry% "guard swap second field"
  (match gsClauses with
    | some (_ :: c :: _) => match c.result with
      | .field r _ => r.constructor == "AB.B" && r.position == 1 && r.result == .integer
      | _ => false
    | _ => false)
#guard reflect_entry% "guard swap exclusion"
  (match gsClauses with
    | some [_, _, c] => (match c.guard with | .not (.or _ _) => true | _ => false) && (match c.result with
      | .integer 0 => true
      | _ => false)
    | _ => false)

/-- 異なる順の束縛の選択肢を持つ腕の写しの束縛は、型付けの腕の束縛型と位置ごとに対応する（一般の補題の当て方）。 -/
example (q : Check.Input) (B : ReflectBodyEnv) (sr : Ty) (st : Option Term) (δ : List Ty)
    (sel : List (Pred × List (Option Term × Ty))) (hD : ReflectPatternDeclsAgree q B) (hq : q.formation.Sound q.D.core)
    (hs : sr.Support (· ∈ q.formation.atoms))
    (hδ : CheckPatterns.altsTy q.formation q.D.core (Alternative.toCoreList swapAlts) (sr.shiftV 1 0) = some δ)
    (hr : reflectAltSelections? B st sr swapAlts = some sel) :
    ∀ r ∈ sel, δ.map Ty.reflectSlot = r.2.map fun x => x.2.reflectSlot :=
  reflectAltSelections?_bindSlots hD hq hs hδ hr

/-! ## 定数の式の中で局所を読む関数

定数の式（`const t (…)`）の検査は局所を全て隠すので、局所を引数に渡す呼出しは型付けが断る。写しの断片の判定は通る
（写しの成否と型付けの成否は別に確かめる）。定数の式の外の同じ呼出しは通る。 -/

private def bLocal : Def := rdecl "n" int int (ret int (.local 0))
private def fListD : Def := rdecl "xs" ints int (ret int (lit 0))
private def f2D : Def := rdecl2 "a" "b" int int int (ret int (.local 1))
private def callL (args : Exprs) : Expr := .call (.funName "fLocal" [] []) [some "n"] [0] args
private def h1 : Def := rdecl "x" int int (ret int (.constE int (callL (one (.local 0)))))
private def h2 : Def := rdecl "x" int int (ret int (.constE int (callL (one (.paren (.local 0))))))
private def h3 : Def := rdecl "x" int int (ret int (.constE int
  (.call (.funName "fList" [] []) [some "xs"] [0] (one (.list int (one (.local 0)))))))
private def h4 : Def := rdecl "x" int int (ret int (.constE int
  (.call (.funName "f2" [] []) [some "a", some "b"] [0, 1] (.cons (.local 0) (one (.binary .add int (lit 1) (lit 2)))))))
private def c1 : Def := rdecl "x" int int (ret int (callL (one (.local 0))))
private def defsOf (d : Def) : List (String × Def) := [("fLocal", bLocal), ("fList", fListD), ("f2", f2D), ("f", d)]

#guard reflect_entry% "h1 rejected" (!typed (defsOf h1))
#guard reflect_entry% "h1 reflectOk" (h1.body.reflectOk (ReflectEnv.ofProgramWithWidening (source (defsOf h1))) true)
#guard reflect_entry% "h1 no row" ((rowOf (defsOf h1) "f").isNone)
#guard reflect_entry% "h1 not accepted" (!accepted (defsOf h1))
#guard reflect_entry% "h2 rejected" (!typed (defsOf h2))
#guard reflect_entry% "h2 reflectOk" (h2.body.reflectOk (ReflectEnv.ofProgramWithWidening (source (defsOf h2))) true)
#guard reflect_entry% "h2 no row" ((rowOf (defsOf h2) "f").isNone)
#guard reflect_entry% "h3 rejected" (!typed (defsOf h3))
#guard reflect_entry% "h3 reflectOk" (h3.body.reflectOk (ReflectEnv.ofProgramWithWidening (source (defsOf h3))) true)
#guard reflect_entry% "h3 no row" ((rowOf (defsOf h3) "f").isNone)
#guard reflect_entry% "h4 rejected" (!typed (defsOf h4))
#guard reflect_entry% "h4 reflectOk" (h4.body.reflectOk (ReflectEnv.ofProgramWithWidening (source (defsOf h4))) true)
#guard reflect_entry% "h4 no row" ((rowOf (defsOf h4) "f").isNone)
#guard reflect_entry% "c1 typed" (typed (defsOf c1))
#guard reflect_entry% "c1 row" ((rowOf (defsOf c1) "f").isSome)
#guard reflect_entry% "c1 accepted" (accepted (defsOf c1))

/-! ## 判定の関数の表が構成子の宣言の無い構成子を指す名前

型付けの関数の検索（`Program.lookupFun`）と断片の判定（`Program.reflectFunKind`）は、判定の関数の表が指す構成子の宣言が
無い名前を判定の関数としない。本体の写しの `testerOf` も同じ名前に構成子を返さないので、写しは判定の関数として写さない。
幅を広げる変換と同名のとき、型付けは補完の標準の宣言（`UnsignedInteger8 → Integer`）を引き、断片の判定と写しは
どちらも幅を広げる変換として読む（行の節は一つで、結果は仮引数の変数）。 -/

private def withTesters (defs : List (String × Def)) (tst : FunName → Option ConName) : Program :=
  { source defs with testers := tst }
private def inputT (p : Program) (defs : List (String × Def)) : Check.Input :=
  { input defs with
    D := { p.declarations with funs := fun name => (p.declarations.funs name).or (standardDecl name) }
    formation := { atoms := StandardSupport.atoms, ctors := p.dataConstructors } }
private def typedT (p : Program) (defs : List (String × Def)) : Bool :=
  (CheckTables.checkProgram (inputT p defs) p).toBool
private def acceptedT (p : Program) (defs : List (String × Def)) : Bool :=
  (CheckAccept.checkProgramAccepted (inputT p defs) accept p).toBool
private def rowT (p : Program) (defs : List (String × Def)) : Option LogicDef :=
  (p.reflectDefs (inputT p defs)).lookup "f"
private def wName : FunName := "UnsignedInteger8.toInteger"
private def u8 : Ty := .base .byte
private def tstWZ : FunName → Option ConName := fun f => if f = wName then some "Zz" else none
private def callW (e : Expr) : Expr := .call (.funName wName [] []) [some "b"] [0] (one e)
private def w5 : Def := rdecl "x" u8 int (ret int (callW (.local 0)))
private def p5 : Program := withTesters (one1 w5) tstWZ
private def isVar0 (r : Option LogicDef) : Bool :=
  match r.map (·.clauses) with
  | some [c] => match c.result with | .var 0 => true | _ => false
  | _ => false

#guard reflect_entry% "undeclared tester kind" ((p5.reflectFunKind wName).isNone)
#guard reflect_entry% "undeclared testerOf" (((p5.reflectBodyEnv (inputT p5 (one1 w5)).formation
  (.ofInput (inputT p5 (one1 w5))) "f").testerOf wName).isNone)
#guard reflect_entry% "undeclared widening" ((ReflectEnv.ofProgramWithWidening p5).widening wName)
#guard reflect_entry% "undeclared typed" (typedT p5 (one1 w5))
#guard reflect_entry% "undeclared ok" (w5.body.reflectOk (ReflectEnv.ofProgramWithWidening p5) true)
#guard reflect_entry% "undeclared one clause, result var" (isVar0 (rowT p5 (one1 w5)))
#guard reflect_entry% "undeclared ret int" ((rowT p5 (one1 w5)).map (·.sig.result) == some (.fixed .integer))
#guard reflect_entry% "undeclared accepted" (acceptedT p5 (one1 w5))

/-- 判定の関数の表が構成子の宣言のある構成子（`Sh.A`）を指す同名の名前は、判定の関数として写し、幅を広げる変換に
しない（四つの分類は排他）。 -/
private def tstWA : FunName → Option ConName := fun f => if f = wName then some "Sh.A" else none
private def p4 : Program := withTesters (one1 w5) tstWA
#guard reflect_entry% "declared tester kind" (p4.isReflectTester wName)
#guard reflect_entry% "declared testerOf" ((p4.reflectBodyEnv (inputT p4 (one1 w5)).formation
  (.ofInput (inputT p4 (one1 w5))) "f").testerOf wName == some "Sh.A")
#guard reflect_entry% "declared not widening" ((ReflectEnv.ofProgramWithWidening p4).widening wName == false)

/-- 欄の参照の表が構成子の宣言のある構成子（`R` の位置 0）を指す同名の名前は、欄の参照として扱い、断片の判定と式を
論理の項へ写す環境のどちらでも幅を広げる変換にしない（四つの分類は排他）。 -/
private def pA : Program :=
  { source (one1 w5) with accessors := fun f => if f = wName then some ("R", 0) else (source (one1 w5)).accessors f }
#guard reflect_entry% "accessor kind" (pA.isReflectAccessor wName)
#guard reflect_entry% "accessor not widening" ((ReflectEnv.ofProgramWithWidening pA).widening wName == false)
#guard reflect_entry% "accessor term not widening" ((pA.reflectTermDecls []).widening wName == false)

/-! ## 呼出しとパイプの写し

呼出しの写しの分岐（`@reflect` の関数・幅を広げる変換・組込み）と、パイプの右辺の二つの形（関数の名前、呼出し）を、
型付けに通る入力で照らす。どれも型付けに通り、写しの行が一つの節を持ち、節の結果は呼出しの分岐が作る項である。
`String.matches` の定数のパターンの位置は、断片の条件が判定を省き、引数の計画が確かめた文字列の項を置く。 -/

private def idDef : Def := rdecl "y" int int (ret int (.local 0))
private def addDef : Def := rdecl2 "a" "b" int int int (ret int (.local 1))
private def callG (e : Expr) : Expr := .call (.funName "g" [] []) [some "y"] [0] (one e)
private def resultOf (r : Option LogicDef) : Option Term :=
  match r.map (·.clauses) with
  | some [c] => some c.result
  | _ => none
private def isCallOf (g : FunName) (r : Option LogicDef) : Bool :=
  match resultOf r with
  | some (.app (.defined n) _ _) => n == g
  | _ => false

/-- `@reflect` の関数の呼出し `g(y: x)`。 -/
private def callDefs : List (String × Def) := [("g", idDef), ("f", rdecl "x" int int (ret int (callG (.local 0))))]
#guard reflect_entry% "call reflect typed" (typed callDefs)
#guard reflect_entry% "call reflect row" ((rowOf callDefs "f").isSome)
#guard reflect_entry% "call reflect result" (isCallOf "g" (rowOf callDefs "f"))
#guard reflect_entry% "call reflect ret int" ((rowOf callDefs "f").map (·.sig.result) == some (.fixed .integer))

-- 幅を広げる変換の呼出し `UnsignedInteger8.toInteger(b: x)`（標準の宣言の補完で型付けする）。
#guard reflect_entry% "call widening typed" (typed (one1 w5))
#guard reflect_entry% "call widening result var" (isVar0 (rowOf (one1 w5) "f"))

/-- 組込みの呼出し `List.length(xs: x)`。 -/
private def lenDefs : List (String × Def) :=
  one1 (rdecl "xs" ints int (ret int (.call (.primName "List.length" [int] [] []) [some "xs"] [0] (one (.local 0)))))
#guard reflect_entry% "call prim typed" (typed lenDefs)
#guard reflect_entry% "call prim row" ((rowOf lenDefs "f").isSome)
#guard reflect_entry% "call prim ret int" ((rowOf lenDefs "f").map (·.sig.result) == some (.fixed .integer))

/-- パイプの右辺が関数の名前 `x |> g`。 -/
private def pipeNameDefs : List (String × Def) :=
  [("g", idDef), ("f", rdecl "x" int int (ret int (.pipe (.local 0) (.funName "g" [] []))))]
#guard reflect_entry% "pipe name typed" (typed pipeNameDefs)
#guard reflect_entry% "pipe name row" ((rowOf pipeNameDefs "f").isSome)
#guard reflect_entry% "pipe name result" (isCallOf "g" (rowOf pipeNameDefs "f"))

/-- パイプの右辺が呼出し `x |> h(b: 1)`（左辺は位置 `0`）。 -/
private def pipeCallDefs : List (String × Def) :=
  [("h", addDef), ("f", rdecl "x" int int (ret int
    (.pipe (.local 0) (.call (.funName "h" [] []) [some "b"] [1] (one (lit 1))))))]
#guard reflect_entry% "pipe call typed" (typed pipeCallDefs)
#guard reflect_entry% "pipe call row" ((rowOf pipeCallDefs "f").isSome)
#guard reflect_entry% "pipe call result" (isCallOf "h" (rowOf pipeCallDefs "f"))

/-- `String.matches` の定数のパターンの位置（位置 `1`）は、引数の計画が文字列の項を置く。 -/
private def matchesArgs : List Expr := [.local 0, .literal (.string "a")]
#guard reflect_entry% "matches plan fixed"
  (match reflectArgPlans (.primName "String.matches" [] [] []) [0, 1] matchesArgs with
   | [.translate, .fixed (.string _) _] => true
   | _ => false)
#guard reflect_entry% "matches args ok" (reflectPrimArgsOk "String.matches" [0, 1] matchesArgs)
#guard reflect_entry% "matches args swapped ok" (reflectPrimArgsOk "String.matches" [1, 0] matchesArgs.reverse)
#guard reflect_entry% "matches args duplicate rejected" (!reflectPrimArgsOk "String.matches" [1, 1] matchesArgs)

/-! ## 呼出しとパイプの全ての形の写し

呼出しの写しの分岐の全て（判定の関数・欄の参照・`@reflect` の関数・組込み）と、パイプの右辺の形を、型付けに通る入力で
照らす。どれも型付けに通り、写しの行の節の結果（真偽値の結果は二つの節の guard）は呼出しの分岐が作る項である。欄の参照は、
単相の record `R` と型引数を持つ record `Box<A>(val: A)` の両方で照らす。 -/

/-- 述語の中に条件を満たす部分があるか（連言・選言・否定を辿る）。 -/
private def predHas (t : Pred → Bool) : Pred → Bool
  | .and a b => t (.and a b) || predHas t a || predHas t b
  | .or a b => t (.or a b) || predHas t a || predHas t b
  | .not a => t (.not a) || predHas t a
  | P => t P
/-- 行が真と偽の二つの節を持ち、真の節の guard が条件を満たす部分を持つか。 -/
private def boolRowWith (t : Pred → Bool) (r : Option LogicDef) : Bool :=
  match r.map (·.clauses) with
  | some [c1, c2] =>
    (match c1.result, c2.result with
     | .boolean true, .boolean false => true
     | _, _ => false) && predHas t c1.guard
  | _ => false
private def isConIsA : Pred → Bool
  | .constructorIs (.var 0) c => c == "Sh.A"
  | _ => false
private def shTy : Ty := .data "Sh" []

/-- 判定の関数の呼出し `Sh.isA(value: x)`。 -/
private def testerCallDefs : List (String × Def) :=
  one1 (rdecl "x" shTy bool (ret bool (.call (.funName "Sh.isA" [] []) [some "value"] [0] (one (.local 0)))))
#guard reflect_entry% "tester call typed" (typed testerCallDefs)
#guard reflect_entry% "tester call row" ((rowOf testerCallDefs "f").isSome)
#guard reflect_entry% "tester call constructorIs" (boolRowWith isConIsA (rowOf testerCallDefs "f"))

/-- 判定の関数のパイプ `x |> Sh.isA`。 -/
private def testerPipeDefs : List (String × Def) :=
  one1 (rdecl "x" shTy bool (ret bool (.pipe (.local 0) (.funName "Sh.isA" [] []))))
#guard reflect_entry% "tester pipe typed" (typed testerPipeDefs)
#guard reflect_entry% "tester pipe row" ((rowOf testerPipeDefs "f").isSome)
#guard reflect_entry% "tester pipe constructorIs" (boolRowWith isConIsA (rowOf testerPipeDefs "f"))

/-- 結果が、所有者 `owner` の位置 0 の整数の欄の、変数 0 の項か。 -/
private def isIntFieldOf (owner : String) (r : Option LogicDef) : Bool :=
  match resultOf r with
  | some (.field fr (.var 0)) => fr.owner == owner && fr.position == 0 && fr.result == .integer
  | _ => false

/-- 単相の record の欄の参照の呼出し `v(value: x)` とパイプ `x |> v`。 -/
private def accCallDefs : List (String × Def) :=
  one1 (rdecl "x" rTy int (ret int (.call (.funName "v" [] []) [some "value"] [0] (one (.local 0)))))
private def accPipeDefs : List (String × Def) :=
  one1 (rdecl "x" rTy int (ret int (.pipe (.local 0) (.funName "v" [] []))))
#guard reflect_entry% "accessor call typed" (typed accCallDefs)
#guard reflect_entry% "accessor call field" (isIntFieldOf "R" (rowOf accCallDefs "f"))
#guard reflect_entry% "accessor pipe typed" (typed accPipeDefs)
#guard reflect_entry% "accessor pipe field" (isIntFieldOf "R" (rowOf accPipeDefs "f"))

/-- 型引数を持つ record `Box<A>(val: A)` と欄の参照の関数 `val`（欄の参照の宣言は `Program.lookupFun` が作る）。 -/
private def withBox (defs : List (String × Def)) : Program :=
  let p := source defs
  { p with
    conFields := fun c => if c = "Box" then some ["val"] else p.conFields c
    records := fun c => if c = "Box" then some ⟨"Box", 1, [("val", .tvar 0)]⟩ else p.records c
    accessors := fun f => if f = "val" then some ("Box", 0) else p.accessors f }
private def boxInt : Ty := .data "Box" [int]
private def boxCallDefs : List (String × Def) :=
  one1 (rdecl "x" boxInt int (ret int (.call (.funName "val" [int] []) [some "value"] [0] (one (.local 0)))))
private def boxPipeDefs : List (String × Def) :=
  one1 (rdecl "x" boxInt int (ret int (.pipe (.local 0) (.funName "val" [int] []))))
#guard reflect_entry% "box accessor kind" ((withBox boxCallDefs).isReflectAccessor "val")
#guard reflect_entry% "box call typed" (typedT (withBox boxCallDefs) boxCallDefs)
#guard reflect_entry% "box call field" (isIntFieldOf "Box" (rowT (withBox boxCallDefs) boxCallDefs))
#guard reflect_entry% "box call ret int"
  ((rowT (withBox boxCallDefs) boxCallDefs).map (·.sig.result) == some (.fixed .integer))
#guard reflect_entry% "box pipe typed" (typedT (withBox boxPipeDefs) boxPipeDefs)
#guard reflect_entry% "box pipe field" (isIntFieldOf "Box" (rowT (withBox boxPipeDefs) boxPipeDefs))

/-- 入れ子の呼出し `h(a: g(y: x), b: 1)`。 -/
private def nestedDefs : List (String × Def) :=
  [("g", idDef), ("h", addDef), ("f", rdecl "x" int int (ret int
    (.call (.funName "h" [] []) [some "a", some "b"] [0, 1] (.cons (callG (.local 0)) (one (lit 1))))))]
private def isNestedCall (r : Option LogicDef) : Bool :=
  match resultOf r with
  | some (.app (.defined n) _ [some (.app (.defined m) _ [some (.var 0)]), some (.integer 1)]) => n == "h" && m == "g"
  | _ => false
#guard reflect_entry% "nested call typed" (typed nestedDefs)
#guard reflect_entry% "nested call row" ((rowOf nestedDefs "f").isSome)
#guard reflect_entry% "nested call result" (isNestedCall (rowOf nestedDefs "f"))

/-- 結果がリストの長さの measure の、変数 0 の項か。 -/
private def isLengthOfVar0 (r : Option LogicDef) : Bool :=
  match resultOf r with
  | some (.measure .listLength (.var 0)) => true
  | _ => false
#guard reflect_entry% "call prim measure" (isLengthOfVar0 (rowOf lenDefs "f"))

/-- 組込みのパイプ `xs |> List.length`。 -/
private def lenPipeDefs : List (String × Def) :=
  one1 (rdecl "xs" ints int (ret int (.pipe (.local 0) (.primName "List.length" [int] [] []))))
#guard reflect_entry% "pipe prim typed" (typed lenPipeDefs)
#guard reflect_entry% "pipe prim row" ((rowOf lenPipeDefs "f").isSome)
#guard reflect_entry% "pipe prim measure" (isLengthOfVar0 (rowOf lenPipeDefs "f"))

/-- 本体の `String.matches(text: x, pattern: "a")`（定数のパターンの位置は引数の計画が置く）。 -/
private def matchesDefs : List (String × Def) :=
  one1 (rdecl "x" str bool (ret bool (.call (.primName "String.matches" [] [] []) [some "text", some "pattern"] [0, 1]
    (.cons (.local 0) (one (.literal (.string "a")))))))
#guard reflect_entry% "matches typed" (typed matchesDefs)
#guard reflect_entry% "matches row" ((rowOf matchesDefs "f").isSome)
#guard reflect_entry% "matches two clauses" (boolRowWith (fun _ => true) (rowOf matchesDefs "f"))

/-- 本体の `String.charactersIn(text: x, minimum: 'a', maximum: 'z')`（写しは述語 `charactersIn` にする）。 -/
private def charsDefs : List (String × Def) :=
  one1 (rdecl "x" str bool (ret bool (.call (.primName "String.charactersIn" [] [] [])
    [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (.cons (.local 0) (.cons (.literal (.character 'a')) (one (.literal (.character 'z'))))))))
private def isCharsVar0 : Pred → Bool
  | .charactersIn (.var 0) lo hi => lo == 'a' && hi == 'z'
  | _ => false
#guard reflect_entry% "charactersIn typed" (typed charsDefs)
#guard reflect_entry% "charactersIn row" ((rowOf charsDefs "f").isSome)
#guard reflect_entry% "charactersIn pred" (boolRowWith isCharsVar0 (rowOf charsDefs "f"))


/-! ## 残りの式とブロックの形、多相の `@reflect` の関数、構成子と record の値の写し

符号の反転（定数の畳み込みと変数）、二項演算（比較・足し算・引き算）、`else if` の連鎖、`else` の無い条件分岐を値を捨てる
文に置いた形、多相の `@reflect` の関数の呼出しとパイプ、パイプの右辺の構成子（`x |> R`）、欄を書く順を替えた record の構成、
record の更新、リストの構成を、型付けに通る入力で照らす。どれも型付けに通り、写しの行の節の結果は形が作る項である。
符号の反転と引き算の演算子の組込みは、この節の入力（`inputN`）だけに足す。 -/

section Remaining

private theorem negate_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.negate.refined" = some StandardModel.Primitive.p458.signature := rfl
private theorem subtract_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.subtract.refined" = some StandardModel.Primitive.p448.signature := rfl
attribute [local cbv_eval] negate_lookup subtract_lookup

/-- 符号の反転と引き算の演算子の組込みを足した入力。 -/
private def inputN (defs : List (String × Def)) : Check.Input :=
  { input defs with
    opPrim := fun op ty => match op, ty with
      | .neg, .base .integer => some ("%Integer.negate.refined", [])
      | .binary .sub, .base .integer => some ("%Integer.subtract.refined", [])
      | op, ty => (input defs).opPrim op ty
    admitsDec := fun name r ts => (input defs).admitsDec name r ts ||
      ((name == "%Integer.negate.refined" || name == "%Integer.subtract.refined") && ts.isEmpty) }
private def typedN (defs : List (String × Def)) : Bool :=
  (CheckTables.checkProgram (inputN defs) (source defs)).toBool
private def rowN (defs : List (String × Def)) : Option LogicDef :=
  ((source defs).reflectDefs (inputN defs)).lookup "f"

/-- `return -x`。 -/
private def negVarDefs : List (String × Def) := one1 (rdecl "x" int int (ret int (.neg int (.local 0))))
#guard reflect_entry% "neg var typed" (typedN negVarDefs)
#guard reflect_entry% "neg var result"
  (match resultOf (rowN negVarDefs) with | some (.neg (.var 0)) => true | _ => false)
/-- `return -(3)`（定数は畳み込む）。 -/
private def negConstDefs : List (String × Def) := one1 (rdecl "x" int int (ret int (.neg int (lit 3))))
#guard reflect_entry% "neg const typed" (typedN negConstDefs)
#guard reflect_entry% "neg const result"
  (match resultOf (rowN negConstDefs) with | some (.integer k) => k == -3 | _ => false)
/-- `return x - 1`。 -/
private def subDefs : List (String × Def) := one1 (rdecl "x" int int (ret int (.binary .sub int (.local 0) (lit 1))))
#guard reflect_entry% "sub typed" (typedN subDefs)
#guard reflect_entry% "sub result"
  (match resultOf (rowN subDefs) with | some (.add (.var 0) (.neg (.integer k))) => k == 1 | _ => false)
/-- `return x + 1`。 -/
private def addDefs : List (String × Def) := one1 (rdecl "x" int int (ret int (.binary .add int (.local 0) (lit 1))))
#guard reflect_entry% "add typed" (typed addDefs)
#guard reflect_entry% "add result"
  (match resultOf (rowOf addDefs "f") with | some (.add (.var 0) (.integer k)) => k == 1 | _ => false)
/-- `return x <= 1`（比較は二つの節の guard）。 -/
private def leDefs : List (String × Def) := one1 (rdecl "x" int bool (ret bool (.binary .le int (.local 0) (lit 1))))
private def isLeVar0One : Pred → Bool
  | .le (.var 0) (.integer 1) => true
  | _ => false
#guard reflect_entry% "le typed" (typed leDefs)
#guard reflect_entry% "le guard" (boolRowWith isLeVar0One (rowOf leDefs "f"))

private def le0 (k : Nat) (h : k ≤ 9223372036854775807 := by decide) : Expr := .binary .le int (.local 0) (lit k h)
/-- `return if x <= 0 { 0 } else if x <= 1 { 1 } else { 2 }`。 -/
private def elseIfDefs : List (String × Def) :=
  one1 (rdecl "x" int int (ret int (.elseIf (le0 0) (.last (lit 0)) (.ite (le0 1) (.last (lit 1)) (.last (lit 2))))))
#guard reflect_entry% "elseIf typed" (typed elseIfDefs)
#guard reflect_entry% "elseIf results"
  (match (rowOf elseIfDefs "f").map (fun r => r.clauses.map (·.result)) with
   | some [Term.integer a, Term.integer b, Term.integer c] => a == 0 && b == 1 && c == 2
   | _ => false)

/-- `if x <= 0 { () }; return x`（`else` の無い条件分岐を、値を捨てる文に置く）。 -/
private def seqDefs : List (String × Def) :=
  one1 (rdecl "x" int int (.seq (.ifOnly (le0 0) (.last .unit)) (ret int (.local 0))))
#guard reflect_entry% "seq ifOnly typed" (typed seqDefs)
#guard reflect_entry% "seq ifOnly result"
  (match resultOf (rowOf seqDefs "f") with | some (.var 0) => true | _ => false)

/-- 多相の `@reflect` の関数 `idPoly<A>(y: A) -> A`。 -/
private def idPolyD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["y"], params := [.tvar 0], ret := .tvar 0,
    eff := Eff.empty, reflect := some {}, body := ret (.tvar 0) (.local 0) }
/-- `idPoly[Boolean](y: x)`。 -/
private def polyCallDefs : List (String × Def) :=
  [("idPoly", idPolyD), ("f", rdecl "x" bool bool (ret bool
    (.call (.funName "idPoly" [bool] []) [some "y"] [0] (one (.local 0)))))]
/-- `idPoly` の一つの引数の適用が真であるという原子。 -/
private def isPolyAtom : Pred → Bool
  | .compare .boolean .eq (.app (.defined n) _ [some _]) (.boolean true) => n == "idPoly"
  | _ => false
/-- 行の結果が真偽値で、`true` を返す節の guard の一つが条件を満たす部分を持つか（真偽値の引数 `x` は二つの場合に分ける
ので、節は二つより多い）。 -/
private def trueClauseWith (t : Pred → Bool) (r : Option LogicDef) : Bool :=
  match r with
  | some d => d.sig.result == .fixed .boolean && d.clauses.any fun c =>
      (match c.result with | .boolean true => true | _ => false) && predHas t c.guard
  | none => false
#guard reflect_entry% "poly call typed" (typed polyCallDefs)
#guard reflect_entry% "poly call guard" (trueClauseWith isPolyAtom (rowOf polyCallDefs "f"))
/-- `x |> idPoly[Boolean]`。 -/
private def polyPipeDefs : List (String × Def) :=
  [("idPoly", idPolyD), ("f", rdecl "x" bool bool (ret bool (.pipe (.local 0) (.funName "idPoly" [bool] []))))]
#guard reflect_entry% "poly pipe typed" (typed polyPipeDefs)
#guard reflect_entry% "poly pipe guard" (trueClauseWith isPolyAtom (rowOf polyPipeDefs "f"))
/-- `xs |> idPoly[List[Integer]] |> List.length`。 -/
private def polyLenDefs : List (String × Def) :=
  [("idPoly", idPolyD), ("f", rdecl "xs" ints int (ret int
    (.pipe (.pipe (.local 0) (.funName "idPoly" [ints] [])) (.primName "List.length" [int] [] []))))]
#guard reflect_entry% "poly length typed" (typed polyLenDefs)
#guard reflect_entry% "poly length result"
  (match resultOf (rowOf polyLenDefs "f") with
   | some (.measure .listLength (.app (.defined n) _ [some (.var 0)])) => n == "idPoly"
   | _ => false)

/-- `x |> R`（パイプの右辺の構成子）。 -/
private def pipeConDefs : List (String × Def) :=
  one1 (rdecl "x" int rTy (ret rTy (.pipe (.local 0) (.conValue "R" [] ["v"] [int]))))
#guard reflect_entry% "pipe con typed" (typed pipeConDefs)
#guard reflect_entry% "pipe con result"
  (match resultOf (rowOf pipeConDefs "f") with | some (.dataValue c [some (.var 0)]) => c == "R" | _ => false)
/-- `R2(flag: true, v: x)`（書く順は宣言の逆、位置は `[1, 0]`）。 -/
private def recSwapDefs : List (String × Def) :=
  one1 (rdecl "x" int r2Ty (ret r2Ty (.record "R2" [] [1, 0] (.cons (.literal (.boolean true)) (one (.local 0))))))
#guard reflect_entry% "record swapped typed" (typed recSwapDefs)
#guard reflect_entry% "record swapped result"
  (match resultOf (rowOf recSwapDefs "f") with
   | some (.dataValue c [some (.var 0), some (.boolean true)]) => c == "R2"
   | _ => false)
/-- `r` の `flag` を `true` に替えた record の更新（書かない欄 `v` は元の値の欄の参照）。 -/
private def updDefs : List (String × Def) :=
  one1 (rdecl "r" r2Ty r2Ty (ret r2Ty (.recordUpdate "R2" [] 2 [1] (.local 0) (one (.literal (.boolean true))))))
#guard reflect_entry% "update typed" (typed updDefs)
#guard reflect_entry% "update result"
  (match resultOf (rowOf updDefs "f") with
   | some (.dataValue c [some (.field fr (.var 0)), some (.boolean true)]) =>
     c == "R2" && fr.owner == "R2" && fr.position == 0 && fr.result == .integer
   | _ => false)
/-- `[x, 1]`。 -/
private def listDefs : List (String × Def) :=
  one1 (rdecl "x" int ints (ret ints (.list int (.cons (.local 0) (one (lit 1))))))
#guard reflect_entry% "list typed" (typed listDefs)
#guard reflect_entry% "list result"
  (match resultOf (rowOf listDefs "f") with | some (.listValue [some (.var 0), some (.integer k)]) => k == 1 | _ => false)

/-- `String.matches` の真の節の guard は、正規表現の全体一致の項の原子を持つ。 -/
private def isRegexAtom : Pred → Bool
  | .compare .boolean .eq (.app (.builtin .regexMatch) _ [some (.var 0), some (.string _)]) (.boolean true) => true
  | _ => false
#guard reflect_entry% "matches regex guard" (boolRowWith isRegexAtom (rowOf matchesDefs "f"))

end Remaining

/-! ## 左辺が定数の定数倍、引数の無い構成子、負のリテラル、`else` の無い条件分岐の結果、整数でないスカラーの比較

左辺が定数の定数倍（`3 * x`）、引数の無い構成子（`.nullCon`）、負のリテラル（`.negInt`）、`else` の無い条件分岐を直に返す
形（真の枝の節と、条件の否定の下の `()` の節の二つ）、文字列の等号（`reflectCompare` の `.compare` の枝）を、型付けに通る
入力で照らす。掛け算と文字列の等号の演算子の組込みは、この節の入力（`inputM`）だけに足す。 -/

section RemainingMore

private theorem multiply_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.multiply" = some StandardModel.Primitive.p043.signature := rfl
private theorem stringEqual_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%String.equal.refined" = some StandardModel.Primitive.p488.signature := rfl
attribute [local cbv_eval] multiply_lookup stringEqual_lookup

/-- 掛け算と文字列の等号の演算子の組込みを足した入力。 -/
private def inputM (defs : List (String × Def)) : Check.Input :=
  { input defs with
    opPrim := fun op ty => match op, ty with
      | .binary .mul, .base .integer => some ("%Integer.multiply", [])
      | .binary .eq, .base .string => some ("%String.equal.refined", [str])
      | op, ty => (input defs).opPrim op ty
    admitsDec := fun name r ts => (input defs).admitsDec name r ts ||
      (name == "%Integer.multiply" && ts.isEmpty) || (name == "%String.equal.refined" && ts.length == 1) }
private def typedM (defs : List (String × Def)) : Bool :=
  (CheckTables.checkProgram (inputM defs) (source defs)).toBool
private def rowM (defs : List (String × Def)) : Option LogicDef :=
  ((source defs).reflectDefs (inputM defs)).lookup "f"

/-- `return 3 * x`（左辺が定数の定数倍）。 -/
private def mulLeftDefs : List (String × Def) :=
  one1 (rdecl "x" int int (ret int (.binary .mul int (lit 3) (.local 0))))
#guard reflect_entry% "mul left typed" (typedM mulLeftDefs)
#guard reflect_entry% "mul left result"
  (match resultOf (rowM mulLeftDefs) with | some (.scale k (.var 0)) => k == 3 | _ => false)

/-- `return Sh.A`（引数の無い構成子）。 -/
private def nullConDefs : List (String × Def) := one1 (rdecl "x" int shTy (ret shTy (.nullCon "Sh.A" [])))
#guard reflect_entry% "nullCon typed" (typed nullConDefs)
#guard reflect_entry% "nullCon result"
  (match resultOf (rowOf nullConDefs "f") with | some (.dataValue c []) => c == "Sh.A" | _ => false)

/-- `return -3`（負のリテラル）。 -/
private def negLitDefs : List (String × Def) := one1 (rdecl "x" int int (ret int (.negInt ⟨3, by decide⟩)))
#guard reflect_entry% "negative literal typed" (typed negLitDefs)
#guard reflect_entry% "negative literal result"
  (match resultOf (rowOf negLitDefs "f") with | some (.integer k) => k == -3 | _ => false)

/-- `return if x <= 0 { () }`（`else` の無い条件分岐を直に返す）。 -/
private def ifOnlyRetDefs : List (String × Def) :=
  one1 (rdecl "x" int unit (ret unit (.ifOnly (le0 0) (.last .unit))))
private def isLeVar0Zero : Pred → Bool
  | .le (.var 0) (.integer 0) => true
  | _ => false
#guard reflect_entry% "ifOnly return typed" (typed ifOnlyRetDefs)
#guard reflect_entry% "ifOnly return clauses"
  (match (rowOf ifOnlyRetDefs "f").map (·.clauses) with
   | some [c1, c2] =>
     (match c1.result, c2.result with | .unitValue, .unitValue => true | _, _ => false) &&
       predHas isLeVar0Zero c1.guard && (match c2.guard with | .not P => isLeVar0Zero P | _ => false)
   | _ => false)

/-- `return x == "a"`（`x : String`。整数でないスカラーの比較）。 -/
private def strEqDefs : List (String × Def) :=
  one1 (rdecl "x" str bool (ret bool (.binary .eq str (.local 0) (.literal (.string "a")))))
private def isStrEqA : Pred → Bool
  | .compare .string .eq (.var 0) (.string s) => s == "a"
  | _ => false
#guard reflect_entry% "string eq typed" (typedM strEqDefs)
#guard reflect_entry% "string eq guard" (boolRowWith isStrEqA (rowM strEqDefs))

end RemainingMore

end
end Benitoite.Release.Refinement.Surface.ReflectPatternBindingsExamples
