import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.ReflectEraseRangesRows
import Benitoite.Release.Refinement.Surface.ReflectCheckerOpen
import Benitoite.Release.Refinement.Surface.ReflectBodySafe
import Benitoite.Release.Refinement.Surface.ReflectResolved
import Benitoite.Release.Refinement.Surface.ReflectDefsSafe
import Benitoite.Release.Refinement.MathReadingPatternArms

/-! # 範囲の引数を持つ `@reflect` の関数の例

範囲の引数を持つ `@reflect` の関数（開いた経路の検査器で型付けする関数）を内部の入力で作り、型付け
（`CheckTables.checkProgram`）、実入口の検査（`reflectEntryOk`）、定義の表の行を照らす。行の引数と結果の型は範囲の変数を
消した型（`Ty.eraseRanges`）で、範囲の変数の無い文脈で整形式である（`Ty.WF 0`）。範囲の型を使わない閉じた経路の関数の
行の型は、宣言の型と同じである。

入力の作りは `ReflectPatternBindingsExamples` と同じである。範囲の型は `Scope.PathIn[R]`
（`.scoped "Scope.PathIn" .path (.rvar 0)`）、data の欄に包む形は多相の data `Box[T]`（構成子 `Box(value: T)`）で書く。 -/
namespace Benitoite.Release.Refinement.Surface.ReflectRangeParamsExamples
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

/-! ## 範囲の引数を持つ関数 -/

private def pathIn (ix : RangeIx) : Ty := .scoped "Scope.PathIn" .path ix
private def pathR : Ty := pathIn (.rvar 0)
private def pathR1 : Ty := pathIn (.rvar 1)
private def boxOf (a : Ty) : Ty := .data "Box" [a]
/-- 範囲の型の整形式（範囲の変数の個数 `nr`、型の変数 0 個、値の変数 `nv` 個）の判定。 -/
private def wfIn (nr nv : Nat) (a : Ty) : Bool := CheckFormation.wfTy (input []).formation nr 0 nv a
/-- 行の引数と結果の型が、範囲の変数の無い文脈で整形式か（引数 `i` は値の変数 `i` 個の文脈）。 -/
private def rowWF0 (r : LogicDef) : Bool :=
  r.params.zipIdx.all (fun (a, i) => wfIn 0 i a) && wfIn 0 r.params.length r.ret
private def rowOk (defs : List (String × Def)) (f : FunName) : Bool :=
  match rowOf defs f with
  | some r => rowWF0 r
  | none => false
private def rowTys (defs : List (String × Def)) (f : FunName) : Option (List Ty × Ty) :=
  (rowOf defs f).map fun r => (r.params, r.ret)

/-- `keepPath[range R: path](p: Scope.PathIn[R]) -> Scope.PathIn[R]`（`return p`）。 -/
private def keepPathD : Def := { rdecl "p" pathR pathR (ret pathR (.local 0)) with rangeParams := [.path] }
private def keepDefs : List (String × Def) := [("keepPath", keepPathD)]
#guard reflect_entry% "keep typed" (typed keepDefs)
#guard reflect_entry% "keep entry" (entryOk keepDefs)
#guard reflect_entry% "keep row" ((rowOf keepDefs "keepPath").isSome)
#guard reflect_entry% "keep row wf0" (rowOk keepDefs "keepPath")
-- 宣言の型は範囲の変数の無い文脈で整形式でない（範囲の変数 `R` を持つ）。
#guard reflect_entry% "keep decl not wf0" (!(wfIn 0 0 pathR) && wfIn 1 0 pathR)
-- 行の型は範囲の変数を Top に替えた型。
#guard reflect_entry% "keep row tys"
  (match rowTys keepDefs "keepPath" with
    | some ([a], r) => tyIs a (pathIn .top) && tyIs r (pathIn .top)
    | _ => false)

/-- `wrapPath[range R: path](p: Scope.PathIn[R]) -> Box[Scope.PathIn[R]]`（`return Box(p)`）。 -/
private def wrapPathD : Def :=
  { rdecl "p" pathR (boxOf pathR) (ret (boxOf pathR) (.conCall "Box" [pathR] (one (.local 0))))
    with rangeParams := [.path] }
/-- `unwrapPath[range R: path](b: Box[Scope.PathIn[R]]) -> Scope.PathIn[R]`（`match b { Box(p) => p }`）。 -/
private def unwrapPathD : Def :=
  { rdecl "b" (boxOf pathR) pathR (ret pathR (.matchE pathR (.local 0)
      (.cons [⟨.con none "Box" [.var], [0]⟩] none (.last (.local 0)) .nil))) with rangeParams := [.path] }
private def wrapDefs : List (String × Def) := [("wrapPath", wrapPathD), ("unwrapPath", unwrapPathD)]
#guard reflect_entry% "wrap typed" (typed wrapDefs)
#guard reflect_entry% "wrap entry" (entryOk wrapDefs)
#guard reflect_entry% "wrap row" (rowOk wrapDefs "wrapPath")
#guard reflect_entry% "unwrap row" (rowOk wrapDefs "unwrapPath")
#guard reflect_entry% "wrap row tys"
  (match rowTys wrapDefs "wrapPath" with
    | some ([a], r) => tyIs a (pathIn .top) && tyIs r (boxOf (pathIn .top))
    | _ => false)

/-- `forwardPath[range R: path](p: Scope.PathIn[R]) -> Scope.PathIn[R]`（`keepPath[R](p: p)` を返す）。写しの項は範囲の
実引数を捨てた呼出し `keepPath(p)` である。 -/
private def forwardPathD : Def :=
  { rdecl "p" pathR pathR (ret pathR (.call (.funName "keepPath" [] [] [.rvar 0]) [some "p"] [0] (one (.local 0))))
    with rangeParams := [.path] }
private def forwardDefs : List (String × Def) := [("keepPath", keepPathD), ("forwardPath", forwardPathD)]
#guard reflect_entry% "forward typed" (typed forwardDefs)
#guard reflect_entry% "forward entry" (entryOk forwardDefs)
#guard reflect_entry% "forward row" (rowOk forwardDefs "forwardPath")
#guard reflect_entry% "forward clause"
  (match clausesOf forwardDefs "forwardPath" with
    | some [⟨.truth, .app (.defined "keepPath") _ [some (.var 0)]⟩] => true
    | _ => false)

/-- `secondPath[range R1: path, range R2: path](a: Scope.PathIn[R1], b: Scope.PathIn[R2]) -> Scope.PathIn[R2]`
（`return b`）。 -/
private def secondPathD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 (.local 0)) with rangeParams := [.path, .path] }
private def secondDefs : List (String × Def) := [("secondPath", secondPathD)]
#guard reflect_entry% "second typed" (typed secondDefs)
#guard reflect_entry% "second entry" (entryOk secondDefs)
#guard reflect_entry% "second row" (rowOk secondDefs "secondPath")
#guard reflect_entry% "second row tys"
  (match rowTys secondDefs "secondPath" with
    | some ([a, b], r) => tyIs a (pathIn .top) && tyIs b (pathIn .top) && tyIs r (pathIn .top)
    | _ => false)

/-! ## 閉じた経路の関数の行の型は変わらない -/

private def fixedPath : Ty := pathIn .top
/-- 閉じた経路の関数で、閉じた範囲の型 `Scope.PathIn[Top]` を引数と結果に使う形（`return p`）。 -/
private def fixedD : Def := rdecl "p" fixedPath fixedPath (ret fixedPath (.local 0))
private def fixedDefs : List (String × Def) := [("fixedPath", fixedD)]
#guard reflect_entry% "fixed typed" (typed fixedDefs)
#guard reflect_entry% "fixed entry" (entryOk fixedDefs)
#guard reflect_entry% "fixed row" (rowOk fixedDefs "fixedPath")
#guard reflect_entry% "fixed row tys same"
  (match rowTys fixedDefs "fixedPath" with
    | some ([a], r) => tyIs a fixedPath && tyIs r fixedPath
    | _ => false)

/-! ## Top でない閉じた範囲 -/

private def secretsIx : RangeIx := .fixed .secrets
private def secretPath : Ty := pathIn secretsIx
/-- 閉じた経路の関数で、Top でない閉じた範囲の型 `Scope.PathIn[secrets]` を引数と結果に使う形（`return p`）。行の型は
宣言の型と同じで、閉じた範囲は Top に替わらない。 -/
private def secretD : Def := rdecl "p" secretPath secretPath (ret secretPath (.local 0))
private def secretDefs : List (String × Def) := [("secretPath", secretD)]
#guard reflect_entry% "secret typed" (typed secretDefs)
#guard reflect_entry% "secret entry" (entryOk secretDefs)
#guard reflect_entry% "secret row" (rowOk secretDefs "secretPath")
#guard reflect_entry% "secret row tys same"
  (match rowTys secretDefs "secretPath" with
    | some ([a], r) => tyIs a secretPath && tyIs r secretPath && !(tyIs a (pathIn .top))
    | _ => false)

/-! ## 閉じた経路の関数が、範囲の引数を持つ関数を閉じた範囲で呼ぶ -/

/-- `useFixed(p: Scope.PathIn[Top]) -> Scope.PathIn[Top]`（`keepPath[Top](p: p)` を返す）。 -/
private def useFixedD : Def :=
  rdecl "p" fixedPath fixedPath
    (ret fixedPath (.call (.funName "keepPath" [] [] [RangeIx.top]) [some "p"] [0] (one (.local 0))))
private def useFixedDefs : List (String × Def) := [("keepPath", keepPathD), ("useFixed", useFixedD)]
#guard reflect_entry% "useFixed typed" (typed useFixedDefs)
#guard reflect_entry% "useFixed entry" (entryOk useFixedDefs)
#guard reflect_entry% "useFixed row" (rowOk useFixedDefs "useFixed")
#guard reflect_entry% "useFixed clause"
  (match clausesOf useFixedDefs "useFixed" with
    | some [⟨.truth, .app (.defined "keepPath") _ [some (.var 0)]⟩] => true
    | _ => false)
#guard reflect_entry% "useFixed row tys same"
  (match rowTys useFixedDefs "useFixed" with
    | some ([a], r) => tyIs a fixedPath && tyIs r fixedPath
    | _ => false)

/-! ## 入れ子の data -/

/-- `wrap2[range R: path](p: Scope.PathIn[R]) -> Box[Box[Scope.PathIn[R]]]`（`return Box(Box(p))`）。 -/
private def wrap2D : Def :=
  { rdecl "p" pathR (boxOf (boxOf pathR))
      (ret (boxOf (boxOf pathR)) (.conCall "Box" [boxOf pathR] (one (.conCall "Box" [pathR] (one (.local 0))))))
    with rangeParams := [.path] }
private def wrap2Defs : List (String × Def) := [("wrap2", wrap2D)]
#guard reflect_entry% "wrap2 typed" (typed wrap2Defs)
#guard reflect_entry% "wrap2 entry" (entryOk wrap2Defs)
#guard reflect_entry% "wrap2 row" (rowOk wrap2Defs "wrap2")
#guard reflect_entry% "wrap2 row tys"
  (match rowTys wrap2Defs "wrap2" with
    | some ([a], r) => tyIs a (pathIn .top) && tyIs r (boxOf (boxOf (pathIn .top)))
    | _ => false)

/-! ## 型と効果の消し方

閉じた範囲（Top でないものも）は残り、範囲の変数は Top に替わる。効果の原子のうち範囲の変数を添字に持つ名前の原子は
落ち、失敗の型の列は、範囲の変数を持つ型が一つでもあれば空になる。 -/

#guard reflect_entry% "erase fixed" (tyIs (Ty.eraseRanges (pathIn secretsIx)) (pathIn secretsIx))
#guard reflect_entry% "erase rvar" (tyIs (Ty.eraseRanges (pathIn (.rvar 3))) (pathIn .top))
#guard reflect_entry% "erase nested"
  (tyIs (Ty.eraseRanges (.list (boxOf pathR1))) (.list (boxOf (pathIn .top))))
private def allAtoms : Atom → Bool := fun _ => true
#guard (match Eff.eraseRanges (.mk allAtoms [int, pathIn secretsIx]) with
  | .mk a fs => fs.length == 2 && a (.name "E" secretsIx) && a (.rho 0) && !(a (.name "E" (.rvar 0))))
#guard (match Eff.eraseRanges (.mk allAtoms [int, pathR]) with
  | .mk _ fs => fs.isEmpty)
-- 関数の型の効果も消す: `(Scope.PathIn[R]) -> Unit uses {E[R]}` の型の引数は Top に替わり、原子 `E[R]` は落ちる。
#guard reflect_entry% "erase fn" (match Ty.eraseRanges (.fn ["x"] [pathR] unit (.mk allAtoms [])) with
  | .fn _ [a] r (.mk e _) => tyIs a (pathIn .top) && tyIs r unit && !(e (.name "E" (.rvar 0))) && e (.name "E" .top)
  | _ => false)

/-! ## 再帰する関数の停止の義務の型引数

`rloop[range R: path, T](x: T, n: Integer, p: Scope.PathIn[R]) -> Scope.PathIn[R]` の
`return match x with case _ => rloop[R, Scope.PathIn[R]](x: p, n: n, p: p) end match`（腕の中で照合する値が 0、`p` が 1、
`n` が 2、`x` が 3。処理系の選択は `n`）。再帰の呼出しの型引数は範囲の型 `Scope.PathIn[R]` で、行の停止の義務の型引数は
範囲の変数を Top に替えた型であり、範囲の変数の無い文脈で整形式である。 -/
private def rloopD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "n", "p"], params := [.tvar 0, int, pathR],
    ret := pathR, eff := Eff.empty, reflect := some {}, rangeParams := [.path],
    body := ret pathR (.matchE pathR (.local 2) (.cons [⟨.wild, []⟩] none
      (.last (.call (.funName "f" [pathR] [] [.rvar 0]) [some "x", some "n", some "p"] [0, 1, 2]
        (.cons (.local 1) (.cons (.local 2) (one (.local 1)))))) .nil)) }
private def loopChoice : FunName → Option DefaultMeasureChoice := fun _ => some (.integerArg 1)
private def rloopDefs : List (String × Def) := [("f", rloopD)]
private def rowOfC (defs : List (String × Def)) (f : FunName) (choice : FunName → Option DefaultMeasureChoice) :
    Option LogicDef :=
  ((source defs).reflectDefs (input defs choice)).lookup f
#guard reflect_entry% "rloop typed" (typed rloopDefs loopChoice)
#guard reflect_entry% "rloop entry" (entryOk rloopDefs loopChoice)
#guard reflect_entry% "rloop obligation typeArgs"
  (match rowOfC rloopDefs "f" loopChoice with
    | some r => match r.obligations with
      | [o] => o.callee == "f" && tysAre o.typeArgs [pathIn .top] && o.typeArgs.all (wfIn 0 0)
      | _ => false
    | none => false)
-- 呼出しの型引数は範囲の変数を持ち、範囲の変数の無い文脈で整形式でない。
#guard reflect_entry% "rloop call typeArg not wf0" (!(wfIn 0 0 pathR))

/-! ## 開いた経路の入力と写しの環境の対応

開いた経路の入力（`CheckOpenDeclarations.definitionInput`）は形成の入力の範囲の kind の列を定義の範囲の引数に替えるので、
実入口の写しの環境（型付けの入力の形成の入力で作る）と範囲の kind の列は異なる。パターンの宣言の対応は原子の一覧と
data の構成子の一覧の一致だけを求めるので、対応は成り立つ（`ReflectInputsAgree.of_program_reflectFunInput_open`）。 -/

private def openIn (defs : List (String × Def)) (f : FunName) (d : Def) : Check.Input :=
  CheckOpenDeclarations.definitionInput ((source defs).reflectFunInput (input defs) f) d
private def benvOf (defs : List (String × Def)) (f : FunName) : ReflectBodyEnv :=
  (source defs).reflectBodyEnv (input defs).formation (.ofInput (input defs)) f
#guard reflect_entry% "open rangeKinds differ"
  (decide ((benvOf keepDefs "keepPath").formation.rangeKinds = []) &&
    decide ((openIn keepDefs "keepPath" keepPathD).formation.rangeKinds = [.path]))
#guard reflect_entry% "open atoms agree"
  (decide ((benvOf keepDefs "keepPath").formation.atoms = (openIn keepDefs "keepPath" keepPathD).formation.atoms))
#guard reflect_entry% "open ctors agree on Box"
  (decide ((benvOf keepDefs "keepPath").formation.ctors "Box" = (openIn keepDefs "keepPath" keepPathD).formation.ctors "Box"))
example : CheckFormation.substTy (benvOf keepDefs "keepPath").formation =
    CheckFormation.substTy (openIn keepDefs "keepPath" keepPathD).formation :=
  CheckFormation.substTy_of_atoms_eq rfl


/-! ## 呼ぶ側の範囲の変数を入れ替えて渡す呼出し

開いた経路の頭の検査は、呼ばれる関数の依存列の型と効果に現れる原子だけについて、範囲の実引数の写像の像が原子の
一覧に入ることを求める（`CheckOpenArguments.openRangeImageTel`）。範囲の変数 0 でないものを呼ばれる関数の範囲の変数 0
に渡す呼出しも、呼ばれる関数の依存列が効果の原子を持たなければ通る。 -/

private def pathR2 : Ty := pathIn (.rvar 2)
private def swapCall (r1 r2 : RangeIx) : Expr :=
  .call (.funName "secondPath" [] [] [r1, r2]) [some "a", some "b"] [0, 1] (.cons (.local 0) (one (.local 1)))
/-- `swapPath[range R1: path, range R2: path](a: Scope.PathIn[R1], b: Scope.PathIn[R2]) -> Scope.PathIn[R1]`
（`secondPath[R2, R1](a: b, b: a)` を返す）。 -/
private def swapD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR (ret pathR (swapCall (.rvar 1) (.rvar 0))) with rangeParams := [.path, .path] }
private def swapDefs : List (String × Def) := [("secondPath", secondPathD), ("swapPath", swapD)]
#guard reflect_entry% "swap typed" (typed swapDefs)
#guard reflect_entry% "swap entry" (entryOk swapDefs)
#guard reflect_entry% "swap row" (rowOk swapDefs "swapPath")
#guard reflect_entry% "swap clause"
  (match clausesOf swapDefs "swapPath" with
    | some [⟨.truth, .app (.defined "secondPath") _ [some (.var 0), some (.var 1)]⟩] => true
    | _ => false)

/-- `useSecond[range R1: path, range R2: path](a: Scope.PathIn[R1], b: Scope.PathIn[R2]) -> Scope.PathIn[R2]`
（`keepPath[R2](p: b)` を返す）。 -/
private def useSecondD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1
      (ret pathR1 (.call (.funName "keepPath" [] [] [.rvar 1]) [some "p"] [0] (one (.local 0))))
    with rangeParams := [.path, .path] }
private def useSecondDefs : List (String × Def) := [("keepPath", keepPathD), ("useSecond", useSecondD)]
#guard reflect_entry% "useSecond typed" (typed useSecondDefs)
#guard reflect_entry% "useSecond entry" (entryOk useSecondDefs)
#guard reflect_entry% "useSecond row" (rowOk useSecondDefs "useSecond")

/-- 範囲の変数を一つずらす: `shift3[range R1: path, range R2: path, range R3: path](a: Scope.PathIn[R1],
b: Scope.PathIn[R2], c: Scope.PathIn[R3]) -> Scope.PathIn[R3]`（`secondPath[R2, R3](a: b, b: c)` を返す）。 -/
private def shift3D : Def :=
  { tparams := [], neffs := 0, names := ["a", "b", "c"], params := [pathR, pathR1, pathR2], ret := pathR2,
    eff := Eff.empty, reflect := some {}, rangeParams := [.path, .path, .path],
    body := ret pathR2 (.call (.funName "secondPath" [] [] [.rvar 1, .rvar 2]) [some "a", some "b"] [0, 1]
      (.cons (.local 1) (one (.local 0)))) }
private def shift3Defs : List (String × Def) := [("secondPath", secondPathD), ("shift3", shift3D)]
#guard reflect_entry% "shift3 typed" (typed shift3Defs)
#guard reflect_entry% "shift3 entry" (entryOk shift3Defs)
#guard reflect_entry% "shift3 row" (rowOk shift3Defs "shift3")

/-- 開いた経路の関数が Top でない閉じた範囲を渡す: `openSecret[range R: path](a: Scope.PathIn[R],
s: Scope.PathIn[secrets]) -> Scope.PathIn[secrets]`（`keepPath[secrets](p: s)` を返す）。 -/
private def openSecretD : Def :=
  { rdecl2 "a" "s" pathR secretPath secretPath
      (ret secretPath (.call (.funName "keepPath" [] [] [secretsIx]) [some "p"] [0] (one (.local 0))))
    with rangeParams := [.path] }
private def openSecretDefs : List (String × Def) := [("keepPath", keepPathD), ("openSecret", openSecretD)]
#guard reflect_entry% "openSecret typed" (typed openSecretDefs)
#guard reflect_entry% "openSecret entry" (entryOk openSecretDefs)
#guard reflect_entry% "openSecret row" (rowOk openSecretDefs "openSecret")

/-- 閉じた経路の関数が `keepPath[secrets]` を呼ぶ: `useSecret(p: Scope.PathIn[secrets]) -> Scope.PathIn[secrets]`。
行の型は宣言の型と同じである。 -/
private def useSecretD : Def :=
  rdecl "p" secretPath secretPath
    (ret secretPath (.call (.funName "keepPath" [] [] [secretsIx]) [some "p"] [0] (one (.local 0))))
private def useSecretDefs : List (String × Def) := [("keepPath", keepPathD), ("useSecret", useSecretD)]
#guard reflect_entry% "useSecret typed" (typed useSecretDefs)
#guard reflect_entry% "useSecret entry" (entryOk useSecretDefs)
#guard reflect_entry% "useSecret row tys same"
  (match rowTys useSecretDefs "useSecret" with
    | some ([a], r) => tyIs a secretPath && tyIs r secretPath
    | _ => false)

/-! ### 断る呼出し

範囲の実引数の数が宣言と違う呼出しと、範囲の種類が宣言と違う呼出しは、型付けで断る。 -/

/-- `keepPath` に範囲の実引数を二つ渡す。 -/
private def countBadD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR
      (ret pathR (.call (.funName "keepPath" [] [] [.rvar 0, .rvar 1]) [some "p"] [0] (one (.local 1))))
    with rangeParams := [.path, .path] }
#guard reflect_entry% "count mismatch rejected" (!(typed [("keepPath", keepPathD), ("countBad", countBadD)]))
/-- `keepPath`（範囲の種類 `path`）に、種類 `host` の範囲の変数を渡す。範囲の実引数の照合だけでも断る。 -/
private def kindBadD : Def :=
  { rdecl "a" pathR pathR (ret pathR (.call (.funName "keepPath" [] [] [.rvar 1]) [some "p"] [0] (one (.local 0))))
    with rangeParams := [.path, .host] }
#guard reflect_entry% "kind mismatch rejected" (!(typed [("keepPath", keepPathD), ("kindBad", kindBadD)]))
#guard reflect_entry% "kind mismatch range arguments"
  (!(CheckOpenArguments.rangeArguments [.path, .host] [.rvar 1] [.path]) &&
    CheckOpenArguments.rangeArguments [.path, .host] [.rvar 0] [.path])
/-- 実引数の型が範囲の実引数と合わない: `keepPath[R2](p: a)`（`a` の型は `Scope.PathIn[R1]`）。 -/
private def argBadD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1
      (ret pathR1 (.call (.funName "keepPath" [] [] [.rvar 1]) [some "p"] [0] (one (.local 1))))
    with rangeParams := [.path, .path] }
#guard reflect_entry% "argument range mismatch rejected" (!(typed [("keepPath", keepPathD), ("argBad", argBadD)]))

/-! ## data の構築とパイプ

範囲の引数を持つ関数の本体で、構成子の呼出し・record の構成と更新・リストの構成・パイプを使う。型付け、実入口の検査、
定義の表の行と写しの節を照らす。構成子の呼出しとリストの要素とパイプの右辺は、範囲の変数 1 で `keepPath` を呼ぶ（範囲の
実引数は写しで捨てる）。 -/

private def keepAt (ix : RangeIx) (e : Expr) : Expr := .call (.funName "keepPath" [] [] [ix]) [some "p"] [0] (one e)
/-- `boxKeep[range R1: path, range R2: path](a: Scope.PathIn[R1], b: Scope.PathIn[R2]) -> Box[Scope.PathIn[R2]]`
（`return Box(keepPath[R2](p: b))`）。 -/
private def boxKeepE : Expr := .conCall "Box" [pathR1] (one (keepAt (.rvar 1) (.local 0)))
private def boxKeepD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (boxOf pathR1) (ret (boxOf pathR1) boxKeepE) with rangeParams := [.path, .path] }
/-- `mkR[range R: path](p: Scope.PathIn[R], n: Integer) -> R`（`return R(v: n)`）。 -/
private def mkRE : Expr := .record "R" [] [0] (one (.local 0))
private def mkRD : Def := { rdecl2 "p" "n" pathR int rTy (ret rTy mkRE) with rangeParams := [.path] }
/-- `setR[range R: path](p: Scope.PathIn[R], r: R) -> R`（`return R(..r, v: 1)`）。 -/
private def setRE : Expr := .recordUpdate "R" [] 1 [0] (.local 0) (one (lit 1))
private def setRD : Def := { rdecl2 "p" "r" pathR rTy rTy (ret rTy setRE) with rangeParams := [.path] }
/-- `listKeep[range R1: path, range R2: path](a, b) -> List[Scope.PathIn[R2]]`（`return [b, keepPath[R2](p: b)]`）。 -/
private def listKeepE : Expr := .list pathR1 (.cons (.local 0) (one (keepAt (.rvar 1) (.local 0))))
private def listKeepD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (.list pathR1) (ret (.list pathR1) listKeepE) with rangeParams := [.path, .path] }
/-- `pipeKeep[range R1: path, range R2: path](a, b) -> Scope.PathIn[R2]`（`return b |> keepPath[R2]`）。 -/
private def pipeKeepE : Expr := .pipe (.local 0) (.funName "keepPath" [] [] [.rvar 1])
private def pipeKeepD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 pipeKeepE) with rangeParams := [.path, .path] }
/-- `pipeSecond[range R1: path, range R2: path](a, b) -> Scope.PathIn[R2]`（`return a |> secondPath[R1, R2](b: b)`）。 -/
private def pipeSecondE : Expr :=
  .pipe (.local 1) (.call (.funName "secondPath" [] [] [.rvar 0, .rvar 1]) [some "b"] [1] (one (.local 0)))
private def pipeSecondD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 pipeSecondE) with rangeParams := [.path, .path] }
private def dataDefs : List (String × Def) :=
  [("keepPath", keepPathD), ("secondPath", secondPathD), ("boxKeep", boxKeepD), ("mkR", mkRD), ("setR", setRD),
   ("listKeep", listKeepD), ("pipeKeep", pipeKeepD), ("pipeSecond", pipeSecondD)]
#guard reflect_entry% "data typed" (typed dataDefs)
#guard reflect_entry% "data entry" (entryOk dataDefs)
#guard reflect_entry% "boxKeep row" (rowOk dataDefs "boxKeep")
#guard reflect_entry% "mkR row" (rowOk dataDefs "mkR")
#guard reflect_entry% "setR row" (rowOk dataDefs "setR")
#guard reflect_entry% "listKeep row" (rowOk dataDefs "listKeep")
#guard reflect_entry% "pipeKeep row" (rowOk dataDefs "pipeKeep")
#guard reflect_entry% "pipeSecond row" (rowOk dataDefs "pipeSecond")
#guard reflect_entry% "boxKeep row tys"
  (match rowTys dataDefs "boxKeep" with
    | some ([a, b], r) => tyIs a (pathIn .top) && tyIs b (pathIn .top) && tyIs r (boxOf (pathIn .top))
    | _ => false)
#guard reflect_entry% "listKeep row tys"
  (match rowTys dataDefs "listKeep" with
    | some ([_, _], r) => tyIs r (.list (pathIn .top))
    | _ => false)
/-- 定義の表の行が節一つで、真の条件で関数 `f` を引数の変数の列で呼ぶとき、その変数の番号の列。 -/
private def callVars (defs : List (String × Def)) (g f : FunName) : Option (List Nat) :=
  match clausesOf defs g with
  | some [⟨.truth, .app (.defined f') _ args⟩] =>
      if f' = f then args.mapM fun a => match a with | some (.var i) => some i | _ => none else none
  | _ => none
/-- 本体が `keepPath[R2](p: b)` の関数（パイプの写しと比べる）。 -/
private def directKeepD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 (keepAt (.rvar 1) (.local 0))) with rangeParams := [.path, .path] }
/-- 本体が `secondPath[R1, R2](a: a, b: b)` の関数（パイプの写しと比べる）。 -/
private def directSecondD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 (.call (.funName "secondPath" [] [] [.rvar 0, .rvar 1])
      [some "a", some "b"] [0, 1] (.cons (.local 1) (one (.local 0))))) with rangeParams := [.path, .path] }
private def directDefs : List (String × Def) := dataDefs ++ [("directKeep", directKeepD), ("directSecond", directSecondD)]
-- 右辺が名前のパイプの写しは、範囲の実引数を捨てた呼出し `keepPath(b)` であり、直に呼ぶ形の写しと同じ変数を渡す。
#guard reflect_entry% "pipeKeep clause"
  (match callVars directDefs "pipeKeep" "keepPath", callVars directDefs "directKeep" "keepPath" with
    | some [i], some [j] => i == j
    | _, _ => false)
-- 右辺が呼出しのパイプの写しは、左辺を最初の引数にした呼出し `secondPath(a, b)` である。
#guard reflect_entry% "pipeSecond clause"
  (match callVars directDefs "pipeSecond" "secondPath", callVars directDefs "directSecond" "secondPath" with
    | some [i, j], some [k, l] => i == k && j == l && i != j
    | _, _ => false)

/-! ### 断る data の構築とパイプ

範囲の種類が違う範囲の実引数を、構成子の呼出しの欄の中の呼出しとパイプの右辺に渡す形と、範囲の変数の違う型の要素を
リストに入れる形は、型付けで断る。 -/

/-- `Box(keepPath[H](p: a))`（`H` は種類 `host` の範囲の変数）。 -/
private def boxKindBadD : Def :=
  { rdecl "a" pathR (boxOf pathR) (ret (boxOf pathR) (.conCall "Box" [pathR] (one (keepAt (.rvar 1) (.local 0)))))
    with rangeParams := [.path, .host] }
#guard reflect_entry% "box kind mismatch rejected" (!(typed [("keepPath", keepPathD), ("boxKindBad", boxKindBadD)]))
/-- `a |> keepPath[H]`（`H` は種類 `host` の範囲の変数）。 -/
private def pipeKindBadD : Def :=
  { rdecl "a" pathR pathR (ret pathR (.pipe (.local 0) (.funName "keepPath" [] [] [.rvar 1])))
    with rangeParams := [.path, .host] }
#guard reflect_entry% "pipe kind mismatch rejected"
  (!(typed [("keepPath", keepPathD), ("pipeKindBad", pipeKindBadD)]))
/-- `[a, b]` を `List[Scope.PathIn[R2]]` として返す（`a` の型は `Scope.PathIn[R1]`）。 -/
private def listBadD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (.list pathR1) (ret (.list pathR1) (.list pathR1 (.cons (.local 1) (one (.local 0)))))
    with rangeParams := [.path, .path] }
#guard reflect_entry% "list range mismatch rejected" (!(typed [("listBad", listBadD)]))

/-! ## 効果の不足は効果の被覆の検査が断る

範囲の引数を持ち効果 `File.Read[R]` を持つ関数 `read` を、範囲の変数 1 で呼ぶ。入力の原子の一覧に `File.Read[rvar 1]` を
明示して足すと、呼ぶ側の効果が `File.Read[R2]` なら通り、`File.Read[R1]` なら断る。後の場合も、開いた経路の頭の検査
（範囲の像の検査 `CheckOpenArguments.openRangeImageTel` を含む）は通り、効果の被覆の検査（`covers`）が呼ばれる関数の効果
`File.Read[R2]` を覆わないので断る。 -/

private def readEffAt (ix : RangeIx) : Eff := .mk (fun a => decide (a = .name "File.Read" ix)) []
/-- `read[range R: path](path: Scope.PathIn[R]) -> Unit uses File.Read[R]`（`return ()`）。 -/
private def readD : Def :=
  { tparams := [], neffs := 0, names := ["path"], params := [pathR], ret := unit, eff := readEffAt (.rvar 0),
    rangeParams := [.path], body := ret unit .unit }
private def readCallE : Expr := .call (.funName "read" [] [] [.rvar 1]) [some "path"] [0] (one (.local 0))
/-- `readCall[range R1: path, range R2: path](a: Scope.PathIn[R1], b: Scope.PathIn[R2]) -> Unit uses eff`
（`read[R2](path: b)` を返す）。 -/
private def readCallD (eff : Eff) : Def :=
  { tparams := [], neffs := 0, names := ["a", "b"], params := [pathR, pathR1], ret := unit, eff := eff,
    rangeParams := [.path, .path], body := ret unit readCallE }
private def readAtoms : List Atom := StandardSupport.atoms ++ [.name "File.Read" (.rvar 1)]
private def inputAt (atoms : List Atom) (defs : List (String × Def)) : Check.Input :=
  { input defs with formation := { (input defs).formation with atoms := atoms } }
private def typedAt (atoms : List Atom) (defs : List (String × Def)) : Bool :=
  (CheckTables.checkProgram (inputAt atoms defs) (source defs)).toBool
private def readDefs (eff : Eff) : List (String × Def) := [("read", readD), ("readCall", readCallD eff)]
/-- 呼ぶ側の開いた経路の入力（範囲の kind の列は呼ぶ側の範囲の引数）。 -/
private def readOpenIn (eff : Eff) : Check.Input :=
  CheckOpenDeclarations.definitionInput (inputAt readAtoms (readDefs eff)) (readCallD eff)
-- 例の原子の一覧は `File.Read[rvar 0]` を持ち、`File.Read[rvar 1]` を持たない。
#guard reflect_entry% "read atoms"
  (decide (Atom.name "File.Read" (.rvar 0) ∈ StandardSupport.atoms) &&
    !(decide (Atom.name "File.Read" (.rvar 1) ∈ StandardSupport.atoms)))
-- ① 呼ぶ側が `File.Read[R2]` で `read[R2]` を呼ぶと通る。
#guard reflect_entry% "read R2 by R2 typed" (typedAt readAtoms (readDefs (readEffAt (.rvar 1))))
-- ② 呼ぶ側が `File.Read[R1]` で `read[R2]` を呼ぶと断る。
#guard reflect_entry% "read R2 by R1 rejected" (!(typedAt readAtoms (readDefs (readEffAt (.rvar 0)))))
-- ② でも開いた経路の頭の検査は通る（範囲の像の検査を含む）。
#guard reflect_entry% "read R2 by R1 head"
  ((CheckOpen.head (readOpenIn (readEffAt (.rvar 0))) [] [] [] [] (.funName "read" [] [] [.rvar 1]) {} 0).isSome)
#guard reflect_entry% "read R2 range image"
  (CheckOpenArguments.openRangeImageTel readAtoms [.rvar 1] readD.toFunDecl.tel)
-- 効果の被覆の検査は、`File.Read[R1]` が `File.Read[R2]` を覆わないことで断る。
#guard reflect_entry% "read covers"
  (!(Check.covers (readOpenIn (readEffAt (.rvar 0))) (readEffAt (.rvar 0)) (readEffAt (.rvar 1))) &&
    Check.covers (readOpenIn (readEffAt (.rvar 1))) (readEffAt (.rvar 1)) (readEffAt (.rvar 1)))
-- 原子を足さない例の入力では、① も断る（範囲の像 `File.Read[rvar 1]` が原子の一覧に無い）。
#guard reflect_entry% "read R2 by R2 without atom" (!(typed (readDefs (readEffAt (.rvar 1)))))

/-! ### 開いた経路の検査器の組についての言明を当てる

範囲の変数を入れ替えて渡す呼出しの本体に、開いた経路の検査器の組について示した言明（`CheckOpen.reflectTyped_call` など）を
当てる。 -/

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    (swapCall (.rvar 1) (.rvar 0)).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_call
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) (Exprs.ReflectTypedFor.cons
      (CheckOpen.reflectTyped_local 1) Exprs.ReflectTypedFor.nil))

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    swapD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_last (CheckOpen.reflectTyped_returnE (CheckOpen.reflectTyped_call
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) (Exprs.ReflectTypedFor.cons
      (CheckOpen.reflectTyped_local 1) Exprs.ReflectTypedFor.nil))))

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    shift3D.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_last (CheckOpen.reflectTyped_returnE (CheckOpen.reflectTyped_call
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 1) (Exprs.ReflectTypedFor.cons
      (CheckOpen.reflectTyped_local 0) Exprs.ReflectTypedFor.nil))))

-- 短絡の演算と定数の葉: `a && true || false`（`a` は局所の 0）。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    (Expr.or (.and (.local 0) (.literal (.boolean true))) (.literal (.boolean false))).ReflectTypedFor
      CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_or (CheckOpen.reflectTyped_and (CheckOpen.reflectTyped_local 0)
    (CheckOpen.reflectTyped_leaf rfl)) (CheckOpen.reflectTyped_leaf rfl)

-- 閉じた経路の名前の言明は、検査器の組の版を閉じた経路の検査器の組に当てた形と同じ。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    (swapCall (.rvar 1) (.rvar 0)).ReflectTyped S B Renv :=
  Expr.ReflectTypedFor.call Check.reflectChecker_coreSpec Check.reflectChecker_callSpec
    (Exprs.ReflectTypedFor.cons (Expr.ReflectTyped.local 0) (Exprs.ReflectTypedFor.cons (Expr.ReflectTyped.local 1)
      Exprs.ReflectTypedFor.nil))

-- `match` の式と腕の列: `match a { alts -> a }`（`a` は局所の 0）。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {b : Ty} {alts : List Alternative} :
    (Expr.matchE b (.local 0) (.cons alts none (.last (.local 0)) .nil)).ReflectTypedFor
      CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_matchE (CheckOpen.reflectTyped_local 0)
    (CheckOpen.reflectTyped_armsPlain (CheckOpen.reflectTyped_last (CheckOpen.reflectTyped_local 0))
      CheckOpen.reflectTyped_armsNil)

-- 束縛とパターンの束縛: `let x = swap 呼出し; let pat = x; x`。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} {pat : Pattern} :
    (Block.bind k pathR (swapCall (.rvar 1) (.rvar 0))
      (.bindPat k pat pathR (.local 0) (.last (.local 0)))).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_bind
    (CheckOpen.reflectTyped_call (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0)
      (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 1) Exprs.ReflectTypedFor.nil)))
    (CheckOpen.reflectTyped_bindPat (CheckOpen.reflectTyped_local 0)
      (CheckOpen.reflectTyped_last (CheckOpen.reflectTyped_local 0)))

/-! ### data の構築とパイプと組み上げの言明を当てる

data の構築とパイプの式に開いた経路の言明（`CheckOpen.reflectTyped_conCall` など）を当て、相互再帰の組み上げ
（`CheckOpen.block_reflectTyped`。`Block.reflectTypedFor CheckOpen.reflectChecker_spec`）を、上の関数の本体と、それらを
束縛で並べたブロックに当てる。 -/

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    boxKeepE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_conCall (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_call
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) Exprs.ReflectTypedFor.nil)) Exprs.ReflectTypedFor.nil)

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    mkRE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_record (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) Exprs.ReflectTypedFor.nil)

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    setRE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_recordUpdate (CheckOpen.reflectTyped_local 0)
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_leaf rfl) Exprs.ReflectTypedFor.nil)

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    listKeepE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_list (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0)
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_call
      (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) Exprs.ReflectTypedFor.nil)) Exprs.ReflectTypedFor.nil))

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    pipeKeepE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_pipe (CheckOpen.reflectTyped_local 0) trivial

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    pipeSecondE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_pipe (CheckOpen.reflectTyped_local 1)
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_local 0) Exprs.ReflectTypedFor.nil)

-- 組み上げ: 上の関数の本体。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    boxKeepD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      mkRD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      setRD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      listKeepD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      pipeKeepD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      pipeSecondD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  ⟨CheckOpen.block_reflectTyped _, CheckOpen.block_reflectTyped _, CheckOpen.block_reflectTyped _,
    CheckOpen.block_reflectTyped _, CheckOpen.block_reflectTyped _, CheckOpen.block_reflectTyped _⟩

/-- 束縛で並べたブロック: `let x = Box(keepPath[R2](p: b)); let r = R(v: 1); let s = R(..r, v: 1);
let l = [b, keepPath[R2](p: b)]; b |> keepPath[R2]`。 -/
private def dataBlock (k : BindKind) : Block :=
  .bind k (boxOf pathR1) boxKeepE
    (.bind k rTy (.record "R" [] [0] (one (lit 1)))
      (.bind k rTy (.recordUpdate "R" [] 1 [0] (.local 0) (one (lit 1)))
        (.bind k (.list pathR1) (.list pathR1 (.cons (.local 3) (one (keepAt (.rvar 1) (.local 3)))))
          (.last (.pipe (.local 4) (.funName "keepPath" [] [] [.rvar 1]))))))

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} :
    (dataBlock k).ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  Block.reflectTypedFor CheckOpen.reflectChecker_spec (dataBlock k)

-- 閉じた経路の組み上げは、閉じた経路の検査器の組への特殊化と同じ。
example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} {k : BindKind} :
    (dataBlock k).ReflectTyped S B Renv :=
  Block.reflectTypedFor Check.reflectChecker_spec (dataBlock k)


/-! ### 構成子へのパイプ

右辺が構成子のパイプ（`E_PipeConValue`・`E_PipeConCall`）を、範囲の引数を持つ関数の本体で使う。型付け、実入口の検査、
定義の表の行と写しの節を照らし、開いた経路の言明と組み上げを当てる。 -/

/-- `pipeBox[range R1: path, range R2: path](a, b) -> Box[Scope.PathIn[R2]]`（`return b |> Box`）。 -/
private def pipeBoxE : Expr := .pipe (.local 0) (.conValue "Box" [pathR1] ["value"] [pathR1])
private def pipeBoxD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (boxOf pathR1) (ret (boxOf pathR1) pipeBoxE) with rangeParams := [.path, .path] }
/-- `pipePair[range R: path](p: Scope.PathIn[R], n: Integer) -> Pair`（`return n |> Pair(true)`。左辺が最初の欄）。 -/
private def pipePairE : Expr := .pipe (.local 0) (.conCall "Pair" [] (one (.literal (.boolean true))))
private def pipePairD : Def :=
  { rdecl2 "p" "n" pathR int (.data "Pair" []) (ret (.data "Pair" []) pipePairE) with rangeParams := [.path] }
private def pipeConDefs : List (String × Def) := [("pipeBox", pipeBoxD), ("pipePair", pipePairD)]
#guard reflect_entry% "pipe con typed" (typed pipeConDefs)
#guard reflect_entry% "pipe con entry" (entryOk pipeConDefs)
#guard reflect_entry% "pipeBox row" (rowOk pipeConDefs "pipeBox")
#guard reflect_entry% "pipePair row" (rowOk pipeConDefs "pipePair")
#guard reflect_entry% "pipeBox row tys"
  (match rowTys pipeConDefs "pipeBox" with
    | some ([_, _], r) => tyIs r (boxOf (pathIn .top))
    | _ => false)
-- 構成子へのパイプの写しは、左辺を最初の欄にした構成子の値である。
#guard reflect_entry% "pipeBox clause"
  (match clausesOf pipeConDefs "pipeBox" with
    | some [⟨.truth, .dataValue c [some (.var 0)]⟩] => c == "Box"
    | _ => false)
#guard reflect_entry% "pipePair clause"
  (match clausesOf pipeConDefs "pipePair" with
    | some [⟨.truth, .dataValue c [some (.var 0), some (.boolean true)]⟩] => c == "Pair"
    | _ => false)
-- 構成子の欄の範囲の変数が結果の型と違う形（`b |> Box` を `Box[Scope.PathIn[R1]]` として返す）は、型付けが断る。
private def pipeBoxBadD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (boxOf pathR) (ret (boxOf pathR) (.pipe (.local 0) (.conValue "Box" [pathR] ["value"]
      [pathR]))) with rangeParams := [.path, .path] }
#guard reflect_entry% "pipe con range mismatch rejected" (!(typed [("pipeBoxBad", pipeBoxBadD)]))

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    pipeBoxE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_pipe (CheckOpen.reflectTyped_local 0) trivial

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    pipePairE.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.reflectTyped_pipe (CheckOpen.reflectTyped_local 0)
    (Exprs.ReflectTypedFor.cons (CheckOpen.reflectTyped_leaf rfl) Exprs.ReflectTypedFor.nil)

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    pipeBoxD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv ∧
      pipePairD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  ⟨CheckOpen.block_reflectTyped _, CheckOpen.block_reflectTyped _⟩

/-! ### 再帰とリスト

`lastOrDefault[range R: path](xs: List[Scope.PathIn[R]], d: Scope.PathIn[R]) -> Scope.PathIn[R]` の
`return match xs with case [] => d case [x, ..rest] => lastOrDefault[R](xs: rest, d: x) end match`（空の腕の中で照合する値が
0、`d` が 1。二つ目の腕の中で `rest` が 0、`x` が 1。処理系の選択は `xs` のリストの長さ）。 -/
private def lastOrDefaultD : Def :=
  { rdecl2 "xs" "d" (.list pathR) pathR pathR (ret pathR (.matchE pathR (.local 1)
      (.cons [⟨.list [] none [], []⟩] none (.last (.local 1))
        (.cons [⟨.list [.var] (some .bind) [], [0, 1]⟩] none
          (.last (.call (.funName "lastOrDefault" [] [] [.rvar 0]) [some "xs", some "d"] [0, 1]
            (.cons (.local 0) (one (.local 1))))) .nil)))) with rangeParams := [.path] }
private def lastChoice : FunName → Option DefaultMeasureChoice := fun _ => some (.listArg 0)
private def lastDefs : List (String × Def) := [("lastOrDefault", lastOrDefaultD)]
#guard reflect_entry% "lastOrDefault typed" (typed lastDefs lastChoice)
#guard reflect_entry% "lastOrDefault entry" (entryOk lastDefs lastChoice)
#guard reflect_entry% "lastOrDefault row"
  (match rowOfC lastDefs "lastOrDefault" lastChoice with
    | some r => rowWF0 r && r.obligations.length == 1
    | none => false)

example {S : List SortSlot} {B : ReflectBodyEnv} {Renv : ReflectEnv} :
    lastOrDefaultD.body.ReflectTypedFor CheckOpen.reflectChecker S B Renv :=
  CheckOpen.block_reflectTyped _

/-! ### 範囲の引数と節の前提を持たない統合の定理を当てる

一つのプログラムの、範囲の引数を持つ関数 `boxKeep`（開いた経路）と、範囲の型を使わない関数 `fixedPath`（閉じた経路）に、
同じ統合の定理（`Program.reflectBodyOut?_safe_of_entry_any`）を当てる。範囲の引数と節が無いことを前提に置く定理
（`Program.reflectBodyOut?_safe_of_entry`）は、`boxKeep` には当てられず（前提が偽）、`fixedPath` には当てられる。 -/

private def mixDefs : List (String × Def) := dataDefs ++ [("fixedPath", fixedD)]
#guard reflect_entry% "mix typed" (typed mixDefs)
#guard reflect_entry% "mix entry" (entryOk mixDefs)

/-! ### 実入口の `@reflect` の検査と、入口の受け入れ

上の構成子へのパイプ・再帰とリスト・二つの経路を混ぜたプログラムは、実入口の `@reflect` の検査
（`Program.reflectAcceptOk`。宣言の検査と網羅と表の検査）と、入口の受け入れ（`CheckAccept.checkProgramAccepted`）に通る。 -/

private noncomputable def acceptOk (defs : List (String × Def)) (choice : FunName → Option DefaultMeasureChoice := fun _ => none) :
    Bool :=
  (source defs).reflectAcceptOk (input defs choice)
#guard reflect_entry% "pipe con reflect accept" (acceptOk pipeConDefs)
#guard reflect_entry% "lastOrDefault reflect accept" (acceptOk lastDefs lastChoice)
#guard reflect_entry% "mix reflect accept" (acceptOk mixDefs)
#guard reflect_entry% "pipe con accepted" (accepted pipeConDefs)
#guard reflect_entry% "lastOrDefault accepted" (accepted lastDefs lastChoice)
#guard reflect_entry% "mix accepted" (accepted mixDefs)

example : ¬(boxKeepD.rangeParams = [] ∧ RangeClauseSource.block boxKeepD.body = false) :=
  fun h => List.cons_ne_nil _ _ h.1

/-- 統合の定理の前提を変数で受けた形（定理の型と `mixDefs` の定義の型が合うことだけを確かめる）。`input mixDefs` では前提
`hcomplete` が成り立たない: `source` の構成子の表 `cons` は標準の構成子（`Result.Ok` など）を含むが、`ctorNames` は利用者の
構成子の一覧 `userCtorNames` だけである。前提を全て証明の項で満たす例は、下の節の小さな入力で書く。 -/
example {U : ReflectUniverse} {i j : Nat}
    (hid : CheckPreparation.prepare (input mixDefs) (source mixDefs) = ⟨input mixDefs, source mixDefs⟩)
    (hc : CheckTables.checkProgram (input mixDefs) (source mixDefs) = .ok ())
    (hi : (input mixDefs).defs.idxOf? "boxKeep" = some i) (hj : (input mixDefs).defs.idxOf? "fixedPath" = some j)
    (hdb : (source mixDefs).defs "boxKeep" = some boxKeepD) (hdf : (source mixDefs).defs "fixedPath" = some fixedD)
    (hsb : CheckDeclarations.DefSupport (input mixDefs) boxKeepD)
    (hsf : CheckDeclarations.DefSupport (input mixDefs) fixedD)
    (hq : (input mixDefs).formation.Sound (input mixDefs).D.core)
    (hentry : (source mixDefs).reflectEntryOk (input mixDefs) = true)
    (hfb : "boxKeep" ∈ (source mixDefs).reflectNames) (hff : "fixedPath" ∈ (source mixDefs).reflectNames)
    (hcomplete : CheckVariance.CtorsComplete (input mixDefs).D.core (input mixDefs).ctorNames)
    (hcons : (input mixDefs).D.cons = (source mixDefs).cons)
    (hlook : ∀ g x, (source mixDefs).lookupFun Def.toFunDecl (@Surface.accessorDecl) Surface.testerDecl g = some x →
      (input mixDefs).D.funs g = some x)
    (hwiden : ∀ g, g ∈ reflectWideningNames → (source mixDefs).reflectFunKind g = none →
      ∀ d' : FunDecl, (input mixDefs).D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer)
    (hprim : ReflectPrimInputsAgree (input mixDefs)) (hops : ReflectOpInputsAgree (input mixDefs)) :
    (∃ g, (source mixDefs).reflectGuideFor? (input mixDefs) "boxKeep" = some g ∧ ∀ out,
      (source mixDefs).reflectBodyOut? (input mixDefs).formation U "boxKeep" boxKeepD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable boxKeepD.params) boxKeepD.ret.reflectSlot) ∧
    (∃ g, (source mixDefs).reflectGuideFor? (input mixDefs) "fixedPath" = some g ∧ ∀ out,
      (source mixDefs).reflectBodyOut? (input mixDefs).formation U "fixedPath" fixedD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable fixedD.params) fixedD.ret.reflectSlot) ∧
    (∃ g, (source mixDefs).reflectGuideFor? (input mixDefs) "fixedPath" = some g ∧ ∀ out,
      (source mixDefs).reflectBodyOut? (input mixDefs).formation U "fixedPath" fixedD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable fixedD.params) fixedD.ret.reflectSlot) :=
  ⟨Program.reflectBodyOut?_safe_of_entry_any hid hc hi hdb hsb hq hentry hfb hcomplete hcons hlook hwiden hprim hops,
    Program.reflectBodyOut?_safe_of_entry_any hid hc hj hdf hsf hq hentry hff hcomplete hcons hlook hwiden hprim hops,
    Program.reflectBodyOut?_safe_of_entry hid hc hj hdf rfl rfl hsf hq hentry hff hcomplete hcons hlook hwiden hprim
      hops⟩

/-! ### 前提を全て証明の項で満たして統合の定理を当てる

標準の構成子を構成子の表に混ぜない小さな入力（利用者の data は `Box` だけで、`cons`・`dataConstructors`・`dataInfo`・
`ctorNames` が一致する。演算子の表は空）を作り、統合の定理（`Program.reflectBodyOut?_safe_of_entry_any`・
`Program.reflectBodyOut?_typed_of_entry_any`）を、自由な前提の変数なしで、開いた経路の関数 `boxKeep` と閉じた経路の関数
`fixedPath` に当てる。本体に `.primName` の呼出しが無いので、内部の述語の行の候補は無く、準備は恒等である。型付けと実入口の
検査の成功は `cbv` で証明の項として得る。 -/

private def smallDefs : List (String × Def) :=
  [("keepPath", keepPathD), ("boxKeep", boxKeepD), ("fixedPath", fixedD)]

private def smallSource : Program :=
  { ({} : Materials).program with
    defs := lookup smallDefs
    cons := fun c => if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩ else none
    dataConstructors := fun d => if d = "Box" then ["Box"] else []
    dataInfo := fun d => if d = "Box" then some ⟨1, [.covariant], [], []⟩ else none
    reflectNames := (smallDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }

private def smallInput : Check.Input where
  D := smallSource.declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun _ _ _ => false
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := smallSource.dataConstructors }
  proofSteps := 1000
  defs := smallDefs.map Prod.fst
  dataNames := ["Box"]
  ctorNames := ["Box"]

#guard reflect_entry% "small typed" ((CheckTables.checkProgram smallInput smallSource).toBool)
#guard reflect_entry% "small entry" (smallSource.reflectEntryOk smallInput)
-- 写しの定義の表の検査が通り、`boxKeep` と `fixedPath` の本体の写しの結果がある（下の統合の定理の結論の `∀ out` は空でない）。
#guard reflect_entry% "small table ok" (smallSource.reflectTableOk smallInput)
#guard reflect_entry% "small body out" (
  ((smallSource.reflectGuideFor? smallInput "boxKeep").bind
    (smallSource.reflectBodyOut? smallInput.formation (.ofInput smallInput) "boxKeep" boxKeepD)).isSome &&
  ((smallSource.reflectGuideFor? smallInput "fixedPath").bind
    (smallSource.reflectBodyOut? smallInput.formation (.ofInput smallInput) "fixedPath" fixedD)).isSome)
-- 構成子の欄の範囲の変数が結果の型と違う形（`Box(keepPath[R2](p: b))` を `Box[Scope.PathIn[R1]]` として返す）は、型付けが
-- 断る。
private def boxBadD : Def :=
  { rdecl2 "a" "b" pathR pathR1 (boxOf pathR)
      (ret (boxOf pathR) (.conCall "Box" [pathR] (one (keepAt (.rvar 1) (.local 0))))) with rangeParams := [.path, .path] }
#guard reflect_entry% "box range mismatch rejected" (!(typed [("keepPath", keepPathD), ("boxBad", boxBadD)]))

private theorem small_entries :
    PredicateRowCollection.entries smallSource (CheckPreparation.sources smallInput smallSource) = [] := by
  cbv

private theorem small_prepare : CheckPreparation.prepare smallInput smallSource = ⟨smallInput, smallSource⟩ := by
  unfold CheckPreparation.prepare PredicateRowCollection.collectAvoid
  rw [small_entries]
  rfl

private theorem small_checked : CheckTables.checkProgram smallInput smallSource = .ok () := by
  unfold CheckTables.checkProgram
  rw [small_prepare]
  cbv

private theorem small_entryOk : smallSource.reflectEntryOk smallInput = true := by
  cbv

private theorem small_complete : CheckVariance.CtorsComplete smallInput.D.core smallInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [smallInput]
  · simp [smallInput, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem small_formation : smallInput.formation.Sound smallInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [smallInput, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [smallInput, smallSource]
    · simp [smallInput, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [smallInput, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [smallInput, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem small_widen : ∀ g, g ∈ reflectWideningNames → smallSource.reflectFunKind g = none →
    ∀ d' : FunDecl, smallInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : smallInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem small_prim : ReflectPrimInputsAgree smallInput :=
  ReflectPrimTableAgree.of_standardBased (src := smallInput.builtinSource) rfl

private theorem small_ops : ReflectOpInputsAgree smallInput := by
  intro op t slot b ts _ h
  cases h

private theorem small_support_box : CheckDeclarations.DefSupport smallInput boxKeepD := by
  constructor
  · simp [boxKeepD, rdecl2, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, boxOf, pathR, pathR1,
      pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
      CheckArguments.HeadInputsSupport, CheckArguments.RangeSupport, closedRanges, boxKeepD, rdecl2, ret,
      boxKeepE, keepAt, one, Ty.Support, Ty.SupportList, pathR, pathR1, pathIn, boxOf]

private theorem small_support_fixed : CheckDeclarations.DefSupport smallInput fixedD := by
  constructor
  · simp [fixedD, rdecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, fixedPath, pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, fixedD, rdecl, ret, Ty.Support,
      fixedPath, pathIn]

private theorem small_mem_box : "boxKeep" ∈ smallSource.reflectNames := by
  simp [smallSource, smallDefs, keepPathD, boxKeepD, fixedD, rdecl, rdecl2]
private theorem small_mem_fixed : "fixedPath" ∈ smallSource.reflectNames := by
  simp [smallSource, smallDefs, keepPathD, boxKeepD, fixedD, rdecl, rdecl2]

-- 本体の写しの安全: 開いた経路の `boxKeep` と閉じた経路の `fixedPath`。
example {U : ReflectUniverse} :
    (∃ g, smallSource.reflectGuideFor? smallInput "boxKeep" = some g ∧ ∀ out,
      smallSource.reflectBodyOut? smallInput.formation U "boxKeep" boxKeepD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable boxKeepD.params) boxKeepD.ret.reflectSlot) ∧
    (∃ g, smallSource.reflectGuideFor? smallInput "fixedPath" = some g ∧ ∀ out,
      smallSource.reflectBodyOut? smallInput.formation U "fixedPath" fixedD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable fixedD.params) fixedD.ret.reflectSlot) :=
  ⟨Program.reflectBodyOut?_safe_of_entry_any (i := 1) small_prepare small_checked rfl rfl small_support_box
      small_formation small_entryOk small_mem_box small_complete rfl (fun _ _ h => h) small_widen small_prim small_ops,
    Program.reflectBodyOut?_safe_of_entry_any (i := 2) small_prepare small_checked rfl rfl small_support_fixed
      small_formation small_entryOk small_mem_fixed small_complete rfl (fun _ _ h => h) small_widen small_prim
      small_ops⟩

-- 本体の写しの型付け: 開いた経路の `boxKeep` と閉じた経路の `fixedPath`。
example {U : ReflectUniverse} :
    (∃ g, smallSource.reflectGuideFor? smallInput "boxKeep" = some g ∧ ∀ out,
      smallSource.reflectBodyOut? smallInput.formation U "boxKeep" boxKeepD g = some out →
      ∃ o, boxKeepD.body.reflectCases? (smallSource.reflectBodyEnv smallInput.formation U "boxKeep")
          (smallSource.reflectTermEnv boxKeepD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable boxKeepD.params) boxKeepD.ret o ∧ o.observed? = some out) ∧
    (∃ g, smallSource.reflectGuideFor? smallInput "fixedPath" = some g ∧ ∀ out,
      smallSource.reflectBodyOut? smallInput.formation U "fixedPath" fixedD g = some out →
      ∃ o, fixedD.body.reflectCases? (smallSource.reflectBodyEnv smallInput.formation U "fixedPath")
          (smallSource.reflectTermEnv fixedD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable fixedD.params) fixedD.ret o ∧ o.observed? = some out) :=
  ⟨Program.reflectBodyOut?_typed_of_entry_any (i := 1) small_prepare small_checked rfl rfl small_support_box
      small_formation small_entryOk small_mem_box small_complete rfl (fun _ _ h => h) small_widen small_prim small_ops,
    Program.reflectBodyOut?_typed_of_entry_any (i := 2) small_prepare small_checked rfl rfl small_support_fixed
      small_formation small_entryOk small_mem_fixed small_complete rfl (fun _ _ h => h) small_widen small_prim
      small_ops⟩

-- 閉じた経路の `fixedPath` には、範囲の引数と節が無いことを前提に置く前からの定理も、同じ証明の項で当たる。
example {U : ReflectUniverse} :
    ∃ g, smallSource.reflectGuideFor? smallInput "fixedPath" = some g ∧ ∀ out,
      smallSource.reflectBodyOut? smallInput.formation U "fixedPath" fixedD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable fixedD.params) fixedD.ret.reflectSlot :=
  Program.reflectBodyOut?_safe_of_entry (i := 2) small_prepare small_checked rfl rfl rfl rfl small_support_fixed
    small_formation small_entryOk small_mem_fixed small_complete rfl (fun _ _ h => h) small_widen small_prim small_ops


/-! ### 準備が恒等でない入力

上の小さな入力に、`String.charactersIn` を呼ぶ `@reflect` の関数 `digits` を足すと、本体に内部の述語の行の候補が一つでき、
準備（`CheckPreparation.prepare`）は恒等でない。準備の後の入力とプログラムには候補が無く、もう一度準備しても行は増えない。
候補の無い本体は準備で変わらず、候補のある本体は内部の述語の部分適用になる。 -/

/-- `digits(t: String) -> Boolean`（`return String.charactersIn(text: t, minimum: '0', maximum: '9')`）。 -/
private def digitsD : Def := rdecl "t" str bool (ret bool
  (.call (.primName "String.charactersIn" [] [] []) [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (.cons (.local 0) (.cons (.literal (.character '0')) (one (.literal (.character '9')))))))
private def prepDefs : List (String × Def) := smallDefs ++ [("digits", digitsD)]
private def prepSource : Program :=
  { smallSource with
    defs := lookup prepDefs
    reflectNames := (prepDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def prepInput : Check.Input :=
  { smallInput with
    D := prepSource.declarations
    admitsDec := fun name _ ts => name == "String.charactersIn" && ts.isEmpty
    defs := prepDefs.map Prod.fst }
private def prepReady : CheckPreparation.Prepared := CheckPreparation.prepare prepInput prepSource

#guard reflect_entry% "prep typed" ((CheckTables.checkProgram prepInput prepSource).toBool)
#guard reflect_entry% "prep entry" (prepSource.reflectEntryOk prepInput)
#guard reflect_entry% "prep one candidate"
  ((PredicateRowCollection.entries prepSource (CheckPreparation.sources prepInput prepSource)).length == 1)
-- 準備の後の入力とプログラムには、内部の述語の行の候補が無い。
#guard reflect_entry% "prep again no candidate"
  ((PredicateRowCollection.entries prepReady.program (CheckPreparation.sources prepReady.input prepReady.program)).isEmpty)
-- 候補の無い本体は準備で変わらない（構成子の呼出しの中の `keepPath` の呼出しのまま）。
#guard reflect_entry% "prep boxKeep body kept" (match prepReady.program.defs "boxKeep" with
  | some d => match d.body with
    | .last (.returnE _ (.conCall "Box" _ (.cons (.call (.funName "keepPath" _ _ _) _ _ _) .nil))) => true
    | _ => false
  | none => false)
-- 候補のある本体は、内部の述語の部分適用になる。
#guard reflect_entry% "prep digits body resolved" (match prepReady.program.defs "digits" with
  | some d => match d.body with
    | .last (.returnE _ (.partialCall (.primName n _ _ _) _ _ _ _)) => n.startsWith "%Predicate."
    | _ => false
  | none => false)
#guard reflect_entry% "prep guides"
  ((prepSource.reflectGuideFor? prepInput "boxKeep").isSome && (prepSource.reflectGuideFor? prepInput "digits").isSome)
#guard reflect_entry% "prep rows"
  ((prepSource.reflectDefs prepInput).map Prod.fst == ["keepPath", "boxKeep", "fixedPath", "digits"])

/-! #### 準備の後も定義が同じ関数への統合の定理の適用

準備は恒等でない（上の `prep one candidate`）が、本体に内部の述語の候補の無い `boxKeep`（開いた経路）と `fixedPath`
（閉じた経路）の定義は準備の後も同じなので（`CheckPreparation.prepare_defs_of_noCandidate`）、準備が恒等なことを前提に
置かない統合の定理（`Program.reflectBodyOut?_safe_of_entry_prepared_any` など）が、自由な前提の変数なしで当たる。 -/

private theorem prep_checked : CheckTables.checkProgram prepInput prepSource = .ok () := by
  cbv

private theorem prep_entryOk : prepSource.reflectEntryOk prepInput = true := by
  cbv

private theorem prep_complete : CheckVariance.CtorsComplete prepInput.D.core prepInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [prepInput, smallInput]
  · simp [prepInput, prepSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem prep_formation : prepInput.formation.Sound prepInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [prepInput, prepSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [prepInput, smallInput, smallSource]
    · simp [prepInput, prepSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [prepInput, prepSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [prepInput, prepSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem prep_widen : ∀ g, g ∈ reflectWideningNames → prepSource.reflectFunKind g = none →
    ∀ d' : FunDecl, prepInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : prepInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem prep_prim : ReflectPrimInputsAgree prepInput :=
  ReflectPrimTableAgree.of_standardBased (src := prepInput.builtinSource) rfl

private theorem prep_ops : ReflectOpInputsAgree prepInput := by
  intro op t slot b ts _ h
  cases h

-- 定義の支持は形成の入力と組込みの表だけを読み、`prepInput` の二つは `smallInput` と同じである。
private theorem prep_support_box : CheckDeclarations.DefSupport prepInput boxKeepD :=
  ⟨small_support_box.signature, small_support_box.body⟩
private theorem prep_support_fixed : CheckDeclarations.DefSupport prepInput fixedD :=
  ⟨small_support_fixed.signature, small_support_fixed.body⟩

private theorem prep_mem_box : "boxKeep" ∈ prepSource.reflectNames := by
  simp [prepSource, prepDefs, smallDefs, keepPathD, boxKeepD, fixedD, digitsD, rdecl, rdecl2]
private theorem prep_mem_fixed : "fixedPath" ∈ prepSource.reflectNames := by
  simp [prepSource, prepDefs, smallDefs, keepPathD, boxKeepD, fixedD, digitsD, rdecl, rdecl2]

-- 本体に名前だけの組込みの呼出しが無いので、内部の述語の候補は無く、準備の後も定義は同じである。
private theorem prep_kept_box :
    (CheckPreparation.prepare prepInput prepSource).program.defs "boxKeep" = some boxKeepD :=
  CheckPreparation.prepare_defs_of_noCandidate rfl (by
    intro e he name labels positions args he'
    subst he'
    simp [boxKeepD, rdecl2, ret, boxKeepE, keepAt, one, Identity.preorderBlock, Identity.surfacePreorder,
      Identity.preorderExprs] at he)
private theorem prep_kept_fixed :
    (CheckPreparation.prepare prepInput prepSource).program.defs "fixedPath" = some fixedD :=
  CheckPreparation.prepare_defs_of_noCandidate rfl (by
    intro e he name labels positions args he'
    subst he'
    simp [fixedD, rdecl, ret, Identity.preorderBlock, Identity.surfacePreorder] at he)

-- 本体の写しの安全: 準備が恒等でない入力の、開いた経路の `boxKeep` と閉じた経路の `fixedPath`。
example {U : ReflectUniverse} :
    (∃ g, prepSource.reflectGuideFor? prepInput "boxKeep" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "boxKeep" boxKeepD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable boxKeepD.params) boxKeepD.ret.reflectSlot) ∧
    (∃ g, prepSource.reflectGuideFor? prepInput "fixedPath" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "fixedPath" fixedD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable fixedD.params) fixedD.ret.reflectSlot) :=
  ⟨Program.reflectBodyOut?_safe_of_entry_prepared_any (i := 1) prep_checked rfl rfl prep_kept_box prep_support_box
      prep_formation prep_entryOk prep_mem_box prep_complete rfl (fun _ _ h => h) prep_widen prep_prim prep_ops,
    Program.reflectBodyOut?_safe_of_entry_prepared_any (i := 2) prep_checked rfl rfl prep_kept_fixed
      prep_support_fixed prep_formation prep_entryOk prep_mem_fixed prep_complete rfl (fun _ _ h => h) prep_widen
      prep_prim prep_ops⟩

-- 本体の写しの型付け: 同じ二つ。
example {U : ReflectUniverse} :
    (∃ g, prepSource.reflectGuideFor? prepInput "boxKeep" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "boxKeep" boxKeepD g = some out →
      ∃ o, boxKeepD.body.reflectCases? (prepSource.reflectBodyEnv prepInput.formation U "boxKeep")
          (prepSource.reflectTermEnv boxKeepD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable boxKeepD.params) boxKeepD.ret o ∧ o.observed? = some out) ∧
    (∃ g, prepSource.reflectGuideFor? prepInput "fixedPath" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "fixedPath" fixedD g = some out →
      ∃ o, fixedD.body.reflectCases? (prepSource.reflectBodyEnv prepInput.formation U "fixedPath")
          (prepSource.reflectTermEnv fixedD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable fixedD.params) fixedD.ret o ∧ o.observed? = some out) :=
  ⟨Program.reflectBodyOut?_typed_of_entry_prepared_any (i := 1) prep_checked rfl rfl prep_kept_box prep_support_box
      prep_formation prep_entryOk prep_mem_box prep_complete rfl (fun _ _ h => h) prep_widen prep_prim prep_ops,
    Program.reflectBodyOut?_typed_of_entry_prepared_any (i := 2) prep_checked rfl rfl prep_kept_fixed
      prep_support_fixed prep_formation prep_entryOk prep_mem_fixed prep_complete rfl (fun _ _ h => h) prep_widen
      prep_prim prep_ops⟩

-- 写しの結果があり、上の結論の `∀ out` は空でない。
#guard reflect_entry% "prep body out" (
  ((prepSource.reflectGuideFor? prepInput "boxKeep").bind
    (prepSource.reflectBodyOut? prepInput.formation (.ofInput prepInput) "boxKeep" boxKeepD)).isSome &&
  ((prepSource.reflectGuideFor? prepInput "fixedPath").bind
    (prepSource.reflectBodyOut? prepInput.formation (.ofInput prepInput) "fixedPath" fixedD)).isSome)


/-! ### `match` とパイプを含む開いた経路の関数

小さな入力に、`match` で data の欄を取り出す `unwrapPath`（開いた経路）と、パイプで `keepPath[R2]` を呼ぶ `pipeKeep`
（開いた経路）を足し、準備が恒等なことを前提に置かない統合の定理を、自由な前提の変数なしで当てる。本体に名前だけの
組込みの呼出しは無い。 -/

private def flowDefs : List (String × Def) := smallDefs ++ [("unwrapPath", unwrapPathD), ("pipeKeep", pipeKeepD)]
private def flowSource : Program :=
  { smallSource with
    defs := lookup flowDefs
    reflectNames := (flowDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def flowInput : Check.Input :=
  { smallInput with
    D := flowSource.declarations
    defs := flowDefs.map Prod.fst }

#guard reflect_entry% "flow typed" ((CheckTables.checkProgram flowInput flowSource).toBool)
#guard reflect_entry% "flow entry" (flowSource.reflectEntryOk flowInput)
#guard reflect_entry% "flow table ok" (flowSource.reflectTableOk flowInput)
#guard reflect_entry% "flow body out" (
  ((flowSource.reflectGuideFor? flowInput "unwrapPath").bind
    (flowSource.reflectBodyOut? flowInput.formation (.ofInput flowInput) "unwrapPath" unwrapPathD)).isSome &&
  ((flowSource.reflectGuideFor? flowInput "pipeKeep").bind
    (flowSource.reflectBodyOut? flowInput.formation (.ofInput flowInput) "pipeKeep" pipeKeepD)).isSome)

private theorem flow_checked : CheckTables.checkProgram flowInput flowSource = .ok () := by
  cbv

private theorem flow_entryOk : flowSource.reflectEntryOk flowInput = true := by
  cbv

private theorem flow_complete : CheckVariance.CtorsComplete flowInput.D.core flowInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [flowInput, smallInput]
  · simp [flowInput, flowSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem flow_formation : flowInput.formation.Sound flowInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [flowInput, flowSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [flowInput, smallInput, smallSource]
    · simp [flowInput, flowSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [flowInput, flowSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [flowInput, flowSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem flow_widen : ∀ g, g ∈ reflectWideningNames → flowSource.reflectFunKind g = none →
    ∀ d' : FunDecl, flowInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : flowInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem flow_prim : ReflectPrimInputsAgree flowInput :=
  ReflectPrimTableAgree.of_standardBased (src := flowInput.builtinSource) rfl

private theorem flow_ops : ReflectOpInputsAgree flowInput := by
  intro op t slot b ts _ h
  cases h

private theorem flow_support_unwrap : CheckDeclarations.DefSupport flowInput unwrapPathD := by
  constructor
  · simp [unwrapPathD, rdecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, boxOf, pathR,
      pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ArmsSupport,
      CheckSource.MessageSupport, unwrapPathD, rdecl, ret, Ty.Support, pathR, pathIn]

private theorem flow_support_pipe : CheckDeclarations.DefSupport flowInput pipeKeepD := by
  constructor
  · simp [pipeKeepD, rdecl2, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, pathR, pathR1,
      pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckArguments.HeadInputsSupport,
      CheckArguments.RangeSupport, closedRanges, pipeKeepD, rdecl2, ret, pipeKeepE, Ty.Support, Ty.SupportList, pathR,
      pathR1, pathIn]

private theorem flow_mem_unwrap : "unwrapPath" ∈ flowSource.reflectNames := by
  simp [flowSource, flowDefs, smallDefs, keepPathD, boxKeepD, fixedD, unwrapPathD, pipeKeepD, rdecl, rdecl2]
private theorem flow_mem_pipe : "pipeKeep" ∈ flowSource.reflectNames := by
  simp [flowSource, flowDefs, smallDefs, keepPathD, boxKeepD, fixedD, unwrapPathD, pipeKeepD, rdecl, rdecl2]

private theorem flow_kept_unwrap :
    (CheckPreparation.prepare flowInput flowSource).program.defs "unwrapPath" = some unwrapPathD :=
  CheckPreparation.prepare_defs_of_noCandidate rfl (by
    intro e he name labels positions args he'
    subst he'
    simp [unwrapPathD, rdecl, ret, Identity.preorderBlock, Identity.surfacePreorder, Identity.preorderArms] at he)
private theorem flow_kept_pipe :
    (CheckPreparation.prepare flowInput flowSource).program.defs "pipeKeep" = some pipeKeepD :=
  CheckPreparation.prepare_defs_of_noCandidate rfl (by
    intro e he name labels positions args he'
    subst he'
    simp [pipeKeepD, rdecl2, ret, pipeKeepE, Identity.preorderBlock, Identity.surfacePreorder] at he)

-- 本体の写しの安全: `match` の `unwrapPath` とパイプの `pipeKeep`（どちらも開いた経路）。
example {U : ReflectUniverse} :
    (∃ g, flowSource.reflectGuideFor? flowInput "unwrapPath" = some g ∧ ∀ out,
      flowSource.reflectBodyOut? flowInput.formation U "unwrapPath" unwrapPathD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable unwrapPathD.params) unwrapPathD.ret.reflectSlot) ∧
    (∃ g, flowSource.reflectGuideFor? flowInput "pipeKeep" = some g ∧ ∀ out,
      flowSource.reflectBodyOut? flowInput.formation U "pipeKeep" pipeKeepD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable pipeKeepD.params) pipeKeepD.ret.reflectSlot) :=
  ⟨Program.reflectBodyOut?_safe_of_entry_prepared_any (i := 3) flow_checked rfl rfl flow_kept_unwrap
      flow_support_unwrap flow_formation flow_entryOk flow_mem_unwrap flow_complete rfl (fun _ _ h => h) flow_widen
      flow_prim flow_ops,
    Program.reflectBodyOut?_safe_of_entry_prepared_any (i := 4) flow_checked rfl rfl flow_kept_pipe
      flow_support_pipe flow_formation flow_entryOk flow_mem_pipe flow_complete rfl (fun _ _ h => h) flow_widen
      flow_prim flow_ops⟩

-- 本体の写しの型付け: 同じ二つ。
example {U : ReflectUniverse} :
    (∃ g, flowSource.reflectGuideFor? flowInput "unwrapPath" = some g ∧ ∀ out,
      flowSource.reflectBodyOut? flowInput.formation U "unwrapPath" unwrapPathD g = some out →
      ∃ o, unwrapPathD.body.reflectCases? (flowSource.reflectBodyEnv flowInput.formation U "unwrapPath")
          (flowSource.reflectTermEnv unwrapPathD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable unwrapPathD.params) unwrapPathD.ret o ∧ o.observed? = some out) ∧
    (∃ g, flowSource.reflectGuideFor? flowInput "pipeKeep" = some g ∧ ∀ out,
      flowSource.reflectBodyOut? flowInput.formation U "pipeKeep" pipeKeepD g = some out →
      ∃ o, pipeKeepD.body.reflectCases? (flowSource.reflectBodyEnv flowInput.formation U "pipeKeep")
          (flowSource.reflectTermEnv pipeKeepD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable pipeKeepD.params) pipeKeepD.ret o ∧ o.observed? = some out) :=
  ⟨Program.reflectBodyOut?_typed_of_entry_prepared_any (i := 3) flow_checked rfl rfl flow_kept_unwrap
      flow_support_unwrap flow_formation flow_entryOk flow_mem_unwrap flow_complete rfl (fun _ _ h => h) flow_widen
      flow_prim flow_ops,
    Program.reflectBodyOut?_typed_of_entry_prepared_any (i := 4) flow_checked rfl rfl flow_kept_pipe
      flow_support_pipe flow_formation flow_entryOk flow_mem_pipe flow_complete rfl (fun _ _ h => h) flow_widen
      flow_prim flow_ops⟩


/-! #### 準備で本体が変わる関数への統合の定理の適用

候補のある `digits` の本体は、準備で内部の述語の部分適用になる（上の `prep digits body resolved`）。準備の後も定義が同じ
ことを前提に置かない統合の定理（`Program.reflectBodyOut?_safe_of_entry_resolved_any` など）が、自由な前提の変数なしで
当たる。定義の支持は元の定義について述べ、`String.charactersIn` の署名は組込みの表から引く。 -/

private theorem prep_mem_digits : "digits" ∈ prepSource.reflectNames := by
  simp [prepSource, prepDefs, smallDefs, keepPathD, boxKeepD, fixedD, digitsD, rdecl, rdecl2]

/-- `String.charactersIn` の署名の依存列は、どの原子の集まりについても支持を持つ（引数と結果は基本の型で、効果は空）。 -/
private theorem characters_tel_support (atoms : List Atom) :
    Tel.Support (fun x => x ∈ atoms) (PredicateResponse.API.signature .characters).tel := by
  simp [PredicateResponse.API.signature, PredicateResponse.API.names, PredicateResponse.API.inputs, PrimSig.tel,
    signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty]

private theorem prep_support_digits : CheckDeclarations.DefSupport prepInput digitsD := by
  constructor
  · simp [digitsD, rdecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, str, bool]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
      CheckArguments.HeadInputsSupport, closedRanges, digitsD, rdecl, ret, one, Ty.Support,
      Ty.SupportList, str, bool]
    intro s hs
    have hl : prepInput.B.sig "String.charactersIn" = some (PredicateResponse.API.signature .characters) :=
      characters_lookup (StandardModel.program [])
    rw [hl, Option.some.injEq] at hs
    subst hs
    exact characters_tel_support _

-- 本体の写しの安全と型付け: 準備で本体が内部の述語の部分適用になる閉じた経路の `digits`。
example {U : ReflectUniverse} :
    ∃ g, prepSource.reflectGuideFor? prepInput "digits" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "digits" digitsD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable digitsD.params) digitsD.ret.reflectSlot :=
  Program.reflectBodyOut?_safe_of_entry_resolved_any (i := 3) prep_checked rfl rfl prep_support_digits
    prep_formation prep_entryOk prep_mem_digits prep_complete rfl (fun _ _ h => h) prep_widen prep_prim prep_ops

example {U : ReflectUniverse} :
    ∃ g, prepSource.reflectGuideFor? prepInput "digits" = some g ∧ ∀ out,
      prepSource.reflectBodyOut? prepInput.formation U "digits" digitsD g = some out →
      ∃ o, digitsD.body.reflectCases? (prepSource.reflectBodyEnv prepInput.formation U "digits")
          (prepSource.reflectTermEnv digitsD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable digitsD.params) digitsD.ret o ∧ o.observed? = some out :=
  Program.reflectBodyOut?_typed_of_entry_resolved_any (i := 3) prep_checked rfl rfl prep_support_digits
    prep_formation prep_entryOk prep_mem_digits prep_complete rfl (fun _ _ h => h) prep_widen prep_prim prep_ops

-- 写しの結果があり、上の結論の `∀ out` は空でない。
#guard reflect_entry% "prep digits body out" (
  ((prepSource.reflectGuideFor? prepInput "digits").bind
    (prepSource.reflectBodyOut? prepInput.formation (.ofInput prepInput) "digits" digitsD)).isSome)

/-! ### 範囲の引数を持ち、`if` の条件に判定の呼出しを置く関数

`pathAndDigits[range R: path](p: Scope.PathIn[R], t: String) -> Box[Scope.PathIn[R]]` の
`if String.charactersIn(text: t, minimum: '0', maximum: '9') then return Box(keepPath[R](p: p)) else return Box(p) end if`
（`t` が 0、`p` が 1）。開いた経路で型付けし、準備で `if` の条件が内部の述語の部分適用になる。 -/

private def charIn (e : Expr) (lo hi : Char) : Expr :=
  .call (.primName "String.charactersIn" [] [] []) [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (.cons e (.cons (.literal (.character lo)) (one (.literal (.character hi)))))
private def pathAndDigitsD : Def :=
  { rdecl2 "p" "t" pathR str (boxOf pathR) (.last (.ite (charIn (.local 0) '0' '9')
      (ret (boxOf pathR) (.conCall "Box" [pathR] (one (keepAt (.rvar 0) (.local 1)))))
      (ret (boxOf pathR) (.conCall "Box" [pathR] (one (.local 1)))))) with rangeParams := [.path] }
private def nestDefs : List (String × Def) := smallDefs ++ [("pathAndDigits", pathAndDigitsD)]
private def nestSource : Program :=
  { smallSource with
    defs := lookup nestDefs
    reflectNames := (nestDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def nestInput : Check.Input :=
  { smallInput with
    D := nestSource.declarations
    admitsDec := fun name _ ts => name == "String.charactersIn" && ts.isEmpty
    defs := nestDefs.map Prod.fst }
private def nestReady : CheckPreparation.Prepared := CheckPreparation.prepare nestInput nestSource

#guard reflect_entry% "nest typed" ((CheckTables.checkProgram nestInput nestSource).toBool)
#guard reflect_entry% "nest entry" (nestSource.reflectEntryOk nestInput)
#guard reflect_entry% "nest open" (!(pathAndDigitsD.rangeParams == []))
-- `if` の条件は内部の述語の部分適用（穴は一つ）になり、二つの枝は変わらない。
#guard reflect_entry% "nest body resolved" (match nestReady.program.defs "pathAndDigits" with
  | some d => match d.body with
    | .last (.ite (.partialCall (.primName n _ _ _) _ (.expr _ _ _ .nil) _ _)
        (.last (.returnE _ (.conCall "Box" _ (.cons (.call (.funName "keepPath" _ _ _) _ _ _) .nil))))
        (.last (.returnE _ (.conCall "Box" _ (.cons (.local 1) .nil))))) => n.startsWith "%Predicate."
    | _ => false
  | none => false)
#guard reflect_entry% "nest body out" (
  ((nestSource.reflectGuideFor? nestInput "pathAndDigits").bind
    (nestSource.reflectBodyOut? nestInput.formation (.ofInput nestInput) "pathAndDigits" pathAndDigitsD)).isSome)

private theorem nest_checked : CheckTables.checkProgram nestInput nestSource = .ok () := by
  cbv

private theorem nest_entryOk : nestSource.reflectEntryOk nestInput = true := by
  cbv

private theorem nest_complete : CheckVariance.CtorsComplete nestInput.D.core nestInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [nestInput, smallInput]
  · simp [nestInput, nestSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem nest_formation : nestInput.formation.Sound nestInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [nestInput, nestSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [nestInput, smallInput, smallSource]
    · simp [nestInput, nestSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [nestInput, nestSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [nestInput, nestSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem nest_widen : ∀ g, g ∈ reflectWideningNames → nestSource.reflectFunKind g = none →
    ∀ d' : FunDecl, nestInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : nestInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem nest_prim : ReflectPrimInputsAgree nestInput :=
  ReflectPrimTableAgree.of_standardBased (src := nestInput.builtinSource) rfl

private theorem nest_ops : ReflectOpInputsAgree nestInput := by
  intro op t slot b ts _ h
  cases h

private theorem nest_support : CheckDeclarations.DefSupport nestInput pathAndDigitsD := by
  constructor
  · simp [pathAndDigitsD, rdecl2, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, boxOf, pathR,
      pathIn, str]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
      CheckArguments.HeadInputsSupport, CheckArguments.RangeSupport, closedRanges, pathAndDigitsD, rdecl2, ret,
      charIn, keepAt, one, Ty.Support, Ty.SupportList, pathR, pathIn, boxOf, str]
    intro s hs
    have hl : nestInput.B.sig "String.charactersIn" = some (PredicateResponse.API.signature .characters) :=
      characters_lookup (StandardModel.program [])
    rw [hl, Option.some.injEq] at hs
    subst hs
    exact characters_tel_support _

private theorem nest_mem : "pathAndDigits" ∈ nestSource.reflectNames := by
  simp [nestSource, nestDefs, smallDefs, keepPathD, boxKeepD, fixedD, pathAndDigitsD, rdecl, rdecl2]

-- 本体の写しの安全と型付け: 開いた経路で、準備で `if` の条件が変わる `pathAndDigits`。
example {U : ReflectUniverse} :
    ∃ g, nestSource.reflectGuideFor? nestInput "pathAndDigits" = some g ∧ ∀ out,
      nestSource.reflectBodyOut? nestInput.formation U "pathAndDigits" pathAndDigitsD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable pathAndDigitsD.params) pathAndDigitsD.ret.reflectSlot :=
  Program.reflectBodyOut?_safe_of_entry_resolved_any (i := 3) nest_checked rfl rfl nest_support
    nest_formation nest_entryOk nest_mem nest_complete rfl (fun _ _ h => h) nest_widen nest_prim nest_ops

example {U : ReflectUniverse} :
    ∃ g, nestSource.reflectGuideFor? nestInput "pathAndDigits" = some g ∧ ∀ out,
      nestSource.reflectBodyOut? nestInput.formation U "pathAndDigits" pathAndDigitsD g = some out →
      ∃ o, pathAndDigitsD.body.reflectCases? (nestSource.reflectBodyEnv nestInput.formation U "pathAndDigits")
          (nestSource.reflectTermEnv pathAndDigitsD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable pathAndDigitsD.params) pathAndDigitsD.ret o ∧
          o.observed? = some out :=
  Program.reflectBodyOut?_typed_of_entry_resolved_any (i := 3) nest_checked rfl rfl nest_support
    nest_formation nest_entryOk nest_mem nest_complete rfl (fun _ _ h => h) nest_widen nest_prim nest_ops

/-! ### record の欄を対象にする判定の呼出し

record `Label(name: String, rank: Integer)`（欄の参照の関数 `Label.name`・`Label.rank`）を持つ入力で、
`labelOk(l: Label) -> Boolean` の `return String.charactersIn(text: (Label.name(l)), minimum: 'a', maximum: 'z')` と、
対象を二重の括弧で包んだ `labelOk2` を作る。準備で本体は欄の経路を持つ内部の述語の部分適用（穴は二つ）になり、案内は
`E_PredicateProject` である。宣言の表はプログラムの宣言（`Program.declarations`）で、欄の参照の関数の宣言は
`Surface.accessorDecl` である。欄を `Label.rank(l)`（整数の欄）に替えた関数は型付けが断る。 -/

private def labelTy : Ty := .data "Label" []
private def fieldOf (f : FunName) (e : Expr) : Expr := .call (.funName f [] [] []) [none] [0] (one e)
private def labelOkD : Def := rdecl "l" labelTy bool (ret bool (charIn (.paren (fieldOf "Label.name" (.local 0))) 'a' 'z'))
private def labelOk2D : Def :=
  rdecl "l" labelTy bool (ret bool (charIn (.paren (.paren (fieldOf "Label.name" (.local 0)))) 'a' 'z'))
private def labelRankD : Def := rdecl "l" labelTy bool (ret bool (charIn (fieldOf "Label.rank" (.local 0)) 'a' 'z'))

private def projSourceOf (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => if c = "Label" then some ⟨"Label", 0, [str, int]⟩ else none
    conFields := fun c => if c = "Label" then some ["name", "rank"] else none
    records := fun c => if c = "Label" then some ⟨"Label", 0, [("name", str), ("rank", int)]⟩ else none
    accessors := fun f => if f = "Label.name" then some ("Label", 0) else if f = "Label.rank" then some ("Label", 1)
      else none
    dataConstructors := fun d => if d = "Label" then ["Label"] else []
    dataInfo := fun d => if d = "Label" then some ⟨0, [], [], []⟩ else none
    reflectNames := (defs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }

private def projInputOf (defs : List (String × Def)) : Check.Input where
  D := (projSourceOf defs).declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => name == "String.charactersIn" && ts.isEmpty
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (projSourceOf defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst
  dataNames := ["Label"]
  ctorNames := ["Label"]

private def projDefs : List (String × Def) := [("labelOk", labelOkD), ("labelOk2", labelOk2D)]
private def projSource : Program := projSourceOf projDefs
private def projInput : Check.Input := projInputOf projDefs
private def projReady : CheckPreparation.Prepared := CheckPreparation.prepare projInput projSource

#guard reflect_entry% "proj typed" ((CheckTables.checkProgram projInput projSource).toBool)
#guard reflect_entry% "proj entry" (projSource.reflectEntryOk projInput)
-- 準備の後の本体は、穴を二つ持つ内部の述語の部分適用（一つ目の穴は欄の経路の根、二つ目は欄の参照の呼出し）である。
private def twoHoles : Option Def → Bool
  | some d => match d.body with
    | .last (.returnE _ (.partialCall (.primName n [] [] []) _
        (.expr _ 0 _ (.expr _ 1 (.call (.funName "Label.name" _ _ _) _ _ _) .nil)) _ _)) => n.startsWith "%Predicate."
    | _ => false
  | none => false
#guard reflect_entry% "labelOk body resolved" (twoHoles (projReady.program.defs "labelOk"))
#guard reflect_entry% "labelOk2 body resolved" (twoHoles (projReady.program.defs "labelOk2"))
-- 案内は、内部の述語の呼出しの `E_PredicateProject` である（篩と包摂の層は外して読む）。
private def predicateProjectGuide : Option Guide → Bool
  | some g => match g.reflectPeel with
    | .node .B_Last _ [r] => match r.reflectPeel with
      | .node .E_ReturnTail _ [c] => match c.reflectPeel with
        | .node .E_PredicateProject _ [_] => true
        | _ => false
      | _ => false
    | _ => false
  | none => false
#guard reflect_entry% "labelOk guide" (predicateProjectGuide (projSource.reflectGuideFor? projInput "labelOk"))
#guard reflect_entry% "labelOk2 guide" (predicateProjectGuide (projSource.reflectGuideFor? projInput "labelOk2"))
#guard reflect_entry% "proj body out" (
  ((projSource.reflectGuideFor? projInput "labelOk").bind
    (projSource.reflectBodyOut? projInput.formation (.ofInput projInput) "labelOk" labelOkD)).isSome &&
  ((projSource.reflectGuideFor? projInput "labelOk2").bind
    (projSource.reflectBodyOut? projInput.formation (.ofInput projInput) "labelOk2" labelOk2D)).isSome)
-- 整数の欄を対象にする関数は、型付けが断る。
#guard reflect_entry% "labelRank rejected"
  (!(CheckTables.checkProgram (projInputOf [("labelOk", labelRankD)]) (projSourceOf [("labelOk", labelRankD)])).toBool)
-- 断る理由は、欄の参照の呼出しを対象に置いた位置の型の不一致である。
#guard reflect_entry% "labelRank rejected reason"
  (match CheckTables.checkProgram (projInputOf [("labelOk", labelRankD)]) (projSourceOf [("labelOk", labelRankD)]) with
    | .error e => e.kind == .rejected && e.path == [0, 0, 1] && e.reason == "type or certificate check failed"
    | .ok () => false)

private theorem proj_checked : CheckTables.checkProgram projInput projSource = .ok () := by
  cbv

private theorem proj_entryOk : projSource.reflectEntryOk projInput = true := by
  cbv

private theorem proj_complete : CheckVariance.CtorsComplete projInput.D.core projInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Label"
  · subst hc; simp [projInput, projInputOf]
  · simp [projInput, projInputOf, projSourceOf, Program.declarations, Program.declarationsFor,
      Declarations.core, hc] at h

private theorem proj_formation : projInput.formation.Sound projInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Label"
    · subst hc
      simp [projInput, projInputOf, projSourceOf, Program.declarations, Program.declarationsFor,
        Declarations.core] at h
      subst h; simp [projInput, projInputOf, projSourceOf]
    · simp [projInput, projInputOf, projSourceOf, Program.declarations, Program.declarationsFor,
        Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Label"
    · subst hc
      simp [projInput, projInputOf, projSourceOf, Program.declarations, Program.declarationsFor,
        Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support, str, int]
    · simp [projInput, projInputOf, projSourceOf, Program.declarations, Program.declarationsFor,
        Declarations.core, hc] at h

private theorem proj_widen : ∀ g, g ∈ reflectWideningNames → projSource.reflectFunKind g = none →
    ∀ d' : FunDecl, projInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : projInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem proj_prim : ReflectPrimInputsAgree projInput :=
  ReflectPrimTableAgree.of_standardBased (src := projInput.builtinSource) rfl

private theorem proj_ops : ReflectOpInputsAgree projInput := by
  intro op t slot b ts _ h
  cases h

private theorem proj_support (d : Def) (hd : d = labelOkD ∨ d = labelOk2D) :
    CheckDeclarations.DefSupport projInput d := by
  rcases hd with rfl | rfl
  all_goals constructor
  all_goals first
    | simp [labelOkD, labelOk2D, rdecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
        internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, labelTy, bool]; done
    | simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
        CheckArguments.HeadInputsSupport, CheckArguments.RangeSupport, closedRanges, labelOkD, labelOk2D, rdecl, ret,
        charIn, fieldOf, one, Ty.Support, Ty.SupportList, bool]
      intro s hs
      have hl : projInput.B.sig "String.charactersIn" = some (PredicateResponse.API.signature .characters) :=
        characters_lookup (StandardModel.program [])
      rw [hl, Option.some.injEq] at hs
      subst hs
      exact characters_tel_support _

private theorem proj_mem_ok : "labelOk" ∈ projSource.reflectNames := by
  simp [projSource, projSourceOf, projDefs, labelOkD, labelOk2D, rdecl]
private theorem proj_mem_ok2 : "labelOk2" ∈ projSource.reflectNames := by
  simp [projSource, projSourceOf, projDefs, labelOkD, labelOk2D, rdecl]

-- 本体の写しの安全: 欄を対象にする判定の呼出しの `labelOk` と、二重の括弧の `labelOk2`。
example {U : ReflectUniverse} :
    (∃ g, projSource.reflectGuideFor? projInput "labelOk" = some g ∧ ∀ out,
      projSource.reflectBodyOut? projInput.formation U "labelOk" labelOkD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable labelOkD.params) labelOkD.ret.reflectSlot) ∧
    (∃ g, projSource.reflectGuideFor? projInput "labelOk2" = some g ∧ ∀ out,
      projSource.reflectBodyOut? projInput.formation U "labelOk2" labelOk2D g = some out →
        out.SafeAt (ReflectTermEnv.paramTable labelOk2D.params) labelOk2D.ret.reflectSlot) :=
  ⟨Program.reflectBodyOut?_safe_of_entry_resolved_any (i := 0) proj_checked rfl rfl
      (proj_support _ (Or.inl rfl)) proj_formation proj_entryOk proj_mem_ok proj_complete rfl (fun _ _ h => h)
      proj_widen proj_prim proj_ops,
    Program.reflectBodyOut?_safe_of_entry_resolved_any (i := 1) proj_checked rfl rfl
      (proj_support _ (Or.inr rfl)) proj_formation proj_entryOk proj_mem_ok2 proj_complete rfl (fun _ _ h => h)
      proj_widen proj_prim proj_ops⟩


/-! ### 右辺が呼出しのパイプ

小さな入力に、`secondPath` と、右辺が範囲の実引数を持つ呼出しのパイプの `pipeSecond`
（`return a |> secondPath[R1, R2](b: b)`、開いた経路）を足し、準備で本体が変わってもよい統合の定理を、自由な前提の変数
なしで当てる。本体に名前だけの組込みの呼出しは無い。 -/

private def pipeDefs : List (String × Def) := smallDefs ++ [("secondPath", secondPathD), ("pipeSecond", pipeSecondD)]
private def pipeSource : Program :=
  { smallSource with
    defs := lookup pipeDefs
    reflectNames := (pipeDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def pipeInput : Check.Input :=
  { smallInput with
    D := pipeSource.declarations
    defs := pipeDefs.map Prod.fst }

#guard reflect_entry% "pipe typed" ((CheckTables.checkProgram pipeInput pipeSource).toBool)
#guard reflect_entry% "pipe entry" (pipeSource.reflectEntryOk pipeInput)
#guard reflect_entry% "pipe table ok" (pipeSource.reflectTableOk pipeInput)
#guard reflect_entry% "pipe body out" (
  ((pipeSource.reflectGuideFor? pipeInput "pipeSecond").bind
    (pipeSource.reflectBodyOut? pipeInput.formation (.ofInput pipeInput) "pipeSecond" pipeSecondD)).isSome)

private theorem pipe_checked : CheckTables.checkProgram pipeInput pipeSource = .ok () := by
  cbv

private theorem pipe_entryOk : pipeSource.reflectEntryOk pipeInput = true := by
  cbv

private theorem pipe_complete : CheckVariance.CtorsComplete pipeInput.D.core pipeInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [pipeInput, smallInput]
  · simp [pipeInput, pipeSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem pipe_formation : pipeInput.formation.Sound pipeInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [pipeInput, pipeSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [pipeInput, smallInput, smallSource]
    · simp [pipeInput, pipeSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [pipeInput, pipeSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [pipeInput, pipeSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem pipe_widen : ∀ g, g ∈ reflectWideningNames → pipeSource.reflectFunKind g = none →
    ∀ d' : FunDecl, pipeInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : pipeInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem pipe_prim : ReflectPrimInputsAgree pipeInput :=
  ReflectPrimTableAgree.of_standardBased (src := pipeInput.builtinSource) rfl

private theorem pipe_ops : ReflectOpInputsAgree pipeInput := by
  intro op t slot b ts _ h
  cases h

private theorem pipe_support : CheckDeclarations.DefSupport pipeInput pipeSecondD := by
  constructor
  · simp [pipeSecondD, rdecl2, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, pathR, pathR1,
      pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
      CheckArguments.HeadInputsSupport, CheckArguments.RangeSupport, closedRanges, pipeSecondD, rdecl2, ret,
      pipeSecondE, one, Ty.Support, Ty.SupportList, pathR, pathR1, pathIn]

private theorem pipe_mem : "pipeSecond" ∈ pipeSource.reflectNames := by
  simp [pipeSource, pipeDefs, smallDefs, keepPathD, boxKeepD, fixedD, secondPathD, pipeSecondD, rdecl, rdecl2]

-- 本体の写しの安全と型付け: 右辺が呼出しのパイプの `pipeSecond`（開いた経路）。
example {U : ReflectUniverse} :
    ∃ g, pipeSource.reflectGuideFor? pipeInput "pipeSecond" = some g ∧ ∀ out,
      pipeSource.reflectBodyOut? pipeInput.formation U "pipeSecond" pipeSecondD g = some out →
        out.SafeAt (ReflectTermEnv.paramTable pipeSecondD.params) pipeSecondD.ret.reflectSlot :=
  Program.reflectBodyOut?_safe_of_entry_resolved_any (i := 4) pipe_checked rfl rfl pipe_support
    pipe_formation pipe_entryOk pipe_mem pipe_complete rfl (fun _ _ h => h) pipe_widen pipe_prim pipe_ops

example {U : ReflectUniverse} :
    ∃ g, pipeSource.reflectGuideFor? pipeInput "pipeSecond" = some g ∧ ∀ out,
      pipeSource.reflectBodyOut? pipeInput.formation U "pipeSecond" pipeSecondD g = some out →
      ∃ o, pipeSecondD.body.reflectCases? (pipeSource.reflectBodyEnv pipeInput.formation U "pipeSecond")
          (pipeSource.reflectTermEnv pipeSecondD) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable pipeSecondD.params) pipeSecondD.ret o ∧ o.observed? = some out :=
  Program.reflectBodyOut?_typed_of_entry_resolved_any (i := 4) pipe_checked rfl rfl pipe_support
    pipe_formation pipe_entryOk pipe_mem pipe_complete rfl (fun _ _ h => h) pipe_widen pipe_prim pipe_ops


/-! ### 定義の表の行の写しの結果

実入口の定義の表（`Program.reflectDefs`）の各行が、本体の写しの安全な結果から作られることを述べる定理
（`Program.reflectDefs_out_safe_of_entry`）を、自由な前提の変数なしで、準備で `digits` の本体が変わる入力と、record の欄を
対象にする判定の呼出しの入力に当てる。`reflectNames` の全ての関数の定義の支持を与える。 -/

private theorem prep_support_keep : CheckDeclarations.DefSupport prepInput keepPathD := by
  constructor
  · simp [keepPathD, rdecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, pathR, pathIn]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, keepPathD, rdecl, ret, Ty.Support,
      pathR, pathIn]

private theorem prep_support_all : ∀ f d, f ∈ prepSource.reflectNames → prepSource.defs f = some d →
    CheckDeclarations.DefSupport prepInput d := by
  intro f d hf hd
  have hf' : f = "keepPath" ∨ f = "boxKeep" ∨ f = "fixedPath" ∨ f = "digits" := by
    simpa [prepSource, prepDefs, smallDefs, keepPathD, boxKeepD, fixedD, digitsD, rdecl, rdecl2] using hf
  rcases hf' with rfl | rfl | rfl | rfl
  all_goals simp [prepSource, prepDefs, smallDefs, lookup] at hd; subst hd
  · exact prep_support_keep
  · exact prep_support_box
  · exact prep_support_fixed
  · exact prep_support_digits

private theorem proj_support_all : ∀ f d, f ∈ projSource.reflectNames → projSource.defs f = some d →
    CheckDeclarations.DefSupport projInput d := by
  intro f d hf hd
  have hf' : f = "labelOk" ∨ f = "labelOk2" := by
    simpa [projSource, projSourceOf, projDefs, labelOkD, labelOk2D, rdecl] using hf
  rcases hf' with rfl | rfl
  all_goals simp [projSource, projSourceOf, projDefs, lookup] at hd; subst hd
  · exact proj_support _ (Or.inl rfl)
  · exact proj_support _ (Or.inr rfl)

-- 定義の表の行の写しの結果: 準備で `digits` の本体が変わる入力の四つの行。
example : ∀ f r, (f, r) ∈ prepSource.reflectDefs prepInput → ∃ (d : Def) (out : ReflectOut),
    prepSource.defs f = some d ∧ r.clauses = out.cases.map (fun (g, t, _) => ⟨g, t⟩) ∧
      r.obligations = out.obligations.map MetricObligation.eraseRanges ∧
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  Program.reflectDefs_out_safe_of_entry prep_checked prep_support_all prep_formation prep_entryOk prep_complete rfl
    (fun _ _ h => h) prep_widen prep_prim prep_ops

-- 同じく、record の欄を対象にする判定の呼出しの入力の二つの行。
example : ∀ f r, (f, r) ∈ projSource.reflectDefs projInput → ∃ (d : Def) (out : ReflectOut),
    projSource.defs f = some d ∧ r.clauses = out.cases.map (fun (g, t, _) => ⟨g, t⟩) ∧
      r.obligations = out.obligations.map MetricObligation.eraseRanges ∧
      out.SafeAt (ReflectTermEnv.paramTable d.params) d.ret.reflectSlot :=
  Program.reflectDefs_out_safe_of_entry proj_checked proj_support_all proj_formation proj_entryOk proj_complete rfl
    (fun _ _ h => h) proj_widen proj_prim proj_ops

-- 上の結論は空でない（表に行がある）。
#guard reflect_entry% "proj rows" ((projSource.reflectDefs projInput).map Prod.fst == ["labelOk", "labelOk2"])


/-! ### 定義の表の行の型変数の位置の条件

実入口の定義の表の全ての行が型変数の位置の条件（`LogicDef.RowTypeArgsSafe`・`LogicDef.BodyTypeArgsSafe`）を満たすことを
述べる定理（`CheckAccept.checkProgramAccepted_reflectDefs_safe`・`Program.reflectDefs_body_safe_of_entry`）を、自由な前提の
変数なしで、準備で `digits` の本体が変わる入力、record の欄を対象にする判定の呼出しの入力、範囲の引数を持ち `if` の条件に
判定の呼出しを置く関数の入力に当てる。表層の実入口の成功は `cbv` で証明の項として得る。 -/

private theorem prep_accepted : CheckAccept.checkProgramAccepted prepInput accept prepSource = .ok () := by
  cbv

private theorem proj_accepted : CheckAccept.checkProgramAccepted projInput accept projSource = .ok () := by
  cbv

private theorem nest_accepted : CheckAccept.checkProgramAccepted nestInput accept nestSource = .ok () := by
  cbv

private theorem nest_support_all : ∀ f d, f ∈ nestSource.reflectNames → nestSource.defs f = some d →
    CheckDeclarations.DefSupport nestInput d := by
  intro f d hf hd
  have hf' : f = "keepPath" ∨ f = "boxKeep" ∨ f = "fixedPath" ∨ f = "pathAndDigits" := by
    simpa [nestSource, nestDefs, smallDefs, keepPathD, boxKeepD, fixedD, pathAndDigitsD, rdecl, rdecl2] using hf
  rcases hf' with rfl | rfl | rfl | rfl
  all_goals simp [nestSource, nestDefs, smallDefs, lookup] at hd; subst hd
  · exact ⟨prep_support_keep.signature, prep_support_keep.body⟩
  · exact ⟨small_support_box.signature, small_support_box.body⟩
  · exact ⟨small_support_fixed.signature, small_support_fixed.body⟩
  · exact nest_support

-- 表層の実入口の成功から、行全体の条件: 準備で `digits` の本体が変わる入力の四つの行。
example : ∀ f r, (f, r) ∈ prepSource.reflectDefs prepInput → r.RowTypeArgsSafe :=
  CheckAccept.checkProgramAccepted_reflectDefs_safe prep_accepted prep_support_all prep_formation prep_complete rfl
    (fun _ _ h => h) prep_widen prep_prim prep_ops

-- 同じく、record の欄を対象にする判定の呼出しの入力の二つの行。
example : ∀ f r, (f, r) ∈ projSource.reflectDefs projInput → r.RowTypeArgsSafe :=
  CheckAccept.checkProgramAccepted_reflectDefs_safe proj_accepted proj_support_all proj_formation proj_complete rfl
    (fun _ _ h => h) proj_widen proj_prim proj_ops

-- 同じく、範囲の引数を持ち `if` の条件に判定の呼出しを置く関数の入力の四つの行。
example : ∀ f r, (f, r) ∈ nestSource.reflectDefs nestInput → r.RowTypeArgsSafe :=
  CheckAccept.checkProgramAccepted_reflectDefs_safe nest_accepted nest_support_all nest_formation nest_complete rfl
    (fun _ _ h => h) nest_widen nest_prim nest_ops

-- 型付けと `@reflect` の実入口の検査の成功から、本体から作る部分の条件（三つの入力）。
example : ∀ f r, (f, r) ∈ prepSource.reflectDefs prepInput → r.BodyTypeArgsSafe :=
  Program.reflectDefs_body_safe_of_entry prep_checked prep_support_all prep_formation prep_entryOk prep_complete rfl
    (fun _ _ h => h) prep_widen prep_prim prep_ops
example : ∀ f r, (f, r) ∈ projSource.reflectDefs projInput → r.BodyTypeArgsSafe :=
  Program.reflectDefs_body_safe_of_entry proj_checked proj_support_all proj_formation proj_entryOk proj_complete rfl
    (fun _ _ h => h) proj_widen proj_prim proj_ops
example : ∀ f r, (f, r) ∈ nestSource.reflectDefs nestInput → r.BodyTypeArgsSafe :=
  Program.reflectDefs_body_safe_of_entry nest_checked nest_support_all nest_formation nest_entryOk nest_complete rfl
    (fun _ _ h => h) nest_widen nest_prim nest_ops

-- 上の結論は空でない（表に行があり、行に節がある）。
#guard reflect_entry% "prep rows"
  ((prepSource.reflectDefs prepInput).map Prod.fst == ["keepPath", "boxKeep", "fixedPath", "digits"])
#guard reflect_entry% "nest rows"
  ((nestSource.reflectDefs nestInput).map Prod.fst == ["keepPath", "boxKeep", "fixedPath", "pathAndDigits"])
#guard reflect_entry% "rows have clauses"
  (((prepSource.reflectDefs prepInput) ++ (projSource.reflectDefs projInput) ++ (nestSource.reflectDefs nestInput)).all
    fun (_, r) => !r.clauses.isEmpty)

/-! ### パイプの右辺の範囲の実引数の無い関数の名前

パイプの右辺に、範囲の引数を持つ関数 `keepPath` の名前を範囲の実引数なしで置く `pipeKeep`（`b |> keepPath`）は、型付けが
`pipeKeep` の本体の位置で断る（範囲の引数を持つ関数の呼出しは範囲の実引数を求める）。 -/

private def pipeKeepNoRangeD : Def :=
  { rdecl2 "a" "b" pathR pathR1 pathR1 (ret pathR1 (.pipe (.local 0) (.funName "keepPath" [] [] [])))
    with rangeParams := [.path, .path] }
private def pipeNoRangeDefs : List (String × Def) := smallDefs ++ [("pipeKeep", pipeKeepNoRangeD)]
private def pipeNoRangeSource : Program :=
  { smallSource with
    defs := lookup pipeNoRangeDefs
    reflectNames := (pipeNoRangeDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def pipeNoRangeInput : Check.Input :=
  { smallInput with D := pipeNoRangeSource.declarations, defs := pipeNoRangeDefs.map Prod.fst }

#guard reflect_entry% "pipeKeep no range rejected"
  (match CheckTables.checkProgram pipeNoRangeInput pipeNoRangeSource with
    | .error e => e.kind == .rejected && e.reason == "call signature is invalid" && e.path == [0, 3, 1, 0, 0]
    | .ok () => false)

/-! ### 行の具体化の保存

行の具体化の条件と意味の保存（`LogicDef.instRow_typeArgsSafe`・`LogicDef.instRow_interpret`）を、範囲の引数を持ち `if` の
条件に判定の呼出しを置く関数の入力の全ての行と、具体の型の引数（整数）に当てる。続けて、多相で再帰する関数
`loopKeep[T](x: T, b: Boolean, n: Integer) -> T` の
`if b then return x else return loopKeep[T](x: x, b: b, n: n) end if`（`n` が 0、`b` が 1、`x` が 2。処理系の選択は `n`）
の入力を作り、停止の義務と measure の欄が空でない行に当てる。 -/

private theorem nest_rows_safe : ∀ f r, (f, r) ∈ nestSource.reflectDefs nestInput → r.RowTypeArgsSafe :=
  CheckAccept.checkProgramAccepted_reflectDefs_safe nest_accepted nest_support_all nest_formation nest_complete rfl
    (fun _ _ h => h) nest_widen nest_prim nest_ops

-- 具体化した節の結果の項は、具体化した結果の位置にある。
example : ∀ f r, (f, r) ∈ nestSource.reflectDefs nestInput →
    ∀ cl ∈ r.instClauses 0 [.sort .integer],
      cl.result.SlotIn (r.instArgTable 0 [.sort .integer]) (r.ret.reflectSlot.substTypeAt 0 [.sort .integer]) :=
  fun f r hm cl hcl => ((LogicDef.instRow_typeArgsSafe (nest_rows_safe f r hm) 0 [.sort .integer]).2.1 cl hcl).2.2

-- 具体化した節の guard は、具体化した引数の表に合う環境で、代入から作った割当の下の元の guard と同じ意味を持つ。
example {ι : SymbolModel} {η : ObservationEnvModel} : ∀ f r, (f, r) ∈ nestSource.reflectDefs nestInput →
    η.WellSorted ι (r.instArgTable 0 [.sort .integer]) →
    ∀ cl ∈ r.clauses, (cl.substTypeAt 0 [.sort .integer]).guard.interpret ι η =
      cl.guard.interpret (ι.substTypeAt 0 [.sort .integer]) η :=
  fun f r hm hη cl hcl => (((LogicDef.instRow_interpret (nest_rows_safe f r hm)).1 hη).2.1 cl hcl).1

private def loopKeepD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x", "b", "n"], params := [.tvar 0, bool, int],
    ret := .tvar 0, eff := Eff.empty, reflect := some {},
    body := .last (.ite (.local 1)
      (ret (.tvar 0) (.local 2))
      (ret (.tvar 0) (.call (.funName "loopKeep" [.tvar 0] [] []) [some "x", some "b", some "n"] [0, 1, 2]
        (.cons (.local 2) (.cons (.local 1) (one (.local 0))))))) }
private def recDefs : List (String × Def) := [("loopKeep", loopKeepD)]
private def recSource : Program :=
  { smallSource with
    defs := lookup recDefs
    reflectNames := (recDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def recInput : Check.Input :=
  { smallInput with
    D := recSource.declarations
    defs := recDefs.map Prod.fst
    reflectMeasures := fun _ => some (.integerArg 2) }
private def recRow : Option LogicDef := (recSource.reflectDefs recInput).lookup "loopKeep"
private def intTs : List ErasedTy := [.sort .integer]

#guard reflect_entry% "rec typed" ((CheckTables.checkProgram recInput recSource).toBool)
#guard reflect_entry% "rec entry" (recSource.reflectEntryOk recInput)
#guard reflect_entry% "rec accepted" ((CheckAccept.checkProgramAccepted recInput accept recSource).toBool)
#guard reflect_entry% "rec rows" ((recSource.reflectDefs recInput).map Prod.fst == ["loopKeep"])
-- 行は三つの節（結果は `x` の変数と、再帰の呼出しの記号の適用二つ）と、経路の条件を二つずつ持つ `loopKeep` への二つの
-- 停止の義務を持ち、measure は `n` の変数である。
#guard reflect_entry% "rec row shape" (match recRow with
  | some r => r.clauses.length == 3 && r.obligations.length == 2 &&
      r.clauses.map (fun cl => match cl.result with | .var i => i | .app _ _ _ => 100 | _ => 200) == [2, 100, 100] &&
      r.obligations.all (fun ob => ob.callee == "loopKeep" && ob.arguments.length == 3) &&
      r.obligations.map (fun ob => ob.path.length) == [2, 2] &&
      (match r.measure with | .metric (.var 0) => true | _ => false)
  | none => false)
-- 具体化した引数の表と結果の位置は、型変数の位置が整数になる。
#guard reflect_entry% "rec inst tables" (match recRow with
  | some r => decide (r.argTable = [.fixed .integer, .fixed .boolean, .tvar 0]) &&
      decide (r.instArgTable 0 intTs = [.fixed .integer, .fixed .boolean, .fixed .integer]) &&
      decide (r.ret.reflectSlot.substTypeAt 0 intTs = .fixed .integer)
  | none => false)
-- 具体化した節・停止の義務・measure は、具体化した表の下で計算できる判定に通る（結論の各欄が空でない）。
#guard reflect_entry% "rec inst checks" (match recRow with
  | some r =>
      (r.instClauses 0 intTs).all (fun cl => cl.guard.tvarArgsSafe? (r.instArgTable 0 intTs) &&
        cl.result.tvarArgsSafe? (r.instArgTable 0 intTs) &&
        cl.result.slotIn? (r.instArgTable 0 intTs) (r.ret.reflectSlot.substTypeAt 0 intTs)) &&
      (r.instObligations 0 intTs).all (fun ob => Term.tvarArgsSafeSlots? (r.instArgTable 0 intTs) ob.arguments &&
        ob.path.all (Pred.tvarArgsSafe? (r.instArgTable 0 intTs)) && !ob.path.isEmpty &&
        ob.arguments.all Option.isSome) &&
      (match r.instMeasure 0 intTs with
        | .metric t => t.tvarArgsSafe? (r.instArgTable 0 intTs) && t.sortsAs? (r.instArgTable 0 intTs) .integer
        | _ => false)
  | none => false)

private theorem rec_accepted : CheckAccept.checkProgramAccepted recInput accept recSource = .ok () := by
  cbv

private theorem rec_complete : CheckVariance.CtorsComplete recInput.D.core recInput.ctorNames := by
  intro c cd h
  by_cases hc : c = "Box"
  · subst hc; simp [recInput, smallInput]
  · simp [recInput, recSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem rec_formation : recInput.formation.Sound recInput.D.core := by
  refine ⟨?_, ?_⟩
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [recInput, recSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [recInput, smallInput, smallSource]
    · simp [recInput, recSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h
  · intro c cd h
    by_cases hc : c = "Box"
    · subst hc
      simp [recInput, recSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core] at h
      subst h; simp [Ty.SupportList, Ty.Support]
    · simp [recInput, recSource, smallSource, Program.declarations, Program.declarationsFor, Declarations.core, hc] at h

private theorem rec_widen : ∀ g, g ∈ reflectWideningNames → recSource.reflectFunKind g = none →
    ∀ d' : FunDecl, recInput.D.funs g = some d' → d'.ret.reflectSlot = .fixed .integer := by
  intro g hg _ d' hd
  have hname : g = "UnsignedInteger8.toInteger" := by
    simpa [reflectWideningNames, reflectWideningNames_core.2.2] using hg
  subst hname
  have hnone : recInput.D.funs "UnsignedInteger8.toInteger" = none := by cbv
  rw [hnone] at hd
  cases hd

private theorem rec_prim : ReflectPrimInputsAgree recInput :=
  ReflectPrimTableAgree.of_standardBased (src := recInput.builtinSource) rfl

private theorem rec_ops : ReflectOpInputsAgree recInput := by
  intro op t slot b ts _ h
  cases h

private theorem rec_support : CheckDeclarations.DefSupport recInput loopKeepD := by
  constructor
  · simp [loopKeepD, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys,
      internalNames, signatureTel, Tel.Support, Ty.Support, Ty.SupportList, Eff.Support, Eff.empty, bool, int]
  · simp [Check.BlockSupport, CheckSource.BlockSupport, CheckSource.ExprSupport, CheckSource.ExprsSupport,
      CheckArguments.HeadInputsSupport, CheckArguments.RangeSupport, closedRanges, loopKeepD, ret, one, Ty.Support,
      Ty.SupportList, bool, int]

private theorem rec_support_all : ∀ f d, f ∈ recSource.reflectNames → recSource.defs f = some d →
    CheckDeclarations.DefSupport recInput d := by
  intro f d hf hd
  have hf' : f = "loopKeep" := by simpa [recSource, recDefs, loopKeepD] using hf
  subst hf'
  simp [recSource, recDefs, lookup] at hd
  subst hd
  exact rec_support

private theorem rec_rows_safe : ∀ f r, (f, r) ∈ recSource.reflectDefs recInput → r.RowTypeArgsSafe :=
  CheckAccept.checkProgramAccepted_reflectDefs_safe rec_accepted rec_support_all rec_formation rec_complete rfl
    (fun _ _ h => h) rec_widen rec_prim rec_ops

-- 表層の実入口の成功から、具体化した停止の義務と measure の条件（measure の項は整数の sort を持つ）。
example : ∀ f r, (f, r) ∈ recSource.reflectDefs recInput →
    (∀ ob ∈ r.instObligations 0 intTs, MetricObligation.ArgsSafe (r.instArgTable 0 intTs) ob) ∧
      ∀ t, r.instMeasure 0 intTs = .metric t →
        t.TypeArgsSafe (r.instArgTable 0 intTs) ∧ t.SortsAs (r.instArgTable 0 intTs) .integer :=
  fun f r hm => (LogicDef.instRow_typeArgsSafe (rec_rows_safe f r hm) 0 intTs).2.2

-- 同じく、具体化した節の結果の項は具体化した結果の位置にある。
example : ∀ f r, (f, r) ∈ recSource.reflectDefs recInput → ∀ cl ∈ r.instClauses 0 intTs,
    cl.result.SlotIn (r.instArgTable 0 intTs) (r.ret.reflectSlot.substTypeAt 0 intTs) :=
  fun f r hm cl hcl => ((LogicDef.instRow_typeArgsSafe (rec_rows_safe f r hm) 0 intTs).2.1 cl hcl).2.2

-- 具体化した停止の義務の経路の条件と measure は、具体化した引数の表に合う環境で、代入から作った割当の下の元の述語と項と
-- 同じ意味を持つ。
example {ι : SymbolModel} {η : ObservationEnvModel} : ∀ f r, (f, r) ∈ recSource.reflectDefs recInput →
    η.WellSorted ι (r.instArgTable 0 intTs) →
    (∀ ob ∈ r.obligations, ∀ p ∈ ob.path,
      (p.substTypeAt 0 intTs).interpret ι η = p.interpret (ι.substTypeAt 0 intTs) η) ∧
    ∀ t, r.measure = .metric t → (t.substTypeAt 0 intTs).interpret ι η = t.interpret (ι.substTypeAt 0 intTs) η :=
  fun f r hm hη =>
    have hb := ((LogicDef.instRow_interpret (rec_rows_safe f r hm)).1 hη).2
    ⟨fun ob hob => (hb.2.1 ob hob).2, fun t ht => (hb.2.2 t ht).2⟩

/-! ### 範囲の無い効果で包む呼出しの、型付けと表層の実入口の判定

呼ぶ側が範囲の無い効果 `File.Read`（Top）を持ち、範囲の変数 1 で `read[R2]` を呼ぶ形（処理系は `E0519` で断る）を、範囲の
像 `File.Read[rvar 1]` を原子の一覧に足した入力で、型付けと表層の実入口に通す。開いた経路の頭の検査（範囲の像の検査を
含む）は通り、効果の被覆の検査が `File.Read` が `File.Read[R2]` を覆わないことで断る。範囲の変数を付けた `File.Read[R2]` の
形は、表層の実入口も受け入れる。 -/

private def topReadEff : Eff := readEffAt (.fixed .top)
private def acceptedAt (atoms : List Atom) (defs : List (String × Def)) : Bool :=
  (CheckAccept.checkProgramAccepted (inputAt atoms defs) accept (source defs)).toBool

#guard reflect_entry% "read R2 by Top rejected" (!(typedAt readAtoms (readDefs topReadEff)))
#guard reflect_entry% "read R2 by Top not accepted" (!(acceptedAt readAtoms (readDefs topReadEff)))
#guard reflect_entry% "read R2 by R2 accepted" (acceptedAt readAtoms (readDefs (readEffAt (.rvar 1))))
#guard reflect_entry% "read R2 by Top head"
  ((CheckOpen.head (readOpenIn topReadEff) [] [] [] [] (.funName "read" [] [] [.rvar 1]) {} 0).isSome)
#guard reflect_entry% "read Top covers"
  (decide (Atom.name "File.Read" (.fixed .top) ∈ readAtoms) &&
    !(Check.covers (readOpenIn topReadEff) topReadEff (readEffAt (.rvar 1))))
-- 断る位置（`readCall` の本体）と理由は、`File.Read[R1]` で包む形（効果の被覆の検査で断る）と同じである。
#guard reflect_entry% "read R2 by Top error as by R1"
  (match CheckTables.checkProgram (inputAt readAtoms (readDefs topReadEff)) (source (readDefs topReadEff)),
      CheckTables.checkProgram (inputAt readAtoms (readDefs (readEffAt (.rvar 0))))
        (source (readDefs (readEffAt (.rvar 0)))) with
    | .error e, .error e' => e.kind == .rejected && e.path == [0, 1, 1] && e.path == e'.path && e.reason == e'.reason
    | _, _ => false)

/-! ### 真偽値の実引数の数と、節と停止の義務の数

真偽値の型の実引数を `k` 個渡す再帰の呼出しでは、写しが実引数ごとに真と偽の二通りに分けて直積を取るので、その呼出しの
節と停止の義務は `2^k` 個になり、経路の条件が矛盾する組（`¬P ∧ P`）にも節と義務が残る。真偽値の引数を三つ持つ
`loopThree(a: Boolean, b: Boolean, c: Boolean, n: Integer) -> Integer` の
`if a then return n else return loopThree(a: a, b: b, c: c, n: n) end if`（`n` が 0、`c` が 1、`b` が 2、`a` が 3。処理系の
選択は `n`）の行で数える。 -/

private def loopThreeD : Def :=
  { tparams := [], neffs := 0, names := ["a", "b", "c", "n"], params := [bool, bool, bool, int],
    ret := int, eff := Eff.empty, reflect := some {},
    body := .last (.ite (.local 3)
      (ret int (.local 0))
      (ret int (.call (.funName "loopThree" [] [] []) [some "a", some "b", some "c", some "n"] [0, 1, 2, 3]
        (.cons (.local 3) (.cons (.local 2) (.cons (.local 1) (one (.local 0)))))))) }
private def threeDefs : List (String × Def) := [("loopThree", loopThreeD)]
private def threeSource : Program :=
  { smallSource with
    defs := lookup threeDefs
    reflectNames := (threeDefs.filter fun (_, d) => d.reflect.isSome).map Prod.fst }
private def threeInput : Check.Input :=
  { smallInput with
    D := threeSource.declarations
    defs := threeDefs.map Prod.fst
    reflectMeasures := fun _ => some (.integerArg 3) }
private def threeRow : Option LogicDef := (threeSource.reflectDefs threeInput).lookup "loopThree"

#guard reflect_entry% "three typed" ((CheckTables.checkProgram threeInput threeSource).toBool)
#guard reflect_entry% "three entry" (threeSource.reflectEntryOk threeInput)
#guard reflect_entry% "three rows" ((threeSource.reflectDefs threeInput).map Prod.fst == ["loopThree"])
-- 行は九つの節（`then` の腕の一つと、再帰の呼出しの直積の八つ）と、八つの停止の義務を持つ。義務の実引数は三つの真偽値の
-- 定数と `n` の変数で、経路の条件は二つずつである。`a` の実引数が真の定数の四つの義務は、`else` の腕の経路の条件
-- `¬(a == true)` と矛盾する組である（真偽値の実引数が一つの `loopKeep` の行は、節が三つ・義務が二つで、矛盾する義務は一つ）。
private def firstArgTrue (ob : MetricObligation) : Bool :=
  match ob.arguments with | some (.boolean true) :: _ => true | _ => false
#guard reflect_entry% "three row shape" (match threeRow with
  | some r => r.clauses.length == 9 && r.obligations.length == 8 &&
      r.clauses.countP (fun cl => match cl.result with | .app _ _ _ => true | _ => false) == 8 &&
      r.obligations.all (fun (ob : MetricObligation) => ob.callee == "loopThree" && ob.path.length == 2 &&
        match ob.arguments with
        | [some (.boolean _), some (.boolean _), some (.boolean _), some (.var 0)] => true | _ => false) &&
      r.obligations.countP firstArgTrue == 4
  | none => false)
#guard reflect_entry% "rec contradictory" (match recRow with
  | some r => r.obligations.countP (fun (ob : MetricObligation) =>
      match ob.arguments with | [_, some (.boolean true), _] => true | _ => false) == 1
  | none => false)


/-! ## 型引数が呼ぶ側の範囲の変数を読む呼出しと、閉じた経路の本体の入口

範囲の仮引数を持つ関数 `viaId` の本体で、型パラメータを持つ関数 `idT` を、呼ぶ側の範囲の変数を読む型 `Scope.PathIn[R]`
を型引数にして呼ぶ。範囲の仮引数を持つ関数の本体は開いた経路で再検査する。 -/

/-- `idT[T](x: T) -> T`（`return x`）。 -/
private def idTD : Def :=
  { tparams := [TypeCtx.valueParam], neffs := 0, names := ["x"], params := [.tvar 0], ret := .tvar 0,
    eff := Eff.empty, reflect := some {}, body := ret (.tvar 0) (.local 0) }
/-- `viaId[range R: path](p: Scope.PathIn[R]) -> Scope.PathIn[R]`（`return idT[Scope.PathIn[R]](x: p)`）。 -/
private def viaIdD : Def :=
  { rdecl "p" pathR pathR (ret pathR (.call (.funName "idT" [pathR] [] []) [some "x"] [0] (one (.local 0))))
    with rangeParams := [.path] }
private def viaDefs : List (String × Def) := [("idT", idTD), ("viaId", viaIdD)]
#guard reflect_entry% "via typed" (typed viaDefs)
#guard reflect_entry% "via entry" (entryOk viaDefs)
#guard reflect_entry% "id row" ((rowOf viaDefs "idT").isSome)
#guard reflect_entry% "via row" ((rowOf viaDefs "viaId").isSome)
#guard reflect_entry% "via clause"
  (match clausesOf viaDefs "viaId" with
    | some [⟨.truth, .app (.defined "idT") _ [some (.var 0)]⟩] => true
    | _ => false)
#guard reflect_entry% "pathR not wf0" (!(wfIn 0 0 pathR))
#guard reflect_entry% "pathR erased wf0" (wfIn 0 0 ((pathR.subst ([] : List Ty) []).eraseRanges))
#guard reflect_entry% "pathR subst not wf0" (!(wfIn 0 0 (pathR.subst ([] : List Ty) [])))
#guard reflect_entry% "pathR wf1" (wfIn 1 0 pathR)

/-- 直接の呼出しの腕の前提 `hasw`（書いた型引数に呼ぶ側の型引数を代入し、範囲の変数を消した型の整形式）は、`viaId` の
本体の呼出しの型引数（`[pathR]`。`viaId` は型パラメータを持たないので、呼ぶ側の型引数の列は空）で成り立つ。 -/
theorem viaId_hasw (nv : Nat) : ∀ a ∈ ([pathR] : List Ty), ((a.subst ([] : List Ty) []).eraseRanges).WF 0 0 nv := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  simp only [pathR, pathIn, Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  simp [Ty.rawBind, Ty.norm, Ty.eraseRanges, RangeIx.eraseRanges, Ty.WF]
  all_goals first | trivial | simp_all [RangeIx.rawBind, RangeIx.WF]

/-- 範囲の変数を消さない型の範囲の深さ 0 の整形式は、同じ型引数で偽である。 -/
theorem viaId_hasw_old_false : ¬ ((pathR.subst ([] : List Ty) []).WF 0 0 0) := by
  simp only [pathR, pathIn, Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  simp [Ty.rawBind, Ty.norm, Ty.WF]
  all_goals first | trivial | simp_all [RangeIx.rawBind, RangeIx.WF]

/-- 定義の本体の再検査（`Def.ReflectRechecked` と、開いた経路の `Def.ReflectRecheckedOpen` の形）を、案内を作る入力と位置で
評価する。 -/
private def recheckIn (defs : List (String × Def)) (f : FunName) (i : Nat) (d : Def) (openPath : Bool) : Bool :=
  let q := input defs
  let p := source defs
  let q' : Check.Input := { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f }
  match p.reflectGuideFor? q f with
  | some g =>
    if openPath then
      CheckOpen.checkBlockAt (CheckOpenDeclarations.definitionInput q' d) (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) [] d.tparams
        (telBodyEnd [] [] d.toFunDecl.tel).1 (telBodyEnd [] [] d.toFunDecl.tel).2.1
        (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1) .tail (([0] ++ [i]) ++ [1]) d.body
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 (telBodyEnd [] [] d.toFunDecl.tel).2.2.2 g
    else
      Check.checkBlockAt (CheckDeclarations.definitionInput q' d) (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) [] d.tparams
        (telBodyEnd [] [] d.toFunDecl.tel).1 (telBodyEnd [] [] d.toFunDecl.tel).2.1
        (some (telBodyEnd [] [] d.toFunDecl.tel).2.2.1) .tail (([0] ++ [i]) ++ [1]) d.body
        (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 (telBodyEnd [] [] d.toFunDecl.tel).2.2.2 g
  | none => false
#guard reflect_entry% "idT closed recheck" (recheckIn viaDefs "idT" 0 idTD false)
#guard reflect_entry% "viaId closed recheck fails" (!(recheckIn viaDefs "viaId" 1 viaIdD false))
#guard reflect_entry% "viaId open recheck" (recheckIn viaDefs "viaId" 1 viaIdD true)

/-! 閉じた経路の本体の入口の例: 型パラメータを持ち範囲の仮引数を持たない `idT` だけのプログラム。 -/

private def idDefs : List (String × Def) := [("idT", idTD)]
theorem idT_checked : CheckTables.checkProgram (input idDefs) (source idDefs) = .ok () := by cbv
theorem idT_idx : (input idDefs).defs.idxOf? "idT" = some 0 := by cbv
theorem idT_def : (source idDefs).defs "idT" = some idTD := by cbv
theorem idT_block : RangeClauseSource.block idTD.body = false := by cbv
theorem idT_prep : CheckPreparation.prepare (input idDefs) (source idDefs) = ⟨input idDefs, source idDefs⟩ := by cbv

private def qI0 : Check.Input := input idDefs
private def pI0 : Program := source idDefs
private def qId : Check.Input :=
  { qI0 with D := qI0.D.withView (pI0.functionViews "idT"), proofSteps := qI0.functionSteps "idT" }
theorem idT_coverage : idTD.reflectCoverageOk qId ([0] ++ [0]) = true := by cbv

/-- 閉じた経路の入口の事実: `idT` だけのプログラムで、案内があり、本体の再検査が通り、案内は有限支持で、案内で写しが
網羅される。 -/
theorem idT_entry : ∃ g, (source idDefs).reflectGuideFor? (input idDefs) "idT" = some g ∧
    idTD.ReflectRechecked qId ([0] ++ [0]) g ∧ g.Support (input idDefs).formation.atoms ∧
    idTD.body.reflectCoveredWith (CheckDeclarations.definitionInput qId idTD) g = true ∧
    idTD.params.length ≤ idTD.names.length ∧
    idTD.ret.Support (· ∈ (CheckDeclarations.definitionInput qId idTD).formation.atoms) := by
  obtain ⟨g, hg, hr⟩ := Program.reflectGuideFor?_rechecked_of_identity idT_prep idT_checked idT_idx idT_def rfl idT_block
  have hs := Program.reflectGuideFor?_support hg
  rw [idT_prep] at hs
  have hg' : idTD.reflectGuide? qId ([0] ++ [0]) = some g := by
    have h := hg
    simp only [Program.reflectGuideFor?, idT_prep, idT_idx, idT_def, Option.bind_some] at h
    exact h
  exact ⟨g, hg, hr, hs, Def.reflectCoveredWith_of_guide rfl idT_block idT_coverage hg', by simp [idTD],
    by simp [idTD, Ty.Support]⟩

/-- 閉じた経路の入口の前提（`Program.reflectDefsWith_bodyMeaning_of_entry` の `hentry`）は、`idT` だけのプログラムで成り立つ。 -/
theorem idT_hentry : ∀ f r dd g, ((source idDefs).reflectDefs (input idDefs)).lookup f = some r →
    (source idDefs).defs f = some dd → (source idDefs).reflectGuideFor? (input idDefs) f = some g →
    ∃ (q : Check.Input) (path : List Nat), Def.ReflectRechecked q path dd g ∧ dd.params.length ≤ dd.names.length ∧
      dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q dd).formation.atoms) ∧
      g.Support (CheckDeclarations.definitionInput q dd).formation.atoms ∧
      dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q dd) g = true := by
  intro f r dd g _ hd hg
  have hf : f = "idT" ∧ dd = idTD := by
    by_cases h : f = "idT"
    · subst h
      rw [idT_def] at hd
      exact ⟨rfl, (Option.some.inj hd).symm⟩
    · exfalso
      have : (source idDefs).defs f = none := by
        simp only [source, idDefs, lookup]
        simp [Ne.symm h]
      rw [this] at hd
      cases hd
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨g', hg', hr, hs, hc, hn, hrs⟩ := idT_entry
  rw [hg] at hg'
  cases hg'
  exact ⟨qId, [0] ++ [0], hr, hn, hrs, hs, hc⟩

end
end Benitoite.Release.Refinement.Surface.ReflectRangeParamsExamples
