import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Release.Refinement.Surface.ReflectEraseRangesRows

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

end
end Benitoite.Release.Refinement.Surface.ReflectRangeParamsExamples
