import Benitoite.Release.Refinement.Surface.ReflectBody
import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport
import Benitoite.Exchange.Convert
import Benitoite.Release.Refinement.Surface.ReflectRecordPattern

/-! # record のパターンの位置の例

record のパターンの位置（書いた順の欄の位置）の条件 `RecordPatPositionsOk`（位置の数と子の数の一致、空でない、
重複しない、欄の数より小さい）を、一般の検査（`Pattern.Valid`・`CheckPatterns.patternValid`）、交換の読み手
（`Pattern.toSurface`）、実入口 `CheckAccept.checkProgramAccepted`、`@reflect` の写し（`Pattern.reflectMatch?`）で照らす。
入力の作りは `ReflectBodyEntryExamples` と同じである。
-/
namespace Benitoite.Release.Refinement.Surface.RecordPositionExamples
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
`RS(name: String)`・`RW(inner: RS)`・`R3(pair: R2, last: Boolean)`（欄の参照の関数 `v`・`name`・`inner`）、`Sh` の構成子 `Sh.A`・`Sh.B`（判定の関数 `Sh.isA`）。 -/

private def userCons : ConName → Option ConDecl := fun c =>
  if c = "Pair" then some ⟨"Pair", 0, [int, bool]⟩
  else if c = "PI" then some ⟨"PI", 0, [int, int]⟩
  else if c = "Box" then some ⟨"Box", 1, [.tvar 0]⟩
  else if c = "R" then some ⟨"R", 0, [int]⟩
  else if c = "R2" then some ⟨"R2", 0, [int, bool]⟩
  else if c = "RS" then some ⟨"RS", 0, [str]⟩
  else if c = "RW" then some ⟨"RW", 0, [.data "RS" []]⟩
  else if c = "R3" then some ⟨"R3", 0, [.data "R2" [], bool]⟩
  else if c = "Sh.A" then some ⟨"Sh", 0, []⟩
  else if c = "Sh.B" then some ⟨"Sh", 0, []⟩
  else none
private def userCtors : DataName → List ConName := fun d =>
  if d = "Pair" then ["Pair"] else if d = "PI" then ["PI"] else if d = "Box" then ["Box"] else if d = "R" then ["R"]
  else if d = "R2" then ["R2"] else if d = "RS" then ["RS"] else if d = "RW" then ["RW"] else if d = "R3" then ["R3"]
  else if d = "Sh" then ["Sh.A", "Sh.B"]
  else []
private def userInfo : DataName → Option DataVarianceDecl := fun d =>
  if d = "Box" then some ⟨1, [.covariant], [], []⟩
  else if d = "Pair" || d = "PI" || d = "R" || d = "R2" || d = "RS" || d = "RW" || d = "R3" || d = "Sh" then some ⟨0, [], [], []⟩
  else none
private def userData : List DataName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "R3", "Sh"]
private def userCtorNames : List ConName := ["Pair", "PI", "Box", "R", "R2", "RS", "RW", "R3", "Sh.A", "Sh.B"]

private def lookup (defs : List (String × Def)) (f : FunName) : Option Def := (defs.find? (·.1 == f)).map (·.2)

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := fun c => (userCons c).or ((StandardModel.program []).cons c)
    conFields := fun c => if c = "R" then some ["v"] else if c = "R2" then some ["v", "flag"]
      else if c = "RS" then some ["name"] else if c = "RW" then some ["inner"]
      else if c = "R3" then some ["pair", "last"] else none
    records := fun c => if c = "R" then some ⟨"R", 0, [("v", int)]⟩
      else if c = "R2" then some ⟨"R2", 0, [("v", int), ("flag", bool)]⟩
      else if c = "RS" then some ⟨"RS", 0, [("name", str)]⟩
      else if c = "RW" then some ⟨"RW", 0, [("inner", .data "RS" [])]⟩
      else if c = "R3" then some ⟨"R3", 0, [("pair", .data "R2" []), ("last", bool)]⟩ else none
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

/-- `@reflect` の無い関数（一般の検査だけを通す）。 -/
private def pdecl (param r : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := ["x"], params := [param], ret := r, eff := Eff.empty, body := body }
private def one1 (d : Def) : List (String × Def) := [("f", d)]
private def rTy : Ty := .data "R" []
private def r2Ty : Ty := .data "R2" []
private def rwTy : Ty := .data "RW" []
/-- `let pat = x; rest`（`x` は `.local 0`）。 -/
private def bindBody (pat : Pattern) (ty : Ty) (rest : Block) : Block := .bindPat .bind pat ty (.local 0) rest
/-- 交換の読み手が断るか（誤りの文は前と同じ）。 -/
private def exchangeRefuses (p : Benitoite.Exchange.Pattern) : Bool :=
  match Benitoite.Exchange.Pattern.toSurface p with
  | .error e => e == "invalid record pattern positions"
  | .ok _ => false
private def exchangeAccepts (p : Benitoite.Exchange.Pattern) : Bool :=
  match Benitoite.Exchange.Pattern.toSurface p with
  | .error _ => false
  | .ok _ => true

/-! ## 断る形

同じ位置の重複、空、範囲の外、位置の数と子の数の食い違い、入れ子の record の中の重複。どれも `patternValid` が偽、
交換の読み手が断り、`let` のパターンに置いた関数を型付けと実入口が断る（`R` に二つの欄を書いた `countPat` は、
欄の数が宣言と合わないので、実入口の拒否だけを確かめる）。 -/

private def dupPat : Pattern := .record "R" 1 [0, 0] [.var, .var]
private def emptyPat : Pattern := .record "R" 1 [] []
private def outPat : Pattern := .record "R" 1 [1] [.var]
private def countPat : Pattern := .record "R" 2 [0] [.var, .var]
/-- 欄の数が宣言（`R2` の二つの欄）と合う形の数の食い違い。 -/
private def count2Pat : Pattern := .record "R2" 2 [0] [.var, .var]
private def nestedDupPat : Pattern := .record "RW" 1 [0] [.record "RS" 1 [0, 0] [.var, .var]]

#guard !CheckPatterns.patternValid dupPat
#guard !CheckPatterns.patternValid emptyPat
#guard !CheckPatterns.patternValid outPat
#guard !CheckPatterns.patternValid countPat
#guard !CheckPatterns.patternValid count2Pat
#guard !CheckPatterns.patternValid nestedDupPat
-- 入れ子の中だけが誤り（外の record の位置は正しい）。
#guard recordPatPositionsOkB 1 [0] 1
#guard !decide (Pattern.Valid nestedDupPat)

#guard exchangeRefuses (.record "R" 1 [0, 0] [.var, .var])
#guard exchangeRefuses (.record "R" 1 [] [])
#guard exchangeRefuses (.record "R" 1 [1] [.var])
#guard exchangeRefuses (.record "R" 2 [0] [.var, .var])
#guard exchangeRefuses (.record "R2" 2 [0] [.var, .var])
#guard exchangeRefuses (.record "RW" 1 [0] [.record "RS" 1 [0, 0] [.var, .var]])

private def dupDefs := one1 (pdecl rTy rTy (bindBody dupPat rTy (.last (.local 1))))
private def emptyDefs := one1 (pdecl rTy rTy (bindBody emptyPat rTy (.last (.local 0))))
private def outDefs := one1 (pdecl rTy rTy (bindBody outPat rTy (.last (.local 0))))
private def countDefs := one1 (pdecl rTy rTy (bindBody countPat rTy (.last (.local 1))))
private def count2Defs := one1 (pdecl r2Ty r2Ty (bindBody count2Pat r2Ty (.last (.local 1))))
private def nestedDupDefs := one1 (pdecl rwTy rwTy (bindBody nestedDupPat rwTy (.last (.local 1))))
/-- `@reflect` の関数の重複（前の確かめの `let R{v: a, v: b} = x; x` の形）。 -/
private def reflectDupDefs := one1 (rdecl "x" rTy rTy (bindBody dupPat rTy (.last (.local 1))))

#guard reflect_entry% "dup typed" (!typed dupDefs)
#guard reflect_entry% "dup accepted" (!accepted dupDefs)
#guard reflect_entry% "empty typed" (!typed emptyDefs)
#guard reflect_entry% "empty accepted" (!accepted emptyDefs)
#guard reflect_entry% "out typed" (!typed outDefs)
#guard reflect_entry% "out accepted" (!accepted outDefs)
#guard reflect_entry% "count accepted" (!accepted countDefs)
#guard reflect_entry% "count2 typed" (!typed count2Defs)
#guard reflect_entry% "count2 accepted" (!accepted count2Defs)
#guard reflect_entry% "nested dup typed" (!typed nestedDupDefs)
#guard reflect_entry% "nested dup accepted" (!accepted nestedDupDefs)
#guard reflect_entry% "reflect dup accepted" (!accepted reflectDupDefs)

/-! ## 写しの守り

型付けを経ずに写しを呼んでも、同じ欄を二度書いたパターン、空のパターン、範囲の外の位置、位置と子の数の食い違い、
入れ子の中の重複の束縛を作らない。正しいパターンの束縛は宣言の順に並ぶ。 -/

private def okPat : Pattern := .record "R" 1 [0] [.var]
private def okDefs := one1 (rdecl "x" rTy rTy (bindBody okPat rTy (.last (.local 1))))
private def benv (defs : List (String × Def)) : ReflectBodyEnv :=
  (source defs).reflectBodyEnv (input defs).formation (.ofInput (input defs)) "f"

#guard reflect_entry% "dup reflectMatch none"
  ((dupPat.reflectMatch? (benv reflectDupDefs) (some (.var 0)) rTy).isNone)
#guard reflect_entry% "empty reflectMatch none"
  ((emptyPat.reflectMatch? (benv reflectDupDefs) (some (.var 0)) rTy).isNone)
#guard reflect_entry% "ok reflectMatch len"
  ((okPat.reflectMatch? (benv okDefs) (some (.var 0)) rTy).map (·.2.length) == some 1)

/-- 書いた順と宣言の順が違う二つの欄の束縛は、宣言の順（`R2` の `Integer`・`Boolean`）に並ぶ。 -/
private def r2BothPat : Pattern := .record "R2" 2 [1, 0] [.var, .var]
#guard reflect_entry% "r2 both reflectMatch tys"
  (match (r2BothPat.reflectMatch? (benv okDefs) (some (.var 0)) r2Ty).map (fun r => r.2.map (·.2)) with
    | some [Ty.base .integer, Ty.base .boolean] => true
    | _ => false)
-- 守りの条件を一つずつ: 範囲の外、欄の数は宣言と合い位置と子の数だけが違う形、外は正しく内側だけが重複した形。
#guard reflect_entry% "out reflectMatch none"
  (((Pattern.record "R2" 2 [2] [.var]).reflectMatch? (benv okDefs) (some (.var 0)) r2Ty).isNone)
#guard reflect_entry% "count2 reflectMatch none"
  ((count2Pat.reflectMatch? (benv okDefs) (some (.var 0)) r2Ty).isNone)
#guard reflect_entry% "nested dup reflectMatch none"
  ((nestedDupPat.reflectMatch? (benv okDefs) (some (.var 0)) rwTy).isNone)

/-! ## 通る形

一つの欄、書いた順と宣言の順が違う二つの欄、入れ子の正しい record。`patternValid` が真で、核のパターン・束縛の数・
型付け・実入口の結果は前と同じ。 -/

private def r2Pat : Pattern := .record "R2" 2 [1, 0] [.var, .wild]
private def nestedOkPat : Pattern := .record "RW" 1 [0] [.record "RS" 1 [0] [.var]]

#guard CheckPatterns.patternValid okPat
#guard CheckPatterns.patternValid r2Pat
#guard CheckPatterns.patternValid nestedOkPat
#guard (match okPat.toCore with | .con "R" [.var] => true | _ => false)
#guard (match r2Pat.toCore with | .con "R2" [.wild, .var] => true | _ => false)
#guard (match nestedOkPat.toCore with | .con "RW" [.con "RS" [.var]] => true | _ => false)
#guard okPat.binders == 1 && r2Pat.binders == 1 && nestedOkPat.binders == 1

#guard exchangeAccepts (.record "R" 1 [0] [.var])
#guard exchangeAccepts (.record "R2" 2 [1, 0] [.var, .wild])
#guard exchangeAccepts (.record "RW" 1 [0] [.record "RS" 1 [0] [.var]])

private def okIntDefs := one1 (pdecl rTy int (bindBody okPat rTy (.last (.local 0))))
private def r2Defs := one1 (pdecl r2Ty bool (bindBody r2Pat r2Ty (.last (.local 0))))
private def nestedOkDefs := one1 (pdecl rwTy str (bindBody nestedOkPat rwTy (.last (.local 0))))

#guard reflect_entry% "ok typed" (typed okIntDefs)
#guard reflect_entry% "ok accepted" (accepted okIntDefs)
#guard reflect_entry% "r2 typed" (typed r2Defs)
#guard reflect_entry% "r2 accepted" (accepted r2Defs)
#guard reflect_entry% "nested ok typed" (typed nestedOkDefs)
#guard reflect_entry% "nested ok accepted" (accepted nestedOkDefs)
#guard reflect_entry% "reflect ok accepted" (accepted okDefs)

/-! ## 判定と述語

全域の判定と述語の同値、交換の読み手の前の書き方との関係。 -/

example : RecordPatPositionsOk 2 [1, 0] 2 := by decide
example : ¬ RecordPatPositionsOk 1 [] 0 := by decide
example : RecordBuildPositionsOk 2 [1, 0] 2 := ⟨rfl, List.Perm.swap 0 1 []⟩
example : ¬ RecordBuildPositionsOk 2 [0, 0] 2 := fun h =>
  absurd (h.2.nodup_iff.mpr List.nodup_range) (by decide)
#guard recordBuildPositionsOkB 2 [1, 0] 2
#guard !recordBuildPositionsOkB 2 [0, 0] 2
#guard !recordBuildPositionsOkB 2 [0, 1] 3
example : RecordUpdatePositionsOk 3 [2] 1 := by decide
example : ¬ RecordUpdatePositionsOk 3 [3] 1 := by decide
-- 前の書き方は空のパターンを断らなかった。
#guard (([] : List Nat).length != 0 || ([] : List Nat).eraseDups != [] || ([] : List Nat).any (fun i => i >= 1)) == false
#guard !recordPatPositionsOkB 1 [] 0


/-! ## 型付けと写しの束縛の対応

`R2(v: Integer, flag: Boolean)` の record のパターンを、型付け（`CheckPatterns.surfacePatTy`）と写し
（`Pattern.reflectMatch?`）の両方で照らし、二つの束縛の列の sort の位置が位置ごとに一致することを確かめる
（`Pattern.reflectBindSlots_record` の具体の場合）。書いた順と宣言の順が違う形、一部の欄だけの形、入れ子の形。 -/

private def tyPat (p : Pattern) (a : Ty) : Option (List SortSlot) :=
  (CheckPatterns.surfacePatTy (input okDefs).formation (input okDefs).D p a).map (·.map Ty.reflectSlot)
private def reflPat (p : Pattern) (a : Ty) : Option (List SortSlot) :=
  (p.reflectMatch? (benv okDefs) (some (.var 0)) a).map (·.2.map (·.2.reflectSlot))

/-- `case R2(flag: f, v: x)`。 -/
private def r2SwapPat : Pattern := .record "R2" 2 [1, 0] [.var, .var]
/-- `case R2(flag: f)`。 -/
private def r2FlagPat : Pattern := .record "R2" 2 [1] [.var]
/-- `case Some(R2(v: x))`。 -/
private def someR2Pat : Pattern := .con none "Option.Some" [.record "R2" 2 [0] [.var]]
private def optR2Ty : Ty := .data "Option" [r2Ty]

private def slotInt : SortSlot := .fixed .integer
private def slotBool : SortSlot := .fixed .boolean

#guard reflect_entry% "r2 swap typing slots" (tyPat r2SwapPat r2Ty == some [slotInt, slotBool])
#guard reflect_entry% "r2 swap reflect slots" (reflPat r2SwapPat r2Ty == some [slotInt, slotBool])
#guard reflect_entry% "r2 flag typing slots" (tyPat r2FlagPat r2Ty == some [slotBool])
#guard reflect_entry% "r2 flag reflect slots" (reflPat r2FlagPat r2Ty == some [slotBool])
#guard reflect_entry% "some r2 typing slots" (tyPat someR2Pat optR2Ty == some [slotInt])
#guard reflect_entry% "some r2 reflect slots" (reflPat someR2Pat optR2Ty == some [slotInt])
-- 型付けと写しの列が等しい（同じ式で比べる）。
#guard reflect_entry% "r2 swap agree" (tyPat r2SwapPat r2Ty == reflPat r2SwapPat r2Ty)
#guard reflect_entry% "r2 flag agree" (tyPat r2FlagPat r2Ty == reflPat r2FlagPat r2Ty)
#guard reflect_entry% "some r2 agree" (tyPat someR2Pat optR2Ty == reflPat someR2Pat optR2Ty)

-- 欄の対応の補題の具体の場合: 書いた欄には子の核のパターン、書かなかった欄には `_`。
example : (recordFields 2 [1] ([Pattern.var].map Pattern.toCore) .wild)[1]? = some .var :=
  RecordPatPositionsOk.toCore_written (positions := [1]) (ps := [Pattern.var]) (by decide) (k := 0) (by decide)
example : (recordFields 2 [1] ([Pattern.var].map Pattern.toCore) .wild)[0]? = some .wild :=
  RecordPatPositionsOk.toCore_unwritten (positions := [1]) (ps := [Pattern.var]) (by decide) (by decide)
example : (recordFields 2 [1, 0] ([Pattern.var, .wild].map Pattern.toCore) .wild)[0]? = some .wild :=
  RecordPatPositionsOk.toCore_written (positions := [1, 0]) (ps := [Pattern.var, .wild]) (by decide) (k := 1) (by decide)
-- 同じ三つの位置の値を `#guard` で確かめる（`Pat` の等しさを判定せず、照合で `.var`・`.wild` を見る）。
#guard (match (recordFields 2 [1] ([Pattern.var].map Pattern.toCore) .wild)[1]? with
  | some Pat.var => true
  | _ => false)
#guard (match (recordFields 2 [1] ([Pattern.var].map Pattern.toCore) .wild)[0]? with
  | some Pat.wild => true
  | _ => false)
#guard (match (recordFields 2 [1, 0] ([Pattern.var, .wild].map Pattern.toCore) .wild)[0]? with
  | some Pat.wild => true
  | _ => false)
-- 整列の補題の具体の場合: 位置 `[1, 0]` の組を整列して連結した列は、宣言の順に引いて連結した列。
#guard ((([(1, ["f"]), (0, ["x"])] : List (Nat × List String)).mergeSort fun x y => x.1 ≤ y.1).flatMap (·.2)) ==
  ["x", "f"]
#guard ((List.range 2).flatMap fun i =>
  (((([(1, ["f"]), (0, ["x"])] : List (Nat × List String)).mergeSort fun x y => x.1 ≤ y.1).find?
    fun y => y.1 == i).map (·.2)).getD []) == ["x", "f"]
example : ((([(1, ["f"]), (0, ["x"])] : List (Nat × List String)).mergeSort fun x y => x.1 ≤ y.1).flatMap (·.2)) =
    (List.range' 0 2).flatMap fun i =>
      (((([(1, ["f"]), (0, ["x"])] : List (Nat × List String)).mergeSort fun x y => x.1 ≤ y.1).find?
        fun y => y.1 == i).map (·.2)).getD [] :=
  flatMap_sorted_eq_range' 2 0 (mergeSort_key_strict (by decide)) fun x hx => by
    have hx' := (List.mergeSort_perm _ _).mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl <;> decide

/-! ## 型引数を持つ構成子の中の record と、子の言明からの record の段

`case Some(R2(flag: f, v: x))` を `Option[R2]` に当てる。`Option.Some` の欄は型変数で、照合する型の型引数 `R2` で
具体化して初めて record の型になる。型付けと写しの束縛の列は、どちらも宣言の順（`Integer`・`Boolean`）に並ぶ。

record の段の一般の補題（`Pattern.reflectBindSlots_record_of_children`）は、子の言明だけを仮定に取る。子が変数の
パターンなら `Pattern.reflectBindSlots_var` で閉じる。 -/

/-- `case Some(R2(flag: f, v: x))`。 -/
private def someR2SwapPat : Pattern := .con none "Option.Some" [.record "R2" 2 [1, 0] [.var, .var]]

#guard reflect_entry% "some r2 swap typing slots" (tyPat someR2SwapPat optR2Ty == some [slotInt, slotBool])
#guard reflect_entry% "some r2 swap reflect slots" (reflPat someR2SwapPat optR2Ty == some [slotInt, slotBool])
#guard reflect_entry% "some r2 swap agree" (tyPat someR2SwapPat optR2Ty == reflPat someR2SwapPat optR2Ty)
-- 写しの束縛の型そのものも宣言の順（具体化した欄の型）。
#guard reflect_entry% "some r2 swap reflect tys"
  (match (someR2SwapPat.reflectMatch? (benv okDefs) (some (.var 0)) optR2Ty).map (fun r => r.2.map (·.2)) with
    | some [Ty.base .integer, Ty.base .boolean] => true
    | _ => false)
-- 写しの環境の欄の型は構成子の宣言の欄（`Program.reflectValueFieldTys`）。
#guard reflect_entry% "benv field tys R2"
  (match (benv okDefs).fieldTys "R2" with
    | [Ty.base .integer, Ty.base .boolean] => true
    | _ => false)

/-- `case R2(flag: f, v: x)` の束縛の対応を、子の変数の言明から得る。 -/
example : Pattern.ReflectBindSlots (input okDefs) (benv okDefs) (.record "R2" 2 [1, 0] [.var, .var]) :=
  Pattern.reflectBindSlots_record_of_children _ _ "R2" 2 [1, 0] [.var, .var] fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    subst hp
    exact Pattern.reflectBindSlots_var _ _

/-- `case R2(flag: f)` の束縛の対応を、子の変数の言明から得る。 -/
example : Pattern.ReflectBindSlots (input okDefs) (benv okDefs) (.record "R2" 2 [1] [.var]) :=
  Pattern.reflectBindSlots_record_of_children _ _ "R2" 2 [1] [.var] fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Pattern.reflectBindSlots_var _ _

/-! ## 全てのパターンの対応と、型引数で欄の型が決まる例

全てのパターンについての対応（`Pattern.reflectBindSlots_all`）は、上の例のパターンにもそのまま当てられる。`Box<A>(A)` の
欄は型変数で、`Box[List[Integer]]` に当てると欄の型がリストになり、中のリストのパターンの要素と残りを束縛できる。 -/

example : Pattern.ReflectBindSlots (input okDefs) (benv okDefs) someR2SwapPat :=
  Pattern.reflectBindSlots_all _ _ _

/-- `case Box([x, ..rest])`。 -/
private def boxListPat : Pattern := .con none "Box" [.list [.var] (some .bind) []]
private def boxListTy : Ty := .data "Box" [.list int]

#guard reflect_entry% "box list typing len" ((tyPat boxListPat boxListTy).map List.length == some 2)
#guard reflect_entry% "box list typing head" ((tyPat boxListPat boxListTy).bind List.head? == some slotInt)
#guard reflect_entry% "box list agree" (tyPat boxListPat boxListTy == reflPat boxListPat boxListTy)
#guard reflect_entry% "box list reflect tys"
  (match (boxListPat.reflectMatch? (benv okDefs) (some (.var 0)) boxListTy).map (fun r => r.2.map (·.2)) with
    | some [Ty.base .integer, Ty.list (Ty.base .integer)] => true
    | _ => false)

example : Pattern.ReflectBindSlots (input okDefs) (benv okDefs) boxListPat :=
  Pattern.reflectBindSlots_all _ _ _

/-! ## 一つの欄の子が複数の束縛を作る形

`case R3(last: z, pair: R2(flag: f, v: x))` を `R3` に当てる。束縛の列は宣言の順の欄ごとに並び、欄 `pair` の子が作る
二つの束縛（子の中でも宣言の順の `Integer`・`Boolean`）が、欄 `last` の束縛（`Boolean`）の前に、子の中の順のまま並ぶ。 -/

private def r3Ty : Ty := .data "R3" []
/-- `case R3(last: z, pair: R2(flag: f, v: x))`。 -/
private def r3NestPat : Pattern := .record "R3" 2 [1, 0] [.var, .record "R2" 2 [1, 0] [.var, .var]]

#guard reflect_entry% "r3 nest typing slots" (tyPat r3NestPat r3Ty == some [slotInt, slotBool, slotBool])
#guard reflect_entry% "r3 nest reflect slots" (reflPat r3NestPat r3Ty == some [slotInt, slotBool, slotBool])
#guard reflect_entry% "r3 nest agree" (tyPat r3NestPat r3Ty == reflPat r3NestPat r3Ty)
#guard reflect_entry% "r3 nest reflect tys"
  (match (r3NestPat.reflectMatch? (benv okDefs) (some (.var 0)) r3Ty).map (fun r => r.2.map (·.2)) with
    | some [Ty.base .integer, Ty.base .boolean, Ty.base .boolean] => true
    | _ => false)

example : Pattern.ReflectBindSlots (input okDefs) (benv okDefs) r3NestPat :=
  Pattern.reflectBindSlots_all _ _ _

end
end Benitoite.Release.Refinement.Surface.RecordPositionExamples
