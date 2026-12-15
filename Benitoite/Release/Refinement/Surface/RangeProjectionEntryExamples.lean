import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.Predicates
import Benitoite.Release.Refinement.PublicNames
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 篩の中の Range の公開の射影の写しと、今の実入口での局所確認

利用者の篩に書く `Range.minimum(c)` などの9個の公開名を、どの欄の観測（`Term.field`）へ写すかを表に固定する。
表の行は、合成表の精密な射影の本体（`StandardSafe.PreciseGetter`、b092〜b100）が取り出す欄の参照
（`PreciseGetter.ref`）と測度（`PreciseGetter.measure`）に一致し、record の欄の名前からの既存の写し
`fieldTermOf`（設計書 01-12「Elaborated surface syntax and surface typing」）とも一致する。整数を返す7名は欄の値そのもの、
List を返す2名は欄の List であり、篩の中では `List.length` の測度を通して長さの観測として使う。

写した `Ty.refined` を利用者の関数の header に置いた小さなプログラムを、今の `CheckAccept.checkProgramAccepted`
へ渡す。篩の注釈の `.field` は `CheckFormation.declaredTerm` → `fieldCheck` で検査され、名前（`Program.lookupFun`）
を通らない。表に無い `Range.get` は表から項が得られず、欄 `element` の型は型変数なので `fieldTermOf` も項を返さない。
-/
namespace Benitoite.Release.Refinement.Surface.RangeProjectionEntryExamples
open CheckTables InternalContracts
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

private theorem comparison_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "%Integer.lessOrEqual" = some StandardModel.Primitive.p041.signature := rfl
attribute [local cbv_opaque] StandardModel.builtins
attribute [local cbv_eval] comparison_lookup

private def int : Ty := .base .integer
private def ints : Ty := .list int
private def len (t : Term) : Term := .measure .listLength t
private def nm : Names := StandardSafe.names

/-! ## 9行の表 -/

/-- 公開名から欄の観測への写しの一行。`field` は所有の record の宣言の欄の名前（`Range.bnt`）、`ref` は欄の参照
（所有の data・構成子・位置・sort）、`measure` は篩の中で欄の項に掛ける測度（List の2名だけ `listLength`）。
`generic` は所有の record が型引数を一つ持つこと（利用者は `Range.CheckedLength[Integer]` などと書く）。 -/
structure ProjectionRow where
  publicName : String
  field : String
  ref : FieldRef
  measure : Option Measure
  generic : Bool
  deriving DecidableEq

private def ci : String := "Benitoite.Range.CheckedInteger"
private def cl : String := "Benitoite.Range.CheckedLength"
private def cx : String := "Benitoite.Range.CheckedIndex"

def minimumRow : ProjectionRow := ⟨"Range.minimum", "minimum", ⟨ci, ci, 0, .integer⟩, none, false⟩
def maximumRow : ProjectionRow := ⟨"Range.maximum", "maximum", ⟨ci, ci, 1, .integer⟩, none, false⟩
def valueRow : ProjectionRow := ⟨"Range.value", "value", ⟨ci, ci, 2, .integer⟩, none, false⟩
def lengthMinimumRow : ProjectionRow := ⟨"Range.lengthMinimum", "minimum", ⟨cl, cl, 0, .integer⟩, none, true⟩
def lengthMaximumRow : ProjectionRow := ⟨"Range.lengthMaximum", "maximum", ⟨cl, cl, 1, .integer⟩, none, true⟩
def checkedLengthRow : ProjectionRow := ⟨"Range.checkedLength", "length", ⟨cl, cl, 2, .integer⟩, none, true⟩
def lengthValuesRow : ProjectionRow := ⟨"Range.lengthValues", "values", ⟨cl, cl, 3, .list⟩, some .listLength, true⟩
def indexValueRow : ProjectionRow := ⟨"Range.indexValue", "index", ⟨cx, cx, 1, .integer⟩, none, true⟩
def indexValuesRow : ProjectionRow := ⟨"Range.indexValues", "values", ⟨cx, cx, 0, .list⟩, some .listLength, true⟩

/-- 9行の表。順は `StandardSafe.PreciseGetter.all` と同じ。 -/
def rows : List ProjectionRow := [minimumRow, maximumRow, valueRow, lengthMinimumRow, lengthMaximumRow,
  checkedLengthRow, lengthValuesRow, indexValueRow, indexValuesRow]

/-- 公開名の呼び出し `name(t)` を写した項。欄の値（List の2名では欄の List）である。 -/
def ProjectionRow.term (row : ProjectionRow) (t : Term) : Term := .field row.ref t

/-- 篩の中の観測の項。整数の7名は欄の値、List の2名は欄の List の長さ。 -/
def ProjectionRow.observation (row : ProjectionRow) (t : Term) : Term := viewTerm row.measure (row.term t)

/-- 公開名から表の行を引く。表に無い名前は none（処理系の写しでは篩に書けない）。 -/
def projectionRow? (name : String) : Option ProjectionRow := rows.find? (·.publicName == name)

/-- 表は、合成表の精密な射影の本体（b092〜b100）が取り出す欄の参照・測度・行の名前と同じ順で一致する。 -/
theorem rows_refs : rows.map ProjectionRow.ref = StandardSafe.PreciseGetter.all.map StandardSafe.PreciseGetter.ref := rfl
theorem rows_measures :
    rows.map ProjectionRow.measure = StandardSafe.PreciseGetter.all.map StandardSafe.PreciseGetter.measure := rfl
theorem rows_names :
    rows.map ProjectionRow.publicName = StandardSafe.PreciseGetter.all.map (·.row.name) := rfl

/-- 表の公開名は、公開名の表（`PublicNames.safeEntries`）で合成表の精密側の鍵 b092〜b100 へ写る。 -/
theorem rows_composed :
    rows.map (fun row => (PublicNames.safeEntries.find? (·.publicName == row.publicName)).bind (·.composed)) =
      [some "%Range.minimum.refined", some "%Range.maximum.refined", some "%Range.value.refined",
       some "%Range.lengthMinimum.refined", some "%Range.lengthMaximum.refined", some "%Range.checkedLength.refined",
       some "%Range.lengthValues.refined", some "%Range.indexValue.refined", some "%Range.indexValues.refined"] := by
  decide

/-- 三つの record の宣言順の欄の名前（`Range.bnt`）。合成表の構成子の宣言（`StandardModel.program`）と組にして
`fieldTermOf` に渡す。 -/
private def rangeDecls : Declarations where
  funs := fun _ => none
  cons := (StandardModel.program []).cons
  conFields := fun c =>
    if c = ci then some ["minimum", "maximum", "value"]
    else if c = cl then some ["minimum", "maximum", "length", "values"]
    else if c = cx then some ["values", "index", "element"]
    else none

/-- 各行の欄の参照は、record の欄の名前からの既存の写し `fieldTermOf` の結果と一致する。 -/
example : fieldTermOf rangeDecls ci "minimum" (.var 0) = some (minimumRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls ci "maximum" (.var 0) = some (maximumRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls ci "value" (.var 0) = some (valueRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cl "minimum" (.var 0) = some (lengthMinimumRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cl "maximum" (.var 0) = some (lengthMaximumRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cl "length" (.var 0) = some (checkedLengthRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cl "values" (.var 0) = some (lengthValuesRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cx "index" (.var 0) = some (indexValueRow.term (.var 0)) := rfl
example : fieldTermOf rangeDecls cx "values" (.var 0) = some (indexValuesRow.term (.var 0)) := rfl

/-- `Range.get` は表に無い。欄 `element` の型は型変数 `T` なので sort を持たず、`fieldTermOf` も項を返さない。 -/
example : projectionRow? "Range.get" = none := by decide
example : fieldTermOf rangeDecls cx "element" (.var 0) = none := rfl
/-- `Range.get` の契約（`InternalContracts.checkedGet`）の結果は篩の無い `T` であり、欄との等号を持たない。 -/
example : checkedGet nm int = .param "checked" (checkedIndexType nm int) (.done int Eff.empty) := rfl

/-- 整数の7名の契約の結果の篩は、表の観測の項との等号 `r = 欄` を最初の連言に持つ。 -/
example : checkedIntegerProjection nm 0 = .param "checked" (checkedIntegerType nm)
    (.done (.refined int (.eq (.var 0) (minimumRow.observation (.var 1)))) Eff.empty) := rfl
example : checkedLengthProjection nm int 0 = .param "checked" (checkedLengthType nm int)
    (.done (.refined int (.eq (.var 0) (lengthMinimumRow.observation (.var 1)))) Eff.empty) := rfl
/-- List の2名の契約は欄の List との等号を持たず、長さの観測の関係だけを持つ（本体が欄を取り出すことと分ける）。
`lengthValues` は `L(r) = length 欄` と端点との比較、`indexValues` は `L(r) = L(values 欄)`。 -/
example : checkedIndexValues nm int = .param "checked" (checkedIndexType nm int)
    (.done (.refined ints (.eq (len (.var 0)) (indexValuesRow.observation (.var 1)))) Eff.empty) := rfl
example : checkedLengthValues nm int = .param "checked" (checkedLengthType nm int)
    (.done (.refined ints (.and (.eq (len (.var 0)) (checkedLengthRow.observation (.var 1)))
      (.and (.le (lengthMinimumRow.observation (.var 1)) (len (.var 0)))
        (.le (len (.var 0)) (lengthMaximumRow.observation (.var 1)))))) Eff.empty) := rfl

/-! ## 実入口への入力 -/

/-- 公開の射影は公開名の表の精密側を使う（`CheckedRangeEntryExamples` と同じ）。 -/
private def standardKey (name : String) : Option String :=
  match PublicNames.safeEntries.find? (fun e => e.publicName == name) with
  | some entry => entry.composed
  | none => some name

private def standardDecl (name : String) : Option FunDecl := do
  let key ← standardKey name
  let d ← (StandardModel.program []).defs key
  pure {
    tparams := d.tparams
    neffs := d.neffs
    names := d.names
    params := d.params
    ret := d.ret
    eff := d.eff
    rangeParams := d.rkinds }

private def call (name : String) (types : List Ty) (labels : List String)
    (args : List Expr) : Expr :=
  .call (.funName name types []) (labels.map some) (List.range args.length)
    (args.foldr Exprs.cons .nil)

/-- 公開の射影の呼び出し。合成表の精密側の引数名は `checked` である。 -/
private def project (name : String) (types : List Ty) (value : Expr) : Expr :=
  call name types ["checked"] [value]

/-- 利用者の引数 `c` の型。処理系の交換の書き出しと同じく、Checked* は使用位置の篩付き data として書く
（`userHeaderJson`）。 -/
private def ProjectionRow.paramTy (row : ProjectionRow) : Ty :=
  if row.ref.owner = ci then checkedIntegerType nm
  else if row.ref.owner = cl then checkedLengthType nm int
  else checkedIndexType nm int

private def ProjectionRow.types (row : ProjectionRow) : List Ty := if row.generic then [int] else []

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

/-- 各行の射影の契約（`InternalContracts`、整数の型引数で具体化）。 -/
private def ProjectionRow.contract (row : ProjectionRow) : Tel :=
  match row.publicName with
  | "Range.minimum" => checkedIntegerProjection nm 0
  | "Range.maximum" => checkedIntegerProjection nm 1
  | "Range.value" => checkedIntegerProjection nm 2
  | "Range.lengthMinimum" => checkedLengthProjection nm int 0
  | "Range.lengthMaximum" => checkedLengthProjection nm int 1
  | "Range.checkedLength" => checkedLength nm int
  | "Range.lengthValues" => checkedLengthValues nm int
  | "Range.indexValue" => checkedIndexProjection nm int
  | _ => checkedIndexValues nm int

/-- 契約の結果の型。結果の篩の中で `var 1` が引数である。注釈の無い `bind m <- NAME(c)` の束縛の型として、
処理系の交換の書き出しが書く推論した型（全ての引数が値の呼び出しは依存先を `c` に置き換えた精密な型）と同じ形である。 -/
private def ProjectionRow.resultTy (row : ProjectionRow) : Ty :=
  match row.contract with
  | .param _ _ (.done a _) => a
  | _ => .base .unit

/-! ## 名前から項への写し（`projectionTermOf`）と、契約との一致

`Surface.projectionTermOf` は、公開名を構成子と欄の名前へ引き、`fieldTermOf` で欄の項を作る。合成表の構成子の宣言の上で、
9行の表と同じ項を返し、表に無い名前（`Range.get` など）には none を返す。 -/

theorem projectionTermOf_rows :
    rows.map (fun row => projectionTermOf rangeDecls row.publicName (.var 0)) =
      rows.map (fun row => some (row.term (.var 0))) := rfl
example : projectionTermOf rangeDecls "Range.get" (.var 0) = none := rfl
example : projectionTermOf rangeDecls "Range.checkInteger" (.var 0) = none := rfl
example : projectionTermOf rangeDecls "CheckedInteger.minimum" (.var 0) = none := rfl
/-- 写しの名前の集合は表の公開名と同じ順で一致する。 -/
theorem projectionFields_names : rangeProjectionFields.map (·.1) = rows.map ProjectionRow.publicName := rfl

/-- 引数の型（使用位置の Checked* の篩付き data）の篩を、結果の文脈（`var 1` が引数）へ移したもの。 -/
private def ProjectionRow.argPred (row : ProjectionRow) : Pred :=
  match row.paramTy with
  | .refined _ p => p.lift
  | _ => .truth

/-- 契約の結果の篩（`var 0` が結果、`var 1` が引数）。 -/
private def ProjectionRow.resultPred (row : ProjectionRow) : Pred :=
  match row.resultTy with
  | .refined _ p => p
  | _ => .truth

/-- 契約の結果の篩と引数の篩の連言。 -/
def ProjectionRow.agreementPremises (row : ProjectionRow) : List Pred :=
  row.resultPred.conjuncts ++ row.argPred.conjuncts

/-- 結果の観測（List の2名は長さ）が、写した項の観測に等しい。 -/
def ProjectionRow.agreementGoal (row : ProjectionRow) : Pred :=
  .eq (viewTerm row.measure (.var 0)) (row.observation (.var 1))

/-- 一致の証明書。8行は契約の結果の篩の最初の連言そのものである。`lengthValues` は契約の `L(r) = 長さの欄` の
長さの欄を、引数の篩の `長さの欄 = L(values 欄)`（前提の番号3）で書き換える。 -/
def ProjectionRow.agreementCertificate (row : ProjectionRow) : Certificate :=
  if row.publicName = "Range.lengthValues" then
    .substitute (.eq (len (.var 1)) (.var 0)) (lengthField nm 2 (.var 1)) (len (lengthValues nm (.var 1)))
      (.hyp 3) (.use 0) .integer
  else .use 0

theorem agreement_checked :
    rows.all (fun row => row.agreementCertificate.check [] .empty [] row.agreementPremises row.agreementGoal) = true := by
  decide

/-- 9行のそれぞれで、契約の結果の篩と引数の篩から、結果の観測と写した項の観測の等号が従う（処理系が篩の中の
`Range.NAME(c)` を欄の項に置き換えることの、契約の上の根拠）。 -/
theorem agreement {row : ProjectionRow} (h : row ∈ rows) : Entails [] .empty [] row.agreementPremises row.agreementGoal :=
  Certificate.sound (List.all_eq_true.mp agreement_checked row h)

/-- 形 E（等号・直接）: 整数の行は `function v(c: T) -> Integer{r | r = Range.NAME(c)}`（`strict` なら
`r < Range.NAME(c)`）、List の行は `function v(c: T) -> List[Integer]{r | List.length(r) = List.length(Range.NAME(c))}`
（`strict` なら `<`）。本体は `return Range.NAME(c)`。結果の篩の中で `var 1` が `c` である。 -/
private def rowEqDef (row : ProjectionRow) (strict : Bool) : Def :=
  let obs := row.observation (.var 1)
  let ret := match row.measure with
    | none => .refined int (if strict then .lt (.var 0) obs else .eq (.var 0) obs)
    | some _ => .refined ints (if strict then .lt (len (.var 0)) obs else .eq (len (.var 0)) obs)
  definition ["c"] [row.paramTy] ret (.last (project row.publicName row.types (.local 0)))

/-- 形 E の整数の等号を逆順に書き、左右の項の順序が異なる証明の再生を確かめる。 -/
private def rowReverseEqDef (row : ProjectionRow) : Def :=
  {rowEqDef row false with ret := .refined int (.eq (row.observation (.var 1)) (.var 0))}

/-- 形 B（局所の束縛）: 整数の行は `function v(c: T) -> Integer{r | Range.NAME(c) <= r}`（`strict` なら
`Range.NAME(c) < r`）、List の行は形 E と同じ結果の篩。本体は `bind m <- Range.NAME(c)` の後に `return m`。
束縛の型は契約の結果の型（`resultTy`。束縛の篩の中でも `var 1` が `c`）。結果の篩の中では `var 2` が `c`。 -/
private def rowBoundDef (row : ProjectionRow) (strict : Bool) : Def :=
  let obs := row.observation (.var 1)
  let ret := match row.measure with
    | none => .refined int (if strict then .lt obs (.var 0) else .le obs (.var 0))
    | some _ => .refined ints (if strict then .lt (len (.var 0)) obs else .eq (len (.var 0)) obs)
  definition ["c"] [row.paramTy] ret
    (.bind .bind row.resultTy (project row.publicName row.types (.local 0)) (.last (.local 0)))

/-- 形 B の結果の篩を、本体を直接の `return Range.NAME(c)` にして置いた形（形 D）。 -/
private def rowDirectDef (row : ProjectionRow) : Def :=
  { rowBoundDef row false with body := .last (project row.publicName row.types (.local 0)) }

/-- `function within(c: Range.CheckedInteger) -> Integer{r | Range.minimum(c) <= r and r <= Range.maximum(c)}`、
本体 `bind v <- Range.value(c)` の後に `return v`。`beyond` は結果の篩を `Range.maximum(c) < r` にした対照。 -/
private def withinDef (beyond : Bool) : Def :=
  definition ["c"] [checkedIntegerType nm]
    (.refined int (if beyond then .lt (maximumRow.observation (.var 1)) (.var 0) else
      .and (.le (minimumRow.observation (.var 1)) (.var 0)) (.le (.var 0) (maximumRow.observation (.var 1)))))
    (.bind .bind valueRow.resultTy (project "Range.value" [] (.local 0)) (.last (.local 0)))

/-- `function counted(c: Range.CheckedLength[Integer]) -> Integer{r | r = List.length(Range.lengthValues(c))}`、
本体 `bind n <- Range.checkedLength(c)` の後に `return n`。 -/
private def countedDef : Def :=
  definition ["c"] [checkedLengthType nm int]
    (.refined int (.eq (.var 0) (lengthValuesRow.observation (.var 1))))
    (.bind .bind checkedLengthRow.resultTy (project "Range.checkedLength" [int] (.local 0)) (.last (.local 0)))

/-! 逆変の位置の探り: `function f(c: Range.CheckedInteger, x: Integer{v | Range.minimum(c) <= v}) -> Unit`。
引数 `x` の篩の中で `var 1` が `c` である。 -/

private def lowerDef : Def :=
  definition ["c", "x"] [checkedIntegerType nm, .refined int (.le (minimumRow.observation (.var 1)) (.var 0))]
    (.base .unit) (.last .unit)

/-- `f(c: c, x: Range.value(c))` は受理する（`c` の篩 `minimum <= value` と `value` の契約）。 -/
private def lowerValueDef : Def :=
  definition ["c"] [checkedIntegerType nm] (.base .unit)
    (.last (call "f" [] ["c", "x"] [.local 0, project "Range.value" [] (.local 0)]))

/-- `f(c: c, x: y)` は拒否する（`y` に下限の事実が無い）。 -/
private def lowerFreeDef : Def :=
  definition ["c", "y"] [checkedIntegerType nm, int] (.base .unit)
    (.last (call "f" [] ["c", "x"] [.local 1, .local 0]))

/-- `f(c: c, x: Range.value(d))` は拒否する（別の検査済みの値の欄は `c` の下限と結び付かない）。 -/
private def lowerOtherDef : Def :=
  definition ["c", "d"] [checkedIntegerType nm, checkedIntegerType nm] (.base .unit)
    (.last (call "f" [] ["c", "x"] [.local 1, project "Range.value" [] (.local 0)]))

/-- 表に無い `Range.get` を、欄 `element` の観測（`CheckedIndex[Integer]` で sort が integer）へ強いて写した形。
`function e(c: Range.CheckedIndex[Integer]) -> Integer{r | r = <element>(c)}`、本体 `return Range.get(c)`。
`plain` は結果の篩の無い対照。 -/
private def elementDef (plain : Bool) : Def :=
  definition ["c"] [checkedIndexType nm int]
    (if plain then int else .refined int (.eq (.var 0) (.field ⟨cx, cx, 2, .integer⟩ (.var 1))))
    (.last (project "Range.get" [int] (.local 0)))

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def input (defs : List (String × Def)) : Check.Input where
  D := { (source defs).declarations with
    funs := fun name => ((source defs).declarations.funs name).or (standardDecl name) }
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => name == "%Integer.lessOrEqual" && ts.isEmpty
  opPrim := fun op ty => match op, ty with
    | .binary .le, .base .integer => some ("%Integer.lessOrEqual", [])
    | _, _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! 整数の線形の含意には、核（`Certificate.check`）が再検査する証明書を渡す。探索は、枝の事実の二つの原子の矛盾と、
線形の事実を係数1で三つまで足して全係数0・負の上限になる組を探す（`ListLiteralEntryExamples` の探索を三つまでにした）。
核の検査を通らない候補は none のままにし、含意の義務を省かない。 -/

private def atomConflict (facts : List NNF) : Option Refutation :=
  facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i) else none

private def subsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | k + 1, i :: rest => (subsets k rest).map (i :: ·) ++ subsets (k + 1) rest

private def sumConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let linear := facts.zipIdx.filterMap fun (q, i) => q.linear?.map fun _ => i
  (subsets 3 linear).findSome? fun s => do
    if s.length < 2 then none else
    let sum ← linearCombination keys.length facts (s.map (·, 1))
    if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
      some (.derive (.combine (s.map (·, 1)) sum) (.closeLinear facts.length))
    else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match atomConflict facts with
    | some proof => some proof
    | none => match todo with
      | [] => sumConflict keys facts
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let proof ← proofSearch keys (nnfWeight nnf + 1) [nnf] []
  let c : Certificate := .refute proof
  if c.check [] .empty [] query.premises query.goal then some c else none

private def bodyQueries (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q {} rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 同じ位置の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := (defs.zipIdx.flatMap fun ((_, d), i) =>
    bodyQueries q (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap
      (·.query)
  { q with logicCertificates := fun path _ =>
      let here := queries.filter (·.path == path)
      let shared := here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none
      shared }

private def entry (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (certifiedInput defs) accept (source defs)

private def accepted (defs : List (String × Def)) : Bool := (entry defs).toBool

/-- 実入口が型付けの段で断り、その種類が `rejected`（打ち切りの `unknown` ではない）である。 -/
private def rejected (defs : List (String × Def)) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected
  | _ => false

/-- 実入口が型付けの段で、位置 `path` で断り、その種類が `rejected` である。 -/
private def rejectedAt (defs : List (String × Def)) (path : List Nat) : Bool :=
  match entry defs with
  | .error (.typing e) => e.kind == .rejected && e.path == path
  | _ => false

/-- 証明書なし（検査器の既定の候補だけ）の実入口。 -/
private def plainEntry (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (input defs) accept (source defs)

/-- 証明書なしの実入口が型付けの段で、位置 `path` で断り、その種類が `rejected` である。 -/
private def plainRejectedAt (defs : List (String × Def)) (path : List Nat) : Bool :=
  match plainEntry defs with
  | .error (.typing e) => e.kind == .rejected && e.path == path
  | _ => false

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`CheckedRangeEntryExamples` と同じ形）。 -/
elab "range_projection% " "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. => return e
  | .step value .. => return value

/-- 拒否の段・位置・理由を記録のために表示する。 -/
elab "#range_projection_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 9行の受理と拒否

形 B（局所の束縛）は、9行とも束縛した後の値の部分型の義務を証明書で閉じて受理し、契約を越える主張を拒否する。
形 E（直接の `return`）では、契約と利用者の篩の等号が同じ順序なら、分割と前提の照合で証明できる。
`checkedLength` と `indexValue` の等号を逆順に書いた対照、および契約と `c` の篩の連鎖を要する
`lengthValues` では、証明書なしで拒否し、核の検査を通る証明書を載せると受理する。 -/

-- minimumRow（PreciseGetter.minimum）
#guard range_projection% (accepted [("v", rowEqDef minimumRow false)])
#guard range_projection% (rejected [("v", rowEqDef minimumRow true)])
#guard range_projection% (accepted [("v", rowBoundDef minimumRow false)])
#guard range_projection% (rejected [("v", rowBoundDef minimumRow true)])
-- maximumRow（PreciseGetter.maximum）
#guard range_projection% (accepted [("v", rowEqDef maximumRow false)])
#guard range_projection% (rejected [("v", rowEqDef maximumRow true)])
#guard range_projection% (accepted [("v", rowBoundDef maximumRow false)])
#guard range_projection% (rejected [("v", rowBoundDef maximumRow true)])
-- valueRow（PreciseGetter.value）
#guard range_projection% (accepted [("v", rowEqDef valueRow false)])
#guard range_projection% (rejected [("v", rowEqDef valueRow true)])
#guard range_projection% (accepted [("v", rowBoundDef valueRow false)])
#guard range_projection% (rejected [("v", rowBoundDef valueRow true)])
-- lengthMinimumRow（PreciseGetter.lengthMinimum）
#guard range_projection% (accepted [("v", rowEqDef lengthMinimumRow false)])
#guard range_projection% (rejected [("v", rowEqDef lengthMinimumRow true)])
#guard range_projection% (accepted [("v", rowBoundDef lengthMinimumRow false)])
#guard range_projection% (rejected [("v", rowBoundDef lengthMinimumRow true)])
-- lengthMaximumRow（PreciseGetter.lengthMaximum）
#guard range_projection% (accepted [("v", rowEqDef lengthMaximumRow false)])
#guard range_projection% (rejected [("v", rowEqDef lengthMaximumRow true)])
#guard range_projection% (accepted [("v", rowBoundDef lengthMaximumRow false)])
#guard range_projection% (rejected [("v", rowBoundDef lengthMaximumRow true)])
-- checkedLengthRow（PreciseGetter.checkedLength）
-- 等号を逆順に書くと線形結合による証明書を要する。
#guard range_projection% (plainRejectedAt [("v", rowReverseEqDef checkedLengthRow)] [0, 0, 1])
#guard range_projection% (accepted [("v", rowReverseEqDef checkedLengthRow)])
#guard range_projection% (accepted [("v", rowEqDef checkedLengthRow false)])
#guard range_projection% ((plainEntry [("v", rowEqDef checkedLengthRow false)]).isOk)
#guard range_projection% (rejected [("v", rowEqDef checkedLengthRow true)])
#guard range_projection% (accepted [("v", rowBoundDef checkedLengthRow false)])
#guard range_projection% (rejected [("v", rowBoundDef checkedLengthRow true)])
-- lengthValuesRow（PreciseGetter.lengthValues）
#guard range_projection% (rejected [("v", rowEqDef lengthValuesRow true)])
#guard range_projection% (accepted [("v", rowBoundDef lengthValuesRow false)])
#guard range_projection% (rejected [("v", rowBoundDef lengthValuesRow true)])
-- indexValueRow（PreciseGetter.indexValue）
-- 等号を逆順に書くと線形結合による証明書を要する。
#guard range_projection% (plainRejectedAt [("v", rowReverseEqDef indexValueRow)] [0, 0, 1])
#guard range_projection% (accepted [("v", rowReverseEqDef indexValueRow)])
#guard range_projection% (accepted [("v", rowEqDef indexValueRow false)])
#guard range_projection% ((plainEntry [("v", rowEqDef indexValueRow false)]).isOk)
#guard range_projection% (rejected [("v", rowEqDef indexValueRow true)])
#guard range_projection% (accepted [("v", rowBoundDef indexValueRow false)])
#guard range_projection% (rejected [("v", rowBoundDef indexValueRow true)])
-- indexValuesRow（PreciseGetter.indexValues）
#guard range_projection% (accepted [("v", rowEqDef indexValuesRow false)])
#guard range_projection% (rejected [("v", rowEqDef indexValuesRow true)])
#guard range_projection% (accepted [("v", rowBoundDef indexValuesRow false)])
#guard range_projection% (rejected [("v", rowBoundDef indexValuesRow true)])
-- lengthValues の形 E は契約と c の篩の連鎖を要し、証明書なしでは位置 [0,0,1] で拒否する。
#guard range_projection% (plainRejectedAt [("v", rowEqDef lengthValuesRow false)] [0, 0, 1])
#guard range_projection% (accepted [("v", rowEqDef lengthValuesRow false)])

/-! ### 形 D: 直接の `return Range.NAME(c)` で、結果の篩が契約と字面で一致しない形

呼び出しの位置 `[0,0,1,0]` には、呼び出しの結果を期待の型へ渡す部分型の義務（番号 0）が出る。呼び出しの引数 `c` の
部分型の義務は、引数の義務の位置 `[0,0,1,0,3]`（`CheckInfer.argumentObligation`）に出るので、二つの義務は別の鍵を
持つ。証明書なしでは位置 `[0,0,1]` で拒否し、核の検査を通る証明書を載せると受理する。 -/

#guard range_projection% (plainRejectedAt [("v", rowDirectDef minimumRow)] [0, 0, 1])
#guard range_projection% (accepted [("v", rowDirectDef minimumRow)])
#guard range_projection% (plainRejectedAt [("v", rowDirectDef indexValueRow)] [0, 0, 1])
#guard range_projection% (accepted [("v", rowDirectDef indexValueRow)])

-- checkedIntegerType の篩 minimum <= value <= maximum を、射影の観測で書いた結果の篩へ渡す。
#guard range_projection% (accepted [("within", withinDef false)])
-- checkedIntegerType は maximum < value を含意しない。
#guard range_projection% (rejected [("within", withinDef true)])
-- checkedLength の契約 r = L(values 欄) を、List の行の長さの観測で書いた篩へ渡す。
#guard range_projection% (accepted [("counted", countedDef)])

/-! ## 逆変の位置（引数の篩に射影を置く） -/

#guard range_projection% (accepted [("f", lowerDef), ("g", lowerValueDef)])
#guard range_projection% (rejected [("f", lowerDef), ("g", lowerFreeDef)])
#guard range_projection% (rejected [("f", lowerDef), ("g", lowerOtherDef)])

/-! ## 表に無い Range.get -/

-- 表の外の欄 element の観測を強いて書いた形。get の契約は欄との等号を持たないので、型付けで拒否する。
#guard range_projection% (rejected [("e", elementDef false)])
-- 結果の篩の無い対照は受理する（拒否が欄の観測の義務によることを確かめる）。
#guard range_projection% (accepted [("e", elementDef true)])

#range_projection_result "minimum E strict" (entry [("v", rowEqDef minimumRow true)])
#range_projection_result "minimum B strict" (entry [("v", rowBoundDef minimumRow true)])
#range_projection_result "lengthValues B strict" (entry [("v", rowBoundDef lengthValuesRow true)])
#range_projection_result "indexValues E strict" (entry [("v", rowEqDef indexValuesRow true)])
#range_projection_result "within beyond" (entry [("within", withinDef true)])
#range_projection_result "lower free" (entry [("f", lowerDef), ("g", lowerFreeDef)])
#range_projection_result "lower other" (entry [("f", lowerDef), ("g", lowerOtherDef)])
#range_projection_result "element" (entry [("e", elementDef false)])



#print axioms rows_refs
#print axioms rows_composed
#print axioms projectionTermOf_rows
#print axioms agreement
#print axioms certifiedInput

end
end Benitoite.Release.Refinement.Surface.RangeProjectionEntryExamples
