import Benitoite.Release.Refinement.Surface.ReflectCalls
import Benitoite.Release.Refinement.Surface.CheckInput
import Benitoite.Release.Refinement.StandardStatic

/-!
# `@reflect` の宣言の検査

`@reflect` の宣言の検査の成功の条件 `Program.reflectDeclsOk` を、定義の表に入れる条件（`Program.reflectAdmitted`）と
別に書く。表から除かれた宣言を黙って通常の関数として型付けないため、実入口 `checkProgramAccepted` は、この条件が
偽なら断る。判定が辿る有限の名前の列（潜在効果の原子、data の名前、関数の名前）は実入口の `Check.Input` から作る。

measure は、`decreases e` を書いた関数ではその式（引数の文脈で sort が整数の論理の項に写せること。`Expr.reflectTerm?`）、書かない再帰の関数では処理系が既定の
規則で選んだ引数（`DefaultMeasureChoice`。停止の証明書と同じく処理系から受け取る）である。Lean は選んだ引数の番号の
範囲と型の種類を確かめ、measure の項を自分で作る。非負と減少は、停止の義務と停止の証明書の検査で確かめる。Lean は
選択の順（最初に示せた候補か）までは再現しない。
-/

namespace Benitoite.Release.Refinement

/-- 実入口の入力から作る有限の名前の列。原子は `formation.atoms`、data の名前は `dataNames`、data ごとの構成子の列は
型付けが使う一覧 `formation.ctors` である。 -/
def ReflectUniverse.ofInput (q : Surface.Check.Input) : ReflectUniverse :=
  { atoms := q.formation.atoms, dataNames := q.dataNames, ctors := q.formation.ctors }

/-- 署名の sort の位置を、呼出しの型引数で具体化する。型変数の番号が型引数の範囲の外なら `none`。 -/
def SortSlot.reflectInst (ts : List Ty) : SortSlot → Option SortSlot
  | .tvar i => ts[i]?.map Ty.reflectSlot
  | s => some s

/-- 定数の項の sort。 -/
def Term.reflectConstSort? : Term → Option «Sort»
  | .integer _ => some .integer
  | .character _ => some .character
  | .float64 _ => some .float64
  | .float32 _ => some .float32
  | .decimal _ _ => some .decimal
  | .boolean _ => some .boolean
  | .unitValue => some .unit
  | .string _ => some .string
  | _ => none

namespace Surface

/-- 選んだ引数の番号が範囲にあり、型の種類（`Ty.reflectSlot`）が選択の種類と合うか。 -/
def DefaultMeasureChoice.fits (d : FunDecl) : DefaultMeasureChoice → Bool
  | .integerArg i => match d.params[i]? with
    | some a => a.reflectInteger
    | none => false
  | .listArg i => match d.params[i]? with
    | some a => match a.reflectSlot with
      | .fixed .list => true
      | _ => false
    | none => false
  | .dataArg i => match d.params[i]? with
    | some a => match a.reflectSlot with
      | .fixed .data => true
      | _ => false
    | none => false

/-- 選択から measure を作る。整数の引数は引数の変数（`n` 個の引数の `i` 番目は番号 `n-1-i`）で書く。 -/
def DefaultMeasureChoice.toMeasure (n : Nat) : DefaultMeasureChoice → MeasureKind
  | .integerArg i => .metric (.var (n - 1 - i))
  | .listArg i => .listLength i
  | .dataArg i => .dataSize i

/-- 整数の値の組込みの measure。 -/
def reflectMeasurePrim : PrimName → Option Measure
  | "List.length" => some .listLength
  | "Bytes.length" => some .bytesLength
  | "Map.size" => some .mapSize
  | "Set.size" => some .setSize
  | "String.byteLength" => some .stringBytes
  | "String.characterCount" => some .stringCharacters
  | "Character.toInteger" => some .characterCode
  | _ => none

/-- 呼出しの引数を、仮引数の順の列に並べる（`positions` は書いた順の引数の仮引数の位置）。位置の数と引数の数がどちらも
`n` で、全ての仮引数の位置が埋まるときだけ並べる（重複した位置、範囲の外の位置、余りの引数があれば `none`）。 -/
def reflectArgsInOrder {α : Type} (n : Nat) (positions : List Nat) (args : List α) : Option (List α) :=
  if positions.length == n && args.length == n then
    (List.range n).mapM fun j => (positions.idxOf? j).bind (args[·]?)
  else none

/-- 表層の式の列を列にする。 -/
def Exprs.reflectList : Exprs → List Expr
  | .nil => []
  | .cons e es => e :: es.reflectList

/-- 式から論理の項への写しが読む宣言。`params` は引数の型を左から並べた列（局所の番号 `i` は `params.reverse[i]?`、
すなわち `n-1-i` 番目の引数）、`sigOf` は `@reflect` の関数の記号の署名、`conArgs` は構成子の欄の型である。 -/
structure ReflectTermEnv where
  params : List Ty
  sigOf : FunName → Option SymbolSig
  conArgs : ConName → Option (List Ty) := fun _ => none

private def reflectIntSlot : SortSlot := .fixed .integer

/-- 定数の項と、その sort。 -/
private def reflectConstTerm (t : Term) : Option (Term × SortSlot) :=
  t.reflectConstSort?.map fun s => (t, .fixed s)

mutual
  /-- 式を論理の項へ写し、項の sort を一緒に返す（呼ぶ側が求める sort と照らす）。式の構造の再帰で、燃料を使わない。
  - 局所の変数: 番号が引数の範囲にあり、sort はその引数の型の `reflectSlot`（観測の無い型は断る）。
  - 定数: 整数の定数（全ての幅のリテラル、負のリテラル、括弧・符号の反転で包んだ定数、定数の参照。
    `Expr.reflectIntegerConstant?`）と、そのほかのスカラーのリテラル。
  - 整数の加減・符号の反転・定数倍: 演算子の型と子の sort が整数であること。
  - 長さ・大きさの measure の組込み: 引数がちょうど一つ（位置 `0`）で、その sort が組込みの求める sort であること。
  - `@reflect` の関数の呼出し: 引数を仮引数の順に並べ（`reflectArgsInOrder`）、各引数の sort が、型引数で具体化した
    署名の sort と等しいこと。結果の sort は具体化した署名の結果。
  - 構成子の構成（引数の無い構成子と、欄を書いた順の構成）: 欄の数と sort が、型引数で具体化した欄の型と合うこと。
  それ以外の形は `none`。 -/
  def Expr.reflectTerm? (E : ReflectTermEnv) : Expr → Option (Term × SortSlot)
    | .local i => match E.params.reverse[i]? with
      | some a => if a.reflectSlot == .unobserved then none else some (.var i, a.reflectSlot)
      | none => none
    | .literal l => match (Expr.literal l).reflectIntegerConstant? with
      | some k => some (.integer k, reflectIntSlot)
      | none => ((Expr.literal l).valueOf?.bind Val.toTerm?).bind reflectConstTerm
    | .negInt m => (Expr.negInt m).reflectIntegerConstant?.map fun k => (.integer k, reflectIntSlot)
    | .negInteger8 n => (Expr.negInteger8 n).reflectIntegerConstant?.map fun k => (.integer k, reflectIntSlot)
    | .negInteger16 n => (Expr.negInteger16 n).reflectIntegerConstant?.map fun k => (.integer k, reflectIntSlot)
    | .negInteger32 n => (Expr.negInteger32 n).reflectIntegerConstant?.map fun k => (.integer k, reflectIntSlot)
    | .negFloat x => ((Expr.negFloat x).valueOf?.bind Val.toTerm?).bind reflectConstTerm
    | .negFloat32 x => ((Expr.negFloat32 x).valueOf?.bind Val.toTerm?).bind reflectConstTerm
    | .negDecimal n k => ((Expr.negDecimal n k).valueOf?.bind Val.toTerm?).bind reflectConstTerm
    | .unit => some (.unitValue, .fixed .unit)
    | .paren e => e.reflectTerm? E
    | .constE _ body => body.reflectTerm? E
    | .neg t e =>
      if !t.reflectInteger then none
      else match e.reflectIntegerConstant? with
        | some k => some (.integer (-k), reflectIntSlot)
        | none => (e.reflectTerm? E).bind fun (a, sa) =>
            if sa == reflectIntSlot then some (.neg a, reflectIntSlot) else none
    | .binary .add t l r =>
      if !t.reflectInteger then none
      else (l.reflectTerm? E).bind fun (a, sa) => (r.reflectTerm? E).bind fun (b, sb) =>
        if sa == reflectIntSlot && sb == reflectIntSlot then some (.add a b, reflectIntSlot) else none
    | .binary .sub t l r =>
      if !t.reflectInteger then none
      else (l.reflectTerm? E).bind fun (a, sa) => (r.reflectTerm? E).bind fun (b, sb) =>
        if sa == reflectIntSlot && sb == reflectIntSlot then some (.add a (.neg b), reflectIntSlot) else none
    | .binary .mul t l r =>
      if !t.reflectInteger then none
      else match l.reflectIntegerConstant?, r.reflectIntegerConstant? with
        | some k, _ => (r.reflectTerm? E).bind fun (b, sb) =>
            if sb == reflectIntSlot then some (.scale k b, reflectIntSlot) else none
        | none, some k => (l.reflectTerm? E).bind fun (a, sa) =>
            if sa == reflectIntSlot then some (.scale k a, reflectIntSlot) else none
        | none, none => none
    | .call (.primName b _ _ _) _ positions (.cons x .nil) => match reflectMeasurePrim b with
      | some m =>
        if positions == [0] then
          (x.reflectTerm? E).bind fun (a, sa) =>
            if sa == .fixed m.input then some (.measure m a, reflectIntSlot) else none
        else none
      | none => none
    | .call (.funName f ts _ _) _ positions args => match E.sigOf f with
      | some sig => (args.reflectTerms? E).bind fun xs => do
          let ordered ← reflectArgsInOrder sig.arguments.length positions xs
          let want ← sig.arguments.mapM (SortSlot.reflectInst ts)
          let res ← sig.result.reflectInst ts
          if ordered.map Prod.snd == want then some (.app (.defined f) sig (ordered.map fun x => some x.1), res)
          else none
      | none => none
    | .nullCon c _ => match E.conArgs c with
      | some [] => some (.dataValue c [], .fixed .data)
      | _ => none
    | .conCall c ts args => match E.conArgs c with
      | some fields => (args.reflectTerms? E).bind fun xs => do
          let want ← fields.mapM fun a => a.reflectSlot.reflectInst ts
          if xs.map Prod.snd == want then some (.dataValue c (xs.map fun x => some x.1), .fixed .data) else none
      | none => none
    | _ => none
  def Exprs.reflectTerms? (E : ReflectTermEnv) : Exprs → Option (List (Term × SortSlot))
    | .nil => some []
    | .cons e es => (e.reflectTerm? E).bind fun x => (es.reflectTerms? E).map (x :: ·)
end

/-- `decreases` の式から呼ぶ、`@reflect` の関数の記号の署名（引数と結果の sort の位置。型変数の位置は `tvar i`）。
data の結果の情報（`resultData`）は使わない。 -/
def Program.reflectSymbolSig (p : Program) (f : FunName) : Option SymbolSig :=
  match p.defs f with
  | some d => if p.isReflectFun f then
      some { arguments := d.params.map Ty.reflectSlot, result := d.ret.reflectSlot, resultData := none }
    else none
  | none => none

/-- 定義 `d` の引数の文脈で、式を論理の項へ写す環境。 -/
def Program.reflectTermEnv (p : Program) (d : Def) : ReflectTermEnv where
  params := d.params
  sigOf := p.reflectSymbolSig
  conArgs c := (p.cons c).map fun _ => p.conFieldTys c

/-- `decreases e` の式の measure の項。式を論理の項へ写し、その sort が整数のときだけ受ける（リストの引数を書いた
`decreases xs` は断り、`List.length` などの組込みに渡した形だけを受ける。既定の measure に置き換えない）。 -/
def Program.reflectDecreasesTerm? (p : Program) (d : Def) (e : Expr) : Option Term :=
  match e.reflectTerm? (p.reflectTermEnv d) with
  | some (t, .fixed .integer) => some t
  | _ => none

/-- 本体が同じ成分の関数を呼ぶか（停止の義務がある関数か）。 -/
def Program.reflectRecursive (p : Program) (U : ReflectUniverse) (f : FunName) (d : Def) : Bool :=
  d.body.reflectUses.funs.any fun g => p.isReflectFun g && p.reflectSameComponent U f g

/-- 関数の measure。`decreases e` を書いた関数はその式の項（写せなければ `none`）。書かない関数のうち、再帰しない
関数は `.metric (.integer 0)`（停止の義務の列は空）、再帰する関数は処理系の選択 `choice f`（無いか、引数に合わなければ
`none`）。`decreases` を書いた関数では、選択があっても使わない。 -/
def Program.reflectMeasure (p : Program) (U : ReflectUniverse) (choice : FunName → Option DefaultMeasureChoice)
    (f : FunName) (d : Def) : Option MeasureKind :=
  match d.reflect with
  | some { decreases := some e } => (p.reflectDecreasesTerm? d e).map .metric
  | _ =>
    if p.reflectRecursive U f d then
      match choice f with
      | some c => if c.fits d.toFunDecl then some (c.toMeasure d.params.length) else none
      | none => none
    else some (.metric (.integer 0))

/-- 定義の表に入れる条件。`@reflect` の関数で、断片の判定に通り、呼出しの辺を集める data の宣言の名前が全て名前の列に
あり、`decreases` の式が同じ成分の関数を呼ばず、measure がある。 -/
def Program.reflectAdmitted (p : Program) (U : ReflectUniverse) (R : ReflectEnv)
    (choice : FunName → Option DefaultMeasureChoice) (f : FunName) : Bool :=
  match p.defs f with
  | some d =>
      p.isReflectFun f && d.reflectOk U R && p.reflectCallsComplete U d && p.reflectDecreasesOk U f d &&
        (p.reflectMeasure U choice f d).isSome
  | none => false

/-- 本体が幅を広げる変換である標準の関数の束縛の名前。処理系は `UnsignedInteger8.toInteger(x)` を標準の関数の束縛
（`fn:n`）の呼出しとして出し、交換はそれを本体の鍵（正規名）の呼出しに写す。この名前の本体は核の本体の表
（`StandardStatic.coreFunctions`）が持ち、その本体は `Byte.toInteger.refined` の組込みを呼ぶだけである
（`reflectWideningNames_core`）。プログラムが同じ名前の定義を持つときは、幅を広げる変換として扱わない。 -/
def reflectWideningNames : List FunName :=
  [StandardAliasBodies.API.UnsignedInteger8_toInteger.name]

theorem reflectWideningNames_core :
    StandardStatic.coreFunctions.lookup "UnsignedInteger8.toInteger" = some (.core .b068) ∧
      StandardModel.Body.b068.original = StandardAliasBodies.API.UnsignedInteger8_toInteger.definition ∧
      StandardAliasBodies.API.UnsignedInteger8_toInteger.name = "UnsignedInteger8.toInteger" :=
  ⟨by rfl, rfl, rfl⟩

/-- 断片の判定の環境: プログラムから読み、幅を広げる変換の名前のうちプログラムが定義しない名前を加える。 -/
def ReflectEnv.ofProgramWithWidening (p : Program) : ReflectEnv :=
  .ofProgram p (reflectWideningNames.filter fun f => (p.defs f).isNone)

/-- `@reflect` の宣言の検査の成功の条件。`defNames` は通常の定義の名前の全体（実入口では `Check.Input.defs`）。
- `reflectNames` に重複が無い。
- `reflectNames` の全ての関数が存在して `reflect` を持ち、定義の表に入れる条件に通る。
- `reflect` を持つ全ての定義が `reflectNames` にある。

節が本体から得た節と一致することと、停止の義務の列が本体の全ての同じ成分の呼出しを覆うことは、表を本体から
作るので構成で成り立つ（交換から表を受け取る形にするときに、ここで照らす）。 -/
def Program.reflectDeclsOk (p : Program) (U : ReflectUniverse) (R : ReflectEnv)
    (choice : FunName → Option DefaultMeasureChoice) (defNames : List FunName) : Bool :=
  p.reflectNames.eraseDups.length == p.reflectNames.length &&
    p.reflectNames.all (p.reflectAdmitted U R choice) &&
    defNames.all fun f => match p.defs f with
      | some d => !d.reflect.isSome || p.reflectNames.contains f
      | none => true

/-- 実入口の宣言の検査。有限の名前の列と既定の measure の選択を入力から取り、幅を広げる変換の名前を標準の宣言から
作る（`ReflectEnv.ofProgramWithWidening`）。 -/
def Program.reflectDeclsOkFor (q : Check.Input) (p : Program) : Bool :=
  p.reflectDeclsOk (.ofInput q) (.ofProgramWithWidening p) q.reflectMeasures q.defs

/-- `reflectNames` の関数が表に入れる条件に通らなければ、宣言の検査は失敗する。 -/
theorem Program.reflectDeclsOk_of_not_admitted {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {defNames : List FunName} {f : FunName}
    (hf : f ∈ p.reflectNames) (ha : p.reflectAdmitted U R choice f = false) :
    p.reflectDeclsOk U R choice defNames = false := by
  have hall : p.reflectNames.all (p.reflectAdmitted U R choice) = false := by
    cases h : p.reflectNames.all (p.reflectAdmitted U R choice) with
    | false => rfl
    | true => rw [List.all_eq_true.mp h f hf] at ha; cases ha
  simp only [Program.reflectDeclsOk, hall, Bool.and_false, Bool.false_and]

namespace ReflectDeclarationsExamples

private def int : Ty := .base .integer
private def lit (n : Nat) (h : n ≤ 9223372036854775807 := by decide) : Expr := .literal (.integer ⟨n, h⟩)
private def noEff : Eff := .mk (fun _ => false) []
private def nonNegative : Pred := .le (.integer 0) (.var 0)
private def one (e : Expr) : Exprs := .cons e .nil
private def call (f : FunName) (label : String) (e : Expr) : Expr :=
  .call (.funName f [] []) [some label] [0] (one e)
private def decl (name : String) (param ret : Ty) (body : Block) (reflect : Option ReflectDecl := some {}) : Def :=
  { tparams := [], neffs := 0, names := [name], params := [param], ret := ret, eff := noEff, reflect := reflect,
    body := body }

/-- `@reflect function spin(n: Integer) -> Integer` の `return spin(n: n)`。非負と分かる引数が無く、measure が無い。 -/
private def spin : Def := decl "n" int int (.last (.returnE int (call "spin" "n" (.local 0))))

/-- `sumTo(n: Integer{v | 0 <= v})`。 -/
private def sumTo : Def := decl "n" (.refined int nonNegative) int
  (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
    (.last (.binary .add int (.local 0) (call "sumTo" "n" (.binary .sub int (.local 0) (lit 1))))))))

/-- `three() -> Integer`（`@reflect`、再帰しない）。 -/
private def three : Def :=
  { tparams := [], neffs := 0, names := [], params := [], ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (lit 3)) }

/-- `plain(n: Integer) -> Integer`（`@reflect` でない）。 -/
private def plain : Def := decl "n" int int (.last (.returnE int (.local 0))) none

private def program (names : List FunName) : Program where
  defs := fun f =>
    if f = "spin" then some spin else if f = "sumTo" then some sumTo
    else if f = "three" then some three else if f = "plain" then some plain else none
  cons := fun _ => none
  reflectNames := names

/-- 処理系の既定の選択（`sumTo` は引数 `n`）。 -/
private def choice : FunName → Option DefaultMeasureChoice := fun f => if f = "sumTo" then some (.integerArg 0) else none

private def ok (names : List FunName) (defs : List FunName := ["sumTo", "three", "plain"]) : Bool :=
  (program names).reflectDeclsOk {} (.ofProgram (program names)) choice defs

-- 正の例: 再帰の `sumTo`（処理系の選択 `n`）と再帰しない `three`。
#guard ok ["sumTo", "three"]
-- `spin` は `decreases` も処理系の選択も無いので断る。
#guard !ok ["sumTo", "three", "spin"] ["sumTo", "three", "spin"]
-- `reflectNames` の重複を断る。
#guard !ok ["sumTo", "sumTo", "three"]
-- `reflect` を持つが `reflectNames` に無い関数を断る。
#guard !ok ["sumTo"]
-- `reflect` を持たない関数を `reflectNames` に書けば断る。
#guard !ok ["sumTo", "three", "plain"]
-- 宣言の無い名前を `reflectNames` に書けば断る。
#guard !ok ["sumTo", "three", "missing"]
-- `@reflect` の無いプログラム（今の交換の入力の全て）は通る。
#guard (program []).reflectDeclsOk {} (.ofProgram (program [])) (fun _ => none) ["plain"]
#guard ({ defs := fun _ => none, cons := fun _ => none } : Program).reflectDeclsOk {} {
  reflect := fun _ => false, accessor := fun _ => false } (fun _ => none) []

-- measure: `sumTo` は処理系の選択の引数 `n`（番号 0）の整数の measure、`three` は再帰しないので `0`、`spin` は無い。
#guard match (program ["sumTo"]).reflectMeasure {} choice "sumTo" sumTo with
  | some (.metric (.var 0)) => true | _ => false
#guard match (program ["three"]).reflectMeasure {} choice "three" three with
  | some (.metric (.integer 0)) => true | _ => false
#guard ((program ["spin"]).reflectMeasure {} choice "spin" spin).isNone

/-! ### 処理系の既定の選択 -/

/-- `down(x: Integer{v | 0 <= v}, n: Integer{v | 0 <= v})` の `return if n <= 0 then 0 else down(x: x, n: n - 1) end if`。
二つ目の引数だけが減る。 -/
private def down : Def :=
  { tparams := [], neffs := 0, names := ["x", "n"], params := [.refined int nonNegative, .refined int nonNegative],
    ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "down" [] []) [some "x", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil)))))) }

/-- `repeat(xs: List[Integer], n: Integer{v | 0 <= v})`。リストは変わらず、整数が減る。 -/
private def repeatDef : Def :=
  { tparams := [], neffs := 0, names := ["xs", "n"], params := [.list int, .refined int nonNegative],
    ret := int, eff := noEff, reflect := some {},
    body := .last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (.call (.funName "repeat" [] []) [some "xs", some "n"] [0, 1]
        (.cons (.local 1) (.cons (.binary .sub int (.local 0) (lit 1)) .nil)))))) }

/-- `down1(n: Integer{v | 1 <= v + 1})`（構文では非負と読めない篩）。 -/
private def down1 : Def :=
  decl "n" (.refined int (.le (.integer 1) (.add (.var 0) (.integer 1)))) int
    (.last (.returnE int (.ite (.binary .le int (.local 0) (lit 0)) (.last (lit 0))
      (.last (call "down1" "n" (.binary .sub int (.local 0) (lit 1)))))))

private def chosen : Program where
  defs := fun f => if f = "down" then some down else if f = "repeat" then some repeatDef
    else if f = "down1" then some down1 else none
  cons := fun _ => none
  reflectNames := ["down", "repeat", "down1"]

private def pick (c : Option DefaultMeasureChoice) : FunName → Option DefaultMeasureChoice := fun _ => c

-- 選んだ引数の measure が表に入る: `down` と `repeat` の二つ目の引数 `n`（番号 0）。
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 1))) "down" down with
  | some (.metric (.var 0)) => true | _ => false
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 1))) "repeat" repeatDef with
  | some (.metric (.var 0)) => true | _ => false
-- リストの引数の選択は構造の measure になる。
#guard match chosen.reflectMeasure {} (pick (some (.listArg 0))) "repeat" repeatDef with
  | some (.listLength 0) => true | _ => false
-- 範囲の外と種類の違いは断る。
#guard (chosen.reflectMeasure {} (pick (some (.integerArg 2))) "down" down).isNone
#guard (chosen.reflectMeasure {} (pick (some (.listArg 1))) "repeat" repeatDef).isNone
#guard (chosen.reflectMeasure {} (pick (some (.dataArg 0))) "down" down).isNone
-- 構文では非負と読めない篩の引数も、処理系の選択があれば宣言の検査に通る（非負は停止の義務で確かめる）。
#guard chosen.reflectAdmitted {} (.ofProgram chosen) (pick (some (.integerArg 0))) "down1"
#guard !chosen.reflectAdmitted {} (.ofProgram chosen) (pick none) "down1"

/-! ### `decreases` の式 -/

private def withDecreases (e : Expr) : Def := { down1 with reflect := some { decreases := some e } }

-- 整数の項に写せる式は受け、写せない式（`()`）は断る。処理系の選択があっても `decreases` の式を使う。
#guard match chosen.reflectMeasure {} (pick (some (.integerArg 0))) "down1" (withDecreases (.local 0)) with
  | some (.metric (.var 0)) => true | _ => false
#guard (chosen.reflectMeasure {} (pick (some (.integerArg 0))) "down1" (withDecreases .unit)).isNone
#guard match chosen.reflectMeasure {} (pick none) "down1"
    (withDecreases (.binary .add int (.local 0) (lit 1))) with
  | some (.metric (.add (.var 0) (.integer 1))) => true | _ => false
-- リストの長さの measure の組込み。
private def lengthDecreases : Def :=
  { repeatDef with
    reflect := some { decreases := some (.call (.primName "List.length" [int] [] []) [some "list"] [0] (one (.local 1))) } }
#guard match chosen.reflectMeasure {} (pick none) "repeat" lengthDecreases with
  | some (.metric (.measure .listLength (.var 1))) => true | _ => false

/-! ### 式から論理の項への写し -/

-- 仮引数の順に並べる: 位置の数と引数の数が仮引数の数と等しく、全ての位置が埋まるときだけ。
#guard (reflectArgsInOrder 1 [0, 0] [10, 20]).isNone
#guard (reflectArgsInOrder 1 [0, 8] [10, 20]).isNone
#guard (reflectArgsInOrder 0 [0] [10]).isNone
#guard reflectArgsInOrder 3 [2, 0, 1] [10, 20, 30] = some [20, 30, 10]
#guard (reflectArgsInOrder 2 [0, 0] [10, 20]).isNone
#guard reflectArgsInOrder 0 [] ([] : List Nat) = some []

private def listLengthOf (e : Expr) : Expr := .call (.primName "List.length" [int] [] []) [some "list"] [0] (one e)
private def parens : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .paren (parens k e)

-- 整数の引数への `List.length`、範囲の外の局所の変数、整数を受ける関数への真偽値の引数は、項にしない。
#guard (chosen.reflectDecreasesTerm? down1 (listLengthOf (.local 0))).isNone
#guard (chosen.reflectDecreasesTerm? down1 (listLengthOf (.local 99))).isNone
#guard (chosen.reflectDecreasesTerm? down1 (.local 99)).isNone
#guard (chosen.reflectDecreasesTerm? down1 (call "down1" "n" (.literal (.boolean true)))).isNone
-- 整数の引数の呼出しは項にする（`decreases` が同じ成分を呼ぶことは別の判定 `reflectDecreasesOk` が断る）。
#guard match chosen.reflectDecreasesTerm? down1 (call "down1" "n" (lit 0)) with
  | some (.app (.defined "down1") _ [some (.integer 0)]) => true | _ => false
-- 引数の位置の重複・余りのある呼出しは項にしない。
#guard (chosen.reflectDecreasesTerm? down1
  (.call (.funName "down1" [] []) [some "n", some "n"] [0, 0] (.cons (lit 0) (one (lit 1))))).isNone
#guard (chosen.reflectDecreasesTerm? down1
  (.call (.funName "down1" [] []) [some "n", none] [0, 1] (.cons (lit 0) (one (lit 1))))).isNone
-- 組込みの measure は引数がちょうど一つで位置が `0`。
#guard (chosen.reflectDecreasesTerm? repeatDef
  (.call (.primName "List.length" [int] [] []) [some "list"] [1] (one (.local 1)))).isNone
-- 式の深さに依らない: 括弧 64 重と 200 重の局所の変数。
#guard match chosen.reflectDecreasesTerm? down1 (parens 64 (.local 0)) with | some (.var 0) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (parens 200 (.local 0)) with | some (.var 0) => true | _ => false
-- 幅のあるリテラルと、符号の反転した定数の積。
#guard match chosen.reflectDecreasesTerm? down1 (.literal (.integer8 2)) with
  | some (.integer 2) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (.binary .mul int (.neg int (lit 2)) (.local 0)) with
  | some (.scale (-2) (.var 0)) => true | _ => false
#guard match chosen.reflectDecreasesTerm? down1 (.binary .mul int (.local 0) (.negInteger8 3)) with
  | some (.scale (-3) (.var 0)) => true | _ => false
#guard (chosen.reflectDecreasesTerm? down1 (.binary .mul int (.local 0) (.local 0))).isNone
-- 整数の定数の判定と値は同じ関数を読む。
#guard (Expr.literal (.integer8 2)).reflectIntegerConstant
#guard (Expr.neg int (lit 2)).reflectIntegerConstant? = some (-2)
#guard (Expr.constE int (.negInt ⟨5, by decide⟩)).reflectIntegerConstant? = some (-5)
-- リストの引数そのものは整数の項でないので断り、`List.length` に渡した形は受ける。
#guard (chosen.reflectDecreasesTerm? repeatDef (.local 1)).isNone
#guard match chosen.reflectDecreasesTerm? repeatDef (listLengthOf (.local 1)) with
  | some (.measure .listLength (.var 1)) => true | _ => false
-- 真偽値の式は整数の項でない。
#guard (chosen.reflectDecreasesTerm? down1 (.literal (.boolean true))).isNone

/-- 構成子を引数に取る `decreases f(d: D.Make(0))`（`D.Make` は整数の欄を一つ持つ）。 -/
private def dataArgF : Def := decl "d" (.data "D" []) int (.last (.returnE int (lit 0)))
private def dataArgG (e : Expr) : Def :=
  decl "n" (.refined int nonNegative) int (.last (.returnE int (lit 0))) (some { decreases := some e })
private def dataArg : Program where
  defs := fun f => if f = "f" then some dataArgF else if f = "g" then some (dataArgG (lit 0)) else none
  cons := fun c => if c = "D.Make" then some ⟨"D", 0, [int]⟩ else none
  reflectNames := ["f", "g"]

#guard match dataArg.reflectDecreasesTerm? (dataArgG (lit 0)) (call "f" "d" (.conCall "D.Make" [] (one (lit 0)))) with
  | some (.app (.defined "f") _ [some (.dataValue "D.Make" [some (.integer 0)])]) => true | _ => false
-- 欄の数か sort が合わない構成は項にしない。
#guard (dataArg.reflectDecreasesTerm? (dataArgG (lit 0)) (call "f" "d" (.nullCon "D.Make" []))).isNone
#guard (dataArg.reflectDecreasesTerm? (dataArgG (lit 0))
  (call "f" "d" (.conCall "D.Make" [] (one (.literal (.boolean true)))))).isNone

/-! ### 幅を広げる変換 -/

/-- `@reflect function widen(x: UnsignedInteger8) -> Integer` の `return UnsignedInteger8.toInteger(x)`（交換の写した後の
形: 本体の鍵の名前の呼出し）。 -/
private def widen : Def :=
  decl "x" (.base .byte) int (.last (.returnE int
    (.call (.funName "UnsignedInteger8.toInteger" [] []) [none] [0] (one (.local 0)))))

private def widenProgram (shadow : Bool) : Program where
  defs := fun f => if f = "widen" then some widen
    else if shadow && f = "UnsignedInteger8.toInteger" then some { three with reflect := none } else none
  cons := fun _ => none
  reflectNames := ["widen"]

#guard (widenProgram false).reflectDeclsOk {} (.ofProgramWithWidening (widenProgram false)) (fun _ => none) ["widen"]
-- 同じ名前の利用者の定義（`@reflect` でない）は幅を広げる変換でないので断る。
#guard !(widenProgram true).reflectDeclsOk {} (.ofProgramWithWidening (widenProgram true)) (fun _ => none)
  ["widen", "UnsignedInteger8.toInteger"]
-- 幅を広げる変換の名前を渡さない環境では断る。
#guard !(widenProgram false).reflectDeclsOk {} (.ofProgram (widenProgram false)) (fun _ => none) ["widen"]

/-- `spin` だけを `@reflect` にしたプログラム。処理系の選択が無ければ、どの名前の列の下でも表に入れる条件に通らない。 -/
def spinProgram : Program where
  defs := fun f => if f = "spin" then some spin else none
  cons := fun _ => none
  reflectNames := ["spin"]

theorem spin_not_admitted (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice)
    (hc : choice "spin" = none) :
    spinProgram.reflectAdmitted U R choice "spin" = false := by
  have hfuns : spin.body.reflectUses.funs = ["spin"] := by decide
  have hfun : spinProgram.isReflectFun "spin" = true := by decide
  have hrec : spinProgram.reflectRecursive U "spin" spin = true := by
    unfold Program.reflectRecursive
    rw [hfuns]
    simp [hfun, Program.reflectSameComponent]
  have hr : spin.reflect = some {} := rfl
  have hm : spinProgram.reflectMeasure U choice "spin" spin = none := by
    unfold Program.reflectMeasure
    rw [hr]
    simp only [hrec, hc, ↓reduceIte]
  have hd : spinProgram.defs "spin" = some spin := rfl
  unfold Program.reflectAdmitted
  rw [hd]
  simp only [hm, Option.isSome_none, Bool.and_false]

theorem spin_declarations_fail (U : ReflectUniverse) (R : ReflectEnv) (choice : FunName → Option DefaultMeasureChoice)
    (hc : choice "spin" = none) (defNames : List FunName) :
    spinProgram.reflectDeclsOk U R choice defNames = false :=
  Program.reflectDeclsOk_of_not_admitted (by simp [spinProgram]) (spin_not_admitted U R choice hc)

end ReflectDeclarationsExamples

end Surface

end Benitoite.Release.Refinement
