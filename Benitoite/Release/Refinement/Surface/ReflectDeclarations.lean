import Benitoite.Release.Refinement.Surface.ReflectCalls
import Benitoite.Release.Refinement.Surface.CheckInput
import Benitoite.Release.Refinement.StandardStatic

/-!
# `@reflect` の宣言の検査

`@reflect` の宣言の検査の成功の条件 `Program.reflectDeclsOk` を、定義の表に入れる条件（`Program.reflectAdmitted`）と
別に書く。表から除かれた宣言を黙って通常の関数として型付けないため、実入口 `checkProgramAccepted` は、この条件が
偽なら断る。判定が辿る有限の名前の列（潜在効果の原子、data の名前、関数の名前）は実入口の `Check.Input` から作る。

measure は、`decreases e` を書いた関数ではその式（整数の論理の項に写せること）、書かない再帰の関数では処理系が既定の
規則で選んだ引数（`DefaultMeasureChoice`。停止の証明書と同じく処理系から受け取る）である。Lean は選んだ引数の番号の
範囲と型の種類を確かめ、measure の項を自分で作る。非負と減少は、停止の義務と停止の証明書の検査で確かめる。Lean は
選択の順（最初に示せた候補か）までは再現しない。
-/

namespace Benitoite.Release.Refinement

/-- 実入口の入力から作る有限の名前の列。原子は `formation.atoms`、data の名前は `dataNames` である。 -/
def ReflectUniverse.ofInput (q : Surface.Check.Input) : ReflectUniverse :=
  { atoms := q.formation.atoms, dataNames := q.dataNames }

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

/-- 呼出しの引数を、仮引数の順の列に並べる（`positions` は書いた順の引数の仮引数の位置）。全ての位置が埋まらなければ
`none`。 -/
def reflectArgsInOrder (n : Nat) (positions : List Nat) (args : List Term) : Option (List Term) :=
  (List.range n).mapM fun j => (positions.idxOf? j).bind (args[·]?)

/-- 表層の式の列を列にする。 -/
def Exprs.reflectList : Exprs → List Expr
  | .nil => []
  | .cons e es => e :: es.reflectList

/-- `decreases e` の式を整数の論理の項へ写す。局所の変数は引数（`params` は引数の型を左から並べた列。番号 `i` は
`n-1-i` 番目の引数）、整数のリテラル、加減・符号の反転・整数の定数倍、定数の参照、長さ・大きさの measure の組込み、
結果が整数の `@reflect` の関数の呼出し（`sigOf` が署名を返す関数。引数は観測の値）を写す。整数でない式や写せない
形は `none`（既定の measure に置き換えない）。`fuel` は式の深さの上限である。 -/
def Expr.reflectIntegerTerm? (params : List Ty) (sigOf : FunName → Option SymbolSig) : Nat → Expr → Option Term
  | 0, _ => none
  | fuel + 1, e =>
    let go := Expr.reflectIntegerTerm? params sigOf fuel
    let arg (e : Expr) : Option Term := (go e).orElse fun _ => e.valueOf?.bind Val.toTerm?
    match e with
    | .local i => match params.reverse[i]? with
      | some a => if a.reflectInteger then some (.var i) else none
      | none => none
    | .literal (.integer v) => (Expr.literal (.integer v)).valueOf?.bind Val.toTerm?
    | .negInt m => (Expr.negInt m).valueOf?.bind Val.toTerm?
    | .paren e => go e
    | .constE _ body => go body
    | .neg t e => if t.reflectInteger then (go e).map .neg else none
    | .binary .add t l r => if t.reflectInteger then return .add (← go l) (← go r) else none
    | .binary .sub t l r => if t.reflectInteger then return .add (← go l) (.neg (← go r)) else none
    | .binary .mul t l r =>
      if !t.reflectInteger then none
      else match go l, go r with
        | some (.integer k), some b => some (.scale k b)
        | some a, some (.integer k) => some (.scale k a)
        | _, _ => none
    | .call (.primName b _ _ _) _ _ (.cons x .nil) => match reflectMeasurePrim b with
      | some m => (arg x).map (.measure m)
      | none => none
    | .call (.funName f _ _ _) _ positions args => match sigOf f with
      | some sig => match sig.result with
        | .fixed .integer => do
          let ts ← args.reflectList.mapM arg
          let ordered ← reflectArgsInOrder sig.arguments.length positions ts
          return .app (.defined f) sig (ordered.map some)
        | _ => none
      | none => none
    | _ => none

/-- `@reflect` の関数の記号の署名（引数と結果の sort の位置）。結果が data の関数は `resultData` を要するので、まだ
作らない（`decreases` が呼べるのは結果が整数の関数である）。 -/
def Program.reflectSymbolSig (p : Program) (f : FunName) : Option SymbolSig :=
  match p.defs f with
  | some d => if p.isReflectFun f then
      some { arguments := d.params.map Ty.reflectSlot, result := d.ret.reflectSlot, resultData := none }
    else none
  | none => none

/-- `decreases e` の式が整数の論理の項に写せるか。 -/
def Program.reflectDecreasesTerm? (p : Program) (d : Def) (e : Expr) : Option Term :=
  e.reflectIntegerTerm? d.params p.reflectSymbolSig (e.reflectUses.funs.length + 64)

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
    (StandardStatic.coreFunctions.lookup "UnsignedInteger8.toInteger").isSome = true ∧
      StandardModel.Body.b068.original = StandardAliasBodies.API.UnsignedInteger8_toInteger.definition ∧
      StandardAliasBodies.API.UnsignedInteger8_toInteger.name = "UnsignedInteger8.toInteger" :=
  ⟨by decide, rfl, rfl⟩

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

/-- 実入口の宣言の検査。幅を広げる変換の標準の包みの名前は、まだ交換から受け取らないので渡さない（その呼出しは
断片の外として断る）。 -/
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
