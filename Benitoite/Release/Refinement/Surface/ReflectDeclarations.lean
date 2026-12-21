import Benitoite.Release.Refinement.Surface.ReflectCalls
import Benitoite.Release.Refinement.Surface.CheckInput

/-!
# `@reflect` の宣言の検査

`@reflect` の宣言の検査の成功の条件 `Program.reflectDeclsOk` を、定義の表に入れる条件（`Program.reflectAdmitted`）と
別に書く。表から除かれた宣言を黙って通常の関数として型付けないため、実入口 `checkProgramAccepted` は、この条件が
偽なら断る。判定が辿る有限の名前の列（潜在効果の原子、data の名前、関数の名前）は実入口の `Check.Input` から作る。

measure は、`decreases` が無ければ既定の measure の候補を左の引数から選ぶ（`Def.reflectDefaultMeasure`）。候補が無い
再帰の関数は表に入れない。選んだ候補で減少を示せるかは、停止の証明書の検査（後の区切り）で確かめる。
-/

namespace Benitoite.Release.Refinement

/-- 実入口の入力から作る有限の名前の列。原子は `formation.atoms`、data の名前は `dataNames` である。 -/
def ReflectUniverse.ofInput (q : Surface.Check.Input) : ReflectUniverse :=
  { atoms := q.formation.atoms, dataNames := q.dataNames }

/-- 型の最上位の篩の連言の項（自己が番号 0）が、構文の上で自己が非負であることを述べるか（`k <= v`・`k < v`、`k`
は非負の整数の定数）。 -/
def Pred.reflectSelfNonNegative : Pred → Bool
  | .le (.integer k) (.var 0) => decide (0 ≤ k)
  | .lt (.integer k) (.var 0) => decide (-1 ≤ k)
  | _ => false

namespace Surface

/-- `decreases` の無い再帰の関数の既定の measure の候補。リストと data の引数（構造の再帰）を左から、次に、
同じ成分の関数を呼ばない最上位の篩の連言の項だけで構文の上で非負と分かる整数の引数を左から並べる。整数の引数の
measure は引数の変数（`n` 個の引数の `i` 番目は番号 `n-1-i`）で書く。 -/
def Program.reflectMeasureCandidates (p : Program) (U : ReflectUniverse) (f : FunName) (d : FunDecl) :
    List MeasureKind :=
  let n := d.params.length
  let indexed := (List.range n).zip d.params
  let structural := indexed.filterMap fun (i, a) => match a.reflectSlot with
    | .fixed .list => some (MeasureKind.listLength i)
    | .fixed .data => some (MeasureKind.dataSize i)
    | _ => none
  let integers := indexed.filterMap fun (i, a) =>
    if a.reflectInteger && (a.refinementPredicates.any fun q =>
        q.reflectSelfNonNegative && q.reflectCalls.all fun g => !p.reflectSameComponent U f g)
    then some (MeasureKind.metric (.var (n - 1 - i))) else none
  structural ++ integers

/-- 本体が同じ成分の関数を呼ぶか（停止の義務がある関数か）。 -/
def Program.reflectRecursive (p : Program) (U : ReflectUniverse) (f : FunName) (d : Def) : Bool :=
  d.body.reflectUses.funs.any fun g => p.isReflectFun g && p.reflectSameComponent U f g

/-- `decreases` の無い関数の既定の measure。再帰しない関数は `.metric (.integer 0)`（停止の義務の列は空）、再帰する
関数は候補の最初（候補が無ければ `none`）。 -/
def Program.reflectDefaultMeasure (p : Program) (U : ReflectUniverse) (f : FunName) (d : Def) : Option MeasureKind :=
  if p.reflectRecursive U f d then (p.reflectMeasureCandidates U f d.toFunDecl).head?
  else some (.metric (.integer 0))

/-- 定義の表に入れる条件。`@reflect` の関数で、断片の判定に通り、`decreases` の式が同じ成分の関数を呼ばず、
`decreases` が無ければ既定の measure がある。 -/
def Program.reflectAdmitted (p : Program) (U : ReflectUniverse) (R : ReflectEnv) (f : FunName) : Bool :=
  match p.defs f with
  | some d =>
      p.isReflectFun f && d.reflectOk U R && p.reflectDecreasesOk U f d &&
        match d.reflect with
        | some { decreases := some _ } => true
        | _ => (p.reflectDefaultMeasure U f d).isSome
  | none => false

/-- `@reflect` の宣言の検査の成功の条件。`defNames` は通常の定義の名前の全体（実入口では `Check.Input.defs`）。
- `reflectNames` に重複が無い。
- `reflectNames` の全ての関数が存在して `reflect` を持ち、定義の表に入れる条件に通る。
- `reflect` を持つ全ての定義が `reflectNames` にある。

節が本体から得た節と一致することと、停止の義務の列が本体の全ての同じ成分の呼出しを覆うことは、表を本体から
作るので構成で成り立つ（交換から表を受け取る形にするときに、ここで照らす）。 -/
def Program.reflectDeclsOk (p : Program) (U : ReflectUniverse) (R : ReflectEnv) (defNames : List FunName) : Bool :=
  p.reflectNames.eraseDups.length == p.reflectNames.length &&
    p.reflectNames.all (p.reflectAdmitted U R) &&
    defNames.all fun f => match p.defs f with
      | some d => !d.reflect.isSome || p.reflectNames.contains f
      | none => true

/-- 実入口の宣言の検査。幅を広げる変換の標準の包みの名前は、まだ交換から受け取らないので渡さない（その呼出しは
断片の外として断る）。 -/
def Program.reflectDeclsOkFor (q : Check.Input) (p : Program) : Bool :=
  p.reflectDeclsOk (.ofInput q) (.ofProgram p) q.defs

/-- `reflectNames` の関数が表に入れる条件に通らなければ、宣言の検査は失敗する。 -/
theorem Program.reflectDeclsOk_of_not_admitted {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {defNames : List FunName} {f : FunName} (hf : f ∈ p.reflectNames) (ha : p.reflectAdmitted U R f = false) :
    p.reflectDeclsOk U R defNames = false := by
  have hall : p.reflectNames.all (p.reflectAdmitted U R) = false := by
    cases h : p.reflectNames.all (p.reflectAdmitted U R) with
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

private def ok (names : List FunName) (defs : List FunName := ["sumTo", "three", "plain"]) : Bool :=
  (program names).reflectDeclsOk {} (.ofProgram (program names)) defs

-- 正の例: 再帰の `sumTo` と再帰しない `three`。
#guard ok ["sumTo", "three"]
-- `spin` は既定の measure の候補が無いので断る。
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
#guard (program []).reflectDeclsOk {} (.ofProgram (program [])) ["plain"]
#guard ({ defs := fun _ => none, cons := fun _ => none } : Program).reflectDeclsOk {} {
  reflect := fun _ => false, accessor := fun _ => false } []

-- measure: `sumTo` は引数 `n`（番号 0）の整数の measure、`three` は再帰しないので `0`、`spin` は無い。
#guard match (program ["sumTo"]).reflectDefaultMeasure {} "sumTo" sumTo with
  | some (.metric (.var 0)) => true | _ => false
#guard match (program ["three"]).reflectDefaultMeasure {} "three" three with
  | some (.metric (.integer 0)) => true | _ => false
#guard ((program ["spin"]).reflectDefaultMeasure {} "spin" spin).isNone

/-- `spin` だけを `@reflect` にしたプログラム。どの名前の列の下でも、表に入れる条件に通らない。 -/
def spinProgram : Program where
  defs := fun f => if f = "spin" then some spin else none
  cons := fun _ => none
  reflectNames := ["spin"]

theorem spin_not_admitted (U : ReflectUniverse) (R : ReflectEnv) :
    spinProgram.reflectAdmitted U R "spin" = false := by
  have hfuns : spin.body.reflectUses.funs = ["spin"] := by decide
  have hfun : spinProgram.isReflectFun "spin" = true := by decide
  have hrec : spinProgram.reflectRecursive U "spin" spin = true := by
    unfold Program.reflectRecursive
    rw [hfuns]
    simp [hfun, Program.reflectSameComponent]
  have hm : spinProgram.reflectDefaultMeasure U "spin" spin = none := by
    unfold Program.reflectDefaultMeasure
    simp only [hrec, ↓reduceIte]
    rfl
  have hd : spinProgram.defs "spin" = some spin := rfl
  unfold Program.reflectAdmitted
  rw [hd]
  have hr : spin.reflect = some {} := rfl
  simp only [hr, hm, Option.isSome_none, Bool.and_false]

theorem spin_declarations_fail (U : ReflectUniverse) (R : ReflectEnv) (defNames : List FunName) :
    spinProgram.reflectDeclsOk U R defNames = false :=
  Program.reflectDeclsOk_of_not_admitted (by simp [spinProgram]) (spin_not_admitted U R)

end ReflectDeclarationsExamples

end Surface

end Benitoite.Release.Refinement
