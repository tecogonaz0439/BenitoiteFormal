import Benitoite.Release.Refinement.Surface.ReflectSigSubst
import Benitoite.Release.Refinement.Surface.CheckFormationData
import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.LogicSound

/-! # 項の型の代入で保てない性質と保てる性質の例

記号の署名に型を代入したとき（`SymbolSig.substTypeAt`）、記号の適用の項のどの性質が保たれ、どの性質が保たれないかを、
反例と陽性の対照で示す。項の実引数は変えず、署名だけに代入する。代入の前は、代入から作った割当
（`SymbolModel.substTypeAt`）で読み、代入の後は元の割当で読む。結果の sort と型引数の解決はこの読み方で一致する
（`SortSlot.resolve_substTypeAt`・`SymbolSig.resolvedTypeArgs_substTypeAt`）ので、違いは引数の見方
（`symArgs` が読む `SortSlot.viewSort`）だけから生じる。

- 型変数の位置に Boolean の項を置き、型変数に Integer を代入すると、引数の観測が Integer の既定値に替わり、
  形成の検査 `termAppsFormed?` も通らなくなる。
- 値の無い位置（`none`）の型変数に String を代入すると、代入の前後とも形成の検査を通るのに、引数の観測が `none` から
  空の文字列に替わる。同じ記号の二つの適用の全てのモデルでの等しさも失われる。
- 型変数の位置の観測が代入先の sort に合う場合、値の無い位置を String 以外に代入する場合、代入先の見方が観測をそのまま
  渡す sort（Decimal・浮動小数・Bytes・範囲の対象）や観測の無い型や別の型変数の場合は、引数の観測が一致する。
- 記号の結果の data の型引数の照合 `ErasedTy.Fits` は、型変数をどの型にも合わせるので、署名の側だけに代入すると
  照合が失われる。照合は data の型引数の一段目だけを見るので、入れ子の位置の型変数は反例にならない。
-/
namespace Benitoite.Release.Refinement.Surface.TypeSubstCounterexamples

open CheckFormation

private def eInt : ErasedTy := .sort .integer
private def eStr : ErasedTy := .sort .string
private def one (a : ErasedTy) : ErasedTyList := .cons a .nil

private def sigOf (args : List SortSlot) : SymbolSig :=
  { arguments := args, result := .fixed .integer, resultData := none, typeArgs := [] }

/-- 型変数 0 を引数に取り、Integer を返す署名（型引数の列は空）。 -/
private def sigT : SymbolSig := sigOf [.tvar 0]
/-- Integer を引数に取り、Integer を返す署名。 -/
private def sigI : SymbolSig := sigOf [.fixed .integer]

/-- 代入の後の文脈の割当（型変数は全て Integer に読む）と、Boolean を受けたら 1、ほかは 0 を返す記号の意味。 -/
private def ιBool : SymbolModel :=
  { apply := fun _ _ vs => match vs with
      | [some (.boolean _)] => some (.integer 1)
      | _ => some (.integer 0),
    tvarSort := fun _ => some .integer }

/-- 空の文字列を受けたら 1、ほかは 0 を返す記号の意味。 -/
private def ιStr : SymbolModel :=
  { apply := fun _ _ vs => match vs with
      | [some (.string "")] => some (.integer 1)
      | _ => some (.integer 0),
    tvarSort := fun _ => some .string }

private def η0 : ObservationEnvModel := fun _ => none

private def f : SymbolRef := .defined "f"

/-- 代入の前の引数の観測（代入から作った割当で読む）と、代入の後の引数の観測。 -/
private def argsBefore (ι : SymbolModel) (ts : List ErasedTy) (sig : SymbolSig) (xs : List (Option Term)) :=
  symArgs (ι.substTypeAt 0 ts) η0 sig.arguments xs
private def argsAfter (ι : SymbolModel) (ts : List ErasedTy) (sig : SymbolSig) (xs : List (Option Term)) :=
  symArgs ι η0 (sig.substTypeAt 0 ts).arguments xs

/-- 代入の前の適用の解釈（代入から作った割当で読む）と、代入の後の適用の解釈。 -/
private def appBefore (ι : SymbolModel) (ts : List ErasedTy) (sig : SymbolSig) (xs : List (Option Term)) :=
  (Term.app f sig xs).interpret (ι.substTypeAt 0 ts) η0
private def appAfter (ι : SymbolModel) (ts : List ErasedTy) (sig : SymbolSig) (xs : List (Option Term)) :=
  (Term.app f (sig.substTypeAt 0 ts) xs).interpret ι η0

private def eqObs (a b : Option Observation) : Bool := Observation.structSlotEq a b
private def eqObss (a b : List (Option Observation)) : Bool := Observation.structSlotsEq a b

/-! ## 型変数の位置の Boolean の項（型変数 0 に Integer を代入する） -/

-- 引数の位置: `.tvar 0` が `.fixed .integer` になる。
#guard (sigT.substTypeAt 0 [eInt]).arguments == [.fixed .integer]
-- 見方: 代入の前は観測をそのまま渡し、代入の後は Integer へそろえる。
#guard sigT.arguments.map SortSlot.viewSort == [none]
#guard (sigT.substTypeAt 0 [eInt]).arguments.map SortSlot.viewSort == [some .integer]
-- 引数の観測: Boolean の観測が、代入の後は Integer の既定値 0 に替わる。
#guard eqObss (argsBefore ιBool [eInt] sigT [some (.boolean true)]) [some (.boolean true)]
#guard eqObss (argsAfter ιBool [eInt] sigT [some (.boolean true)]) [some (.integer 0)]
-- 形成の検査: 代入の前は通り、代入の後は引数の sort が合わず通らない（型引数の列は空のまま）。
#guard termAppsFormed? [] (.app f sigT [some (.boolean true)])
#guard !termAppsFormed? [] (.app f (sigT.substTypeAt 0 [eInt]) [some (.boolean true)])
#guard (sigT.substTypeAt 0 [eInt]).typeArgs == []
-- 適用の解釈: Boolean を受けたら 1 を返す記号の意味で、代入の前は 1、代入の後は 0。
#guard eqObs (appBefore ιBool [eInt] sigT [some (.boolean true)]) (some (.integer 1))
#guard eqObs (appAfter ιBool [eInt] sigT [some (.boolean true)]) (some (.integer 0))

/-! ## 値の無い位置の String への代入 -/

#guard (sigT.substTypeAt 0 [eStr]).arguments == [.fixed .string]
-- 引数の観測: `[none]` が、代入の後は空の文字列になる。
#guard eqObss (argsBefore ιStr [eStr] sigT [none]) [none]
#guard eqObss (argsAfter ιStr [eStr] sigT [none]) [some (.string "")]
-- 形成の検査: 代入の前後とも通る。
#guard termAppsFormed? [] (.app f sigT [none])
#guard termAppsFormed? [] (.app f (sigT.substTypeAt 0 [eStr]) [none])
-- 適用の解釈: 空の文字列を受けたら 1 を返す記号の意味で、代入の前は 0、代入の後は 1。
#guard eqObs (appBefore ιStr [eStr] sigT [none]) (some (.integer 0))
#guard eqObs (appAfter ιStr [eStr] sigT [none]) (some (.integer 1))

/-! ## 同じ記号の二つの適用の全てのモデルでの等しさ

`a` は引数が `.tvar 0`、`b` は引数が `.fixed .integer` の署名で、ともに実引数は `[none]`。代入の前は、どのモデルでも
二つの適用の値は等しい。型変数 0 に String を代入すると `a` の引数だけが空の文字列になり、等しさを失うモデルがある。 -/

private def tA : Term := .app f sigT [none]
private def tB : Term := .app f sigI [none]

-- 代入の前は、どのモデルでも二つの適用の値が等しい。
example : ∀ ι η, tA.interpret ι η = tB.interpret ι η := by
  intro ι η
  simp [tA, tB, sigT, sigI, sigOf, Term.interpret, symArgs, SortSlot.viewSort, SymbolModel.applyRef, f,
    SymbolSig.resolvedTypeArgs]

-- 代入の後は、`a` の引数だけが変わる。
#guard (sigI.substTypeAt 0 [eStr]) == sigI
#guard eqObss (symArgs ιStr η0 (sigT.substTypeAt 0 [eStr]).arguments [none]) [some (.string "")]
#guard eqObss (symArgs ιStr η0 (sigI.substTypeAt 0 [eStr]).arguments [none]) [none]
-- 二つの適用の値が等しくないモデルがある。
#guard !eqObs ((Term.app f (sigT.substTypeAt 0 [eStr]) [none]).interpret ιStr η0)
  ((Term.app f (sigI.substTypeAt 0 [eStr]) [none]).interpret ιStr η0)

/-- 二つの適用の差。代入の前は、どのモデルでも値が 0 である（`Entails.measured` の前提の形、閉じた項で全てのモデルで
同じ値）。 -/
private def tDiff (sa sb : SymbolSig) : Term := .add (.app f sa [none]) (.neg (.app f sb [none]))

example : (tDiff sigT sigI).Closed := by
  simp [tDiff, Term.Closed, termWF, Term.VarsIn, varsInSlots, varsInSlot]

example : ∀ ι : SymbolModel, (tDiff sigT sigI).interpret ι (fun _ => none) = some (.integer 0) := by
  intro ι
  simp [tDiff, sigT, sigI, sigOf, Term.interpret, symArgs, SortSlot.viewSort, SymbolModel.applyRef, f,
    SymbolSig.resolvedTypeArgs]
  generalize Observation.alignTo _ _ = o
  show Observation.integerD o + -Observation.integerD o = 0
  omega

-- 代入の後は、値が 0 でないモデルがある（全てのモデルで同じ値という前提が失われる）。
#guard !eqObs ((tDiff (sigT.substTypeAt 0 [eStr]) (sigI.substTypeAt 0 [eStr])).interpret ιStr (fun _ => none))
  (some (.integer 0))

/-! ## 生成した呼出しの、型変数の位置の実引数

呼出し元の引数の文脈で、型変数の位置に同じ型変数の局所の項を置く呼出しを生成し、Boolean の定数や Integer の局所を
置く呼出しを生成しないことを確かめる。`ReflectTermEnv.call?` は各実引数の篩を消した型が仮引数の型の具体化に等しい
ことと、`ReflectValue.Fits`（型変数の位置には項を持たない値を置かない）を確かめる。 -/

private def int : Ty := .base .integer
private def noEff : Eff := .mk (fun _ => false) []
private def lit0 : Expr := .literal (.integer ⟨0, by decide⟩)
private def exprs : List Expr → Exprs
  | [] => .nil
  | e :: es => .cons e (exprs es)
private def fdef (n : Nat) (reflect : Bool) (names : List String) (params : List Ty) (ret : Ty) : Def :=
  { tparams := List.replicate n TypeCtx.valueParam, neffs := 0, names := names, params := params, ret := ret,
    eff := noEff, reflect := if reflect then some {} else none, body := .last (.returnE int lit0) }
/-- `g<T>(x: T) -> Integer`。 -/
private def gDef : Def := fdef 1 true ["x"] [.tvar 0] int
/-- 呼ぶ側 `cA<A>(a: A, n: Integer)`。局所の番号は `n` が 0、`a` が 1。 -/
private def cA : Def := fdef 1 false ["a", "n"] [.tvar 0, int] int
private def P : Program where
  defs := fun x => if x = "g" then some gDef else if x = "cA" then some cA else none
  cons := fun _ => none
  reflectNames := ["g"]
private def mkSig (args ta : List SortSlot) : SymbolSig :=
  { arguments := args, result := .fixed .integer, resultData := none, typeArgs := ta }
private def callE (g : FunName) (ts : List Ty) (args : List Expr) : Expr :=
  .call (.funName g ts []) (args.map fun _ => none) (List.range args.length) (exprs args)
/-- 実引数のスロットの形（値の無い位置、局所の変数の番号、ほかの項）。 -/
private def slotShape : Option Term → String
  | none => "none"
  | some (.var i) => s!"var {i}"
  | some _ => "term"
/-- 呼ぶ側 `cA` の引数の文脈で生成した呼出しの項の署名と、実引数のスロットの形。 -/
private def genAt (e : Expr) : Option (SymbolSig × List String) :=
  match (e.reflectValue? (P.reflectTermEnv cA)).bind (·.1) with
  | some (.app (.defined _) sig xs) => some (sig, xs.map slotShape)
  | _ => none

-- `g<A>(a)`: 型変数の位置に局所の変数の項を置く（値の無い位置にしない）。
#guard genAt (callE "g" [.tvar 0] [.local 1]) ==
  some (mkSig [.tvar 0] [.tvar 0], ["var 1"])
-- `g<A>(true)`・`g<A>(n)`: 実引数の型が型変数でないので写さない。
#guard genAt (callE "g" [.tvar 0] [.literal (.boolean true)]) == none
#guard genAt (callE "g" [.tvar 0] [.local 0]) == none
-- `g<Integer>(n)`: 引数の位置は `.fixed .integer`、型引数の列は `[.fixed .integer]`。
#guard genAt (callE "g" [int] [.local 0]) ==
  some (mkSig [.fixed .integer] [.fixed .integer], ["var 0"])

/-! ## 陽性の対照（型変数 0 への代入と実引数の観測の組） -/

/-- 代入の前後で引数の観測が一致するか。 -/
private def same (ts : List ErasedTy) (x : Option Term) : Bool :=
  eqObss (argsBefore ιBool ts sigT [x]) (argsAfter ιBool ts sigT [x])

-- Integer: 同じ sort の観測と値の無い位置は一致し、Boolean の観測は一致しない。
#guard same [eInt] (some (.integer 7))
#guard !same [eInt] (some (.boolean true))
#guard same [eInt] none
-- String: 同じ sort の観測は一致し、値の無い位置は一致しない。
#guard same [eStr] (some (.string "x"))
#guard !same [eStr] none
-- 観測の無い型: 値の無い位置は一致する（位置は `.unobserved`）。
#guard (sigT.substTypeAt 0 [.other]).arguments == [.unobserved]
#guard same [.other] none
#guard same [.other] (some (.boolean true))
-- 別の型変数: 同じ観測は一致する。
#guard (sigT.substTypeAt 0 [.tvar 1]).arguments == [.tvar 1]
#guard same [.tvar 1] (some (.boolean true))
#guard same [.tvar 1] none
-- Decimal・浮動小数・Bytes・範囲の対象: 代入の後の見方も観測をそのまま渡すので、sort の違う観測も一致する。
#guard [ErasedTy.sort .decimal, .sort .float64, .sort .float32, .sort .bytes, .sort (.target .path),
    .sort (.target .host), .sort (.target .endpoint)].all fun e =>
  (sigT.substTypeAt 0 [e]).arguments.map SortSlot.viewSort == [none] &&
    same [e] (some (.boolean true)) && same [e] (some (.integer 7)) && same [e] none
-- 代入の後の位置の sort を割当で読むと（`resolve`）固定の sort になるが、見方（`viewSort`）は `none` のまま。
#guard ((sigT.substTypeAt 0 [.sort .decimal]).arguments.map (SortSlot.resolve ιBool)) == [some .decimal]

/-! ## 記号の結果の data の型引数の照合（`ErasedTy.Fits`） -/

private def q0 : Input := { atoms := [], ctors := fun _ => [] }
private def bool : Ty := .base .boolean
private def boxSig : SymbolSig :=
  { arguments := [], result := .fixed .data, resultData := some ("Box", one (.tvar 0)), typeArgs := [] }

-- 型変数はどの型にも合い、Integer に代入すると Boolean に合わない。
example : (ErasedTy.tvar 0).Fits bool := trivial
example : ¬ (ErasedTy.sort .integer).Fits bool := by
  simp [ErasedTy.Fits, Ty.HasSort, bool, Ty.sort?]
#guard erasedTyFits q0 (.tvar 0) bool
#guard !erasedTyFits q0 ((ErasedTy.tvar 0).substTypeAt 0 [eInt]) bool

-- `Box<tvar 0>` の `resultData` と型引数 `[Boolean]`: 署名の整形式は前後とも保たれ、照合は失われる。
#guard decide boxSig.WellFormed && decide (boxSig.substTypeAt 0 [eInt]).WellFormed
#guard (boxSig.substTypeAt 0 [eInt]).resultData == some ("Box", one eInt)
#guard erasedTyListFits q0 (one (.tvar 0)) [bool]
#guard !erasedTyListFits q0 (one eInt) [bool]
-- 適用の `HasData` の `.app` の前提（`ets.Fits ts`）は、代入の前は成り立ち、代入の後は元の型引数 `[Boolean]` で
-- 成り立たない。
example : ErasedTyList.Fits (one (.tvar 0)) [bool] := ⟨trivial, trivial⟩
example : ¬ ErasedTyList.Fits (one eInt) [bool] := by
  simp [one, eInt, ErasedTyList.Fits, ErasedTy.Fits, Ty.HasSort, bool, Ty.sort?]

-- 照合する型引数の側にも同じ代入をすると（`[Ty.tvar 0]` に Integer）、照合は保たれる。
#guard erasedTyListFits q0 (one (.tvar 0)) [.tvar 0]
#guard erasedTyListFits q0 (one eInt) [substTy q0 [int] [] (.tvar 0)]
-- 照合する型引数を選び直せば（`[Integer]`）照合は成り立つが、元の型引数 `[Boolean]` との対応は無い。
#guard erasedTyListFits q0 (one eInt) [int]

-- 入れ子の位置: `Box<List<tvar 0>>` と `[List<Boolean>]` は、代入の後も照合が保たれる（照合は data の型引数の
-- 一段目の sort だけを見る）。`Box<Box<tvar 0>>` と `[Box<Boolean>]` も同じ。
#guard erasedTyListFits q0 (one (.list (.tvar 0))) [.list bool]
#guard erasedTyListFits q0 (ErasedTyList.substTypeAt 0 [eInt] (one (.list (.tvar 0)))) [.list bool]
#guard erasedTyListFits q0 (one (.data "Box" (one (.tvar 0)))) [.data "Box" [bool]]
#guard erasedTyListFits q0 (ErasedTyList.substTypeAt 0 [eInt] (one (.data "Box" (one (.tvar 0)))))
  [.data "Box" [bool]]

-- `listAt` の署名の `resultData` が `Box<tvar 0>`: 組込みの署名の照合は代入の前後とも通り、照合の問題は残る。
#guard LogicBuiltin.listAt.sigOk (listAtSig .data (some ("Box", one (.tvar 0))))
#guard LogicBuiltin.listAt.sigOk ((listAtSig .data (some ("Box", one (.tvar 0)))).substTypeAt 0 [eInt])
#guard ((listAtSig .data (some ("Box", one (.tvar 0)))).substTypeAt 0 [eInt]).resultData == some ("Box", one eInt)
#guard !erasedTyListFits q0 (one eInt) [bool]

/-! ## `measured` の導出の結論まで失われる例

二つの適用の差 `tDiff sigT sigI`（代入の前はどのモデルでも 0）を `listAt` の添字に置き、`["", "x"]` から取り出した
文字列の UTF-8 のバイト数を比べる。代入の前は、閉じた二項がどのモデルでも空の文字列なので `Entails.measured` で
等式を導ける。項と述語の全体に型変数 0 ↦ String を代入すると（`Pred.substTypeAt`）、`ιStr` で差が 1 になり、
取り出す文字列が `"x"` になって等式が偽になる。`Entails.sound_nil` により、代入の後の述語にはどの規則でも導出が無い。 -/

private def listXY : Term := .listValue [some (.string ""), some (.string "x")]
/-- `listAt(["", "x"], d)`。 -/
private def atD (d : Term) : Term := .app (.builtin .listAt) (listAtSig .string) [some listXY, some d]
private def mA : Term := atD (tDiff sigT sigI)
private def mB : Term := .string ""
private def measuredGoal : Pred := .eq (.measure .stringBytes mA) (.measure .stringBytes mB)

private theorem tDiff_zero (ι : SymbolModel) : (tDiff sigT sigI).interpret ι (fun _ => none) = some (.integer 0) := by
  simp [tDiff, sigT, sigI, sigOf, Term.interpret, symArgs, SortSlot.viewSort, SymbolModel.applyRef, f,
    SymbolSig.resolvedTypeArgs]
  generalize Observation.alignTo _ _ = o
  show Observation.integerD o + -Observation.integerD o = 0
  omega

private theorem mA_closed : mA.Closed := by
  simp [mA, atD, listXY, tDiff, Term.Closed, termWF, Term.VarsIn, varsInSlots, varsInSlot]
private theorem mB_closed : mB.Closed := by
  simp [mB, Term.Closed, termWF, Term.VarsIn]

private theorem mA_interpret (ι : SymbolModel) : mA.interpret ι (fun _ => none) = some (.string "") := by
  simp only [mA, atD, Term.interpret, symArgs, tDiff_zero]
  rfl

-- 1・2: 二項は閉じていて、代入の前は `measured` の導出がある。
example : Entails [] .empty [] [] measuredGoal :=
  .measured mA_closed mB_closed mA_interpret (fun _ => rfl)
-- 形成の検査は、代入の前後とも二項で通る。
#guard termAppsFormed? [] mA && termAppsFormed? [] mB
#guard termAppsFormed? [] (mA.substTypeAt 0 [eStr]) && termAppsFormed? [] (mB.substTypeAt 0 [eStr])
-- 代入は内側の `f` の署名だけを替え、`listAt` の署名は変えない。
#guard (listAtSig .string).substTypeAt 0 [eStr] == listAtSig .string
-- 3: 代入の後の述語は `ιStr` で偽（取り出す文字列は `"x"`、バイト数は 1 と 0）。代入の前の述語は `ιStr` でも真。
#guard measuredGoal.interpret ιStr (fun _ => none)
#guard !((Pred.substTypeAt 0 [eStr] measuredGoal).interpret ιStr (fun _ => none))
#guard eqObs ((mA.substTypeAt 0 [eStr]).interpret ιStr (fun _ => none)) (some (.string "x"))
#guard eqObs ((Term.measure .stringBytes (mA.substTypeAt 0 [eStr])).interpret ιStr (fun _ => none)) (some (.integer 1))
-- 4: 代入の後の述語には、どの規則でも導出が無い（健全性 `Entails.sound_nil`）。
example : ¬ Entails [] .empty [] [] (Pred.substTypeAt 0 [eStr] measuredGoal) := by
  intro h
  have hv := Entails.sound_nil (ι := ιStr) h (fun _ => none) (by simp)
  revert hv
  decide

/-! ## 生成した呼出しと、文脈の sort の表に合う環境

呼ぶ側 `cA<A>(a: A, n: Integer)` の局所の文脈は、番号の順に `[Integer, A]` である。今の文脈の sort の表
（`Ctx.sortTable`、`Ty.sortSlot` で読む）は型変数の位置を `unobserved` にするので、番号 1 に Boolean の観測を置いた
環境も、型変数 0 を Integer に読む割当の下で表に合う。この環境で、生成した呼出し `g<A>(a)` に型変数 0 ↦ Integer を
代入すると、引数の観測が Boolean から Integer の既定値に替わり、`ιBool` で適用の値が 1 から 0 になる。型変数を残す
表（`Ty.reflectSlot` で読む）では、同じ環境は割当の下で表に合わない。 -/

private def ΓcA : Ctx := [some int, some (.tvar 0)]
private def ηBool : ObservationEnvModel := fun i => if i = 0 then some (.integer 0) else if i = 1 then some (.boolean true) else none
/-- 生成した呼出しの項。 -/
private def genTerm (e : Expr) : Option Term := (e.reflectValue? (P.reflectTermEnv cA)).bind (·.1)

#guard ΓcA.sortTable == [.fixed .integer, .unobserved]
#guard [int, Ty.tvar 0].map Ty.reflectSlot == [.fixed .integer, .tvar 0]
-- 代入の前の割当（型変数 0 は Integer）でも、代入の後の割当でも、今の表に合う。
example : ηBool.WellSorted (ιBool.substTypeAt 0 [eInt]) ΓcA.sortTable :=
  ObservationEnvModel.wellSorted_of_check (by decide)
example : ηBool.WellSorted ιBool ΓcA.sortTable :=
  ObservationEnvModel.wellSorted_of_check (by decide)
-- 型変数を残す表には、代入の前の割当の下で合わない（番号 1 は Integer の観測を要する）。
example : ¬ ηBool.WellSorted (ιBool.substTypeAt 0 [eInt]) [.fixed .integer, .tvar 0] := by
  intro h
  obtain ⟨o, ho, hs⟩ := h 1 (.tvar 0) .integer rfl rfl
  simp only [ηBool] at ho
  cases ho
  cases hs
-- 生成した `g<A>(a)` を、代入の前は代入から作った割当で、代入の後は元の割当で読む。
#guard ((genTerm (callE "g" [.tvar 0] [.local 1])).map fun t =>
  eqObs (t.interpret (ιBool.substTypeAt 0 [eInt]) ηBool) (some (.integer 1))) == some true
#guard ((genTerm (callE "g" [.tvar 0] [.local 1])).map fun t =>
  eqObs ((t.substTypeAt 0 [eInt]).interpret ιBool ηBool) (some (.integer 0))) == some true

/-! ## 不変の型引数の data と `.widen` を含む `HasData`

`PC` は data の分散を宣言しないので、`Box` の型引数は不変である（`Program.varianceFor` は不変の列）。署名の
`resultData` が `Box<tvar 0>` の適用は、型引数 `[Boolean]` で `HasData` を持つ。型変数 0 ↦ Integer を署名に代入すると、
`.app` の照合は型引数の sort を Integer に限り、`.widen` は不変の型引数の観測の型の正規形を保つので、`.widen` を
通す証拠を含めて `[Boolean]` の `HasData` は無い。 -/

/-- 宣言を持たない核のプログラム（data の分散の宣言も無い）。 -/
private def PC : Refinement.Program :=
  { defs := fun _ => none, cons := fun _ => none, ops := fun _ => none, effects := fun _ => none,
    classes := fun _ => none, impls := fun _ => none }

private def tBox : Term := .app f boxSig []
private def tBoxInt : Term := .app f (boxSig.substTypeAt 0 [eInt]) []

-- 代入の前は、`.app` で型引数 `[Boolean]` の `HasData` を持つ。
example (Γ : Ctx) : Term.HasData PC Γ tBox "Box" [bool] := .app rfl ⟨trivial, trivial⟩

/-- 代入の後の適用の `HasData` の型引数は、どの証拠でも Integer の sort を持つ一つの型である。 -/
private theorem tBoxInt_args {Γ : Ctx} {t : Term} {d : DataName} {ts : List Ty} (h : Term.HasData PC Γ t d ts) :
    t = tBoxInt → ∃ a, ts = [a] ∧ a.sort? = some .integer := by
  refine Term.HasData.rec
    (motive_1 := fun t _ ts _ => t = tBoxInt → ∃ a, ts = [a] ∧ a.sort? = some .integer)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ => True)
    (fun _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ heq => by cases heq)
    (fun _ _ _ _ _ _ _ _ _ heq => by cases heq)
    (@fun _ _ _ bs _ hle ih heq => ?widen)
    (fun hr hf heq => ?app)
    trivial (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) h
  case widen =>
    obtain ⟨a, rfl, ha⟩ := ih heq
    change TypeArgsLe PC _ _ [] [] [.invariant] (observationTypes [a]) (observationTypes bs) at hle
    cases bs with
    | nil => simp only [observationTypes] at hle; cases hle
    | cons b bs =>
      simp only [observationTypes] at hle
      cases hle with
      | invariant_cons hn ht =>
        cases bs with
        | cons b' bs => simp only [observationTypes] at ht; cases ht
        | nil =>
          refine ⟨b, rfl, ?_⟩
          have h1 := congrArg Ty.sortSlot hn
          rw [Ty.sortSlot_norm, Ty.sortSlot_norm] at h1
          unfold Ty.sortSlot at h1
          rw [Ty.sort?_observationType, Ty.sort?_observationType, ha] at h1
          cases hb : b.sort? with
          | none => simp [hb] at h1
          | some s => simp only [hb, SortSlot.fixed.injEq] at h1; rw [h1]
  case app =>
    cases heq
    rw [show (boxSig.substTypeAt 0 [eInt]).resultData = some ("Box", one eInt) from rfl] at hr
    cases hr
    rename_i ts
    cases ts with
    | nil => exact absurd hf (by simp [one, ErasedTyList.Fits])
    | cons a ts =>
      cases ts with
      | nil => exact ⟨a, rfl, hf.1⟩
      | cons _ _ => exact absurd hf (by simp [one, ErasedTyList.Fits])

-- 代入の後は、`.widen` を通す証拠を含めて、型引数 `[Boolean]` の `HasData` が無い。
example (Γ : Ctx) : ¬ Term.HasData PC Γ tBoxInt "Box" [bool] := by
  intro h
  obtain ⟨a, ha, hs⟩ := tBoxInt_args h rfl
  cases ha
  simp [bool, Ty.sort?] at hs
-- 型引数 `[Integer]` を選び直せば `HasData` はある（元の型引数との対応は無い）。
example (Γ : Ctx) : Term.HasData PC Γ tBoxInt "Box" [int] := .app rfl ⟨rfl, trivial⟩

end Benitoite.Release.Refinement.Surface.TypeSubstCounterexamples
