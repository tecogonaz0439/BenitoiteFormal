import Benitoite.Release.Refinement.Surface.ReflectSigSubst
import Benitoite.Release.Refinement.Surface.CheckFormationData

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

/-! ## 生成した項では、型変数の位置に値の無い値も別の sort の項も置かれない

`ReflectTermEnv.call?` は各実引数の篩を消した型が仮引数の型の具体化に等しいことと、`ReflectValue.Fits`（型変数の位置
には項を持たない値を置かない）を確かめる。 -/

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

end Benitoite.Release.Refinement.Surface.TypeSubstCounterexamples
