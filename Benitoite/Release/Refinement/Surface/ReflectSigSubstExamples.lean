import Benitoite.Release.Refinement.Surface.ReflectSigSubst

/-! # 記号の署名の型のずらしと代入の例

宣言の署名（`Program.reflectSymbolSig`）に呼出しの型引数の篩を消した型を代入した署名（`SymbolSig.substTypeAt 0`）を、
呼ぶ側の引数の文脈で `Expr.reflectValue?` が作った適用の項の署名と直に比べる。期待する `resultData` は構造を書き、
`ErasedTy.reflectResultData` で作らない。後半は、一般の代入（`c > 0`）の境界の規則（`typeEnvAt` と同じ）を照らす。 -/
namespace Benitoite.Release.Refinement.Surface.ReflectSigSubstExamples

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def noEff : Eff := .mk (fun _ => false) []
/-- `() -> Integer`。 -/
private def fnTy : Ty := .fn [] [] int noEff
private def boxTy (a : Ty) : Ty := .data "Box" [a]
private def p2Ty (a b : Ty) : Ty := .data "P2" [a, b]
private def lit0 : Expr := .literal (.integer ⟨0, by decide⟩)

private def exprs : List Expr → Exprs
  | [] => .nil
  | e :: es => .cons e (exprs es)

/-- 型パラメータを `n` 個持つ関数の宣言（本体は署名の作りに使わない）。 -/
private def fdef (n : Nat) (reflect : Bool) (names : List String) (params : List Ty) (ret : Ty) : Def :=
  { tparams := List.replicate n TypeCtx.valueParam, neffs := 0, names := names, params := params, ret := ret,
    eff := noEff, reflect := if reflect then some {} else none, body := .last (.returnE int lit0) }

/-- `idT<T>(x: T) -> T`。 -/
private def idT : Def := fdef 1 true ["x"] [.tvar 0] (.tvar 0)
/-- `tag<A, B>(n: Integer) -> Integer`。 -/
private def tag : Def := fdef 2 true ["n"] [int] int
/-- `phantom<T>(n: Integer) -> Integer`。 -/
private def phantom : Def := fdef 1 true ["n"] [int] int
/-- `make<A, B>(a: A, b: B) -> P2<B, A>`。 -/
private def make : Def := fdef 2 true ["a", "b"] [.tvar 0, .tvar 1] (p2Ty (.tvar 1) (.tvar 0))
/-- `wrapList<A>(x: A) -> Box<List<A>>`。 -/
private def wrapList : Def := fdef 1 true ["x"] [.tvar 0] (boxTy (.list (.tvar 0)))
/-- `pick<A, B, C>(c: C) -> P2<C, A>`。 -/
private def pick : Def := fdef 3 true ["c"] [.tvar 2] (p2Ty (.tvar 2) (.tvar 0))
/-- 呼ぶ側 `cI(n: Integer, flag: Boolean, h: () -> Integer, bx: Box<Integer>, bb: Box<Boolean>)`。局所の番号は
`bb` が 0、`bx` が 1、`h` が 2、`flag` が 3、`n` が 4。 -/
private def cI : Def := fdef 0 false ["n", "flag", "h", "bx", "bb"] [int, bool, fnTy, boxTy int, boxTy bool] int
/-- 呼ぶ側 `cAB<A, B>(a: A, b: B, n: Integer)`。局所の番号は `n` が 0、`b` が 1、`a` が 2。 -/
private def cAB : Def := fdef 2 false ["a", "b", "n"] [.tvar 0, .tvar 1, int] int

private def defsList : List (String × Def) :=
  [("idT", idT), ("tag", tag), ("phantom", phantom), ("make", make), ("wrapList", wrapList), ("pick", pick),
   ("cI", cI), ("cAB", cAB)]

private def P : Program where
  defs := fun f => (defsList.find? (·.1 == f)).map (·.2)
  cons := fun _ => none
  reflectNames := ["idT", "tag", "phantom", "make", "wrapList", "pick"]

/-- 呼出し `f<ts>(args)`（引数は宣言の順に書く）。 -/
private def callE (f : FunName) (ts : List Ty) (args : List Expr) : Expr :=
  .call (.funName f ts []) (args.map fun _ => none) (List.range args.length) (exprs args)

/-- 呼ぶ側 `caller` の引数の文脈で写した呼出しの項の署名（十三回目と同じく生成した項から取り出す）。 -/
private def sigAt (caller : Def) (e : Expr) : Option SymbolSig :=
  match (e.reflectValue? (P.reflectTermEnv caller)).bind (·.1) with
  | some (.app (.defined _) sig _) => some sig
  | _ => none

/-- 宣言の署名に、型引数 `ts` の篩を消した型を代入した署名。 -/
private def substSig (f : FunName) (ts : List Ty) : Option SymbolSig :=
  (P.reflectSymbolSig f).map (SymbolSig.substTypeAt 0 (ts.map Ty.erase))

private def mkSig (a : List SortSlot) (r : SortSlot) (rd : Option (DataName × ErasedTyList)) (ta : List SortSlot) :
    SymbolSig := { arguments := a, result := r, resultData := rd, typeArgs := ta }

private def eInt : ErasedTy := .sort .integer
private def eBool : ErasedTy := .sort .boolean
private def one (a : ErasedTy) : ErasedTyList := .cons a .nil
private def two (a b : ErasedTy) : ErasedTyList := .cons a (.cons b .nil)

/-! ## 宣言の署名に代入した署名と、生成した適用の署名 -/

-- `idT<Integer>(n)`: 引数・結果・型引数の全てが代入される。
#guard substSig "idT" [int] == some (mkSig [.fixed .integer] (.fixed .integer) none [.fixed .integer])
#guard substSig "idT" [int] == sigAt cI (callE "idT" [int] [.local 4])
-- `idT<Box<Integer>>(bx)`: 宣言の `resultData` は無く結果は型変数なので、代入先の data から新しく作る。
#guard substSig "idT" [boxTy int] == some (mkSig [.fixed .data] (.fixed .data) (some ("Box", one eInt)) [.fixed .data])
#guard substSig "idT" [boxTy int] == sigAt cI (callE "idT" [boxTy int] [.local 1])
-- `idT<Box<Boolean>>(bb)`: `.fixed .data` だけからは決まらず、`resultData` の型引数が Boolean になる。
#guard substSig "idT" [boxTy bool] ==
  some (mkSig [.fixed .data] (.fixed .data) (some ("Box", one eBool)) [.fixed .data])
#guard substSig "idT" [boxTy bool] == sigAt cI (callE "idT" [boxTy bool] [.local 0])
#guard substSig "idT" [boxTy bool] != substSig "idT" [boxTy int]
-- `make<Integer, Boolean>(n, flag)`: `typeArgs` は (Integer, Boolean)、`resultData` の型引数は (Boolean, Integer)。
#guard substSig "make" [int, bool] ==
  some (mkSig [.fixed .integer, .fixed .boolean] (.fixed .data) (some ("P2", two eBool eInt))
    [.fixed .integer, .fixed .boolean])
#guard substSig "make" [int, bool] == sigAt cI (callE "make" [int, bool] [.local 4, .local 3])
-- `wrapList<Integer>(n)`: 入れ子の型 `Box<List<A>>` の中まで代入される。
#guard substSig "wrapList" [int] ==
  some (mkSig [.fixed .integer] (.fixed .data) (some ("Box", one (.list eInt))) [.fixed .integer])
#guard substSig "wrapList" [int] == sigAt cI (callE "wrapList" [int] [.local 4])
-- 呼ぶ側の型変数: `cAB` の中の `tag<B, A>(n)` と `tag<A, A>(n)`。番号は呼ぶ側の型変数の番号で、重複も残る。
#guard substSig "tag" [.tvar 1, .tvar 0] == some (mkSig [.fixed .integer] (.fixed .integer) none [.tvar 1, .tvar 0])
#guard substSig "tag" [.tvar 1, .tvar 0] == sigAt cAB (callE "tag" [.tvar 1, .tvar 0] [.local 0])
#guard substSig "tag" [.tvar 0, .tvar 0] == some (mkSig [.fixed .integer] (.fixed .integer) none [.tvar 0, .tvar 0])
#guard substSig "tag" [.tvar 0, .tvar 0] == sigAt cAB (callE "tag" [.tvar 0, .tvar 0] [.local 0])
-- `phantom<() -> Integer>(n)`: 観測の無い型引数の位置は `.unobserved` として残る。
#guard substSig "phantom" [fnTy] == some (mkSig [.fixed .integer] (.fixed .integer) none [.unobserved])
#guard substSig "phantom" [fnTy] == sigAt cI (callE "phantom" [fnTy] [.local 4])
-- `pick<Boolean, Integer, Box<Integer>>(bx)`: 型引数は三つ、結果の data の型引数は (C, A) = (Box<Integer>, Boolean)。
#guard substSig "pick" [bool, int, boxTy int] ==
  some (mkSig [.fixed .data] (.fixed .data) (some ("P2", two (.data "Box" (one eInt)) eBool))
    [.fixed .boolean, .fixed .integer, .fixed .data])
#guard substSig "pick" [bool, int, boxTy int] == sigAt cI (callE "pick" [bool, int, boxTy int] [.local 1])
-- 呼ぶ側の型変数での `pick<B, A, A>(a)`。
#guard substSig "pick" [.tvar 1, .tvar 0, .tvar 0] ==
  some (mkSig [.tvar 0] (.fixed .data) (some ("P2", two (.tvar 0) (.tvar 1))) [.tvar 1, .tvar 0, .tvar 0])
#guard substSig "pick" [.tvar 1, .tvar 0, .tvar 0] == sigAt cAB (callE "pick" [.tvar 1, .tvar 0, .tvar 0] [.local 2])

/-! ## 一般の代入の境界（`c = 2`、型引数 `[Integer, Box<tvar 0>]`） -/

private def ts2 : List ErasedTy := [eInt, .data "Box" (one (.tvar 0))]

-- `i = c - 1`: 代入の前の番号はそのまま。
#guard SortSlot.substTypeAt 2 ts2 (.tvar 1) == .tvar 1
#guard ErasedTy.substTypeAt 2 ts2 (.tvar 1) == .tvar 1
-- `i = c`: 最初の型引数。
#guard SortSlot.substTypeAt 2 ts2 (.tvar 2) == .fixed .integer
#guard ErasedTy.substTypeAt 2 ts2 (.tvar 2) == eInt
-- 代入する最後の位置 `i = c + 1`: 型引数の中の型変数は `c` だけずれる（`tvar 0` が `tvar 2`）。
#guard ErasedTy.substTypeAt 2 ts2 (.tvar 3) == .data "Box" (one (.tvar 2))
#guard SortSlot.substTypeAt 2 ts2 (.tvar 3) == .fixed .data
-- 代入する列の直後 `i = c + 2`: 番号が型引数の数だけ減る。
#guard SortSlot.substTypeAt 2 ts2 (.tvar 4) == .tvar 2
#guard ErasedTy.substTypeAt 2 ts2 (.tvar 5) == .tvar 3
-- 署名: 結果が代入する最後の位置の型変数なら、`resultData` をずらした data から新しく作る。既にある `resultData` は
-- その型引数に代入する。
#guard SymbolSig.substTypeAt 2 ts2 (mkSig [.tvar 1, .tvar 2] (.tvar 3) none [.tvar 2, .tvar 4]) ==
  mkSig [.tvar 1, .fixed .integer] (.fixed .data) (some ("Box", one (.tvar 2))) [.fixed .integer, .tvar 2]
#guard SymbolSig.substTypeAt 2 ts2 (mkSig [] (.fixed .data) (some ("P2", two (.tvar 1) (.tvar 3))) []) ==
  mkSig [] (.fixed .data) (some ("P2", two (.tvar 1) (.data "Box" (one (.tvar 2))))) []
-- 結果が型変数で、代入先が data でなければ `resultData` は無いまま。
#guard SymbolSig.substTypeAt 2 ts2 (mkSig [] (.tvar 2) none []) == mkSig [] (.fixed .integer) none []
#guard SymbolSig.substTypeAt 2 ts2 (mkSig [] (.tvar 4) none []) == mkSig [] (.tvar 2) none []

/-! ## 空の代入、呼ぶ側の型変数、観測の無い位置 -/

-- 空の代入は署名を変えない。
#guard SymbolSig.substTypeAt 1 [] (mkSig [.tvar 0, .tvar 1] (.tvar 1) none [.tvar 0, .tvar 2]) ==
  mkSig [.tvar 0, .tvar 1] (.tvar 1) none [.tvar 0, .tvar 2]
-- 代入先が呼ぶ側の型変数: `c = 1` で `tvar 1` を代入すると、ずれて `tvar 2` になる（`tvar 0` は代入の前の番号）。
#guard SymbolSig.substTypeAt 1 [.tvar 1] (mkSig [.tvar 1] (.tvar 1) none [.tvar 0, .tvar 1]) ==
  mkSig [.tvar 2] (.tvar 2) none [.tvar 0, .tvar 2]
-- 代入先が型変数を含む data: `c = 0` で `Box<tvar 0>` を代入すると、`resultData` の型引数は `tvar 0` のまま。
#guard SymbolSig.substTypeAt 0 [.data "Box" (one (.tvar 0))] (mkSig [.tvar 0] (.tvar 0) none [.tvar 0]) ==
  mkSig [.fixed .data] (.fixed .data) (some ("Box", one (.tvar 0))) [.fixed .data]
-- `.unobserved` の位置は代入の前も後も位置ごと残り、観測の無い型の代入先も `.unobserved` になる。
#guard SymbolSig.substTypeAt 0 [.other, eInt] (mkSig [.unobserved, .tvar 0, .tvar 1] (.tvar 0) none
    [.tvar 0, .unobserved, .tvar 1]) ==
  mkSig [.unobserved, .unobserved, .fixed .integer] .unobserved none [.unobserved, .unobserved, .fixed .integer]

/-! ## ずらしと、具体化 `inst` との関係 -/

#guard SymbolSig.shiftTypes 2 1 (mkSig [.tvar 0, .tvar 1] (.fixed .data) (some ("Box", one (.tvar 1))) [.tvar 0]) ==
  mkSig [.tvar 0, .tvar 3] (.fixed .data) (some ("Box", one (.tvar 3))) [.tvar 0]
-- 型変数の番号が型引数の数より小さい型では、`inst` と `c = 0` の代入が一致する。
#guard ErasedTy.inst ts2 (.map (.tvar 0) (.tvar 1)) == some (ErasedTy.substTypeAt 0 ts2 (.map (.tvar 0) (.tvar 1)))
-- 範囲の外の型変数では、`inst` は失敗し、代入は番号を減らす（二つは一致しない）。
#guard ErasedTy.inst ts2 (.tvar 2) == none
#guard ErasedTy.substTypeAt 0 ts2 (.tvar 2) == .tvar 0

/-! ## 型変数の割当との対応 -/

/-- 型変数 0 に Integer、1 に Boolean を割り当てる。 -/
private def ιIB : SymbolModel := ⟨fun _ _ _ => none, fun i => if i = 0 then some .integer else if i = 1 then some .boolean else none⟩

-- `c = 1` で `[Boolean]` を代入: 代入の前の文脈の型変数 0 は Integer のまま、1 は Boolean、2 は代入の後の 1 の Boolean。
#guard [0, 1, 2, 3].map (ιIB.substTypeAt 1 [eBool]).tvarSort == [some .integer, some .boolean, some .boolean, none]
#guard (SymbolSig.substTypeAt 1 [eBool] (mkSig [] (.fixed .integer) none [.tvar 1, .tvar 0, .tvar 2])).resolvedTypeArgs ιIB ==
  [some .boolean, some .integer, some .boolean]
#guard (mkSig [] (.fixed .integer) none [.tvar 1, .tvar 0, .tvar 2]).resolvedTypeArgs (ιIB.substTypeAt 1 [eBool]) ==
  [some .boolean, some .integer, some .boolean]

end Benitoite.Release.Refinement.Surface.ReflectSigSubstExamples
