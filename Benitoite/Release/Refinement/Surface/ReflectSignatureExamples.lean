import Benitoite.Release.Refinement.Surface.ReflectDeclarations

/-! # `@reflect` の記号の署名の型引数と結果の data

宣言の署名（`Program.reflectSymbolSig`）と、具体化した適用の署名（`ReflectTermEnv.call?` が `reflectInstSig` で作る）の
`typeArgs`・`arguments`・`result`・`resultData` を直に照らす。`typeArgs` は宣言では型パラメータの番号の列、適用では
呼出しに書いた型引数を位置ごとに `SortSlot` に写した列であり、値の引数や結果の sort からは作らない（値の引数と結果の
sort が同じでも、型引数の `SortSlot` の列が違う適用は区別できる。`Box<Integer>` と `Box<Boolean>` はともに
`.fixed .data` で区別しない）。`resultData` は結果の型から作る。生成した適用の
署名は、型引数の列だけで値を変える小さなモデルで、割当の下の解決（`SymbolSig.resolvedTypeArgs`）と項の意味
（`Term.interpret`）まで通す。 -/
namespace Benitoite.Release.Refinement.Surface.ReflectSignatureExamples

private def int : Ty := .base .integer
private def bool : Ty := .base .boolean
private def noEff : Eff := .mk (fun _ => false) []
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

/-- `three() -> Integer`。 -/
private def three : Def := fdef 0 true [] [] int
/-- `idT<T>(x: T) -> T`。 -/
private def idT : Def := fdef 1 true ["x"] [.tvar 0] (.tvar 0)
/-- `size<T>(xs: List<T>) -> Integer`。 -/
private def size : Def := fdef 1 true ["xs"] [.list (.tvar 0)] int
/-- `tag<A, B>(n: Integer) -> Integer`（二つの型パラメータは値の引数にも結果にも現れない）。 -/
private def tag : Def := fdef 2 true ["n"] [int] int
/-- `phantom<T>(n: Integer) -> Integer`。 -/
private def phantom : Def := fdef 1 true ["n"] [int] int
/-- `mkBox<T>(x: T) -> Box<T>`。 -/
private def mkBox : Def := fdef 1 true ["x"] [.tvar 0] (boxTy (.tvar 0))
/-- `make<A, B>(a: A, b: B) -> P2<B, A>`。 -/
private def make : Def := fdef 2 true ["a", "b"] [.tvar 0, .tvar 1] (p2Ty (.tvar 1) (.tvar 0))
/-- `wrapList<A>(x: A) -> Box<List<A>>`。 -/
private def wrapList : Def := fdef 1 true ["x"] [.tvar 0] (boxTy (.list (.tvar 0)))
/-- 呼ぶ側 `cI(n: Integer, flag: Boolean, xs: List<Integer>, bs: List<Boolean>, h: () -> Integer,
bx: Box<Integer>)`。局所の番号は `bx` が 0、`h` が 1、`bs` が 2、`xs` が 3、`flag` が 4、`n` が 5。 -/
private def cI : Def := fdef 0 false ["n", "flag", "xs", "bs", "h", "bx"] [int, bool, .list int, .list bool, fnTy, boxTy int] int
/-- 呼ぶ側 `cAB<A, B>(a: A, b: B, n: Integer)`。局所の番号は `n` が 0、`b` が 1、`a` が 2。 -/
private def cAB : Def := fdef 2 false ["a", "b", "n"] [.tvar 0, .tvar 1, int] int

private def defsList : List (String × Def) :=
  [("three", three), ("idT", idT), ("size", size), ("tag", tag), ("phantom", phantom), ("mkBox", mkBox),
   ("make", make), ("wrapList", wrapList), ("cI", cI), ("cAB", cAB)]

private def P : Program where
  defs := fun f => (defsList.find? (·.1 == f)).map (·.2)
  cons := fun _ => none
  reflectNames := ["three", "idT", "size", "tag", "phantom", "mkBox", "make", "wrapList"]

/-- 宣言の署名。 -/
private def declSig (f : FunName) : Option SymbolSig := P.reflectSymbolSig f

/-- 呼出し `f<ts>(args)`（引数は宣言の順に書く）。 -/
private def callE (f : FunName) (ts : List Ty) (args : List Expr) : Expr :=
  .call (.funName f ts []) (args.map fun _ => none) (List.range args.length) (exprs args)

/-- 呼ぶ側 `caller` の引数の文脈で写した呼出しの項。 -/
private def termAt (caller : Def) (e : Expr) : Option Term :=
  (e.reflectValue? (P.reflectTermEnv caller)).bind (·.1)

/-- 呼ぶ側 `caller` の引数の文脈で写した呼出しの項の署名。 -/
private def sigAt (caller : Def) (e : Expr) : Option SymbolSig :=
  match termAt caller e with
  | some (.app (.defined _) sig _) => some sig
  | _ => none

private def intSig (typeArgs : List SortSlot) : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := typeArgs }

/-! ## 型パラメータの無い関数 -/

#guard declSig "three" == some { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [] }
#guard sigAt cI (callE "three" [] []) ==
  some { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [] }

/-! ## 宣言の型パラメータの番号 -/

#guard declSig "idT" == some { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }
-- 二つの型パラメータは `.tvar 0`・`.tvar 1` の順。値の引数にも結果にも現れない型パラメータも列に残る。
#guard declSig "tag" == some (intSig [.tvar 0, .tvar 1])
#guard declSig "phantom" == some (intSig [.tvar 0])

/-! ## 具体化した適用の型引数 -/

-- `idT<Integer>(n)`。
#guard sigAt cI (callE "idT" [int] [.local 5]) ==
  some { arguments := [.fixed .integer], result := .fixed .integer, resultData := none, typeArgs := [.fixed .integer] }
-- `size<Integer>(xs)` と `size<Boolean>(bs)` は、値の引数と結果の sort が同じでも署名が違う。
#guard sigAt cI (callE "size" [int] [.local 3]) ==
  some { arguments := [.fixed .list], result := .fixed .integer, resultData := none, typeArgs := [.fixed .integer] }
#guard sigAt cI (callE "size" [bool] [.local 2]) ==
  some { arguments := [.fixed .list], result := .fixed .integer, resultData := none, typeArgs := [.fixed .boolean] }
#guard match sigAt cI (callE "size" [int] [.local 3]), sigAt cI (callE "size" [bool] [.local 2]) with
  | some s1, some s2 => s1.arguments == s2.arguments && s1.result == s2.result && s1 != s2
  | _, _ => false
-- 二つの型引数の順は、書いた順のまま。
#guard sigAt cI (callE "tag" [int, bool] [.local 5]) == some (intSig [.fixed .integer, .fixed .boolean])
#guard sigAt cI (callE "tag" [bool, int] [.local 5]) == some (intSig [.fixed .boolean, .fixed .integer])
-- 同じ型引数の重複を落とさない。
#guard sigAt cI (callE "tag" [int, int] [.local 5]) == some (intSig [.fixed .integer, .fixed .integer])
-- 呼ぶ側の型変数を渡す適用は、呼ぶ側の型変数の番号を保つ（`cAB` の `B` は番号 1）。
#guard sigAt cAB (callE "tag" [.tvar 1, .tvar 0] [.local 0]) == some (intSig [.tvar 1, .tvar 0])
#guard sigAt cAB (callE "tag" [.tvar 0, .tvar 0] [.local 0]) == some (intSig [.tvar 0, .tvar 0])
#guard sigAt cAB (callE "idT" [.tvar 1] [.local 1]) ==
  some { arguments := [.tvar 1], result := .tvar 1, resultData := none, typeArgs := [.tvar 1] }
-- 関数型への具体化は観測の無い位置 `[.unobserved]` で、空の列ではない。
#guard sigAt cI (callE "phantom" [fnTy] [.local 5]) == some (intSig [.unobserved])
#guard sigAt cI (callE "phantom" [fnTy] [.local 5]) != some (intSig [])
-- 値の引数にも結果にも現れない型パラメータも、具体化した型引数が列に残る。
#guard sigAt cI (callE "phantom" [bool] [.local 5]) == some (intSig [.fixed .boolean])

/-! ## 結果の data -/

-- `Box<T>` を返す宣言は、`resultData` に型変数を保存する。
#guard declSig "mkBox" ==
  some { arguments := [.tvar 0], result := .fixed .data,
         resultData := some ("Box", .cons (.tvar 0) .nil), typeArgs := [.tvar 0] }
-- `Box<Integer>` を返す具体化は、`resultData` に具体化した型を保存する。
#guard sigAt cI (callE "mkBox" [int] [.local 5]) ==
  some { arguments := [.fixed .integer], result := .fixed .data,
         resultData := some ("Box", .cons (.sort .integer) .nil), typeArgs := [.fixed .integer] }
-- 呼ぶ側の型変数で具体化すると、`resultData` は呼ぶ側の型変数を持つ。
#guard sigAt cAB (callE "mkBox" [.tvar 1] [.local 1]) ==
  some { arguments := [.tvar 1], result := .fixed .data,
         resultData := some ("Box", .cons (.tvar 1) .nil), typeArgs := [.tvar 1] }
-- `P2<B, A>` を返す `make<A, B>`: 記号の型引数は A・B の順、結果の data の型引数は B・A の順（`A := Integer`、
-- `B := Boolean` の適用では Boolean・Integer）。
#guard match declSig "make", sigAt cI (callE "make" [int, bool] [.local 5, .local 4]) with
  | some d, some a =>
    d == { arguments := [.tvar 0, .tvar 1], result := .fixed .data,
           resultData := some ("P2", .cons (.tvar 1) (.cons (.tvar 0) .nil)), typeArgs := [.tvar 0, .tvar 1] } &&
    a == { arguments := [.fixed .integer, .fixed .boolean], result := .fixed .data,
           resultData := some ("P2", .cons (.sort .boolean) (.cons (.sort .integer) .nil)),
           typeArgs := [.fixed .integer, .fixed .boolean] }
  | _, _ => false
-- `Box<List<A>>` を返す関数: 型引数の列は一つの sort、`resultData` は `List<A>` の構造を残す。
#guard declSig "wrapList" ==
  some { arguments := [.tvar 0], result := .fixed .data,
         resultData := some ("Box", .cons (.list (.tvar 0)) .nil), typeArgs := [.tvar 0] }
#guard sigAt cI (callE "wrapList" [int] [.local 5]) ==
  some { arguments := [.fixed .integer], result := .fixed .data,
         resultData := some ("Box", .cons (.list (.sort .integer)) .nil), typeArgs := [.fixed .integer] }
-- `idT<Box<Integer>>(bx)`: 宣言の結果は型変数（`resultData` は `none`）で、具体化の後に data になる。
#guard sigAt cI (callE "idT" [boxTy int] [.local 0]) ==
  some { arguments := [.fixed .data], result := .fixed .data,
         resultData := some ("Box", .cons (.sort .integer) .nil), typeArgs := [.fixed .data] }

/-! ## 生成した署名を項の意味まで通す -/

/-- 型引数の一つの位置の符号。 -/
private def slotCode : Option «Sort» → Int
  | none => 0
  | some .integer => 1
  | some .boolean => 2
  | some _ => 9

/-- 型引数の列の符号。列の長さと各位置の `slotCode` を区別する。先頭の位置を一の位とする。 -/
private def argsCode : List (Option «Sort») → Int
  | [] => 100
  | t :: ts => slotCode t + 10 * argsCode ts

/-- 型引数の列と先頭の引数の整数から整数を返す意味。 -/
private def apply : SymbolRef → List (Option «Sort») → List (Option Observation) → Option Observation
  | .defined _, ts, some (.integer n) :: _ => some (.integer (argsCode ts + 100000 * n))
  | _, _, _ => none

/-- 型変数 0 に Integer、型変数 1 に Boolean を割り当てたモデル。 -/
private def ιIB : SymbolModel :=
  ⟨apply, fun i => if i = 0 then some .integer else if i = 1 then some .boolean else none⟩
/-- 局所 0（`cAB` の `n`）の値は 3。 -/
private def η : ObservationEnvModel := fun i => if i = 0 then some (.integer 3) else none

private def intOf : Option Observation → Option Int
  | some (.integer n) => some n
  | _ => none

/-- 呼ぶ側 `cAB` の文脈で写した呼出しの項の値。 -/
private def valAt (e : Expr) : Option Int := (termAt cAB e).bind fun t => intOf (t.interpret ιIB η)
/-- 呼ぶ側 `cAB` の文脈で写した呼出しの署名の、割当の下の型引数。 -/
private def resolvedAt (e : Expr) : Option (List (Option «Sort»)) := (sigAt cAB e).map (·.resolvedTypeArgs ιIB)

-- 二つの型変数を入れ替えた適用 `tag<B, A>(n)`、同じ型変数を重ねた適用 `tag<A, A>(n)`、書いた順の `tag<A, B>(n)`。
#guard resolvedAt (callE "tag" [.tvar 1, .tvar 0] [.local 0]) == some [some .boolean, some .integer]
#guard resolvedAt (callE "tag" [.tvar 0, .tvar 0] [.local 0]) == some [some .integer, some .integer]
#guard resolvedAt (callE "tag" [.tvar 0, .tvar 1] [.local 0]) == some [some .integer, some .boolean]
#guard valAt (callE "tag" [.tvar 1, .tvar 0] [.local 0]) == some 310012
#guard valAt (callE "tag" [.tvar 0, .tvar 0] [.local 0]) == some 310011
#guard valAt (callE "tag" [.tvar 0, .tvar 1] [.local 0]) == some 310021

end Benitoite.Release.Refinement.Surface.ReflectSignatureExamples
