import Benitoite.Release.Refinement.ReflectLeafCheck

/-! # 利用者の関数の定義を読む葉の行の検査の例

`ReflectLeaf.check` が受ける葉と断る葉の例である。 -/
namespace Benitoite.Release.Refinement
namespace ReflectLeafRowsExamples

open BuiltinSchema (implies)

def int : Ty := .base .integer
def iSig : SymbolSig := ⟨[.fixed .integer], .fixed .integer, none, []⟩
def row (sig : SymbolSig) (tparams : Nat) (params : List Ty) (ret : Ty) (refs : List Pred)
    (clauses : List LogicClause) (resRef : Pred := .truth) (measure : MeasureKind := .metric (.integer 0)) : LogicDef :=
  { sig := sig, tparams := tparams, params := params, ret := ret, argumentRefinements := refs, evalGuard := .truth,
    resultRefinement := resRef, clauses := clauses, component := 0, measure := measure, obligations := [] }
def leaf (args : List Term) (pre c : Pred) : PreparedLeaf := ⟨implies pre c, .closed, args, []⟩
def app (f : FunName) (sig : SymbolSig) (xs : List (Option Term)) : Term := .app (.defined f) sig xs

-- `inc(x: Integer) = x + 1` と、篩の付いた仮引数の `incPos(x: Integer{0 <= x}) = x + 1`。
def incRow : LogicDef := row iSig 0 [int] int [] [⟨.truth, .add (.var 0) (.integer 1)⟩]
def nonNeg : Pred := .le (.integer 0) (.var 0)
def incPosRow : LogicDef :=
  row iSig 0 [.refined int nonNeg] int [nonNeg] [⟨.truth, .add (.var 0) (.integer 1)⟩]
def T1 : LogicDefs := [("inc", incRow), ("incPos", incPosRow)]
def S1 : List SortSlot := [.fixed .integer]
def A1 : ResultScope := ⟨["inc", "incPos"], none, [(.var 0, int)]⟩
def incX : Term := app "inc" iSig [some (.var 0)]
def incRhs (t : Term) : Term := .add t (.integer 1)

-- 範囲の `allowed` の関数だけを展開する（不具合 1）。
#guard ReflectLeaf.check T1 A1 S1 [] (ReflectLeafKind.unfold "inc" [] 0) (leaf [incX] .truth (.eq incX (incRhs (.var 0))))
#guard !ReflectLeaf.check T1 ⟨[], none, [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.unfold "inc" [] 0) (leaf [incX] .truth (.eq incX (incRhs (.var 0))))
-- 定数と式の実引数は主張なしで受ける（準必須 1）。
#guard ReflectLeaf.check T1 ⟨["inc"], none, []⟩ S1 [] (ReflectLeafKind.unfold "inc" [] 0)
  (leaf [app "inc" iSig [some (.integer 0)]] .truth (.eq (app "inc" iSig [some (.integer 0)]) (incRhs (.integer 0))))
#guard ReflectLeaf.check T1 ⟨["inc"], none, []⟩ S1 [] (ReflectLeafKind.unfold "inc" [] 0)
  (leaf [app "inc" iSig [some (.add (.var 0) (.integer (-1)))]] .truth
    (.eq (app "inc" iSig [some (.add (.var 0) (.integer (-1)))]) (incRhs (.add (.var 0) (.integer (-1))))))
-- 読む変数が表の観測を持たない位置にある実引数は断る。
#guard !ReflectLeaf.check T1 A1 [.unobserved] [] (ReflectLeafKind.unfold "inc" [] 0) (leaf [incX] .truth (.eq incX (incRhs (.var 0))))
-- 篩の付いた仮引数: 最上位の篩は前件の引数の篩が受け持つ（照らしでは読まない）。
#guard ReflectLeaf.check T1 A1 S1 [] (ReflectLeafKind.unfold "incPos" [] 0)
  (leaf [app "incPos" iSig [some (.var 0)]] (.and (.le (.integer 0) (.var 0)) .truth)
    (.eq (app "incPos" iSig [some (.var 0)]) (incRhs (.var 0))))
-- 前件の引数の篩を落とした葉は断る。
#guard !ReflectLeaf.check T1 A1 S1 [] (ReflectLeafKind.unfold "incPos" [] 0)
  (leaf [app "incPos" iSig [some (.var 0)]] .truth (.eq (app "incPos" iSig [some (.var 0)]) (incRhs (.var 0))))
-- 無い節と、署名の合わない適用の項は断る。
#guard !ReflectLeaf.check T1 A1 S1 [] (ReflectLeafKind.unfold "inc" [] 1) (leaf [incX] .truth (.eq incX (incRhs (.var 0))))
#guard !ReflectLeaf.check T1 A1 S1 [] (ReflectLeafKind.unfold "inc" [] 0)
  (leaf [app "inc" ⟨[.fixed .integer], .fixed .string, none, []⟩ [some (.var 0)]] .truth (.eq incX (incRhs (.var 0))))

-- 停止しない関数: `h(x) = h(x)`、`g(x) = if h(x) == 0 then 1 else 2`。範囲の外の `unfold g` は断る。検査は停止を
-- 確かめない。範囲の関数の展開の健全性は、範囲の関数が停止するという前提が受け持つ（`h` は停止の義務を通らない）。
def hX : Term := app "h" iSig [some (.var 0)]
def T2 : LogicDefs :=
  [("h", row iSig 0 [int] int [] [⟨.truth, hX⟩]),
   ("g", row iSig 0 [int] int [] [⟨.eq hX (.integer 0), .integer 1⟩, ⟨.truth, .integer 2⟩])]
def gX : Term := app "g" iSig [some (.var 0)]
#guard !ReflectLeaf.check T2 ⟨[], none, [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.unfold "g" [] 0)
  (leaf [gX] (.eq hX (.integer 0)) (.eq gX (.integer 1)))
#guard ReflectLeaf.check T2 ⟨[], some (["g", "h"], .var 0), [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.unfold "g" [] 0)
  (leaf [gX] (.eq hX (.integer 0)) (.eq gX (.integer 1)))
#guard ReflectLeaf.check T2 ⟨["g"], none, [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.unfold "g" [] 0)
  (leaf [gX] (.eq hX (.integer 0)) (.eq gX (.integer 1)))

-- 浮動小数点を返す関数 `half(x: Float64) = x`: `fieldRelation` と `obsEq` の結論を受け、`compare … eq` を断る（準必須 4）。
def fSig : SymbolSig := ⟨[.fixed .float64], .fixed .float64, none, []⟩
def T3 : LogicDefs := [("half", row fSig 0 [.base .float] (.base .float) [] [⟨.truth, .var 0⟩])]
def S3 : List SortSlot := [.fixed .float64]
def A3 : ResultScope := ⟨["half"], none, []⟩
def halfX : Term := app "half" fSig [some (.var 0)]
#guard ReflectLeaf.check T3 A3 S3 [] (ReflectLeafKind.unfold "half" [] 0) (leaf [halfX] .truth (fieldRelation .float64 [] none halfX (.var 0)))
#guard ReflectLeaf.check T3 A3 S3 [] (ReflectLeafKind.unfold "half" [] 0) (leaf [halfX] .truth (.obsEq .float64 halfX (.var 0)))
#guard !ReflectLeaf.check T3 A3 S3 [] (ReflectLeafKind.unfold "half" [] 0) (leaf [halfX] .truth (.compare .float64 .eq halfX (.var 0)))

-- 多相の `len<T>(xs: List[T]) = List.length(xs)`（準必須 1 の 3）。
def lSig : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, []⟩
def T4 : LogicDefs := [("len", row lSig 1 [.list (.tvar 0)] int [] [⟨.truth, .measure .listLength (.var 0)⟩])]
def S4 : List SortSlot := [.fixed .list]
def lenX : Term := app "len" lSig [some (.var 0)]
def lenLeaf : PreparedLeaf := leaf [lenX] .truth (.eq lenX (.measure .listLength (.var 0)))
#guard ReflectLeaf.check T4 ⟨["len"], none, [(.var 0, .list (.base .integer8))]⟩ S4 [] (ReflectLeafKind.unfold "len" [.sort .integer] 0) lenLeaf
#guard ReflectLeaf.check T4 ⟨["len"], none, [(.var 0, .list (.refined int nonNeg))]⟩ S4 [] (ReflectLeafKind.unfold "len" [.sort .integer] 0) lenLeaf
#guard !ReflectLeaf.check T4 ⟨["len"], none, [(.var 0, .list (.base .string))]⟩ S4 [] (ReflectLeafKind.unfold "len" [.sort .integer] 0) lenLeaf
#guard !ReflectLeaf.check T4 ⟨["len"], none, []⟩ S4 [] (ReflectLeafKind.unfold "len" [.sort .integer] 0) lenLeaf
-- 型引数の数の違いは断る。
#guard !ReflectLeaf.check T4 ⟨["len"], none, [(.var 0, .list int)]⟩ S4 [] (ReflectLeafKind.unfold "len" [] 0) lenLeaf

-- 観測の無い型の引数（準必須 2）: `constZero<T>(x: T) = 0` を型引数 `.other` で呼ぶ適用の `[none]`。
def zSig : SymbolSig := ⟨[.tvar 0], .fixed .integer, none, []⟩
def zSigO : SymbolSig := zSig.substTypeAt 0 [.other]
def T5 : LogicDefs := [("constZero", row zSig 1 [.tvar 0] int [] [⟨.truth, .integer 0⟩])]
def zApp : Term := app "constZero" zSigO [none]
#guard ReflectLeaf.check T5 ⟨["constZero"], none, []⟩ [] [] (ReflectLeafKind.unfold "constZero" [.other] 0) (leaf [zApp] .truth (.eq zApp (.integer 0)))
-- 型引数を整数にした呼出しは、実引数の項を要る。
#guard !ReflectLeaf.check T5 ⟨["constZero"], none, []⟩ [] [] (ReflectLeafKind.unfold "constZero" [.sort .integer] 0)
  (leaf [app "constZero" (zSig.substTypeAt 0 [.sort .integer]) [none]] .truth
    (.eq (app "constZero" (zSig.substTypeAt 0 [.sort .integer]) [none]) (.integer 0)))

-- 前の引数を読む入れ子の篩: `bnd(n: Integer, xs: List[Integer{v | v <= n}]) = n`。呼出し元の変数は `n'` が 1、`xs'` が 0。
def bSig : SymbolSig := ⟨[.fixed .integer, .fixed .list], .fixed .integer, none, []⟩
def T6 : LogicDefs :=
  [("bnd", row bSig 0 [int, .list (.refined int (.le (.var 0) (.var 1)))] int [] [⟨.truth, .var 1⟩])]
def S6 : List SortSlot := [.fixed .list, .fixed .integer]
def bApp : Term := app "bnd" bSig [some (.var 1), some (.var 0)]
def bLeaf : PreparedLeaf := leaf [bApp] .truth (.eq bApp (.var 1))
-- 主張の型 `List[Integer{v | v <= n'}]`（自己の変数の下で `n'` は番号 2）は受け、篩の無い主張と違う上界の主張は断る。
#guard ReflectLeaf.check T6 ⟨["bnd"], none, [(.var 0, .list (.refined int (.le (.var 0) (.var 2))))]⟩ S6 [] (ReflectLeafKind.unfold "bnd" [] 0) bLeaf
#guard !ReflectLeaf.check T6 ⟨["bnd"], none, [(.var 0, .list int)]⟩ S6 [] (ReflectLeafKind.unfold "bnd" [] 0) bLeaf
#guard !ReflectLeaf.check T6 ⟨["bnd"], none, [(.var 0, .list (.refined int (.le (.var 0) (.var 1))))]⟩ S6 [] (ReflectLeafKind.unfold "bnd" [] 0) bLeaf

-- 範囲の結果の篩: `pos(x: Integer) -> Integer{r | 0 <= r}`。
def T7 : LogicDefs := [("pos", row iSig 0 [int] int [] [⟨.truth, .integer 1⟩] nonNeg)]
def posX : Term := app "pos" iSig [some (.var 0)]
#guard ReflectLeaf.check T7 ⟨["pos"], none, [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.appResult "pos" []) (leaf [posX] .truth (.le (.integer 0) posX))
#guard !ReflectLeaf.check T7 ⟨[], none, [(.var 0, int)]⟩ S1 [] (ReflectLeafKind.appResult "pos" []) (leaf [posX] .truth (.le (.integer 0) posX))

-- 合同（準必須 3）。整数の位置は `.eq`、浮動小数点の位置は `obsEq` と両辺の sort、型変数の位置は構文の一致だけ。
def two : SymbolSig := ⟨[.fixed .integer, .fixed .float64], .fixed .integer, none, []⟩
def T8 : LogicDefs := [("k", row two 0 [int, .base .float] int [] [⟨.truth, .var 1⟩])]
def S8 : List SortSlot := [.fixed .float64, .fixed .float64, .fixed .integer, .fixed .integer]
def kA : Term := app "k" two [some (.var 3), some (.var 1)]
def kB : Term := app "k" two [some (.var 2), some (.var 0)]
#guard ReflectLeaf.check T8 ⟨[], none, []⟩ S8 [] (ReflectLeafKind.appCongr "k" [])
  (leaf [kA, kB] (.and (.eq (.var 3) (.var 2)) (.obsEq .float64 (.var 1) (.var 0))) (.eq kA kB))
#guard !ReflectLeaf.check T8 ⟨[], none, []⟩ S8 [] (ReflectLeafKind.appCongr "k" [])
  (leaf [kA, kB] (.and (.eq (.var 3) (.var 2)) (.compare .float64 .eq (.var 1) (.var 0))) (.eq kA kB))
-- 浮動小数点の位置の項の sort が表と合わなければ断る（`var 2` は整数の位置）。
#guard !ReflectLeaf.check T8 ⟨[], none, []⟩ S8 [] (ReflectLeafKind.appCongr "k" [])
  (leaf [kA, app "k" two [some (.var 2), some (.var 2)]] (.and (.eq (.var 3) (.var 2)) (.obsEq .float64 (.var 1) (.var 2)))
    (.eq kA (app "k" two [some (.var 2), some (.var 2)])))
def idSig : SymbolSig := ⟨[.tvar 0], .tvar 0, none, []⟩
def T9 : LogicDefs := [("ident", row idSig 1 [.tvar 0] (.tvar 0) [] [⟨.truth, .var 0⟩])]
def idSigT : SymbolSig := idSig.substTypeAt 0 [.tvar 0]
def S9 : List SortSlot := [.tvar 0, .tvar 0]
#guard !ReflectLeaf.check T9 ⟨[], none, []⟩ S9 [] (ReflectLeafKind.appCongr "ident" [.tvar 0])
  (leaf [app "ident" idSigT [some (.var 1)], app "ident" idSigT [some (.var 0)]] (.obsEq .integer (.var 1) (.var 0))
    (.obsEq .integer (app "ident" idSigT [some (.var 1)]) (app "ident" idSigT [some (.var 0)])))

-- 今の成分の関数の展開。同じ成分の `f`・`g` で、
-- `g(n) = if n == 0 then 0 else f(n - 1)`、`f(n) -> Integer{r | r == g(n) + 1} = if n == 0 then 1 else f(n - 1) + 1`。
-- `f` の本体の検査の範囲は `allowed` が空で、`recursion` が今の成分 `[f, g]` と `f` の measure `n` である。
def fApp (t : Term) : Term := app "f" iSig [some t]
def gApp (t : Term) : Term := app "g" iSig [some t]
def nMinus1 : Term := .add (.var 0) (.integer (-1))
def T10 : LogicDefs :=
  [("g", row iSig 0 [int] int [] [⟨.eq (.var 0) (.integer 0), .integer 0⟩, ⟨.truth, fApp nMinus1⟩]),
   ("f", row iSig 0 [int] int [] [⟨.eq (.var 0) (.integer 0), .integer 1⟩, ⟨.truth, .add (fApp nMinus1) (.integer 1)⟩]
     (.eq (.var 0) (.add (gApp (.var 1)) (.integer 1))))]
def fScope : ResultScope := ⟨[], some (["f", "g"], .var 0), []⟩
def g0Leaf : PreparedLeaf :=
  leaf [gApp (.integer 0)] (.eq (.integer 0) (.integer 0)) (.eq (gApp (.integer 0)) (.integer 0))
def gnLeaf : PreparedLeaf :=
  leaf [gApp (.var 0)] (.and (.not (.eq (.var 0) (.integer 0))) .truth) (.eq (gApp (.var 0)) (fApp nMinus1))
-- `g(0)` と `g(n)` の展開は、measure が減らない適用でも受ける。
#guard ReflectLeaf.check T10 fScope S1 [] (ReflectLeafKind.unfold "g" [] 0) g0Leaf
#guard ReflectLeaf.check T10 fScope S1 [] (ReflectLeafKind.unfold "g" [] 1) gnLeaf
-- 同じ葉は、`g` が範囲の `allowed` にあっても受け、`allowed` にも今の成分にも無ければ断る。
#guard ReflectLeaf.check T10 ⟨["g"], none, []⟩ S1 [] (ReflectLeafKind.unfold "g" [] 0) g0Leaf
#guard !ReflectLeaf.check T10 ⟨[], none, []⟩ S1 [] (ReflectLeafKind.unfold "g" [] 0) g0Leaf
#guard !ReflectLeaf.check T10 ⟨[], some (["f"], .var 0), []⟩ S1 [] (ReflectLeafKind.unfold "g" [] 1) gnLeaf

-- measure の小さい引数での同じ成分の関数の結果の篩: `cd(n: Integer) -> Integer{r | 0 <= r}`、measure は `n`。
def T11 : LogicDefs := [("cd", row iSig 0 [int] int [] [⟨.truth, .integer 0⟩] nonNeg (.metric (.var 0)))]
def cdApp : Term := app "cd" iSig [some nMinus1]
def cdScope : ResultScope := ⟨[], some (["cd"], .var 0), []⟩
def cdLeaf (pre : Pred) : PreparedLeaf := leaf [cdApp] pre (.le (.integer 0) cdApp)
def cdDecrease : Pred := .and (.le (.integer 0) nMinus1) (.lt nMinus1 (.var 0))
#guard ReflectLeaf.check T11 cdScope S1 [] (ReflectLeafKind.appResultRec "cd" []) (cdLeaf cdDecrease)
-- measure の減少の前件の無い葉と、範囲の成分に無い関数は断る。
#guard !ReflectLeaf.check T11 cdScope S1 [] (ReflectLeafKind.appResultRec "cd" []) (cdLeaf .truth)
#guard !ReflectLeaf.check T11 ⟨[], some (["other"], .var 0), []⟩ S1 [] (ReflectLeafKind.appResultRec "cd" [])
  (cdLeaf cdDecrease)
-- 空の表では、どの行も断る。
#guard !ReflectLeaf.check [] A1 S1 [] (ReflectLeafKind.unfold "inc" [] 0) (leaf [incX] .truth (.eq incX (incRhs (.var 0))))

end ReflectLeafRowsExamples
end Benitoite.Release.Refinement
