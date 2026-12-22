import Benitoite.Release.Refinement.TermTypeSubst
import Benitoite.Release.Refinement.TermStructuralEq

/-! # 論理の項と述語の型のずらしと代入の例

項と述語の記号の適用の署名を、出現の順（外側の適用を先、引数のスロットを左から）に取り出して比べる。項と述語の標準の
`DecidableEq` は非計算的なので、ここでは署名の出現順と項の形（値の無い位置か項か、値の変数の番号）を別々に比較し、
入れ子の適用、欄と測度、述語では、期待する項の全体を構成的な構造比較（`termEq`・`predEq`）でも照らす。
期待する署名は構造を書き、`SymbolSig.substTypeAt` で作らない。 -/
namespace Benitoite.Release.Refinement.TermTypeSubstExamples

mutual
  /-- 項の中の記号の適用の署名を、出現の順に並べる。 -/
  private def sigsT : Term → List SymbolSig
    | .listValue xs | .setValue xs | .dataValue _ xs => sigsS xs
    | .mapValue ks vs => sigsS ks ++ sigsS vs
    | .field _ a | .measure _ a | .neg a | .scale _ a => sigsT a
    | .add a b => sigsT a ++ sigsT b
    | .app _ sig xs => sig :: sigsS xs
    | _ => []
  private def sigsS : List (Option Term) → List SymbolSig
    | [] => []
    | none :: xs => sigsS xs
    | some t :: xs => sigsT t ++ sigsS xs
end

mutual
  /-- 項の形（署名を除く）。値の無いスロットは `_`、値の変数は番号で書く。 -/
  private def shapeT : Term → String
    | .var i => s!"v{i}"
    | .integer n => s!"{n}"
    | .boolean b => s!"{b}"
    | .listValue xs => s!"list[{shapeS xs}]"
    | .setValue xs => s!"set[{shapeS xs}]"
    | .dataValue c xs => s!"{c}[{shapeS xs}]"
    | .mapValue ks vs => s!"map[{shapeS ks}|{shapeS vs}]"
    | .field r a => s!"field{r.position}({shapeT a})"
    | .measure _ a => s!"measure({shapeT a})"
    | .add a b => s!"add({shapeT a},{shapeT b})"
    | .neg a => s!"neg({shapeT a})"
    | .scale c a => s!"scale{c}({shapeT a})"
    | .app (.defined f) _ xs => s!"{f}({shapeS xs})"
    | .app (.param i) _ xs => s!"p{i}({shapeS xs})"
    | .app (.builtin _) _ xs => s!"builtin({shapeS xs})"
    | _ => "c"
  private def shapeS : List (Option Term) → String
    | [] => ""
    | none :: xs => "_;" ++ shapeS xs
    | some t :: xs => shapeT t ++ ";" ++ shapeS xs
end

/-- 述語の中の項を、出現の順に並べる。 -/
private def termsP : Pred → List Term
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => [a, b]
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ => [a]
  | .and p q | .or p q => termsP p ++ termsP q
  | .not p => termsP p
  | .truth | .falsity => []

private def sigsP (p : Pred) : List SymbolSig := (termsP p).flatMap sigsT
private def shapeP (p : Pred) : List String := (termsP p).map shapeT

private def mk (a : List SortSlot) (r : SortSlot) (rd : Option (DataName × ErasedTyList)) (ta : List SortSlot) :
    SymbolSig := { arguments := a, result := r, resultData := rd, typeArgs := ta }

private def eInt : ErasedTy := .sort .integer
private def eBool : ErasedTy := .sort .boolean
private def one (a : ErasedTy) : ErasedTyList := .cons a .nil
private def boxInt : ErasedTy := .data "Box" (one eInt)

private def f : SymbolRef := .defined "f"
private def g : SymbolRef := .defined "g"

/-- `f` の署名: 引数と結果がともに `.tvar 0`。 -/
private def sigId : SymbolSig := mk [.tvar 0] (.tvar 0) none [.tvar 0]
private def tId : Term := .app f sigId [some (.var 3)]

/-! ## 一つの適用 -/

-- 引数と結果の両方に同じ代入が及ぶ。値の変数の番号は変わらない。
#guard sigsT (tId.substTypeAt 0 [eInt]) == [mk [.fixed .integer] (.fixed .integer) none [.fixed .integer]]
#guard shapeT (tId.substTypeAt 0 [eInt]) == shapeT tId && shapeT tId == "f(v3;)"
-- 結果が `.tvar 0` で代入先が `Box<Integer>`: `resultData` が新しく生じる。
#guard sigsT (tId.substTypeAt 0 [boxInt]) == [mk [.fixed .data] (.fixed .data) (some ("Box", one eInt)) [.fixed .data]]
-- 既存の `Box<tvar 0>`: `resultData` の中だけを更新する。
#guard sigsT ((Term.app f (mk [] (.fixed .data) (some ("Box", one (.tvar 0))) []) []).substTypeAt 0 [eBool]) ==
  [mk [] (.fixed .data) (some ("Box", one eBool)) []]
-- `typeArgs = [.tvar 1, .tvar 0, .tvar 0]`: 順序と重複を保つ。
#guard sigsT ((Term.app f (mk [] (.fixed .integer) none [.tvar 1, .tvar 0, .tvar 0]) []).substTypeAt 0 [eInt, eBool]) ==
  [mk [] (.fixed .integer) none [.fixed .boolean, .fixed .integer, .fixed .integer]]
-- `typeArgs = []`: 空の列のまま。
#guard sigsT ((Term.app f (mk [.tvar 0] (.fixed .integer) none []) [none]).substTypeAt 0 [eInt]) ==
  [mk [.fixed .integer] (.fixed .integer) none []]

/-! ## 入れ子の適用 -/

/-- 外側の `g` の引数の中に内側の `f` を置く。 -/
private def tNest : Term :=
  .app g (mk [.tvar 0, .tvar 1] (.tvar 1) none [.tvar 1, .tvar 0]) [some tId, some (.var 0)]

-- 外側と内側の署名を一度ずつ更新する（外側が先）。
#guard sigsT (tNest.substTypeAt 0 [eInt, eBool]) ==
  [mk [.fixed .integer, .fixed .boolean] (.fixed .boolean) none [.fixed .boolean, .fixed .integer],
   mk [.fixed .integer] (.fixed .integer) none [.fixed .integer]]
#guard shapeT (tNest.substTypeAt 0 [eInt, eBool]) == "g(f(v3;);v0;)"

/-- `tId` に `[Integer]` を代入した後の項（期待の値として構造を書く）。 -/
private def tIdInt : Term := .app f (mk [.fixed .integer] (.fixed .integer) none [.fixed .integer]) [some (.var 3)]

-- 構造比較: 外側と内側の署名、記号、実引数の項の全体。
#guard termEq (tNest.substTypeAt 0 [eInt, eBool])
  (.app g (mk [.fixed .integer, .fixed .boolean] (.fixed .boolean) none [.fixed .boolean, .fixed .integer])
    [some tIdInt, some (.var 0)])
-- 内側の署名を代入しない項とは等しくない。
#guard !termEq (tNest.substTypeAt 0 [eInt, eBool])
  (.app g (mk [.fixed .integer, .fixed .boolean] (.fixed .boolean) none [.fixed .boolean, .fixed .integer])
    [some tId, some (.var 0)])

-- `listAt` の結果が `Box<tvar 0>`: 型引数の空の列を保ち、data の型引数を更新する。組込みの署名の照合は前後とも通る。
private def tAt : Term :=
  .app (.builtin .listAt) (listAtSig .data (some ("Box", one (.tvar 0)))) [some (.var 1), some (.integer 0)]
#guard sigsT (tAt.substTypeAt 0 [eInt]) ==
  [mk [.fixed .list, .fixed .integer] (.fixed .data) (some ("Box", one eInt)) []]
#guard (sigsT tAt ++ sigsT (tAt.substTypeAt 0 [eInt])).all LogicBuiltin.listAt.sigOk

/-! ## list・map・set・data のスロットと値の無いスロット -/

private def tSlots : Term :=
  .add (.measure .listLength (.listValue [none, some tId]))
    (.field ⟨"P", "P", 0, .integer⟩ (.dataValue "P" [some (.mapValue [some tId] [none, some (.setValue [some tId])]), none]))

-- 全ての再帰の位置の適用を更新し、値の無いスロットはそのまま残す（項や既定値を作らない）。
#guard sigsT (tSlots.substTypeAt 0 [eInt]) == List.replicate 3 (mk [.fixed .integer] (.fixed .integer) none [.fixed .integer])
#guard shapeT (tSlots.substTypeAt 0 [eInt]) == shapeT tSlots &&
  shapeT tSlots == "add(measure(list[_;f(v3;);]),field0(P[map[f(v3;);|_;set[f(v3;);];];_;]))"
-- 構造比較: 測度の種類、欄の参照（持ち主・構成子・位置・結果の sort）、値の無いスロットを含む項の全体。
#guard termEq (tSlots.substTypeAt 0 [eInt])
  (.add (.measure .listLength (.listValue [none, some tIdInt]))
    (.field ⟨"P", "P", 0, .integer⟩
      (.dataValue "P" [some (.mapValue [some tIdInt] [none, some (.setValue [some tIdInt])]), none])))
-- 測度の種類か欄の結果の sort が違う項とは等しくない。
#guard !termEq (tSlots.substTypeAt 0 [eInt])
  (.add (.measure .stringBytes (.listValue [none, some tIdInt]))
    (.field ⟨"P", "P", 0, .integer⟩
      (.dataValue "P" [some (.mapValue [some tIdInt] [none, some (.setValue [some tIdInt])]), none])))
#guard !termEq (tSlots.substTypeAt 0 [eInt])
  (.add (.measure .listLength (.listValue [none, some tIdInt]))
    (.field ⟨"P", "P", 0, .boolean⟩
      (.dataValue "P" [some (.mapValue [some tIdInt] [none, some (.setValue [some tIdInt])]), none])))

/-! ## 述語 -/

private def pAll : Pred :=
  .and (.not (.compare .integer .lt tId (.integer 0))) (.or (.eq (.var 2) tId) (.obsEq .data tId (.var 1)))

-- 連言・否定・比較・選言・観測の等しさの中の適用を全て更新する。値の変数の番号は変わらない。
#guard sigsP (pAll.substTypeAt 0 [eInt]) == List.replicate 3 (mk [.fixed .integer] (.fixed .integer) none [.fixed .integer])
#guard shapeP (pAll.substTypeAt 0 [eInt]) == shapeP pAll && shapeP pAll == ["f(v3;)", "0", "v2", "f(v3;)", "f(v3;)", "v1"]
-- 構造比較: 論理結合子と比較の種類を含む述語の全体。
#guard predEq (pAll.substTypeAt 0 [eInt])
  (.and (.not (.compare .integer .lt tIdInt (.integer 0))) (.or (.eq (.var 2) tIdInt) (.obsEq .data tIdInt (.var 1))))
-- 結合子か比較の種類が違う述語とは等しくない。
#guard !predEq (pAll.substTypeAt 0 [eInt])
  (.or (.not (.compare .integer .lt tIdInt (.integer 0))) (.or (.eq (.var 2) tIdInt) (.obsEq .data tIdInt (.var 1))))
#guard !predEq (pAll.substTypeAt 0 [eInt])
  (.and (.not (.compare .integer .le tIdInt (.integer 0))) (.or (.eq (.var 2) tIdInt) (.obsEq .data tIdInt (.var 1))))

/-! ## 切れ目 `c > 0` -/

private def tThree : Term := .app f (mk [.tvar 0, .tvar 1, .tvar 2] (.tvar 2) none [.tvar 1]) []

-- `c = 1`、`ts = [tvar 0]`: `tvar 0` は残り、`tvar 1` には `tvar 0` を 1 だけずらした `tvar 1` を置き（二重にずらさない）、
-- `tvar 2` は番号を 1 減らす。
#guard sigsT (tThree.substTypeAt 1 [.tvar 0]) == [mk [.tvar 0, .tvar 1, .tvar 1] (.tvar 1) none [.tvar 1]]
-- `c = 1`、`ts = [Integer]`: `tvar 1` だけを Integer にする。
#guard sigsT (tThree.substTypeAt 1 [eInt]) ==
  [mk [.tvar 0, .fixed .integer, .tvar 1] (.tvar 1) none [.fixed .integer]]
-- ずらし: `c = 1` から先を 2 だけ増やす。
#guard sigsT (tThree.shiftTypes 2 1) == [mk [.tvar 0, .tvar 3, .tvar 4] (.tvar 4) none [.tvar 3]]
-- ずらしてから同じ切れ目で代入すると元に戻る。
#guard sigsT ((tThree.shiftTypes 2 1).substTypeAt 1 [eInt, eBool]) == sigsT tThree
example : (tThree.shiftTypes 2 1).substTypeAt 1 [eInt, eBool] = tThree :=
  Term.substTypeAt_shiftTypes 1 [eInt, eBool] tThree
-- 空の列の代入は項を変えない。
#guard sigsT (tNest.substTypeAt 1 []) == sigsT tNest

/-! ## 値の置換との可換 -/

/-- 番号 0 に、記号の適用の項を返す置換の環境。 -/
private def ν0 : ObservationEnv := fun i => if i = 0 then some tId else some (.var i)
private def pv : Pred := .eq (.var 0) (.app g (mk [.tvar 0] (.fixed .integer) none []) [some (.var 1)])

-- 置換の環境の項にも代入すると、値の置換と代入は可換である。
example : predBind (ν0.mapSigs (SymbolSig.substTypeAt 0 [eInt])) (pv.substTypeAt 0 [eInt]) =
    (predBind ν0 pv).substTypeAt 0 [eInt] :=
  Pred.predBind_substTypeAt 0 [eInt] ν0 pv
#guard sigsP (predBind (ν0.mapSigs (SymbolSig.substTypeAt 0 [eInt])) (pv.substTypeAt 0 [eInt])) ==
  sigsP ((predBind ν0 pv).substTypeAt 0 [eInt])
-- 置換される側だけに代入すると、置換の環境が返す項の署名は代入されずに残り、可換でない。
#guard sigsP (predBind ν0 (pv.substTypeAt 0 [eInt])) != sigsP ((predBind ν0 pv).substTypeAt 0 [eInt])
#guard sigsP (predBind ν0 (pv.substTypeAt 0 [eInt])) ==
  [sigId, mk [.fixed .integer] (.fixed .integer) none []]

end Benitoite.Release.Refinement.TermTypeSubstExamples
