import Benitoite.Release.Refinement.Certificate

/-! # 利用者の関数の定義を読む葉を使う証明書の例

核の検査の入口 `CertificateKernel.check` に、利用者の関数の定義を読む葉（`BuiltinLemma.reflect`）を `builtin` で置いた
証明書を通す例と、葉の検査器が断る葉を置いた証明書を断る例である。断る例は、同じ形の証明書が通る対と並べる。葉の
一つが断られると、証明書の全体が断られる。

- 算術と合同の等式の共有: 事実 `p <= q`・`q <= p`・`isPort(p) = true` から `isPort(q) = true`。整数の等しさ `p = q` は
  証明書の線形の反証で示し、合同の葉 `appCongr` の前件に使う。新しい証明書の構成子は要らない。
- `List.isEmpty` の結果の篩と else の枝の事実から、リストが空でないこと（利用者の関数の葉を使わない）。
- 断る葉: 浮動小数点の `compare … eq` を前件に使う合同、範囲の外の関数の結果の篩、sort の合わない引数、表の観測を
  持たない位置を読む引数、範囲の主張の型の合わない多相の関数の結果の篩。 -/
namespace Benitoite.Release.Refinement
namespace CertificateReflectExamples

open BuiltinSchema (implies)

def int : Ty := .base .integer
def row (sig : SymbolSig) (tparams : Nat) (params : List Ty) (ret : Ty) (clauses : List LogicClause)
    (resRef : Pred := .truth) : LogicDef :=
  { sig := sig, tparams := tparams, params := params, ret := ret, argumentRefinements := [], evalGuard := .truth,
    resultRefinement := resRef, clauses := clauses, component := 0, measure := .metric (.integer 0), obligations := [] }
def app (f : FunName) (sig : SymbolSig) (xs : List (Option Term)) : Term := .app (.defined f) sig xs
def tt : Term := .boolean true
def eqB (a b : Term) : Pred := .compare .boolean .eq a b
/-- 係数が全て 0 で上界が負の線形の式（鍵の表の長さ `n`）。 -/
def zero (n : Nat) : Linear := ⟨List.replicate n 0, -1⟩

/-! ## 算術と合同の等式の共有 -/

-- `isPort(x: Integer) -> Boolean`。`p` は変数 1、`q` は変数 0。
def p : Term := .var 1
def q : Term := .var 0
def bSig : SymbolSig := ⟨[.fixed .integer], .fixed .boolean, none, []⟩
def portTable : LogicDefs := [("isPort", row bSig 0 [int] (.base .boolean) [⟨.truth, .boolean true⟩])]
def intSorts : List SortSlot := [.fixed .integer, .fixed .integer]
def fp : Term := app "isPort" bSig [some p]
def fq : Term := app "isPort" bSig [some q]
def sharePremises : List Pred := [.le p q, .le q p, eqB fp tt]
def shareGoal : Pred := eqB fq tt

/-- 合同の葉: `not (p = q) or isPort(p) = isPort(q)`。 -/
def congLeaf : PreparedLeaf := ⟨implies (.eq p q) (eqB fp fq), .reflect (.appCongr "isPort" []), [fp, fq], []⟩

/-- 事実を四つ積み、合同の葉を足して場合に分ける。左は `p = q` の否定の二つの狭義の不等式を線形の結合で閉じ、右は
等号の対称と推移で `isPort(q) = true` を出して否定の目標と閉じる。鍵の表の長さは 6。 -/
def shareCert : Certificate :=
  let leafSymm : PreparedLeaf := ⟨BuiltinSchema.scalarOrder .boolean .eqSymm fp fq fp, .scalarOrder, [fp, fq, fp], []⟩
  let leafTrans : PreparedLeaf := ⟨BuiltinSchema.scalarOrder .boolean .eqTrans fq fp tt, .scalarOrder, [fq, fp, tt], []⟩
  .refute (.consume (.consume (.consume (.consume (.consume (.consume (.consume (.builtin congLeaf (.cases
    (.cases (.consume (.derive (.combine [(1,1),(4,1)] (zero 6)) (.closeLinear 5)))
            (.consume (.derive (.combine [(0,1),(4,1)] (zero 6)) (.closeLinear 5))))
    (.consume (.builtin leafSymm (.cases (.consume (.closeAtom 4 5))
      (.consume (.builtin leafTrans (.cases
        (.cases (.consume (.closeAtom 5 6)) (.consume (.closeAtom 2 6)))
        (.consume (.closeAtom 6 3)))))))))))))))))

theorem share_checked :
    CertificateKernel.check portTable .empty intSorts (Pred.ofConjuncts sharePremises) shareGoal shareCert = true := by
  decide

theorem share_entails : Entails portTable .empty intSorts [Pred.ofConjuncts sharePremises] shareGoal :=
  Entails.checked share_checked (.hyp List.mem_cons_self)

-- 空の表では合同の葉を引けないので断る。
#guard !CertificateKernel.check [] .empty intSorts (Pred.ofConjuncts sharePremises) shareGoal shareCert
-- `q <= p` の無い前提では、`p = q` の否定の一つの枝が閉じない。
#guard !CertificateKernel.check portTable .empty intSorts (Pred.ofConjuncts [.le p q, .le p q, eqB fp tt]) shareGoal
  shareCert
-- `q` の位置が観測を持たない表では、合同の葉の述語が観測の無い変数を読むので断る。整数の位置の前件 `p = q` の検査は
-- 表を読まず、ほかの段も表の観測を見ないので、断るのは葉の述語の読む変数の検査だけである。
#guard !CertificateKernel.check portTable .empty [.unobserved, .fixed .integer] (Pred.ofConjuncts sharePremises)
  shareGoal shareCert

/-! ## `List.isEmpty` の結果と else の枝の事実 -/

-- `r` は `List.isEmpty(xs)` の結果（変数 1）、`xs` は変数 0。
def r : Term := .var 1
def xs : Term := .var 0
def len : Term := .measure .listLength xs
def isEmptyFact : Pred :=
  .or (.and (eqB r tt) (.eq len (.integer 0))) (.and (.not (eqB r tt)) (.not (.eq len (.integer 0))))
def emptySorts : List SortSlot := [.fixed .boolean, .fixed .list]

/-- 結果の篩の選言を分ける。左は `r = true` と枝の事実を閉じ、右は長さが 0 でないことの二つの枝を、長さの非負と否定の
目標で閉じる。鍵の表の長さは 4。 -/
def emptyCert : Certificate :=
  let nn : PreparedLeaf := ⟨.le (.integer 0) len, .measureNonnegative, [xs], []⟩
  .refute (.consume (.consume (.cases
    (.consume (.consume (.consume (.consume (.consume (.consume (.closeAtom 0 3)))))))
    (.consume (.consume (.cases
      (.consume (.builtin nn (.consume (.derive (.combine [(1,1),(2,1)] (zero 4)) (.closeLinear 3)))))
      (.consume (.consume (.consume (.derive (.combine [(1,1),(3,1)] (zero 4)) (.closeLinear 4)))))))))))

#guard CertificateKernel.check [] .empty emptySorts (Pred.ofConjuncts [isEmptyFact, .not (eqB r tt)])
  (.lt (.integer 0) len) emptyCert
-- 枝の事実の無い前提では断る。
#guard !CertificateKernel.check [] .empty emptySorts isEmptyFact (.lt (.integer 0) len) emptyCert

/-! ## 断る葉 -/

-- 浮動小数点の引数の合同: `isSmall(x: Float64) -> Boolean`。前件の `obsEq` は受け、`compare … eq`（NaN で反射的で
-- ない）は断る。
def fSig : SymbolSig := ⟨[.fixed .float64], .fixed .boolean, none, []⟩
def smallTable : LogicDefs := [("isSmall", row fSig 0 [.base .float] (.base .boolean) [⟨.truth, .boolean true⟩])]
def floatSorts : List SortSlot := [.fixed .float64, .fixed .float64]
def gp : Term := app "isSmall" fSig [some p]
def gq : Term := app "isSmall" fSig [some q]
def floatCert (same : Pred) : Certificate :=
  let cong : PreparedLeaf := ⟨implies same (eqB gp gq), .reflect (.appCongr "isSmall" []), [gp, gq], []⟩
  let leafSymm : PreparedLeaf := ⟨BuiltinSchema.scalarOrder .boolean .eqSymm gp gq gp, .scalarOrder, [gp, gq, gp], []⟩
  let leafTrans : PreparedLeaf := ⟨BuiltinSchema.scalarOrder .boolean .eqTrans gq gp tt, .scalarOrder, [gq, gp, tt], []⟩
  .refute (.consume (.consume (.consume (.consume (.consume (.builtin cong (.cases
    (.consume (.closeAtom 0 3))
    (.consume (.builtin leafSymm (.cases (.consume (.closeAtom 3 4))
      (.consume (.builtin leafTrans (.cases
        (.cases (.consume (.closeAtom 4 5)) (.consume (.closeAtom 1 5)))
        (.consume (.closeAtom 5 2)))))))))))))))
def obsSame : Pred := .obsEq .float64 p q
def cmpSame : Pred := .compare .float64 .eq p q
#guard CertificateKernel.check smallTable .empty floatSorts (Pred.ofConjuncts [obsSame, eqB gp tt]) (eqB gq tt)
  (floatCert obsSame)
#guard !CertificateKernel.check smallTable .empty floatSorts (Pred.ofConjuncts [cmpSame, eqB gp tt]) (eqB gq tt)
  (floatCert cmpSame)

-- 結果の篩: `pos(x: Integer) -> Integer{r | 0 <= r}`。目標 `0 <= pos(x)` を、結果の葉と否定の目標の線形の結合で示す。
-- 鍵の表の長さは 2。
def nonNeg : Pred := .le (.integer 0) (.var 0)
def iSig : SymbolSig := ⟨[.fixed .integer], .fixed .integer, none, []⟩
def posTable : LogicDefs := [("pos", row iSig 0 [int] int [⟨.truth, .integer 1⟩] nonNeg)]
def posX : Term := app "pos" iSig [some (.var 0)]
def resultCert (l : PreparedLeaf) : Certificate :=
  .refute (.consume (.consume (.consume (.builtin l (.cases (.consume (.closeLinear 0))
    (.consume (.derive (.combine [(0,1),(1,1)] (zero 2)) (.closeLinear 2))))))))
def posCert : Certificate :=
  resultCert ⟨implies .truth (.le (.integer 0) posX), .reflect (.appResult "pos" []), [posX], []⟩
#guard CertificateKernel.check posTable ⟨["pos"], none, []⟩ [.fixed .integer] .truth (.le (.integer 0) posX) posCert
-- 範囲の外の関数の結果の篩は断る。
#guard !CertificateKernel.check posTable ⟨[], none, []⟩ [.fixed .integer] .truth (.le (.integer 0) posX) posCert
-- 引数の変数の sort が仮引数の sort と合わない表では断る。
#guard !CertificateKernel.check posTable ⟨["pos"], none, []⟩ [.fixed .string] .truth (.le (.integer 0) posX) posCert
-- 引数の変数の位置が観測を持たない表では断る（葉の述語が表の観測の無い変数を読む。引数の sort の検査も同じ入力を
-- 断る）。
#guard !CertificateKernel.check posTable ⟨["pos"], none, []⟩ [.unobserved] .truth (.le (.integer 0) posX) posCert

-- 多相の関数の結果の篩: `len<T>(xs: List[T]) -> Integer{r | 0 <= r}` を型引数 `Integer` で呼ぶ。list の位置は範囲の主張を
-- 求め、主張の要素の型を一方向に照らす。
def lSig : SymbolSig := ⟨[.fixed .list], .fixed .integer, none, [.tvar 0]⟩
def lSigI : SymbolSig := lSig.substTypeAt 0 [.sort .integer]
def lenTable : LogicDefs :=
  [("len", row lSig 1 [.list (.tvar 0)] int [⟨.truth, .measure .listLength (.var 0)⟩] nonNeg)]
def lenX : Term := app "len" lSigI [some (.var 0)]
def lenCert : Certificate :=
  resultCert ⟨implies .truth (.le (.integer 0) lenX), .reflect (.appResult "len" [.sort .integer]), [lenX], []⟩
#guard CertificateKernel.check lenTable ⟨["len"], none, [(.var 0, .list (.base .integer8))]⟩ [.fixed .list] .truth
  (.le (.integer 0) lenX) lenCert
-- 主張の要素の型が型引数の型に合わなければ断る。
#guard !CertificateKernel.check lenTable ⟨["len"], none, [(.var 0, .list (.base .string))]⟩ [.fixed .list] .truth
  (.le (.integer 0) lenX) lenCert

end CertificateReflectExamples
end Benitoite.Release.Refinement
