import Benitoite.Exchange.CanonicalNames
import Benitoite.Release.Refinement.StandardHeadTailContracts
import Benitoite.Release.Refinement.Finite

/-! # 篩の述語の名前の写しの例

処理系が内部名で書き出した `List.tail` の結果型の篩の述語は、同じ入力の宣言から決まる名前の対応で写すと、
標準表の `List.tail` の署名の述語と一致する（設計書 07-04「Scope of the formalization with refinements」）。欄の参照の所属の data の名前も写し、
値としての文字列は写さない。 -/
namespace Benitoite.Exchange.CanonicalNamesExamples
open Benitoite.Release.Refinement

/-- `Option` を内部名 `data:199`、構成子を `ctor:Some`・`ctor:None` で書き出した入力から決まる対応。 -/
def tailNames : CanonicalNames :=
  { dataNames := [("data:199", "Option")]
    constructorNames := [("ctor:None", "Option.None"), ("ctor:Some", "Option.Some")] }

/-- 内部名で書いた `Some` の欄の参照。 -/
def internalSomeField : FieldRef := ⟨"data:199", "ctor:Some", 0, .list⟩

/-- 内部名で書いた `List.tail` の結果型の篩の述語（標準表の `StandardHeadTail.tailPredicate` と同じ形）。 -/
def internalTailPredicate (result xs : Term) : Pred :=
  .and (.or (.not (.constructorIs result "ctor:None")) (.eq (.measure .listLength xs) (.integer 0)))
    (.or (.not (.constructorIs result "ctor:Some"))
      (.eq (.measure .listLength (.field internalSomeField result))
        (.add (.measure .listLength xs) (.integer (-1)))))

/-- 欄の参照は、所属の data と構成子の両方を標準の名前へ写す。 -/
theorem internalSomeField_renamed : tailNames.fieldRef internalSomeField = StandardHeadTail.someField := rfl

/-- 内部名の `List.tail` の篩の述語は、写すと標準表の `List.tail` の署名の述語に一致する。 -/
theorem tail_predicate_renamed :
    tailNames.pred (internalTailPredicate (.var 0) (.var 1)) = StandardHeadTail.tailPredicate (.var 0) (.var 1) :=
  rfl

/-- 値としての文字列は、data の内部名と同じ綴りでも写さない。 -/
theorem string_value_kept :
    tailNames.pred (.eq (.string "data:199") (.field internalSomeField (.var 0))) =
      .eq (.string "data:199") (.field StandardHeadTail.someField (.var 0)) :=
  rfl

/-! ## JSON の写しに通した署名の一致

名前の写しの全体（`CanonicalNames.json`）と JSON の変換は部分関数なので、等式を定理にできない。小さな交換の値を
既定ビルドの中で評価して確かめる（`#guard`。一致しなければビルドが失敗する）。 -/

/-- 組込みの表の行の形（名前・引数の型・結果型）に置いた署名。名前の写しは表全体と同じ文脈で働く。 -/
def tailRow (params : List Benitoite.Exchange.Ty) (ret : Benitoite.Exchange.Ty) : Lean.Json :=
  Lean.Json.mkObj [("prims", Lean.Json.arr #[Lean.Json.mkObj
    [("name", Lean.toJson "List.tail"), ("params", Lean.toJson params), ("ret", Lean.toJson ret)]])]

/-- 内部名で書き出した `List.tail` の引数の型。 -/
def tailParams : List Benitoite.Exchange.Ty := [.list (.tvar 0)]

/-- 内部名で書き出した `List.tail` の結果型（篩付きの `Option`）。 -/
def internalTailRet : Benitoite.Exchange.Ty :=
  .refined (.data "data:199" [.list (.tvar 0)]) (internalTailPredicate (.var 0) (.var 1))

/-- 標準表の `List.tail` の結果型（`StandardHeadTail.tailSignature` の結果型）を交換の型で書いたもの。 -/
def standardTailRet : Benitoite.Exchange.Ty :=
  .refined (.data "Option" [.list (.tvar 0)]) (StandardHeadTail.tailPredicate (.var 0) (.var 1))

-- 内部名の署名を JSON の写しに通すと、標準の署名の JSON と一致する。
#guard tailNames.json (tailRow tailParams internalTailRet) == tailRow tailParams standardTailRet

-- JSON の写しでも、値としての文字列 `"data:199"` は写さず、同じ述語の欄の参照は写す。
#guard tailNames.json (tailRow [] (.refined (.base "Integer")
    (.eq (.string "data:199") (.field internalSomeField (.var 0))))) ==
  tailRow [] (.refined (.base "Integer") (.eq (.string "data:199") (.field StandardHeadTail.someField (.var 0))))

-- 写す前の内部名の署名は標準の署名と一致しない（上の一致が写しによることの対照）。
#guard !(tailRow tailParams internalTailRet == tailRow tailParams standardTailRet)

/-! ## 署名の型引数の列の交換

型引数の列（`SymbolSig.typeArgs`）が空の署名は、欄 `typeArgs` を持たない今の交換の形のまま書き出し、その形を読むと
型引数の列は空になる。比べる文字列は、標準のカタログ（`standard/catalog.json`）が書く `regexPatternSig` の署名である。 -/

private def regexPatternSigJson : String :=
  "{\"arguments\":[{\"fixed\":{\"s\":\"string\"}}],\"result\":{\"fixed\":{\"s\":\"boolean\"}},\"resultData\":null}"
private def withTypeArgs (ts : List SortSlot) : SymbolSig := { regexPatternSig with typeArgs := ts }

#guard regexPatternSig.typeArgs = []
#guard (Lean.toJson regexPatternSig).compress == regexPatternSigJson
#guard match (Lean.Json.parse regexPatternSigJson >>= Lean.fromJson? : Except String SymbolSig) with
  | .ok sig => sig == regexPatternSig
  | .error _ => false
-- 型引数の列が空でなければ欄を足し、読み直すと同じ署名になる。
#guard (Lean.toJson (withTypeArgs [.fixed .integer])).compress != regexPatternSigJson
#guard match (Lean.fromJson? (Lean.toJson (withTypeArgs [.fixed .integer, .tvar 0])) : Except String SymbolSig) with
  | .ok sig => sig == withTypeArgs [.fixed .integer, .tvar 0]
  | .error _ => false
-- 型引数だけが違う二つの署名は、等しくなく、符号も違う。
#guard withTypeArgs [.fixed .integer] != withTypeArgs [.fixed .boolean]
#guard code (withTypeArgs [.fixed .integer]) != code (withTypeArgs [.fixed .boolean])
#guard code (withTypeArgs []) != code (withTypeArgs [.fixed .integer])
-- 欄 `typeArgs` の値が列でないもの（`null`・数）と、知らない sort の位置のタグを含む列は、読み取りが失敗する。
-- 空の列と、知っているタグの列は読む。
private def readsSig (s : String) : Bool :=
  match (Lean.Json.parse s >>= Lean.fromJson? : Except String SymbolSig) with
  | .ok _ => true
  | .error _ => false
private def sigJsonWithTypeArgs (typeArgs : String) : String :=
  "{\"arguments\":[{\"fixed\":{\"s\":\"string\"}}],\"result\":{\"fixed\":{\"s\":\"boolean\"}},\"resultData\":null," ++
    "\"typeArgs\":" ++ typeArgs ++ "}"
#guard !readsSig (sigJsonWithTypeArgs "null")
#guard !readsSig (sigJsonWithTypeArgs "0")
#guard !readsSig (sigJsonWithTypeArgs "[{\"unknownSlot\":{}}]")
#guard !readsSig (sigJsonWithTypeArgs "[{\"fixed\":{\"s\":\"string\"}},{\"unknownSlot\":{}}]")
#guard readsSig (sigJsonWithTypeArgs "[]")
#guard readsSig (sigJsonWithTypeArgs "[{\"tvar\":{\"index\":0}}]")
#guard match (Lean.Json.parse (sigJsonWithTypeArgs "[{\"tvar\":{\"index\":0}}]") >>= Lean.fromJson? :
    Except String SymbolSig) with
  | .ok sig => sig == withTypeArgs [.tvar 0]
  | .error _ => false
-- 列の要素が `null` のもの（交換の `SortSlot` は観測の無い位置を文字列 `"unobserved"` で書き、`null` で書かない）と、
-- 知っているタグの中身が不正なもの（負の番号、知らない sort の名前）も、読み取りが失敗する。
#guard (Lean.toJson SortSlot.unobserved).compress == "\"unobserved\""
#guard !readsSig (sigJsonWithTypeArgs "[null]")
#guard !readsSig (sigJsonWithTypeArgs "[{\"tvar\":{\"index\":-1}}]")
#guard !readsSig (sigJsonWithTypeArgs "[{\"fixed\":{\"s\":\"unknownSort\"}}]")
-- 観測の無い位置・型変数・固定の Decimal を混ぜた列は、文字列に書き出して読み直すと同じ署名になる。
#guard match (Lean.Json.parse (Lean.toJson (withTypeArgs [.unobserved, .tvar 0, .fixed .decimal])).compress >>=
    Lean.fromJson? : Except String SymbolSig) with
  | .ok sig => sig == withTypeArgs [.unobserved, .tvar 0, .fixed .decimal]
  | .error _ => false
-- 汎用の JSON の読み書きは、空の列、`[.fixed .integer]`、`[.unobserved]` でも、文字列に書き出して読み直すと同じ署名に
-- なる。`[.unobserved]` は欄を持ち、空の列と同じ JSON にならず、読み直しても空の列にならない。
private def roundTrips (ts : List SortSlot) : Bool :=
  match (Lean.Json.parse (Lean.toJson (withTypeArgs ts)).compress >>= Lean.fromJson? : Except String SymbolSig) with
  | .ok sig => sig == withTypeArgs ts
  | .error _ => false
#guard roundTrips []
#guard roundTrips [.fixed .integer]
#guard roundTrips [.unobserved]
#guard roundTrips [.unobserved, .tvar 0, .fixed .decimal]
#guard (Lean.toJson (withTypeArgs [])).compress == regexPatternSigJson
#guard (Lean.toJson (withTypeArgs [.unobserved])).compress != regexPatternSigJson
#guard match (Lean.Json.parse (Lean.toJson (withTypeArgs [.unobserved])).compress >>= Lean.fromJson? :
    Except String SymbolSig) with
  | .ok sig => sig.typeArgs != []
  | .error _ => false

/-! ## 署名の符号の大小

署名の符号の大小は、篩型の比較（`tyCompareWith` の篩型の場合が読む述語の木の `.nat` の葉）と、効果の Fail の列の
並べ替え（`Eff.normWith`）が読む。型引数の列が空の署名どうしの符号の大小は、三つの欄（引数・結果・結果の data）
だけから作る符号の大小と同じである。`threeFieldCode` は、型引数の欄を足す前の署名の符号の定義を写したもの、
`nestedCode` は、結果の data の符号の内側で型引数の列を組にする形（対照）である。 -/

private def threeFieldCode (sig : SymbolSig) : Nat :=
  Benitoite.Release.Order.natPair (code sig.arguments) (Benitoite.Release.Order.natPair (code sig.result)
    (code (sig.resultData.map fun (d, as) => Benitoite.Release.Order.natPair (code d) (code as))))
private def nestedCode (sig : SymbolSig) : Nat :=
  Benitoite.Release.Order.natPair (code sig.arguments) (Benitoite.Release.Order.natPair (code sig.result)
    (Benitoite.Release.Order.natPair (code (sig.resultData.map fun (d, as) =>
      Benitoite.Release.Order.natPair (code d) (code as))) (code sig.typeArgs)))
/-- 符号の大小が三つの欄だけの符号の大小と同じ。 -/
private def sameOrder (a b : SymbolSig) : Bool :=
  compare (code a) (code b) == compare (threeFieldCode a) (threeFieldCode b)

private def dataSigA : SymbolSig :=
  { arguments := [.fixed .list], result := .fixed .data, resultData := some ("A", .nil) }
private def dataSigB : SymbolSig :=
  { arguments := [.fixed .integer], result := .fixed .data, resultData := some ("B", .nil) }

/-- 二番目の成分を 0 に固定した組の符号は、一番目の成分について狭義の単調である。 -/
theorem natPair_zero_strictMono {a b : Nat} (h : a < b) :
    Benitoite.Release.Order.natPair a 0 < Benitoite.Release.Order.natPair b 0 := by
  show (a + 0) * (a + 0 + 1) / 2 + a < (b + 0) * (b + 0 + 1) / 2 + b
  simp only [Nat.add_zero]
  have h1 : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.succ_le_succ (Nat.le_of_lt h))
  have h2 : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := Nat.div_le_div_right h1
  omega

-- 結果の data を持つ二つの署名: 三つの欄の符号では A が大きい。新しい符号でも A が大きい。
#guard threeFieldCode dataSigA > threeFieldCode dataSigB
#guard code dataSigA > code dataSigB
#guard sameOrder dataSigA dataSigB && sameOrder dataSigB dataSigA
-- 結果の data の内側で型引数を組にする形では、大小が入れ替わる（上の例が大小の保存を照らすことの対照）。
#guard nestedCode dataSigA < nestedCode dataSigB
-- 結果の data を持たない署名どうし、持つものと持たないものの組でも、大小は同じ。
#guard sameOrder regexPatternSig regexMatchSig && sameOrder regexMatchSig regexPatternSig
#guard sameOrder regexPatternSig listSliceSig && sameOrder listSliceSig regexMatchSig
#guard sameOrder dataSigA regexPatternSig && sameOrder regexPatternSig dataSigA
#guard sameOrder dataSigB listSliceSig && sameOrder listSliceSig dataSigB
#guard sameOrder dataSigA dataSigA
#guard compare (threeFieldCode regexPatternSig) (threeFieldCode dataSigB) != .eq

/-- 署名以外の部分を同じにした、比較器の検査用の篩型。項の型付けはここでは検査しない。 -/
private def appRefined (sig : SymbolSig) : Benitoite.Release.Refinement.Ty :=
  .refined (.base .integer) (.eq (.app (.defined "f") sig []) (.integer 0))

-- 篩型の比較は、三つの欄の符号の大小（A が大きい）に従う。
#guard Benitoite.Release.Refinement.tyCompareWith [] (appRefined dataSigA) (appRefined dataSigB) == .gt
#guard Benitoite.Release.Refinement.tyCompareWith [] (appRefined dataSigB) (appRefined dataSigA) == .lt
-- Fail の列を並べ替えた順は、入力の順によらず B、A の順（三つの欄の符号の大小による順）。
private def failOrder (fs : List Benitoite.Release.Refinement.Ty) : Bool :=
  match Benitoite.Release.Refinement.Eff.normWith [] (.mk (fun _ => false) fs) with
  | .mk _ [x, y] =>
      Benitoite.Release.Refinement.tyCompareWith [] x
          (Benitoite.Release.Refinement.Ty.normWith [] (appRefined dataSigB)) == .eq &&
        Benitoite.Release.Refinement.tyCompareWith [] y
          (Benitoite.Release.Refinement.Ty.normWith [] (appRefined dataSigA)) == .eq
  | _ => false
#guard failOrder [appRefined dataSigA, appRefined dataSigB]
#guard failOrder [appRefined dataSigB, appRefined dataSigA]

end Benitoite.Exchange.CanonicalNamesExamples
