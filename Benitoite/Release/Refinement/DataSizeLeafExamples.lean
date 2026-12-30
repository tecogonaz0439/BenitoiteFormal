import Benitoite.Release.Refinement.BuiltinLogic

/-! # 値の大きさの葉の行の検査の例

核の検査 `PreparedLeaf.checkRaw` が値の大きさの葉（`BuiltinLemma.dataSize`）で受ける葉と断る葉の例である。検査は定義の
表と範囲を読まないので、空の表と空の範囲で確かめる。 -/
namespace Benitoite.Release.Refinement
namespace DataSizeLeafExample

/-- 値の大きさの葉。 -/
def leaf (k : DataSizeLeafKind) (args : List Term) (p : Pred) (refs : List Nat := []) : PreparedLeaf :=
  { predicate := p, lemma := .dataSize k, arguments := args, references := refs }

/-- 空の表と空の範囲で核の検査を通るか。 -/
def ok (l : PreparedLeaf) : Bool := PreparedLeaf.checkRaw [] .empty [] [] l

/-- `record Wrap` の欄 `inner: List[Wrap]`。 -/
def inner : FieldRef := ⟨"Wrap", "Wrap", 0, .list⟩

/-- 整数の欄。 -/
def count : FieldRef := ⟨"Wrap", "Wrap", 1, .integer⟩

def D (s : «Sort») (t : Term) : Term := DataSizeLeaf.size s t
def len (l : Term) : Term := .measure .listLength l

def fieldPred (r : FieldRef) (c : ConName) (t : Term) : Pred :=
  .or (.not (.constructorIs t c)) (.lt (D r.result (.field r t)) (D .data t))

def listAtPred (s : «Sort») (l i : Term) : Pred :=
  .or (.not (.and (.le (.integer 0) i) (.lt i (len l)))) (.lt (D s (listAtTerm s l i)) (D .list l))

def slicePred (l a b : Term) : Pred :=
  .or (.not (.and (.le (.integer 0) a) (.and (.le a b) (.and (.le b (len l)) (.lt (.add b (.neg a)) (len l))))))
    (.lt (D .list (listSliceTerm l a b)) (D .list l))

/-! ## 受ける葉 -/

#guard ok (leaf (.nonnegative .data) [.var 0] (.le (.integer 0) (D .data (.var 0))))
#guard ok (leaf (.nonnegative .list) [.var 0] (.le (.integer 0) (D .list (.var 0))))
-- 欄の射影。受け手は射影の鎖でもよい。
#guard ok (leaf (.field inner "Wrap") [.var 0] (fieldPred inner "Wrap" (.var 0)))
#guard ok (leaf (.field inner "Wrap") [.field inner (.var 0)] (fieldPred inner "Wrap" (.field inner (.var 0))))
-- リストの要素（data の要素と list の要素）。
#guard ok (leaf (.listAt .data none) [.var 0, .var 1] (listAtPred .data (.var 0) (.var 1)))
#guard ok (leaf (.listAt .list none) [.var 0, .integer 0] (listAtPred .list (.var 0) (.integer 0)))
-- 結果の data を持つ要素の取り出し（結果の sort が data の署名は整形式）。
#guard ok (leaf (.listAt .data (some ("Box", .nil))) [.var 0, .var 1]
  (.or (.not (.and (.le (.integer 0) (.var 1)) (.lt (.var 1) (len (.var 0)))))
    (.lt (D .data (listAtTerm .data (.var 0) (.var 1) (some ("Box", .nil)))) (D .list (.var 0)))))
-- リストのパターン `[first, ..rest]` の残り `listSlice(l, 1, List.length(l) + 0)`。
#guard ok (leaf .listSlice [.var 0, .integer 1, .add (len (.var 0)) (.integer 0)]
  (slicePred (.var 0) (.integer 1) (.add (len (.var 0)) (.integer 0))))

/-! ## 断る葉 -/

-- data と list のほかの sort の大きさ。
#guard !ok (leaf (.nonnegative .integer) [.var 0] (.le (.integer 0) (D .integer (.var 0))))
-- 欄の結果の sort が data と list のほか。
#guard !ok (leaf (.field count "Wrap") [.var 0] (fieldPred count "Wrap" (.var 0)))
-- 名前の空な構成子（data の既定値の名前）。
#guard !ok (leaf (.field inner "") [.var 0] (fieldPred inner "" (.var 0)))
-- 参照を持つ葉。
#guard !ok (leaf (.nonnegative .data) [.var 0] (.le (.integer 0) (D .data (.var 0))) [0])
-- 引数の数が合わない葉。
#guard !ok (leaf (.nonnegative .data) [.var 0, .var 1] (.le (.integer 0) (D .data (.var 0))))
-- 整形式でない署名の要素の取り出し（結果の sort が list で、結果の data を持つ）。
#guard !ok (leaf (.listAt .list (some ("Box", .nil))) [.var 0, .var 1]
  (.or (.not (.and (.le (.integer 0) (.var 1)) (.lt (.var 1) (len (.var 0)))))
    (.lt (D .list (listAtTerm .list (.var 0) (.var 1) (some ("Box", .nil)))) (D .list (.var 0)))))
-- 行の sort と述語の sort が食い違う葉。
#guard !ok (leaf (.listAt .list none) [.var 0, .var 1] (listAtPred .data (.var 0) (.var 1)))
-- 真の部分列の条件 `b - a < List.length(l)` の無い前件（`listSlice(l, 0, List.length(l))` は元のリストと同じ大きさ）。
#guard !ok (leaf .listSlice [.var 0, .integer 0, len (.var 0)]
  (.or (.not (.and (.le (.integer 0) (.integer 0)) (.and (.le (.integer 0) (len (.var 0)))
      (.le (len (.var 0)) (len (.var 0))))))
    (.lt (D .list (listSliceTerm (.var 0) (.integer 0) (len (.var 0)))) (D .list (.var 0)))))
-- 前件を外した欄の射影の葉（受け手が構成子 `Wrap` の値でないと、射影の既定値と受け手の大きさはどちらも 0 になりうる）。
#guard !ok (leaf (.field inner "Wrap") [.var 0] (.lt (D .list (.field inner (.var 0))) (D .data (.var 0))))

/-- 受ける葉は、どの記号の意味・置換・環境でも成り立つ。 -/
example (ι : SymbolModel) (η : ObservationEnvModel) (ν : ObservationEnv) :
    (predBind ν (fieldPred inner "Wrap" (.var 0))).interpret ι η = true :=
  DataSizeLeaf.check_sound (k := .field inner "Wrap") (l := leaf (.field inner "Wrap") [.var 0]
    (fieldPred inner "Wrap" (.var 0))) (by decide) ν

end DataSizeLeafExample
end Benitoite.Release.Refinement
