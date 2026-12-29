import Benitoite.Release.Refinement.MathReadingExprControlCond
import Benitoite.Release.Refinement.MathReadingExprControlBind
import Benitoite.Release.Refinement.MathReadingExprControlBranch
import Benitoite.Release.Refinement.MathReadingExprControlLeaf

/-!
# 数学の読みの検査の成功から、写しの場合の列の意味へ（ブロックと制御の腕）

`MathReadingExprMeaning` の式の言明 `Surface.Expr.MathMeaningAtIn` に、ブロックの言明 `Surface.Block.MathMeaningAtIn` を
足し、制御の腕を子の言明から導く。

- 条件の事実（`Surface.cond_true_facts`・`Surface.cond_false_facts`）: 条件の写しの場合の列が条件の型の数学の意味を
  満たせば、条件の述語が真（偽）のとき、検査器が真の条件（偽の条件）を前提に検査した事実の導出の目標は局所の環境で
  成り立つ。事実の導出の数学の読みの健全性は `Surface.Check.factsEntailedAt_math_holds`。
- ブロックの案内の層（`Surface.Block.reflectCases?_mathMeaning_of_peeled`）: `B_Sub` は部分型の証明書で意味を移す
  （`Surface.Check.checkBlockAt_sub_math`）。
- 式の腕: 局所の参照（`E_Local`）、式のブロック（`E_Block`）、定数の式（`E_Const`）、条件分岐（`E_If`・`E_ElseIf`・`E_IfOnly`・`E_IfOnlyFacts`）、
  否定（`E_Not`）、末尾の戻る式（`E_ReturnTail`）、短絡の連言（`E_And`）と選言（`E_Or`。どちらも案内の子が二つの形と三つの形）。
- ブロックの腕: 空のブロック（`B_Empty`）、最後の式（`B_Last`）、束縛（`B_Bind`）、値を捨てる文（`B_Discard`）、
  文の列（`B_Seq`・`B_SeqFacts`）、束縛で終わるブロック（`B_LastBind`）、値を捨てて終わるブロック（`B_LastDiscard`）。
  束縛の続きは、型を足した文脈と、値の項を自己に置いた局所の環境と、積んだ局所の列で読む
  （`Surface.ReflectTermEnv.MathLocals.push`）。
- 定数の葉の式（文字・負の数の文字・`()`。`Surface.Expr.MathMeaningAtIn.leaf`）: 写しの値は葉の値の項であり
  （`Surface.Expr.reflectValue?_leaf_term`）、その解釈は検査の型の数学の意味を満たす（`Surface.Check.checkExprAt_leaf_mathValue`）。
- 引数の無い構成子（`E_NullCon`。`Surface.Expr.MathMeaningAtIn.nullCon`）: 写しの値は欄の無い data の値の項で、検査の型は
  その data の型である。意味の構成子の表を入力の宣言の表に取る（`cons = q.D.core.cons`）。
- 真偽値の文字の値（`Surface.Check.checkExprAt_boolLit_mathValue`）: 数学の読みの検査が通れば、真偽値の観測は検査の型の
  数学の意味を満たし、検査の型の sort は真偽値である（`Surface.Check.checkExprAt_boolLit_sort`）。sort は、部分型が
  範囲の型の sort でない sort を上の型へ保つこと（`Ty.LeQ.sort_target`）から出る。連言の三つの形の偽の値と、選言の三つの
  形の値に使う。

腕の子の言明は、事実が成り立つ全ての文脈と、条件が全て真の全ての経路での言明として受け取る（枝・右辺は事実と経路を替えて
検査し写すため）。分岐の腕は、外の経路の条件が全て真であること（`hpa`）を受け、枝の経路の条件が全て真であることを
`reflectPathWith_of_interpret` で子へ渡す。子の写しの義務の条件は、親の写しの義務の列に子の義務が含まれることから下ろす
（`ReflectSlotOut.ObligationsAll.of_sub`）。

言明と腕の結論は、閉じた型引数 `ts` を代入した検査の型の意味である（多相の本体の意味の形）。文脈の型の意味も代入した型で
読む（`ObservationEnvModel.MathCtxSubst`）。基本型は代入で変わらない（`Ty.subst_base`）。

中身は次のファイルに順に置く。

- `MathReadingExprControlCond`: 条件の事実、ブロックの言明、層、条件分岐と否定
- `MathReadingExprControlBind`: 戻る式、連言、束縛と文
- `MathReadingExprControlBranch`: 定数の式、局所の参照、条件分岐の残り、文の列、選言
- `MathReadingExprControlLeaf`: 定数の葉と引数の無い構成子
-/
