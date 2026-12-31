import Benitoite.Release.Refinement.Surface.RulesTyping
import Benitoite.Release.Refinement.Surface.RulesLegacy


/-!
# 篩付きの型の表層の型付けの規則

`HasTypeQ D B op Q Δ C Γ Φ R p e a ε` は、宣言の表 D、組み込みの表 B、演算子の表 op、NoFail の文脈 Q、構築器の文脈 Δ、
型パラメータの文脈 C、値の文脈 Γ、事実の列 Φ、最も内側の戻り値型 R、位置 p のもとで、式 e が型 a と効果 ε を持つという
判断である（設計書 01-12「Elaborated surface syntax and surface typing」）。型の推論ではなく、構文に付いた情報を検査する。

型の宣言の照合（宣言済み・kind・部分型・パターン・網羅性）は、宣言の表から作る核のプログラム `D.core` で行う。部分型は
`Ty.LeQ`、効果の包含は一原子の被覆 `Eff.Covers` で比べる。名前付き関数・組み込みの関数・操作の参照は依存列の型を持ち、
呼出しは、各実引数を書いた順に元の文脈で型付け、脱糖が束縛する変数の文脈で依存列を変数の列に沿って照合し、結果型を
束縛を含まない型へ部分型で戻す。分岐は、条件の値を束縛した文脈で条件の真偽から導ける事実を、各枝の事実の列に加えてよい。
-/
