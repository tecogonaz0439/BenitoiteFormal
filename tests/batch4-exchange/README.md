# 構築器の独立交換入力

corpus 23・table 10・網羅性 8を6つの入口へ渡す。期待コアはRustの書き出しやLeanの脱糖から生成していない。専用構築器のコアとLet・局所番号・評価順を手で列挙する。比較時にLetを除去する正規化は使わない。

```sh
python3 -B tests/test_batch4_exchange.py
```

既定の `lake build` で6つの入口の実行ファイルを作ってから（既定のビルドは `intervalDiff` も作る）、リポジトリの根で実行する。Cargo も LLM も起動しない。`manifest.json` は古い版（corpusVersion 17・45定義）の記録であり、今の入力（corpus 23・48定義）とは一致しない。試験は `manifest.json` を読まない。

| 入口 | ファイル | 独立入力の成功件数 |
|---|---|---|
| desugarDiff | corpus | 48定義、差分0・対象外0・除外0 |
| builtinCheck | corpus・builtins | 1入力、選んだ組込みと所有者を照合 |
| coverageDiff | coverage | 6件、燃料切れ0 |
| coverageProgramDiff | coverage-program・builtins | match 2件とbinding 1件、燃料切れ0 |
| surfaceCheck | corpus・builtins・stdlib | 1プログラム、成功 |
| surfaceCheckAll | corpus・builtins・stdlib | 47通常定義と1実装、合計48件成功、末尾の match を含む注釈の集計 [1,0]も一致 |

| 定義 | 確認する契約 |
|---|---|
| fn:8・101〜106 | 旧batch2の辞書付き操作・Fail・NoFail・節の辞書。変更なし |
| fn:201〜203 | String/List/Bytesの専用宣言、copyとlength。初期化のReference呼び出しはない |
| fn:204・216・218・219 | 通常引数を一度束縛してから専用操作。Stringのappend/appendAll、Listのラムダの潜在行、Byteのappend |
| fn:205 | ΓとΔの共有番号。専用・通常・専用の三位置で外側のbound 2 |
| fn:206・211 | ifとmatchの本体から同じ専用位置を使う。cond/scrutineeのLetの分だけ番号を移す |
| fn:207 | List要素の型変数と潜在行をkindに保持 |
| fn:208・212 | 先にcopyした通常値のlambda/部分適用への捕捉。後者は穴のLetを作らない |
| fn:209・210 | 受け取った辞書と、節のclause.depth・resume・通常値・専用位置の共有番号 |
| fn:213・214・215 | 逆順の名前付き引数、外側セルを使うhandle本体と内側セルを使う節、Fail節内の宣言 |
| fn:217 | 旧版の参照先funRefを使わず、専用lengthへ移す |
| fn:220〜223 | Monad2の上位辞書とResult/UserResult。変更なし |
| fn:301〜303 | blockの値、囲む関数へのreturn、lambda末尾のblock内return |
| fn:304・305 | Integerのmin64/max64 |
| fn:306 | 逆順の二穴。直接calleeなのでLetは0個、引数はvar 0/1 |
| fn:307・308 | 展開済みSourceLocation.LocationとLog.Recordの通常レコード |
| fn:309〜313 | Log.emit/enabled、完全なハンドラ、二操作の送り直し、処理後のConsole.Writeの残存 |
| fn:314 | cの固定式・bの穴・aの固定式のソース順。固定式のLog.enabledだけLet、最後はa/b/cへ並べ替える |
| fn:315 | 間接calleeを先に評価し、固定式の後に穴の直接値を渡す |

三つの既存coverage入力を保ち、Integer全域・二範囲の全域・一点の穴を加えた。otherは未被覆値の表示を持たず、穴の表示の期待は現在の交換の `_` である。非網羅的であることを厳密に比較する。coverage-programにはInteger全域のmatchを一つ加えた。

batch3 は構築器のない11定義と網羅性3/2件を読む。専用構築器は本入力が受け持つ。旧 fixture が模擬していた `stringLength`・`triBool`・`task` は、利用者の関数として3定義を明示した。

旧test_batch3の必須欄・未知欄・種類・通常値化・局所番号・効果・七捕捉境界・辞書と継続・定数内構築器のassertはtest_batch4へ移した。refsの必須性はkindの必須性へ、getRefの破損はkind注記の不一致へ、専用操作のStateの拒否は通常引数のAskの効果の拒否へ対応させた。refs/newRef/getRef/setRefは新版でも全て拒否する。新版の拒否理由を厳密に照合し、存在しなくなった参照先の型検査で捕捉禁止を代用しない。named-exchangeのfn:4も、穴のLet一つだけを除いた期待コアへ移した。

Pythonの変異検査はcorpus 23・table 10 の受理と旧版の拒否、旧refs、新構成子・必須欄・余分な欄、整数の範囲とInteger64の別名、block内の捕捉とlazy内return、期待コアのLet・順序・専用参照、Logの効果の隠蔽を確認する。範囲外の整数は未使用の定数・期待コアでも入口の終了2とする。型の誤りと比較不一致は終了1で区別する。

## Rustへの引き渡し

機能別の局所入力は本番 parser から5形式を書き出す。以下は入力の受け持ちである。局所比較の成功だけで全corpusの一致を主張しない。全件の版と件数は、BenitoiteFormal の `exchange/desugar_export/exchange-manifest.json` と、処理系の `crates/benitoite-cli/tests/desugar_export/routing-manifest.json` で固定し、全比較は `scripts/check-formal.sh` が受け持つ。`b3`・`g2`・`g3` は処理系の書き出しの群の名前である。

| 検査対象 | 局所入力 | 入口の割り当て |
|---|---|---|
| 整数の網羅性 | Integer全域・分割全域・一点の穴の3判定 | coverageDiffとcoverageProgramDiff。Rustの資源予算は別検査 |
| 穴と固定式の評価 | 新しい穴/固定式3定義、静的な穴/固定式/パイプ3定義 | desugarDiff・builtinCheck・surfaceCheck・surfaceCheckAll |
| 専用構築器 | 専用構築器・共有番号・辞書・継続。b3の9入力52定義、表層47件 | 6つの入口。専用構築器5定義は手書きの期待にも比較 |
| ブロック | blocksの2入力10定義、表層10件、独立Coverage1件・プログラムCoverage1件 | 6つの入口。ガードと説明は実行の順序/回数を別途検査 |
| ログ | g2の1入力10定義、表層10件、独立Coverage1件・プログラムCoverage1件 | 6つの入口。実出力の書式と位置は別のCLI検査 |
| Range の公開 API | g3の1入力8定義、表層8件、独立Coverage1件・プログラムCoverage1件 | 6つの入口。公開APIの結果を小モデルとも別途照合 |

check-formal.shは本独立入力を毎回実行し、Rustのb3/blocks/g2/g3も固定manifestで6つの入口へ渡す。旧Rust出力を新版へ黙って読み替えない。本テストの成功はJSONの読者と独立期待値の証拠であり、Rust本体の正しさ・停止性・GC・出力の一回性を証明しない。

作成時の関門: 持ち主は6つの入口である。新タグの読捨て、旧版への混入、穴の無駄なLet、共有番号の誤り、期待コアと未使用整数の範囲検査漏れ、捕捉や効果の隠蔽を検出する。既存の旧版入力には専用コアとblock、新しい穴の期待、Logの表がなく、この境界を確かめられない。既存の非構築器のassertは保ち、構築器のassertは新版へ移した。本体にテスト用の差し込み口は追加していない。入力は有限の小例で、深い再帰や大きなリストは使わない。
