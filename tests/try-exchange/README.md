# try の処置の交換形式の独立入力

corpus 21 の `corpus20.json` と table 10、網羅性 8 を6つの入口へ渡す。ファイル名の `20` は現在の版を表さない。旧 `corpus.json` の独立した期待コアを基に、標準参照をカタログの鍵に合わせる。`test_try_exchange.py` は共通の CLI 呼び出しを `test_named_exchange.py` と共有する。`scripts/check-formal.sh` からも実行する。

| 定義 | 確かめる契約 |
|---|---|
| fn:0〜3 | Result/Option の die と説明の有無。入力一回、失敗側の説明・表示・exit の順、局所参照の移動 |
| fn:4〜7 | Result/Option の裸／明示 return が同じ表層の規則へ写る。Show の制約は不要 |
| fn:8 | 説明の中の lambda と、その宣言した効果 A を保持する。lambda の値を作る説明自体は純粋 |
| fn:9 | `impl:7` は標準の `Show[Integer]` を指す。標準参照には `Trait.Show`・`Trait.Show.show`・`Process.exit` の鍵を使う。局所パラメータ `show`・`exit` の綴りによる取り違えを検査する |
| fn:10 | 入力と説明の lambda を辿り、その宣言した効果を入力 B・説明 A の順で保持する |

型検査に必要な Show のメソッドと exit の型・効果はカタログから取得する。stdlib の実装参照には、実装とそのメソッドの本体鍵を載せる。`Result` と `Option` の二分岐に対する閉じた網羅性も同じ型表で検査する。二つの網羅性入口にはそれぞれ二件の独立入力を渡す。

処置はタグで区別する。裸は `tryResult`/`tryOption`、明示 return は `tryResultReturn`/`tryOptionReturn`、die は `tryResultDie`/`tryOptionDie` である。die は `ty`・構成子・`inner`・`exit`・`message`、Result はさらに `dict`・`showMethod` を必須とする。`message: null` と空文字列の説明は異なる。新しいタグを corpus 8/9 へ混ぜた入力、必須欄欠落、別の処置用の欄は拒否する。

Rust の lib の検査は cfg(test) の共通 parser の入口から型検査・脱糖した Result/Option の Die を、独立した規則試験用の `corpus.json` の表層と期待コアに照合する。標準のクラス・メソッド・exit の識別名は、解決済みの標準束縛番号と組み込みの表に照合する。本番 parser からの一貫した比較は、Die の本番受理後に行う。

```sh
python3 -I tests/test_try_exchange.py
```
