# 二引数クラスと操作辞書の独立入力

corpus 23・table 10・網羅性 8 を使う。対象は、batch2 と同じ操作辞書と型付き Fail の7定義（fn:8・101〜106）、二引数クラス・上位辞書・メソッド値と Result の4定義（fn:220〜223）である。期待コアには独立した固定値を使う。網羅性は単独3件、プログラム内2件を比較する。末尾照合の注釈は `[0,0]` である。

構築器の正例と番号・捕捉・効果の検査は [batch4 の独立入力](../batch4-exchange/README.md) が受け持つ。本入力の負例は、構築器なしの定義に旧 `refs` 欄を加えて拒否を確かめる。二引数クラスの負例は上位辞書の鍵またはエラー型だけを変える。

```sh
python3 -B tests/test_batch3_exchange.py
python3 -B exchange/desugar_export/check_batch3.py   --rust-dir ../Benitoite/target/formal-batch3/b3 --report ../Benitoite/target/formal-batch3/b3-exchange-results.json
```

実ソースの比較は `check_batch3.py` が受け持つ。入力別の定義数、表層と網羅性の件数を固定の manifest と照合し、欠落・空の定義・除外・対象外・不一致を失敗にする。構築器の実ソース5定義には batch4 の対応する期待コアを使う。比較の入口はビルド済みの実行ファイルを呼ぶ。
