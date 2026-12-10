# 型付き Fail と操作辞書の独立入力

型付きFail、NoFailの行、操作と節の辞書を5形式・6つの入口で検査する。corpusの期待コアは手書きであり、Leanの脱糖やRustの書き出しを使って生成しない。named-exchangeから宣言表の準備を共有し、契約の異なる七定義を持つ。新版の受理と旧版の拒否を対照する。

| 定義 | 独立して確認する内容 |
|---|---|
| fn:8 | ShowIntの実装。辞書の参照元となる実装メソッド |
| fn:101 | Fail[String]のraise。間接の呼び出しとして、関数値と引数を順に評価 |
| fn:102 | 非再開の捕捉。コアのFail節にエラー型を保持 |
| fn:103 | 固定Failと行の署名。noFail=trueを本体と独立に再計算 |
| fn:104 | 制約付き操作の直接呼び出し。辞書を値引数の前へ置く |
| fn:105 | 操作の値化。辞書を捕えるラムダの型と潜在効果 |
| fn:106 | 辞書付きの通常節。節の制約0番を操作値へ捕え、継続0番を保つ |

coverageは関数型内のFail、レコードのパターン、Characterの全域の三件、coverage-programは関数型内のFailと既存のパターン二件を持つ。Pythonの変異入力で、新欄の混入・必須欄の欠落・個数・型番号・行番号・NoFail・節の所属・異なるFailの欠落を検査する。複数Failの内部上限は読めるが、表層の単一Failの検査は別に失敗する。

```sh
python3 -B tests/test_batch2_exchange.py
```

操作と失敗の局所Rust出力は、同じコマンドに `--rust-dir ../Benitoite/target/formal-batch2-op` または `--rust-dir ../Benitoite/target/formal-batch2-failure`（隣の処理系の作業ツリーの出力） を付けて読む。このオプションはcorpus 22・table 10・網羅性 8 の5形式を必須とし、Cargoを起動しない。
