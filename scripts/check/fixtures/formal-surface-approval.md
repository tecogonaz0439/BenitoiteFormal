# 表層比較の期待の登録

2026-11-29、設計者は J-K10-4 の五群 107 件を質問票の推奨どおり登録すると決めた。Rust 診断による拒否は 81 件である。Rust が受理する 26 件は manifest または入口の期待に登録し、この台帳の例外には加えない。Lean の現行終端を見ていない正例 17 件で拒否が出た場合は、Rust の受理に対する P1 の不一致として処置する。

既承認の 53 行は J-R60-11 の案 A に従い、判定と承認を保ったまま共有証拠の指紋だけを再固定する。過去の期待の台帳は変更しない。

2026-12-04、設計者は、処理系の `2eb40f0ea` で移行の説明が変わった `crates/benitoite/testdata/packages/older-language.diag.json` の 1 個について、J-R60-11 の案 A と同じく、判定（`rustDiagnostic`、E0908、位置 66〜73）と承認を保ったまま指紋だけを再固定すると決めた。変わったのは E0908 の 0.0.14 の note と help の文で、診断の `code` と位置は変わっていない。

2026-12-07、設計者は、値引数を持つ型の入力を入力表へ加えることに伴い、二つを決めた。処理系が E0402 で拒む 7 入力を、`comparison` を `excluded`、`reason` を `rustDiagnostic` とする行としてこの台帳に登録し、承認はこの台帳に置く。`routing-manifest.json` を証拠に持つ 35 行と `exchange-manifest.json` を証拠に持つ 24 行は、判定と承認を保ったまま、証拠の大きさと SHA-256 だけを新しい入力表に付け直す。

2026-12-09、設計者は三つを決めた。第一に、処理系で golden の programs が加わった `routing-manifest.json` を証拠に持つ 35 行と、0.0.15 で版の文字列が変わった `crates/benitoite-cli/testdata/packages/` の診断のファイル 5 個（`dependency-settings`・`hash-mismatch`・`newer-config`・`newer-language`・`older-language`）を証拠に持つ 5 行は、J-R60-11 の案 A と同じく、判定と承認を保ったまま、証拠の大きさと SHA-256 だけを付け直す。診断の `code` と位置は変わっていない。第二に、処理系の 0.0.14 までの改造の記録は 0.0.15 から公開していないので、その記録を指す証拠 7 個を外す。golden の 4 行（`refinement-syntax-s3-predicate-accepted`・`s4-deciders-accepted`・`s8-range-parameter-accepted`・`s9-range-uses-accepted`）には、ほかの証拠が残る。`budget-whole-inner` の 1 行は、入力を作る形式化の `scripts/check/generate-budget.py` と、処理系の期待を置く `crates/benitoite-cli/tests/desugar_export/at-entry/cases.json` を証拠にする。観測した結果の証拠は、次の部分の全比較で作り直す。第三に、同じ記録の承認の文書を指していた 443 行（2026-11-25 の取りまとめと独立のレビューの承認 442 行、2026-11-26 の設計者の承認 1 行）は、承認の日付と承認者を保ったまま、承認の参照をこの台帳に付け替える。
