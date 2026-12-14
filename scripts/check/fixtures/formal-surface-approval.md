# 表層比較の期待の登録

2026-11-25、取りまとめと独立のレビューは、表層比較（`surface-all`）の独立期待 442 行を承認した。区分と採用の規則は、golden の診断による `rustDiagnostic` / `excluded` 389 行（`.diag.json` の先頭エラーの符号と一次位置を採り、一次位置のない診断は null とする。なお、v0.0.15 で文言のみを更新した `.diag.json` 5 件の `bytes`・`sha256` 欄は更新前の由来記録として残し、証拠照合は符号と一次位置の事実一致で判定する）、整形用断片による `rustDiagnostic` / `excluded` 26 行（`formal-fragment-rejections.json` の符号と一次位置を採り、位置は BOM と CRLF を数えた元ソースの UTF-8 バイト範囲とする。`s3`・`s4`・`s8`・`s9` の 4 行の診断順は取りまとめと独立のレビューの訂正承認に従い `formal-fragment-order-approval.json` に記録し、`routing-manifest.json` の `excluded` 全件と照合する）、`noMainFile` / `excluded` 3 行（`main.bnt` のないディレクトリを入口とした場合の `NoMainFile` を採り、符号と一次位置は null とする）、`outOfScope` / `notComparable` 24 行（`exchange-manifest.json` の `p1Outside` を採り、名前が標準カタログの対象外の集合に含まれることを確かめる）である。翌 2026-11-26、設計者は、`budget-whole-inner` の 1 行（鍵 `golden` / `budget-whole-inner` / `program` / name null、比較区分 `expectedRejection`、理由 `budgetExceeded`、Rust・Lean ともに `rejected` / `E0519` / 一次位置 null）を承認済みの期待に加えることを決めた。処理系と形式化の双方が `budgetExceeded`（At の全体操作数上限 65,536 超過、`fn:43` の先行順 82481）で拒否し、二つの解析の最後の Run の状態が一致したことを根拠とし、承認時の観測事実の写しを `formal-budget-rejection-evidence.json` に記録する（`scopeRunsDiffer` や `budgetExceeded`・`E0519` 以外の結果となった場合は承認対象とせず失敗させる）。

2026-11-29、設計者は J-K10-4 の五群 107 件を質問票の推奨どおり登録すると決めた。Rust 診断による拒否は 81 件である。Rust が受理する 26 件は manifest または入口の期待に登録し、この台帳の例外には加えない。Lean の現行終端を見ていない正例 17 件で拒否が出た場合は、Rust の受理に対する P1 の不一致として処置する。

既承認の 53 行は J-R60-11 の案 A に従い、判定と承認を保ったまま共有証拠の指紋だけを再固定する。過去の期待の台帳は変更しない。

2026-12-04、設計者は、処理系の `2eb40f0ea`（TODO-386）で移行の説明が変わった `crates/benitoite/testdata/packages/older-language.diag.json` の 1 個について、J-R60-11 の案 A と同じく、判定（`rustDiagnostic`、E0908、位置 66〜73）と承認を保ったまま指紋だけを再固定すると決めた。変わったのは E0908 の 0.0.14 の note と help の文で、診断の `code` と位置は変わっていない。

2026-12-07、設計者は、値引数を持つ型の入力を入力表へ加えることに伴い、二つを決めた。処理系が E0402 で拒む 7 入力を、`comparison` を `excluded`、`reason` を `rustDiagnostic` とする行としてこの台帳に登録し、承認はこの台帳に置く。`routing-manifest.json` を証拠に持つ 35 行と `exchange-manifest.json` を証拠に持つ 24 行は、判定と承認を保ったまま、証拠の大きさと SHA-256 だけを新しい入力表に付け直す。
