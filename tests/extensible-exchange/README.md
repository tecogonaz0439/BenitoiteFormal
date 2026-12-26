# 拡張可能な型の独立交換入力

corpus 29、builtins と stdlib は table 10、網羅性は版8の固定入力である。期待値は表層の入力の意味から固定している。同じ Kind の作者側と外部側、record、閉じた Wrap の中での束縛、実装メソッド、照合で使われない属性付きの型を含む。

`corpus.json` の `Input.dataTypes` と `builtins.json` の `dataDecls` は、入力固有の宣言について `name`・`typeName`・`isRecord`・`extensible`・`package`・`builtin` を一致させる。標準の宣言は標準表から取得する。`SurfaceDef.coverageView` は本体ごと、`coverage.json` は case ごと、`coverage-program.json` は match/binding ごとの型の識別名の一覧である。型と本体の `package` は宣言側の所属である。Lean でも extensible かつ所属が異なる全型を計算し、一覧と照合する。標準表を参照する本体とプログラム内の網羅性には、標準の extensible な型も含まれる。定数も宣言側の package を必須で保持する。

`coverage.json` の `decls` は従来の `typeName` に `isRecord`・`extensible`・`package`・`builtin` を加える。既知の構成子の表示は従来の表を使い、将来の形の表示は DataName で型の表示表を引く。型引数・import の別名は表示名へ加えない。

Lean の実行ファイルをビルドしてから、リポジトリの根で次を実行する。

```sh
.lake/build/bin/formalSuite independent --stage extensible-independent
```

この検査は全比較の `extensible-independent` の段からも実行する。共通の6つの入口の呼び出しは共有の実行基盤（`FormalSuite.Tests.IndependentCommon`）から読む。正常入力、作者側の全列挙、外部の包括分岐の不足、束縛とメソッド、入れ子とリストの反例、未知・重複・閉じた型を含む view、必須欄の欠落、型表との食い違い、旧版の拒否を検査する。
