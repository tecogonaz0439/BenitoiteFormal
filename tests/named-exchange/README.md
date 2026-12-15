# 名前付きの交換形式の独立入力

`corpus.json` の期待コアは手で記述したものであり、Lean の脱糖で生成していない。通常呼び出しの順序入れ替え、ラムダ、穴、パイプ、高階の組み込み、操作、メソッド、位置構成子とレコード構成子、取得関数、型引数を持つ演算子、辞書の内部名、標準ライブラリの契約を含む。JSON から正式なモデルへの変換を6つの入口で検査する。

リポジトリの根で次を実行する。

```sh
.lake/build/bin/formalSuite independent --stage named-independent
```

## 版と入口

この fixture は corpus 21・table 10・網羅性 8 を使う。利用者本体の `effectiveProofSteps` は明示の `null` とし、外から指定した上限を継承する。欠けた名前と必須欄の拒否、型パラメータの kind、範囲の文脈と実引数、証明探索の上限、必須の判定の入力を検査する。

corpus・builtins・stdlib は同じ標準表の識別子を持つ。組込みの署名は builtins の参照から取得する。標準関数の値と直接呼出しは stdlib の本体鍵を使う。高階の対照には `List.map`、標準関数値の対照には `Integer64.absolute` を使う。利用者が宣言する `Pair` の交換鍵は `Fixture.Pair` である。

実行ファイルは `.lake/build/bin/` に作られる。終了状態は成功が 0、不一致・型検査による拒否が 1、形式や準備の誤りが 2 である。全件の入口は、末尾 match の補正、対象外の分類、補正の個数の照合を行う。契約名、ラベルと位置には補正を加えない。

## corpus 21 と table 10 の欄

期待コアの `lambdaEffects` は `core.body` のラムダ（通常・依存するラムダ）を前順で辿った順の列である。個数が一致しなければ拒否する。各効果の範囲変数は、そのラムダを囲む関数と節の範囲の深さで読む。余剰の深さを入力の別欄として与えない。

契約名と対応位置の欄を次の形にする。名前がない入力を位置名で補わない。ゼロ引数の名前も `[]` として必ず書く。

| 場所 | 欄と意味 |
|---|---|
| `Ty.fn` | `names: List String` を `params` と平行して保持する。内側の関数型にも必須 |
| `Header`、`BuiltinEntry` | `names: List String`。長さと一意性を検査する |
| `Header` | `tparamKinds`は`tparams`と同順・同数のkind、`rangeParams`は範囲の変数の種類の列、`proofSteps`は証明探索の上限または`null` |
| 関数・操作・型クラスのメソッド・実装のメソッドの `Header` | `rangeParams` を同じ宣言順で保持する。この fixture の実装メソッドと操作は `proofSteps: null` を使う。版 21 の形式では、明示の上限を持つ実装メソッドの `proofSteps` は `effectiveProofSteps` と一致させる |
| `funName`・`funDicts`・`primName`・`opName`・`opDicts`・`methName`、コアの `fnRef`・`prim`・`op`・`meth` | `ranges: List RangeIx`。空でも必須。各要素は `{"fixed": R}` または `{"rvar": i}` とし、具体化した実引数の順序を保つ |
| 表層とコアの節 | `nranges: Nat`。0でも必須。利用者の操作の範囲パラメータの個数を表す。Fail と組み込みの節は0に限る |
| `Input` | `aliases`・`records`・`testers`・`externals`・`logicCertificates`・`candidates`は空でも明示する。`scopeAcceptance`は解析したパターンの表と上限を持つ |
| `DataTypeInfo` | `constructors`に交換の構成子名と実際の構成子名の対を全宣言について保持する |
| `opaqueApp`、`DataEntry` | 不透明型はカタログの鍵、型実引数、範囲の位置を保持する。利用者の data は `variances`・`requirements`・`publicBoundary` を保持する |
| 表層とコアの `lam` | `names: List String`。コアでも消さず比較する |
| `funDicts`、`methName`、`conValue` | 値化のラムダの利用者向け `names`。型や辞書の並びと区別する |
| `funDicts`、`methName`、`opDicts` | 具体化した依存列の値化に使う結果型 `ret`。値引数の依存列の下の型を保つ |
| `call` | `labels: List (Option String)`、`positions: List Nat`、`args: List Expr`。三つともソース順。名前なしの一引数は `[null]` と `[0]` |
| `partialCall` | 呼ぶ値の元の契約 `names` とソース順の穴・式 `args`。穴から作る名前は元の位置から取り、ソース順で保持する |
| `HoleArg.expr`、`HoleArg.hole` | 必須の `label: Option String`、`position: Nat`。値がないラベルも `null` を明示する |
| `pipe` | `lhs` と `rhs`。この構成子自体が位置 0 への挿入を表す。右辺が `call` なら、ラベルと位置には明示引数だけを書く。独立した挿入フラグを併用しない |
| `RecordConDecl` | `fields: List String`。取得関数を作る構成子の宣言順の名前 |
| `DataCtorEntry` | `fields: Option (List String)`。位置構成子は `null`、レコードは宣言順の欄名。型表から `Materials.conFields` を作る |
| `PrimOpEntry` | `names: List String`。組み込みの宣言の名前・個数と照合する |
| 実装メソッド | 実装自身の `dictParams` の個数から作る内部名に、表層の `header.names` の実名を連結して `MethodInput.names` に渡す。クラスの名前を転記せず、辞書込みの宣言の名前との一致を検査する |

表層の `Header.names` は利用者のパラメータだけを数える。一般の関数のコアの頭は `dictParams` の個数に応じた `%dict1`, … をその前に付け、型も辞書の分だけ追加する。メソッドの宣言の頭は辞書も含むコアのシグネチャである。外側の名前は宣言から書き出す。内側の名前も書き出す側が確定して渡し、Lean の変換で推測しない。

範囲変数は内側から数える。節の本体では `0..nranges-1` がその節の束縛を指し、外側の番号には `nranges` を足す。入れ子の節では内側の束縛数を順に足す。宣言の本体では `header.rangeParams`、節の本体ではこれにその節の束縛を加えた個数未満の番号だけを許す。範囲変数を Top に置き換えず、節の外や別の節の束縛へ読み替えない。型、効果、呼び出しの実引数、At の静的な添字には同じ番号を使う。

`List.map` は外側が `xs, f`、コールバックが `value`、等値の内部組み込みは `left, right`、取得関数は `value`、位置構成子は `arg1, arg2, …`、レコード構成子は宣言順の欄名としてこの入力で検査する。既存の公開の名前を一律に `value` へ変更しない。

比較の正規化で揃えるものは、エフェクトの原子の順序と基本型の別名である。契約名、ラベル、位置とソース順、辞書の内部名は消さない。ラベル・位置と契約の一致は型検査の入口が確認し、脱糖の入口は独立した期待コアとの比較を行う。

## 網羅性 8

`coverage-program.json` は `scrutineeTy` と `ty` に corpus 21 と同じ `Ty` を使う。関数型の名前欠落は解析の誤り、長さや一意性の不正は入力の誤りとして拒否する。既存の対象外の型の変換失敗を報告する経路は保つ。

`coverage.json` は `coverage_export` の既存の `kind` の形式を保つ。新しい関数型だけ、次の欄を使う。

```json
{
  "kind": "function",
  "names": ["value"],
  "params": [{"kind": "integer", "args": []}],
  "ret": {"kind": "integer", "args": []},
  "eff": []
}
```

`decls` の `fields` はレコードの欄名または `null` である。型とパターン、網羅性・到達不能・束縛の反駁不能性の期待値を、Rust の書き出しと同じ形式で比較する。Rust の一般入力全件と独立入力の比較は `formalPlan` の全比較が実行する。
