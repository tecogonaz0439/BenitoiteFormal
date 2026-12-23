# AGENTS.md

このリポジトリで作業するコーディングエージェント（Claude Code、Codex など）向けの指示である。

## リポジトリの概要

関数型スクリプト言語 Benitoite の形式検証の段階 2 の Lean 4 のプロジェクトと、処理系との全比較の道具を置く。処理系（Rust）は別の公開のリポジトリ [Benitoite](https://github.com/tecogonaz0439/Benitoite) にある。2026-12-04 に、処理系のリポジトリの `formal/` と全比較の道具をこのリポジトリへ移した。公開の履歴は、処理系とハーネスと同じく、v0.0.15 のリリースのコミットから始まる。

二つのリポジトリは、同じ親のディレクトリの下に並べて置く（`Benitoite/` と `BenitoiteFormal/`）。このリポジトリの道具は、処理系の作業ツリーを環境変数 `BENITOITE_REPO` で受け取る。省略したときは隣の `../Benitoite` を使う。版のタグは処理系にそろえる（例: 処理系の `v0.0.15` に対して、このリポジトリも `v0.0.15`）。配布物は作らない。

同じ事柄を二つのリポジトリが書くときの正は、次のとおりである。

| このリポジトリが正 | 処理系のリポジトリが正 |
|---|---|
| 形式化した規則の Lean の定義と定理、全比較の道具（`formalPlan`・`formalSuite`）と、その自己検査、処理系がコンパイル時に取り込む形式化のファイル（「共有の写し」） | 言語仕様、設計書（形式化の対象・進め方・仮定・01-12 との対応を定める 07-04、検査の割り当てと結果の引用の条件を定める 07-03 を含む）、交換の形式を書き出す Rust の実装、診断、CLI |

全比較の道具の振る舞いの規定（結果の引用、再利用の鍵など）は 07-03 の「Recording and citing results」を正とし、このリポジトリの実装と `README.md` はそれに従う。食い違いを見つけたら、どちらを直すかを 07-03 の規定から決める。

形式化した規則は、ここの Lean の定義を正とし、処理系の設計書の英語版 01-12「Core calculus and desugaring」の規則はその写しである。設計書は処理系のリポジトリの `docs/design/` の英語版が正であり、`docs/ja/design/` に日本語訳がある。このリポジトリの文書から設計書へは、タグを固定した GitHub の URL（`https://github.com/tecogonaz0439/Benitoite/blob/v<版>/docs/...`）でリンクする。

## ディレクトリ構成

| パス | 内容 |
|---|---|
| `Benitoite/`・`Benitoite.lean` | Lean の形式化の本体 |
| `DesugarDiff/`・`BuiltinCheck/`・`CoverageDiff/`・`CoverageProgramDiff/`・`SurfaceCheck/`・`IntervalDiff/` | 全比較で処理系の書き出しを読む Lean の実行ファイルの入口 |
| `lakefile.lean`・`lake-manifest.json`・`lean-toolchain` | Lake の設定と Lean の版の固定。各 Lean のプロセスのメモリを `moreLeanArgs` の `-M` で制限する |
| `tests/` | 交換の独立入力（Lean の実行ファイルの試験は `FormalSuite.Tests` が正） |
| `exchange/desugar_export/` | 処理系の書き出しの交換資料と区間の比較の入力 |
| `FormalPlan/`・`FormalSuite/` | 全比較の入口（`formalPlan`）と段の道具、その自己検査（`formalPlan self-test`・`formalSuite test-all`） |
| `scripts/check/fixtures/` | 承認の期待値と証拠の資料 |
| `README-ja.md` | `README.md` の日本語訳。英語の版を正とする。英語の版を変えた作業の中で訳し直す |
| `.claude/skills/` | エージェント向けのスキル（`git-workflow`: コミットメッセージの書式と、ブランチと push の扱い） |
| `.lake/` | Lake の生成物。コミットしない |

## 形式化の決まり

- 形式化した規則を変えるときは、Lean の定義と証明、処理系の英語版 01-12 の写し、07-04「Correspondence with 01-12」の対応表のうち要るものを、同じ改造で直す。二つのリポジトリにまたがる変更は、リポジトリごとにコミットする。内外の判定と、Lean を処理系より先に進める順序は、処理系の設計書 07-04「Correspondence with 01-12」に従う。
- 処理系の作業へ進む前に、`formalPlan check-build` が通ること（`lake build` を走らせて `sorry` を拒む）と、定義・言明・仮定のレビューを済ませる。レビューの観点は 07-04「Review and handling of discovered errors」に従う。
- 新しい公理、`sorry`、主な定理の前提・結論の変更と結論の弱化は、先に設計者に相談する。補助の補題の前提を広げることを任されたときも、主な定理の変更へ広げない。
- Lean のプロセスのメモリの上限（`lakefile.lean` の `-M`）を外さない。ファイルを一つ検査する `lake env lean` にも同じ `-M` を付ける。Lean のビルドを並行して走らせない。

## 共有の写し

処理系がコンパイル時に取り込む形式化のファイル（例: 標準のカタログ）は、このリポジトリを正とし、処理系に写しを置く。対応の一覧は処理系の `crates/benitoite-cli/formal-shared/manifest.json` にあり、`formalPlan check-inputs shared` が両方のバイトの一致を照合する。共有のファイルを変えるときは、このリポジトリの正と処理系の写しを同じ改造で直す。

## 検査

局所の検査の命令と中身、処理系の作業ツリーを要する検査は `README.md` の「Checks」に書く。Lean を変えない作業（文書だけ）では `formalPlan check-inputs evidence`・`shared` を走らせる。自己検査の組を一つだけ走らせるときは `formalPlan self-test --only <群>` を使う。形式化の側の文書と Lean のコメントにある見出しへの参照は、自動では照合しない。`sorry` の拒否には `formalPlan check-build` を使う。`lake build` は、Lean を変えた作業で、メモリに余裕のある機械で走らせる。`lake build` の後に、処理系の作業ツリーを要しない証明書の走査の試験（`formalSuite certificate-scan` と `tests/CertificateScan.lean`。命令は `README.md` の「Checks」）も走らせる。証明の照会と応答の形式を変える作業では、これらを走らせる。

Lean と処理系の全比較（`formalPlan prepare`・`plan`・`run`・`finalize`・`verify`）は、Rust と Lean の接続を閉じる区切りと最終の関係状態に割り当てる。割り当てと結果の引用の条件は処理系の設計書 07-03 の「Responsibilities and exceptions across the four levels」の、形式化の規則を変える行に従う。出力は利用者が指定する置き場（store と run のディレクトリ）に置く。このリポジトリの中には置かない。

今の全比較の識別（計画・部分・合成・verify・再利用の照合）は、このリポジトリの作業ツリーの状態だけを照合し、処理系の状態を照合しない。この制約は `README.md` の「What is proved and what is not proved」に書いた。識別を作り直すまで、二つのリポジトリにまたがる全比較の結果を受け入れに使わない。

## 文章とコメント

- `README.md` は英語で書き、英語の版を正とする。`README-ja.md` はその日本語訳で、英語の版を変えた作業の中で訳し直す。ほかの文書は日本語の常体（「である」調）で書く。
- 用語は処理系の用語集（`docs/design/00-overview/00-04-glossary.md`）に揃え、造語を作らない。
- コメントには「なぜそうするか」と、根拠になる処理系の設計書の章と節を書く。Lean のコメントの書き方は既存のファイルに合わせる。
- コメントに、改造の計画の節や作業の ID（W1、R21 など）を引かない。根拠は今の設計書の節か、この文書の節で示す。
- 公開のリポジトリなので、非公開の作業の場所のパスや中身を書かない。TODO を引くときは「（docs/todo の TODO-nnn）」と書く。

## Git の運用

- 主ブランチは `tamura` である。コードネームは、主ブランチの名前の先頭を大文字にした `Tamura` とする（2026-12-08、設計者の指示。処理系の `Yamagoe`、ハーネスの `Gamou` も同じ決まり）。作業は作業ごとのブランチで行い、`git merge --no-ff` で `tamura` に取り込む。
- コミットメッセージは処理系とハーネスと同じ形で書く。書式はスキル `git-workflow`（`.claude/skills/git-workflow/SKILL.md`）に従う。作業を助けたエージェントは `Assisted-by` の行で書き、`Co-Authored-By` は使わない。
- push は設計者の指示を得てから行う。送るのは `tamura` とリリースのタグだけとする。

## 依存の勧告

Lean と elan の固定版の勧告は、処理系の改造の始めとリリースの前に、処理系のスキル `security-advisories` の手順で照合する。照合の対象の版は、このリポジトリの `lean-toolchain` である。

## してはならないこと

- `.lake/` の生成物をコミットしない。
- 処理系のリポジトリのファイルを、このリポジトリの作業のついでに変えない。処理系の変更が要るときは、処理系の指示（処理系の `AGENTS.md`）に従って別に行う。
- 確認していない外部の事実を、出典のある事実であるかのように書かない。
