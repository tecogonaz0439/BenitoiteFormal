---
name: git-workflow
description: このリポジトリで git のコミットを作成するときの規約。コミットメッセージの書式と、ブランチと push の扱いを定める。git commit や git push を実行する前に使用する。
---

# Git の運用規約

## ブランチ

- 既定のブランチは `tamura` とする。公開のリポジトリ（GitHub の `tecogonaz0439/BenitoiteFormal`）に push するのは `tamura` と、リリースのタグだけである。
- 作業は作業用のブランチで行い、`tamura` に `git merge --no-ff` で取り込む。
- push は設計者の指示を得てから行う。

## コミットメッセージ

`tamura` の履歴に入るコミットは、次の形で書く。作業用のブランチで作り、`tamura` に取り込むコミットも同じ形で書く。

1. 1 行目に、変更の要約を英語だけで書く。
2. 空行の後に、変更内容を英語の箇条書き（`- `）で列挙する。
3. 空行の後に、1 行目の日本語の訳を書く。
4. 空行の後に、変更内容を日本語の箇条書き（`- `）で列挙する。英語の箇条書きと同じ内容にする。
5. 空行の後に、作業を助けたエージェントを `Assisted-by: <名前> <メールアドレス>` の行で書く（例: `Assisted-by: Claude Opus 5.5 <noreply@anthropic.com>`）。`Co-Authored-By` は使わない。

例:

```
Fix the paths in the interval README

- Point the export commands at the split processor crates
- Correct the name of the plan self-test

区間の README のパスを直す

- 書き出しのコマンドを分けた処理系のクレートに向ける
- 計画の自己検査の名前を直す
```

取り込みのコミット（`git merge --no-ff`）の 1 行目は、git が作る `Merge ...` のままでよい。

## 出典

このスキルは、Benitoite の `git-workflow` スキル（<https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/.claude/skills/git-workflow/SKILL.md>）を、このリポジトリのブランチの名前と公開の扱いに合わせて改めたものである。
