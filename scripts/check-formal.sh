#!/bin/bash
# Lean の証明、脱糖・宣言表・網羅性の差分検査と型検査済みの全定義の検査。
# 出力は Benitoite の target/{desugar,coverage,interval}-diff/ に保持する。macOS /bin/bash 3.2 で動く。
# 引数なしは BENITOITE_FORMAL_PLAN の計画（既定は scripts/check/formal-execution-plan.json）を実行する。
# 形式化の内側では、処理系より先に定義・証明・01-12 の写しをそろえ、sorry のない既定の
# lake build と定義・言明・仮定のレビューを完了する。本スクリプトの全比較は、Rust と Lean の
# 接続を閉じる区切りと最終の関係状態に割り当て、同じ状態への成功は引用できる。
# BenitoiteFormal の scripts/check.sh の lean は既定のビルドだけで、全比較の代わりにはならない。
# 全比較の識別では形式化の作業ツリーだけを照合するため、処理系の入力も識別するように改めるまで、両リポジトリにまたがる全比較の結果を受け入れには使えない。
# 再利用（reuse-plan）の指紋も形式化の木だけから作り、処理系の変更は検出しない。
# prepare の desugar-export は処理系の追跡ファイルだけを写した木で走るため、実際の木を使う段と異なり未追跡ファイルは見えない。
# 検査時期と引用は設計書 07-03「Implementation conventions and static checks」、先行条件は 07-04 に従う。
set -euo pipefail
repo_root="$(cd -- "$(dirname -- "$BASH_SOURCE")/.." && pwd)"
BENITOITE_REPO="${BENITOITE_REPO:-$repo_root/../Benitoite}"
case "$BENITOITE_REPO" in
    /*) ;;
    *) BENITOITE_REPO="$PWD/$BENITOITE_REPO" ;;
esac
export BENITOITE_REPO
cd "$repo_root"
exec python3 -B scripts/check/formal_plan.py "$@"
