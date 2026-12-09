#!/bin/bash
# 同じ版の作業木で並行比較の部分だけを実行する。ssh から bash で呼ぶ。
# FORMAL_REPO は形式化の作業木。処理系の作業木は BENITOITE_REPO、既定は隣の Benitoite。
# worker は計画に記した形式化の HEAD と作業ツリーの状態だけを照合する。
# MACHINE は操作者が渡す機械の名前（ふつうはホスト名）で、ビルドは RESULTS/machines/MACHINE/ に置く。
# 同時数は BENITOITE_FORMAL_JOBS（既定 1）で渡す。RESULTS に stop を置くと、走っている部分の
# 終わりを待って、新しい部分を起動せずに終わる（設計書 07-03「Recording and citing results」）。
set -euo pipefail
if (( $# < 6 )); then
    printf 'usage: bash scripts/check-formal-worker.sh FORMAL_REPO MACHINE PACK RESULTS CARGO_TARGET PART [PART ...]\n' >&2
    exit 2
fi
repo=$1 machine=$2 pack=$3 results=$4 cargo_target=$5
shift 5
for path in "$repo" "$pack" "$results" "$cargo_target"; do
    if [[ $path != /* ]]; then
        printf 'worker paths must be absolute: %s\n' "$path" >&2
        exit 2
    fi
done
jobs=${BENITOITE_FORMAL_JOBS:-1}
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
    printf 'BENITOITE_FORMAL_JOBS must be a positive integer: %s\n' "$jobs" >&2
    exit 2
fi
export CARGO_TARGET_DIR="$cargo_target" CARGO_INCREMENTAL=0
BENITOITE_REPO="${BENITOITE_REPO:-$repo/../Benitoite}"
case "$BENITOITE_REPO" in
    /*) ;;
    *) BENITOITE_REPO="$PWD/$BENITOITE_REPO" ;;
esac
export BENITOITE_REPO
unset PYTHONOPTIMIZE
cd -- "$repo"
args=(run-worker --plan "$pack/execution-plan.json" --input "$pack/bundle" --machine "$machine" --jobs "$jobs"
      --output "$results")
# pack-worker --reuse が置いた再利用の資料があれば、前回の成功した結果を写す。
# 前回の結果をこの機械の置き場から読むときは BENITOITE_FORMAL_REUSE_SOURCES に絶対パスを渡す。
if [[ -f $pack/reuse/reuse.json ]]; then
    args+=(--reuse "$pack/reuse")
    if [[ -n ${BENITOITE_FORMAL_REUSE_SOURCES:-} ]]; then
        if [[ $BENITOITE_FORMAL_REUSE_SOURCES != /* ]]; then
            printf 'reuse sources must be absolute: %s\n' "$BENITOITE_FORMAL_REUSE_SOURCES" >&2
            exit 2
        fi
        args+=(--reuse-sources "$BENITOITE_FORMAL_REUSE_SOURCES")
    fi
fi
for part in "$@"; do
    args+=(--part "$part")
done
exec bash scripts/check-formal.sh "${args[@]}"
