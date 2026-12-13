#!/bin/bash
# BenitoiteFormal の検査。Bash 3.2 で動かす。
set -euo pipefail

usage() {
    printf '%s\n' 'usage: scripts/check.sh [--only lean,python,headings,shared]' >&2
    exit 2
}

units="lean python headings shared"
selected=" $units "
case $# in
    0) ;;
    2)
        [ "$1" = --only ] || usage
        rest=$2
        selected=" "
        while :; do
            unit=${rest%%,*}
            case "$unit" in lean|python|headings|shared) ;; *) usage ;; esac
            case "$selected" in *" $unit "*) usage ;; esac
            selected="$selected$unit "
            [ "$rest" != "${rest#*,}" ] || break
            rest=${rest#*,}
        done
        ;;
    *) usage ;;
esac

formal_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
case "$selected" in
    *" python "*|*" headings "*|*" shared "*)
        # cd より前に、呼び出し元からの相対指定を絶対パスに直す。
        BENITOITE_REPO="$(PYTHONPATH="$formal_root/scripts/check" python3 -B -c \
            'from repo_roots import processor_root; print(processor_root())')" || exit 1
        export BENITOITE_REPO
        ;;
esac
cd "$formal_root"

check_lean() {
    local output
    if ! output="$(lake build 2>&1)"; then
        printf '%s\n' "$output" >&2
        return 1
    fi
    printf '%s\n' "$output"
    if [[ "$output" == *"declaration uses 'sorry'"* ]]; then
        printf '%s\n' "Lean build contains sorry" >&2
        return 1
    fi
    # 照会の文書の版や形を変えると、全比較だけが走らせる固定の期待が古くなる。処理系の作業ツリーを
    # 要しない二つ（既定の build が作る surfaceCheck を起動する走査の試験と、照会・応答を手書きする
    # Lean の例）をここでも走らせ、交換の形式の変更を局所の検査で捕まえる（README.md の「Checks」）。
    python3 -B tests/test_certificate_scan.py
    lake env lean -M 12288 tests/CertificateScan.lean
}

check_python() {
    python3 -B scripts/check/test_formal_policy.py
    python3 -B - <<'PY'
import os
from pathlib import Path
import subprocess
import sys
import tempfile

names = subprocess.check_output(
    ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]).split(b"\0")
files = sorted({name for raw in names if raw and (name := os.fsdecode(raw)).endswith(".py")
                and Path(name).is_file() and not Path(name).is_symlink()})
with tempfile.TemporaryDirectory(prefix="benitoite-formal-pycache-") as directory:
    subprocess.run([sys.executable, "-B", "-m", "py_compile", *files],
                   env=dict(os.environ, PYTHONPYCACHEPREFIX=directory), check=True)
print(f"Python syntax: {len(files)} files checked")
PY
    python3 -B scripts/check/check_repository_inputs.py evidence
}

for unit in $units; do
    case "$selected" in *" $unit "*) ;; *) continue ;; esac
    printf '== %s\n' "$unit"
    case "$unit" in
        lean) check_lean ;;
        python) check_python ;;
        headings) python3 -B "$BENITOITE_REPO/scripts/check/check_headings.py" \
            --root "$BENITOITE_REPO" --sources "$formal_root" --include-lean ;;
        shared) python3 -B scripts/check/check_repository_inputs.py shared ;;
    esac
done
