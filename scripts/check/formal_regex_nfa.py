#!/usr/bin/env python3
"""全比較の段 regex-nfa: 処理系の NFA の書き出し、形式化の模型の書き出し、二つの比較を続けて走らせる。

使い方: python3 -B scripts/check/formal_regex_nfa.py --output <新しい出力先>
        [--pattern-size N] [--tree-size N]

1. 処理系の作業ツリー（BENITOITE_REPO）で、試験 nfa_dump_for_formal_comparison を書き出しの環境変数を
   付けて走らせる。
2. 形式化の台本 tests/RegexNfaDump.lean で、同じ構文木と文字列を模型から書き出す。全比較が共有の Lake の
   ロックのラッパー（BENITOITE_FORMAL_LAKE_WRAPPER）を使うときは、段の起動と同じくその下で lake を起動する。
3. tests/compare_regex_nfa.py で二つを比べ、生成の条件の予定（組ごとの種類・解析の成否・文字列の列、固定の
   境の入力の見出し）と件数を照らし、件数を出力先の report.json に書く。

どれかの終了状態が 0 でなければ失敗にする。書き出しは実行ごとに新しい一時のディレクトリに置き、
比べた後に消す。前の書き出しを使い回さない。期待する一致の結果は持たない。

この段は処理系の Rust のソースから作る書き出しを読むので、全比較の再利用の対象にしない。再利用の鍵の
指紋は形式化の作業ツリーだけから作り、処理系の変更を検出しないためである（formal_plan の
_reusable_stage と、設計書 07-03「Recording and citing results」）。
"""

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

if sys.flags.isolated and __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from repo_roots import lake_launch, resolve_roots

TEST = "string_pattern::nfa_tests::nfa_dump_for_formal_comparison"


def run(argv, cwd, env):
    """子を起動し、出力をこの台本の出力に流す。全比較の段の記録に残すためである。"""
    print("$ " + " ".join(argv), flush=True)
    return subprocess.run(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL).returncode


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--pattern-size", type=int)
    parser.add_argument("--tree-size", type=int)
    args = parser.parse_args(argv)
    roots = resolve_roots()
    # 出力先は新しく作る。前の実行の report.json を読み違えないためである。
    args.output.mkdir(parents=True, exist_ok=False)
    comparer = runpy.run_path(str(roots.formal / "tests/compare_regex_nfa.py"))
    sizes = dict(pattern=comparer["DEFAULT_PATTERN_SIZE"] if args.pattern_size is None else args.pattern_size,
                 tree=comparer["DEFAULT_TREE_SIZE"] if args.tree_size is None else args.tree_size)
    with tempfile.TemporaryDirectory(prefix="benitoite-regex-nfa-") as temporary:
        rust, lean = Path(temporary) / "processor.dump", Path(temporary) / "model.dump"
        env = dict(os.environ, BENITOITE_NFA_DUMP=str(rust),
                   BENITOITE_NFA_DUMP_PATTERN_SIZE=str(sizes["pattern"]),
                   BENITOITE_NFA_DUMP_TREE_SIZE=str(sizes["tree"]))
        code = run(["cargo", "test", "-p", "benitoite-core", "--lib", TEST, "--", "--exact", "--nocapture"],
                   roots.processor, env)
        if code != 0 or not rust.is_file():
            print(f"regex-nfa: the processor dump failed (exit {code}, dump {'present' if rust.is_file() else 'missing'})")
            return 1
        env = {name: value for name, value in os.environ.items() if not name.startswith("BENITOITE_NFA_DUMP")}
        argv, cwd = lake_launch(["lake", "env", "lean", "-M", "12288", "--run", "tests/RegexNfaDump.lean",
                                 str(rust), str(lean)], roots.formal, env, roots.formal)
        code = run(argv, cwd, env)
        if code != 0:
            print(f"regex-nfa: the model dump failed (exit {code})")
            return 1
        cases = comparer["expected_cases"](sizes["pattern"], sizes["tree"])
        report = comparer["compare"](comparer["read_lines"](rust), comparer["read_lines"](lean),
                                     comparer["counts_of"](cases), cases=cases)
    report["sizes"] = sizes
    with open(args.output / "report.json", "x", encoding="utf-8") as handle:
        json.dump(report, handle, ensure_ascii=False, indent=2)
        handle.write("\n")
    print(comparer["summary"](report))
    ok = comparer["passed"](report)
    print("regex-nfa: " + ("the processor and the model agree" if ok else "the processor and the model differ"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
