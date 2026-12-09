"""リストのリテラルの長さの義務で、処理系の受理と Lean の実入口の受理が一致することを確かめる。

処理系の型検査と応答器は、同じ判定の手続きで `List.length(listValue …)` の鍵に登録済みの補題
`listValueLength` の葉を加える（設計書 02-05「Implication decision procedure」）。この台本は、
`formal-check`（`formal-exchange` の機能の CLI）で各入力を処理系の検査と Lean の実入口の両方に通し、
受理する入力では両方が受理し、拒否する入力では処理系が E0474 で拒否することを確かめる
（設計書 07-04「Correspondence with 01-12」の P1）。

使い方: python3 -B tests/test_list_value_length.py <benitoite> <surfaceCheck>
`<benitoite>` は `--features formal-exchange` で組み立てた実行ファイルである。
"""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

MAIN = "function main() -> Unit\nend function\n"
NON_EMPTY = "import Benitoite.Unofficial.NonEmptyList\n"
NEED_ONE = ("function needOne[T](acc: List[T]{a | List.length(a) = 1}) -> Unit\n"
            "  return ()\nend function\n")
NEED_POS = ("function needPos[T](acc: List[T]{a | 0 < List.length(a)}) -> Unit\n"
            "  return ()\nend function\n")
SAME = ("function same[T](xs: List[T]) -> List[T]{r | List.length(r) = List.length(xs)}\n"
        "  return xs\nend function\n")

# 受理する入力。要素が型パラメータの値（sort を持たない）の形と、整数の値の形を含む。
ACCEPTED = {
    "nonempty-head": NON_EMPTY + "function probe[U](seed: U) -> U\n"
                     "  return NonEmptyList.head([seed])\nend function\n",
    "dependent-result": NEED_ONE + SAME + "function probe[U](seed: U) -> Unit\n"
                        "  bind ys <- same(xs: [seed])\n  return needOne(acc: ys)\nend function\n",
    "length-equal": NEED_ONE + "function probe[U](seed: U) -> Unit\n"
                    "  return needOne(acc: [seed])\nend function\n",
    "positive-length": NEED_POS + "function probe(seed: Integer) -> Unit\n"
                       "  return needPos(acc: [seed, 1])\nend function\n",
    "upper-bound": "function needSmall[T](acc: List[T]{a | List.length(a) <= 2}) -> Unit\n"
                   "  return ()\nend function\n"
                   "function probe(seed: String) -> Unit\n"
                   "  return needSmall(acc: [seed, seed])\nend function\n",
    "list-at": "function probe[U](seed: U, other: U) -> U\n"
               "  return List.at(xs: [seed, other], i: 1)\nend function\n",
    "binding-annotation": NEED_POS + "function probe(seed: Integer) -> Unit\n"
                          "  bind xs: List[Integer]{v | 0 < List.length(v)} <- [seed]\n"
                          "  return needPos(acc: xs)\nend function\n",
    "return-type": "function probe(seed: Integer) -> List[Integer]{v | 0 < List.length(v)}\n"
                   "  return [seed]\nend function\n",
    "sum-with-variable": "function needLt(xs: List[Integer], k: Integer{v | v < List.length(xs) + v}) -> Unit\n"
                         "  return ()\nend function\n"
                         "function probe(n: Integer) -> Unit\n"
                         "  return needLt(xs: [1, 2], k: n)\nend function\n",
    "from-characters": "function make(c: Character) -> String{s | String.characterCount(s) = 2}\n"
                       "  return String.fromCharacters(cs: [c, c])\nend function\n",
    # 以前の応答器が特別な形で答えていた三つ（等号の目標・Bytes の長さ・同じ向きの前提）。
    "closed-binding": "function probe() -> Unit\n"
                      "  bind xs: List[Integer]{v | List.length(v) = 2} <- [1, 2]\n  ()\nend function\n",
    "bytes-from-list": "function probe() -> Bytes{r | Bytes.length(r) = 2}\n"
                       "  return Bytes.fromList(bs: [0u8, 255u8])\nend function\n",
    "contravariant-bound": "function need(xs: List[Integer], g: function(x: Integer{v | v < List.length(xs)}) -> Unit) -> Unit\n"
                           "  ()\nend function\n"
                           "function h(x: Integer{v | v < 3}) -> Unit\n  ()\nend function\n"
                           "function probe() -> Unit\n  need(xs: [1, 2, 3], g: h)\nend function\n",
}

# Lean の内部の探索では閉じず、応答器の証明書を Lean が採用して受理する入力。応答が一件以上あり、
# すべて証明されたことを確かめる（応答が無いまま受理した場合を通さない）。
EXCHANGED = {"nonempty-head", "dependent-result", "length-equal", "positive-length", "upper-bound",
             "list-at", "binding-annotation", "return-type", "sum-with-variable", "from-characters"}

# 拒否する入力。長さの篩を満たさないので、処理系が E0474 で拒否し、Lean は走らない。これは Rust が
# 誤って受理する退行を守る検査であり、Lean 自身の拒否は確かめない。
REJECTED = {
    "too-long": "function needEmpty[U](acc: List[U]{a | List.length(a) = 0}) -> Unit\n"
                "  return ()\nend function\n"
                "function probe[U](seed: U) -> Unit\n"
                "  return needEmpty(acc: [seed])\nend function\n",
    "index-outside": "function probe(seed: Integer, other: Integer) -> Integer\n"
                     "  return List.at(xs: [seed, other], i: 2)\nend function\n",
    "dependent-too-long": NEED_ONE + SAME + "function probe(seed: Integer) -> Unit\n"
                          "  bind ys <- same(xs: [seed, seed])\n  return needOne(acc: ys)\nend function\n",
}


def formal_check(benitoite, surface, path):
    process = subprocess.run([benitoite, "formal-check", path, "--lean-bin", surface],
                             capture_output=True, timeout=300)
    return process.returncode, json.loads(process.stdout), process.stderr.decode(errors="replace")


def main():
    benitoite, surface = (str(Path(arg).resolve()) for arg in sys.argv[1:3])
    failures = []
    with TemporaryDirectory() as directory:
        for expected, cases in (("accepted", ACCEPTED), ("rejected", REJECTED)):
            for name, source in cases.items():
                path = Path(directory) / f"{name}.bnt"
                path.write_text(source + MAIN)
                code, report, stderr = formal_check(benitoite, surface, path)
                rust, lean = report["rust"]["status"], report["lean"]["status"]
                print(name, code, rust, lean, flush=True)
                if expected == "accepted":
                    proved = [row["status"] for round_ in report["proof"]["rounds"]
                              for row in round_["responseSummaries"]]
                    if (code, rust, lean) != (0, "accepted", "accepted") or \
                            any(status != "proved" for status in proved) or \
                            (name in EXCHANGED and not proved):
                        failures.append((name, code, rust, lean, proved))
                elif (code, rust, lean) != (2, "rejected", "notRun") or "E0474" not in stderr:
                    failures.append((name, code, rust, lean, stderr[:200]))
    if failures:
        for failure in failures:
            print("FAILED", *failure, file=sys.stderr)
        sys.exit(1)
    print(f"ok: {len(ACCEPTED)} accepted by both, {len(REJECTED)} rejected by Rust")


if __name__ == "__main__":
    main()
