#!/usr/bin/env python3
"""tests/compare_regex_nfa.py の試験。処理系と Lean のビルドなしで、小さい書き出しを手で作って与える。

欠落・重複・状態の順の入れ替え・所属の違い・空の出力・deriv の欠落と重複と値の違いが、全て失敗に
なることを確かめる。
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import compare_regex_nfa as compare  # noqa: E402

# 処理系の側の書き出し。a* の形（Split が Class と Match を指す）、部品の無い選択の木、解析の失敗。
PROCESSOR = """\
case 0 pattern 40,97,41,42
parse ok ( rep 0 inf ( cls 97 97 ) )
nfa start 2 size 3
inst 0 M
inst 1 C 2
inst 2 S 1 0
probes 96,97,98
cls 1 010
text -
st 0 1,0 1
final 1
pfinal 1
text 97,98
st 0 1,0 1
st 1 1,0 1
st 2 - 0
final 0
pfinal 0
case 1 tree ( alt )
nfa start 0 size 1
inst 0 M
probes 0,1
text 97
st 0 - 0
final 0
case 2 pattern 40
parse fail
text 97
pfinal 0
""".splitlines()


def model_of(lines):
    """形式化の側の書き出し: 各 final の直後に同じ値の deriv を足す。"""
    out = []
    for line in lines:
        out.append(line)
        if line.startswith("final "):
            out.append("deriv " + line[6:])
    return out


def replaced(lines, old, new, count=1):
    text = "\n".join(lines)
    assert text.count(old) >= count, old
    return text.replace(old, new, count).splitlines()


def without_case(lines, number):
    out, skip = [], False
    for line in lines:
        if line.startswith("case "):
            skip = line.split(" ")[1] == str(number)
        if not skip:
            out.append(line)
    return out


class CompareTests(unittest.TestCase):
    def run_compare(self, rust, lean, counts=None):
        messages = []
        report = compare.compare(rust, lean, counts, out=messages.append)
        return report, "\n".join(messages)

    def assert_fails(self, rust, lean, field, needle, counts=None):
        report, messages = self.run_compare(rust, lean, counts)
        self.assertFalse(compare.passed(report), messages)
        self.assertGreater(report[field], 0, messages)
        self.assertIn(needle, messages)
        return report

    def test_agreeing_dumps_pass(self):
        report, messages = self.run_compare(PROCESSOR, model_of(PROCESSOR))
        self.assertTrue(compare.passed(report), messages)
        self.assertEqual((report["cases"], report["patternCases"], report["treeCases"], report["parseOk"],
                          report["parseFail"], report["runs"], report["stateLines"], report["derivLines"]),
                         (3, 2, 1, 1, 1, 4, 5, 3))
        counts = dict(pattern=2, tree=1, parseFail=1)
        report, messages = self.run_compare(PROCESSOR, model_of(PROCESSOR), counts)
        self.assertTrue(compare.passed(report), messages)

    def test_missing_case(self):
        # 両方から同じ組が消えると、番号が続かない。
        rust = without_case(PROCESSOR, 1)
        self.assert_fails(rust, model_of(rust), "structureErrors", "case 1: bad header")
        # 末尾の組が両方から消えても、生成の条件の件数で見つかる。
        rust = without_case(PROCESSOR, 2)
        self.assert_fails(rust, model_of(rust), "structureErrors", "parseFail cases: expected 1",
                          counts=dict(pattern=2, tree=1, parseFail=1))
        # 片側だけから消えれば、組の数が違う。
        self.assert_fails(PROCESSOR, model_of(without_case(PROCESSOR, 2)), "structureErrors", "case count differs")

    def test_duplicate_case(self):
        rust = PROCESSOR[:12] + PROCESSOR
        self.assert_fails(rust, model_of(rust), "structureErrors", "case 1: bad header")

    def test_missing_lines(self):
        for old, new, needle in (("st 2 - 0\n", "", "expected 'st'"),
                                 ("final 0\npfinal 0\ncase 1", "pfinal 0\ncase 1", "expected 'final'"),
                                 ("text 97\npfinal 0", "", "no text"),
                                 ("nfa start 0 size 1\ninst 0 M\n", "", "expected 'nfa'"),
                                 ("cls 1 010\n", "", "expected 'cls'"),
                                 ("pfinal 1\n", "", "expected 'pfinal'")):
            rust = replaced(PROCESSOR, old, new)
            with self.subTest(old=old):
                self.assert_fails(rust, model_of(rust), "structureErrors", needle)

    def test_state_order(self):
        lean = replaced(model_of(PROCESSOR), "st 1 1,0 1", "st 1 0,1 1")
        report = self.assert_fails(PROCESSOR, lean, "differences", "states after 1 chars of text 'ab'")
        self.assertEqual(report["structureErrors"], 0)

    def test_membership(self):
        lean = replaced(model_of(PROCESSOR), "cls 1 010", "cls 1 011")
        self.assert_fails(PROCESSOR, lean, "differences", "first difference at cls #1")

    def test_instruction_and_final(self):
        lean = replaced(model_of(PROCESSOR), "inst 2 S 1 0", "inst 2 S 0 1")
        self.assert_fails(PROCESSOR, lean, "differences", "first difference at inst #2")
        lean = replaced(model_of(PROCESSOR), "final 0\nderiv 0\npfinal 0\ncase 1",
                        "final 1\nderiv 1\npfinal 0\ncase 1")
        self.assert_fails(PROCESSOR, lean, "differences", "final of text 'ab'")

    def test_empty_output(self):
        self.assert_fails([], [], "structureErrors", "empty output")
        self.assert_fails(PROCESSOR, [], "structureErrors", "empty output")
        self.assert_fails([], model_of(PROCESSOR), "structureErrors", "empty output")
        self.assert_fails(["text 97"], ["text 97"], "structureErrors", "before the first case")

    def test_deriv_missing_and_duplicate(self):
        lean = replaced(model_of(PROCESSOR), "final 0\nderiv 0\npfinal 0\ncase 1", "final 0\npfinal 0\ncase 1")
        self.assert_fails(PROCESSOR, lean, "structureErrors", "final is not followed by deriv")
        lean = replaced(model_of(PROCESSOR), "deriv 1\n", "deriv 1\nderiv 1\n")
        self.assert_fails(PROCESSOR, lean, "structureErrors", "deriv without a preceding final")
        # final と deriv の間に別の行が入る。
        lean = replaced(model_of(PROCESSOR), "final 1\nderiv 1\npfinal 1", "final 1\npfinal 1\nderiv 1")
        self.assert_fails(PROCESSOR, lean, "structureErrors", "final is not followed by deriv")
        # 組の終わりの final の後の deriv が無い（直接の木の組）。
        lean = replaced(model_of(PROCESSOR), "final 0\nderiv 0\ncase 2", "final 0\ncase 2")
        self.assert_fails(PROCESSOR, lean, "structureErrors", "final is not followed by deriv")

    def test_deriv_value(self):
        # deriv だけが違うときも、組と文字列を表示する。
        lean = replaced(model_of(PROCESSOR), "final 0\nderiv 0\npfinal 0\ncase 1", "final 0\nderiv 1\npfinal 0\ncase 1")
        report = self.assert_fails(PROCESSOR, lean, "differences", "differs from derivatives 1 on text 'ab'")
        self.assertEqual(report["structureErrors"], 0)
        lean = replaced(model_of(PROCESSOR), "deriv 1", "deriv x")
        self.assert_fails(PROCESSOR, lean, "structureErrors", "bad deriv value")

    def test_generation_counts(self):
        # 生成の条件の木の数（パターンの木 3,984、直接の木 1,359）に、固定の組を足した数である。
        self.assertEqual(compare.enumerated(6, 7, 4), 3984)
        self.assertEqual(compare.enumerated(9, 11, 3), 1359)
        self.assertEqual(compare.expected_counts(4, 3), dict(pattern=3984 + 53, tree=1359 + 19, parseFail=3))
        self.assertEqual(compare.enumerated(6, 7, 5) + compare.enumerated(9, 11, 4), 41286 + 18684)

    def test_command_line(self):
        with tempfile.TemporaryDirectory(prefix="benitoite-regex-nfa-test-") as temporary:
            root = Path(temporary)
            rust, lean, report = root / "rust.dump", root / "lean.dump", root / "report.json"
            rust.write_text("\n".join(PROCESSOR) + "\n", encoding="utf-8")
            lean.write_text("\n".join(model_of(PROCESSOR)) + "\n", encoding="utf-8")
            self.assertEqual(compare.main([str(rust), str(lean), "--no-counts", "--report", str(report)]), 0)
            self.assertIn('"differences": 0', report.read_text(encoding="utf-8"))
            # 既定は生成の条件の件数を照らすので、この小さい書き出しは通らない。
            self.assertEqual(compare.main([str(rust), str(lean)]), 1)
            lean.write_text("", encoding="utf-8")
            self.assertEqual(compare.main([str(rust), str(lean), "--no-counts"]), 1)


if __name__ == "__main__":
    unittest.main()
