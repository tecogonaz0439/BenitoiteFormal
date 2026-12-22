#!/usr/bin/env python3
"""tests/compare_regex_nfa.py の試験。処理系と Lean のビルドなしで、小さい書き出しを手で作って与える。

欠落・重複・状態の順の入れ替え・所属の違い・空の出力・deriv の欠落と重複と値の違い、生成の条件の予定
と違う文字列の列と見出し、範囲の外の状態の番号とスカラー値でない文字の番号が、全て失敗になることを
確かめる。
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

# 上の書き出しの、生成の条件の予定（expected_cases の形）。
PLAN = [
    ("pattern", "case 0 pattern 40,97,41,42", True, ("text -", "text 97,98")),
    ("tree", "case 1 tree ( alt )", True, ("text 97",)),
    ("pattern", "case 2 pattern 40", False, ("text 97",)),
]
COUNTS = compare.counts_of(PLAN)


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
    def run_compare(self, rust, lean, counts=None, cases=None):
        messages = []
        report = compare.compare(rust, lean, counts, out=messages.append, cases=cases)
        return report, "\n".join(messages)

    def assert_fails(self, rust, lean, field, needle, counts=None, cases=None):
        report, messages = self.run_compare(rust, lean, counts, cases)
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
        counts = compare.expected_counts(4, 3)
        self.assertEqual({name: counts[name] for name in ("pattern", "tree", "parseFail")},
                         dict(pattern=3984 + 53, tree=1359 + 19, parseFail=3))
        self.assertEqual(compare.enumerated(6, 7, 5) + compare.enumerated(9, 11, 4), 41286 + 18684)
        # 文字列の実行: 全ての組に 55 の文字列、長い繰り返し 4 組はその 55 の代わりに 5・7・9・8 の長さ、
        # [0-9a-f]{64} に 3、離れた区間の文字の集まりに端とその前後の一文字の文字列 97。deriv は解析に
        # 失敗した 3 組（55 ずつ）を除く。
        runs = 5415 * 55 - 4 * 55 + (5 + 7 + 9 + 8) + 3 + 97
        self.assertEqual((counts["runs"], counts["derivLines"]), (runs, runs - 3 * 55))
        self.assertEqual(runs, 297734)
        # 大きい組（上限 5・4）は 60,042 組である。
        larger = compare.expected_counts(5, 4)
        self.assertEqual(larger["pattern"] + larger["tree"], 60042)

    def test_planned_cases(self):
        report, messages = self.run_compare(PROCESSOR, model_of(PROCESSOR), COUNTS, PLAN)
        self.assertTrue(compare.passed(report), messages)
        self.assertEqual((report["plannedCases"], report["runs"], report["derivLines"]), (3, 4, 3))
        self.assertEqual(COUNTS, dict(pattern=2, tree=1, parseFail=1, runs=4, derivLines=3))

    def assert_plan_fails(self, rust, needle):
        """両方から同じように変えた書き出しが、生成の条件の予定と件数で断られること。"""
        report = self.assert_fails(rust, model_of(rust), "structureErrors", needle, COUNTS, PLAN)
        self.assertEqual(report["differences"], 0)
        return report

    def test_run_removed_from_both(self):
        # 組 0 の後半の実行（text 97,98 から pfinal 0 まで）を両側から消す。形と行の比較は通る。
        rust = replaced(PROCESSOR, "text 97,98\nst 0 1,0 1\nst 1 1,0 1\nst 2 - 0\nfinal 0\npfinal 0\n", "")
        report, messages = self.run_compare(rust, model_of(rust))
        self.assertTrue(compare.passed(report), messages)
        report = self.assert_plan_fails(rust, "case 0: 1 texts where the generation has 2")
        self.assertIn(dict(name="runs", expected=4, observed=3), report["countMismatches"])
        # 件数だけを照らしても見つかる。
        self.assert_fails(rust, model_of(rust), "structureErrors", "runs: expected 4", COUNTS)

    def test_run_duplicated_in_both(self):
        run = "text -\nst 0 1,0 1\nfinal 1\npfinal 1\n"
        rust = replaced(PROCESSOR, run, run + run)
        self.assert_plan_fails(rust, "case 0: 3 texts where the generation has 2")
        # 一つの文字列を別の文字列の重複に置き換えると、件数は同じでも予定と違う。
        rust = replaced(PROCESSOR, "text 97,98\nst 0 1,0 1\nst 1 1,0 1\nst 2 - 0\nfinal 0\npfinal 0\n", run)
        report = self.assert_plan_fails(rust, "text #1 is 'text -' where the generation has 'text 97,98'")
        self.assertNotIn("runs", {row["name"] for row in report["countMismatches"]})

    def test_run_removed_from_parse_failure(self):
        # 解析に失敗した組に文字列が二つある予定で、一つを両側から消す。
        plan = PLAN[:2] + [("pattern", "case 2 pattern 40", False, ("text 97", "text 98"))]
        full = PROCESSOR + ["text 98", "pfinal 0"]
        report, messages = self.run_compare(full, model_of(full), compare.counts_of(plan), plan)
        self.assertTrue(compare.passed(report), messages)
        report = self.assert_fails(PROCESSOR, model_of(PROCESSOR), "structureErrors",
                                   "case 2: 1 texts where the generation has 2", compare.counts_of(plan), plan)
        self.assertIn(dict(name="runs", expected=5, observed=4), report["countMismatches"])

    def test_fixed_tree_replaced(self):
        # 固定の木を別の木に置き換える（両側で同じ）。命令と実行は同じでも見出しが予定と違う。
        rust = replaced(PROCESSOR, "case 1 tree ( alt )", "case 1 tree ( cat ( alt ) )")
        report, messages = self.run_compare(rust, model_of(rust), COUNTS)
        self.assertTrue(compare.passed(report), messages)
        self.assert_plan_fails(rust, "case 1: header 'case 1 tree ( cat ( alt ) )'")
        # 固定のパターンを別のパターンに、解析の成否を逆に、組の種類を入れ替える。
        self.assert_plan_fails(replaced(PROCESSOR, "case 0 pattern 40,97,41,42", "case 0 pattern 40,98,41,42"),
                               "case 0: header")
        self.assert_plan_fails(replaced(PROCESSOR, "case 2 pattern 40\nparse fail\ntext 97\npfinal 0",
                                        "case 2 tree ( alt )\nnfa start 0 size 1\ninst 0 M\nprobes 0,1\n"
                                        "text 97\nst 0 - 0\nfinal 0"),
                               "case 2: tree parsed=True where the generation has pattern parsed=False")
        # 見出しを置かない組（列挙した木）は、見出しを照らさない。
        plan = [(kind, None if number == 1 else header, parsed, texts)
                for number, (kind, header, parsed, texts) in enumerate(PLAN)]
        report, messages = self.run_compare(rust, model_of(rust), COUNTS, plan)
        self.assertTrue(compare.passed(report), messages)

    def test_plan_case_count(self):
        rust = without_case(PROCESSOR, 2)
        self.assert_fails(rust, model_of(rust), "structureErrors", "processor has 2 cases where the generation has 3",
                          cases=PLAN)

    def test_numbers_out_of_range(self):
        # 状態の番号は命令の数（3）より小さい。両側に同じ行があっても断る。
        rust = replaced(PROCESSOR, "st 1 1,0 1", "st 1 1,999 1")
        self.assert_fails(rust, model_of(rust), "structureErrors", "state outside the 3 instructions")
        rust = replaced(PROCESSOR, "st 0 - 0", "st 0 1 0")
        self.assert_fails(rust, model_of(rust), "structureErrors", "state outside the 1 instructions")
        # 文字列・パターン・probes の番号は Unicode のスカラー値である。
        for old, new in (("text 97\nst 0 - 0", "text 55296\nst 0 - 0"),
                         ("text 97\npfinal 0", "text 1114112\npfinal 0"),
                         ("case 2 pattern 40", "case 2 pattern 57343"),
                         ("probes 0,1", "probes 0,55296")):
            rust = replaced(PROCESSOR, old, new)
            with self.subTest(new=new):
                self.assert_fails(rust, model_of(rust), "structureErrors", "not a Unicode scalar value")
        # 直接の木の文字の集まりの区間の端は、サロゲートや範囲の外の番号を含んでよい。
        rust = replaced(PROCESSOR, "case 1 tree ( alt )", "case 1 tree ( cls 55296 57343 1114112 2097152 )")
        report, messages = self.run_compare(rust, model_of(rust))
        self.assertTrue(compare.passed(report), messages)

    def test_generation_plan(self):
        # 既定の予定: 組の数、固定の境の入力の見出しの位置と形、文字列の数。
        cases = compare.expected_cases(4, 3)
        self.assertEqual(len(cases), 5415)
        self.assertEqual(compare.counts_of(cases), compare.expected_counts(4, 3))
        headers = {number: header for number, (_, header, _, _) in enumerate(cases) if header is not None}
        self.assertEqual(sorted(headers), list(range(3984, 4037)) + list(range(5396, 5415)))
        self.assertEqual(headers[4029], "case 4029 pattern 97,42,42")
        self.assertEqual([cases[number][2] for number in (4028, 4029, 4030, 4031, 4032)],
                         [True, False, False, False, True])
        self.assertEqual(headers[4035], "case 4035 pattern 40,97,123,50,44,51,125,41,123,51,48,48,125")
        self.assertEqual(len(cases[4035][3]), 9)
        self.assertEqual(headers[5408], "case 5408 tree ( rep 0 inf ( cat ( rep 0 inf ( cls 97 97 ) ) ) )")
        self.assertEqual(headers[5409], "case 5409 tree ( rep 1 inf ( alt ( rep 0 inf ( cls 97 97 ) ) ) )")
        self.assertIn(" 65520 65534 65536 65552 ", headers[5412])
        self.assertEqual([len(cases[number][3]) for number in range(5410, 5415)], [67, 75, 80, 75, 75])
        # 長い繰り返しの文字列の違いは、先頭と番号の数で表示する。
        report, messages = self.run_compare(PROCESSOR, model_of(PROCESSOR), cases=[
            PLAN[0][:3] + (("text -", "text " + ",".join(["97"] * 900)),), *PLAN[1:]])
        self.assertIn("where the generation has 'text 97,97,", messages)
        self.assertIn("... (900 numbers)'", messages)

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
