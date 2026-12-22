#!/usr/bin/env python3
"""処理系の NFA の書き出しと、形式化の模型の書き出し（tests/RegexNfaDump.lean）を比べる。

使い方: python3 -B tests/compare_regex_nfa.py <処理系の書き出し> <形式化の書き出し>
        [--pattern-size N] [--tree-size N] [--no-counts] [--report <JSON の出力先>]

処理系の試験 nfa_dump_for_formal_comparison が書く行と、形式化の台本が模型から書く行を、組（case）ごとに
比べる。行の形は tests/RegexNfaDump.lean の冒頭に書いた。比べる前に、両方の書き出しの形を確かめる。

- 組の番号は 0 から続き、組ごとに要る行（text と、解析に成功したパターンか直接の木なら nfa・inst・
  probes・cls・st・final、パターンなら pfinal）がそろう。状態の列が空になる前に st の行が尽きない。
- 形式化の側だけにある deriv（導関数の一致）は、各 final の直後にちょうど一つあり、値は final と同じ。
- 書き出しが空なら失敗にする。両方から同じ組が消えても、二つの対応だけでは見つからないためである。
- 件数を数えるとき（既定）は、パターンの組と直接の木の組と解析の失敗の数を、処理系の試験の生成の条件
  （葉と演算の数、大きさの上限、境の形の数）から求めた数と比べる。

期待する一致の結果は持たない。食い違いは、組と項目と文字列を添えて表示する（設計書 07-04
「Scope of the formalization with refinements」）。
"""

import argparse
from collections import Counter
import json
import sys

# 処理系の試験 nfa_dump_for_formal_comparison（crates の string_pattern の nfa_tests）の生成の条件。
# パターンの組は六つの葉と七つの量指定子と二項の連結・選択で、葉と演算の数が上限以下の全ての木と、
# 境の形 48、[0-9a-f]{64}、長い繰り返し 4 である。直接の木の組は九つの葉と十一の単項（九つの繰り返しと
# 部品が一つの連結・選択）と二項で、上限以下の全ての木と、追加の木 12、一部品を挟んだ繰り返し 2、
# 離れた区間の文字の集まり 5 である。解析に失敗するのは境の形の三つ（a**・a{2,1}・(）である。
PATTERN_LEAVES, PATTERN_UNARY = 6, 7
TREE_LEAVES, TREE_UNARY = 9, 11
FIXED_PATTERNS = 48 + 1 + 4
FIXED_TREES = 12 + 2 + 5
PARSE_FAILURES = 3
DEFAULT_PATTERN_SIZE, DEFAULT_TREE_SIZE = 4, 3


def enumerated(leaves, unary, size):
    """葉・単項・二項（連結と選択の二つ）で、葉と演算の数の和が size 以下の木の数。"""
    by_size = [0] * (size + 1)
    if size >= 1:
        by_size[1] = leaves
    for current in range(2, size + 1):
        binary = sum(by_size[left] * by_size[current - 1 - left] for left in range(1, current - 1))
        by_size[current] = by_size[current - 1] * unary + 2 * binary
    return sum(by_size)


def expected_counts(pattern_size, tree_size):
    return dict(pattern=enumerated(PATTERN_LEAVES, PATTERN_UNARY, pattern_size) + FIXED_PATTERNS,
                tree=enumerated(TREE_LEAVES, TREE_UNARY, tree_size) + FIXED_TREES,
                parseFail=PARSE_FAILURES)


class Malformed(ValueError):
    """書き出しの形の誤り。"""


def split_cases(lines, side):
    cases = []
    for number, line in enumerate(lines, 1):
        if line.startswith("case "):
            cases.append([line])
        elif cases:
            cases[-1].append(line)
        else:
            raise Malformed(f"{side}: line {number} before the first case: {line!r}")
    return cases


def scalars(field):
    if field == "-":
        return []
    values = field.split(",")
    if not all(value.isdigit() for value in values):
        raise Malformed(f"bad number list: {field!r}")
    return [int(value) for value in values]


def show_text(line):
    """text の行を、表示する文字列にする。"""
    try:
        return repr("".join(chr(value) for value in scalars(line[5:])))
    except (Malformed, ValueError):
        return repr(line)


def strip_deriv(lines):
    """形式化の側の deriv を final と照らして除く。返すのは除いた行と、deriv の数と、final との違い。"""
    kept, count, bad = [], 0, None
    text = None
    position = 0
    while position < len(lines):
        line = lines[position]
        position += 1
        if line.startswith("deriv "):
            raise Malformed(f"deriv without a preceding final: {line!r}")
        if line.startswith("text "):
            text = line
        kept.append(line)
        if line.startswith("final "):
            following = lines[position] if position < len(lines) else None
            position += 1
            if following is None or not following.startswith("deriv "):
                raise Malformed(f"final is not followed by deriv: next line {following!r}")
            value = following[6:]
            if value not in ("0", "1"):
                raise Malformed(f"bad deriv value: {following!r}")
            count += 1
            if value != line[6:] and bad is None:
                bad = (text, line[6:], value)
    return kept, count, bad


def check_case(lines, number, side):
    """一つの組の形を確かめ、種類と、解析の成否と、文字列の数を返す。"""
    words = lines[0].split(" ")
    if len(words) < 4 or words[1] != str(number) or words[2] not in ("pattern", "tree"):
        raise Malformed(f"{side}: case {number}: bad header {lines[0]!r}")
    kind = words[2]
    if kind == "pattern" and len(words) != 4:
        raise Malformed(f"{side}: case {number}: bad pattern header {lines[0]!r}")
    position = 1

    def take(prefix):
        nonlocal position
        if position >= len(lines) or not lines[position].startswith(prefix):
            found = lines[position] if position < len(lines) else None
            raise Malformed(f"{side}: case {number}: expected {prefix.strip()!r}, found {found!r}")
        position += 1
        return lines[position - 1]

    def bit(line, prefix):
        value = line[len(prefix):]
        if value not in ("0", "1"):
            raise Malformed(f"{side}: case {number}: bad value {line!r}")

    parsed = True
    if kind == "pattern":
        line = take("parse ")
        if line == "parse fail":
            parsed = False
        elif not line.startswith("parse ok "):
            raise Malformed(f"{side}: case {number}: bad parse line {line!r}")
    stats = Counter()
    if parsed:
        header = take("nfa ").split(" ")
        if len(header) != 5 or header[1] != "start" or header[3] != "size" or not (
                header[2].isdigit() and header[4].isdigit()) or not int(header[2]) < int(header[4]):
            raise Malformed(f"{side}: case {number}: bad nfa line {' '.join(header)!r}")
        size = int(header[4])
        classes = []
        for index in range(size):
            inst = take("inst ").split(" ")
            targets = inst[3:]
            shape = {"M": 0, "C": 1, "S": 2}.get(inst[2] if len(inst) > 2 else None)
            if inst[1] != str(index) or shape is None or len(targets) != shape or not all(
                    target.isdigit() and int(target) < size for target in targets):
                raise Malformed(f"{side}: case {number}: bad instruction {' '.join(inst)!r}")
            if inst[2] == "C":
                classes.append(index)
        probes = scalars(take("probes ")[7:])
        if not probes or probes != sorted(set(probes)):
            raise Malformed(f"{side}: case {number}: probes are empty or not increasing")
        for index in classes:
            row = take("cls ").split(" ")
            if len(row) != 3 or row[1] != str(index) or len(row[2]) != len(probes) or set(row[2]) - {"0", "1"}:
                raise Malformed(f"{side}: case {number}: bad class line for instruction {index}")
        stats["inst"] += size
        stats["cls"] += len(classes)
    texts = 0
    while position < len(lines):
        line = take("text ")
        length = len(scalars(line[5:]))
        texts += 1
        if parsed:
            read = 0
            while True:
                state = take("st ").split(" ")
                if len(state) != 4 or state[1] != str(read) or state[3] not in ("0", "1"):
                    raise Malformed(f"{side}: case {number}: bad state line {' '.join(state)!r}")
                scalars(state[2])
                stats["st"] += 1
                # 実行と同じく、状態の列が空になったら残りを読まない。空でなければ文字列の終わりまで続く。
                if state[2] == "-" or read == length:
                    break
                read += 1
            bit(take("final "), "final ")
        if kind == "pattern":
            bit(take("pfinal "), "pfinal ")
    if texts == 0:
        raise Malformed(f"{side}: case {number}: no text")
    return kind, parsed, texts, stats


def describe_source(header):
    parts = header.split(" ", 3)
    if parts[2] == "pattern":
        return "pattern " + show_text("text " + parts[3])
    return "tree " + parts[3]


def item(line):
    if line is None:
        return "(none)"
    words = line.split(" ")
    if words[0] in ("inst", "cls"):
        return f"{words[0]} #{words[1]}"
    if words[0] == "st":
        return f"states after {words[1]} chars"
    return words[0]


def compare(rust_lines, lean_lines, counts=None, out=print):
    """二つの書き出しを比べ、報告の辞書を返す。counts は生成の条件から求めた件数（None なら照らさない）。"""
    report = dict(version=1, kind="regex-nfa-comparison", cases=0, patternCases=0, treeCases=0, parseOk=0,
                  parseFail=0, runs=0, stateLines=0, instLines=0, clsLines=0, derivLines=0,
                  structureErrors=0, differences=0, expectedCounts=counts, countMismatches=[])
    shown = 0

    def fail(field, message):
        nonlocal shown
        report[field] += 1
        if shown < 20:
            out(message)
        shown += 1

    try:
        rust = split_cases(rust_lines, "processor")
        lean = split_cases(lean_lines, "model")
    except Malformed as error:
        fail("structureErrors", f"STRUCTURE {error}")
        return report
    if not rust or not lean:
        fail("structureErrors", f"STRUCTURE empty output: processor {len(rust)} cases, model {len(lean)} cases")
        return report
    if len(rust) != len(lean):
        fail("structureErrors", f"STRUCTURE case count differs: processor {len(rust)}, model {len(lean)}")
    for number, (r, l) in enumerate(zip(rust, lean)):
        try:
            kind, parsed, texts, stats = check_case(r, number, "processor")
            kept, derivs, deriv_bad = strip_deriv(l)
            check_case(kept, number, "model")
        except Malformed as error:
            fail("structureErrors", f"STRUCTURE {error}")
            continue
        report["cases"] += 1
        report[f"{kind}Cases"] += 1
        if kind == "pattern":
            report["parseOk" if parsed else "parseFail"] += 1
        report["runs"] += texts
        report["stateLines"] += stats["st"]
        report["instLines"] += stats["inst"]
        report["clsLines"] += stats["cls"]
        report["derivLines"] += derivs
        first, text = None, None
        for index in range(max(len(r), len(kept))):
            a = r[index] if index < len(r) else None
            b = kept[index] if index < len(kept) else None
            if a is not None and a.startswith("text "):
                text = a
            if a != b:
                first = (a, b)
                break
        if first is None and deriv_bad is None:
            continue
        lines = [f"DIFF {number} {describe_source(r[0])}"]
        if first is not None:
            a, b = first
            where = item(a if a is not None else b)
            if text is not None and where.startswith(("states", "final", "pfinal")):
                where += " of text " + show_text(text)
            lines += [f"  first difference at {where}", f"  processor: {a}", f"  model:     {b}"]
        if deriv_bad is not None:
            text, nfa, deriv = deriv_bad
            lines.append(f"  model NFA {nfa} differs from derivatives {deriv} on text {show_text(text or 'text -')}")
        fail("differences", "\n".join(lines))
    if counts is not None:
        observed = dict(pattern=report["patternCases"], tree=report["treeCases"], parseFail=report["parseFail"])
        for name, value in counts.items():
            if observed[name] != value:
                report["countMismatches"].append(dict(name=name, expected=value, observed=observed[name]))
                fail("structureErrors", f"STRUCTURE {name} cases: expected {value} from the generation, found {observed[name]}")
    return report


def passed(report):
    return report["cases"] > 0 and report["structureErrors"] == 0 and report["differences"] == 0


def summary(report):
    names = ("cases", "patternCases", "treeCases", "parseOk", "parseFail", "runs", "stateLines", "instLines",
             "clsLines", "derivLines", "structureErrors", "differences")
    return "summary " + " ".join(f"{name}={report[name]}" for name in names)


def read_lines(path):
    with open(path, encoding="utf-8") as handle:
        return handle.read().splitlines()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("processor")
    parser.add_argument("model")
    parser.add_argument("--pattern-size", type=int, default=DEFAULT_PATTERN_SIZE)
    parser.add_argument("--tree-size", type=int, default=DEFAULT_TREE_SIZE)
    parser.add_argument("--no-counts", action="store_true", help="do not check the counts of the generation")
    parser.add_argument("--report")
    args = parser.parse_args(argv)
    counts = None if args.no_counts else expected_counts(args.pattern_size, args.tree_size)
    report = compare(read_lines(args.processor), read_lines(args.model), counts)
    print(summary(report))
    if args.report:
        with open(args.report, "x", encoding="utf-8") as handle:
            json.dump(report, handle, ensure_ascii=False, indent=2)
            handle.write("\n")
    return 0 if passed(report) else 1


if __name__ == "__main__":
    sys.exit(main())
