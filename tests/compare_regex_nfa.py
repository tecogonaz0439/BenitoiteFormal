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
- 状態の番号は命令の数より小さく、文字列・パターン・probes の番号は Unicode のスカラー値である（直接の木の
  文字の集まりの区間の端は、サロゲートや範囲の外の番号を意図して含むので、この制限をかけない）。
- 件数を数えるとき（既定）は、処理系の試験の生成の条件（葉と演算の数、大きさの上限、固定の境の入力、
  文字列の決め方）から、組ごとに予定した種類・解析の成否・文字列の列を作り、書き出しと照らす。固定の境の
  入力は組の見出し（パターンの文字列か木）も照らす。列挙した木の見出しは照らさない（列挙の全体を
  ここで作り直さない）。パターンの組・直接の木の組・解析の失敗・文字列の実行・deriv の数も比べる。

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
# 列挙の上限は列挙した木だけにかかり、固定の境の入力は上限と別に足す。
PATTERN_LEAVES, PATTERN_UNARY = 6, 7
TREE_LEAVES, TREE_UNARY = 9, 11
DEFAULT_PATTERN_SIZE, DEFAULT_TREE_SIZE = 4, 3
SCALAR_MAX = 0x10FFFF

# 境の形のパターン（DUMP_BOUNDARY_PATTERNS）。最後の三つは解析に失敗する。
BOUNDARY_PATTERNS = (
    "a{3,5}", "(a{2,3}){3}", "((x{0,2}){0,3})*", "(|)*", "(|)+", "(((a)*){1,}){0,1}", "(a*)*", "((a+)+)+",
    "(((a){1,}){1,}){1,}", "(a?|b?)*", "(a|)+", "(a{0})*", "(a{2}){2,3}", "(a{2,3}){2}", "(a?){2,4}",
    "(|a){0,5}", "(a+){2,3}", "(a{0,2})+", "(a{0,2}){1,2}", "((a){1}){1}", "((a*){1})+", "((a+){1,1})?",
    "(a{2})?", "(a{3,4}){1,2}", "(()()){10}", "a{0}", "(a{3}){0}", "a{3,}", "(ab){2,}", "a|", "|a", "(|)",
    "", ".", "[^a]", r"[\u{7f}-\u{80}]", r"[^\u{7F}]", r"[\u{80}-\u{10FFFF}]*", r"[\u{d7ff}-\u{e000}]",
    r"[^\u{0}-\u{d7ff}\u{e000}-\u{10ffff}]*", r"([?\u{7F}]|[@\u{80}])*c", "((a|b)*c|b)*c",
    "((a|)*)*", "((a?b?)|c?)*", "((a{2})?){2,3}", "a**", "a{2,1}", "(",
)
PARSE_FAILING = frozenset({"a**", "a{2,1}", "("})
# 長い繰り返しと、a の 0・1・999〜1001 回に足す受理の境の長さ。
LONG_PATTERNS = (("a{1000}", ()), ("a{998,}", (997, 998)), ("(a{2,3}){300}", (599, 600, 900, 901)),
                 ("(a?){50,100}", (99, 100, 101)))
# 非 ASCII の離れた区間を 3・5・8 個持つ文字の集まり、順を崩したもの、重なりを含むもの。
SPARSE_CLASSES = (
    ((0x100, 0x110), (0x200, 0x210), (0x300, 0x310)),
    ((0x100, 0x110), (0x200, 0x210), (0x300, 0x310), (0x400, 0x410), (0x500, 0x510)),
    ((0x100, 0x110), (0x800, 0x810), (0x3000, 0x3010), (0xD7F0, 0xD7FF), (0xE000, 0xE010), (0xFFF0, 0xFFFE),
     (0x10000, 0x10010), (0x10FFF0, 0x10FFFF)),
    ((0x300, 0x310), (0x100, 0x110), (0x500, 0x510), (0x200, 0x210), (0x400, 0x410)),
    ((0x100, 0x118), (0x110, 0x120), (0x300, 0x310), (0x305, 0x30A), (0x500, 0x510)),
)


def is_scalar(value):
    return 0 <= value <= SCALAR_MAX and not 0xD800 <= value <= 0xDFFF


def enumerated(leaves, unary, size):
    """葉・単項・二項（連結と選択の二つ）で、葉と演算の数の和が size 以下の木の数。"""
    by_size = [0] * (size + 1)
    if size >= 1:
        by_size[1] = leaves
    for current in range(2, size + 1):
        binary = sum(by_size[left] * by_size[current - 1 - left] for left in range(1, current - 1))
        by_size[current] = by_size[current - 1] * unary + 2 * binary
    return sum(by_size)


def numbers(values):
    return ",".join(map(str, values)) if values else "-"


def text_line(text):
    return "text " + numbers([ord(c) for c in text])


def base_texts():
    """文字列の全体（dump_texts）: {a, b, c} の上の長さ 3 以下、a の 4〜7 回、特別な文字。"""
    texts, layer = [""], [""]
    for _ in range(3):
        layer = [text + c for text in layer for c in "abc"]
        texts += layer
    texts += ["a" * length for length in range(4, 8)]
    texts += ["abab", "ababab", "\n", "\0", "\x7f", "\x80", "\ud7ff", "\ue000", "\U0010ffff", "ab\n", "xxxxx"]
    return texts


def class_texts(texts, ranges):
    """区間の端とその前後の一文字の文字列を足す（dump_class_texts。スカラー値のもの、重複は足さない）。"""
    out = list(texts)
    for lo, hi in ranges:
        for value in (lo - 1 if lo > 0 else None, lo, hi, hi + 1):
            if value is not None and is_scalar(value) and chr(value) not in out:
                out.append(chr(value))
    return out


def tree_cls(*ranges):
    return "( cls" + "".join(f" {lo} {hi}" for lo, hi in ranges) + " )"


def tree_node(head, *parts):
    return f"( {head}" + "".join(" " + part for part in parts) + " )"


def tree_rep(lo, hi, body):
    return f"( rep {lo} {'inf' if hi is None else hi} {body} )"


def fixed_trees():
    """直接作る木の追加 12、一部品を挟んだ繰り返し 2 の見出しの木（dump_tree の形）。"""
    a, b = tree_cls((97, 97)), tree_cls((98, 98))
    three_alt, three_concat = tree_node("alt", a, b, a), tree_node("cat", a, "eps", b)
    a_star = tree_rep(0, None, a)
    return [
        tree_cls((97, 97), (300, 200), (0x100, 0x120)), tree_cls((0xD000, 0xE100)),
        tree_cls((0x10FFFF, 0x200000), (0x110000, 0x120000)), tree_cls((99, 100), (97, 97), (98, 98), (97, 99)),
        tree_cls((0, 0x10FFFF)), three_alt, three_concat, tree_rep(1, 0, a), tree_rep(1000, 1000, tree_node("cat")),
        tree_rep(2, None, tree_node("alt")), tree_rep(2, 4, three_alt), tree_rep(0, None, three_concat),
        tree_rep(0, None, tree_node("cat", a_star)), tree_rep(1, None, tree_node("alt", a_star)),
    ]


def expected_cases(pattern_size, tree_size):
    """組ごとに予定した (種類, 見出しか None, 解析の成否, text の行の列)。見出しは固定の境の入力だけに置く。"""
    texts = tuple(map(text_line, base_texts()))
    cases = []

    def pattern(source, planned, parsed=True):
        header = f"case {len(cases)} pattern {numbers([ord(c) for c in source])}"
        cases.append(("pattern", header, parsed, planned))

    cases += [("pattern", None, True, texts)] * enumerated(PATTERN_LEAVES, PATTERN_UNARY, pattern_size)
    for source in BOUNDARY_PATTERNS:
        pattern(source, texts, source not in PARSE_FAILING)
    pattern("[0-9a-f]{64}", texts + tuple(map(text_line, ("0a" * 32, "0a" * 31, "0a" * 31 + "0g"))))
    for source, edges in LONG_PATTERNS:
        pattern(source, tuple(text_line("a" * length) for length in (0, 1, *edges, 999, 1000, 1001)))
    cases += [("tree", None, True, texts)] * enumerated(TREE_LEAVES, TREE_UNARY, tree_size)
    for tree in fixed_trees():
        cases.append(("tree", f"case {len(cases)} tree {tree}", True, texts))
    for ranges in SPARSE_CLASSES:
        planned = tuple(map(text_line, class_texts(base_texts(), ranges)))
        cases.append(("tree", f"case {len(cases)} tree {tree_cls(*ranges)}", True, planned))
    return cases


def counts_of(cases):
    """予定した組の件数: パターンと直接の木の組、解析の失敗、文字列の実行、deriv（解析した組の実行）。"""
    return dict(pattern=sum(kind == "pattern" for kind, _, _, _ in cases),
                tree=sum(kind == "tree" for kind, _, _, _ in cases),
                parseFail=sum(not parsed for _, _, parsed, _ in cases),
                runs=sum(len(texts) for _, _, _, texts in cases),
                derivLines=sum(len(texts) for _, _, parsed, texts in cases if parsed))


def expected_counts(pattern_size, tree_size):
    return counts_of(expected_cases(pattern_size, tree_size))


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


def scalars(field, *, below=None):
    """番号の列を読む。below が無ければ Unicode のスカラー値に、あれば below より小さい番号に限る。"""
    if field == "-":
        return []
    values = field.split(",")
    if not all(value.isdigit() for value in values):
        raise Malformed(f"bad number list: {field!r}")
    numbers = [int(value) for value in values]
    if below is None and not all(map(is_scalar, numbers)):
        raise Malformed(f"not a Unicode scalar value: {field!r}")
    if below is not None and not all(value < below for value in numbers):
        raise Malformed(f"state outside the {below} instructions: {field!r}")
    return numbers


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
    if kind == "pattern":
        try:
            scalars(words[3])
        except Malformed as error:
            raise Malformed(f"{side}: case {number}: pattern: {error}") from None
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
    size = None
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
    texts = []
    while position < len(lines):
        line = take("text ")
        try:
            length = len(scalars(line[5:]))
        except Malformed as error:
            raise Malformed(f"{side}: case {number}: text: {error}") from None
        texts.append(line)
        if parsed:
            read = 0
            while True:
                state = take("st ").split(" ")
                if len(state) != 4 or state[1] != str(read) or state[3] not in ("0", "1"):
                    raise Malformed(f"{side}: case {number}: bad state line {' '.join(state)!r}")
                try:
                    scalars(state[2], below=size)
                except Malformed as error:
                    raise Malformed(f"{side}: case {number}: {' '.join(state)!r}: {error}") from None
                stats["st"] += 1
                # 実行と同じく、状態の列が空になったら残りを読まない。空でなければ文字列の終わりまで続く。
                if state[2] == "-" or read == length:
                    break
                read += 1
            bit(take("final "), "final ")
        if kind == "pattern":
            bit(take("pfinal "), "pfinal ")
    if not texts:
        raise Malformed(f"{side}: case {number}: no text")
    return kind, parsed, texts, stats


def check_planned(lines, number, kind, parsed, texts, planned):
    """組を生成の条件の予定と照らす: 種類、解析の成否、固定の境の入力の見出し、文字列の列。"""
    planned_kind, header, planned_parsed, planned_texts = planned
    if kind != planned_kind or parsed != planned_parsed:
        raise Malformed(f"case {number}: {kind} parsed={parsed} where the generation has {planned_kind} "
                        f"parsed={planned_parsed}")
    if header is not None and lines[0] != header:
        raise Malformed(f"case {number}: header {lines[0]!r} where the generation has {header!r}")
    if tuple(texts) != tuple(planned_texts):
        index = next((i for i, (a, b) in enumerate(zip(texts, planned_texts)) if a != b),
                     min(len(texts), len(planned_texts)))
        found = brief(texts[index]) if index < len(texts) else None
        wanted = brief(planned_texts[index]) if index < len(planned_texts) else None
        raise Malformed(f"case {number}: {len(texts)} texts where the generation has {len(planned_texts)}; "
                        f"text #{index} is {found!r} where the generation has {wanted!r}")


def brief(line):
    """長い text の行を、先頭と番号の数だけにする（長い繰り返しの文字列は数千字になる）。"""
    return line if len(line) <= 80 else f"{line[:60]}... ({line.count(',') + 1} numbers)"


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


def compare(rust_lines, lean_lines, counts=None, out=print, cases=None):
    """二つの書き出しを比べ、報告の辞書を返す。counts は生成の条件から求めた件数、cases は組ごとの予定
    （expected_cases の形）。どちらも None なら照らさない。"""
    report = dict(version=1, kind="regex-nfa-comparison", cases=0, patternCases=0, treeCases=0, parseOk=0,
                  parseFail=0, runs=0, stateLines=0, instLines=0, clsLines=0, derivLines=0,
                  structureErrors=0, differences=0, expectedCounts=counts, countMismatches=[],
                  plannedCases=None if cases is None else len(cases))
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
    if cases is not None and len(rust) != len(cases):
        fail("structureErrors", f"STRUCTURE processor has {len(rust)} cases where the generation has {len(cases)}")
    for number, (r, l) in enumerate(zip(rust, lean)):
        try:
            kind, parsed, texts, stats = check_case(r, number, "processor")
            kept, derivs, deriv_bad = strip_deriv(l)
            check_case(kept, number, "model")
        except Malformed as error:
            fail("structureErrors", f"STRUCTURE {error}")
            continue
        if cases is not None and number < len(cases):
            # 予定と違っても、件数を数えて行を比べる。件数の違いも別に報告する。
            try:
                check_planned(r, number, kind, parsed, texts, cases[number])
            except Malformed as error:
                fail("structureErrors", f"STRUCTURE {error}")
        report["cases"] += 1
        report[f"{kind}Cases"] += 1
        if kind == "pattern":
            report["parseOk" if parsed else "parseFail"] += 1
        report["runs"] += len(texts)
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
        observed = dict(pattern=report["patternCases"], tree=report["treeCases"], parseFail=report["parseFail"],
                        runs=report["runs"], derivLines=report["derivLines"])
        for name, value in counts.items():
            if observed[name] != value:
                report["countMismatches"].append(dict(name=name, expected=value, observed=observed[name]))
                label = f"{name} cases" if name in ("pattern", "tree", "parseFail") else name
                fail("structureErrors", f"STRUCTURE {label}: expected {value} from the generation, found {observed[name]}")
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
    parser.add_argument("--no-counts", action="store_true", help="do not check the generation (counts and planned cases)")
    parser.add_argument("--report")
    args = parser.parse_args(argv)
    cases = None if args.no_counts else expected_cases(args.pattern_size, args.tree_size)
    counts = None if cases is None else counts_of(cases)
    report = compare(read_lines(args.processor), read_lines(args.model), counts, cases=cases)
    print(summary(report))
    if args.report:
        with open(args.report, "x", encoding="utf-8") as handle:
            json.dump(report, handle, ensure_ascii=False, indent=2)
            handle.write("\n")
    return 0 if passed(report) else 1


if __name__ == "__main__":
    sys.exit(main())
