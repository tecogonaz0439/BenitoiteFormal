"""corpus 27 と table 10 の範囲の独立入力を六入口で検査する（設計書 07-04「Tools and locations」）。Cargo は起動しない。

範囲付きの原子と不透明型・組み込みの呼び出しの範囲の列・型表の範囲の変数と表のデータ・必須の判定の入力
（scopeAcceptance）を、Rust の書き出しや Lean の脱糖から作らずに手で書く。原子の種類別（パス・endpoint）、
Top でない範囲、拒否と理由（notCovered・unknownSource・budgetExceeded）、予算の停止による忘却を確かめる。
全 Top だけ・空の入力の一致を成功の証拠に数えない（Top でない範囲を持つ比較の件数を確かめる）。
"""

import argparse
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

shared = runpy.run_path(str(Path(__file__).with_name("test_named_exchange.py")))
FILES, TOOLS = shared["FILES"], shared["TOOLS"]

OUTPUT = None

STR = {"base": {"name": "String"}}
INT = {"base": {"name": "Integer"}}
UNIT = {"base": {"name": "Unit"}}
TOP = "top"
TREE = {"path": {"tree": ["data"]}}
ATREE = {"path": {"tree": ["data", "a"]}}
API = {"name": {"exact": ["api", "example", "com"]}}
EP443 = {"endpoint": {"host": API, "ports": {"lo": 443, "hi": 443}}}
EP444 = {"endpoint": {"host": API, "ports": {"lo": 443, "hi": 444}}}
EP80_443 = {"endpoint": {"host": API, "ports": {"lo": 80, "hi": 443}}}
# 最小のポートが最大より大きい区間（整形式でない範囲。交換の読者は拒否する）。
INVERTED = {"endpoint": {"host": API, "ports": {"lo": 443, "hi": 80}}}
# 192.168.1.0/24（host bits が 0、prefix が最大長より短い正規形）。
LAN = {"host": {"ip": {"cidr": {"family": "v4", "network": 3232235776, "prefixLen": 24}}}}
EPLAN = {"endpoint": {"host": LAN["host"], "ports": {"lo": 443, "hi": 443}}}


PATH_IN, IO_ERROR_T, REQUEST_IN = "Scope.PathIn", "IOError", "Http.RequestIn"

CATALOG_PATH = shared["ROOT"] / "Benitoite/Exchange/standard/catalog.json"
CATALOG_BYTES = CATALOG_PATH.read_bytes()
CATALOG = json.loads(CATALOG_BYTES)
STANDARD_TABLE = {"revision": CATALOG["revision"], "profile": CATALOG["profile"],
                  "digest": hashlib.sha256(CATALOG_BYTES).hexdigest()}
STANDARD_VIEW = [row["name"] for row in CATALOG["data"] if row["extensible"]]
# 標準の Scope.ScopeError は data 型である（Scope.bnt の宣言。処理系の書き出しも data として書く）。
SCOPE_ERROR_NAME = "Scope.ScopeError"


def opaque(name, r=TOP):
    return {"opaqueApp": {"name": name, "args": [], "ix": {"fixed": r}}}


def opaque_var(name, i=0):
    return {"opaqueApp": {"name": name, "args": [], "ix": {"rvar": i}}}


def atom(name, r=TOP):
    return {"name": {"value": name, "ix": {"fixed": r}}}


def result(a, e):
    return {"data": {"name": "Result", "args": [a, e]}}


SCOPE_ERROR = {"data": {"name": SCOPE_ERROR_NAME, "args": []}}
IO_ERROR = opaque(IO_ERROR_T)
# Http.ClientRequest は五つの欄のレコード（Rust の Http.bnt と同じ欄）。検査済みの要求の値はこのレコードの値を保持し、
# 表のデータ valContents は Http.RequestIn にこの型を与える（設計書 01-12「Held requests and built-in transitions」）。
CLIENT_REQUEST = {"data": {"name": "Http.ClientRequest", "args": []}}
PAIR_SS = {"data": {"name": "Pair", "args": [STR, STR]}}
CHECK_ERROR = {"data": {"name": "Http.RequestCheckError", "args": []}}


def header(names, params, ret, eff=()):
    return {"tparams": [], "neffs": 0, "effParams": [], "names": list(names), "params": list(params),
            "ret": ret, "eff": list(eff), 'tparamKinds': [], 'rangeParams': [], 'proofSteps': None}


def lit(s):
    return {"literal": {"value": {"string": {"value": s}}}}


def ilit(n):
    return {"literal": {"value": {"integer": {"value": n}}}}


def local(i):
    return {"local": {"index": i}}


def prim_call(name, ranges, labels, args):
    return {"call": {"callee": {"primName": {"name": name, "tys": [], "effs": [], "ranges": [{"fixed": r} for r in ranges]}},
                     "labels": labels, "positions": list(range(len(args))), "args": args}}


def core_const(s):
    return {"const": {"value": {"string": {"value": s}}}}


def core_var(i):
    return {"var": {"index": i}}


def core_app(name, ranges, args):
    # 通常の直接呼出しは、値である引数を束縛せず、契約順で適用する（01-12「Functions and calls with contract names」）。
    return {"app": {"callee": {"prim": {"name": name, "tys": [], "effs": [], "ranges": [{"fixed": r} for r in ranges]}},
                    "args": args}}


def definition(key, h, body, core_body, lambda_effects=()):
    return {"name": f"{key[3:]}Def ({key})", "scope": {"inScope": {
        "surface": {"header": h, "body": body, "dictParams": [], "implementation": None, "method": None,
                    "supers": [], "effectiveProofSteps": None, "coverageView": STANDARD_VIEW.copy(), "package": "author"},
        "core": {"header": copy.deepcopy(h), "body": core_body, "lambdaEffects": list(lambda_effects),
                 "supers": []}}}, 'annotations': {}}


def check_path_def(key, pattern, ranges, params=("raw",), param_types=(STR,)):
    """`let r = Scope.checkPathIn[R](pattern: P, path: raw); ()`。"""
    raw = local(0)
    pat = lit(pattern) if isinstance(pattern, str) else pattern
    ty = result(opaque(PATH_IN, ranges[0]), SCOPE_ERROR)
    call = prim_call("Scope.checkPathIn", ranges, ["pattern", "path"], [pat, raw])
    body = {"bind": {"shadow": False, "ty": ty, "expr": call, "rest": {"last": {"expr": "unit"}}}}
    first = core_const(pattern) if isinstance(pattern, str) else core_var(pattern["local"]["index"])
    bound = core_app("Scope.checkPathIn", ranges, [first, core_var(0)])
    core = {"letIn": {"bound": bound, "body": {"ret": {"value": {"const": {"value": "unit"}}}}}}
    return definition(key, header(params, param_types, UNIT), body, core)


def write_def(key, bound_range, call_range):
    """`File.writeTextIn[R](path: p, text: "x")` を、上限 `File.Write[S]` の関数の本体で返す。"""
    ret = result(UNIT, IO_ERROR)
    call = prim_call("File.writeTextIn", [call_range], ["path", "text"], [local(0), lit("x")])
    body = {"last": {"expr": {"returnE": {"ret": ret, "inner": call}}}}
    core = core_app("File.writeTextIn", [call_range], [core_var(0), core_const("x")])
    return definition(key, header(["p"], [opaque(PATH_IN, call_range)], ret, [atom("File.Write", bound_range)]),
                      body, core)


def check_request_def(key, host, lo, hi, ranges):
    """`let r = Http.checkRequestIn[R](hostPattern: H, minimumPort: lo, maximumPort: hi, request: req); ()`。"""
    ty = result(opaque(REQUEST_IN, ranges[0]), CHECK_ERROR)
    call = prim_call("Http.checkRequestIn", ranges, ["hostPattern", "minimumPort", "maximumPort", "request"],
                     [lit(host), ilit(lo), ilit(hi), local(0)])
    body = {"bind": {"shadow": False, "ty": ty, "expr": call, "rest": {"last": {"expr": "unit"}}}}
    args = [core_const(host), {"const": {"value": {"integer": {"value": lo}}}},
            {"const": {"value": {"integer": {"value": hi}}}}, core_var(0)]
    bound = core_app("Http.checkRequestIn", ranges, args)
    core = {"letIn": {"bound": bound, "body": {"ret": {"value": {"const": {"value": "unit"}}}}}}
    return definition(key, header(["req"], [CLIENT_REQUEST], UNIT), body, core)


WIDE = {"body": {"operations": 1000, "items": 1000}, "whole": {"operations": 10000, "items": 10000}}
ZERO = {"body": {"operations": 0, "items": 0}, "whole": {"operations": 0, "items": 0}}
SCOPE = {"patterns": [{"text": "/data/**", "range": TREE}],
         "hosts": [{"text": "api.example.com", "pattern": API}, {"text": "192.168.1.0/24", "pattern": LAN["host"]}],
         "limits": WIDE}

# 定義の鍵と、入口が返す結果（None は受理、それ以外は拒否の理由）。
PATH_CASES = {
    "fn:1": (check_path_def("fn:1", "/data/**", [TREE]), None),
    "fn:2": (check_path_def("fn:2", "/data/**", [ATREE]), "notCovered"),
    "fn:3": (check_path_def("fn:3", local(1), [TREE], ("pattern", "raw"), (STR, STR)), "unknownSource"),
    "fn:4": (check_path_def("fn:4", local(1), [TOP], ("pattern", "raw"), (STR, STR)), None),
    "fn:5": (write_def("fn:5", TREE, ATREE), None),
    "fn:6": (check_request_def("fn:6", "api.example.com", 443, 443, [EP443]), None),
    "fn:7": (check_request_def("fn:7", "api.example.com", 443, 444, [EP443]), "notCovered"),
    "fn:8": (check_request_def("fn:8", "192.168.1.0/24", 443, 443, [EPLAN]), None),
    # 最小が最大より大きいリテラルのポートは整形式の範囲を作らないので、必須の判定は未知（Top）になる。狭い契約は
    # unknownSource で拒否し、Top の契約は受理する。正しい順のリテラルは既知のまま読む。
    "fn:9": (check_request_def("fn:9", "api.example.com", 443, 80, [EP80_443]), "unknownSource"),
    "fn:10": (check_request_def("fn:10", "api.example.com", 443, 80, [TOP]), None),
    "fn:11": (check_request_def("fn:11", "api.example.com", 80, 443, [EP80_443]), None),
}
# 予算の上限 0 の入力。解析は最初の一段で予算を超えて全ての由来を忘れ（forgetAll）、局所に由来を持つ位置は Top に
# なる。狭い契約は budgetExceeded で拒否する。リテラルのパターンは事実によらず既知なので、予算の超過の後も受理する。
BUDGET_CASES = {
    "fn:21": (check_path_def("fn:21", local(1), [TREE], ("pattern", "raw"), (STR, STR)), "budgetExceeded"),
    "fn:22": (check_path_def("fn:22", local(1), [TOP], ("pattern", "raw"), (STR, STR)), None),
    "fn:23": (check_path_def("fn:23", "/data/**", [TREE]), None),
}


def corpus_input(name, cases, limits):
    return {"group": "golden", "name": name, "excluded": [], "dataTypes": [],
            "definitions": [copy.deepcopy(d) for d, _ in cases.values()], "constants": [], "ops": [],
            "effects": [], "primOps": [], "classes": [], "impls": [],
            "issuerEffects": [], "handlerObservations": [], "patternConstants": [],
            "scopeAcceptance": {**copy.deepcopy(SCOPE), "limits": limits}, 'candidates': [], 'aliases': [], 'records': [], 'testers': [], 'externals': [], 'logicCertificates': []}


def builtin_input(name, extra_primitives=(), extra_effects=()):
    effects = ["State", "File.Write", *extra_effects]
    catalog_effects = {row["name"]: row for row in CATALOG["effects"]}
    prims = [{"name": key, "kind": "primitive", "owner": None}
             for key in ("Scope.checkPathIn", "Http.checkRequestIn", *extra_primitives)]
    for effect in effects:
        row = catalog_effects[effect]
        prims.extend({"name": key, "kind": kind, "owner": effect}
                     for kind, keys in (("operation", row["ops"]), ("issuer", row["issuers"]))
                     for key in keys)
    return {"group": "golden", "name": name, "primitives": prims,
            "effects": effects, "dataDecls": []}


def stdlib_input(name):
    return {"group": "golden", "name": name, "functions": [], "impls": [], "standardRefs": []}


def fixtures():
    names = [("range-paths", PATH_CASES, WIDE), ("range-budget", BUDGET_CASES, ZERO)]
    return {
        "corpus": {"version": 29, "standardTable": STANDARD_TABLE, "annotations": {"tailMatch": [0, 0]},
                   "inputs": [corpus_input(n, c, lim) for n, c, lim in names]},
        "builtins": {"version": 10, "standardTable": STANDARD_TABLE, "inputs": [builtin_input(n) for n, _, _ in names]},
        "stdlib": {"version": 10, "standardTable": STANDARD_TABLE,
                   "inputs": [stdlib_input(n) for n, _, _ in names]},
        # 範囲付きの原子を潜在効果に持つ関数の型の照合（通常の網羅性）。
        "coverage": {"version": 8, "seedXor": 0, "randomCases": 0, "boundaryCases": 1, "kinds": {}, "cases": [
            {"name": "ranged-function", "decls": [], "ty": {"kind": "function", "names": ["value"],
             "params": [{"kind": "integer", "args": []}], "ret": {"kind": "integer", "args": []},
             "eff": [atom("File.Write", TREE)]}, "arms": [{"guarded": False, "alts": [{"kind": "wild"}]}],
             "pattern": {"kind": "wild"}, "expected": {"exhaustive": True, "uncovered": None, "unreachable": []},
             "irrefutable": True, "irrefutableWitness": None, "coverageView": [], "package": "author"}]},
        # 範囲付きの値型の照合（プログラムの網羅性）。Ok と Error の二つの腕で網羅する。
        "coverage-program": {"version": 9, "inputs": [
            {"group": "golden", "name": "range-paths", "matches": [{"node": 1,
             "rangeParams": [],
             "scrutineeTy": result(opaque(PATH_IN, TREE), SCOPE_ERROR),
             "arms": [{"alts": [{"con": {"name": "Result.Ok", "args": ["wild"]}}], "guarded": False},
                      {"alts": [{"con": {"name": "Result.Error", "args": ["wild"]}}], "guarded": False}],
             "coverageView": STANDARD_VIEW.copy(), "package": "author"}], "bindings": []},
            {"group": "golden", "name": "range-budget", "matches": [], "bindings": []}]},
    }


def non_top_ranges(value):
    """Top でない範囲の数（範囲の位置の閉じた範囲と、呼び出しの範囲の列の要素）。"""
    if isinstance(value, list):
        return sum(non_top_ranges(v) for v in value)
    if not isinstance(value, dict):
        return 0
    count = 0
    for k, v in value.items():
        if k == "ix" and v.get("fixed", TOP) != TOP:
            count += 1
        if k == "ranges":
            count += sum(1 for r in v if r != {"fixed": TOP})
        count += non_top_ranges(v)
    return count


class RangeExchangeTests(unittest.TestCase):
    def setUp(self):
        self.data = fixtures()
        self.tmp = tempfile.TemporaryDirectory(prefix="benitoite-range-exchange-")
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)

    def run_tool(self, tool, data=None, selected=None, input_name="range-paths"):
        result, report = shared["ExchangeTests"].run_tool(self, tool, data, selected, input_name)
        if OUTPUT is not None:
            sequence = len(list(OUTPUT.glob("call-*")))
            saved = OUTPUT / f"call-{sequence:03d}-{self._testMethodName}-{tool}"
            saved.mkdir()
            for file in self.directory.glob("*.json"):
                (saved / file.name).write_bytes(file.read_bytes())
            (saved / "process.json").write_text(json.dumps({"exit":result.returncode,
                "stdout":result.stdout,"stderr":result.stderr,"tool":tool,
                "selected":selected,"input":input_name},indent=2)+"\n")
        return result, report

    def test_fixture_is_not_all_top(self):
        # 全 Top だけの入力を成功の証拠にしない。種類別に Top でない範囲を持つ。
        self.assertGreaterEqual(non_top_ranges(self.data["corpus"]), 20)
        text = json.dumps(self.data["corpus"])
        for kind in ('"path"', '"endpoint"', '"ip"'):
            self.assertIn(kind, text)

    def test_six_entries(self):
        for tool in TOOLS:
            with self.subTest(tool=tool):
                if tool == "surfaceCheck":
                    continue
                result, report = self.run_tool(tool)
                if tool == "surfaceCheckAll":
                    # 拒否を期待する定義は Rust が受理しない入力なので、不一致として数える（1 で終わる）。
                    self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
                    # Top でない範囲を持つ比較であることを報告の件数で確かめる（corpus の数え方と同じ）。
                    self.assertEqual(report["nonTopRanges"], non_top_ranges(self.data["corpus"]["inputs"]))
                    outcomes = {o["definition"]: o for o in report["outcomes"]}
                    for key, (_, reason) in {**PATH_CASES, **BUDGET_CASES}.items():
                        name = next(n for n in outcomes if n.endswith(f"({key})") or n == key)
                        if reason is None:
                            self.assertEqual(outcomes[name]["category"], "matched", (key, outcomes[name]))
                        else:
                            self.assertEqual(outcomes[name]["category"], "mismatched", key)
                            self.assertIn(f'required check is not covered:', json.dumps(outcomes[name]))
                            self.assertIn(reason, json.dumps(outcomes[name]))
                    continue
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout + json.dumps(report))
                if tool == "desugarDiff":
                    total = len(PATH_CASES) + len(BUDGET_CASES)
                    self.assertEqual(report["golden"]["definitions"],
                                     dict(matched=total, mismatched=0, outside=0, excluded=0))
                    self.assertEqual(report["nonTopRanges"], non_top_ranges(self.data["corpus"]))
                    self.assertGreater(report["nonTopRanges"], 0)
                elif tool == "builtinCheck":
                    self.assertEqual(report["errors"], [])
                    self.assertEqual(report["checkedInputs"], 2)
                elif tool == "coverageDiff":
                    self.assertEqual((report["matched"], report["mismatched"]), (1, 0))
                elif tool == "coverageProgramDiff":
                    self.assertEqual((report["matched"], report["mismatched"]), (1, 0))

    def test_program_coverage_reads_open_range_at_match(self):
        document = self.data["coverage-program"]
        row = document["inputs"][0]["matches"][0]
        row["scrutineeTy"] = result(opaque_var(PATH_IN), SCOPE_ERROR)
        row["rangeParams"] = ["path"]
        process, report = self.run_tool("coverageProgramDiff")
        self.assertEqual(process.returncode, 0, process.stderr)
        self.assertEqual(report["matches"], dict(cases=1, matched=1, mismatched=0,
                                                 outOfScope=0, fuelExhausted=0))

        row["scrutineeTy"] = result(opaque_var(PATH_IN, 1), SCOPE_ERROR)
        process, report = self.run_tool("coverageProgramDiff")
        self.assertEqual(process.returncode, 2)
        self.assertIsNone(report)
        self.assertIn("range variable outside declaration", process.stderr)

        row["scrutineeTy"] = result(opaque(PATH_IN, TREE), SCOPE_ERROR)
        del row["rangeParams"]
        process, report = self.run_tool("coverageProgramDiff")
        self.assertEqual(process.returncode, 2)
        self.assertIsNone(report)
        self.assertIn("missing exchange field: rangeParams", process.stderr)

    def test_groups_are_non_top_at_both_entries(self):
        # 候補以外の範囲が群ごとに残ることを、両入口の個別報告で確かめる。
        for name, cases in (("range-paths", PATH_CASES), ("range-budget", BUDGET_CASES)):
            data = copy.deepcopy(self.data)
            for field in ("corpus", "builtins", "stdlib", "coverage-program"):
                data[field]["inputs"] = [i for i in data[field]["inputs"] if i["name"] == name]
            count = non_top_ranges(data["corpus"])
            self.assertGreater(count, 0, name)
            rejected = sum(reason is not None for _, reason in cases.values())
            for tool in ("desugarDiff", "surfaceCheckAll"):
                with self.subTest(input=name, tool=tool):
                    process, report = self.run_tool(tool, data, input_name=name)
                    self.assertEqual(process.returncode, 0 if tool == "desugarDiff" else 1, process.stderr)
                    self.assertEqual(report["nonTopRanges"], count)
                    self.assertGreater(report["nonTopRanges"], 0)
                    if tool == "desugarDiff":
                        self.assertEqual(report["golden"]["definitions"],
                                         dict(matched=len(cases), mismatched=0, outside=0, excluded=0))
                    else:
                        self.assertEqual(report["counts"], dict(matched=len(cases)-rejected,
                            mismatched=rejected, tailMatchNormalized=0, outOfScope=0, lazyRestriction=0, preparationFailure=0))

    def test_surface_check_reasons(self):
        for input_name, cases in (("range-paths", PATH_CASES), ("range-budget", BUDGET_CASES)):
            for key, (_, reason) in cases.items():
                with self.subTest(input=input_name, key=key):
                    result, report = self.run_tool("surfaceCheck", selected=key, input_name=input_name)
                    if reason is None:
                        self.assertEqual(result.returncode, 0, result.stderr + json.dumps(report))
                        self.assertEqual(report["result"], {"ok": True})
                    else:
                        self.assertEqual(result.returncode, 1, result.stderr + json.dumps(report))
                        self.assertEqual(report["result"]["cover"]["reason"], reason)
                        self.assertEqual(report["result"]["cover"]["key"]["surfacePreorder"], 0)
        # 選んだ定義でなく入口全体でも、最初に拒否した定義と理由を返す。
        result, report = self.run_tool("surfaceCheck")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report["result"]["cover"]["reason"], "notCovered")

    def test_cover_only_effect_bound(self):
        # 上限 File.Write[/data/**] の本体が /data/a/** へ書く（被覆だけの包含）。上限が覆わなければ拒否する。
        data = copy.deepcopy(self.data)
        d = data["corpus"]["inputs"][0]["definitions"][4]
        for part in ("surface", "core"):
            d["scope"]["inScope"][part]["header"]["eff"] = [atom("File.Write", ATREE)]
        d["scope"]["inScope"]["surface"]["body"]["last"]["expr"]["returnE"]["inner"]["call"]["callee"]["primName"]["ranges"] = [{"fixed": TREE}]
        d["scope"]["inScope"]["surface"]["header"]["params"] = [opaque(PATH_IN, TREE)]
        result, report = self.run_tool("surfaceCheck", data, selected="fn:5")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report["result"]["error"]["reason"],
                         "declared effect range does not cover the inferred range")
        # Top の原子は範囲付きの上限に覆われない。
        data = copy.deepcopy(self.data)
        d = data["corpus"]["inputs"][0]["definitions"][4]
        for part in ("surface", "core"):
            d["scope"]["inScope"][part]["header"]["eff"] = [atom("File.Write", TREE)]
        d["scope"]["inScope"]["surface"]["body"]["last"]["expr"]["returnE"]["inner"]["call"]["callee"]["primName"]["ranges"] = [{"fixed": TOP}]
        d["scope"]["inScope"]["surface"]["header"]["params"] = [opaque(PATH_IN, TOP)]
        result, report = self.run_tool("surfaceCheck", data, selected="fn:5")
        self.assertEqual(result.returncode, 1, result.stderr)

    def test_all_top_input_reports_no_ranges(self):
        # 範囲を全て Top にした入力では、比較が一致しても Top でない範囲の数は 0 と報告する。
        data = copy.deepcopy(self.data)

        def to_top(value):
            if isinstance(value, list):
                return [to_top(v) for v in value]
            if not isinstance(value, dict):
                return value
            out = {k: to_top(v) for k, v in value.items()}
            if "ix" in out and "fixed" in out["ix"]:
                out["ix"] = {"fixed": TOP}
            if "ranges" in out:
                out["ranges"] = [{"fixed": TOP} for _ in out["ranges"]]
            return out
        data["corpus"]["inputs"] = to_top(data["corpus"]["inputs"])
        result, report = self.run_tool("desugarDiff", data)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        self.assertEqual(report["nonTopRanges"], 0)

    def test_input_validation(self):
        cases = {
            # 正規形でない CIDR（prefix が最大長）と、host bits が 0 でない CIDR（整形式でない）。
            "noncanonical cidr": ("scopeAcceptance", {"hosts": [{"text": "h", "pattern": {"ip": {"cidr": {
                "family": "v4", "network": 3232235777, "prefixLen": 32}}}}]}),
            "host bits": ("scopeAcceptance", {"hosts": [{"text": "h", "pattern": {"ip": {"cidr": {
                "family": "v4", "network": 3232235777, "prefixLen": 24}}}}]}),
            "missing scope": ("scopeAcceptance", None),
        }
        for label, (field, value) in cases.items():
            with self.subTest(label=label):
                data = copy.deepcopy(self.data)
                target = data["corpus"]["inputs"][0]
                if value is None:
                    target[field] = None
                else:
                    target[field] = {**target[field], **value}
                outcome, _ = self.run_tool("desugarDiff", data)
                self.assertEqual(outcome.returncode, 2, outcome.stdout)
        # プログラムの型に範囲の変数を置かせない。型表でも項目の範囲の変数の個数を超える番号は拒否する。
        data = copy.deepcopy(self.data)
        data["corpus"]["inputs"][0]["definitions"][0]["scope"]["inScope"]["surface"]["header"]["params"] = [
            opaque_var(PATH_IN)]
        outcome, _ = self.run_tool("desugarDiff", data)
        self.assertEqual(outcome.returncode, 2)
        self.assertIn("range variable", outcome.stderr)
        # 標準組込みの署名と範囲条件は、入力から上書きできない。
        for field, value in (
            ("ret", result(opaque_var(PATH_IN, 1), SCOPE_ERROR)),
            ("admitsR", {"covers": {"inner": 0, "outer": 1}}),
        ):
            data = copy.deepcopy(self.data)
            data["builtins"]["inputs"][0]["primitives"][0][field] = value
            outcome, _ = self.run_tool("surfaceCheck", data)
            self.assertEqual(outcome.returncode, 2, outcome.stdout)
            self.assertIn(f"unexpected exchange field: {field}", outcome.stderr)
        # 最小のポートが最大より大きい区間（整形式でない範囲）は、呼び出しの範囲の列に書いても拒否する。
        data = copy.deepcopy(self.data)
        d = data["corpus"]["inputs"][0]["definitions"][5]
        d["scope"]["inScope"]["surface"]["body"]["bind"]["expr"]["call"]["callee"]["primName"]["ranges"] = [{"fixed": INVERTED}]
        outcome, _ = self.run_tool("desugarDiff", data)
        self.assertEqual(outcome.returncode, 2, outcome.stdout)
        self.assertIn("range is not well-formed and canonical", outcome.stderr)
        # 保持する要求の型は型として書く。型の名前の文字列を書いた旧の入力は読まない。
        data = copy.deepcopy(self.data)
        data["builtins"]["inputs"][0]["valContents"] = [{"name": REQUEST_IN, "content": "104:[]"}]
        outcome, _ = self.run_tool("surfaceCheck", data)
        self.assertEqual(outcome.returncode, 2, outcome.stdout)
        self.assertIn("unexpected exchange field: valContents", outcome.stderr)
        # 旧版の入力に必須の判定の入力を置かせない。
        data = copy.deepcopy(self.data)
        data["corpus"]["version"] = 14
        outcome, _ = self.run_tool("desugarDiff", data)
        self.assertEqual(outcome.returncode, 2)




class IntervalSurfaceVersionTests(unittest.TestCase):
    """区間解析の独立交換が現在の埋め込み Surface を読むことを確かめる。"""

    def setUp(self):
        self.interval = runpy.run_path(str(Path(__file__).with_name("test_interval_exchange.py")))
        self.tmp = tempfile.TemporaryDirectory(prefix="benitoite-range-interval-")
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)

    def run_interval(self, label, corpus, mode="analyze"):
        source, report = self.directory / f"{label}.json", self.directory / f"{label}.report.json"
        source.write_text(json.dumps(corpus))
        result = subprocess.run([str(shared["BIN"] / "intervalDiff"), mode, str(source), str(report)],
                                text=True, capture_output=True, timeout=30)
        if OUTPUT is not None:
            saved = OUTPUT / f"interval-{label}"
            saved.mkdir(exist_ok=True)
            (saved / "corpus.json").write_bytes(source.read_bytes())
            if report.exists():
                (saved / "report.json").write_bytes(report.read_bytes())
            (saved / "process.json").write_text(json.dumps({"exit":result.returncode,
                "stdout":result.stdout,"stderr":result.stderr,"mode":mode},indent=2)+"\n")
        return result, self.interval["read_interval_report"](report)

    def domain(self):
        # domain の profile は組み込みの呼び出し（primName）を持つ。範囲の列の欄を書き足す節点がある。
        base = self.interval["extra_fixtures"]()[2]
        # 深さで止まらないよう、test_interval_exchange.py と同じ燃料の初期値を使う。
        self.interval["set_fuel"](base, self.interval["selected_fuel"](base))
        return base

    def test_current_surface_keeps_independent_analysis_and_evaluation(self):
        base = self.domain()
        self.assertEqual(base['surfaceVersion'], 20)
        for mode in ('analyze', 'eval'):
            result, report = self.run_interval(f'v19-{mode}', base, mode)
            self.assertIn(result.returncode, (0, 1), result.stderr)
            self.assertNotIn('invalidInput', json.dumps(report))
            self.assertTrue(report['matched'])

    def test_surface_version_boundaries(self):
        base = self.domain()
        cases = [(f'v{version}', {**copy.deepcopy(base), 'surfaceVersion': version}) for version in (14, 15, 16, 17, 18)]
        rvar = copy.deepcopy(base)
        rvar['inputs'][0]['modules'][0]['definitions'][0]['params'] = [
            {"opaque": {"name": "101:[]", "ix": {"rvar": 0}}}]
        cases.append(('rvar', rvar))
        for label, corpus in cases:
            with self.subTest(label=label):
                result, report = self.run_interval(label, corpus)
                self.assertEqual(result.returncode, 2, result.stdout)
                if label == 'rvar':
                    self.assertEqual(report['invalidInput'], 'range variable outside declaration')


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args, rest = parser.parse_known_args()
    OUTPUT = args.output
    if OUTPUT is not None:
        OUTPUT.mkdir(parents=True, exist_ok=True)
        for name, value in fixtures().items():
            (OUTPUT / f"independent-{name}.json").write_text(json.dumps(value,indent=2)+"\n")
    suite = unittest.defaultTestLoader.loadTestsFromModule(__import__(__name__))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if OUTPUT is not None:
        (OUTPUT / "summary.json").write_text(json.dumps({"testsRun":result.testsRun,
            "failures":len(result.failures),"errors":len(result.errors),
            "skipped":len(result.skipped),"status":"passed" if result.wasSuccessful() else "failed"},indent=2)+"\n")
    raise SystemExit(0 if result.wasSuccessful() else 1)
