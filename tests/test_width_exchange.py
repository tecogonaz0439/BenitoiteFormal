"""手書きの JSON を最終交換形式の実行器へ渡し、幅付きの数を検査する。

各幅の脱糖・型検査が交換の境界で抜ける退行を捕まえる。Rust の出力に
依存しない手書きの入力で接続を独立に検査する。
期待するコアは JSON の固定した束縛の形であり、Lean の脱糖から生成しない。
"""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root, processor_root
sys.path.pop(0)

ROOT = formal_root()
sys.path.insert(0, str(ROOT / "scripts/check"))
from formal_plan import _DOCUMENT_VERSIONS
sys.path.pop(0)

FIXTURE = Path(__file__).with_name("width-exchange.json")
OUTPUT = None
BIN = ROOT / ".lake/build/bin"
CATALOG = ROOT / "Benitoite/Exchange/standard/catalog.json"


def base(name):
    return {"base": {"name": name}}


def header(ret, params=()):
    return {"tparams": [], "neffs": 0, "names": ["x"] if len(params) == 1 else ["left", "right"] if len(params) == 2 else [], "params": list(params), "ret": ret, "eff": [], 'tparamKinds': [], 'effParams': [], 'rangeParams': [], 'proofSteps': None}


def primitive(name):
    return {"name": name, "kind": "primitive", "owner": None}


def definition(index, name, ret, expr, core, params=(), *, view):
    h = header(ret, params)
    return {"name": f"{name} (fn:{index})", "scope": {"inScope": {
        "surface": {"package": "author", "coverageView": view, "header": h, "body": {"last": {"expr": {"returnE": {"ret": ret, "inner": expr}}}},
                    "dictParams": [], "implementation": None, "method": None, "supers": [], "effectiveProofSteps": None},
        "core": {"header": h, "body": core, "lambdaEffects": [], "supers": []}}}, 'annotations': {}}


def inputs():
    fixture = json.loads(FIXTURE.read_text())
    catalog_bytes = CATALOG.read_bytes()
    catalog = json.loads(catalog_bytes)
    view = [row["name"] for row in catalog["data"] if row["extensible"]]
    catalog_operators = {
        (row["op"], json.dumps(row["operand"], sort_keys=True)): row["name"]
        for row in catalog["operators"]
    }
    defs, prims = [], []
    for row in fixture["literals"] + fixture["directNegations"]:
        expr = row.get("surface", {"literal": {"value": row["value"]}})
        defs.append(definition(len(defs), row["name"], base(row["type"]), expr,
                               {"ret": {"value": {"const": {"value": row["value"]}}}}, view=view))
    for op in fixture["operators"]:
        ty = op["operand"]
        name = catalog_operators.get(
            (op["op"], json.dumps(ty, sort_keys=True)), op["name"])
        unary = op["op"] == "neg"
        params = [ty] if unary else [ty, ty]
        expr = ({"neg": {"operand": ty, "inner": {"local": {"index": 0}}}} if unary else
                {"binary": {"op": op["op"], "operand": ty,
                            "lhs": {"local": {"index": 1}}, "rhs": {"local": {"index": 0}}}})
        core = json.loads(json.dumps(fixture["negCore" if unary else "binaryCore"])
                          .replace("$primitive", name))
        defs.append(definition(len(defs), name, ty, expr, core, params, view=view))
        prims.append(primitive(name))
    # 補間には各幅の変換の型と純粋性が必要であり、名前の受理だけでは足りない。
    for ty in ["Integer8", "Integer16", "Integer32", "UnsignedInteger16",
               "UnsignedInteger32", "UnsignedInteger64", "Float32", "UnsignedInteger8"]:
        name = f"{'Byte' if ty == 'UnsignedInteger8' else ty}.toString"
        expr = {"interpolation": {"parts": [{"converted": {"ty": base(ty)}}],
                                  "es": [{"local": {"index": 0}}],
                                  "converters": [{"primName": {"name": name, "tys": [], "effs": [], 'ranges': []}}]}}
        core = json.loads(json.dumps(fixture["interpolationCore"]).replace("$primitive", name))
        defs.append(definition(len(defs), name, base("String"), expr, core, [base(ty)], view=view))
        prims.append(primitive(name))
    identity = {"group": "golden", "name": "width-exchange"}
    table = {"revision": catalog["revision"], "profile": catalog["profile"],
             "digest": hashlib.sha256(catalog_bytes).hexdigest()}
    # 固定資料の旧版ではなく、比較の台本が指定する現行の corpus の版で書き出す。
    corpus = {"version": _DOCUMENT_VERSIONS["corpus"], "standardTable": table, "annotations": {"tailMatch": [0, 0]},
              "inputs": [{**identity, "dataTypes": [], "excluded": [], "definitions": defs, "constants": [], "patternConstants": [],
                          "ops": [], "effects": [], "primOps": [], "issuerEffects": [], "handlerObservations": [],
                          "classes": [], "impls": [], 'candidates': [], 'aliases': [], 'records': [], 'testers': [], 'externals': [], 'logicCertificates': [], 'scopeAcceptance': {'patterns': [], 'hosts': [], 'limits': {'body': {'operations': 1000000, 'items': 1000000}, 'whole': {'operations': 10000000, 'items': 10000000}}}}]}
    builtins = {"version": fixture["exchangeVersions"]["types"], "standardTable": table,
                "inputs": [{**identity, "primitives": prims, "effects": ["State"], "dataDecls": []}]}
    stdlib = {"version": fixture["exchangeVersions"]["types"], "standardTable": table,
              "inputs": [{**identity, "functions": [], "impls": [], "standardRefs": []}]}
    return corpus, builtins, stdlib


class WidthExchangeTests(unittest.TestCase):
    def view(self, corpus):
        return corpus["inputs"][0]["definitions"][0]["scope"]["inScope"]["surface"]["coverageView"]

    def run_input(self, name, corpus, builtins, stdlib):
        directory = (OUTPUT if OUTPUT is not None else processor_root() / "target/p3a-gate/width-exchange") / name
        directory.mkdir(parents=True, exist_ok=True)
        paths = []
        for file, value in [("corpus.json", corpus), ("builtins.json", builtins), ("stdlib-decls.json", stdlib)]:
            path = directory / file
            path.write_text(json.dumps(value) + "\n")
            paths.append(str(path))
        results = {}
        for tool, args in [("surfaceCheck", [*paths, "golden", "width-exchange"]),
                           ("desugarDiff", paths), ("builtinCheck", paths),
                           ("surfaceCheckAll", paths)]:
            report = directory / f"{tool}-report.json"
            report.unlink(missing_ok=True)
            result = subprocess.run([str(BIN / tool), *args, str(report)],
                                    capture_output=True, text=True, timeout=5)
            results[tool] = (result, json.loads(report.read_text()) if report.exists() else None)
        return results

    def test_literals_negation_operators_and_interpolation(self):
        corpus, builtins, stdlib = inputs()
        results = self.run_input("valid", corpus, builtins, stdlib)
        count = len(corpus["inputs"][0]["definitions"])
        for tool, (result, report) in results.items():
            with self.subTest(tool=tool):
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIsNotNone(report)
                if tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": True})
                    self.assertEqual(report["definitions"], count)
                elif tool == "desugarDiff":
                    self.assertEqual(report["golden"]["definitions"],
                                     {"matched": count, "mismatched": 0, "outside": 0, "excluded": 0})
                elif tool == "builtinCheck":
                    self.assertEqual(report["errors"], [])
                    self.assertEqual(report["inputs"][0]["converted"], len(builtins["inputs"][0]["primitives"]))
                else:
                    self.assertEqual(report["counts"]["matched"], count)
                    self.assertEqual(report["fullyCheckedInputs"], 1)
                    self.assertEqual(report["excludedInputs"], 0)

    def test_invalid_width_and_unsigned_values(self):
        cases = [("unknown-type", "Integer128", {"integer": {"value": 1}}, "unknown base type"),
                 ("unknown-constant", "Integer8", {"integer128": {"value": 1}}, "no inductive constructor matched"),
                 ("negative-byte", "Byte", {"byte": {"value": -1}}, "Nat"),
                 ("negative-u16", "UnsignedInteger16", {"unsignedInteger16": {"value": -1}}, "negative unsigned"),
                 ("negative-u32", "UnsignedInteger32", {"unsignedInteger32": {"value": -1}}, "negative unsigned"),
                 ("negative-u64", "UnsignedInteger64", {"unsignedInteger64": {"value": -1}}, "negative unsigned"),
                 ("wide-float-bits", "Float32", {"float32": {"bits": 4294967296}}, "outside 32-bit"),
                 ("negative-float-bits", "Float32", {"float32": {"bits": -1}}, "Nat")]
        for name, ty, value, reason in cases:
            with self.subTest(case=name):
                corpus, builtins, stdlib = inputs()
                corpus["inputs"][0]["definitions"] = [definition(0, name, base(ty),
                    {"literal": {"value": value}}, {"ret": {"value": {"const": {"value": value}}}},
                    view=self.view(corpus))]
                results = self.run_input(name, corpus, builtins, stdlib)
                for tool in ("surfaceCheck", "desugarDiff", "surfaceCheckAll"):
                    with self.subTest(tool=tool):
                        result, report = results[tool]
                        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                        self.assertIn(reason, result.stderr + json.dumps(report))

    def test_unsigned_zero_negation_is_rejected(self):
        corpus, builtins, stdlib = inputs()
        expr = {"neg": {"operand": base("UnsignedInteger16"),
                "inner": {"literal": {"value": {"unsignedInteger16": {"value": 0}}}}}}
        corpus["inputs"][0]["definitions"] = [definition(0, "unsigned-negation", base("UnsignedInteger16"),
            expr, {"ret": {"value": {"const": {"value": "unit"}}}}, view=self.view(corpus))]
        results = self.run_input("unsigned-negation", corpus, builtins, stdlib)
        for tool in ("surfaceCheck", "surfaceCheckAll"):
            with self.subTest(tool=tool):
                result, report = results[tool]
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                if tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": False, "error": {
                        "path": [0, 0, 1, 0, 0], "reason": "operator has no primitive"}})
                else:
                    self.assertEqual(report["counts"]["mismatched"], 1)
                    self.assertIn("operator has no primitive", json.dumps(report))

    def test_numeric_constant_patterns_are_rejected(self):
        fixture = json.loads(FIXTURE.read_text())
        kinds = {"byte", "integer8", "integer16", "integer32", "unsigned16", "unsigned32", "unsigned64", "float32"}
        for row in (r for r in fixture["literals"] if r["name"] in kinds):
            with self.subTest(case=row["name"]):
                corpus, builtins, stdlib = inputs()
                d = definition(0, "pattern", base("Unit"), "unit",
                               {"ret": {"value": {"const": {"value": "unit"}}}}, view=self.view(corpus))
                d["scope"]["inScope"]["surface"]["body"] = {"lastPat": {
                    "shadow": False, "pattern": {"const": {"value": row["value"]}},
                    "ty": base(row["type"]), "expr": {"literal": {"value": row["value"]}}}}
                corpus["inputs"][0]["definitions"] = [d]
                results = self.run_input(f"pattern-{row['name']}", corpus, builtins, stdlib)
                for tool in ("surfaceCheck", "desugarDiff", "surfaceCheckAll"):
                    with self.subTest(tool=tool):
                        result, report = results[tool]
                        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                        self.assertIn("constant pattern is not supported", result.stderr + json.dumps(report))


if __name__ == "__main__":
    unittest.main()
