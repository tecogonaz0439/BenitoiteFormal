"""手書きの新形式を六つの CLI で検査する。期待コアは脱糖から作らない。

JSON の必須欄、契約とラベル・位置、宣言表、比較の正規化を入口で確かめる。
契約名の導入前の版へ新版の欄を混ぜた入力の拒否も検査する。
"""

import argparse
import copy
import json
from pathlib import Path
import sys
import runpy
import subprocess
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

ROOT = formal_root()
FIXTURES = Path(__file__).with_name("named-exchange")
BIN = ROOT / ".lake/build/bin"
EXCHANGE_VERSIONS = {"corpus": 22, "builtins": 10, "stdlib": 10, "coverage": 8, "coverage-program": 9}
FILES = tuple(EXCHANGE_VERSIONS)
TOOLS = {
    "desugarDiff": ("corpus", "builtins", "stdlib"),
    "builtinCheck": ("corpus", "builtins", "stdlib"),
    "coverageDiff": ("coverage",),
    "coverageProgramDiff": ("coverage-program", "builtins"),
    "surfaceCheck": ("corpus", "builtins", "stdlib"),
    "surfaceCheckAll": ("corpus", "builtins", "stdlib"),
}

def surface(data, index):
    return data["corpus"]["inputs"][0]["definitions"][index]["scope"]["inScope"]["surface"]


def expr(data, index):
    return surface(data, index)["body"]["last"]["expr"]["returnE"]["inner"]


def effect_order_input(data, effects):
    """既存の宣言を残し、潜在効果を含む型をそのまま返す多相関数を加える。"""
    data = copy.deepcopy(data)
    ty = {"list": {"elem": {"fn": {"names": ["value"],
          "params": [{"base": {"name": "Integer"}}],
          "ret": {"base": {"name": "Integer"}}, "eff": effects}}}}
    h = {"tparams": [], "neffs": 2, "names": ["value"],
         "params": [ty], "ret": ty, "eff": [], 'tparamKinds': [], 'effParams': [{'noFail': False} for _ in range(2)], 'rangeParams': [], 'proofSteps': None}
    data["corpus"]["inputs"][0]["definitions"].append({
        "name": "effectOrder (fn:100)", "scope": {"inScope": {
            "surface": {"header": copy.deepcopy(h), "dictParams": [],
                "implementation": None, "method": None, "supers": [], "effectiveProofSteps": None,
                "coverageView": surface(data, 0)["coverageView"].copy(), "package": "author",
                "body": {"last": {"expr": {"returnE": {
                    "ret": copy.deepcopy(ty), "inner": {"local": {"index": 0}}}}}}},
            "core": {"header": copy.deepcopy(h), "lambdaEffects": [], "supers": [],
                "body": {"ret": {"value": {"var": {"index": 0}}}}}}}, 'annotations': {}})
    # 網羅性にも同じ潜在効果を渡す。期待値はワイルドカードによる全域である。
    data["coverage"]["cases"][0]["ty"]["eff"] = copy.deepcopy(effects)
    data["coverage-program"]["inputs"][0]["matches"][0]["scrutineeTy"]["fn"]["eff"] = copy.deepcopy(effects)
    return data


class ExchangeTests(unittest.TestCase):
    def setUp(self):
        self.data = {name: json.loads((FIXTURES / f"{name}.json").read_text()) for name in FILES}
        # Pair.left returns the first Integer field. The refinement relates the
        # returned value (0) to that field of the receiver (1).
        pair = "Fixture.Pair"
        accessor, = [definition["scope"]["accessor"]
                     for definition in self.data["corpus"]["inputs"][0]["definitions"]
                     if definition["name"] == "Pair.left (fn:12)"]
        accessor["core"]["header"]["ret"] = {"refined": {
            "base": {"base": {"name": "Integer"}},
            "predicate": {"eq": {
                "left": {"var": {"index": 0}},
                "right": {"field": {
                    "ref": {"owner": pair, "constructor": pair, "position": 0, "result": "integer"},
                    "receiver": {"var": {"index": 1}},
                }},
            }},
        }}
        self.tmp = tempfile.TemporaryDirectory(prefix="benitoite-named-exchange-")
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)

    def run_tool(self, tool, data=None, selected=None, input_name="independent-named"):
        data = self.data if data is None else data
        paths = {}
        for name, value in data.items():
            path = self.directory / f"{name}.json"
            path.write_text(json.dumps(value) + "\n")
            paths[name] = str(path)
        report = self.directory / "report.json"
        report.unlink(missing_ok=True)
        args = [paths[name] for name in TOOLS[tool]]
        if tool == "surfaceCheck":
            args += ["golden", input_name]
        args.append(str(report))
        if selected is not None:
            args += [selected, "2"]
        # 書き出しの全件の検査（batch3 の47定義で約9秒）が収まる上限にする。
        result = subprocess.run([str(BIN / tool), *args], text=True, capture_output=True, timeout=60)
        loaded = json.loads(report.read_text()) if report.exists() else None
        return result, loaded

    def test_six_entries_accept_independent_input(self):
        for tool in TOOLS:
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                if tool == "desugarDiff":
                    self.assertEqual(report["golden"]["definitions"],
                                     {"matched": 18, "mismatched": 0, "outside": 0, "excluded": 0})
                    self.assertEqual(report["mismatches"], [])
                elif tool == "builtinCheck":
                    self.assertEqual(report["errors"], [])
                    self.assertEqual(report["summaryMismatchCount"], 0)
                elif tool.startswith("coverage"):
                    self.assertEqual((report["matched"], report["mismatched"], report["fuelExhausted"]), (2, 0, 0))
                elif tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": True})
                else:
                    self.assertEqual(report["counts"], {"matched": 17, "tailMatchNormalized": 0, "outOfScope": 0,
                                     "lazyRestriction": 0, "mismatched": 0, "preparationFailure": 0})
                    self.assertTrue(report["tailMatchAgrees"])
                    self.assertTrue(report["outcomes"])
                    for row in report["outcomes"]:
                        self.assertEqual(row["check"], dict(status="accepted", phase="requiredCheck",
                                                           code=None, location=None, reason=None))

    def rejected_input(self, diagnostic):
        """全件の書き出しと同じ形で、Rust が型付きの入力を作る前に拒否した入力を加える。"""
        data = copy.deepcopy(self.data)
        key = {"group": "golden", "name": "testdata/lexical/unterminated_string.bnt"}
        row = {field: [] for field in data["corpus"]["inputs"][0]
               if isinstance(data["corpus"]["inputs"][0][field], list)}
        row.update(key, excluded=["Some(E0108)"], rustDiagnostic=diagnostic,
                   scopeAcceptance=data["corpus"]["inputs"][0]["scopeAcceptance"])
        data["corpus"]["inputs"].append(row)
        data["builtins"]["inputs"].append(dict(key, primitives=[], effects=[], dataDecls=[]))
        data["stdlib"]["inputs"].append(dict(key, functions=[], impls=[], standardRefs=[]))
        data["coverage-program"]["inputs"].append(dict(key, matches=[], bindings=[]))
        return data

    def test_whole_corpus_readers_keep_rust_rejections(self):
        # 全件の書き出しは、拒否した入力の行に先頭のエラーの符号と一次位置を置く（rustDiagnostic）。
        # corpus の全件を読む入口は、この行を除外として数え、検査した入力の結果を変えない。
        location = {"source": "testdata/lexical/unterminated_string.bnt", "start": 67, "end": 78,
                    "path": None, "index": None}
        data = self.rejected_input({"code": "E0108", "location": location})
        checked_inputs = len(self.data["corpus"]["inputs"])
        for tool in ("desugarDiff", "builtinCheck", "coverageProgramDiff", "surfaceCheckAll"):
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool, data)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                if tool == "desugarDiff":
                    self.assertEqual(report["golden"]["programs"]["excluded"], 1)
                    self.assertEqual(report["golden"]["definitions"],
                                     {"matched": 18, "mismatched": 0, "outside": 0, "excluded": 0})
                elif tool == "builtinCheck":
                    self.assertEqual((report["checkedInputs"], report["errors"]), (checked_inputs, []))
                elif tool == "coverageProgramDiff":
                    self.assertEqual((report["inputs"], report["matched"], report["mismatched"]),
                                     (checked_inputs + 1, 2, 0))
                else:
                    self.assertEqual(report["excludedInputs"], 1)
                    self.assertEqual(report["counts"]["matched"], 17)
        # 位置のない診断も同じ形で読む。
        result, _ = self.run_tool("desugarDiff", self.rejected_input({"code": "E0922", "location": None}))
        self.assertEqual(result.returncode, 0, result.stderr)
        # 形の違う診断と、検査済みの入力の行に置いた診断は、corpus を読む段で断る。
        checked = copy.deepcopy(self.data)
        checked["corpus"]["inputs"][0]["rustDiagnostic"] = {"code": "E0108", "location": location}
        rejected = [
            (self.rejected_input({"code": "E0108", "location": dict(location, path=[0])}),
             "rustDiagnostic location must not carry a Lean key"),
            (self.rejected_input({"code": "E0108", "location": location, "detail": None}),
             "unexpected exchange field: detail"),
            (checked, "rustDiagnostic on a checked input"),
        ]
        for data, message in rejected:
            for tool in ("desugarDiff", "builtinCheck", "surfaceCheckAll"):
                with self.subTest(message=message, tool=tool):
                    result, _ = self.run_tool(tool, data)
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertIn(message, result.stderr)

    def test_selected_definition(self):
        result, report = self.run_tool("surfaceCheck", selected="fn:2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report["result"], {"ok": True})
        self.assertEqual(report["definition"], "fn:2")
        self.assertEqual(len(report["checkNanos"]), 2)

    def test_effect_order_and_membership(self):
        # Atom.code の順序。Python側にその符号の実装は置かない。
        effects = [{"rho": {"index": 0}}, {"rho": {"index": 1}},
                   {"name": {"value": "Ask", 'ix': {'fixed': 'top'}}}, {"name": {"value": "Console.Write", 'ix': {'fixed': 'top'}}}]
        for version in (EXCHANGE_VERSIONS["corpus"],):
            for order in (effects, list(reversed(effects)) + effects[:1]):
                data = effect_order_input(self.data, order)
                core = data["corpus"]["inputs"][0]["definitions"][-1]["scope"]["inScope"]["core"]
                core["header"]["params"][0]["list"]["elem"]["fn"]["eff"] = list(reversed(effects))
                data["corpus"]["version"] = version
                for tool in TOOLS:
                    with self.subTest(version=version, order=order, tool=tool):
                        result, report = self.run_tool(tool, data, selected="fn:100" if tool == "surfaceCheck" else None)
                        self.assertEqual(result.returncode, 0, result.stderr + result.stdout + json.dumps(report))
                        if tool == "desugarDiff":
                            self.assertEqual(report["golden"]["definitions"],
                                             dict(matched=19, mismatched=0, outside=0, excluded=0))
                            self.assertEqual(report["mismatches"], [])
                        elif tool == "builtinCheck":
                            self.assertEqual(report["errors"], [])
                            self.assertEqual(report["summaryMismatchCount"], 0)
                        elif tool.startswith("coverage"):
                            self.assertEqual((report["matched"], report["mismatched"], report["fuelExhausted"]), (2, 0, 0))
                        elif tool == "surfaceCheck":
                            self.assertEqual(report["result"], {"ok": True})
                        else:
                            self.assertEqual(report["counts"], dict(matched=18, mismatched=0, outOfScope=0,
                                             tailMatchNormalized=0, lazyRestriction=0, preparationFailure=0))
                # 並びと重複だけをそろえ、実際の要素の欠落を消さない。
                core = data["corpus"]["inputs"][0]["definitions"][-1]["scope"]["inScope"]["core"]
                core["header"]["params"][0]["list"]["elem"]["fn"]["eff"] = effects[:-1]
                with self.subTest(version=version, order=order, missing=True):
                    result, report = self.run_tool("desugarDiff", data)
                    self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
                    self.assertEqual(report["golden"]["definitions"],
                                     dict(matched=18, mismatched=1, outside=0, excluded=0))
                    self.assertEqual(len(report["mismatches"]), 1)
                    mismatch = report["mismatches"][0]
                    self.assertEqual(mismatch["definition"], "effectOrder (fn:100)")
                    self.assertIn("header.params[0].list.elem.fn.eff", mismatch["path"])
                    self.assertNotEqual(mismatch["expected"], mismatch["actual"])
                    # 名前の原子は明示の Top の範囲の位置を持つ。
                    explicit_top = [{"name": {**a["name"], "ix": {"fixed": "top"}}} if "name" in a else a
                                    for a in effects]
                    self.assertEqual(mismatch["expectedDefinition"]["header"]["params"][0]["list"]["elem"]["fn"]["eff"],
                                     explicit_top)

    def test_implementation_and_method_dictionaries(self):
        # 実装の T: Show とメソッドの U: Show は別の束縛である。
        # 辞書数から作るメソッド名に、実装の辞書を混ぜる退行を入口で検出する。
        result, report = self.run_tool("surfaceCheck", input_name="implementation-dictionaries")
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        self.assertEqual(report["result"], {"ok": True})
        data = copy.deepcopy(self.data)
        method = data["corpus"]["inputs"][1]["definitions"][0]["scope"]["inScope"]["surface"]
        method["header"]["names"] = ["other"]
        for tool in ("surfaceCheck", "surfaceCheckAll"):
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool, data, input_name="implementation-dictionaries")
                self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
                if tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": False, "error": {"path": [1, 0],
                                     "reason": "implementation declaration or body is invalid"}})
                else:
                    self.assertEqual(report["counts"]["mismatched"], 1)
                    self.assertEqual(report["mismatchExamples"][0]["error"], {"path": [1, 0], "ancestors": [],
                                     "reason": "implementation declaration or body is invalid"})

    def test_old_versions_are_rejected(self):
        for tool, files in TOOLS.items():
            for field in files:
                for version in (range(EXCHANGE_VERSIONS['corpus']) if field == 'corpus' else range(0, 8)):
                    data = copy.deepcopy(self.data)
                    data[field]['version'] = version
                    with self.subTest(tool=tool, field=field, version=version):
                        result, _ = self.run_tool(tool, data)
                        self.assertEqual(result.returncode, 2, result.stdout)
                        self.assertIn('version', result.stderr)

    def test_required_names_are_not_filled(self):
        for tool in ("desugarDiff", "builtinCheck", "surfaceCheck", "surfaceCheckAll"):
            with self.subTest(tool=tool):
                data = copy.deepcopy(self.data)
                del surface(data, 0)["header"]["names"]
                result, report = self.run_tool(tool, data)
                self.assertEqual(result.returncode, 2)
                self.assertIn("Header.names", result.stderr + json.dumps(report))
        for tool, key in (("builtinCheck", "builtins"), ("surfaceCheck", "builtins"),
                          ("coverageDiff", "coverage"), ("coverageProgramDiff", "coverage-program")):
            with self.subTest(tool=tool, nested=True):
                data = copy.deepcopy(self.data)
                if key == "builtins":
                    data[key]["inputs"][0]["primitives"][0]["names"] = []
                elif key == "coverage":
                    del data[key]["cases"][0]["ty"]["names"]
                else:
                    del data[key]["inputs"][0]["matches"][0]["scrutineeTy"]["fn"]["names"]
                result, _ = self.run_tool(tool, data)
                self.assertEqual(result.returncode, 2)
                self.assertIn("names", result.stderr)

    def test_stdlib_contract_and_sidecar_identity_are_required(self):
        for mode in ("body-key", "identity", "record-fields"):
            data = copy.deepcopy(self.data)
            if mode == "body-key":
                del data["stdlib"]["inputs"][0]["functions"][0]["bodyKey"]
                reason = "missing exchange field: bodyKey"
            elif mode == "identity":
                data["stdlib"]["inputs"][0]["name"] = "another-program"
                reason = "exchange input identities or order disagree"
            else:
                data["builtins"]["inputs"][0]["dataDecls"][1]["ctors"][0]["fields"] = ["right", "left"]
                reason = "record fields mismatch"
            tools = ("surfaceCheck",) if mode == "record-fields" else ("surfaceCheck", "desugarDiff", "builtinCheck")
            for tool in tools:
                with self.subTest(mode=mode, tool=tool):
                    result, _ = self.run_tool(tool, data)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(reason, result.stderr)

    def test_checker_rejects_false_contracts(self):
        # 篩付きの検査器は、呼出しの契約の偽りを案内の再検査の失敗として定義の本体の位置で断り、実装の宣言の偽りは
        # 実装の宣言の誤りとして断る。演算子の組込みの名前の偽りは、準備の段の標準表との照合で断る（終了2）。
        cases = (
            ("label", 1, [0, 1, 1], "type or certificate check failed"),
            ("position", 1, [0, 1, 1], "type or certificate check failed"),
            ("partial", 3, [0, 3, 1], "type or certificate check failed"),
            ("hole", 3, [0, 3, 1], "type or certificate check failed"),
            ("pipe", 4, [0, 4, 1], "type or certificate check failed"),
            ("callback", 5, [0, 5, 1], "type or certificate check failed"),
            ("method", 7, [1, 0], "implementation declaration or body is invalid"),
            ("operator", 12, None, "unexpected exchange field: names"),
        )
        for mode, index, path, reason in cases:
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.data)
                e = expr(data, index)
                if mode == "label": e["call"]["labels"][0] = "fake"
                elif mode == "position": e["call"]["positions"] = [0, 0]
                elif mode == "partial": e["partialCall"]["names"] = ["right", "left"]
                elif mode == "hole": e["partialCall"]["args"][0]["hole"]["label"] = "fake"
                elif mode == "pipe": e["pipe"]["rhs"]["call"]["positions"] = [0]
                elif mode == "callback": e["call"]["args"][0]["lam"]["names"] = ["n"]
                elif mode == "method": surface(data, index)["header"]["names"] = ["y"]
                elif mode == "operator": data["builtins"]["inputs"][0]["primitives"][0]["names"] = ["a", "b"]
                result, report = self.run_tool("surfaceCheck", data)
                if path is None:
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(reason, result.stderr)
                    continue
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(report["result"], {"ok": False, "error": {"path": path, "reason": reason}})

    def test_batch_retains_method_names(self):
        data = copy.deepcopy(self.data)
        surface(data, 7)["header"]["names"] = ["y"]
        result, report = self.run_tool("surfaceCheckAll", data)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report["counts"]["mismatched"], 1)
        failure = report["mismatchExamples"][0]
        self.assertEqual(failure["kind"], "implementation")
        self.assertEqual(failure["error"]["reason"], "implementation declaration or body is invalid")
        self.assertEqual(failure["error"]["path"], [1, 0])
        self.assertEqual(failure["check"], dict(
            status="rejected", phase="typing", code=None,
            location=dict(source=None, start=None, end=None, path=[1, 0], index=None),
            reason="implementation declaration or body is invalid"))

    def test_implementation_dictionary_names_preserve_the_user_contract(self):
        data = copy.deepcopy(self.data)
        program = data["corpus"]["inputs"][0]
        data["corpus"]["inputs"] = [program]
        for name in ("builtins", "stdlib"):
            data[name]["inputs"] = data[name]["inputs"][:1]
        method = program["definitions"][7]
        program["definitions"] = [method]
        header = program["classes"][0]["methods"][0]["header"]
        header["tparams"] = [[False, False]]
        header["tparamKinds"] = ["value"]
        header["names"] = ["%dict1", "x"]
        header["params"].insert(0, {"dict": {"cls": "Show", "arg": {"tvar": {"index": 0}}}})
        implementation = method["scope"]["inScope"]
        implementation["surface"]["header"]["tparams"] = [[False, False]]
        implementation["surface"]["header"]["tparamKinds"] = ["value"]
        implementation["surface"]["dictParams"] = [["Show", 0]]
        implementation["core"]["header"] = copy.deepcopy(header)
        for tool in ("desugarDiff", "surfaceCheck", "surfaceCheckAll"):
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool, data)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                if tool == "desugarDiff":
                    self.assertEqual(report["golden"]["definitions"],
                                     {"matched": 1, "mismatched": 0, "outside": 0, "excluded": 0})
                elif tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": True})
                else:
                    self.assertEqual(report["counts"], {"matched": 1, "tailMatchNormalized": 0, "outOfScope": 0,
                                     "lazyRestriction": 0, "mismatched": 0, "preparationFailure": 0})
        implementation["surface"]["header"]["names"] = ["other"]
        for tool in ("surfaceCheck", "surfaceCheckAll"):
            with self.subTest(tool=tool, mismatched=True):
                result, report = self.run_tool(tool, data)
                self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
                if tool == "surfaceCheck":
                    self.assertEqual(report["result"], {"ok": False, "error": {"path": [1, 0],
                                     "reason": "implementation declaration or body is invalid"}})
                else:
                    self.assertEqual(report["counts"]["mismatched"], 1)
                    self.assertEqual(report["mismatchExamples"][0]["error"], {"path": [1, 0], "ancestors": [],
                                     "reason": "implementation declaration or body is invalid"})

    def test_comparison_preserves_names_and_source_positions(self):
        for mode in ("header", "lambda", "positions", "source-order", "dictionary-name"):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.data)
                ds = data["corpus"]["inputs"][0]["definitions"]
                if mode == "header": ds[0]["scope"]["inScope"]["core"]["header"]["names"] = ["right", "left"]
                elif mode == "lambda": ds[2]["scope"]["inScope"]["core"]["body"]["ret"]["value"]["lam"]["names"] = ["other"]
                elif mode == "positions": expr(data, 1)["call"]["positions"] = [0, 1]
                elif mode == "source-order": expr(data, 1)["call"]["args"].reverse()
                else: ds[13]["scope"]["inScope"]["core"]["header"]["names"] = ["dictionary", "value"]
                result, report = self.run_tool("desugarDiff", data)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(len(report["mismatches"]), 1)
                mismatch = report["mismatches"][0]
                self.assertNotEqual(mismatch["expected"], mismatch["actual"])
                if mode in ("header", "lambda", "dictionary-name"):
                    self.assertIn("names", mismatch["path"])

    def test_builtin_operation_contract_matches_the_table(self):
        data = copy.deepcopy(self.data)
        data["corpus"]["inputs"][0]["primOps"][0]["names"] = ["other"]
        result, report = self.run_tool("builtinCheck", data)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(report["errors"], ["golden/independent-named: Console.writeLine: operation signature mismatch"])

    def test_coverage_rejects_malformed_contract_instead_of_excluding_it(self):
        data = copy.deepcopy(self.data)
        data["coverage-program"]["inputs"][0]["matches"][0]["scrutineeTy"]["fn"]["names"] = []
        result, _ = self.run_tool("coverageProgramDiff", data)
        self.assertEqual(result.returncode, 2)
        self.assertIn("invalid parameter names", result.stderr)
        data = copy.deepcopy(self.data)
        data["coverage"]["cases"][0]["expected"]["exhaustive"] = False
        result, report = self.run_tool("coverageDiff", data)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(report["mismatched"], 1)


def check_ranged_exports(directory):
    """型検査済みの Rust の書き出しを Lean の実入口で検査する。"""
    coverage = {"ok": False, "error": {
        "path": [0, 0, 1],
        "reason": "declared effect range does not cover the inferred range",
    }}
    cases = (
        ("request-in", "golden", "request-in", 0, {"ok": True}),
        ("effects", "effects", "ranged-valid", 0, {"ok": True}),
        ("effects", "effects", "ranged-rejected", 1, coverage),
        ("methods", "golden", "ranged-method-valid", 0, {"ok": True}),
        ("methods", "golden", "ranged-method-rejected", 1, coverage),
    )
    with tempfile.TemporaryDirectory(prefix="surface-ranged-exports-") as temporary:
        for stem, group, name, expected_exit, expected in cases:
            documents = [directory / f"{stem}-{kind}.json" for kind in TOOLS["surfaceCheck"]]
            report = Path(temporary) / f"{name}.json"
            result = subprocess.run([BIN / "surfaceCheck", *documents, group, name, report],
                                    text=True, capture_output=True, timeout=60)
            if result.returncode != expected_exit:
                raise AssertionError(f"{name}: exit {result.returncode}: {result.stderr}{result.stdout}")
            actual = json.loads(report.read_text())["result"]
            if actual != expected:
                raise AssertionError(f"{name}: {actual} != {expected}")
            print(f"{name}: {result.returncode} {json.dumps(actual)}")


def check_plain_erasure(directory):
    """Lean の未消去の呼出しと Rust の恒等ラムダを既知の構造差として固定する。"""
    with tempfile.TemporaryDirectory(prefix="plain-erasure-") as temporary:
        inputs = [directory / f"named-programs-{kind}.json" for kind in TOOLS["desugarDiff"]]
        report = Path(temporary) / "report.json"
        result = subprocess.run([BIN / "desugarDiff", *inputs, report],
                                text=True, capture_output=True, timeout=60)
        assert result.returncode == 1 and report.is_file(), result.stderr + result.stdout
        data = json.loads(report.read_text())
        assert data["golden"]["definitions"] == dict(matched=5, mismatched=1, outside=0, excluded=0)
        difference, = data["mismatches"]
        assert (difference["group"], difference["input"], difference["definition"], difference["path"]) == (
            "golden", "refinement-check-core.bnt", "plain (fn:45)", "definition.body.app.callee")
        integer = {"base": {"name": "Integer"}}
        error = {"data": {"name": "Refinement.CheckError", "args": []}}
        assert difference["expected"] == {
            "prim": {"name": "Refinement.check", "tys": [integer, integer], "effs": [], "ranges": []}
        }
        assert difference["actual"] == {
            "lam": {"names": ["value"], "params": [integer], "body": {"ret": {"value": {
                "con": {"name": "Result.Ok", "tys": [integer, error], "args": [{"var": {"index": 0}}]}
            }}}}
        }
        print("desugarDiff plain: 5 matched, 1 fixed erasure difference")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--entry-exports", type=Path)
    parser.add_argument("--plain-export", type=Path)
    options, rest = parser.parse_known_args()
    if options.plain_export is not None:
        if rest or options.entry_exports is not None:
            parser.error("--plain-export requires one directory")
        check_plain_erasure(options.plain_export)
    elif options.entry_exports is None:
        unittest.main(argv=[__file__, *rest])
    else:
        if rest:
            parser.error(f"unexpected arguments: {rest}")
        check_ranged_exports(options.entry_exports)
