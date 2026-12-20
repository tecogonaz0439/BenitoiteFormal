"""最終読者の P1 の書き出し、段の写しの照合、表層の再読込を検査する。"""

from contextlib import nullcontext
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import tracemalloc
import unittest
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

ROOT = formal_root()
sys.path.insert(0, str(ROOT / "scripts/check"))
import formal_plan
from interval_artifacts import InputDocument
sys.path.pop(0)
NAMED = runpy.run_path(str(ROOT / "exchange/desugar_export/check_named.py"))
P1 = NAMED["P1_SCOPE"]
ROLES = ("corpus", "builtins", "stdlib", "coverage")


def put(path, document, *, ascii_only=False, compact=False):
    separators = (",", ":") if compact else None
    path.write_text(json.dumps(document, ensure_ascii=ascii_only, separators=separators) + "\n", encoding="utf-8")


def reference(root, path):
    data = path.read_bytes()
    return dict(path=path.relative_to(root).as_posix(), bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def source(root, *, padding=0, padded_rows=0):
    catalog_bytes = P1["CATALOG"].read_bytes()
    catalog = json.loads(catalog_bytes)
    identity = dict(profile=catalog["profile"], revision=catalog["revision"],
                    digest=hashlib.sha256(catalog_bytes).hexdigest())
    programs = [("照合.bnt", [], []), ("outside.bnt", [], ["Task.all"]), ("rejected.bnt", ["Some(E0401)"], [])]
    programs.extend((f"合成-{i:02}.bnt", ["Some(E0401)"], []) for i in range(padded_rows))
    docs = {role: dict(version=version, inputs=[]) for role, version in zip(ROLES, (29, 10, 10, 9))}
    for role in ROLES[:3]:
        docs[role]["standardTable"] = identity
    docs["corpus"]["annotations"] = {"tailMatch": [2, 0]}
    fixed = []
    for index, (name, excluded, outside) in enumerate(programs):
        key = dict(group="golden", name=name)
        definitions = [] if excluded else [dict(
            name="main", scope={"inScope": {"surface": {"implementation": None, "method": None,
                                                            "header": {"proofSteps": None},
                                                            "effectiveProofSteps": 7}}},
            annotations={"tailMatch": [1, 0]}, extra="境界")]
        docs["corpus"]["inputs"].append(dict(key, excluded=excluded, definitions=definitions, impls=[], constants=[], patternConstants=[]))
        docs["builtins"]["inputs"].append(dict(key, effects=[], dataDecls=[], primitives=[
            dict(name=n, kind="primitive") for n in outside]))
        docs["stdlib"]["inputs"].append(dict(key, functions=[], impls=[], standardRefs=[]))
        docs["coverage"]["inputs"].append(dict(key, matches=[] if excluded else [{}], bindings=[]))
        if index >= 3:
            for document in docs.values():
                document["inputs"][-1]["extra"] = "あ" * padding
        fixed.append(dict(key, excluded=excluded, p1Outside=outside, definitions=int(not excluded),
                          scopes={} if excluded else {"inScope": 1}, implementations=0,
                          surfaceChecks=int(not excluded),
                          coverage=None if excluded else dict(matches=1, bindings=0)))
    for role, document in docs.items():
        put(root / f"named-programs-{role}.json", document)
    put(root / "independent-program-corpus.json", dict(inputs=[]))
    manifest = dict(named=[], p1OutsideByGroup={}, programs=fixed,
                    namedVersions=dict(corpus=29, table=10, coverage=9))
    return docs, manifest


def published(root, docs):
    # 照合済みの部分を模した資料で、実行ファイルの代わりに検査対象となる報告を渡す
    # （設計書 07-03「Test design principles」）。
    work = root / "surface-check"
    selected = work / "input-0000/exchange"
    selected.mkdir(parents=True)
    files = [root / f"named-programs-{role}.json" for role in ROLES[:3]]
    for role in ROLES[:3]:
        doc = dict(docs[role], inputs=docs[role]["inputs"][:1])
        if role == "corpus":
            doc["annotations"] = {"tailMatch": [1, 0]}
        put(selected / f"{role}.json", doc, compact=True)
    keys = [dict(group=row["group"], input=row["name"]) for row in docs["corpus"]["inputs"]]
    basis = dict(key=dict(keys[0], kind="program", name=None), proofSteps=dict(value=7, source="--proof-steps"),
                 proofMultiplier=10, **{f"{role}Sha256": reference(selected, selected / f"{role}.json")["sha256"]
                                        for role in ROLES[:3]})
    original_entry = dict(mode="program", target=None, variant="original")
    batch_entry = dict(mode="batch", target="main", variant="original")
    counts = dict(matched=1, mismatched=0, outOfScope=0, lazyRestriction=0,
                  tailMatchNormalized=0, preparationFailure=0)
    verdict = {"ok": True}
    original_path = work / "input-0000/program/report-0.json"
    batch_path = work / "input-0000/batch/report-0.json"
    for path in (original_path, batch_path):
        path.parent.mkdir()

    def exchange(entry):
        return dict(basis=dict(basis, entry=entry), stage="collected", reason=None, round=1, observations=[])

    original_report = dict(keys[0], definition=None, proofExchange=exchange(original_entry), result=verdict)
    put(original_path, original_report)
    outcome = dict(keys[0], kind="definition", definition="main", category="matched", unconvertiblePrims=[],
                   check=dict(status="accepted", phase="requiredCheck", code=None, location=None, reason=None),
                   proofExchange=exchange(batch_entry))
    put(batch_path, dict(version=2, inputKeys=keys[:1], inputOutcomes=[dict(status="checked")],
                         preparationErrors=[], tailMatchAgrees=True,
                         outcomes=[outcome, dict(outcome, definition="std", standardBody=True,
                                                 proofExchange=exchange(dict(batch_entry, target="std")))],
                         counts=counts, nonTopRanges=3, standardBodies=dict(checked=1, tailNotCompared=1)))
    refs = [reference(work, p) for p in (original_path, batch_path)]
    outcomes = [
        dict(key=keys[0], outsideNames=[], rustExcluded=[], original=dict(reason=None, result=verdict),
             batch=dict(reason=None, report=refs[1], counts=counts, reused=0, additionalQueries=0)),
        dict(key=keys[1], outsideNames=["Task.all"], rustExcluded=[], original=None, batch=None),
        dict(key=keys[2], outsideNames=[], rustExcluded=["Some(E0401)"], original=None, batch=None),
    ]
    outcomes.extend(dict(key=key, outsideNames=[], rustExcluded=row["excluded"], original=None, batch=None)
                    for key, row in zip(keys[3:], docs["corpus"]["inputs"][3:]))
    zeros = dict(needed=0, proved=0, used=0, unused=0, undetermined=0, unresolved=0,
                 rejectedCertificates=0, candidateKeyVariants=0, aboveProductionLimit=0, comparisonLimitExceeded=0)
    runs = [dict(key=keys[0], entry=entry, final=ref,
                 rounds=[dict(round=0, issued=None, queries=None, responses=None, certificates=None, recheck=ref)],
                 assessment=dict(zeros, status="complete", reason=None, p1Candidate=False))
            for entry, ref in zip((original_entry, batch_entry, dict(batch_entry, target="std")), (refs[0], refs[1], refs[1]))]
    log = work / "input-0000/command.log"
    log.write_text("")
    child = dict(key=keys[0], artifact=reference(work, log), exit=dict(code=0, signal=None, timedOut=False),
                 argv=["surfaceCheck", "--proof-steps", "7", "--proof-multiplier", "10"])
    put(work / "proof-report.json", dict(version=1, sourceArtifacts=[reference(root, file) for file in files],
                                        inputs=outcomes, counts=counts, proofRuns=runs, commandExits=[child]))
    return files, work, original_report, outcome


class NamedFinalTests(unittest.TestCase):
    def test_scoped_documents(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            docs, manifest = source(root)
            scope = P1["named_scope"](root, manifest)
            scope.write()
            # ここで止めるのは外部の Lean の起動だけである。書き出しまでの処理は実物を使う。
            with patch.object(subprocess, "run", side_effect=FileNotFoundError("desugarDiff")):
                with self.assertRaisesRegex(FileNotFoundError, "^desugarDiff$"):
                    NAMED["check_programs"](root, manifest, scope)
            p1 = json.loads((root / "p1-scope-named.json").read_bytes())
            self.assertEqual(p1["counts"], dict(uncompared=1, outside=1, rustRejected=1))
            self.assertEqual(p1["inputs"][1], dict(group="golden", name="outside.bnt",
                                                 outsideNames=["Task.all"], outcome="outside"))
            scoped = root / "p1-scope"
            for role, doc in docs.items():
                expected = dict(doc, inputs=doc["inputs"][:1] + doc["inputs"][2:])
                if role == "corpus":
                    expected["annotations"] = {"tailMatch": [1, 0]}
                self.assertEqual((scoped / f"named-programs-{role}.json").read_bytes(),
                                 (json.dumps(expected, ensure_ascii=False, separators=(",", ":")) + "\n").encode())
            self.assertEqual((scoped / "outside-inputs.json").read_bytes(),
                             b'{"version": 1, "inputs": [{"group": "golden", "input": "outside.bnt", '
                             b'"names": ["Task.all"], "definitions": 1}]}\n')

    def test_streaming_memory(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            docs, manifest = source(root, padding=90_000, padded_rows=96)
            files, work, _, _ = published(root, docs)
            del docs
            sizes = [(root / f"named-programs-{role}.json").stat().st_size for role in ROLES]
            # 比は一件ずつの処理と全件の展開とを区別するための試験値であり、段の上限ではない
            # （設計書 07-03「Test design principles」）。
            limit = max(sizes) * 3 // 2
            peaks = {}

            def measure(label, action, *, catalog_preparation=None):
                earlier_peak = earlier_live = 0
                context = nullcontext()
                if catalog_preparation is not None:
                    owner, name = catalog_preparation
                    prepare = getattr(owner, name)

                    def without_catalog_allocations(*args, **kwargs):
                        nonlocal earlier_peak, earlier_live
                        # カタログを展開するときだけ追跡を止め、同一性と対象外名は実物で照合する。
                        # 表層ではその前に入力を読む。そこでの最大値を残し、生存分も再開後の
                        # 最大値に加える。追跡の停止で、その時点までの割り当ての記録が消えるためである。
                        live, peak = tracemalloc.get_traced_memory()
                        earlier_peak = max(earlier_peak, earlier_live + peak)
                        earlier_live += live
                        tracemalloc.stop()
                        try:
                            return prepare(*args, **kwargs)
                        finally:
                            tracemalloc.start()

                    context = patch.object(owner, name, without_catalog_allocations)
                with context:
                    tracemalloc.start()
                    try:
                        result = action()
                        _, peak = tracemalloc.get_traced_memory()
                    finally:
                        tracemalloc.stop()
                peaks[label] = max(earlier_peak, earlier_live + peak)
                with self.subTest(phase=label):
                    self.assertLess(peaks[label], limit,
                                    f"{label}: whole-document regression: {peaks[label]} >= {limit} bytes")
                return result

            def write_scope():
                with patch.object(subprocess, "run", side_effect=FileNotFoundError("desugarDiff")):
                    with self.assertRaisesRegex(FileNotFoundError, "^desugarDiff$"):
                        NAMED["check_programs"](root, manifest, scope)

            def check_scope():
                with self.assertRaisesRegex(AssertionError, "^desugarDiff: missing staged report: report.json$"):
                    NAMED["check_programs"](root, manifest, scope, prepared=True)

            scope = measure("named_scope", lambda: P1["named_scope"](root, manifest),
                            catalog_preparation=(P1["ScopeReport"], "__init__"))
            measure("routing_entries", lambda: NAMED["routing_entries"](root))
            measure("check_programs/write", write_scope)
            measure("check_programs/prepared", check_scope)
            measure("read_surface_exchange", lambda: formal_plan.read_surface_exchange(files, work, compact=True),
                    catalog_preparation=(formal_plan, "_scope"))
            print(f"named final: largest input {max(sizes)} bytes; traced peaks {peaks}; limit {limit} bytes")

    def test_prepared_scope_and_routing(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            docs, manifest = source(root)
            scope = P1["named_scope"](root, manifest)
            scoped = root / "p1-scope"
            scoped.mkdir()
            for role, doc in docs.items():
                expected = dict(doc, inputs=[doc["inputs"][0], doc["inputs"][2]])
                if role == "corpus":
                    expected["annotations"] = {"tailMatch": [1, 0]}
                put(scoped / f"named-programs-{role}.json", expected, compact=True)
            put(scoped / "outside-inputs.json", dict(version=1, inputs=[
                dict(group="golden", input="outside.bnt", names=["Task.all"], definitions=1)]))
            routing = NAMED["routing_entries"](root)
            self.assertEqual(routing[2], dict(group="golden", name="rejected.bnt", version=29,
                                              excluded=["Some(E0401)"], scopes={}, coverage=None))
            with self.assertRaisesRegex(AssertionError, "^desugarDiff: missing staged report: report.json$"):
                NAMED["check_programs"](root, manifest, scope, prepared=True)
            # 別表の鍵が揃っていても、各入力の定義と網羅性の件数を固定表から照合する。
            for role, field, reason in (("corpus", "definitions", "definition count"),
                                        ("coverage", "matches", "coverage counts")):
                with self.subTest(missing=field):
                    changed = deepcopy(docs[role])
                    changed["inputs"][0][field].pop()
                    path = root / f"named-programs-{role}.json"
                    put(path, changed)
                    with self.assertRaisesRegex(AssertionError, r"照合\.bnt.*" + reason):
                        NAMED["check_programs"](root, manifest, scope, prepared=True)
                    put(path, docs[role])
            path = scoped / "named-programs-corpus.json"
            original = json.loads(path.read_bytes())
            for changed in (dict(original, annotations={"tailMatch": [2, 0]}),
                            dict(original, inputs=list(reversed(original["inputs"]))),
                            dict(original, inputs=original["inputs"][:1]),
                            dict(original, inputs=original["inputs"] + original["inputs"][:1]),
                            {k: v for k, v in original.items() if k != "inputs"},
                            dict(original, inputs={})):
                with self.subTest(fields=list(changed)):
                    put(path, changed)
                    with self.assertRaisesRegex(AssertionError,
                                                "^general programs: staged P1-scoped documents differ from the corpus$"):
                        NAMED["check_programs"](root, manifest, scope, prepared=True)
            malformed = " " * (300 * 1024) + "\n" + json.dumps(original) + "\n?"
            path.write_text(malformed)
            with self.assertRaises(json.JSONDecodeError) as expected_error:
                json.loads(malformed)
            with self.assertRaises(json.JSONDecodeError) as observed_error:
                NAMED["check_programs"](root, manifest, scope, prepared=True)
            self.assertEqual(str(observed_error.exception), str(expected_error.exception))

    def test_published_proof(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            docs, _ = source(root)
            files, work, expected, outcome = published(root, docs)
            programs, batch, outside = formal_plan.read_surface_exchange(files, work, compact=True)
            self.assertEqual(list(programs), [("golden", "照合.bnt")])
            self.assertEqual((json.dumps(programs["golden", "照合.bnt"]) + "\n").encode(),
                             (json.dumps(expected) + "\n").encode())
            self.assertEqual(outside, {("golden", "outside.bnt"): ["Task.all"]})
            self.assertEqual((batch["inputs"], batch["excludedInputs"], batch["nonTopRanges"]), (1, 1, 3))
            self.assertEqual(batch["standardBodies"], dict(checked=1, tailNotCompared=1))
            self.assertEqual(batch["outcomes"], [
                {k: outcome[k] for k in ("group", "input", "kind", "definition", "category")},
                dict(group="golden", input="照合.bnt", kind="definition", definition="std", category="matched",
                     standardBody=True)])
            path = work / "input-0000/exchange/corpus.json"
            original = json.loads(path.read_bytes())
            put(path, dict(original, annotations={"tailMatch": [2, 0]}))
            with self.assertRaisesRegex(ValueError, "selected exchange differs from its source$"):
                formal_plan.read_surface_exchange(files, work, compact=True)
            put(path, original, compact=True)
            report = work / "input-0000/program/report-0.json"
            report.write_bytes(report.read_bytes().replace(b'"ok": true', b'"ok": null'))
            with self.assertRaisesRegex(ValueError, "^input-0000/program/report-0.json: artifact size or SHA-256 differs$"):
                formal_plan.read_surface_exchange(files, work, compact=True)


class InputDocumentTests(unittest.TestCase):
    def test_syntax_before_index_errors(self):
        with TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            # 旧読者では、行を検査する前に最後の欄まで復号していた
            # （設計書 07-04「Tools and locations」）。
            for row, problem in (("1", TypeError), ("{}", KeyError),
                                 ('{"group":"golden","name":"missing-excluded"}', KeyError)):
                with self.subTest(row=row):
                    write = '{"inputs":[' + row + ']}'
                    path.write_text(write)
                    with self.assertRaises(problem):
                        P1["input_document"](path, project=lambda item: item["excluded"])
                    self.assert_syntax(path, write + " ?", binary_json=True, project=lambda item: item["excluded"])
                    self.assert_syntax(path, '{"inputs":[' + row + ' 2]}', binary_json=True,
                                       project=lambda item: item["excluded"])
            path.write_text('{"inputs":[1],"inputs":[{"group":"golden","name":"last"}]}')
            self.assertEqual(list(P1["input_document"](path).offsets), [("golden", "last")])

    def assert_syntax(self, path, text, *, binary_json, encoding="utf-8", project=None):
        path.write_bytes(text.encode(encoding))
        with self.assertRaises(json.JSONDecodeError) as expected:
            json.loads(path.read_bytes() if binary_json else path.read_text(encoding="utf-8"))
        with self.assertRaises(json.JSONDecodeError) as actual:
            InputDocument(path, binary_json=binary_json, project=project)
        self.assertEqual(str(actual.exception), str(expected.exception))
        self.assertEqual((actual.exception.pos, actual.exception.lineno, actual.exception.colno),
                         (expected.exception.pos, expected.exception.lineno, expected.exception.colno))

    def test_encoding_and_json_diagnostics(self):
        with TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            rows = [{"group": "golden", "name": name, "note": "字😀"} for name in ("甲", "乙")]
            text = json.dumps({"inputs": rows, "version": 1}, ensure_ascii=False, indent=2)
            text = text.replace("\n", "\r\n")
            for encoding in ("utf-8-sig", "utf-16", "utf-16-be", "utf-32", "utf-32-be"):
                with self.subTest(encoding=encoding):
                    path.write_bytes(text.encode(encoding))
                    document = P1["input_document"](path)
                    self.assertFalse(document.is_utf8_text)
                    self.assertEqual(document.header, {"inputs": [], "version": 1})
                    self.assertEqual(list(document.rows(reversed(document.offsets))),
                                     list(reversed(json.loads(path.read_bytes())["inputs"])))
                    self.assert_syntax(path, text + "?", binary_json=True, encoding=encoding)
            path.write_bytes(text.replace("字", "\ud800").encode("utf-8", errors="surrogatepass"))
            document = P1["input_document"](path)
            self.assertFalse(document.is_utf8_text)
            self.assertEqual(list(document.rows()), json.loads(path.read_bytes())["inputs"])
            self.assert_syntax(path, "\ufeff" + text, binary_json=False)
            whitespace = " " * (256 * 1024) + "\r\n  "
            for invalid in ('{"inputs":[1,' + whitespace + ']}',
                            '{"inputs":[],' + whitespace + '}',
                            '[1,' + whitespace + ']',
                            whitespace + '{"inputs":[{}, 1 2]}'):
                for binary_json in (True, False):
                    with self.subTest(first=invalid[:25], binary_json=binary_json):
                        self.assert_syntax(path, invalid, binary_json=binary_json)

    def test_p1_encoding_does_not_change_named_text_input(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            _, manifest = source(root)
            for role in ROLES:
                path = root / f"named-programs-{role}.json"
                before = path.read_bytes()
                path.write_bytes(b"\xef\xbb\xbf" + before)
                try:
                    self.assertEqual(len(P1["named_scope"](root, manifest).rows), 3)
                    with self.assertRaises(json.JSONDecodeError) as expected:
                        json.loads(path.read_text(encoding="utf-8"))
                    with self.assertRaises(json.JSONDecodeError) as actual:
                        NAMED["routing_entries"](root)
                    self.assertEqual(str(actual.exception), str(expected.exception))
                finally:
                    path.write_bytes(before)

    def test_indexed_file_and_row_must_still_match(self):
        with TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            key, other = ("golden", "a"), ("golden", "b")
            put(path, {"inputs": [dict(group=group, name=name) for group, name in (key, other)]})
            document = P1["input_document"](path)
            self.assertEqual(document.row(key)["name"], "a")
            original = document.offsets[key]
            document.offsets[key] = document.offsets[other]
            with self.assertRaisesRegex(ValueError, "indexed JSON input key differs"):
                document.row(key)
            document.offsets[key] = original

            previous = path.stat()
            data = path.read_bytes()
            rows = document.rows()
            try:
                self.assertEqual(next(rows)["name"], "a")
                os.utime(path, ns=(previous.st_atime_ns, previous.st_mtime_ns + 1_000_000_000))
                with self.assertRaisesRegex(ValueError, "indexed JSON file changed"):
                    next(rows)
            finally:
                rows.close()
            with self.assertRaisesRegex(ValueError, "indexed JSON file changed"):
                document.row(key)

            document = P1["input_document"](path)
            previous = path.stat()
            path.write_bytes(data + b" ")
            os.utime(path, ns=(previous.st_atime_ns, previous.st_mtime_ns))
            with self.assertRaisesRegex(ValueError, "indexed JSON file changed"):
                document.row(key)
            path.write_bytes(data)

            document = P1["input_document"](path)
            previous = path.stat()
            replacement = path.with_suffix(".tmp")
            replacement.write_bytes(data)
            os.utime(replacement, ns=(previous.st_atime_ns, previous.st_mtime_ns))
            replacement.replace(path)
            with self.assertRaisesRegex(ValueError, "indexed JSON file changed"):
                document.row(key)


if __name__ == "__main__":
    unittest.main()
