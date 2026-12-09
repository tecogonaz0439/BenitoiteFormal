"""AtDelta.core_agrees による純粋 δ の呼び出しと専用核の対応を検査する。"""
import argparse
import copy
import json
from pathlib import Path
import sys
import re
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts/check"))
from repo_roots import formal_root, processor_root
sys.path.pop(0)

ROOT = formal_root()
NAME = "Scope.checkPathInAt"
RESULT = {"owner": "Result", "ok": "Result.Ok", "error": "Result.Error",
          "errorType": "Scope.ScopeError"}


def dedicated(value, occurrences):
    """PublicNames.checkPathInAt の三引数・種類・名前・Result・添字を全て保つ。"""
    if isinstance(value, list):
        return [dedicated(v, occurrences) for v in value]
    if not isinstance(value, dict):
        return value
    app = value.get("app", {})
    head = app.get("callee", {}).get("prim", {})
    if head.get("name") == NAME:
        if (set(value) != {"app"} or set(app) != {"callee", "args"}
                or set(app["callee"]) != {"prim"}
                or set(head) != {"name", "tys", "effs", "ranges"}
                or head["tys"] != [] or head["effs"] != []
                or len(head["ranges"]) != 1 or len(app["args"]) != 3):
            raise ValueError("At: invalid public call shape")
        bases, pattern, target = app["args"]
        ix, = head["ranges"]
        if not (isinstance(ix, dict) and (set(ix) == {"fixed"} or set(ix) == {"rvar"})):
            raise ValueError("At: missing static index")
        result = {"checkAt": {"kind": "path", "name": "Scope.PathIn", "result": RESULT,
                              "bases": bases, "pattern": pattern, "input": target, "index": ix}}
        occurrences.append(result)
        return result
    # 裸の頭と不完全な呼び出しは定理の三入力の形に当たらない。対応済みには数えない。
    if value.get("prim", {}).get("name") == NAME:
        raise ValueError("At: unapplied public head")
    return {k: dedicated(v, occurrences) for k, v in value.items()}


def check_pair(delta, core):
    occurrences = []
    expected = dedicated(delta, occurrences)
    if expected != core:
        raise ValueError("At: dedicated core differs (arguments/index/result or surrounding tree)")
    return occurrences


def rebuild_report(folder, name):
    report = folder / "at-desugar-report.json"
    report.unlink(missing_ok=True)
    with TemporaryDirectory(prefix="at-desugar-", dir=folder) as directory:
        fresh = Path(directory) / report.name
        inputs = [folder / f"named-programs-{kind}.json" for kind in ("corpus", "builtins", "stdlib")]
        process = subprocess.run([str(ROOT / ".lake/build/bin/desugarDiff"),
                                  *map(str, inputs), str(fresh)],
                                 capture_output=True, text=True, timeout=600)
        report.with_suffix(".log").write_text(process.stdout + process.stderr)
        if process.returncode not in (0, 1) or not fresh.is_file():
            raise ValueError(f"{name}: desugar preparation failed: {process.returncode}")
        data = json.loads(fresh.read_text())
        fresh.replace(report)
    return process.returncode, data


def check_resource_name(folder, document):
    document = copy.deepcopy(document)
    item, = document["inputs"]
    name = item["name"]
    body = item["definitions"][0]["scope"]["inScope"]["surface"]["body"]
    with_expr = body["bind"]["rest"]["last"]["expr"]["withE"]
    if not re.fullmatch(r"[0-9]+:\[\]", with_expr["o"]):
        raise ValueError(f"{name}: withE.o is missing its numbered resource name")
    files = [folder / f"named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib")]
    tool = ROOT / ".lake/build/bin/surfaceCheck"
    with TemporaryDirectory(prefix="resource-name-", dir=folder) as temp:
        work = Path(temp)
        negative = work / "writer.json"
        with_expr["o"] = "File.Writer"
        negative.write_text(json.dumps(document) + "\n")
        for label, corpus, code, expected in (
            ("reader", files[0], 0, {"ok": True}),
            ("writer", negative, 1, {"ok": False, "error": {
                "reason": "type or certificate check failed", "path": [0, 0, 1]}}),
        ):
            report = work / f"{label}-report.json"
            process = subprocess.run([tool, corpus, *files[1:], "golden", name, report],
                                     capture_output=True, text=True, timeout=60)
            if process.returncode != code or json.loads(report.read_text())["result"] != expected:
                raise ValueError(f"{name}/{label}: resource verdict differs: {process.stderr}")
            print(f"{name}/{label}: surfaceCheck exit={code}, result={expected}")


def check_directory(exports):
    rows = json.loads((exports / "rust-observed.json").read_text())
    results = []
    if len({row["name"] for row in rows}) != len(rows):
        raise ValueError("At: duplicate input names")
    for row in rows:
        if type(row.get("accepted")) is not bool:
            raise ValueError(f"{row['name']}: accepted must be a boolean")
        folder = exports / row["name"]
        corpus = json.loads((folder / "named-programs-corpus.json").read_text())
        item, = corpus["inputs"]
        definitions = item["definitions"]
        if item["group"] != "golden" or item["name"] != row["name"]:
            raise ValueError("At: input identity differs")
        if corpus["version"] != 21 or item["excluded"] or not definitions:
            raise ValueError("At: wrong version or excluded/empty input")
        if not all(set(d["scope"]) in ({"inScope"}, {"accessor"}) for d in definitions):
            raise ValueError("At: outOfScope input")
        status, data = rebuild_report(folder, row["name"])
        counts = data["golden"]["definitions"]
        if (counts["matched"] + counts["mismatched"] != len(definitions)
                or counts["outside"] or counts["excluded"]):
            raise ValueError("At: incomplete desugar comparison")
        if (status == 0) != (counts["mismatched"] == 0):
            raise ValueError("At: desugar status and report differ")
        if status != 0 or counts["mismatched"] != 0 or data["mismatches"]:
            raise ValueError(f"At: desugar mismatch: {row['name']}: {data['mismatches'][:1]}")
        cores = json.loads((folder / "at-core.json").read_text())
        if [d["name"] for d in cores] != [d["name"] for d in definitions]:
            raise ValueError("At: dedicated definition coverage differs")
        occurrences = []
        for definition, actual in zip(definitions, cores):
            entry, = definition["scope"].values()
            original = entry["core"]
            # 発行と参照の正規化後の全欄は、作り直した脱糖報告で照合する。
            # 元の鍵を持つ Rust の二つの核では、At の置換と周囲の項を照合する。
            occurrences.extend(check_pair(original, actual["core"]))
        if row["name"] == "with-at-value":
            check_resource_name(folder, corpus)
        results.append({"name": row["name"], "definitions": len(definitions),
                        "atOccurrences": len(occurrences), "knownAccessorDifferences": [], "relation": "AtDelta.core_agrees",
                        "calls": occurrences, "matched": True})
    if not results or not any(r["atOccurrences"] for r in results):
        raise ValueError("At: empty correspondence comparison")
    (exports / "at-correspondence-report.json").write_text(json.dumps(results, indent=2) + "\n")
    return results


def entry_acceptance_cases():
    """入口での受理と拒否の固定入力を読み、高階関数型の反変と範囲の推論を調べる二つの対照も加える。"""
    entry_cases = processor_root() / "crates/benitoite-cli/tests/desugar_export/entry-acceptance"
    required = json.loads((entry_cases / "cases.json").read_bytes())
    controls = json.loads((entry_cases / "controls.json").read_bytes())
    rows = [*required, *controls]
    names = [row["key"]["input"] for row in rows]
    if len(required) != 15 or len(controls) != 2 or len(set(names)) != len(rows):
        raise ValueError("entry acceptance: expected 15 required keys and two distinct controls")
    for row, name in zip(rows, names):
        if row["key"] != {"group": "entry-acceptance", "input": name,
                          "kind": "program", "name": None}:
            raise ValueError(f"{name}: invalid entry acceptance key")
        status = row["rust"]["status"]
        if (row["lean"]["status"] != status
                or row["comparison"] != {"accepted": "matched", "rejected": "expectedRejection"}[status]):
            raise ValueError(f"{name}: inconsistent entry acceptance expectation")
    return required, controls


def rejection_surface(item, name):
    """固定した受理対照から、拒否の原因となる箇所を表層で変える。"""
    if item["logicCertificates"] or item["excluded"]:
        raise ValueError(f"{name}: rejection material must be in scope and start without proofs")
    definitions = {}
    for definition in item["definitions"]:
        label, marker, _ = definition["name"].partition(" (fn:")
        if not marker or label in definitions:
            raise ValueError(f"{name}: invalid or duplicate definition name")
        definitions[label] = definition["scope"]["inScope"]

    def paren(expr):
        return {"paren": {"inner": expr}}

    def integer(value):
        return {"integer": {"value": value}}

    if name in {"list-at-paren-head", "list-at-nested", "list-at-outside", "list-at-indirect"}:
        definition, = definitions.values()
        body = definition["surface"]["body"]
        call = body["bind"]["expr"]["call"]
        if call["labels"] != ["xs", "i"] or call["args"][1] != {"literal": {"value": integer(1)}}:
            raise ValueError(f"{name}: altered List.at control")
        if name == "list-at-paren-head":
            call["callee"] = paren(call["callee"])
        elif name == "list-at-nested":
            call["callee"] = paren(paren(paren(call["callee"])))
            call["args"][0] = paren(call["args"][0])
        elif name == "list-at-outside":
            call["args"][1] = {"literal": {"value": integer(2)}}
        else:
            # L.10 の local head と同じ依存関数型。束縛した頭は local 0。
            head = call["callee"]
            int_type = {"base": {"name": "Integer"}}
            index = {"var": {"index": 0}}
            length = {"measure": {"operation": "listLength", "argument": {"var": {"index": 1}}}}
            position = {"refined": {"base": int_type, "predicate": {"and": {
                "left": {"le": {"left": integer(0), "right": index}},
                "right": {"lt": {"left": index, "right": length}}}}}}
            ty = {"dependentFn": {"names": ["xs", "i"], "params": [
                {"list": {"elem": int_type}}, position], "ret": int_type, "eff": []}}
            call["callee"] = {"local": {"index": 0}}
            definition["surface"]["body"] = {
                "bind": {"expr": head, "ty": ty, "shadow": False, "rest": body}}
    elif name in {"length-paren-head", "contravariant-paren-head"}:
        call = definitions["main"]["surface"]["body"]["last"]["expr"]["call"]
        call["callee"] = paren(call["callee"])
    elif name == "argument-paren-bad":
        args = definitions["use"]["surface"]["body"]["last"]["expr"]["call"]["args"]
        local = {"local": {"index": 0}}
        if args[0] != paren(local) or args[1]["binary"]["lhs"] != local or args[1]["binary"]["op"] != "sub":
            raise ValueError(f"{name}: altered scalar control")
        args[1] = local
    elif name == "contravariant-value-bad":
        signature = definitions["probe"]["surface"]["header"]
        callback = signature["params"][2]["fn"]["params"][0]["refined"]
        limit = {"var": {"index": 2}}
        if callback["predicate"]["lt"]["right"] != limit:
            raise ValueError(f"{name}: altered callback control")
        callback["predicate"]["lt"]["right"] = {"add": {
            "left": limit, "right": integer(-1)}}
    elif name == "mixed-lambda-plain":
        int_type = {"base": {"name": "Integer"}}
        for form in ("surface", "core"):
            header = definitions["zero"][form]["header"]
            header["ret"] = int_type
        call = definitions["main"]["surface"]["body"]["last"]["expr"]["call"]
        call["args"][1]["lam"]["params"] = [int_type]
    else:
        raise ValueError(f"{name}: no independent rejection surface")


def prepare_entry_acceptance(exports, prepared):
    """各鍵に、元ソースの書き出しまたは独立した拒否対照を対応づける。"""
    required, controls = entry_acceptance_cases()
    expected = [*required, *controls]
    observed = json.loads((exports / "rust-observed.json").read_bytes())
    if [row["key"] for row in observed] != [row["key"] for row in expected]:
        raise ValueError("entry acceptance: missing, duplicate or reordered Rust observations")
    rows = []
    for want, got in zip(expected, observed):
        group, name = want["key"]["group"], want["key"]["input"]
        rejected = want["rust"]["status"] == "rejected"
        origin = "counterpart" if rejected else "original"
        if got["rust"] != want["rust"] or got["origin"] != origin:
            raise ValueError(f"{name}: different Rust result or material origin")
        failure = got["exportFailure"]
        if failure is None:
            inputs = [exports / name / f"named-programs-{kind}.json"
                      for kind in ("corpus", "builtins", "stdlib")]
            for path, version in zip(inputs, (21, 10, 10)):
                document = json.loads(path.read_bytes())
                item, = document["inputs"]
                if document["version"] != version or (item["group"], item["name"]) != (group, name):
                    raise ValueError(f"{name}: version or identity differs in {path.name}")
                if rejected and path == inputs[0]:
                    rejection_surface(item, name)
                    out = prepared / name
                    out.mkdir(parents=True, exist_ok=True)
                    transformed = out / path.name
                    transformed.write_text(json.dumps(document) + "\n")
            if rejected:
                inputs[0] = transformed
        elif isinstance(failure, str) and failure:
            inputs = None
        else:
            raise ValueError(f"{name}: malformed export failure")
        rows.append((want, got, inputs))
    return rows


def check_entry_report(key, expected, exit_code, report):
    """surfaceCheck の未変換の全プログラムの報告を検査する。"""
    if (report["group"], report["input"], report["definition"]) != (key["group"], key["input"], None):
        raise ValueError(f"{key['input']}: wrong surfaceCheck row")
    if report["unknownBuiltins"] or report["definitions"] <= 0:
        raise ValueError(f"{key['input']}: surfaceCheck preparation incomplete")
    result = report["result"]
    if expected["status"] == "accepted":
        if "proofExchange" in report:
            proof = report["proofExchange"]
            if (proof["basis"]["key"] != key
                    or proof["basis"]["entry"] != {"mode": "program", "target": None, "variant": "original"}
                    or proof["stage"] not in ("collected", "rechecked") or proof["reason"] is not None
                    or any(row["status"] == "rejectedCertificate" for row in proof["observations"])):
                return False
        return exit_code == 0 and result == {"ok": True}
    if expected["status"] != "rejected":
        raise ValueError(f"{key['input']}: invalid Lean expectation")
    error = result.get("error")
    return (exit_code == 1 and result["ok"] is False and isinstance(error, dict)
            and set(error) == {"path", "reason"}
            and error["reason"] == expected["reason"] and error["path"] == expected["path"])


def compare_entry_acceptance(case, observation, exit_code, report):
    """書き出しの失敗や報告の欠落を含め、入口の受理・拒否を照合した一入力の結果を返す。"""
    if observation["key"] != case["key"]:
        raise ValueError("entry acceptance: Rust observation does not match the planned key")
    failure = observation["exportFailure"]
    if failure is not None:
        return "mismatched", failure
    if report is None:
        return "mismatched", f"surfaceCheck report absent (exit {exit_code})"
    if check_entry_report(case["key"], case["lean"], exit_code, report):
        return case["comparison"], None
    proof = report.get("proofExchange")
    if proof is not None and proof["reason"] is not None:
        return "mismatched", proof["reason"]
    return "mismatched", f"surfaceCheck exit {exit_code}: {report['result']}"


def selftest():
    # Lean: PublicNames.checkPathInAt / AtDelta.core_agrees。固定と開いた添字の正例と、
    # 三入力・添字・種類・Result・周辺の木の独立した拒否を、同じ比較の境界で対にする。
    rows = 0
    for ix in ({"fixed": {"based": {"base": "root", "pattern": {"exact": ["a"]}}}},
               {"rvar": 1}):
        delta = {"letIn": {"bound": {"app": {"callee": {"prim": {"name": NAME, "tys": [],
                 "effs": [], "ranges": [ix]}}, "args": [{"var": {"index": 2}},
                 {"var": {"index": 1}}, {"var": {"index": 0}}]}},
                 "body": {"ret": {"value": {"var": {"index": 0}}}}}}
        # 独立の専用核の期待。比較対象の dedicated から作らない。
        core = {"letIn": {"bound": {"checkAt": {"kind": "path", "name": "Scope.PathIn",
                "result": dict(RESULT), "bases": {"var": {"index": 2}},
                "pattern": {"var": {"index": 1}}, "input": {"var": {"index": 0}}, "index": ix}},
                "body": {"ret": {"value": {"var": {"index": 0}}}}}}
        assert len(check_pair(delta, core)) == 1
        for field, wrong in (("index", {"fixed": "top"}), ("bases", {"var": {"index": 0}}),
                             ("pattern", {"var": {"index": 0}}), ("input", {"var": {"index": 1}}),
                             ("kind", "endpoint"), ("name", "Http.RequestIn"),
                             ("result", {**RESULT, "errorType": "Unit"})):
            bad = copy.deepcopy(core)
            bad["letIn"]["bound"]["checkAt"][field] = wrong
            try:
                check_pair(delta, bad)
            except ValueError:
                rows += 1
            else:
                raise AssertionError(f"accepted changed {field}")
        bad = copy.deepcopy(core)
        bad["letIn"]["body"] = {"ret": {"value": "unit"}}
        try:
            check_pair(delta, bad)
        except ValueError:
            rows += 1
        else:
            raise AssertionError("accepted changed surrounding tree")
        for field, wrong in (("tys", ["Unit"]), ("effs", ["IO"]), ("ranges", [])):
            bad = copy.deepcopy(delta)
            bad["letIn"]["bound"]["app"]["callee"]["prim"][field] = wrong
            try:
                check_pair(bad, core)
            except ValueError:
                rows += 1
            else:
                raise AssertionError(f"accepted malformed {field}")
    print(f"At correspondence selftest: 2 accepted, {rows} rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", nargs="?", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        selftest()
    if args.exports:
        rows = check_directory(args.exports.resolve())
        print(f"At correspondence: {len(rows)} inputs, {sum(r['atOccurrences'] for r in rows)} At occurrences matched")
    elif not args.self_test:
        parser.error("exports or --self-test required")


if __name__ == "__main__":
    main()
