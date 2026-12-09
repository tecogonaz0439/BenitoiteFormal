"""実ソースの局所交換を六入口で照合し、入力ハッシュと結果を保存する。Cargoは起動しない。"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys
import runpy
import subprocess
import tempfile
import time

SHARED = runpy.run_path(str(Path(__file__).with_name("check_named.py")))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

ROOT = formal_root()
BATCH3 = runpy.run_path(str(ROOT / "tests/test_batch3_exchange.py"))
TOOLS = {
    "coverageDiff": ("coverage",),
    "coverageProgramDiff": ("coverage-program", "builtins"),
    "desugarDiff": ("corpus", "builtins", "stdlib"),
    "builtinCheck": ("corpus", "builtins", "stdlib"),
    "surfaceCheck": ("corpus", "builtins", "stdlib"),
    "surfaceCheckAll": ("corpus", "builtins", "stdlib"),
}
FILES = ("corpus", "builtins", "stdlib", "coverage", "coverage-program")


def require(condition, message):
    SHARED["require"](condition, message)


def check_builder_sources(data):
    """実ソースの五定義を、入れ子のブロックの手書きの変換元と期待コアに照合する。"""
    inputs = {item["name"]: item for item in data["corpus"]["inputs"]}
    if "builders" not in inputs:
        return
    independent = json.loads((ROOT / "tests/batch4-exchange/corpus.json").read_text())
    for actual_name, expected_id in (("stringCopy", 201), ("listCopy", 202), ("bytesLength", 203),
                                     ("interleaved", 205), ("typeRow", 207)):
        actual = next(d["scope"]["inScope"] for d in inputs["builders"]["definitions"]
                      if d["name"].startswith(actual_name + " ("))
        expected = copy.deepcopy(next(d["scope"]["inScope"] for d in independent["inputs"][0]["definitions"]
                                      if d["name"].endswith(f"(fn:{expected_id})")))
        # 所属とviewは実際のロード結果。独立入力の架空の所属とは比較しない。
        for key in ("package", "coverageView"):
            expected["surface"][key] = actual["surface"][key]
        # 独立入力の null は継承を表す。設定のない実ソースでは pipeline が
        # 選ぶ既定値（proof::query::DEFAULT_PROOF_STEPS）を期待する。
        require(expected["surface"]["effectiveProofSteps"] is None, f"{actual_name}: inherited proof steps")
        expected["surface"]["effectiveProofSteps"] = 100_000
        if expected_id == 207:
            # RustのE0418に従い、行変数を引数型にも出す。未使用の引数なので
            # セルから始まる期待コアの局所番号は変わらない。
            for layer in ("surface", "core"):
                expected[layer]["header"]["names"] = ["callback"]
                expected[layer]["header"]["params"] = [expected[layer]["header"]["ret"]["list"]["elem"]]
        def tail(block):
            while "last" not in block:
                block = next(iter(block.values()))["rest"]
            return block["last"]["expr"]["returnE"]
        # 末尾returnの到達しない続きはRustでUnit。返す値の型は頭とinner、
        # 期待コア全体で別に照合し、入力を検査する六入口にも渡す。
        require(tail(actual["surface"]["body"])["ret"] == {"base": {"name": "Unit"}}, actual_name)
        require(tail(expected["surface"]["body"])["ret"] == expected["surface"]["header"]["ret"], actual_name)
        tail(expected["surface"]["body"])["ret"] = {"base": {"name": "Unit"}}
        require(actual == expected, f"{actual_name}: independent surface/core differ")

    def selected(input_name, function):
        return next(d["scope"]["inScope"]["surface"] for d in inputs[input_name]["definitions"]
                    if d["name"].startswith(function + " ("))
    received = selected("numbering", "received")["body"]["builderBind"]
    require(received["rest"]["last"]["expr"]["returnE"]["inner"]["methName"]["dict"] ==
            {"local": {"index": 2}}, "received dictionary must count the cell")
    clause = selected("numbering", "numbering")["body"]["last"]["expr"]["returnE"]["inner"]["handleE"]["clauses"][0]
    rest = clause["body"]["builderBind"]["rest"]["bind"]["rest"]["discard"]
    dictionary = rest["expr"]["call"]["callee"]["methName"]["dict"]["clause"]
    require(dictionary == dict(outer=0, arity=1, dictCount=1, constraint=0, depth=2), "clause dictionary depth")
    require(rest["rest"]["last"]["expr"]["resume"] ==
            dict(index=2, inner={"local": {"index": 0}}), "resume and ordinary local numbering")


def self_test_builder_sources(data):
    """実際の書き出しを使い、上限だけを変えた二つの負例を照合する。"""
    changed = copy.deepcopy(data)
    builders = next(i for i in changed["corpus"]["inputs"] if i["name"] == "builders")
    surface = next(d["scope"]["inScope"]["surface"] for d in builders["definitions"]
                   if d["name"].startswith("stringCopy ("))
    check_builder_sources(data)
    for label in ("17000", "missing"):
        if label == "17000":
            surface["effectiveProofSteps"] = 17_000
        else:
            del surface["effectiveProofSteps"]
        try:
            check_builder_sources(changed)
        except AssertionError as exc:
            require(str(exc) == "stringCopy: independent surface/core differ", str(exc))
        else:
            raise AssertionError(f"stringCopy: accepted effectiveProofSteps {label}")
    print("batch3 builders: independent comparison passed and both proof-step mutations were rejected")


def check_user_accessor_collision(data, paths, directory):
    """標準取得の二重登録をまとめても、利用者の定義と標準参照の衝突は拒否する。"""
    key = "Benitoite.Range.CheckedInteger.minimum"
    binding, = [row["keys"][0] for row in data["stdlib"]["inputs"][0]["standardRefs"]
                if row["kind"] == "accessor" and row["keys"][1] == key]
    corpus = copy.deepcopy(data["corpus"])
    definition = corpus["inputs"][0]["definitions"][0]
    require("inScope" in definition["scope"], "accessor collision fixture needs an ordinary definition")
    definition["name"] = f"probe ({binding})"
    malformed = directory / "accessor-collision.json"
    malformed.write_text(json.dumps(corpus) + "\n")
    report = directory / "accessor-collision-report.json"
    result = subprocess.run([SHARED["BIN"] / "surfaceCheck", malformed, paths["builtins"], paths["stdlib"],
                             "golden", "range", report], text=True, capture_output=True, timeout=60)
    require(result.returncode == 2 and
            result.stderr.strip() == f"surfaceCheck: input declaration overlaps standard key: {binding}",
            f"standard accessor key used by a program definition: {result.returncode}: {result.stderr}")
    require(not report.exists(), "expected rejection before a surface check report")
    print(f"range: user definition overlaps a standard accessor: {binding}")


def check(directory, report_path, *, require_proof=False):
    started = time.monotonic()
    paths = {name: directory / f"{name}.json" for name in FILES}
    data, expected = BATCH3["rust_inputs"](directory)
    scope = SHARED["P1_SCOPE"]["batch3_scope"](directory, expected)
    scope.track()
    check_builder_sources(data)
    inputs = data["corpus"]["inputs"]
    require(inputs, "empty Rust corpus")
    names = [item["name"] for item in inputs]
    require(len(set(names)) == len(names), "duplicate Rust input names")
    count = 0
    surface_count = 0
    checks = {}
    for item in inputs:
        require(item["group"] == "golden" and item["excluded"] == [], f"{item['name']}: input excluded")
        require(item["definitions"], f"{item['name']}: empty definitions")
        implementations = set()
        for definition in item["definitions"]:
            require(set(definition["scope"]) == {"inScope"}, f"{item['name']}: definition outside scope")
            count += 1
            surface = definition["scope"]["inScope"]["surface"]
            if surface["implementation"] is None:
                surface_count += 1
            else:
                implementations.add(surface["implementation"])
        # メソッドと上位辞書を含む実装は、表層の入口では実装一件として検査する。
        surface_count += len(implementations)
        checks[item["name"]] = (sum(d["scope"]["inScope"]["surface"]["implementation"] is None
                                    for d in item["definitions"]) + len(implementations))
    for name in ("builtins", "stdlib", "coverage-program"):
        keys = [(item["group"], item["name"]) for item in data[name]["inputs"]]
        require(len(keys) == len(set(keys)) and set(keys) == {("golden", name) for name in names},
                f"{name}: input coverage differs")
    require(data["coverage"]["cases"], "empty standalone coverage cases")
    require(sum(len(item["matches"]) + len(item["bindings"])
                for item in data["coverage-program"]["inputs"]) == expected["programCoverageCases"],
            "program coverage count differs")
    require(count == expected["definitions"] and surface_count == expected["surfaceChecks"],
            "Rust manifest totals")
    results = {}
    statuses = {}
    rejected = []
    rejected_causes = {}
    proof_dir = directory.parent / f"{directory.name}-proof"
    proof = None
    with tempfile.TemporaryDirectory(prefix="benitoite-batch3-check-") as temporary:
        if directory.name == "k4":
            check_user_accessor_collision(data, paths, Path(temporary))
        for tool, files in TOOLS.items():
            if tool == "surfaceCheck" and (require_proof or proof_dir.exists()):
                originals, batch, outside = SHARED["proof_reports"]([paths[role] for role in files], proof_dir)
                require(not outside, "batch3 surface input out of scope")
                proof = originals, batch
            selected_inputs = names if tool == "surfaceCheck" else [None]
            reports = []
            statuses[tool] = []
            for index, name in enumerate(selected_inputs):
                args = [paths[file] for file in files]
                if name is not None:
                    args.extend(["golden", name])
                empty_coverage = tool == "coverageProgramDiff" and expected["programCoverageCases"] == 0
                # 表層の入口は、標準表との差（分類の表の原因）だけで準備の段が断った入力を記録して続ける
                # （check_named.py の run_surface）。分類できない拒否は止める。
                before = len(SHARED["PREPARATION_REJECTED"])
                path = Path(temporary) / f"{tool}-{index}.json"
                if proof is not None and tool == "surfaceCheck":
                    result = proof[0]["golden", name]
                    path.write_text(json.dumps(result) + "\n")
                    scope.observe(("golden", name), 0, path, "")
                elif proof is not None and tool == "surfaceCheckAll":
                    result = proof[1]
                elif tool.startswith("surface"):
                    observe = None
                    if name is not None:
                        def observe(*args):
                            scope.observe(("golden", name), *args)
                    result = SHARED["run_surface"](tool, args, path, direct=True, observe=observe)
                else:
                    result = SHARED["run"](tool, args, path, status=1 if empty_coverage else 0)
                if tool == "desugarDiff":
                    require(result["mismatches"] == [], f"{tool}: mismatches")
                    require(result["golden"]["definitions"] == dict(matched=count, mismatched=0, outside=0, excluded=0),
                            f"{tool}: definition counts")
                elif tool == "builtinCheck":
                    require(result["errors"] == [] and result["summaryMismatchCount"] == 0
                            and result["checkedInputs"] == len(inputs), f"{tool}: errors or input count")
                elif tool.startswith("coverage"):
                    require((result["matched"] > 0 or empty_coverage) and result["mismatched"] == 0
                            and (tool != "coverageProgramDiff" or result["outOfScope"] == 0)
                            and result["fuelExhausted"] == 0,
                            f"{tool}: coverage mismatch or empty comparison")
                    require(result["matched"] == expected["coverageCases" if tool == "coverageDiff" else "programCoverageCases"],
                            f"{tool}: manifest counts")
                elif tool == "surfaceCheck":
                    if result is None:
                        rejected.append(name)
                        rejected_causes[name] = [e["causes"] for e in SHARED["PREPARATION_REJECTED"][before:]]
                    else:
                        require(result["result"] == {"ok": True}, f"{tool}: {name}: rejection")
                else:
                    # 分類した拒否があれば、断った入力を除いた残りの件数で照合する。
                    expected_counts, _ = SHARED["remaining_counts"](dict(
                        matched=surface_count, mismatched=0, outOfScope=0, tailMatchNormalized=0, lazyRestriction=0,
                        preparationFailure=0), [], result, checks)
                    require(result["counts"] == expected_counts, f"{tool}: counts")
                    classified = result.get("classified")
                    require(sorted(classified["rejected"] if classified else []) == sorted(rejected),
                            f"{tool}: rejected inputs differ from the single-input checks")
                    # 断る入力と原因は batch3 の manifest（組の欄 preparationRejected。なければ0件）に固定する。
                    # 今通している入力が分類した原因で断られるようになったときも、断られなくなったときも失敗にする。
                    recorded = expected.get("preparationRejected", {})
                    require(rejected_causes == {n: [c] for n, c in recorded.items()},
                            f"{tool}: single-input rejections differ from the manifest: {rejected_causes}")
                    require(sorted(classified["causes"] if classified else []) ==
                            sorted({c for causes in recorded.values() for c in causes}),
                            f"{tool}: full-check rejection causes differ from the manifest")
                    SHARED["standard_body_checks"](result, data["corpus"], data["stdlib"],
                                                   {("golden", name) for name in recorded})
                reports.append(result)
                statuses[tool].append(1 if empty_coverage else 0)
            results[tool] = reports
    report = dict(elapsed_seconds=time.monotonic() - started, inputs=names, definitions=count,
                  surface_checks=surface_count, preparation_rejected=sorted(rejected),
                  files={name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in paths.items()},
                  results=results, statuses=statuses,
                  empty_comparisons=[tool for tool, values in statuses.items() if 1 in values])
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"batch3: {len(inputs)} inputs, {count} definitions, six entries checked (empty comparisons: {report['empty_comparisons']}): {report_path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-dir", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report", type=Path)
    mode.add_argument("--self-test", action="store_true", help="check b3 builders without Lean")
    args = parser.parse_args()
    directory = args.rust_dir.resolve()
    if args.self_test:
        data, _ = BATCH3["rust_inputs"](directory, "b3")
        self_test_builder_sources(data)
        return
    check(directory, args.report.resolve(), require_proof=directory.name in ("g3", "k4"))


if __name__ == "__main__":
    main()
