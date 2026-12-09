"""P1 の範囲をカタログと Rust の解決済み参照から照合する。"""

import argparse
import atexit
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root, processor_root
sys.path.pop(0)

ROOT = formal_root()
CATALOG = ROOT / "Benitoite/Exchange/standard/catalog.json"


def read(path):
    return json.loads(path.read_bytes())


def input_document(path, *, project=None, binary_json=True):
    sys.path.insert(0, str(ROOT / "scripts/check"))
    try:
        from interval_artifacts import InputDocument
    finally:
        sys.path.pop(0)
    return InputDocument(path, project=project, binary_json=binary_json)


def named_program_document(directory, role, *, binary_json=True):
    return input_document(directory / f"named-programs-{role}.json",
                          project=(lambda row: row["excluded"]) if role == "corpus" else None,
                          binary_json=binary_json)


def outside_names(catalog):
    # 対象外の組み込みに依存する標準本体も、カタログの対象外の行に載る。
    return set(catalog["outside"]) | {
        row["key"] for row in catalog["definitions"] if "outOfScope" in row["scope"]
    }


def input_key(row):
    return row["group"], row["name"]


def keyed(rows):
    result = {input_key(row): row for row in rows}
    if len(result) != len(rows):
        raise ValueError("duplicate P1 input key")
    return result


def references(builtins, stdlib):
    # ヘッダに登録される効果の操作には未使用のものもある。
    # 対象外の組み込みは、使用分だけを書き出す純粋な primitive の行から拾う。
    return (
        {r["name"] for r in builtins["primitives"] if r["kind"] == "primitive"}
        | {r["bodyKey"] for r in stdlib["functions"]}
        | {r["keys"][1] for r in stdlib["standardRefs"] if r["kind"] == "primitive"}
        | {key for r in stdlib["impls"]
           for _, key in r["bodyKeys"]["methods"] + r["bodyKeys"]["supers"]}
    )


def outside_references(names, builtins, stdlib):
    """一入力の解決済み参照のうち P1 の対象外の名前。表層の部分と全プログラムの三段が共有する判定。"""
    return sorted(names & references(builtins, stdlib))


def outside_inputs(builtins, stdlib, names):
    """P1 の対象外の名前を参照する入力と、その名前（入力の順）。"""
    builtin_rows, stdlib_rows = builtins["inputs"], stdlib["inputs"]
    if [input_key(row) for row in builtin_rows] != [input_key(row) for row in stdlib_rows]:
        raise ValueError("P1 scope sidecar input order differs")
    return {input_key(b): found for b, s in zip(builtin_rows, stdlib_rows)
            if (found := outside_references(names, b, s))}


def scoped_documents(documents, names):
    """全件の corpus・builtins・stdlib・coverage から、P1 の対象外の入力を除いた文書を作る。

    表層の部分が入力ごとに Lean を起動しない入力を、全プログラムの三段でも渡さない（設計書 07-04
    「Tools and locations」）。corpus の注釈の合計は、入力ごとの切り出しと同じく残した定義から数え直す。
    """
    corpus, builtins, stdlib, _ = documents
    removed = outside_inputs(builtins, stdlib, names)
    order = [input_key(row) for row in corpus["inputs"]]
    kept = []
    for document in documents:
        if [input_key(row) for row in document["inputs"]] != order:
            raise ValueError("P1 scope document input order differs")
        kept.append(dict(document, inputs=[row for row in document["inputs"] if input_key(row) not in removed]))
    if "annotations" in corpus:
        kept[0]["annotations"] = annotation_totals(kept[0]["inputs"])
    return removed, kept


def annotation_totals(rows):
    totals = {"tailMatch": [0, 0]}
    for row in rows:
        for definition in row["definitions"]:
            for kind, values in definition["annotations"].items():
                total = totals.setdefault(kind, [0, 0])
                total[0] += values[0]
                total[1] += values[1]
    return totals


class ScopeReport:
    def __init__(self, output):
        self.output = output
        catalog_bytes = CATALOG.read_bytes()
        catalog = json.loads(catalog_bytes)
        self.identity = dict(revision=catalog["revision"], profile=catalog["profile"],
                             digest=hashlib.sha256(catalog_bytes).hexdigest())
        self.names = outside_names(catalog)
        self.rows = {}
        self.unlisted = []

    def add_exports(self, corpus, builtins, stdlib, expected, *, allow_unlisted=False):
        self.check_identity([doc["standardTable"] for doc in (corpus, builtins, stdlib)])
        inputs, b, s = (keyed(doc["inputs"]) for doc in (corpus, builtins, stdlib))
        self.check_coverage(inputs, b, s, expected, allow_unlisted=allow_unlisted)
        for key, row in inputs.items():
            self.add_input(key, row, b[key], s[key], expected)

    def check_identity(self, identities):
        if any(value != self.identity for value in identities):
            raise ValueError("P1 export catalog identity differs")

    def check_coverage(self, inputs, b, s, expected, *, allow_unlisted):
        if not inputs or not inputs.keys() == b.keys() == s.keys() or not expected.keys() <= inputs.keys():
            raise ValueError("P1 input coverage differs")
        unlisted = sorted(inputs.keys() - expected.keys())
        if unlisted and not allow_unlisted:
            raise ValueError(f"P1 inputs missing from manifest: {unlisted}")
        self.unlisted.extend(unlisted)

    def add_input(self, key, row, builtins, stdlib, expected):
        names = outside_references(self.names, builtins, stdlib)
        outcome = "outside" if names else "uncompared"
        if row["excluded"]:
            if names:
                raise ValueError(f"{key}: excluded input has standard references")
            outcome = "rustRejected"
        self.add(key, names, expected.get(key, []), outcome)

    def add_indexed_exports(self, documents, expected):
        # 対象外名の判定と対象の過不足は通常の読者と同じ規則で照合する
        # （設計書 07-04「Tools and locations」）。
        self.check_identity([doc.header["standardTable"] for doc in documents])
        for doc in documents:
            if not isinstance(doc.header["inputs"], list):
                keyed(doc.header["inputs"])
            if doc.duplicate is not None:
                raise ValueError("duplicate P1 input key")
        inputs = documents[0].offsets
        self.check_coverage(*(doc.offsets for doc in documents), expected, allow_unlisted=True)
        corpus, builtins, stdlib = documents
        for key, b, s in zip(inputs, builtins.rows(inputs), stdlib.rows(inputs)):
            self.add_input(key, {"excluded": corpus.projected[key]}, b, s, expected)

    def add(self, key, names, expected_names, outcome):
        if key in self.rows:
            raise ValueError(f"{key}: duplicate P1 input")
        if names != expected_names:
            raise ValueError(f"{key}: P1 outside names: expected {expected_names}, got {names}")
        self.rows[key] = dict(group=key[0], name=key[1],
                              outsideNames=None if outcome == "rustRejected" else names,
                              outcome=outcome)

    def observe(self, key, status, path, diagnostic):
        row = self.rows[key]
        if row["outcome"] != "uncompared":
            return
        # 終了値 0 は実入口の受理結果とともに照合する。報告の欠けや打ち切りは未照合のまま残す。
        if status in (0, 1) and path.is_file():
            report = read(path)
            if (report["group"], report["input"]) != key:
                raise ValueError(f"{key}: surface report is for a different input")
            result = report["result"]
            if result == {"ok": True} and status == 0:
                row["outcome"] = "accepted"
            elif result.get("ok") is False and "error" in result and status == 1:
                row.update(outcome="rejected", reason=result["error"])
        elif status == 2 and diagnostic.strip().startswith("surfaceCheck: "):
            row.update(outcome="rejected", reason=diagnostic.strip())

    def write(self):
        if not self.rows:
            raise ValueError("empty P1 scope report")
        self.output.parent.mkdir(parents=True, exist_ok=True)
        report = dict(catalogOutsideNames=sorted(self.names), inputs=list(self.rows.values()),
                      counts=dict(Counter(r["outcome"] for r in self.rows.values())),
                      unlistedInputs=[dict(group=g, name=n) for g, n in self.unlisted])
        self.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")

    def track(self):
        self.write()
        # 既存の照合が最初の差で止まる場合も、そこまでの判定を残す。
        atexit.register(self.write)


def expected_inputs(rows, by_group=None):
    defaults = by_group or {}
    expected = keyed(rows)
    return {key: row.get("p1Outside", defaults.get(key[0], [])) for key, row in expected.items()}


def compare(directory, stem, expected, report, *, allow_unlisted=False):
    def load(role):
        return read(directory / f"{stem}{role}.json")

    report.add_exports(load("corpus"), load("builtins"), load("stdlib"), expected,
                       allow_unlisted=allow_unlisted)


def named_scope(directory, manifest, documents=None):
    report = ScopeReport(directory / "p1-scope-named.json")
    entries = [dict(group="golden", name=row["stem"], **row) for row in manifest["named"]]
    for entry in entries:
        compare(directory, entry["stem"] + "-", expected_inputs([entry]), report)
    # ここでは未掲載入力も観測する。check_named.py が従来どおり manifest の過不足を検査する。
    if documents is None:
        documents = [named_program_document(directory, role) for role in ("corpus", "builtins", "stdlib")]
    report.add_indexed_exports(documents, expected_inputs(manifest["programs"], manifest["p1OutsideByGroup"]))
    return report


def batch3_scope(directory, expected):
    report = ScopeReport(directory / "p1-scope.json")
    outside = expected.get("p1Outside", {})
    if not outside.keys() <= expected["inputs"].keys():
        raise ValueError("P1 outside names for an unknown batch3 input")
    compare(directory, "", {("golden", name): outside.get(name, [])
                            for name in expected["inputs"]}, report)
    return report


def range_scope(directory, expected, observed, output):
    report = ScopeReport(output / "p1-scope.json")
    if [r["name"] for r in observed] != [r["name"] for r in expected["cases"]]:
        raise ValueError("P1 range source coverage differs")
    for row, actual in zip(expected["cases"], observed):
        key = ("golden", row["name"])
        names = row.get("p1Outside", [])
        if actual["accepted"] != (row["exit"] == 0):
            raise ValueError(f"{key}: Rust acceptance differs")
        if actual["accepted"]:
            compare(directory / row["name"], "named-programs-", {key: names}, report)
        else:
            report.add(key, [], names, "rustRejected")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    parser.add_argument("--exports", type=Path, help="照合対象の Rust の書き出し先")
    args = parser.parse_args()
    if args.exports is None:
        print(json.dumps(sorted(outside_names(read(args.catalog))), indent=2))
        return
    if args.catalog != CATALOG:
        parser.error("--catalog and --exports cannot be combined")
    manifests = ROOT / "exchange/desugar_export"
    processor_sources = processor_root() / "crates/benitoite-cli/tests/desugar_export"
    named_scope(args.exports, read(manifests / "exchange-manifest.json")).write()
    for profile, expected in read(manifests / "batch3/manifest.json")["profiles"].items():
        batch3_scope(args.exports / "batch3" / profile, expected).write()
    ranges = args.exports / "range-sources"
    range_scope(ranges, read(processor_sources / "range-sources/expected.json"),
                read(ranges / "rust-observed.json"), args.exports / "range-source-comparison").write()


if __name__ == "__main__":
    main()
