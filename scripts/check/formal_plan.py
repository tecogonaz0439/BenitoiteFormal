#!/usr/bin/env python3
"""全比較の段と、固定計画に対する部分結果の照合。"""

import argparse
from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from datetime import date
import json
import os
from pathlib import Path, PurePosixPath
import re
from subprocess import CalledProcessError
import sys
import threading
import uuid

if sys.flags.isolated and __name__ == "__main__":
    # -I で外からの import を避けても、台本と同じ場所の補助は使う。
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from formal_interval import SOURCE_DIRS, digest
from repo_roots import (FORMAL, PROCESSOR, REPOSITORIES, RepositoryRoots, formal_root, lake_launch,
                        processor_root, resolve_roots)


@dataclass(frozen=True)
class _Command:
    stage: str
    argv: tuple
    repo: str
    cwd: str = "."
    desugar_dir: str = "$D"


_NAMED_INPUTS = {
    "named-types": False, "named-declarations": False, "named-calls": True,
    "named-static-calls": True, "named-positional-holes": True, "named-annotation-only": True,
    "independent-program": True, "extensible-package": True, "generated-record-property": True,
    "checked-index-replay": True,
}
_NAMED_STAGES = {f"named-input-{stem}": stem for stem in _NAMED_INPUTS}
# Rust の型検査を経た出力と、Rust で JSON を組み立てる独立例を区別する。
_INDEPENDENT_NAMED = {"named-types", "named-static-calls"}
_BATCH_WITHOUT_REUSE = ("golden", "testdata/warnings/width-arithmetic.bnt")


def _stage_commands():
    """部分 ID に対応する固定の起動。D/C/I は部分内の三出力先。"""
    def command(stage, argv, *, repo=FORMAL, desugar_dir="$D"):
        return _Command(stage, argv, repo=repo, desugar_dir=desugar_dir)

    def cargo(stage, argv, *, desugar_dir="$D"):
        return command(stage, argv, repo=PROCESSOR, desugar_dir=desugar_dir)

    def python(stage, script, *args, mode="-B"):
        return command(stage, ("python3", mode, script, *args))

    def interval(action):
        return python(f"interval-{action}", "scripts/check/formal_plan.py", "_interval-files", action, "$O")

    yield command("lean-build", ("lake", "build"))
    for tool in ("desugarDiff", "builtinCheck", "coverageDiff"):
        yield command(f"build-{tool}", ("lake", "build", tool))
    yield cargo("proof-rust-build", ("cargo", "build", "-p", "benitoite-cli",
                                     "--features", "formal-exchange", "--example", "answer_proof_queries"))
    yield cargo("proof-rust-clippy", ("cargo", "clippy", "--workspace",
                                      "--features", "formal-exchange", "--all-targets", "--", "-D", "warnings"))
    yield cargo("proof-rust-test", ("cargo", "test", "-p", "benitoite-cli",
                                    "--features", "formal-exchange", "--example", "answer_proof_queries"))
    yield cargo("formal-check-test", ("cargo", "test", "-p", "benitoite-cli",
                   "--features", "formal-exchange", "--test", "cli_process", "formal_check::"))
    yield cargo("coverage-export", ("cargo", "test", "--test", "coverage_export", "--",
                                       "--include-ignored", "--nocapture"))
    yield command("coverage-total", ("$L/coverageDiff", "$C/named-all-corpus.json", "$C/report.json"))
    yield command("coverage-view-total", ("$L/coverageDiff", "$C/future-corpus.json", "$C/future-report.json"))
    for tool in ("coverageProgramDiff", "surfaceCheck", "surfaceCheckAll"):
        yield command(f"build-{tool}", ("lake", "build", tool))

    def lean(stage, *args):
        return command(stage, ("lake", "env", "lean", "-M", "12288", *args))

    yield cargo("standard-capture", ("cargo", "test", "--test", "desugar_export",
                   "exchange::export_standard_bodies", "--", "--exact", "--ignored", "--nocapture"))
    for label, number in [*(("check", str(i)) for i in range(1, 9)),
                          ("list-contrast", "3"), ("refinement-contrast", "4")]:
        yield lean(f"standard-{label}-{number}", "--run", "tests/StandardBundleCertificates.lean", label, number,
                   "$CAP/standard-bodies-input.json", "$CAP/standard-bodies-builtins.json",
                   "$CAP/standard-bodies-operators.json")
    yield python("standard-bundle-retry", "tests/standard_bundle_retry.py", "--self-test")
    yield cargo("resource-trace-export", ("cargo", "test", "-p", "benitoite-std", "--lib", "resource_trace_file_"))
    yield cargo("resource-http-export", ("cargo", "test", "-p", "benitoite-vm", "--test", "http_runtime",
                   "exchange_respond_twice_and_releasing_checks_precede_socket_access",
                   "--", "--exact"))
    yield command("resource-compare", ("python3", "-B", "tests/test_resource_trace.py",
                   "--traces", "$D/resource-trace", "--report", "$D/resource-trace/report.json",
                   "--", "lake", "env", "lean", "-M", "12288", "--run", "tests/resource_trace.lean"))
    # 処理系の実行時の正規表現の NFA と、Lean の模型の書き出しを、その場で比べる（設計書 07-04
    # 「Scope of the formalization with refinements」）。台本が処理系の書き出し・模型の書き出し・比較を続けて走らせる。
    yield python("regex-nfa", "scripts/check/formal_regex_nfa.py", "--output", "$D/regex-nfa")
    yield command("build-intervalDiff", ("lake", "build", "intervalDiff"))
    yield lean("standard-preparation", "--run", "tests/StandardPreparation.lean")
    yield lean("resource-preparation", "--run", "tests/ResourceQueryPreparation.lean")
    for name in ("width", "named", "extensible", "try", "batch2", "batch3", "batch4", "range"):
        args = ("--output", "$D/range-exchange-comparison") if name == "range" else ()
        mode = "-B" if name.startswith("batch") else "-I"
        if name == "width":
            yield python("width-independent", "scripts/check/formal_plan.py", "_width", "$D/width-independent")
        else:
            yield python(f"{name}-independent", f"tests/test_{name}_exchange.py", *args, mode=mode)
        if name == "named":
            yield python("certificate-scan", "tests/test_certificate_scan.py")
            yield python("proof-recheck", "tests/test_proof_recheck.py", "$L/surfaceCheck")
            yield python("record-projection", "tests/test_record_projection.py", "$L/surfaceCheck",
                         "$R/target/debug/examples/answer_proof_queries")
            yield lean("certificate-scan-axioms", "tests/CertificateScan.lean")
            yield lean("record-projection-axioms", "tests/RecordProjection.lean")
            yield lean("refinement-axioms", "tests/refinement_type_audit.lean")
            yield command("check-axioms", ("awk", "-f", "scripts/check/formal_axioms.awk",
                                             "$D/refinement-type-audit.log"))
    yield cargo("desugar-export", ("cargo", "test", "-p", "benitoite-cli", "--features", "formal-exchange",
                                      "--test", "desugar_export", "--",
                                      "--include-ignored", "--nocapture", "--test-threads=1",
                                      "--skip", "export_interval", "--skip", "export_standard_bodies",
                                      "--skip", "export_desugar_corpus"))
    yield cargo("desugar-export-programs", ("cargo", "test", "-p", "benitoite-cli",
                                               "--features", "formal-exchange", "--test", "desugar_export",
                                               "export_desugar_corpus",
                                               "--", "--exact", "--ignored", "--nocapture"))
    yield python("p1-scope", "tests/p1_scope.py", "--exports", "$D")
    yield python("result-annotations", "tests/test_result_annotations.py", "$L/surfaceCheck", "$D")
    yield python("named-accessor-range", "tests/test_named_exchange.py", "--entry-exports", "$D", mode="-I")
    at = "exchange/desugar_export/check_at.py"
    yield python("at-entry", at, "$D/at-entry", "--self-test")
    yield python("at-runtime", at, "$D/at-runtime")
    yield python("entry-acceptance", "tests/test_entry_acceptance.py", "$D/entry-acceptance",
                 "$D/entry-acceptance-comparison", "$R/target/debug/examples/answer_proof_queries")
    yield python("refinement-plain", "tests/test_named_exchange.py", "--plain-export",
                 "$D/refinement-check-core", mode="-I")
    for name in ("identity", "manifest", "range", "vm"):
        yield cargo(f"interval-export-{name}", ("cargo", "test", "-p", "benitoite-cli",
                       "--features", "formal-exchange", "--test", "desugar_export",
                       f"export_interval_{name}", "--", "--nocapture"), desugar_dir=f"$I/{name}")
    yield cargo("build-cli", ("cargo", "build", "-p", "benitoite-cli", "--features", "formal-exchange",
                                  "--bin", "benitoite"))
    yield python("range-sources", "tests/test_range_sources.py",
                 "--exports", "$D/range-sources", "--cli", "$R/target/debug/benitoite",
                 "--output", "$D/range-source-comparison")
    yield python("range-budget", "tests/test_range_budget_sources.py",
                 "--rust-dir", "$D/range-budget", "--output-dir", "$D/range-budget-comparison")
    yield python("range-known-differences", "tests/test_range_known_differences.py",
                 "--cli", "$R/target/debug/benitoite", "--output-dir", "$D/range-known-differences")
    yield python("budget-source", str(_BUDGET_GENERATOR), "$B/source")
    yield cargo("budget-rust-export", ("cargo", "test", "--test", "desugar_export",
                   "exports_at_entry_comparison", "--", "--nocapture"), desugar_dir="$B")
    yield interval("collect")
    rust_dirs = [arg for name in SOURCE_DIRS for arg in ("--rust-dir", f"$I/{name}")]
    yield python("interval", "scripts/check/formal_plan.py", "_interval", "--",
                 "--output", "$I/comparison", "--source-dir", "$I/identity", *rust_dirs,
                 "--vm-dir", "$I/vm", "--cli", "$R/target/debug/benitoite")
    for profile in ("b3", "blocks", "g2", "g3", "k3", "k4", "m1", "t3"):
        yield python(f"batch-profile-{profile}", "exchange/desugar_export/check_batch3.py",
                     "--rust-dir", f"$D/batch3/{profile}", "--report", f"$D/batch3/{profile}-exchange-results.json")
    yield python("batch5", "tests/test_batch5_exchange.py", "--rust-dir", "$D/batch5")
    # 全プログラムの三段は、P1 の対象外の入力を除いた文書（_program_scope）を読む。
    corpus = tuple(f"$D/p1-scope/named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib"))
    yield command("program-desugar", ("$L/desugarDiff", *corpus, "$D/report.json"))
    yield command("program-builtins", ("$L/builtinCheck", *corpus, "$D/builtin-report.json"))
    yield command("program-coverage", ("$L/coverageProgramDiff", "$D/p1-scope/named-programs-coverage.json",
                                       corpus[1], "$D/named-programs-coverage-report.json"))
    for stage, stem in _NAMED_STAGES.items():
        yield python(stage, "scripts/check/formal_plan.py", "_named-input", "$D", stem)
    yield python("named-final", "scripts/check/formal_plan.py", "_named", "$D", "$C", "$O/batch2")
    yield interval("manifest")


_SIDES = ("rust", "lean")
_COMPARISONS = ("matched", "mismatched", "knownNarrower", "expectedRejection",
                "notComparable", "excluded", "notReached")
_COUNTS = ("accepted", "rejected", *_COMPARISONS, "preparationFailed")
_JUDGMENTS = {"accepted", "rejected", "unknown", "preparationFailed", "outOfScope", "notRun"}
_PRODUCTION_BUCKETS = {
    (True, True): "acceptedAtBoth",
    (True, False): "comparisonOnly",
    (False, True): "productionOnly",
    (False, False): "acceptedAtNeither",
}
_EXPORT_TEST_OPT_LEVEL = 1
_TIMEOUTS = {
    "namedPerInput": {"value": 60, "source": "check_named.py::run"},
    "budgetWholeInner": {"value": 600, "source": "budget-whole-inner の既定予算"},
    "stageDefault": {"value": 300, "source": "個別の検査段の既定打切り"},
    "stageOverrides": {
        **{stage: 600 for stage in (
            "lean-build", "build-desugarDiff", "build-builtinCheck", "build-coverageDiff",
            "build-coverageProgramDiff", "build-surfaceCheck", "build-surfaceCheckAll",
            "build-intervalDiff", "build-cli", "proof-rust-build", "proof-rust-clippy", "proof-rust-test",
            "formal-check-test",
            "coverage-export", "standard-capture", "resource-trace-export", "resource-http-export",
            "desugar-export", "interval-export-identity", "interval-export-manifest",
            "interval-export-range", "interval-export-vm", "budget-rust-export",
            "width-independent", "named-independent", "extensible-independent", "try-independent",
            "batch2-independent", "batch3-independent", "batch4-independent", "range-independent",
            "coverage-total", "coverage-view-total", "program-desugar", "program-builtins",
            "program-coverage", "p1-scope", "regex-nfa",
        )},
        **{f"standard-check-{i}": 120 for i in range(1, 9)},
        "standard-list-contrast-3": 120,
        "standard-refinement-contrast-4": 120,
        "desugar-export-programs": 900,
        "interval": 1500,
        "named-final": 1800,
    },
}
# 全比較の実行器が子を起動するときのメモリの上限（バイト）。応答器 2 GiB、Lean の比較の実行ファイル 8 GiB、
# 中で応答器と Lean を起動する Python の台本の段は台本と子の全体で 10 GiB とする。上限は機械を守るための
# 歯止めであり、超えた子は止めて理由の分かる失敗にする。判定の条件ではないので、上限の内で成功した子の
# 結果は上限の値によらない（設計書 07-03「Recording and citing results」）。
_MEMORY_LIMITS = {
    "answerer": {"value": 2 * 1024**3, "source": "応答器の最大常駐量 0.59 GB の約 3 倍（2026-11-26 の決定）"},
    "lean": {"value": 8 * 1024**3, "source": "Lean の周回 1 の最大常駐量 1.63 GB の約 5 倍（2026-11-26 の決定）"},
    "script": {"value": 10 * 1024**3, "source": "台本の段の全体。Lean 8 GiB と応答器 2 GiB の和（2026-11-27 の決定）"},
}
_UNIT_FIELDS = ("id", "stage", "first", "last", "keys", "rowKeys", "expected")


def _stage_timeout(config, stage):
    timeouts = config["timeoutSeconds"]
    return timeouts["stageOverrides"].get(stage, timeouts["stageDefault"]["value"])


# この段は段ごとの独立した期待を照合する。入力や入口の鍵を持つ比較行は別の段で扱う。
def _gate_commands():
    return {spec.stage: spec for spec in _stage_commands() if spec.stage not in _EXPORT_STAGES}


def _gate_key(stage):
    return dict(group="stage", input=stage)


def _is_build_stage(stage):
    return stage == "lean-build" or stage in _BUILD_OUTPUTS


class _ComparisonFailure(ValueError):
    pass


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _compare(condition, message):
    if not condition:
        raise _ComparisonFailure(message)


def _fields(value, names, label):
    _require(isinstance(value, dict) and value.keys() == set(names.split()), f"{label}: invalid fields")


def _version(document, label):
    _require(type(document["version"]) is int and document["version"] == 1, f"{label}: unsupported version")


def _nat(value):
    return type(value) is int and value >= 0


def _string(value):
    return isinstance(value, str) and bool(value)


def _strings(values):
    return isinstance(values, list) and all(_string(value) for value in values)


def _sha(value, digits=64):
    return isinstance(value, str) and re.fullmatch(f"[a-f0-9]{{{digits}}}", value) is not None


def _relative(value):
    _require(_string(value), "empty artifact path")
    path = PurePosixPath(value)
    _require(path.parts and not path.is_absolute() and ".." not in path.parts
             and path.as_posix() == value, f"invalid relative path: {value}")
    return path


def _file(root, name):
    path = root.resolve() / _relative(name)
    _require(path.is_file() and path.resolve() == path, f"missing or misplaced artifact: {name}")
    return path


def _unique(items, key, label):
    _require(isinstance(items, list), f"{label}: expected an array")
    result = {}
    for item in items:
        identity = key(item)
        _require(identity not in result, f"{label}: duplicate {identity}")
        result[identity] = item
    return result


def _artifact_path(row):
    _fields(row, "path bytes sha256", "artifact")
    name = row["path"]
    _relative(name)
    _require(_nat(row["bytes"]) and _sha(row["sha256"]), f"{name}: invalid size or SHA-256")
    return name


def _artifact(root, row):
    name = _artifact_path(row)
    path = _file(root, name)
    _require(path.stat().st_size == row["bytes"] and digest(path) == row["sha256"],
             f"{name}: artifact size or SHA-256 differs")
    return name


def _repository_artifact(row, repo):
    """リポジトリ内の参照を照合し、従来のファイル照合に渡す形を返す。"""
    _fields(row, "repo path bytes sha256", "repository artifact")
    _require(repo in REPOSITORIES and row["repo"] == repo, f"{repo}: artifact repository differs")
    ref = {name: row[name] for name in ("path", "bytes", "sha256")}
    _artifact_path(ref)
    return ref


def _source_bundle_path(repo, relative):
    _require(repo in REPOSITORIES, f"unknown repository role: {repo}")
    return f"sources/{repo}/{_relative(relative)}"


def _bundled_repository_artifact(row, repo):
    ref = _repository_artifact(row, repo)
    return dict(ref, path=_source_bundle_path(repo, ref["path"]))


def _inventory(plan):
    inventory = _unique(plan["artifacts"], _artifact_path, "bundle artifacts")
    untracked = _unique(plan["source"]["untracked"], _artifact_path, "untracked inputs")
    for path, ref in untracked.items():
        _require(path not in inventory or inventory[path] == ref, f"{path}: untracked input differs from artifact")
    inventory.update(untracked)
    return inventory


def _source_reference(repos, path):
    matches = [repo for repo in REPOSITORIES if path.is_relative_to(repos.path(repo))]
    _require(len(matches) == 1, f"source has no unique repository: {path.name}")
    repo = matches[0]
    return dict(repo=repo, **_reference(repos.path(repo), path))


def _approval_path(decision):
    _fields(decision, "repo path", "approval decision")
    return _source_bundle_path(decision["repo"], decision["path"])


def _unique_members(path):
    def object_pairs(pairs):
        result = dict(pairs)
        _require(len(result) == len(pairs), f"{path.name}: duplicate JSON member")
        return result
    return object_pairs


def _json_nesting_error(path):
    return ValueError(f"{path.name}: JSON nesting exceeds the reader's recursion limit ({sys.getrecursionlimit()})")


def _read(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_members(path))
    except RecursionError:
        # json は入れ子を再帰で読むので、深い文書は再帰の上限で RecursionError になる（読める深さは Python の
        # 版で違い、3.9 は約 1,000 段、3.13 は 5,000 段を読む）。
        # RuntimeError の派生で部分の実行と run-worker の except に入らないので、理由つきの ValueError に替え、
        # 部分の記録に失敗として残す（設計書 07-03「Recording and citing results」）。
        raise _json_nesting_error(path) from None


def _input_key(key):
    _fields(key, "group input", "input key")
    _require(_string(key["group"]) and _string(key["input"]), "invalid input key")
    return key["group"], key["input"]


def _row_key(key):
    _fields(key, "group input kind name", "row key")
    group, name = _input_key({field: key[field] for field in ("group", "input")})
    _require(_string(key["kind"]) and (key["name"] is None or _string(key["name"])), "invalid row key")
    return group, name, key["kind"], key["name"]


def _approval(approval, inventory):
    _fields(approval, "date reviewer decision", "approval")
    date.fromisoformat(approval["date"])
    _require(_string(approval["reviewer"]) and _approval_path(approval["decision"]) in inventory,
             "approval decision missing from bundle")


def _location(location):
    if location is not None:
        _fields(location, "source start end path index", "location")
        if location["source"] is not None:
            _relative(location["source"])
        for field in ("start", "end", "index"):
            _require(location[field] is None or _nat(location[field]), f"invalid location {field}")
        path = location["path"]
        _require(path is None or (isinstance(path, list) and all(map(_nat, path))), "invalid location path")


def _judgment(side, *, expected):
    fields = "status code location" if expected else "status code location detail"
    _fields(side, fields, "judgment")
    _require(side["status"] in _JUDGMENTS, "unknown judgment")
    _require(side["code"] is None or _string(side["code"]), "invalid judgment code")
    _location(side["location"])
    if not expected and side["status"] != "accepted":
        _require(side["detail"] is not None, f"missing {side['status']} reason")


def _batch(batch):
    if batch is None:
        return
    _fields(batch, "category unconvertiblePrims check", "batch")
    _require(_string(batch["category"]) and _strings(batch["unconvertiblePrims"]), "invalid batch category or prims")
    check = batch["check"]
    if check is None:
        _require(batch["category"] == "unconverted", "missing batch check")
    else:
        _require(batch["category"] != "unconverted", "unconverted row has a batch check")
        _fields(check, "status phase code location reason", "batch check")
        _require(check["status"] in {"accepted", "rejected", "unknown"}
                 and check["phase"] in {"typing", "requiredCheck"}, "invalid batch check")
        _require(check["code"] is None or _string(check["code"]), "invalid batch check code")
        _location(check["location"])
        if check["status"] == "accepted":
            _require(check["phase"] == "requiredCheck" and all(check[field] is None
                     for field in ("code", "location", "reason")), "invalid successful batch check")
        else:
            _require(check["reason"] is not None and check["location"] is not None,
                     "missing batch check reason or location")


def _rust_rejection(code, location, reason):
    if reason == "noMainFile":
        _require(code is None and location is None, "unexpected diagnostic for NoMainFile")
        return
    _require(reason == "rustDiagnostic" and isinstance(code, str) and re.fullmatch(r"E[0-9]{4}", code),
             "missing or invalid Rust rejection code")
    _location(location)
    if location is not None:
        _require(_string(location["source"]) and _nat(location["start"]) and _nat(location["end"])
                 and location["start"] <= location["end"] and location["path"] is None and location["index"] is None,
                 "invalid Rust primary diagnostic location")


def _expected(row, inventory):
    _fields(row, "key comparison rust lean batch reason evidence approval", "expected row")
    key = _row_key(row["key"])
    _require(row["comparison"] in {"knownNarrower", "notComparable", "expectedRejection", "excluded"},
             f"{key}: comparison cannot be an approved difference")
    _require(_string(row["reason"]), f"{key}: missing expectation reason")
    for side in _SIDES:
        _judgment(row[side], expected=True)
    if row["comparison"] == "excluded":
        _require((row["rust"]["status"], row["lean"]["status"]) == ("rejected", "notRun"),
                 f"{key}: invalid exclusion")
        _rust_rejection(row["rust"]["code"], row["rust"]["location"], row["reason"])
    _batch(row["batch"])
    refs = [_bundled_repository_artifact(ref, ref["repo"]) for ref in row["evidence"]]
    evidence = _unique(refs, _artifact_path, "expectation evidence")
    _require(evidence and all(inventory.get(path) == ref for path, ref in evidence.items()),
             f"{key}: missing or changed expectation evidence")
    _approval(row["approval"], inventory)
    return key


def _plan(document, bundle, *, part_id=None):
    # 版 1 の担当の割り当て（workers）は、部分を走らせる機械を実行のときに選ぶ版 2 の計画に替えた
    # （設計書 07-03「Recording and citing results」）。旧形式を黙って版 1 の単機の計画として読まない。
    _require(isinstance(document, dict) and "workers" not in document,
             "plan: the version 1 worker assignment is no longer supported; use a version 2 plan")
    fields = "version profile base head source tools config artifacts units"
    distributed = document.get("version") == 2
    if distributed:
        fields += " distributed"
    _fields(document, fields, "plan")
    _require(type(document["version"]) is int and document["version"] in (1, 2), "plan: unsupported version")
    _require(not distributed or document["distributed"] is True, "plan: invalid distributed flag")
    _require(document["profile"] in ("full", "local"), "invalid plan profile")
    _require(all(_sha(document[field], 40) for field in ("base", "head")), "invalid Git ID")
    source = document["source"]
    _fields(source, "changedPaths diffSha256 untracked", "source")
    _require(_strings(source["changedPaths"]) and _sha(source["diffSha256"]), "invalid source state")
    for path in source["changedPaths"]:
        _relative(path)
    tools = _unique(document["tools"], _tool, "plan tools")
    _require({"lean-toolchain", "lean"} <= tools.keys(), "missing planned Lean toolchain or version")
    config = document["config"]
    fields = "cargoFeatures leanArgs exchangeVersions seed proofSteps timeoutSeconds proofExchange memoryLimits"
    if document["profile"] == "full":
        fields += " exportTestOptLevel productionProofMultiplier"
        level = config["exportTestOptLevel"]
        _require(type(level) is int and level == _EXPORT_TEST_OPT_LEVEL, "export test optimization differs")
        _require(_nat(config["productionProofMultiplier"]) and config["productionProofMultiplier"] == 1,
                 "production proof multiplier differs")
    _fields(config, fields, "config")
    _require(isinstance(config["cargoFeatures"], list) and _strings(config["cargoFeatures"])
             and len(set(config["cargoFeatures"])) == len(config["cargoFeatures"])
             and all(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_+./?-]*", feature)
                     for feature in config["cargoFeatures"]), "invalid planned Cargo features")
    _require(_strings(config["leanArgs"]), "invalid planned Lean arguments")
    _fields(config["proofSteps"], "value source", "proofSteps")
    _require(0 < config["proofSteps"]["value"] <= 2**64 - 1 and _nat(config["proofSteps"]["value"]),
             "invalid planned proof steps")
    _require(config["exchangeVersions"] == _DOCUMENT_VERSIONS and
             all(type(v) is int for v in config["exchangeVersions"].values()), "planned exchange versions differ")
    exchange = config["proofExchange"]
    _fields(exchange, "maxRounds proofMultiplier source", "proofExchange")
    _require(exchange["maxRounds"] == 2 and _nat(exchange["maxRounds"]) and
             _nat(exchange["proofMultiplier"]) and 0 < exchange["proofMultiplier"] <= 2**64 - 1
             and _string(exchange["source"]), "invalid planned proof exchange limits")
    _require(config["timeoutSeconds"] == _TIMEOUTS, "timeout configuration differs")
    _require(config["memoryLimits"] == _MEMORY_LIMITS, "memory limit configuration differs")
    inventory = _unique(document["artifacts"], _artifact_path, "bundle artifacts")
    untracked = _unique(source["untracked"], _artifact_path, "untracked inputs")
    for path, row in untracked.items():
        _require(path not in inventory or inventory[path] == row, f"{path}: untracked input differs from artifact")
    inventory.update(untracked)
    units = _unique(document["units"], lambda row: row["id"], "plan units")
    _require(units, "plan has zero parts")
    ends = defaultdict(int)
    seen_inputs = defaultdict(set)
    prior = set()
    for identifier, unit in units.items():
        _fields(unit, " ".join(_UNIT_FIELDS) + " dependsOn", "plan unit")
        stage, first, last = (unit[field] for field in ("stage", "first", "last"))
        _require(_string(stage) and re.fullmatch(re.escape(stage) + r"-[0-9]{4}", identifier),
                 f"{identifier}: invalid part ID")
        _require(_nat(first) and _nat(last) and first == ends[stage] < last,
                 f"{identifier}: noncontiguous or empty interval")
        inputs = _unique(unit["keys"], _input_key, f"{identifier} input keys")
        _require(len(inputs) == last - first, f"{identifier}: interval/key count differs")
        _require(seen_inputs[stage].isdisjoint(inputs), f"{identifier}: duplicate input across parts")
        rows = _unique(unit["rowKeys"], _row_key, f"{identifier} row keys")
        if stage in _gate_commands():
            _require(len(unit["keys"]) == 1, f"{identifier}: a command stage must have one key")
            [candidate] = unit["keys"]
            configured = (_is_build_stage(stage) and candidate["group"] == "stage" and
                          re.fullmatch(re.escape(stage) + r"/[a-zA-Z0-9_.-]+", candidate["input"]))
            _require((candidate == _gate_key(stage) or configured) and not rows,
                     f"{identifier}: a command stage needs its single fixed key")
        else:
            _require({key[:2] for key in rows} == inputs.keys(), f"{identifier}: row/input keys differ")
        expected = _unique(unit["expected"], lambda row: _expected(row, inventory), f"{identifier} expectations")
        _require(expected.keys() <= rows.keys(), f"{identifier}: unexpected expectation key")
        deps = unit["dependsOn"]
        _require(_strings(deps) and len(set(deps)) == len(deps) and set(deps) <= prior,
                 f"{identifier}: invalid part dependencies")
        ends[stage] = last
        seen_inputs[stage].update(inputs)
        prior.add(identifier)
    if distributed:
        _distributed_units(document, units, tools)
    if bundle is None:
        # 再利用の引用元の計画は、束を持たずに計画の内容だけを照合する。
        return units, tools
    if part_id is None:
        needed = inventory.keys()
    else:
        _require(part_id in units, f"unknown part: {part_id}")
        needed = _needed_artifacts(units[part_id]["stage"], set(row["path"] for row in document["artifacts"]))
    for path in needed:
        _artifact(bundle, inventory[path])
    return units, tools


# 機械の名前は操作者が渡す（ふつうはホスト名）。出力先の machines/<名前>/ と記録のファイル名に使うので、
# 区切りの文字を含めない。同じホストの二つの作業木は別の名前で区別する。
_MACHINE = re.compile(r"[a-z0-9][a-z0-9-]*")


def _distributed(plan):
    """複数機の計画（版 2）か。版 2 の計画は部分と依存だけを持ち、部分を走らせる機械を実行のときに選ぶ。"""
    return isinstance(plan, dict) and plan.get("version") == 2 and plan.get("distributed") is True


def _machine_name(value):
    _require(isinstance(value, str) and _MACHINE.fullmatch(value) is not None, f"invalid machine name: {value}")
    return value


def _required_builds(stage):
    """ビルド以外の段が使うビルドの段。段の道具の実行ファイルを作るビルドと lean-build。

    複数機の計画では、どの機械で走らせてもその機械のビルドを使うので、dependsOn に書かずにここから求める。
    """
    gates = _gate_commands()
    _require(stage in gates or stage in ("surface-all", "budget-whole-inner", *_COMPARISON_TOOLS),
             f"{stage}: unknown stage")
    _require(not _is_build_stage(stage), f"{stage}: a build stage has its builds in dependsOn")
    names = _unit_tools(stage)
    required = {producer for producer in _BUILD_OUTPUTS if _build_name(producer) in names}
    # 守りとして、ビルド以外のすべての段に lean-build を要るビルドに含める。合成が照合するのは宣言した
    # 道具の SHA-256 だけなので、台本が宣言の外で Lean の実行ファイルを起動する場合は照合できない。そうした
    # 起動を守るのは、比較の前にその機械で lean-build（既定のターゲットの七つの実行ファイル）を走らせる
    # こと、既にあるなら _existing_build が七つを今の実行ファイルと比べることである。
    required.add("lean-build")
    return required


def _build_dependencies(unit, units, plan):
    """部分が使うビルドの部分の ID（計画の順）。単機の計画とビルドの部分は dependsOn に書いたビルドを使う。"""
    if not _distributed(plan) or _is_build_stage(unit["stage"]):
        return [dep for dep in unit["dependsOn"] if _is_build_stage(units[dep]["stage"])]
    stages = _required_builds(unit["stage"])
    return [identifier for identifier, row in units.items() if row["stage"] in stages]


def _dependency_ids(unit, units, plan):
    """dependencies.json に並ぶ依存の ID。複数機の計画のビルド以外の部分は、求めたビルドを後ろに足す。"""
    extra = (_build_dependencies(unit, units, plan)
             if _distributed(plan) and not _is_build_stage(unit["stage"]) else [])
    return [*unit["dependsOn"], *extra]


def _distributed_units(plan, units, tools):
    """複数機の計画の部分と依存。ビルドは段ごとに一つ置き、機械ごとに一度ずつ走らせる。

    ビルド以外の部分は dependsOn にビルドを書かない。部分を別の機械へ移しても、移した先の機械の
    同じ ID のビルドを使えるようにするためである。
    """
    _require("rustc" in tools, "missing planned rustc version")
    _require(plan["config"]["leanArgs"] == ["-M", "12288"], "distributed Lean arguments differ")
    builds = {}
    for identifier, unit in units.items():
        stage = unit["stage"]
        if _is_build_stage(stage):
            _require(stage not in builds, f"{identifier}: a distributed plan has one part per build stage")
            builds[stage] = identifier
            _require(all(_is_build_stage(units[dep]["stage"]) for dep in unit["dependsOn"]),
                     f"{identifier}: a build part depends only on build parts")
        else:
            _require(not any(_is_build_stage(units[dep]["stage"]) for dep in unit["dependsOn"]),
                     f"{identifier}: a distributed plan derives build dependencies from the stage tools")
    for identifier, unit in units.items():
        if not _is_build_stage(unit["stage"]):
            missing = _required_builds(unit["stage"]) - builds.keys()
            _require(not missing, f"{identifier}: missing build stages {sorted(missing)}")
    return builds


def _lean_identity(version):
    # Lean --version のターゲットだけは別 OS・別 CPU で異なる。
    return re.sub(r"^(Lean \(version [^,]+), [^,]+, (commit [0-9a-f]+, [^)]+\))$", r"\1, \2", version)


def _part_environment(part, unit, plan, tools):
    """部分の環境の記録を計画に照合し、機械の名前と node を返す。

    複数機の計画では、OS・CPU は証拠として記録するだけで照合しない。判定を左右する実行ファイルは
    SHA-256 で、入力は束の資料の SHA-256 で照合するためである（設計書 07-03「Recording and citing results」）。
    """
    environment = part["environment"]
    _fields(environment, "head worker node platform architecture role leanToolchain leanVersion rustcVersion "
            "leanArgs memoryLimitBytes peakRssBytes", "environment")
    _require(environment["head"] == plan["head"], f"{unit['id']}: part HEAD differs from plan")
    _require(all(_string(environment[field]) for field in ("node", "platform", "architecture")),
             f"{unit['id']}: missing machine identity")
    _require(environment["leanArgs"] == plan["config"]["leanArgs"], "Lean arguments differ from plan")
    _require(environment["leanToolchain"] == tools["lean-toolchain"]["version"], "Lean toolchain differs from plan")
    # Linux で scope の値を読めなくても、計画で決まった上限は残せる（_memory_fields）。
    limit, peak = environment["memoryLimitBytes"], environment["peakRssBytes"]
    _require(limit is None or limit in {row["value"] for row in plan["config"]["memoryLimits"].values()},
             f"{unit['id']}: memory limit differs from plan")
    _require(peak is None or _nat(peak), f"{unit['id']}: invalid peak resident set size")
    worker = environment["worker"]
    if not _distributed(plan):
        _require(worker is None and environment["rustcVersion"] is None, "unexpected worker identity")
        _require(environment["leanVersion"] == tools["lean"]["version"], "Lean version differs from plan")
    else:
        _require(isinstance(worker, str) and _MACHINE.fullmatch(worker) is not None,
                 f"{unit['id']}: invalid machine name")
        _require(_lean_identity(environment["leanVersion"]) == _lean_identity(tools["lean"]["version"]),
                 "Lean version differs from plan")
        _require(environment["rustcVersion"] == tools["rustc"]["version"], "Rust version differs from plan")
    return worker, environment["node"]


def _tool(tool):
    _fields(tool, "name version sha256", "tool")
    _require(_string(tool["name"]) and _string(tool["version"]) and _sha(tool["sha256"]), "invalid tool")
    return tool["name"]


def _exit(exit_status, *, expected=0):
    _fields(exit_status, "code signal timedOut", "exit")
    code, signal, timeout = (exit_status[field] for field in ("code", "signal", "timedOut"))
    _require(type(timeout) is bool and (code is None or _nat(code))
             and (signal is None or (_nat(signal) and signal > 0))
             and not (code is not None and signal is not None)
             and (timeout or code is not None or signal is not None), "invalid process exit")
    if timeout:
        raise _ComparisonFailure("unexpected timeout")
    stop = getattr(exit_status, "memory_stop", None)
    if signal is not None:
        raise _ComparisonFailure(f"command terminated by signal {signal}" + ("" if stop is None else f": {stop}"))
    if code != expected:
        raise _ComparisonFailure(f"unexpected command exit {code}" + ("" if stop is None else f": {stop}"))


def _terminal_statuses(row):
    rust, lean = (row[side]["status"] for side in _SIDES)
    proof = row.get("proof")
    if lean in {"accepted", "rejected"} and proof is not None and proof["status"] != "complete":
        lean = "unknown"
    return rust, lean


def _counts(rows):
    counts = dict.fromkeys(_COUNTS, 0)
    for row in rows:
        counts[row["comparison"]] += 1
        # 判定の二欄は両側一致の判定を数える。準備の失敗はどちらか一方でも一行と数える。
        rust, lean = _terminal_statuses(row)
        if rust == lean and rust in ("accepted", "rejected"):
            counts[rust] += 1
        if "preparationFailed" in (rust, lean):
            counts["preparationFailed"] += 1
    return counts


def _approved_budget_timeout(unit):
    key = dict(group="golden", input="budget-whole-inner", kind="program", name=None)
    return unit["stage"] == "budget-whole-inner" and any(
        row["key"] == key and row["comparison"] == "notComparable"
        and row["reason"] == "budgetWholeInnerTimeout" and row["batch"] is None
        and row["rust"] == dict(status="rejected", code="E0519", location=None)
        and row["lean"] == dict(status="unknown", code=None, location=None)
        for row in unit["expected"])


def _compared_part(unit, counts):
    _compare(counts["matched"] + counts["expectedRejection"] > 0
             or (_approved_budget_timeout(unit) and counts["notComparable"] == 1),
             "part has zero compared or verified rejection rows")


def _rows(unit, rows, inventory):
    wanted = set(map(_row_key, unit["rowKeys"]))
    actual = _unique(rows, lambda row: _row_key(row["key"]), "result row keys")
    _require(actual, "part has zero rows")
    _require(actual.keys() == wanted, f"row keys differ: missing {wanted - actual.keys()}, extra {actual.keys() - wanted}")
    expected = {_row_key(row["key"]): row for row in unit["expected"]}
    differences = set()
    for key, row in actual.items():
        _fields(row, "key rust lean batch comparison reason witnesses proof", "result row")
        for side in _SIDES:
            _judgment(row[side], expected=False)
        _batch(row["batch"])
        witnesses = row["witnesses"]
        _require(_strings(witnesses) and witnesses and set(witnesses) <= inventory.keys(),
                 f"{key}: missing row witness")
        rust, lean = _terminal_statuses(row)
        _compare(not _is_p1_violation(row), f"{key}: P1 violation")
        comparison = row["comparison"]
        _require(comparison in _COMPARISONS, f"{key}: unknown comparison: {comparison}")
        _compare(comparison not in {"mismatched", "notReached"}, f"{key}: failed comparison: {comparison}")
        proof = row["proof"]
        if proof is not None:
            _compare(proof["status"] == "complete" and proof["reason"] is None and proof["p1Candidate"] is False,
                     f"{key}: incomplete proof cannot be adopted")
        if comparison == "matched":
            _compare(rust == lean and rust in {"accepted", "rejected"} and row["reason"] is None,
                     f"{key}: matched row has unequal or incomparable judgments")
            _compare(all(row["rust"][field] == row["lean"][field] for field in ("code", "location")),
                     f"{key}: matched diagnostics differ")
            _compare(row["batch"] is None or row["batch"]["category"] not in
                     {"unconverted", "outOfScope", "lazyRestriction"}, f"{key}: matched row has excluded batch category")
            _compare(row["batch"] is None or row["batch"]["check"]["status"] == lean,
                     f"{key}: matched row has a different batch judgment")
        else:
            differences.add(key)
            _compare(key in expected, f"{key}: unapproved difference")
            fixed = expected[key]
            for field in ("comparison", "batch", "reason"):
                _compare(row[field] == fixed[field], f"{key}: unexpected {field}")
            for side in _SIDES:
                _compare({field: row[side][field] for field in fixed[side]} == fixed[side],
                         f"{key}: unexpected {side} judgment")
            if comparison == "knownNarrower":
                _require((rust, lean) == ("rejected", "accepted"), f"{key}: invalid knownNarrower judgments")
            if comparison == "excluded":
                _require((rust, lean) == ("rejected", "notRun"), f"{key}: invalid exclusion")
                _rust_rejection(row["rust"]["code"], row["rust"]["location"], row["reason"])
            if comparison == "expectedRejection":
                _require("rejected" in (rust, lean), f"{key}: expected rejection did not occur")
    _compare(differences == expected.keys(), f"approved difference not observed: {expected.keys() - differences}")
    return _counts(rows)


def _part(path, plan_sha, unit, plan, tools, *, surface_sources=None, adopted=False):
    part = _read(path)
    config = plan["config"]
    _fields(part, "version planSha256 " + " ".join(_UNIT_FIELDS)
            + " toolArtifacts environment command exit commandExits wallNanos counts rows artifacts proofRuns", "part")
    _version(part, "part")
    _require(part["planSha256"] == plan_sha, f"{unit['id']}: plan SHA-256 differs")
    for field in _UNIT_FIELDS:
        _require(part[field] == unit[field], f"{unit['id']}: part {field} differs")
    _require(all(_nat(part[field]) for field in ("first", "last", "wallNanos")), "invalid part interval or duration")
    _part_environment(part, unit, plan, tools)
    _require(_strings(part["command"]) and part["command"], "missing part command")
    _exit(part["exit"])
    actual_tools = _unique(part["toolArtifacts"], _tool, "part tool artifacts")
    _require(actual_tools, "missing part tool artifacts")
    if _distributed(plan):
        _require(actual_tools.keys() == _unit_tools(unit["stage"]), f"{unit['id']}: missing or extra worker executables")
    for name, tool in actual_tools.items():
        # 実行ファイルのハッシュは構成ごとの記録に残す。
        _require(name in tools, f"{name}: unplanned part tool")
        _require(tool["version"] == tools[name]["version"], f"{name}: part tool version differs from plan")
    inventory = _unique(part["artifacts"], lambda row: _artifact(path.parent, row), "part artifacts")
    files = set()
    for child in path.parent.rglob("*"):
        _require(not child.is_symlink(), "part output contains a symbolic link")
        if child.is_file() and child != path and not (adopted and child == path.parent / _ADOPTION):
            files.add(child.relative_to(path.parent).as_posix())
    _require(files == inventory.keys(),
             f"part artifact inventory differs: unrecorded {files - inventory.keys()}")
    started = set()
    for child in part["commandExits"]:
        _fields(child, "key argv exit wallNanos artifact proofExchange", "child command")
        phase = child["proofExchange"]
        if phase is not None:
            _fields(phase, "round phase", "child proof phase")
            _require(_nat(phase["round"]) and phase["phase"] in ("queries", "answer", "recheck"),
                     "invalid child proof phase")
        started.add(_input_key(child["key"]))
        _require(_strings(child["argv"]) and child["argv"] and _nat(child["wallNanos"]), "invalid child command")
        if unit["stage"] != "budget-whole-inner" and not _production_child(unit, config, child):
            _exit(child["exit"])
        report = child["artifact"]
        _fields(report, "path bytes sha256", "child report")
        _require(inventory.get(report["path"]) == report, "missing child report")
    planned_starts = set(map(_input_key, unit["keys"]))
    production = {}
    if "surface-report.json" in inventory:
        surface = _read(path.parent / "surface-report.json")
        _require(surface["proofRuns"] == part["proofRuns"] and surface["commandExits"] == part["commandExits"],
                 "part proof or child history differs from the surface report")
        source_rows = surface["inputs"]
        _require([row["key"] for row in source_rows] == unit["keys"], "surface report keys differ")
        proof_entries = set()
        for row in source_rows:
            if row["rustExcluded"] or row["outsideNames"]:
                planned_starts.remove(_input_key(row["key"]))
            else:
                key = _input_key(row["key"])
                proof_entries.add((key, _canonical(_ORIGINAL)))
                ref = row["batch"]["report"]
                _require(inventory.get(_artifact_path(ref)) == ref, "missing terminal batch report")
                batch = _read(path.parent / ref["path"])
                proof_entries.update((key, entry) for entry in _proof_reports(batch, row["key"], True))
        _require(proof_entries == {(_input_key(run["key"]), _canonical(run["entry"])) for run in part["proofRuns"]},
                 "proof histories do not cover the strict and batch entries")
    _require(started == planned_starts, "child command keys differ")
    if unit["stage"] == "surface-all":
        _require("surface-report.json" in inventory, "missing raw surface report")
        rebuilt, production = _read_surface_part(path.parent, unit, surface, config, surface_sources)
        _require(rebuilt == part["rows"], "surface comparison rows differ from the raw verdicts")
    else:
        _require(not part["proofRuns"], "proof runs on an unrelated stage")
    if unit["stage"] == "budget-whole-inner":
        [child] = part["commandExits"]
        [row] = part["rows"]
        rebuilt = _budget_whole_row(path.parent, unit, child, row["rust"]["detail"], config)
        _compare(rebuilt == row, "whole-budget comparison differs from the raw verdict")
    if unit["stage"] in _gate_commands():
        _require(not part["rows"] and not part["proofRuns"] and len(part["commandExits"]) == 1,
                 "unverified command stage")
        names = _command_tools(unit["stage"], _gate_commands()[unit["stage"]])
        _require(actual_tools.keys() == names, "command stage tool artifacts differ")
        _check_gate(unit["stage"], path.parent, part["commandExits"][0])
        if unit["stage"] in _PROGRAM_STAGES:
            _check_program_scope(path.parent, plan)
        _require(part["counts"] == _counts([]), "a command stage has comparison counts")
        return part["counts"], part["artifacts"], production
    counts = _rows(unit, part["rows"], inventory)
    _require(all(_nat(value) for value in part["counts"].values()) and part["counts"] == counts, "part counts differ")
    _compared_part(unit, counts)
    return counts, part["artifacts"], production


def _check_build_artifacts(unit, units, plan, actual, dependency_path, *, environment, builds=None):
    """使う実行ファイルの SHA-256 と機械が、同じ機械のビルドの部分の記録と一致することを確かめる。

    複数機の計画では機械の名前と node で照合し、OS・CPU は照合しない。builds を渡さなければ、
    部分が使うビルドを _build_dependencies で求める。
    """
    fields = ("worker", "node") if _distributed(plan) else ("worker", "node", "platform", "architecture")
    for identifier in _build_dependencies(unit, units, plan) if builds is None else builds:
        stage = units[identifier]["stage"]
        previous = _read(dependency_path(identifier))
        _require(all(previous["environment"][field] == environment[field] for field in fields),
                 f"{unit['id']}: build result belongs to another machine")
        for name in sorted(_build_outputs(stage) & actual.keys()):
            _require(any(row["name"] == name and row["sha256"] == actual[name] for row in previous["toolArtifacts"]),
                     f"{unit['id']}: {name} differs from the build part")


def _selection_key(units, selection, distributed):
    """採る部分の鍵。複数機の計画のビルドは機械ごとに一つずつ採るので、機械の名前と ID の組にする。

    複数機の計画の結果は、ビルド以外を <部分の ID>/、ビルドを machines/<機械の名前>/<部分の ID>/ に置く。
    依存の部分を同じ置き場の相対パスで読むためである。
    """
    if not distributed:
        _fields(selection, "id resultPath sha256 attempts", "selected part")
        return selection["id"]
    _fields(selection, "id machine resultPath sha256 attempts", "selected part")
    identifier = selection["id"]
    machine = _machine_name(selection["machine"])
    build = identifier in units and _is_build_stage(units[identifier]["stage"])
    expected = f"machines/{machine}/{identifier}/part.json" if build else f"{identifier}/part.json"
    _require(selection["resultPath"] == expected, f"{identifier}: part result is not at {expected}")
    return (machine, identifier) if build else identifier


def _merge(plan_path, bundle, result_root, selections, judgment, reuse=None):
    """採用する部分を固定計画の順に合成する。ファイルの参照は result_root からの相対パス。

    reuse を渡すと、前回の計画の部分を写した段と、表層の部分の写した入力を、その引用と照合して採る。
    """
    plan = _read(plan_path)
    plan_sha = digest(plan_path)
    units, tools = _plan(plan, bundle)
    distributed = _distributed(plan)
    selected = _unique(selections, lambda part: _selection_key(units, part, distributed), "selected parts")
    # ビルド以外の部分は計画の各 ID をちょうど一つ採る。複数機の計画のビルドは機械ごとに一つずつ採り、
    # どの部分も使わなかったビルドも記録に残す。判定には各部分が使った道具と入力の
    # SHA-256 を用いるためである（設計書 07-03「Recording and citing results」）。
    order = []
    for identifier, unit in units.items():
        if distributed and _is_build_stage(unit["stage"]):
            order.extend(sorted(key for key in selected if isinstance(key, tuple) and key[1] == identifier))
        else:
            _require(identifier in selected, "missing or extra part")
            order.append(identifier)
    _require(len(order) == len(selected), "missing or extra part")
    surface_sources = None
    if any(unit["stage"] == "surface-all" for unit in units.values()):
        files = [_file(bundle, f"named-programs-{role}.json") for role in ("corpus", "builtins", "stdlib")]
        documents, indexes = _exchange_inputs(files, plan["config"])
        surface_sources = documents, indexes, _scope(documents)
    totals = dict.fromkeys(_COUNTS, 0)
    production_totals = {}
    if plan["profile"] == "full":
        production_totals = {phase: dict.fromkeys(_PRODUCTION_BUCKETS.values(), 0)
                             for phase in ("initial", "rechecked")}
    round_entries = set()
    artifacts = []
    machine_nodes, machine_hashes = {}, {}
    cited_parts, reused_inputs = [], []
    attempt_violations = []
    for key in order:
        selection = selected[key]
        identifier = selection["id"]
        unit = units[identifier]
        path = _file(result_root, selection["resultPath"])
        _require(digest(path) == selection["sha256"], f"{identifier}: part SHA-256 differs")
        part = _read(path)
        attempt_violations.extend(_attempts(result_root, selection, plan_sha, unit, plan, tools))
        cited = reuse is not None and part["planSha256"] == reuse["previousSha"]
        if cited:
            counts, part_artifacts, production, environment, used = _cited_unit(
                path, unit, units, plan, tools, reuse, selected)
            cited_parts.append(identifier)
        else:
            counts, part_artifacts, production = _part(
                path, plan_sha, unit, plan, tools, surface_sources=surface_sources)
            environment = part["environment"]
            used = {row["name"]: row["sha256"] for row in part["toolArtifacts"]}
            if unit["stage"] == "surface-all":
                reused_inputs.extend(_check_reused_inputs(
                    path, unit, part, _read(path.parent / "surface-report.json"), reuse, plan))
        if distributed:
            machine, node = _part_environment(dict(environment=environment), unit, plan, tools)
            _require(machine == selection["machine"], f"{identifier}: part machine differs from the selection")
            # 一つの機械の名前は一つの node の一つの作業木を指す。OS・CPU は記録だけで照合しない。
            _require(machine_nodes.setdefault(machine, node) == node, f"{identifier}: machine {machine} ran on another node")
            for name, sha in used.items():
                _require(machine_hashes.setdefault((machine, name), sha) == sha,
                         f"{identifier}: {name} executable SHA-256 changed on machine {machine}")
            if not cited:
                needed = _build_dependencies(unit, units, plan)
            else:
                # 写した段は、鍵に入れた実行ファイルを作るビルドが同じ機械にあり、SHA-256 が一致することを求める。
                needed = [build for build, row in units.items() if _build_outputs(row["stage"]) & used.keys()]
            for build in needed:
                _require((machine, build) in selected, f"{identifier}: build {build} is missing on machine {machine}")
            _check_build_artifacts(unit, units, plan, used,
                                   lambda build: _file(result_root, selected[(machine, build)]["resultPath"]),
                                   environment=environment, builds=needed)
        for phase, counts_by_outcome in production.items():
            for outcome, count in counts_by_outcome.items():
                production_totals[phase][outcome] += count
        if plan["profile"] == "full" and unit["stage"] == "surface-all":
            round_entries.update(_external_round_entries(part["proofRuns"]))
        if unit["stage"] == "budget-whole-inner":
            [row] = _read(path)["rows"]
            observed = _whole_budget_observed(bundle / "whole-budget/at-entry")
            _require(row["rust"]["detail"] == observed, "whole-budget Rust diagnostic differs from the bundle")
        if unit["stage"] in _gate_commands():
            saved_inputs = {row["path"]: row for row in part_artifacts}
            for prefix in _gate_inputs(unit["stage"]):
                matching = [row for row in plan["artifacts"]
                            if not prefix or row["path"] == prefix or row["path"].startswith(prefix + "/")]
                _require(matching, f"{identifier}: no planned inputs for {prefix}")
                for row in matching:
                    name = "data/" + _stage_destination(row["path"])
                    _require(saved_inputs.get(name) == dict(row, path=name), f"{identifier}: input changed: {name}")
        dependency_ids = _dependency_ids(unit, units, plan)
        if dependency_ids and not cited:
            dependencies = _read(path.parent / "dependencies.json")
            _require([entry["id"] for entry in dependencies] == dependency_ids,
                     f"{identifier}: dependency order differs")
            for entry in dependencies:
                # 複数機の計画のビルドの依存は、同じ機械の名前の下のビルドを指す。
                dependency_key = ((selection["machine"], entry["id"])
                                  if distributed and _is_build_stage(units[entry["id"]]["stage"]) else entry["id"])
                _require(dependency_key in selected, f"{identifier}: dependency {entry['id']} is not selected")
                adopted = selected[dependency_key]["attempts"][-1]
                _require(entry["failure"] is None and all(entry["artifact"][field] == adopted[field]
                         for field in ("sha256", "bytes")), f"{identifier}: dependency attempt differs")
            if not distributed:
                actual = {row["name"]: row["sha256"] for row in part["toolArtifacts"]}
                _check_build_artifacts(unit, units, plan, actual,
                                       lambda dep: _file(result_root, selected[dep]["resultPath"]),
                                       environment=part["environment"])
        for field in _COUNTS:
            totals[field] += counts[field]
        directory = PurePosixPath(selection["resultPath"]).parent
        artifacts.extend({**row, "path": str(directory / row["path"])} for row in part_artifacts)
    _unique(artifacts, lambda row: row["path"], "merged artifacts")
    if plan["profile"] == "full":
        _require_external_rounds(round_entries)
        initial, rechecked = (sum(production_totals[phase].values()) for phase in ("initial", "rechecked"))
        _compare(initial == rechecked > 0, "production limit comparison has no checked inputs or disagrees")
    _fields(judgment, "date reviewer base relatedChanges rationale reused", "aggregate judgment")
    # 走らせ直して採った部分でも、試行の連鎖にある P1 違反の行を要約に残す（設計書 07-03「Recording and citing results」）。
    result = dict(version=1, planSha256=plan_sha, head=plan["head"], parts=[selected[key] for key in order],
                  counts=totals, failed=[], notReached=[], attemptP1Violations=attempt_violations,
                  artifacts=artifacts, judgment=judgment)
    if production_totals:
        result["productionLimit"] = production_totals
    if reuse is not None:
        result["reuse"] = dict(manifestSha256=reuse["sha"], previousPlanSha256=reuse["previousSha"],
                               previousHead=reuse["previous"]["head"], parts=cited_parts, inputs=reused_inputs)
    return result


def _is_p1_violation(row):
    return row["key"]["kind"] == "program" and _terminal_statuses(row) == ("accepted", "rejected")


def _p1_violations(rows):
    """同じ比較対象の終端で Rust が受理し Lean が拒否した program の行の鍵。"""
    return [row["key"] for row in rows if _is_p1_violation(row)]


def _attempts(root, selection, plan_sha, unit, plan, tools):
    """試行の連鎖を照合し、失敗した試行の P1 違反の行を {part, attempt, rows} の並びで返す。

    操作者は原因（--cause）を書けば判定の失敗の後の試行も採れるので、走らせ直しで違反が要約から消えないように
    返す。採った試行の行は _rows が P1 の違反を断る。
    """
    attempts = _unique(selection["attempts"], lambda item: item["sha256"], "attempts")
    previous = None
    violations = []
    for attempt in attempts.values():
        _fields(attempt, "path bytes sha256 outcome cause fix rerunOf record", "attempt")
        _require(attempt["outcome"] in {"passed", "failed", "timedOut", "notReached"}, "invalid attempt outcome")
        _require(attempt["rerunOf"] == previous, "attempt chain differs")
        _relative(attempt["record"].partition("#")[0])
        relative = _artifact(root, {field: attempt[field] for field in ("path", "bytes", "sha256")})
        if attempt["outcome"] != "passed":
            _require(attempt["outcome"] == _failed_attempt(root / relative, plan_sha, unit, plan, tools)
                     and _string(attempt["cause"]), "failed attempt outcome differs")
            rows = _p1_violations(_read(root / relative)["rows"])
            if rows:
                violations.append(dict(part=selection["id"], attempt=attempt["path"], rows=rows))
        previous = attempt["sha256"]
    _require(previous == selection["sha256"], "missing selected attempt")
    adopted = attempts[previous]
    _require(adopted["path"] == selection["resultPath"] and adopted["outcome"] == "passed",
             "adopted attempt did not pass")
    return violations


def _failed_attempt(path, plan_sha, unit, plan, tools):
    """失敗した試行の part.json を読み直し、結果の区分（failed・timedOut・notReached）を返す。

    試行のディレクトリだけを読むので、collect は置き場へ写す前に元の場所で同じ照合を行える。
    """
    report = _read(path)
    _require(report["planSha256"] == plan_sha and all(report[field] == unit[field] for field in _UNIT_FIELDS),
             "failed attempt does not belong to the selected part")
    _part_environment(report, unit, plan, tools)
    status = report["exit"]
    _require(status["code"] != 0, "failed attempt outcome differs")
    blocked = (not report["commandExits"] and (path.parent / "dependencies.json").is_file())
    outcome = "timedOut" if status["timedOut"] else "notReached" if blocked else "failed"
    artifacts = _unique(report["artifacts"], lambda row: _artifact(path.parent, row), "failed attempt artifacts")
    _require(report["counts"] == _counts(report["rows"]), "failed attempt counts differ")
    if unit["stage"] == "surface-all" and "surface-report.json" in artifacts:
        evidence = _read(path.parent / "surface-report.json")
        _require(evidence["commandExits"] == report["commandExits"]
                 and evidence["proofRuns"] == report["proofRuns"]
                 and _surface_rows(unit, evidence, path.parent) == report["rows"],
                 "failed attempt differs from the raw surface report")
    elif blocked:
        _require(all(row["comparison"] == "notReached" for row in report["rows"]),
                 "blocked attempt contains a reached comparison")
    return outcome


def _verify(plan_path, bundle, result_root):
    saved = _read(result_root / "results.json")
    fields = "version planSha256 head parts counts failed notReached attemptP1Violations artifacts judgment"
    for optional in ("productionLimit", "reuse"):
        if optional in saved:
            fields += " " + optional
    _fields(saved, fields, "merged result")
    _version(saved, "merged result")
    published = result_root / "reuse"
    _require(("reuse" in saved) == published.is_dir(), "published reuse manifest and merged result disagree")
    reuse = _load_reuse(published, plan_path) if published.is_dir() else None
    rebuilt = _merge(plan_path, bundle, result_root, saved["parts"], saved["judgment"], reuse)
    _require(saved == rebuilt, "merged result differs on read-back")
    return rebuilt


# 前回の成功した結果の再利用（設計書 07-03「Recording and citing results」）。
# Lean の判定を決める入力の指紋が前回と同じ入力・段だけ、Lean を走らせずに前回の生の証拠を写す。
# 写した証拠も合成のときに今の読者で読み直し、行・件数・P1 の判定は再利用の有無で変えない。

# 版 2: 再利用の一覧の source.worker は計画の担当のラベルでなく機械の名前を表し、表層の入力の鍵の
# tools は OS・CPU を含まない。版 1 の一覧と、担当の割り当て（workers）を持つ前回の計画は読まない。
_REUSE_VERSION = 2
_ADOPTION = "reuse-adoption.json"
_REUSE_SURFACE_TOOLS = ("surfaceCheck", "surfaceCheckAll")
_REUSE_LEAN_TOOLS = ("desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck",
                     "surfaceCheckAll", "intervalDiff")
# 比較の起動の SHA-256 は、formal_plan.py の全体から次の関数と定数を除いて求める。除くのは、
# 再利用の判断と写し、合成と再読の照合、結果の比較、自己検査（名前が _test_ で始まる関数）だけである。
# これらは前回の生の証拠を作らず、合成と再読では今の版で読み直すためである。比較の起動・入力の
# 切り出し・段の実行・判定の読み取りに関わる関数を、ここに加えてはならない（設計書 07-03「Recording and citing results」）。
_REUSE_DRIVER_EXCLUDED = frozenset((
    "_REUSE_VERSION", "_ADOPTION", "_REUSE_SURFACE_TOOLS", "_REUSE_LEAN_TOOLS", "_REUSE_DRIVER_EXCLUDED",
    "_REUSE_TIMEOUT", "_COMPARE_IGNORED",
    "_reuse_sha", "_document_sha", "_reuse_ignored", "_state_files", "_state_text", "_driver_digest",
    "_plan_driver", "_reuse_states", "_repository_fingerprint", "_reusable_stage", "_timed_out",
    "_top_level_segments", "_reuse_definition_digest", "_plan_definition", "_chained_reason",
    "_stage_inputs_refs", "_input_rows", "_surface_components", "_unit_components", "_input_files", "_keyed",
    "_answers", "_lean_tool_hashes", "_reuse_plan_cli", "_load_reuse", "_reused_part_file", "_reanswer",
    "_surface_adopter", "_check_reused_inputs", "_adopt_units", "_cited_unit", "_reuse_groups",
    "_merge", "_selection_key", "_attempts", "_verify", "_merge_cli", "_verify_cli", "_attempt_selections",
    "_collect", "_collect_chains", "_failed_attempt",
    "_root_manifests", "_write_root_manifests",
    "_without_timing", "_raw_content", "_compare_ignored", "_compare_results",
    "_COMPARE_TIMING_FIELDS", "_COMPARE_PATH_FIELDS", "_COMPARE_EMBEDDED_JSON", "_embedded_json",
    "_timing_only", "_compare_side", "_relocated", "_compare_referent", "_compare_summary",
))
# 前回に写した入力を続けて写すのは、写す判断の定義（_REUSE_DRIVER_EXCLUDED の側の関数と定数の
# SHA-256）と _REUSE_VERSION が今と同じときだけである。写す判断の論理を変えたら、前回の判断を使わない。
# 打切り・未収束で終わった部分は、同じ入力でも結果が変わりうるので写さない。
_REUSE_TIMEOUT = ("timeout", "timedout")


def _reuse_sha(value):
    import hashlib

    return hashlib.sha256(_canonical(value).encode()).hexdigest()


def _document_sha(document):
    import hashlib

    # _write と同じ直列化のバイト列のハッシュ。
    data = (json.dumps(document, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def _reuse_ignored(path):
    # Rust のソースと文書は Lean と検査の台本が読まない。Rust の結果は交換の資料の指紋で捉える。
    name = PurePosixPath(path).name
    return path.startswith("docs/") or name.endswith((".rs", ".md")) or name in ("Cargo.toml", "Cargo.lock")


def _state_files(plan, diff):
    """計画の状態の変更されたファイルを、HEAD と差分から作る。差分がなければ None。"""
    import subprocess
    import tempfile

    changed = plan["source"]["changedPaths"]
    if not changed:
        return {}
    if diff is None:
        return None
    _require(digest(diff) == plan["source"]["diffSha256"], "previous source diff SHA-256 differs from the plan")
    with tempfile.TemporaryDirectory(prefix="benitoite-reuse-state-") as temporary:
        root = Path(temporary)
        for relative in changed:
            show = subprocess.run(["git", "show", f"{plan['head']}:{relative}"], cwd=formal_root(), capture_output=True)
            if show.returncode == 0:
                target = root / _relative(relative)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(show.stdout)
        subprocess.run(["git", "apply", "--whitespace=nowarn", str(diff.resolve())], cwd=root, check=True,
                       capture_output=True)
        return {relative: (root / relative).read_bytes() if (root / relative).is_file() else None
                for relative in changed}


def _state_text(plan, relative, changed):
    import subprocess

    if relative in plan["source"]["changedPaths"]:
        _require(changed is not None, f"{relative}: the source diff of the plan is required")
        data = changed[relative]
        _require(data is not None, f"{relative}: deleted in the plan state")
        return data.decode("utf-8")
    return subprocess.check_output(["git", "show", f"{plan['head']}:{relative}"], cwd=formal_root()).decode("utf-8")


def _top_level_segments(text):
    """最上位の節ごとの名前と、装飾子の行から終わりの行までのソース。"""
    import ast

    lines = text.splitlines(keepends=True)
    segments = []
    for node in ast.parse(text).body:
        start = min([node.lineno, *(item.lineno for item in getattr(node, "decorator_list", []))])
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names = [node.name]
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            names = [target.id if isinstance(target, ast.Name) else None for target in targets]
        else:
            names = [None]
        segments.append((names, "".join(lines[start - 1:node.end_lineno])))
    return segments


def _driver_digest(text):
    """formal_plan.py の起動に関わる部分の SHA-256。除く関数と定数は _REUSE_DRIVER_EXCLUDED。"""
    import hashlib

    def excluded(names):
        return all(name is not None and (name in _REUSE_DRIVER_EXCLUDED or name.startswith("_test_"))
                   for name in names)

    kept = [source for names, source in _top_level_segments(text) if not excluded(names)]
    return hashlib.sha256("\n".join(kept).encode()).hexdigest()


def _reuse_definition_digest(text):
    """写す判断の定義の SHA-256。_REUSE_DRIVER_EXCLUDED の関数と定数のソース（装飾子を含む）から求める。"""
    import hashlib

    kept = [source for names, source in _top_level_segments(text)
            if all(name is not None and name in _REUSE_DRIVER_EXCLUDED for name in names)]
    return hashlib.sha256("\n".join(kept).encode()).hexdigest()


def _chained_reason(report, position, definition):
    """前回の部分が写した入力を続けて写せないなら、その理由。自分で走らせた入力は None。"""
    if position not in {row["position"] for row in report.get("reused", [])}:
        return None
    if report.get("reuseDefinitionSha256") != definition or report.get("reuseVersion") != _REUSE_VERSION:
        return "previous input was reused under another reuse definition"
    return None


def _repository_fingerprint(plan, changed):
    """Rust のソースと文書を除く追跡ファイルの指紋。差分の中身が分からない変更は印だけを残す。"""
    import hashlib
    import subprocess

    listing = subprocess.check_output(["git", "ls-tree", "-r", "-z", plan["head"]], cwd=formal_root()).split(b"\0")[:-1]
    rows = {}
    for item in listing:
        meta, _, path = item.decode("utf-8").partition("\t")
        mode, kind, blob = meta.split()
        if kind == "blob" and not _reuse_ignored(path):
            rows[path] = [mode, blob]
    for relative in plan["source"]["changedPaths"]:
        if _reuse_ignored(relative):
            continue
        if changed is None:
            rows[relative] = [None, "changed:" + plan["source"]["diffSha256"]]
        elif changed[relative] is None:
            rows.pop(relative, None)
        else:
            data = changed[relative]
            blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
            rows[relative] = [rows.get(relative, [None])[0], blob]
    for ref in plan["source"]["untracked"]:
        if not _reuse_ignored(ref["path"]):
            rows[ref["path"]] = [None, "sha256:" + ref["sha256"]]
    return _reuse_sha(sorted([path, *row] for path, row in rows.items()))


def _timed_out(part, key=None):
    """部分（key を渡せばその入力）に打切りの子か、打切り・未収束の理由の行があるか。"""
    pair = None if key is None else _input_key(key)

    def mine(row):
        return pair is None or _input_key({field: row["key"][field] for field in ("group", "input")}) == pair

    children = any(child["exit"]["timedOut"] for child in part["commandExits"] if mine(child))
    reasons = any(isinstance(row.get("reason"), str) and any(word in row["reason"].lower() for word in _REUSE_TIMEOUT)
                  for row in part["rows"] if mine(row))
    return children or reasons


def _lean_tool_hashes(previous, previous_units, machine, validated_build):
    """前回の部分の機械の名前の下にある Lean のビルドの部分が記録した実行ファイルの SHA-256。不明なら None。

    段の再利用は複数機の計画だけで行う。単機の計画は前回の機械のビルドを部分の外で区別しないためである。
    """
    if not _distributed(previous):
        return None
    hashes = {}
    for identifier, unit in previous_units.items():
        stage = unit["stage"]
        tool = stage.removeprefix("build-")
        if stage.startswith("build-") and tool in _REUSE_LEAN_TOOLS:
            path = validated_build(machine, identifier)
            if path is None:
                return None
            recorded = [row["sha256"] for row in _read(path)["toolArtifacts"] if row["name"] == tool]
            if len(recorded) != 1:
                return None
            hashes[tool] = recorded[0]
    # 台本の中で起動する道具も含め、七つすべての記録がそろうときだけ鍵に使う。
    return hashes if set(hashes) == set(_REUSE_LEAN_TOOLS) else None


def _reusable_stage(stage):
    """段ごとの再利用の対象。Rust の道具・Cargo・束全体・区間・範囲の段とビルドは毎回走らせる。

    台本の中で Cargo を起動する段（regex-nfa）も、処理系のソースから作る書き出しを読むので毎回走らせる。
    再利用の鍵の指紋は Rust のソースを除くためである（_reuse_ignored）。
    """
    if stage == "budget-whole-inner":
        return True
    gates = _gate_commands()
    if stage not in gates or _is_build_stage(stage) or stage in _NAMED_STAGES:
        return False
    if stage.startswith(("batch-profile-", "range-", "interval")) or "" in _gate_inputs(stage):
        return False
    spec = gates[stage]
    return spec.argv[0] != "cargo" and not (_command_tools(stage, spec)
                                            & {"benitoite", "answer_proof_queries", "cargo"})


def _stage_inputs_refs(plan, stage):
    prefixes = ("whole-budget",) if stage == "budget-whole-inner" else _gate_inputs(stage)
    return sorted((row for row in plan["artifacts"]
                   if any(row["path"] == prefix or row["path"].startswith(prefix + "/") for prefix in prefixes)),
                  key=lambda row: row["path"])


def _input_rows(unit, pair):
    def owned(row):
        return (row["key"] if "comparison" in row else row)

    rows = [row for row in unit["rowKeys"] if (row["group"], row["input"]) == pair]
    expected = [row for row in unit["expected"] if (owned(row)["group"], owned(row)["input"]) == pair]
    return rows, expected


def _surface_components(plan, unit, pair, exchange, tools, driver):
    rows, expected = _input_rows(unit, pair)
    return dict(exchange=exchange, rowKeys=_reuse_sha(rows), expected=_reuse_sha(expected),
                config=_reuse_sha(plan["config"]), tools=tools, driver=driver)


def _unit_components(plan, unit, units, repository):
    deps = sorted(units[name]["stage"] for name in unit["dependsOn"])
    return dict(inputs=_reuse_sha(_stage_inputs_refs(plan, unit["stage"])),
                unit=_reuse_sha({field: unit[field] for field in ("stage", "keys", "rowKeys", "expected")}),
                dependencies=_reuse_sha(deps), config=_reuse_sha(plan["config"]), repository=repository)


def _input_files(part, position):
    prefix = f"input-{position:04d}/"
    return {row["path"]: row for row in part["artifacts"] if row["path"].startswith(prefix)}


def _keyed(rows, pair):
    return [row for row in rows if (row["key"]["group"], row["key"]["input"]) == pair]


def _plan_driver(plan, changed):
    return _driver_digest(_state_text(plan, "scripts/check/formal_plan.py", changed))


def _plan_definition(plan, changed):
    return _reuse_definition_digest(_state_text(plan, "scripts/check/formal_plan.py", changed))


def _reuse_states(reuse):
    """合成と再読で、両方の状態の起動の関数と追跡ファイルの指紋を求める。"""
    if "states" not in reuse:
        diff = reuse["root"] / "previous-source.diff"
        previous = _state_files(reuse["previous"], diff if diff.is_file() else None)
        current = _state_files(reuse["plan"], None)
        reuse["states"] = dict(
            driver=dict(previous=_plan_driver(reuse["previous"], previous),
                        current=_plan_driver(reuse["plan"], current)),
            definition=dict(current=_plan_definition(reuse["plan"], current)),
            repository=dict(previous=_repository_fingerprint(reuse["previous"], previous),
                            current=_repository_fingerprint(reuse["plan"], current)))
    return reuse["states"]


def _answers(runs):
    """前回の照会への応答。回答を出し直して同じバイト列になることを確かめる対象。"""
    answers, seen = [], set()
    for run in runs:
        for round_ in run["rounds"]:
            stored = round_["responses"]
            if stored is not None and stored["path"] not in seen:
                seen.add(stored["path"])
                answers.append(dict(round=round_["round"], queries=round_["queries"], responses=stored))
    return answers


def _reuse_plan_cli(plan_path, bundle, previous_path, results, output, previous_diff):
    """前回の計画と部分結果から、鍵の一致する入力と段を選ぶ。"""
    import shutil

    plan = _read(plan_path)
    units, _ = _plan(plan, bundle)
    _worktree_source(plan)
    previous = _read(previous_path)
    # 担当の割り当て（workers）を持つ前回の計画からは写さない。変更の後の最初の計画は比較の起動の
    # SHA-256 と追跡ファイルの一覧が前回と違い、旧形式を読めても写せる入力・段が無いためである。
    _require(isinstance(previous, dict) and "workers" not in previous,
             "the previous plan has the version 1 worker assignment; reuse needs a version 2 previous plan")
    # メモリの上限を持たない前回の計画からは写さない。上限を入れた版は比較の起動の SHA-256 が前回と違い、
    # 写せる入力・段が無いためである。
    _require(isinstance(previous.get("config"), dict) and "memoryLimits" in previous["config"],
             "the previous plan has no memory limits; reuse needs a previous plan with config.memoryLimits")
    previous_units, previous_tools = _plan(previous, None)
    _require(_distributed(previous) == _distributed(plan), "the previous plan and the current plan differ in kind")
    plan_sha, previous_sha = digest(plan_path), digest(previous_path)
    _require(plan_sha != previous_sha, "the previous plan is the current plan")
    changed = _state_files(previous, previous_diff)
    current_state = _state_files(plan, None)
    current_driver = _plan_driver(plan, current_state)
    current_definition = _plan_definition(plan, current_state)
    running = Path(__file__).read_text(encoding="utf-8")
    _require(current_driver == _driver_digest(running) and current_definition == _reuse_definition_digest(running),
             "running formal_plan.py differs from the plan state")
    try:
        previous_driver = _plan_driver(previous, changed)
    except (CalledProcessError, ValueError) as error:
        previous_driver = f"unknown: {error}"
    repository = dict(previous=_repository_fingerprint(previous, changed),
                      current=_repository_fingerprint(plan, current_state))
    found, builds, failures, chained = {}, {}, {}, {}
    for path in sorted(results.rglob("part.json")):
        if path.relative_to(results).parts[0] in ("failed", "reuse"):
            # 前回の失敗した試行（collect の置き場の failed/）と、前回の合成が写した前々回の引用は候補にしない。
            continue
        document = _read(path)
        adoption = path.parent / _ADOPTION
        if document.get("planSha256") != previous_sha and adoption.is_file() \
                and _read(adoption).get("planSha256") == previous_sha:
            # 前回の実行が写した段。前々回の計画で読み直せないので、続けて写さない。
            chained[document["id"]] = path
            continue
        if document.get("planSha256") != previous_sha:
            continue
        identifier = document["id"]
        if _distributed(previous) and identifier in previous_units \
                and _is_build_stage(previous_units[identifier]["stage"]):
            # 前回のビルドは機械ごとに一つずつある。段の鍵の Lean の実行ファイルは、写す段の前回の機械のものを使う。
            relative = path.relative_to(results).parts
            _require(len(relative) == 4 and relative[0] == "machines" and relative[2] == identifier,
                     f"{path.relative_to(results)}: previous builds must be at "
                     "<previous results>/machines/<machine>/<part ID>/part.json")
            _require((relative[1], identifier) not in builds, f"{identifier}: repeated previous build on {relative[1]}")
            _require(document.get("environment", {}).get("worker") == relative[1],
                     f"{path.relative_to(results)}: previous build ran on another machine than its directory")
            builds[relative[1], identifier] = path
            continue
        _require(path.parent.parent == results and path.parent.name == identifier,
                 f"{path.relative_to(results)}: previous parts must be at <previous results>/<part ID>/part.json")
        _require(identifier not in found, f"{identifier}: repeated previous part")
        found[identifier] = path

    def validated(identifier):
        if identifier in failures:
            return None
        if identifier not in found:
            failures[identifier] = "previous part is missing"
            return None
        path = found[identifier]
        try:
            _part(path, previous_sha, previous_units[identifier], previous, previous_tools)
        except (AssertionError, KeyError, OSError, TypeError, ValueError) as error:
            failures[identifier] = f"previous part failed: {error}"
            return None
        return path

    def validated_build(machine, identifier):
        key = (machine, identifier)
        if key in failures:
            return None
        if key not in builds:
            failures[key] = "previous build is missing"
            return None
        try:
            _part(builds[key], previous_sha, previous_units[identifier], previous, previous_tools)
        except (AssertionError, KeyError, OSError, TypeError, ValueError) as error:
            failures[key] = f"previous build failed: {error}"
            return None
        return builds[key]

    inputs, rerun_inputs = [], []
    surface = [unit for unit in units.values() if unit["stage"] == "surface-all"]
    if surface:
        files = [_file(bundle, f"named-programs-{role}.json") for role in ("corpus", "builtins", "stdlib")]
        documents, indexes = _exchange_inputs(files, plan["config"])
        outside = _scope(documents)
    for unit in surface:
        previous_unit = previous_units.get(unit["id"])
        path = validated(unit["id"]) if previous_unit and previous_unit["stage"] == unit["stage"] else None
        part = _read(path) if path is not None else None
        report = _read(path.parent / "surface-report.json") if path is not None else None
        for position, key in enumerate(unit["keys"]):
            pair = _input_key(key)
            corpus, builtins, stdlib = [index[pair] for index in indexes]
            if corpus["excluded"] or outside(builtins, stdlib):
                continue

            def rerun(reason):
                rerun_inputs.append(dict(unit=unit["id"], position=position, key=key, reason=reason))

            if part is None:
                rerun(failures.get(unit["id"], "previous unit differs"))
                continue
            if previous_unit["keys"][position:position + 1] != [key]:
                rerun("input position differs")
                continue
            prefix = f"input-{position:04d}/"
            scope = _read(path.parent / prefix / "scope.json")
            if scope["rustExcluded"] or scope["outsideNames"] or scope["original"]["reason"] is not None \
                    or scope["batch"]["reason"] is not None:
                rerun("previous input did not complete its comparison")
                continue
            if _timed_out(part, key):
                rerun("previous input ended by a timeout")
                continue
            chain = _chained_reason(report, position, current_definition)
            if chain is not None:
                rerun(chain)
                continue
            saved = _input_files(part, position)
            exchange = {role: _document_sha(document) for role, document in
                        zip(("corpus", "builtins", "stdlib"), _selected_exchange(documents, indexes, pair))}
            recorded = {role: saved.get(f"{prefix}exchange/{role}.json", {}).get("sha256") for role in exchange}
            # 鍵は判定を決める実行ファイルの SHA-256 だけで決め、OS・CPU を入れない。Darwin と Linux の
            # 実行ファイルは形式が違うので、OS をまたいで同じ SHA-256 になることはない。
            tools = {row["name"]: row["sha256"] for row in part["toolArtifacts"] if row["name"] in _REUSE_SURFACE_TOOLS}
            current = _surface_components(plan, unit, pair, exchange, tools, current_driver)
            before = _surface_components(previous, previous_unit, pair, recorded, tools,
                                         previous_driver)
            differing = sorted(field for field in current if current[field] != before[field])
            if differing:
                rerun("key differs: " + ", ".join(differing))
                continue
            inputs.append(dict(unit=unit["id"], position=position, key=key,
                               source=dict(result=path.relative_to(results).as_posix(), partSha256=digest(path),
                                           worker=part["environment"]["worker"]),
                               components=current))

    reusable, rerun_units = {}, []
    for identifier, unit in units.items():
        stage = unit["stage"]
        if stage == "surface-all" or not _reusable_stage(stage):
            continue
        previous_unit = previous_units.get(identifier)
        reason = None
        if identifier in chained:
            reason = "previous part was itself reused"
        elif previous_unit is None or previous_unit["stage"] != stage:
            reason = "previous unit differs"
        elif (path := validated(identifier)) is None:
            reason = failures[identifier]
        else:
            part = _read(path)
            current = _unit_components(plan, unit, units, repository["current"])
            before = _unit_components(previous, previous_unit, previous_units, repository["previous"])
            differing = sorted(field for field in current if current[field] != before[field])
            # 今の割り当ては reuse-plan の時点で決まっていない。写すかは、写す機械で今の実行ファイルの
            # SHA-256 を記録と比べて決める（_adopt_units）。
            lean = _lean_tool_hashes(previous, previous_units, part["environment"]["worker"], validated_build)
            # 前回の部分が依存として読んだビルドは、選んだビルドの部分と SHA-256 が一致しなければならない。
            record = path.parent / "dependencies.json"
            cited_builds = {row["id"]: row["artifact"] for row in (_read(record) if record.is_file() else [])
                            if row["id"] in previous_units and _is_build_stage(previous_units[row["id"]]["stage"])}
            mismatched = sorted(
                build for build, artifact in cited_builds.items()
                if artifact is None or (found_build := validated_build(part["environment"]["worker"], build)) is None
                or digest(found_build) != artifact["sha256"])
            if _timed_out(part):
                reason = "previous part ended by a timeout"
            elif differing:
                reason = "key differs: " + ", ".join(differing)
            elif mismatched:
                reason = "previous builds differ from the dependency record: " + ", ".join(mismatched)
            elif lean is None:
                reason = "the previous machine lacks recorded builds of all seven Lean executables"
            else:
                # 台本の中で起動する Lean の道具も、同じ機械のビルドの記録で一律に鍵へ入れる。
                tools = dict(lean, **{row["name"]: row["sha256"] for row in part["toolArtifacts"]})
                reusable[identifier] = dict(
                    unit=identifier, source=dict(result=path.relative_to(results).as_posix(),
                                                 partSha256=digest(path), worker=part["environment"]["worker"]),
                    components=dict(current, tools=tools))
        if reason is not None:
            rerun_units.append(dict(unit=identifier, reason=reason))
    # 再実行する段の入力は新しい結果であり、再実行する段が読む段も同じ計画で走らせる。
    # 依存でつながる写す段は、前回に同じ機械の名前（source.worker）で走った組に限る。
    while True:
        dropped = set()
        for identifier, unit in units.items():
            local = [dep for dep in unit["dependsOn"] if not _is_build_stage(units[dep]["stage"])]
            if identifier in reusable and any(dep not in reusable for dep in local):
                dropped.add(identifier)
            if identifier not in reusable and not _is_build_stage(unit["stage"]):
                dropped.update(dep for dep in local if dep in reusable)
            if identifier in reusable and any(units[dep]["stage"] != "surface-all" and
                                              reusable.get(dep, {}).get("source", {}).get("worker") !=
                                              reusable[identifier]["source"]["worker"] for dep in local):
                dropped.add(identifier)
        dropped &= reusable.keys()
        if not dropped:
            break
        for identifier in sorted(dropped):
            del reusable[identifier]
            rerun_units.append(dict(unit=identifier, reason="a dependency or dependent is rerun"))
    directory = _fresh_output(output)
    shutil.copyfile(previous_path, directory / "previous-plan.json")
    if previous_diff is not None and previous["source"]["changedPaths"]:
        shutil.copyfile(previous_diff, directory / "previous-source.diff")
    for result in sorted({entry["source"]["result"] for entry in inputs}):
        target = directory / "previous" / result
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(results / result, target)
        # 写しの連鎖を合成で確かめるため、前回の表層の報告も置く。
        shutil.copyfile((results / result).parent / "surface-report.json", target.parent / "surface-report.json")
    document = dict(version=_REUSE_VERSION, planSha256=plan_sha, head=plan["head"],
                    previous=dict(planSha256=previous_sha, head=previous["head"], source=previous["source"]),
                    repository=repository, inputs=inputs, units=list(reusable.values()),
                    rerun=dict(inputs=rerun_inputs, units=rerun_units))
    _write(directory / "reuse.json", document)
    reuse = _load_reuse(directory, plan_path)
    states = _reuse_states(reuse)
    _require(states["repository"] == repository and states["driver"]["current"] == current_driver
             and states["definition"]["current"] == current_definition,
             "reuse state fingerprints differ on read-back")
    print(f"reuse: {len(inputs)} surface inputs and {len(reusable)} parts; "
          f"rerun {len(rerun_inputs)} surface inputs and {len(rerun_units)} parts")


def _load_reuse(directory, plan_path, sources=None):
    document = _read(directory / "reuse.json")
    _fields(document, "version planSha256 head previous repository inputs units rerun", "reuse manifest")
    _require(document["version"] == _REUSE_VERSION, "reuse manifest: unsupported version")
    _require(document["planSha256"] == digest(plan_path), "reuse manifest belongs to another plan")
    previous_path = directory / "previous-plan.json"
    _require(digest(previous_path) == document["previous"]["planSha256"], "previous plan SHA-256 differs")
    previous = _read(previous_path)
    _require(previous["head"] == document["previous"]["head"] and previous["source"] == document["previous"]["source"],
             "previous plan state differs from the reuse manifest")
    units, tools = _plan(previous, None)
    inputs = _unique(document["inputs"], lambda row: (row["unit"], row["position"]), "reused inputs")
    for row in inputs.values():
        _fields(row, "unit position key source components", "reused input")
        _fields(row["source"], "result partSha256 worker", "reused input source")
        _fields(row["components"], "exchange rowKeys expected config tools driver", "reused input key")
        _relative(row["source"]["result"])
    reused = _unique(document["units"], lambda row: row["unit"], "reused parts")
    for row in reused.values():
        _fields(row, "unit source components", "reused part")
        _fields(row["source"], "result partSha256 worker", "reused part source")
        _fields(row["components"], "inputs unit dependencies config repository tools", "reused part key")
        _relative(row["source"]["result"])
    return dict(root=directory, document=document, sha=digest(directory / "reuse.json"), previous=previous,
                previousSha=document["previous"]["planSha256"], units=units, tools=tools, inputs=inputs,
                reused=reused, plan=_read(plan_path), planPath=plan_path,
                sources=directory / "sources" if sources is None else sources)


def _reused_part_file(reuse, entry):
    path = reuse["root"] / "previous" / _relative(entry["source"]["result"])
    _require(path.is_file() and digest(path) == entry["source"]["partSha256"],
             f"{entry['unit']}: cited previous part differs from the reuse manifest")
    part = _read(path)
    unit = reuse["units"][entry["unit"]]
    _require(part["planSha256"] == reuse["previousSha"]
             and all(part[field] == unit[field] for field in _UNIT_FIELDS)
             and part["exit"] == dict(code=0, signal=None, timedOut=False),
             f"{entry['unit']}: cited previous part is not a passed part of the previous plan")
    return part


def _reanswer(directory, position, key, files, runs, solver, timeout):
    """前回の照会に今の応答器で回答し直し、保存された応答とバイト列で比べる。"""
    target = directory / "reuse" / f"input-{position:04d}"
    target.mkdir(parents=True)
    children, records = [], []
    for number, answer in enumerate(_answers(runs)):
        response = target / f"response-{number:04d}.json"
        status = _execute(target, key, [solver, *files, directory / answer["queries"]["path"], response], timeout,
                          children, phase="answer", round_=answer["round"])
        produced = _reference(directory, response) if response.is_file() else None
        records.append(dict(answer, response=produced, exit=status,
                            log=_relocate(children[-1]["artifact"], target.relative_to(directory))))
        stored = answer["responses"]
        if status != dict(code=0, signal=None, timedOut=False) or produced is None or (
                produced["bytes"], produced["sha256"]) != (stored["bytes"], stored["sha256"]):
            # メモリの上限で止めた応答器は、その理由を添える（_ExitStatus）。
            stop = getattr(status, "memory_stop", None)
            return records, (f"re-answered proof response differs: {stored['path']}"
                             + ("" if stop is None else f" ({stop})"))
    return records, None


def _surface_adopter(directory, unit, reuse, actual, solver, timeout, adopted, fallbacks):
    """表層の部分で、鍵の一致した入力の前回の証拠を写す。満たさなければ None を返して走らせる。"""
    import shutil

    entries = {row["position"]: row for row in reuse["inputs"].values() if row["unit"] == unit["id"]}
    sources = reuse["sources"]

    def adopt(position, key, input_dir, selected):
        entry = entries.get(position)
        if entry is None:
            return None
        components = entry["components"]
        # 今の機械の実行ファイルの SHA-256 だけを鍵と比べる。OS・CPU は鍵に入れない。
        tools = {name: actual[name] for name in _REUSE_SURFACE_TOOLS}
        exchange = {role: _document_sha(document) for role, document in
                    zip(("corpus", "builtins", "stdlib"), selected)}
        reason = None
        if entry["key"] != key:
            reason = "reuse manifest key differs"
        elif exchange != components["exchange"]:
            reason = "exchange input differs"
        elif tools != components["tools"]:
            reason = "Lean executable differs"
        else:
            try:
                part = _reused_part_file(reuse, entry)
                _require(not _timed_out(part, key), "cited input ended by a timeout")
                saved = _input_files(part, position)
                source = sources / _relative(entry["source"]["result"]).parent
                for ref in saved.values():
                    _artifact(source, ref)
                present = {path.relative_to(source).as_posix() for path in (source / input_dir.name).rglob("*")
                           if path.is_file()}
                _require(present == saved.keys(), "cited input directory has unrecorded files")
                # 前回の証拠を書き換えないよう、リンクでなく複写する。
                shutil.copytree(source / input_dir.name, input_dir)
                for ref in saved.values():
                    _artifact(directory, ref)
                files = [input_dir / "exchange" / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
                runs = [run for run in part["proofRuns"] if run["key"] == key]
                records, reason = _reanswer(directory, position, key, files, runs, solver, timeout)
            except (KeyError, OSError, TypeError, ValueError) as error:
                records, reason = [], f"cited input is unusable: {error}"
            if reason is None:
                outcome = _read(input_dir / "scope.json")
                adopted.append(dict(position=position, key=key, source=entry["source"], components=components,
                                    reanswers=records))
                return (outcome, [child for child in part["commandExits"] if child["key"] == key], runs)
            if input_dir.exists():
                shutil.rmtree(input_dir)
        fallbacks.append(dict(position=position, key=key, reason=reason))
        print(f"{unit['id']} input {position}: rerun ({reason})", flush=True)
        return None

    return adopt


def _check_reused_inputs(path, unit, part, surface, reuse, plan, *, states=True):
    """表層の部分の写した入力を、前回の部分・鍵・応答の出し直しと照合する。"""
    records = surface.get("reused", [])
    if "reuseSha256" not in surface:
        _require(not records, "reused inputs without a reuse manifest")
        return []
    _require(reuse is not None and surface["reuseSha256"] == reuse["sha"], f"{unit['id']}: reuse manifest differs")
    directory = path.parent
    inventory = {row["path"]: row for row in part["artifacts"]}
    current_tools = {row["name"]: row["sha256"] for row in part["toolArtifacts"]}
    # 別機の部分の実行では、記録した起動の関数の指紋だけを照合し、両状態の再計算は合成で行う。
    drivers = _reuse_states(reuse)["driver"] if states else None
    if states:
        definition = _reuse_states(reuse)["definition"]["current"]
        _require(surface.get("reuseDefinitionSha256") == definition and surface.get("reuseVersion") == _REUSE_VERSION,
                 f"{unit['id']}: surface part was run under another reuse definition")
    reused = []
    for record in _unique(records, lambda row: row["position"], "reused input records").values():
        _fields(record, "position key source components reanswers", "reused input record")
        position, key = record["position"], record["key"]
        pair = _input_key(key)
        _require(unit["keys"][position:position + 1] == [key], f"{unit['id']}: reused input position differs")
        entry = reuse["inputs"].get((unit["id"], position))
        _require(entry is not None and entry["key"] == key and entry["source"] == record["source"]
                 and entry["components"] == record["components"], f"{pair}: reuse record differs from the manifest")
        previous = _reused_part_file(reuse, entry)
        _require(not _timed_out(previous, key), f"{pair}: reused input ended by a timeout")
        if states:
            cited_report = reuse["root"] / "previous" / _relative(entry["source"]["result"]).parent / "surface-report.json"
            recorded = {row["path"]: row for row in previous["artifacts"]}.get("surface-report.json")
            _require(recorded is not None and _reference(cited_report.parent, cited_report) == recorded,
                     f"{pair}: cited surface report differs from the cited part")
            chain = _chained_reason(_read(cited_report), position, definition)
            _require(chain is None, f"{pair}: {chain}")
        previous_unit = reuse["units"][unit["id"]]
        files = _input_files(part, position)
        _require(files and files == _input_files(previous, position),
                 f"{pair}: reused input files differ from the cited part")
        for field in ("commandExits", "proofRuns"):
            _require([row for row in part[field] if row["key"] == key] ==
                     [row for row in previous[field] if row["key"] == key], f"{pair}: reused {field} differ")
        _require(_keyed(part["rows"], pair) == _keyed(previous["rows"], pair), f"{pair}: reused rows differ")
        tools = {name: current_tools.get(name) for name in _REUSE_SURFACE_TOOLS}
        before = {row["name"]: row["sha256"] for row in previous["toolArtifacts"] if row["name"] in _REUSE_SURFACE_TOOLS}
        prefix = f"input-{position:04d}/exchange/"
        exchange = {role: files[f"{prefix}{role}.json"]["sha256"] for role in ("corpus", "builtins", "stdlib")}
        driver = record["components"]["driver"]
        expected = _surface_components(plan, unit, pair, exchange, tools,
                                       driver if drivers is None else drivers["current"])
        cited = _surface_components(reuse["previous"], previous_unit, pair, exchange, before,
                                    driver if drivers is None else drivers["previous"])
        _require(expected == record["components"] and cited == record["components"],
                 f"{pair}: reuse key differs: " + ", ".join(sorted(
                     field for field in expected if not (expected[field] == cited[field] == record["components"][field]))))
        answers = _answers([run for run in previous["proofRuns"] if run["key"] == key])
        _require(len(record["reanswers"]) == len(answers), f"{pair}: re-answered responses are missing")
        for answer, row in zip(answers, record["reanswers"]):
            _fields(row, "round queries responses response exit log", "re-answer")
            stored, produced = answer["responses"], row["response"]
            _require({field: row[field] for field in ("round", "queries", "responses")} == answer
                     and row["exit"] == dict(code=0, signal=None, timedOut=False) and produced is not None
                     and inventory.get(produced["path"]) == produced and inventory.get(row["log"]["path"]) == row["log"]
                     and (produced["bytes"], produced["sha256"]) == (stored["bytes"], stored["sha256"]),
                     f"{pair}: re-answered response differs")
        reused.append(dict(unit=unit["id"], key=key))
    for row in surface.get("reuseFallbacks", []):
        _fields(row, "position key reason", "reuse fallback")
        _require(row["position"] not in {record["position"] for record in records}, "reused and rerun input")
    return reused


def _adopt_units(group, reuse, plan, output, environment):
    """段の再利用は依存でつながる組ごとに行う。一つでも満たさなければ組全体を走らせる。"""
    import shutil

    checked = []
    for identifier in group:
        entry = reuse["reused"][identifier]
        source = reuse["sources"] / _relative(entry["source"]["result"]).parent
        part_path = source / "part.json"
        try:
            _require(part_path.is_file() and digest(part_path) == entry["source"]["partSha256"],
                     "cited part differs from the reuse manifest")
            part = _read(part_path)
            _require(not _timed_out(part), "cited part ended by a timeout")
            for ref in part["artifacts"]:
                _artifact(source, ref)
            present = {path.relative_to(source).as_posix() for path in source.rglob("*") if path.is_file()}
            _require(present == {ref["path"] for ref in part["artifacts"]} | {"part.json"},
                     "cited part directory has unrecorded files")
            # 写すかは今の機械の実行ファイルの SHA-256 で決め、前回の機械の OS・CPU とは比べない。
            tools = {name: digest(_tool_file(name)) for name in entry["components"]["tools"]}
            _require(tools == entry["components"]["tools"], "tool executables differ: " + ", ".join(
                sorted(name for name in tools if tools[name] != entry["components"]["tools"][name])))
        except (KeyError, OSError, TypeError, ValueError) as error:
            return f"{identifier}: {error}"
        checked.append((identifier, source, tools))
    for identifier, source, tools in checked:
        target = output / identifier
        _require(not target.exists(), f"{identifier}: worker part output already exists")
        shutil.copytree(source, target)
        entry = reuse["reused"][identifier]
        _write(target / _ADOPTION, dict(version=_REUSE_VERSION, unit=identifier, planSha256=reuse["document"]["planSha256"],
                                        reuseSha256=reuse["sha"], source=entry["source"],
                                        components=entry["components"], environment=environment, tools=tools,
                                        reuseDefinitionSha256=_reuse_definition_digest(
                                            Path(__file__).read_text(encoding="utf-8"))))
    return None


def _cited_unit(path, unit, units, plan, tools, reuse, selected):
    """前回の部分を写した段を、前回の計画で読み直し、鍵・道具・依存を照合する。"""
    identifier = unit["id"]
    entry = reuse["reused"].get(identifier)
    _require(entry is not None, f"{identifier}: part of the previous plan is not in the reuse manifest")
    _require(digest(path) == entry["source"]["partSha256"], f"{identifier}: cited part differs from the reuse manifest")
    previous_unit = reuse["units"][identifier]
    counts, part_artifacts, production = _part(path, reuse["previousSha"], previous_unit, reuse["previous"],
                                               reuse["tools"], adopted=True)
    part = _read(path)
    _require(not _timed_out(part), f"{identifier}: cited part ended by a timeout")
    adoption_path = path.parent / _ADOPTION
    adoption = _read(adoption_path)
    _fields(adoption, "version unit planSha256 reuseSha256 source components environment tools reuseDefinitionSha256",
            "reuse adoption")
    _require(adoption["reuseDefinitionSha256"] == _reuse_states(reuse)["definition"]["current"],
             f"{identifier}: stage was adopted under another reuse definition")
    _require(adoption["version"] == _REUSE_VERSION and adoption["unit"] == identifier
             and adoption["planSha256"] == digest(reuse["planPath"]) and adoption["reuseSha256"] == reuse["sha"]
             and adoption["source"] == entry["source"] and adoption["components"] == entry["components"],
             f"{identifier}: reuse adoption differs from the manifest")
    repository = _reuse_states(reuse)["repository"]
    current = _unit_components(plan, unit, units, repository["current"])
    before = _unit_components(reuse["previous"], previous_unit, reuse["units"], repository["previous"])
    recorded = dict(entry["components"])
    recorded_tools = recorded.pop("tools")
    _require(current == before == recorded, f"{identifier}: reuse key differs: " + ", ".join(
        sorted(field for field in current if not (current[field] == before[field] == recorded[field]))))
    _require(recorded_tools == adoption["tools"] and all(
        recorded_tools.get(row["name"]) == row["sha256"] for row in part["toolArtifacts"]),
             f"{identifier}: adopted tool executables differ")
    _part_environment(dict(environment=adoption["environment"]), unit, plan, tools)
    cited_ids = _dependency_ids(previous_unit, reuse["units"], reuse["previous"])
    if cited_ids:
        dependencies = _read(path.parent / "dependencies.json")
        _require([row["id"] for row in dependencies] == cited_ids
                 and all(row["failure"] is None for row in dependencies), f"{identifier}: cited dependencies differ")
        for row in dependencies:
            if not _is_build_stage(reuse["units"][row["id"]]["stage"]):
                _require(row["id"] in reuse["reused"] and selected[row["id"]]["sha256"] == row["artifact"]["sha256"],
                         f"{identifier}: cited dependency was not reused with it")
    return (counts, [*part_artifacts, _reference(path.parent, adoption_path)], production, adoption["environment"],
            adoption["tools"])


# 比べない生の資料: 実行時間・絶対パス・依存の照合値を含む記録と、再利用の記録。
_COMPARE_IGNORED = ("surface-report.json", "dependencies.json", _ADOPTION, "stage-failure.json")


def _compare_ignored(path):
    name = PurePosixPath(path).name
    return name.endswith(".log") or path.startswith("reuse/") or name in _COMPARE_IGNORED


# 比べない実行の記録の欄。経過時間（名前が Nanos で終わる欄と、下の秒の欄）と補助の最大常駐量は回ごとに
# 変わり、判定に関わらない。名前を列挙するのは、設定の timeoutSeconds のような判定の条件を除かないためである。
# 部分の記録（part.json）は生の資料の一覧に入らないので、その environment（memoryLimitBytes・peakRssBytes・
# 機械の名前など）はどの経路でも比べない。上限の値は計画の設定（memoryLimits）にあり、planSha256 の比較で
# 同じになる。peakRssBytes を下に挙げるのは、生の資料に同じ名前の欄が現れた場合に除くためである。
# seconds は区間の段と範囲の拒否の記録の経過時間（formal_interval.py の照合も同じ欄を除く）。
_COMPARE_TIMING_FIELDS = frozenset(("seconds", "outerSeconds", "elapsed_seconds", "maxRssBytesAuxiliary",
                                    "peakRssBytes"))
# 部分の保存資料を照合するとき、置き場の違いを同一視できる欄だけを挙げる。既存の保存資料で、
# 証明の記録の commandExits の argv（絶対パス）と、区間の manifest.json の directories（作業木からの相対パス）
# だけだった。command は起動の記録の同じ形の欄である。資料の参照の path もパスとして扱う。照会・応答・証明書・
# corpus の文字列（Term.string の value など）は、これらの欄の外にあるので書き換えない。
_COMPARE_PATH_FIELDS = frozenset(("argv", "command", "directories"))
# 子の起動の標準出力を文字列のまま記録した欄。中身は Lean の報告の JSON（一つか、一行ずつ）であり、言語の
# 文字列や照会を含みうるので、経過時間の欄を除くだけにする（置き場のパスも、参照の SHA-256 も比べる）。
_COMPARE_EMBEDDED_JSON = frozenset(("stdout",))


def _timing_only(value):
    """経過時間と最大常駐量の欄だけを除いた形。標準出力に埋まった JSON に使う。"""
    if isinstance(value, dict):
        return {key: _timing_only(item) for key, item in value.items()
                if not key.endswith("Nanos") and key not in _COMPARE_TIMING_FIELDS}
    if isinstance(value, list):
        return [_timing_only(item) for item in value]
    return value


def _embedded_json(text):
    try:
        return ["<json>", _timing_only(json.loads(text))]
    except ValueError:
        pass
    lines = []
    for line in text.splitlines():
        try:
            lines.append(_timing_only(json.loads(line)))
        except ValueError:
            lines.append(line)
    return ["<lines>", lines]


def _compare_side(parts):
    """比べる一方の合成の、部分の実際の結果の置き場と、比べる資料の索引。

    置き場は、部分の実行の記録（part.json）から辿る。一つは起動（command）の --output の親であり、--output の
    最後の要素が部分の ID のときだけ使う。もう一つは、子の起動の記録（commandExits の argv）の絶対パスのうち、
    その部分の ID の要素の前である。前の回から写した入力の子の起動は、前の回の置き場で走った記録をそのまま
    持ち、その記録を引く資料（named-final の証明の記録など）も前の回の置き場を指すためである。合成は部分ごとに
    前の回の部分を写すので、置き場は部分ごと（機械・回ごと）に違う。子の起動の記録の置き場は確かめずに使う。
    写した入力の記録が前の回の正しい置き場を指すことは、写しの検証（_check_reused_inputs・_cited_unit）が
    受け持つ。索引は、部分の全ての資料を大きさと SHA-256 から引き、比べない資料（_compare_ignored）かどうかの
    印を持つ。
    """
    roots, referents = defaultdict(set), defaultdict(list)
    for key, part in parts.items():
        # 複数機の計画のビルドの鍵は（機械の名前, 部分の ID）である。置き場は部分の ID で引く。
        identifier = key if isinstance(key, str) else key[1]
        command = part.get("command")
        if isinstance(command, list) and "--output" in command[:-1]:
            output = command[command.index("--output") + 1]
            if isinstance(output, str) and PurePosixPath(output).name == identifier:
                roots[identifier].add(str(PurePosixPath(output).parent))
        for exit_ in part.get("commandExits") or ():
            for argument in (exit_.get("argv") or ()) if isinstance(exit_, dict) else ():
                components = argument.split("/") if isinstance(argument, str) else []
                if isinstance(argument, str) and argument.startswith("/") and identifier in components[1:]:
                    roots[identifier].add("/".join(components[:components.index(identifier, 1)]))
        for row in part["artifacts"]:
            referents[(row["bytes"], row["sha256"])].append((identifier, row["path"], _compare_ignored(row["path"])))
    return dict(roots=roots, referents=referents, excluded=0)


def _relocated(text, roots):
    """パスの欄の文字列で、部分の ID の前が、その部分の実際の置き場なら `<results>` に替える。

    置き場は、絶対パスか、その末尾の要素からなる相対パス（作業木からの相対など）で照合する。部分の ID から
    後ろは残すので、別の部分・別の資料を指す違いは見落とさない。置き場が実際の置き場でない文字列は、
    そのまま比べる。
    """
    components = text.split("/")
    for position, component in enumerate(components):
        if position == 0 or component not in roots:
            continue
        prefix = "/".join(components[:position])
        if any(prefix == root or root.endswith("/" + prefix) for root in roots[component]):
            return "/".join(["<results>", *components[position:]])
        return text
    return text


def _compare_referent(reference, side, part):
    """資料の参照の参照先。大きさと SHA-256 を比べずに済むときだけ、比べる参照先を返す。

    参照先は、部分の資料のうち大きさと SHA-256 が記録と同じで、パスの末尾が参照の path と一致するものである。
    参照先を部分の資料として別に比べるなら、参照の側では参照先の部分とパスだけを比べる。参照先が比べない資料
    （.log など）なら、参照先を比べないことを `excluded` として残し、数える。比べない資料かどうかは見つけた
    参照先で決め、参照の path の名前だけでは決めない（部分の資料にない `x.log` や `reuse/…` を指す参照の
    違いを隠さないため）。参照先が見つからない参照は None を返し、大きさと SHA-256 をそのまま比べる。
    """
    path, key = reference["path"], (reference["bytes"], reference["sha256"])
    if not isinstance(path, str) or not all(isinstance(item, (int, str)) for item in key):
        return None
    relocated = _relocated(path, side["roots"])
    owner, wanted = None, path
    if relocated.startswith("<results>/"):
        owner, _, wanted = relocated[len("<results>/"):].partition("/")
    # 比べる参照先を、比べない参照先より先に選ぶ。同じ種類の中では、参照を持つ部分の資料を先に選ぶ。
    matches = sorted((ignored, 0 if identifier == part else 1, identifier, artifact)
                     for identifier, artifact, ignored in side["referents"].get(key, ())
                     if (owner is None or identifier == owner) and (artifact == wanted
                                                                     or artifact.endswith("/" + wanted)))
    if not matches:
        return None
    if matches[0][0]:
        side["excluded"] += 1
        return ["excluded", matches[0][2], matches[0][3]]
    return ["compared", matches[0][2], matches[0][3]]


def _without_timing(value, side, part, path_field=False):
    """生の JSON の比べる形。経過時間と最大常駐量の欄を除き、置き場のパスの欄だけを置き場から外す。

    資料の参照（`path`・`bytes`・`sha256` を持つ行）は、参照先を別に比べる場合だけ、大きさと SHA-256 を
    参照先の部分とパスに替える（_compare_referent）。パスの欄（_COMPARE_PATH_FIELDS と参照の path）の文字列は、
    部分の実際の置き場だけを `<results>` に替える（_relocated）。それ以外の文字列は書き換えない。
    """
    if isinstance(value, dict):
        reference = {"path", "bytes", "sha256"} <= value.keys()
        referent = _compare_referent(value, side, part) if reference else None
        kept = {}
        for key, item in value.items():
            if key.endswith("Nanos") or key in _COMPARE_TIMING_FIELDS:
                continue
            if referent is not None and key in ("bytes", "sha256"):
                continue
            if key in _COMPARE_EMBEDDED_JSON and isinstance(item, str):
                kept[key] = _embedded_json(item)
                continue
            field = path_field or key in _COMPARE_PATH_FIELDS or (reference and key == "path")
            kept[key] = _without_timing(item, side, part, field)
        if referent is not None:
            kept["<referent>"] = referent
        return kept
    if isinstance(value, list):
        return [_without_timing(item, side, part, path_field) for item in value]
    if path_field and isinstance(value, str):
        return _relocated(value, side["roots"])
    return value


def _raw_content(path, side, part):
    if path.suffix == ".json":
        try:
            return _canonical(_without_timing(_read(path), side, part))
        except ValueError:
            pass
    return digest(path)


def _compare_results(left, right):
    """二つの合成結果を部分・行・生の資料ごとに比べる。再利用と全部のやり直しの照合に使う。"""
    first, second = (_read(root / "results.json") for root in (left, right))
    report = dict(version=1, parts=0, rows=0, files=0, timingOnly=0, differences=[], raw=[],
                  buildsOnly=dict(left=[], right=[]),
                  # 試行の連鎖にある P1 違反の行は、両側で同じでも必ず示す。欄の無い前の合成は null とする。
                  attemptP1Violations=dict(left=first.get("attemptP1Violations"),
                                           right=second.get("attemptP1Violations")))

    def differ(kind, where, values):
        report["differences"].append(dict(kind=kind, where=where, left=values[0], right=values[1]))

    def keyed(result):
        # 複数機の計画のビルドは機械ごとにあり、割り当てを変えると片側にしか無いビルドが出る。ビルドは
        # 機械の名前と ID の組で比べ、片側だけのものは差に数えず buildsOnly に記す。
        rows = {}
        for row in result["parts"]:
            build = "machine" in row and _is_build_stage(row["id"].rpartition("-")[0])
            rows[(row["machine"], row["id"]) if build else row["id"]] = row
        return rows

    for field in ("planSha256", "head", "counts", "productionLimit", "attemptP1Violations"):
        if first.get(field) != second.get(field):
            differ("result", field, (first.get(field), second.get(field)))
    # 別の部分の置き場を指すパスと参照があるので、先に両方の全部の部分を読む。鍵は keyed と同じく、
    # ビルドを機械の名前と ID の組、ほかを部分の ID とする。
    selections = [keyed(first), keyed(second)]
    sides = [{key: _read(root / row["resultPath"]) for key, row in rows.items()}
             for root, rows in zip((left, right), selections)]
    contexts = [_compare_side(parts) for parts in sides]
    others = dict(selections[1])
    for key, selection in selections[0].items():
        # 報告の場所の名前。ビルドは <機械の名前>/<部分の ID> とする。
        identifier = selection["id"] if isinstance(key, str) else "/".join(key)
        other = others.pop(key, None)
        if other is None:
            if isinstance(key, tuple):
                report["buildsOnly"]["left"].append(identifier)
            else:
                differ("part", identifier, ("present", None))
            continue
        parts = [side[key] for side in sides]
        report["parts"] += 1
        if parts[0]["counts"] != parts[1]["counts"]:
            differ("counts", identifier, [part["counts"] for part in parts])
        rows = [{_canonical(row["key"]): row for row in part["rows"]} for part in parts]
        for key in sorted(rows[0].keys() | rows[1].keys()):
            report["rows"] += 1
            if rows[0].get(key) != rows[1].get(key):
                differ("row", f"{identifier} {key}", [side.get(key) for side in rows])
        files = [{row["path"]: [row["bytes"], row["sha256"]] for row in part["artifacts"]
                  if not _compare_ignored(row["path"])} for part in parts]
        directories = [root / PurePosixPath(row["resultPath"]).parent for root, row in ((left, selection), (right, other))]
        for path in sorted(files[0].keys() | files[1].keys()):
            report["files"] += 1
            if files[0].get(path) == files[1].get(path):
                continue
            if path in files[0] and path in files[1] and _raw_content(
                    directories[0] / path, contexts[0], selection["id"]) == _raw_content(
                    directories[1] / path, contexts[1], selection["id"]):
                report["timingOnly"] += 1
                continue
            report["raw"].append(dict(part=identifier, path=path, left=files[0].get(path), right=files[1].get(path)))
    for key in others:
        if isinstance(key, tuple):
            report["buildsOnly"]["right"].append("/".join(key))
        else:
            differ("part", key, (None, "present"))
    # 数えるのは、左の合成の、大きさか SHA-256 が右と違う JSON の資料の中の参照だけである（_raw_content を
    # 呼ぶ資料に限る）。両方の合成の全ての参照の数ではない。
    report["excludedReferences"] = contexts[0]["excluded"]
    return report


def _compare_summary(report, strict_raw):
    """compare-results の報告を表示し、終了状態を返す。比較の側の関数なので、比較の起動の SHA-256 に入れない。"""
    print(f"compared {report['parts']} parts, {report['rows']} rows and {report['files']} raw files: "
          f"{len(report['differences'])} differences, {len(report['raw'])} raw differences, "
          f"{report['timingOnly']} files differing only in timing or references, "
          f"{report['excludedReferences']} references to excluded artifacts "
          f"in the left side's differing JSON files; builds only on one side: "
          f"{len(report['buildsOnly']['left'])} left, {len(report['buildsOnly']['right'])} right")
    violations = report["attemptP1Violations"]
    print("P1 violations in failed attempts: " + ", ".join(
        f"{side} {'not recorded' if rows is None else sum(len(row['rows']) for row in rows)}"
        for side, rows in violations.items()))
    for side, rows in violations.items():
        for row in rows or []:
            print(f"  {side} attempt {row['part']} {row['attempt']}: {len(row['rows'])} rows", file=sys.stderr)
    for row in report["differences"][:20]:
        print(f"  {row['kind']} {row['where']}", file=sys.stderr)
    for row in report["raw"][:20]:
        print(f"  raw {row['part']} {row['path']}", file=sys.stderr)
    return int(bool(report["differences"] or (strict_raw and report["raw"])))


def _test_stage_catalog():
    expected = """
        lean-build build-desugarDiff build-builtinCheck build-coverageDiff
        proof-rust-build proof-rust-clippy proof-rust-test formal-check-test coverage-export coverage-total coverage-view-total
        build-coverageProgramDiff build-surfaceCheck build-surfaceCheckAll standard-capture
        standard-check-1 standard-check-2 standard-check-3 standard-check-4 standard-check-5 standard-check-6
        standard-check-7 standard-check-8 standard-list-contrast-3 standard-refinement-contrast-4
        standard-bundle-retry resource-trace-export resource-http-export resource-compare regex-nfa build-intervalDiff
        standard-preparation resource-preparation width-independent named-independent
        certificate-scan proof-recheck record-projection certificate-scan-axioms record-projection-axioms
        refinement-axioms check-axioms extensible-independent try-independent batch2-independent
        batch3-independent batch4-independent range-independent desugar-export desugar-export-programs p1-scope
        result-annotations named-accessor-range at-entry at-runtime entry-acceptance refinement-plain
        interval-export-identity interval-export-manifest interval-export-range interval-export-vm
        build-cli range-sources range-budget range-known-differences budget-source budget-rust-export
        interval-collect interval batch-profile-b3 batch-profile-blocks batch-profile-g2 batch-profile-g3
        batch-profile-k3 batch-profile-k4 batch-profile-m1 batch-profile-t3 batch5
        program-desugar program-builtins program-coverage
        named-input-named-types named-input-named-declarations named-input-named-calls
        named-input-named-static-calls named-input-named-positional-holes named-input-named-annotation-only
        named-input-independent-program named-input-extensible-package named-input-generated-record-property
        named-input-checked-index-replay named-final interval-manifest
    """.split()
    commands = _unique(list(_stage_commands()), lambda command: command.stage, "stages")
    _require(list(commands) == expected, "formal stage catalog is incomplete")
    roots = RepositoryRoots(formal_root(), formal_root().parent / "Benitoite")
    for spec in commands.values():
        cargo = spec.argv[0] == "cargo"
        _require(spec.repo == (PROCESSOR if cargo else FORMAL),
                 f"{spec.stage}: wrong repository for the command")
        if cargo:
            _, cwd, env = _stage_launch(spec, roots.processor / "target", roots, environ={})
            target = roots.processor / "target"
            if spec.stage == "build-cli":
                target /= "formal-cli"
            elif spec.stage in {"proof-rust-build", "proof-rust-clippy", "proof-rust-test", "formal-check-test"}:
                target /= "formal-exchange"
            _require(cwd == roots.processor and Path(env["BENITOITE_REPO"]) == roots.processor
                     and Path(env["CARGO_TARGET_DIR"]) == target.resolve(),
                     f"{spec.stage}: wrong processor cwd or default Cargo environment")
    expected_limits = dict.fromkeys("""
        lean-build build-desugarDiff build-builtinCheck build-coverageDiff build-coverageProgramDiff
        build-surfaceCheck build-surfaceCheckAll build-intervalDiff build-cli
        proof-rust-build proof-rust-clippy proof-rust-test formal-check-test coverage-export standard-capture
        resource-trace-export resource-http-export desugar-export interval-export-identity
        interval-export-manifest interval-export-range interval-export-vm budget-rust-export
        width-independent named-independent extensible-independent try-independent batch2-independent
        batch3-independent batch4-independent range-independent coverage-total coverage-view-total
        program-desugar program-builtins program-coverage p1-scope regex-nfa
    """.split(), 600)
    expected_limits.update({stage: 120 for stage in expected if re.fullmatch(
        r"standard-(?:check-[1-8]|list-contrast-3|refinement-contrast-4)", stage)})
    expected_limits.update({"desugar-export-programs": 900, "interval": 1500, "named-final": 1800})
    config = dict(timeoutSeconds=_TIMEOUTS)
    _require(_TIMEOUTS["stageOverrides"] == expected_limits and expected_limits.keys() <= commands.keys()
             and all(_stage_timeout(config, stage) == expected_limits.get(stage, 300) for stage in expected),
             "formal stage timeouts differ")
    _require([_TIMEOUTS[name]["value"] for name in ("namedPerInput", "budgetWholeInner")] == [60, 600],
             "formal input timeouts differ")
    interval = commands["interval"].argv
    wanted = ("$I/programs", "$I/identity", "$I/manifest/manifest-interval", "$I/range/interval",
              "$I/vm/original", "$I/vm/instrumented", "$I/vm/range/original",
              "$I/vm/range/instrumented", "$I/vm/shifts/original", "$I/vm/shifts/instrumented")
    _require(tuple(value for switch, value in zip(interval, interval[1:]) if switch == "--rust-dir") == wanted
             and interval.count("_interval") == 1 and interval[-4:] ==
             ("--vm-dir", "$I/vm", "--cli", "$R/target/debug/benitoite"), "interval input routes differ")
    for group in ("identity", "manifest", "range", "vm"):
        command = commands[f"interval-export-{group}"]
        _require(command.desugar_dir == f"$I/{group}" and command.argv ==
                 ("cargo", "test", "-p", "benitoite-cli", "--features", "formal-exchange",
                  "--test", "desugar_export", f"export_interval_{group}", "--", "--nocapture"),
                 f"interval export route differs: {group}")
    for group in ("b3", "blocks", "g2", "g3", "k3", "k4", "m1", "t3"):
        command = commands[f"batch-profile-{group}"]
        _require(command.argv == ("python3", "-B", "exchange/desugar_export/check_batch3.py",
                                 "--rust-dir", f"$D/batch3/{group}", "--report",
                                 f"$D/batch3/{group}-exchange-results.json"), f"batch profile route differs: {group}")
    routes = {
        "batch3-independent": ("python3", "-B", "tests/test_batch3_exchange.py"),
        "batch4-independent": ("python3", "-B", "tests/test_batch4_exchange.py"),
        "batch5": ("python3", "-B", "tests/test_batch5_exchange.py", "--rust-dir", "$D/batch5"),
        "range-independent": ("python3", "-I", "tests/test_range_exchange.py", "--output",
                              "$D/range-exchange-comparison"),
        "range-sources": ("python3", "-B", "tests/test_range_sources.py", "--exports", "$D/range-sources",
                          "--cli", "$R/target/debug/benitoite", "--output", "$D/range-source-comparison"),
        "range-budget": ("python3", "-B", "tests/test_range_budget_sources.py", "--rust-dir",
                         "$D/range-budget", "--output-dir", "$D/range-budget-comparison"),
        "range-known-differences": ("python3", "-B", "tests/test_range_known_differences.py", "--cli",
                                    "$R/target/debug/benitoite", "--output-dir", "$D/range-known-differences"),
        "build-intervalDiff": ("lake", "build", "intervalDiff"),
        "build-cli": ("cargo", "build", "-p", "benitoite-cli", "--features", "formal-exchange", "--bin", "benitoite"),
        "formal-check-test": ("cargo", "test", "-p", "benitoite-cli", "--features", "formal-exchange",
                              "--test", "cli_process", "formal_check::"),
        "refinement-axioms": ("lake", "env", "lean", "-M", "12288", "tests/refinement_type_audit.lean"),
        "refinement-plain": ("python3", "-I", "tests/test_named_exchange.py", "--plain-export",
                             "$D/refinement-check-core"),
    }
    for stage, argv in routes.items():
        _require(commands[stage].argv == argv, f"{stage}: legacy argument order differs")
    # 処理系の NFA と模型の比較は、台本の中で Cargo と Lake を起動する。Rust のソースから作る書き出しを
    # 読むので、再利用しない。
    _require(commands["regex-nfa"].argv == ("python3", "-B", "scripts/check/formal_regex_nfa.py", "--output",
                                            "$D/regex-nfa")
             and _command_tools("regex-nfa", commands["regex-nfa"]) == {"python3", "cargo", "lake"}
             and not _reusable_stage("regex-nfa"), "regex NFA comparison route or reuse differs")
    _require(_needs_reports("interval") == {"interval-collect"}
             and {"interval-collect", "interval"} <= _needs_reports("interval-manifest"),
             "interval collection, comparison and manifest order differs")
    print(f"formal stages: {len(expected)} command stages; interval and batch routes verified")


# 段の台本の中の実行ファイルの参照を読む規則（_test_stage_scripts）。formal_plan.py の内部の入口は、
# その入口が読む台本に置き換える。formal_plan.py 自身は全段の起動を含むので読まない。
_SCRIPT_INTERNAL = {
    "_named": ("exchange/desugar_export/check_named.py",),
    "_named-input": ("exchange/desugar_export/check_named.py",),
    "_width": ("tests/test_width_exchange.py",),
    "_interval-files": ("scripts/check/formal_interval.py",),
    "_interval": ("tests/test_interval_exchange.py", "scripts/check/formal_interval.py"),
}


def _script_references(path, seen, repo_root):
    """台本と、それが読む同じ場所のモジュール・run_path の台本が参照する実行ファイルの名前。"""
    if path in seen or not path.is_file() or path.name == "formal_plan.py":
        return set()
    seen.add(path)
    text = path.read_text(encoding="utf-8")
    found = set(re.findall(r"\.lake/build/bin/([A-Za-z]+)", text))
    found |= set(re.findall(r"\bBIN\s*/\s*[\"']([A-Za-z]+)[\"']", text))
    if re.search(r"\bBIN\s*/\s*[A-Za-z_(]", text):
        # 名前の変数で選ぶ起動は、どの実行ファイルにもなりうる。
        found |= set(_LEAN_EXECUTABLES)
    if "answer_proof_queries" in text:
        found.add("answer_proof_queries")
    for name in re.findall(r"[\"']([\w./-]+\.py)[\"']", text):
        for base in (path.parent, repo_root):
            found |= _script_references((base / name).resolve(), seen, repo_root)
    for groups in re.findall(r"^\s*(?:from\s+(\w+)\s+import|import\s+(\w+))", text, re.M):
        found |= _script_references((path.parent / f"{groups[0] or groups[1]}.py").resolve(), seen, repo_root)
    return found


def _stage_script_tools():
    """段ごとに台本が参照する Lean の実行ファイルと応答器。"""
    references = {}
    for stage, spec in _gate_commands().items():
        files = []
        for position, argument in enumerate(spec.argv):
            if not argument.endswith(".py"):
                continue
            if argument.endswith("formal_plan.py"):
                files += _SCRIPT_INTERNAL.get(spec.argv[position + 1], ())
            else:
                files.append(argument)
        found = set()
        for name in files:
            root = formal_root() if spec.repo == FORMAL else processor_root()
            candidate = root / spec.cwd / name
            found |= _script_references((candidate if candidate.is_file() else root / name).resolve(), set(), root)
        references[stage] = found
    return references


def _undeclared_script_tools():
    """段ごとに、台本が参照するのに _command_tools が宣言しない実行ファイル。"""
    commands = _gate_commands()
    return {stage: sorted(missing)
            for stage, used in _stage_script_tools().items()
            if (missing := used - _command_tools(stage, commands[stage]))}


def _test_stage_scripts():
    """段の台本が起動する Lean の実行ファイルと応答器が、すべて段の道具として宣言されていること。

    宣言から漏れた実行ファイルは記録の SHA-256 に入らず、同じ機械の今のビルドとの照合を逃れるためである。
    """
    from unittest.mock import patch

    missing = _undeclared_script_tools()
    _require(not missing, f"stage scripts use undeclared executables: {missing}")
    for stage, tool in (("at-runtime", "desugarDiff"), ("certificate-scan", "surfaceCheck")):
        reduced = {key: value - {tool} if key == stage else value for key, value in _SCRIPT_TOOLS.items()}
        with patch.dict(globals(), {"_SCRIPT_TOOLS": reduced}):
            _require(_undeclared_script_tools().get(stage) == [tool], f"{stage}: a dropped {tool} was not detected")
    with patch.dict(globals(), {"_DYNAMIC_LEAN_STAGES": _DYNAMIC_LEAN_STAGES - {"refinement-plain"}}):
        _require("refinement-plain" in _undeclared_script_tools(), "a dynamic Lean stage was not detected")
    print("stage scripts: every referenced Lean executable and the solver are declared; removals detected")


def _test_lake_wrapper():
    """共有の Lake のロックのラッパーの下に置く起動の引数（lake_launch）。段の起動と段の台本の中の起動が共に使う。"""
    formal = formal_root()
    cwd = formal / "tests"
    wrapped = {"BENITOITE_FORMAL_LAKE_WRAPPER": "/wrapper"}
    tool = formal / ".lake/build/bin/surfaceCheck"
    _require(lake_launch(("lake", "build"), cwd, {}, formal) == (("lake", "build"), cwd)
             and lake_launch(["lake", "env", "lean", "-M", "12288"], cwd, wrapped, formal)
             == (["/wrapper", "codex-r50", "env", "lean", "-M", "12288"], cwd)
             and lake_launch([str(tool), "--in"], cwd, wrapped, formal)
             == (["/wrapper", "codex-r50", "env", str(tool.resolve()), "--in"], formal)
             and lake_launch(["cargo", "test"], cwd, wrapped, formal) == (["cargo", "test"], cwd)
             and lake_launch(["python3", "-B"], cwd, wrapped, formal) == (["python3", "-B"], cwd),
             "shared Lake lock launch differs")
    # 段 regex-nfa の台本の中の lake が実際にラッパーの下で起動することは、test_formal_policy.py の
    # test_regex_nfa_stage_script が代役の lake とラッパーで確かめる。
    print("lake wrapper: lake and the Lean tools are wrapped; other tools are not")


def _test_cargo_build_isolation(root):
    """テストが同じ target の CLI を張り替える順で、二つの範囲の段の照合を確かめる。"""
    import subprocess
    from unittest.mock import patch

    root.mkdir()
    cargo = root / "cargo"
    cargo.write_text(f"#!{sys.executable}\n" + r'''
import os, sys
from pathlib import Path
directory = Path(os.environ["CARGO_TARGET_DIR"]) / "debug"
directory.mkdir(parents=True, exist_ok=True)
command = sys.argv[1:]
if "--bin" in command:
    (directory / "benitoite").write_bytes(b"comparison CLI\n")
elif command[0] == "build" and "--example" in command:
    (directory / "examples").mkdir(exist_ok=True)
    (directory / "examples/answer_proof_queries").write_bytes(b"solver\n")
else:
    (directory / "benitoite").write_bytes(b"test CLI\n")
    print("test result: ok. 1 passed;")
''', encoding="utf-8")
    cargo.chmod(0o755)
    key = dict(group="fixture", input="cargo")
    env = dict(worker=None, node="fixture", platform="fixture", architecture="fixture")
    plan = dict(version=1, artifacts=[], config=dict(timeoutSeconds=_TIMEOUTS))
    tools = {name: dict(name=name) for name in ("cargo", "benitoite", "answer_proof_queries")}
    units = {stage: dict(id=stage, stage=stage, keys=[key], dependsOn=[]) for stage in (
        "build-cli", "formal-check-test", "proof-rust-build", "proof-rust-test", "proof-rust-clippy")}
    with patch.dict(os.environ, PATH=str(root)+os.pathsep+os.environ["PATH"], CARGO_TARGET_DIR=str(root / "target")):
        for stage, unit in units.items():
            directory = root / stage
            directory.mkdir()
            _, artifacts, failure = _run_gate(unit, units, directory, root, plan, tools, [], env,
                                              lambda name: root / name / "part.json")
            _require(failure is None, f"{stage}: synthetic Cargo failed: {failure}")
            _write(directory / "part.json", dict(environment=env, toolArtifacts=artifacts))
        # 既定の出力先を使う別の Cargo コマンドが後から走っても、比較用の実行ファイルは変わらない。
        subprocess.run(["cargo", "test", "--test", "coverage_export"], check=True, capture_output=True)
        for stage in ("range-sources", "range-known-differences", "interval"):
            args = _stage_argv(_gate_commands()[stage], root)
            cli = Path(args[args.index("--cli") + 1])
            unit = dict(id=stage, stage=stage, dependsOn=["build-cli"])
            _check_build_artifacts(unit, units, plan, {"benitoite": digest(cli)},
                                   lambda name: root / name / "part.json", environment=env)
        _require((root / "target/debug/benitoite").read_bytes() == b"test CLI\n", "default Cargo target moved")
        for stage in ("record-projection", "entry-acceptance"):
            solver = Path(_stage_argv(_gate_commands()[stage], root)[-1])
            _check_build_artifacts(dict(id=stage, stage=stage, dependsOn=["proof-rust-build"]), units, plan,
                                   {"answer_proof_queries": digest(solver)}, lambda name: root / name / "part.json",
                                   environment=env)
    print("Cargo targets: build CLI and solver hashes survive test and clippy stages")


def _test_distributed_plan():
    """版 2 の計画の部分と依存の拒否と、採る部分の置き場所の固定。"""
    from copy import deepcopy

    tools = [dict(name="lean-toolchain", version="fixture", sha256="b" * 64),
             dict(name="lean", version="fixture", sha256="c" * 64),
             dict(name="rustc", version="fixture", sha256="d" * 64)]
    config = dict(cargoFeatures=[], leanArgs=["-M", "12288"], exchangeVersions=dict(_DOCUMENT_VERSIONS),
                  proofExchange=dict(maxRounds=2, proofMultiplier=10, source="fixture"), seed=0,
                  proofSteps=dict(value=7, source="fixture"), timeoutSeconds=_TIMEOUTS,
                  memoryLimits=_MEMORY_LIMITS)

    def unit(stage, deps=(), number=0, key=None):
        return dict(id=f"{stage}-{number:04d}", stage=stage, first=number, last=number + 1,
                    keys=[key or _gate_key(stage)], rowKeys=[], expected=[], dependsOn=list(deps))

    def plan(units, change=None):
        document = dict(version=2, distributed=True, profile="local", base="1" * 40, head="2" * 40,
                        source=dict(changedPaths=[], diffSha256="3" * 64, untracked=[]), tools=deepcopy(tools),
                        config=deepcopy(config), artifacts=[], units=units)
        if change is not None:
            change(document)
        return document

    valid = plan([unit("lean-build"), unit("proof-rust-test")])
    units, _ = _plan(valid, None)
    refused = 0
    for label, document, reason in (
        ("two parts of one build stage", plan([unit("lean-build"), unit("lean-build", number=1, key=dict(
            group="stage", input="lean-build/again")), unit("proof-rust-test")]), "one part per build stage"),
        ("build depending on a non-build part", plan([unit("proof-rust-test"),
                                                      unit("lean-build", ["proof-rust-test-0000"])]),
         "depends only on build parts"),
        ("non-build part depending on a build", plan([unit("lean-build"),
                                                      unit("proof-rust-test", ["lean-build-0000"])]),
         "derives build dependencies from the stage tools"),
        ("missing build stage", plan([unit("proof-rust-test")]), "missing build stages ['lean-build']"),
        ("missing rustc", plan([unit("lean-build"), unit("proof-rust-test")], lambda p: p["tools"].pop()),
         "missing planned rustc version"),
    ):
        try:
            _plan(document, None)
        except ValueError as error:
            _require(reason in str(error), f"{label}: wrong rejection: {error}")
        else:
            raise AssertionError(f"{label}: accepted")
        refused += 1
    selection = dict(id="lean-build-0000", machine="alpha", resultPath="machines/alpha/lean-build-0000/part.json",
                     sha256="0" * 64, attempts=[])
    _require(_selection_key(units, selection, True) == ("alpha", "lean-build-0000"), "build selection key differs")
    _require(_selection_key(units, dict(selection, id="proof-rust-test-0000",
                                        resultPath="proof-rust-test-0000/part.json"), True) == "proof-rust-test-0000",
             "part selection key differs")
    for label, change, reason in (
        ("build outside machines/", dict(resultPath="lean-build-0000/part.json"), "part result is not at"),
        ("build under another machine", dict(resultPath="machines/beta/lean-build-0000/part.json"),
         "part result is not at"),
        ("part under machines/", dict(id="proof-rust-test-0000",
                                      resultPath="machines/alpha/proof-rust-test-0000/part.json"),
         "part result is not at"),
        ("invalid machine name", dict(machine="Alpha"), "invalid machine name"),
    ):
        try:
            _selection_key(units, dict(selection, **change), True)
        except ValueError as error:
            _require(reason in str(error), f"{label}: wrong rejection: {error}")
        else:
            raise AssertionError(f"{label}: accepted")
        refused += 1
    print(f"distributed plan: {refused} invalid plans and selections refused")


def _test_merge(root):
    from copy import deepcopy
    import runpy

    def save(path, value):
        path.write_text(json.dumps(value, ensure_ascii=False) + "\n", encoding="utf-8")

    def ref(directory, name):
        path = directory / name
        return dict(path=name, bytes=path.stat().st_size, sha256=digest(path))

    bundle = root / "bundle"
    bundle.mkdir(parents=True)
    approved = bundle / "sources/formal/approval.md"
    approved.parent.mkdir(parents=True)
    approved.write_text("The opaque value has no Lean observation.\n", encoding="utf-8")
    approval_ref = ref(bundle, "sources/formal/approval.md")
    decision = dict(repo=FORMAL, path="approval.md")
    approval = dict(date="2026-11-21", reviewer="fixture reviewer", decision=decision)
    judgment = dict(date="2026-11-21", reviewer="fixture reviewer", base="1" * 40, relatedChanges=[],
                    rationale="Synthetic comparison", reused=[])
    key_a, key_b, key_c = (dict(group="fixture", input=name) for name in ("a.bnt", "b.bnt", "c.bnt"))
    row_a, row_b, row_c = (dict(key, kind="program", name=None) for key in (key_a, key_b, key_c))
    opaque = dict(key_c, kind="definition", name="opaque")
    accepted = dict(status="accepted", code=None, location=None)
    outside = dict(status="outOfScope", code=None, location=None)
    batch = dict(category="unconverted", unconvertiblePrims=["fixture.opaque"], check=None)
    difference = dict(key=opaque, comparison="notComparable", rust=accepted, lean=outside, batch=batch,
                      reason="opaqueValue", evidence=[dict(approval_ref, **decision)], approval=approval)
    first = dict(id="desugar-0001", stage="desugar", first=0, last=2, dependsOn=[],
                 keys=[key_a, key_b], rowKeys=[row_a, row_b], expected=[])
    second = dict(id="desugar-0002", stage="desugar", first=2, last=3, dependsOn=[],
                  keys=[key_c], rowKeys=[row_c, opaque], expected=[difference])
    lean_toolchain = "leanprover/lean4:v4.34.1"
    lean_version = "Lean (version 4.34.1)"
    surface_tool = dict(name="surfaceCheck", version="4.34.1", sha256="a" * 64)
    planned_tools = [dict(name="lean-toolchain", version=lean_toolchain, sha256="b" * 64),
                     dict(name="lean", version=lean_version, sha256="c" * 64), surface_tool]
    plan = dict(version=1, profile="local", base="1" * 40, head="2" * 40,
                source=dict(changedPaths=[], diffSha256="3" * 64, untracked=[]), tools=planned_tools,
                config=dict(cargoFeatures=[], leanArgs=["-M", "12288"],
                            exchangeVersions=dict(_DOCUMENT_VERSIONS),
                            proofExchange=dict(maxRounds=2, proofMultiplier=10, source="fixture"),
                            seed=0, proofSteps=dict(value=800, source="fixture"),
                            timeoutSeconds=_TIMEOUTS, memoryLimits=_MEMORY_LIMITS),
                artifacts=[approval_ref], units=[first, second])
    plan_path = root / "execution-plan.json"
    save(plan_path, plan)
    _test_generation(root / "generation", plan)
    _test_preparation(root / "preparation", plan)
    plan_sha = digest(plan_path)
    exit_ok = dict(code=0, signal=None, timedOut=False)
    zero = dict(accepted=0, rejected=0, matched=0, mismatched=0, knownNarrower=0, expectedRejection=0,
                notComparable=0, excluded=0, preparationFailed=0, notReached=0)

    def matching(key):
        return dict(key=key, rust=dict(accepted, detail=None), lean=dict(accepted, detail=None),
                    batch=None, comparison="matched", reason=None, witnesses=["report.json"], proof=None)

    def part_fixture(unit, rows, counts):
        directory = root / unit["id"]
        directory.mkdir()
        save(directory / "report.json", {"outcomes": rows})
        report = ref(directory, "report.json")
        # 生の報告を束に置く。合成の期待値はこの報告から作らない。
        return dict({field: unit[field] for field in _UNIT_FIELDS}, version=1, planSha256=plan_sha,
                    toolArtifacts=[dict(surface_tool, sha256="d" * 64)],
                    environment=dict(head=plan["head"], worker=None, node="fixture", platform="fixture",
                                     architecture="fixture", role="fixture", leanToolchain=lean_toolchain,
                                     leanVersion=lean_version, rustcVersion=None, leanArgs=["-M", "12288"],
                                     memoryLimitBytes=_MEMORY_LIMITS["lean"]["value"], peakRssBytes=None),
                    command=["surfaceCheckAll"], exit=exit_ok, wallNanos=20,
                    commandExits=[dict(key=key, argv=["surfaceCheck"], exit=exit_ok, wallNanos=10, artifact=report,
                                       proofExchange=None)
                                  for key in unit["keys"]], counts=counts, rows=rows, artifacts=[report], proofRuns=[])

    parts = [
        part_fixture(first, [matching(row_a), matching(row_b)], dict(zero, accepted=2, matched=2)),
        part_fixture(second, [matching(row_c), dict(key=opaque, rust=dict(accepted, detail=None),
                    lean=dict(outside, detail="opaque value"), batch=batch, proof=None,
                    comparison="notComparable", reason="opaqueValue", witnesses=["report.json"])],
                    dict(zero, accepted=1, matched=1, notComparable=1)),
    ]

    def write_part(part):
        name = part["id"] + "/part.json"
        save(root / name, part)
        result = ref(root, name)
        return dict(id=part["id"], resultPath=name, sha256=result["sha256"],
                    attempts=[dict(result, outcome="passed", cause=None, fix=None, rerunOf=None,
                                   record="results.md#fixture")])

    selections = list(map(write_part, parts))
    merged = _merge(plan_path, bundle, root, list(reversed(selections)), judgment)
    _require(merged["parts"] == selections, "merge did not recover plan order")
    _require(merged["counts"] == dict(zero, accepted=3, matched=3, notComparable=1),
             "two-part aggregate counts differ")
    save(root / "results.json", merged)
    _require(_verify(plan_path, bundle, root) == merged, "results read-back differs")
    print("merge and verify: 2 parts; 3 matched, 1 notComparable")
    _require(merged["attemptP1Violations"] == [], "a passing chain reported a P1 violation")
    # 判定の失敗（P1 の違反）の後に走らせ直した試行を採っても、違反の行は合成の要約に残る。
    failed = deepcopy(parts[0])
    failed_row = deepcopy(failed["rows"][0])
    failed_row["lean"].update(status="rejected", detail="typing failure")
    failed_row.update(comparison="mismatched", reason="P1 violation")
    failed["rows"][0] = failed_row
    failed.update(counts=_counts(failed["rows"]), exit=dict(code=1, signal=None, timedOut=False))
    failed_dir = root / "failed" / failed["id"]
    failed_dir.mkdir(parents=True)
    save(failed_dir / "report.json", {"outcomes": failed["rows"]})
    failed["artifacts"] = [ref(failed_dir, "report.json")]
    failed["commandExits"] = [dict(row, artifact=failed["artifacts"][0]) for row in failed["commandExits"]]
    save(failed_dir / "part.json", failed)
    failed_ref = ref(root, f"failed/{failed['id']}/part.json")
    rerun = deepcopy(selections[0])
    rerun["attempts"] = [dict(failed_ref, outcome="failed", cause="fixture P1 violation", fix="rerun",
                              rerunOf=None, record="results.md#fixture"),
                         dict(rerun["attempts"][0], rerunOf=failed_ref["sha256"])]
    rechained = _merge(plan_path, bundle, root, [rerun, selections[1]], judgment)
    _require(rechained["attemptP1Violations"] == [dict(part=first["id"], attempt=failed_ref["path"], rows=[row_a])]
             and rechained["counts"] == merged["counts"], f"P1 violation of a failed attempt was lost: "
             f"{rechained['attemptP1Violations']}")
    print("merge: a P1 violation in a failed attempt stays in the summary after a passing rerun")

    refused = 0

    def reject(name, reason, action, *, comparison=None):
        nonlocal refused
        try:
            action()
        except ValueError as error:
            _require(reason in str(error), f"{name}: wrong rejection: {error}")
            if comparison is not None:
                _require(isinstance(error, _ComparisonFailure) == comparison,
                         f"{name}: wrong exit classification: {error}")
        else:
            raise AssertionError(f"{name}: accepted invalid result")
        print(f"rejected {name}: {reason}")
        refused += 1

    def merge_selections(chosen):
        return _merge(plan_path, bundle, root, chosen, judgment)

    def update_part(index, change):
        changed = deepcopy(parts[index])
        change(changed)
        chosen = selections.copy()
        chosen[index] = write_part(changed)
        try:
            return merge_selections(chosen)
        finally:
            write_part(parts[index])

    def update_plan(change):
        changed = deepcopy(plan)
        change(changed)
        save(plan_path, changed)
        try:
            return merge_selections(selections)
        finally:
            save(plan_path, plan)

    plan_cases = [
        ("plan version", "plan: unsupported version", lambda p: p.update(version=3)),
        ("version 2 without the distributed flag", "plan: invalid fields", lambda p: p.update(version=2)),
        ("version 1 worker assignment", "version 1 worker assignment is no longer supported",
         lambda p: p.update(workers={})),
        ("wrong whole-budget timeout", "timeout configuration differs",
         lambda p: p["config"]["timeoutSeconds"]["budgetWholeInner"].update(value=60)),
        ("wrong first standard bundle timeout", "timeout configuration differs",
         lambda p: p["config"]["timeoutSeconds"]["stageOverrides"].update({"standard-check-1": 60})),
        ("wrong answerer memory limit", "memory limit configuration differs",
         lambda p: p["config"]["memoryLimits"]["answerer"].update(value=2 * 10**9)),
        ("missing memory limits", "config: invalid fields", lambda p: p["config"].pop("memoryLimits")),
        ("missing planned Lean version", "missing planned Lean toolchain or version",
         lambda p: p["tools"].pop(1)),
        ("gap", "noncontiguous or empty interval", lambda p: p["units"][1].update(first=3, last=4)),
        ("overlap", "noncontiguous or empty interval", lambda p: p["units"][1].update(first=1, last=2)),
        ("input duplicated across parts", "duplicate input across parts", lambda p: p["units"][1].update(keys=[key_b])),
    ]
    for name, reason, change in plan_cases:
        reject(name, reason, lambda: update_plan(change))

    part_cases = [
        (0, "part version", "part: unsupported version", lambda p: p.update(version=2)),
        (0, "different plan", "plan SHA-256 differs", lambda p: p.update(planSha256="0" * 64)),
        (0, "different Lean arguments", "Lean arguments differ",
         lambda p: p["environment"].update(leanArgs=["-M", "6144"])),
        (0, "different Lean toolchain", "Lean toolchain differs",
         lambda p: p["environment"].update(leanToolchain="leanprover/lean4:v4.34.0")),
        (0, "different Lean version", "Lean version differs",
         lambda p: p["environment"].update(leanVersion="Lean (version 4.34.0)")),
        (0, "unplanned memory limit", "memory limit differs from plan",
         lambda p: p["environment"].update(memoryLimitBytes=64 * 1024**2, peakRssBytes=1)),
        (0, "non-numeric peak", "invalid peak resident set size",
         lambda p: p["environment"].update(peakRssBytes="unavailable")),
        (0, "negative peak", "invalid peak resident set size",
         lambda p: p["environment"].update(peakRssBytes=-1)),
        (0, "missing part tools", "missing part tool artifacts", lambda p: p.update(toolArtifacts=[])),
        (0, "unplanned tool", "unplanned part tool", lambda p: p["toolArtifacts"][0].update(name="other")),
        (0, "different tool version", "part tool version differs",
         lambda p: p["toolArtifacts"][0].update(version="4.34.0")),
        (0, "reversed input keys", "part keys differs", lambda p: p["keys"].reverse()),
        (0, "duplicate row", "duplicate", lambda p: p["rows"].append(p["rows"][0])),
        (0, "wrong row key", "row keys differ",
         lambda p: p["rows"][0].update(key=dict(row_a, input="other.bnt"))),
        (0, "empty rows", "part has zero rows", lambda p: p.update(rows=[])),
        (0, "zero counts", "part counts differ", lambda p: p.update(counts=zero)),
        (0, "timeout despite later success", "unexpected timeout",
         lambda p: p["commandExits"][0].update(exit=dict(code=None, signal=None, timedOut=True))),
        (0, "child nonzero despite later success", "unexpected command exit 17",
         lambda p: p["commandExits"][0].update(exit=dict(code=17, signal=None, timedOut=False))),
        (0, "signal despite later success", "command terminated by signal 15",
         lambda p: p["commandExits"][0].update(exit=dict(code=None, signal=15, timedOut=False))),
        (1, "wrong difference reason", "unexpected reason", lambda p: p["rows"][1].update(reason="differentValue")),
        (1, "wrong difference judgment", "unexpected lean judgment",
         lambda p: p["rows"][1]["lean"].update(code="changed")),
        (1, "wrong batch observation", "unexpected batch",
         lambda p: p["rows"][1].update(batch=dict(batch, unconvertiblePrims=["fixture.other"]))),
        (0, "Rust acceptance and Lean rejection", "P1 violation",
         lambda p: p["rows"][0]["lean"].update(status="rejected", detail="typing failure")),
        (0, "P1 candidate relabeled as matched", "incomplete proof",
         lambda p: p["rows"][0].update(proof=dict(status="failed", reason="timeout", p1Candidate=True))),
        (0, "unreached input relabeled as matched", "matched row has unequal or incomparable judgments",
         lambda p: p["rows"][0]["lean"].update(status="notRun", detail="dependency did not run")),
        (1, "extra difference", "unapproved difference",
         lambda p: p["rows"][0].update(comparison="notComparable", reason="opaqueValue")),
        (1, "missing expected difference", "approved difference not observed",
         lambda p: p["rows"].__setitem__(1, matching(opaque))),
    ]
    for index, name, reason, change in part_cases:
        comparison = {"Rust acceptance and Lean rejection": True, "extra difference": True,
                      "missing expected difference": True, "wrong difference judgment": True,
                      "part version": False, "missing part tools": False}.get(name)
        reject(name, reason, lambda: update_part(index, change), comparison=comparison)
    reject("duplicate part", "selected parts: duplicate", lambda: merge_selections(selections + selections[:1]))
    reject("missing part", "missing or extra part", lambda: merge_selections(selections[:1]))

    path = root / first["id"] / "report.json"
    data = path.read_bytes()
    path.unlink()
    reject("missing raw report", "missing or misplaced artifact: report.json", lambda: merge_selections(selections))
    path.write_bytes(b" " + data[1:])
    reject("corrupt raw report", "report.json: artifact size or SHA-256 differs",
           lambda: _verify(plan_path, bundle, root))
    path.write_bytes(data)
    late = path.with_name("extra-report.json")
    late.write_bytes(data)
    reject("unrecorded report", "part artifact inventory differs", lambda: _verify(plan_path, bundle, root))
    late.unlink()
    changed = deepcopy(merged)
    changed["counts"]["matched"] += 1
    save(root / "results.json", changed)
    reject("notComparable counted as matched", "merged result differs on read-back",
           lambda: _verify(plan_path, bundle, root))

    no_comparison = deepcopy(plan)
    no_comparison["units"][1]["rowKeys"] = [opaque]
    save(plan_path, no_comparison)
    amended = deepcopy(parts)
    for part in amended:
        part["planSha256"] = digest(plan_path)
    amended[1].update(rowKeys=[opaque], rows=[parts[1]["rows"][1]], counts=dict(zero, notComparable=1))
    reject("part with only notComparable rows", "part has zero compared or verified rejection rows",
           lambda: merge_selections(list(map(write_part, amended))))

    comparison = root / "coverage-versions"
    comparison.mkdir()
    files = {"named-all-corpus.json": dict(version=8, cases=[dict(name="closed")]),
             "named-programs-corpus.json": dict(version=29, inputs=[dict(
                 group="golden", name="open", excluded=[], definitions=[], impls=[], constants=[], patternConstants=[])]),
             "named-programs-builtins.json": dict(version=10, inputs=[dict(group="golden", name="open")]),
             "named-programs-stdlib.json": dict(version=10, inputs=[dict(group="golden", name="open")]),
             "named-programs-coverage.json": dict(version=9, inputs=[dict(group="golden", name="open")])}
    for name, doc in files.items():
        save(comparison / name, doc)
    config = dict(exchangeVersions=dict(_DOCUMENT_VERSIONS))
    _comparison_sources("coverage", comparison, files.keys(), config)
    _comparison_sources("coverage-program", comparison, files.keys(), config)
    path = comparison / "named-programs-coverage.json"
    save(path, dict(files[path.name], version=8))
    reject("version 8 program coverage", "coverage-program exchange version differs from plan",
           lambda: _comparison_sources("coverage-program", comparison, files.keys(), config))

    reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
    pair = dict(group="golden", name="rejected")
    rejected = dict(pair, excluded=["Some(E0401)"], definitions=[], impls=[], constants=[])
    empty_coverage = dict(pair, matches=[], bindings=[])
    for filename, row in (
        ("named-programs-corpus.json", rejected),
        ("named-programs-builtins.json", dict(pair, primitives=[], effects=[], dataDecls=[])),
        ("named-programs-stdlib.json", dict(pair, functions=[], impls=[], standardRefs=[])),
        ("named-programs-coverage.json", empty_coverage),
    ):
        document = files[filename]
        if filename == "named-programs-corpus.json":
            document["inputs"][0]["definitions"] = []
        if filename == "named-programs-coverage.json":
            document["inputs"][0].update(matches=[], bindings=[])
        document["inputs"].append(row)
        save(comparison / filename, document)
    _comparison_sources("coverage-program", comparison, files.keys(), config)
    rows = reader["routing_entries"](comparison)
    _require(rows[-1] == dict(pair, version=29, excluded=["Some(E0401)"], scopes={}, coverage=None),
             "rejected input lost its scope or empty sidecar row")
    save(path, dict(files[path.name], inputs=list(reversed(files[path.name]["inputs"]))))
    reject("reordered rejected sidecar", "coverage sidecar order differs",
           lambda: _comparison_sources("coverage-program", comparison, files.keys(), config))
    empty_coverage["matches"].append({"node": 1})
    save(path, files[path.name])
    reject("nonempty rejected sidecar", "excluded input has coverage rows",
           lambda: _comparison_sources("coverage-program", comparison, files.keys(), config))
    print(f"negative cases: {refused} refused")


def _test_generation(root, base):
    import hashlib
    import os
    from unittest.mock import patch

    root.mkdir()
    external = root / "bin"
    external.mkdir()
    cargo = external / "cargo"
    cargo.write_text(f"#!{sys.executable}\n" + '''
import os
from pathlib import Path
import sys

args = sys.argv[1:]
assert os.environ["CARGO_PROFILE_TEST_OPT_LEVEL"] == "1", "export test optimization differs"
assert args[:3] == ["test", "--features", "formal-exchange"], "export test features differ"
if os.environ.get("FORMAL_PLAN_TEST_EMPTY") == "1":
    print("test result: ok. 0 passed;")
    sys.exit(0)
desugar = Path(os.environ["BENITOITE_DESUGAR_DIFF_DIR"])
coverage = Path(os.environ["BENITOITE_COVERAGE_DIFF_DIR"])
if "coverage_export" in args:
    (coverage / "named-all-corpus.json").write_text("ordinary")
    (coverage / "future-corpus.json").write_text("views")
elif "exchange::export_standard_bodies" in args:
    capture = Path("target/standard-bodies/export-123")
    capture.mkdir(parents=True)
    for role in ("input", "builtins", "operators"):
        (capture / f"standard-bodies-{role}.json").write_text(role)
    print(f"standard-bodies output: {capture}")
elif "--lib" in args or "http_runtime" in args:
    path = Path(os.environ["BENITOITE_RESOURCE_TRACE_DIR"])
    (path / ("file.json" if "resource_trace_file_" in args else "http.json")).write_text("trace")
elif "exports_at_entry_comparison" in args:
    (desugar / "at-entry").mkdir()
    (desugar / "at-entry/rust-observed.json").write_text("budget")
elif desugar.parent.name == "interval":
    desugar.mkdir()
    (desugar / "interval-material.json").write_text(desugar.name)
elif "export_desugar_corpus" in args and "--skip" not in args:
    (desugar / "named-programs-corpus.json").write_text("all")
else:
    assert desugar.is_relative_to(Path.cwd()), "desugar export destination leaves the copied source"
    (desugar / "named-fixture-corpus.json").write_text("named")
    for name in ("op", "failure", "character"):
        folder = Path("target") / f"formal-batch2-{name}"
        folder.mkdir(parents=True)
        (folder / "corpus.json").write_text(name)
print("test result: ok. 1 passed;")
''', encoding="utf-8")
    cargo.chmod(0o755)
    repos = RepositoryRoots(root / "BenitoiteFormal", root / "Benitoite")
    repos.processor.mkdir()
    generator = repos.formal / _BUDGET_GENERATOR
    generator.parent.mkdir(parents=True)
    generator.write_text('''from hashlib import sha256
import json
from pathlib import Path
import sys
root = Path(sys.argv[1])
root.mkdir()
names = ('budget-at-limit', 'budget-past-limit', 'budget-past-limit-counterpart',
         'budget-whole-inner', 'budget-whole-inner-counterpart')
artifacts = []
for name in names:
    path = root / (name + '.bnt')
    path.write_bytes(b'fixture')
    artifacts.append(dict(file=path.name, bytes=7, sha256=sha256(b'fixture').hexdigest()))
(root / 'source-artifacts.json').write_text(json.dumps(artifacts))
''')
    source = root / "draft.json"
    stage = "lean-build"
    gate = dict(id=stage + "-0000", stage=stage, first=0, last=1, dependsOn=[],
                keys=[_gate_key(stage)], rowKeys=[], expected=[])
    draft = dict(base, profile="full", artifacts=[], units=[gate],
                 config=dict(base["config"], cargoFeatures=["formal-exchange"],
                             exportTestOptLevel=1, productionProofMultiplier=1))
    _write(source, draft)
    checksum = hashlib.sha256(_canonical([]).encode()).hexdigest()
    _write(root / "expected-diff.json", dict(version=1, baseSha256=checksum, expectedSha256=checksum,
                                             changes=[], unexplained=[]))
    output = repos.processor / "prepared"
    env = {"PATH": f"{external}{os.pathsep}{os.environ['PATH']}", "CARGO_PROFILE_TEST_OPT_LEVEL": "0"}
    with patch.dict(os.environ, env), patch.dict(globals(), {"_worktree_source": lambda *_: None, "_copy_worktree_sources": lambda *_: None}):
        try:
            _plan(dict(draft, config=dict(draft["config"], exportTestOptLevel=0)), root)
        except ValueError as error:
            _require(str(error) == "export test optimization differs", str(error))
        else:
            raise AssertionError("full plan accepted unoptimized export tests")
        _prepare_cli(source, output, repos)
    plan = _read(output / "execution-plan.json")
    bundle = output / "bundle"
    _plan(plan, bundle)
    command_keys = [row["key"]["input"] for row in _read(bundle / "export-logs/exits.json")]
    _require(command_keys == list(_EXPORT_STAGES), "prepared export commands differ")
    try:
        _verify_export_commands(dict(plan["config"], cargoFeatures=[]), bundle / "export-logs/exits.json")
    except ValueError as error:
        _require("export Cargo arguments differ" in str(error), str(error))
    else:
        raise AssertionError("export arguments matched a changed Cargo feature set")
    _require((bundle / "named-all-corpus.json").read_text() == "ordinary" and
             (bundle / "future-corpus.json").read_text() == "views" and
             (bundle / "named-programs-corpus.json").read_text() == "all" and
             (bundle / "named-fixture-corpus.json").read_text() == "named" and
             (bundle / "standard-bodies/standard-bodies-input.json").read_text() == "input" and
             (bundle / "resource-trace/http.json").read_text() == "trace" and
             (bundle / "interval/vm/interval-material.json").read_text() == "vm",
             "prepared export artifacts differ")
    empty = repos.processor / "empty-export"
    with patch.dict(os.environ, dict(env, FORMAL_PLAN_TEST_EMPTY="1")), patch.dict(
            globals(), {"_worktree_source": lambda *_: None, "_copy_worktree_sources": lambda *_: None}):
        try:
            _prepare_cli(source, empty, repos)
        except ValueError as error:
            _require(str(error) == "coverage-export: no export test passed", "wrong empty export rejection")
        else:
            raise AssertionError("prepare accepted an export with zero passed tests")
    _require(len(_read(empty / "export/logs/exits.json")) == 1 and not (empty / "execution-plan.json").exists(),
             "empty export failure was not retained")
    print("prepare exports: 12 commands; coverage, standard, resource, program and interval inputs retained")


def _test_preparation(root, base):
    import hashlib
    from unittest.mock import patch

    source = root / "bundle"
    source.mkdir(parents=True)
    plan_path = root / "draft.json"
    diff_path = root / "expected-diff.json"
    corpus = source / "named-all-corpus.json"
    key = dict(group="coverage", input="integer-boundary")
    row = dict(key, kind="program", name=None)
    unit = dict(id="coverage-0000", stage="coverage", first=0, last=1, dependsOn=[],
                keys=[key], rowKeys=[row], expected=[])
    approval_dir = source / "sources/formal"
    approval_dir.mkdir(parents=True)
    approved = approval_dir / "approval.md"
    revised = approval_dir / "revised-approval.md"
    failure = approval_dir / "failure.json"
    for path, text in ((approved, "Approve the draft."), (revised, "Approve the correction."),
                       (failure, '{"exit":1}')):
        path.write_text(text, encoding="utf-8")
    approval = dict(date="2026-11-24", reviewer="fixture reviewer", decision=dict(repo=FORMAL, path=approved.name))
    new_approval = dict(approval, decision=dict(repo=FORMAL, path=revised.name))
    material = dict(repo=FORMAL, **_reference(approval_dir, approved))
    judgment = dict(status="accepted", code=None, location=None)
    expectation = dict(key=row, comparison="knownNarrower", rust=judgment, lean=judgment,
                       batch=None, reason="fixture difference", evidence=[material], approval=new_approval)

    def checksum(rows):
        return hashlib.sha256(_canonical(rows).encode()).hexdigest()

    def prepare(label, version=8, names=("integer-boundary",), part=unit, changes=(), profile="local", error=None):
        _write(corpus, dict(version=version, cases=[dict(name=name) for name in names]))
        artifacts = [_reference(source, path) for path in (corpus, approved, revised, failure)]
        config = (base["config"] if profile == "local" else
                  dict(base["config"], exportTestOptLevel=1, productionProofMultiplier=1))
        _write(plan_path, dict(base, artifacts=artifacts, units=[part], profile=profile, config=config))
        _write(diff_path, dict(version=1, baseSha256=checksum([]), expectedSha256=checksum(part["expected"]),
                               changes=list(changes), unexplained=[]))
        output = root / label
        try:
            _prepare_cli(plan_path, output, RepositoryRoots(formal_root(), root))
        except (ValueError, KeyError) as failure_error:
            _require(error is not None and error in str(failure_error), str(failure_error))
            _require(not (output / "execution-plan.json").exists(), "failed prepare published a plan")
            print(f"prepare rejected {label}: {failure_error}")
        else:
            _require(error is None, f"prepare accepted {label}")

    prepare("valid")
    prepare("wrong-version", version=9, error="coverage exchange version differs")
    prepare("missing-input", names=("different-boundary",), error="prepared interval and input keys differ")
    prepare("duplicate-input", names=(key["input"], key["input"]), error="duplicate")
    prepare("extra-input", names=(key["input"], "extra-boundary"), profile="full",
            error="prepared parts do not cover the ordered inputs")

    draft = dict(expectation, reason="draft difference", approval=approval)
    correction = dict(before=draft, after=expectation, failure=dict(repo=FORMAL, **_reference(approval_dir, failure)),
                      sourceBefore=material, sourceAfter=material, reason="correct the draft",
                      approval=new_approval)
    change = dict(key=row, before=None, draft=draft, after=expectation, reason="new difference",
                  evidence=[material], approval=approval, corrections=[correction])
    expected = dict(unit, expected=[expectation])
    prepare("corrected", part=expected, changes=[change])
    prepare("unrecorded-change", part=expected, error="expected-diff baseline SHA-256 differs")
    for name, field in (("missing-draft", "draft"), ("missing-failure", "failure")):
        bad = dict(change)
        if field == "draft":
            del bad[field]
        else:
            bad["corrections"] = [{key_: value for key_, value in correction.items() if key_ != field}]
        prepare(name, part=expected, changes=[bad], error="invalid")
    fake_key = dict(key, input="absent-boundary")
    fake_row = dict(fake_key, kind="program", name=None)
    bogus = dict(expectation, key=fake_row)
    part = dict(unit, keys=[fake_key], rowKeys=[fake_row], expected=[bogus])
    prepare("unobserved-expectation", part=part, changes=[dict(change, key=fake_row, draft=bogus,
                                                             after=bogus, corrections=[])],
            error="prepared interval and input keys differ")


_ORIGINAL = dict(mode="program", target=None, variant="original")
_PROOF_FIELDS = ("needed", "proved", "used", "unused", "undetermined", "unresolved",
                 "rejectedCertificates", "candidateKeyVariants", "aboveProductionLimit",
                 "comparisonLimitExceeded")
_DOCUMENT_VERSIONS = {"corpus": 29, "table": 10, "coverage": 8, "coverage-program": 9,
                      "proofQueries": 5, "proofResponses": 5}
_BUDGET_GENERATOR = Path("scripts/check/generate-budget.py")


def _write(path, document):
    path.write_text(json.dumps(document, ensure_ascii=False, separators=(",", ":")) + "\n",
                    encoding="utf-8")


def _reference(root, path):
    return dict(path=path.relative_to(root).as_posix(), bytes=path.stat().st_size, sha256=digest(path))


def _exchange_version(path, role, config, document=None):
    if document is None:
        document = _read(path)
    _require(type(document["version"]) is int and document["version"] == config["exchangeVersions"][role],
             f"{path.name}: {role} exchange version differs from plan")
    return document


def _query_stdlib(path, key):
    [item] = [row for row in _read(path)["inputs"]
              if (row["group"], row["name"]) == _input_key(key)]
    return item


_MAX_PROOF_STEPS = 2**64 - 1
_CONSTANT_DIRECT = {"funName", "funDicts", "methName", "primName", "externalName", "opName", "opDicts"}
_CONSTANT_VALUES = {"local", "literal", "constantString", "negFloat", "negDecimal",
                    "negInteger8", "negInteger16", "negInteger32", "negFloat32", "unit",
                    "nullCon"}
_CONSTANT_INNER = {"paren", "neg", "not", "resume", "returnE", "tryResult", "tryOption",
                   "tryResultReturn", "tryOptionReturn", "tryResultDie", "tryOptionDie"}


def _read_constants(item, *, independent):
    constants = {}
    if not isinstance(item.get("constants"), list):
        raise ValueError("expected constants array")
    for row in item["constants"]:
        if not isinstance(row, dict) or set(row) != {"package", "name", "ty", "body", "effectiveProofSteps"}:
            raise ValueError("invalid constant fields (effectiveProofSteps is required)")
        name, steps = row["name"], row["effectiveProofSteps"]
        if not ((independent and steps is None) or (type(steps) is int and 0 < steps <= _MAX_PROOF_STEPS)):
            raise ValueError("invalid constant effectiveProofSteps")
        if not isinstance(name, str) or not name or name in constants:
            raise ValueError("invalid or duplicate constant name")
        if not isinstance(row["package"], str) or not row["package"]:
            raise ValueError("invalid constant package")
        constants[name] = (steps, row["body"])
    return constants


def _constant_expr_tag(node):
    if isinstance(node, str):
        return node
    _require(isinstance(node, dict) and len(node) == 1, "invalid tagged surface node")
    return next(iter(node))


def _constant_unparen(node):
    while _constant_expr_tag(node) == "paren":
        node = node["paren"]["inner"]
    return node


def _constant_evaluated_argument(node):
    node = _constant_unparen(node)
    if _constant_expr_tag(node) == "list":
        return any(_constant_expr_tag(_constant_unparen(child)) not in _CONSTANT_VALUES for child in node["list"]["elems"])
    return _constant_expr_tag(node) not in _CONSTANT_VALUES


def _constant_occurrences(constants, bodies):
    # 定数の初期値に割り当てる上限だけを、ConstantProofSteps.lean と同じ子の番号で引く。
    result = {}
    if not constants:
        return result
    active = set()
    stack = [(path, "block", body["body"]) for path, body in bodies.items()]
    while stack:
        path, kind, node = stack.pop()
        if kind == "end-constant":
            active.remove(node)
            continue
        for suffix, child_kind, child in _constant_children(kind, node):
            stack.append((path + suffix, child_kind, child))
        if kind == "expr" and _constant_expr_tag(node) == "constName":
            name = node["constName"]["name"]
            if name not in constants or name in active:
                raise ValueError(f"unknown or cyclic constant {name}")
            steps, body = constants[name]
            active.add(name)
            result[path] = steps
            stack.append((path, "end-constant", name))
            stack.append((path + (0,), "expr", body))
    return result


def _constant_children(kind, node):
    if kind not in ("expr", "block"):
        suffix = ()
        for item in node:
            tail = 1
            if kind == "evaluated" and not _constant_evaluated_argument(item):
                continue
            if kind in ("all", "evaluated"):
                yield suffix + (0,), "expr", item
            elif kind == "holes":
                if "expr" in item:
                    yield suffix + (0,), "expr", item["expr"]["inner"]
                else:
                    tail = 0  # 穴の唯一の子は残りの列。
            elif kind == "arms":
                arm = item["mk"]
                if arm["guard"] is None:
                    yield suffix + (0,), "block", arm["body"]
                else:
                    yield suffix + (0,), "expr", arm["guard"]
                    yield suffix + (1,), "block", arm["body"]
                    tail = 2
            elif kind == "clauses":
                yield suffix + (0,), "block", item["body"]
            suffix += (tail,)
        return

    tag = _constant_expr_tag(node)
    if isinstance(node, str):
        return
    row = node[tag]
    if kind == "block":
        if tag == "builderBind":
            yield (0,), "block", row["rest"]
        else:
            yield (0,), "expr", row["expr"]
            if "rest" in row:
                yield (1,), "block", row["rest"]
    elif tag in _CONSTANT_INNER:
        yield (0,), "expr", row["inner"]
        if row.get("message") is not None:
            yield (1,), "expr", row["message"]
    elif tag in ("block", "lazyE", "lam"):
        yield (0,), "block", row["body"]
    elif tag in ("builderOp", "conCall", "record", "list", "interpolation"):
        yield (0,), "all", row[{"list": "elems", "interpolation": "es"}.get(tag, "args")]
    elif tag == "recordUpdate":
        yield (0,), "expr", row["base"]
        yield (1,), "all", row["args"]
    elif tag in ("call", "partialCall"):
        callee, args = row["callee"], row["args"]
        def positional(arg, index):
            expr = arg.get("expr", {})
            return "label" in expr and expr["label"] is None and expr["position"] == index
        if (tag == "partialCall" and _constant_expr_tag(callee) == "primName" and not row["names"]
                and 1 <= len(args) <= 2 and all(positional(arg, i) for i, arg in enumerate(args))):
            if len(args) == 2:
                yield (0,), "expr", args[1]["expr"]["inner"]
        elif _constant_expr_tag(callee) in _CONSTANT_DIRECT:
            yield (0,), "evaluated" if tag == "call" else "holes", args
        else:
            yield (0,), "expr", callee
            yield (1,), "all" if tag == "call" else "holes", args
    elif tag == "pipe":
        yield (0,), "expr", row["lhs"]
        rhs = row["rhs"]
        right = _constant_expr_tag(rhs)
        if right == "conCall":
            yield (1,), "all", rhs[right]["args"]
        elif right == "call":
            call = rhs[right]
            callee = call["callee"]
            if _constant_expr_tag(callee) in _CONSTANT_DIRECT:
                yield (1,), "all", call["args"]
            else:
                yield (1,), "expr", callee
                yield (2,), "all", call["args"]
        else:
            yield (1,), "expr", rhs
    elif tag == "partialCon":
        yield (0,), "holes", row["args"]
    elif tag in ("binary", "and", "or"):
        yield (0,), "expr", row["lhs"]
        yield (1,), "expr", row["rhs"]
    elif tag == "listSpread":
        yield (0,), "all", row["before"]
        yield (1,), "expr", row["spread"]
        yield (2,), "all", row["after"]
    elif tag in ("ite", "elseIf", "ifOnly"):
        yield (0,), "expr", row["cond"]
        yield (1,), "block", row["yes"]
        if tag != "ifOnly":
            yield (2,), "block" if tag == "ite" else "expr", row["no"]
    elif tag == "withE":
        yield (0,), "expr", row["bound"]
        yield (1,), "block", row["body"]
    elif tag == "matchE":
        yield (0,), "expr", row["scrutinee"]
        yield (1,), "arms", row["arms"]
    elif tag in ("handleE", "handleFail"):
        yield (0,), "block", row["body"]
        if tag == "handleE":
            yield (1,), "clauses", row["clauses"]
        else:
            yield (1,), "block", row["clause"]


def _constant_limit_at(index, path, root):
    selected = None
    for i in range(root, len(path)):
        if path[i] != 0:
            continue
        prefix = tuple(path[:i])
        if prefix not in index and 26 in prefix[root:]:
            prefix = prefix[:root] + tuple(1 if step == 26 else step for step in prefix[root:])
        if (steps := index.get(prefix)) is not None:
            selected = steps
    return selected


def _corpus_body_limits(item, *, independent=False, stdlib=None):
    """生成入力の利用者本体だけに選択済み上限がある。独立入力の null とは区別する。"""
    constants = _read_constants(item, independent=independent)
    functions = []
    methods = {}
    bodies = {}
    owners = {row["name"]: i for i, row in enumerate(item["impls"])} if stdlib is not None else {}
    if stdlib is not None:
        classes = list(item.get("classes", []))
        refs = stdlib.get("standardRefs", [])
        referenced = {r["keys"][1] for r in refs if r["kind"] == "class"}
        method_aliases = {r["keys"][0]: r["keys"][1] for r in refs if r["kind"] == "method"}
        if referenced or stdlib.get("impls"):
            catalog = _read(formal_root() / "Benitoite/Exchange/standard/catalog.json")
            classes.extend(row for row in catalog["classes"] if row["name"] in referenced)
            catalog_impls = {row["key"]: row for row in catalog["implementations"]}
            for row in stdlib.get("impls", []):
                binding = row["bodyKeys"]
                methods_in_impl = catalog_impls[binding["implementation"]]["methods"]
                _require(len(binding["methods"]) == len(methods_in_impl), "standard method count differs")
                method_aliases.update((source, name) for (source, _), (name, _) in
                                      zip(binding["methods"], methods_in_impl))
        method_order = list(dict.fromkeys(method["name"] for cls in classes for method in cls["methods"]))
    for definition in item["definitions"]:
        scope = definition["scope"]
        _require(set(scope) in ({"inScope"}, {"accessor"}, {"outOfScope"}),
                 "invalid generated definition scope")
        if "inScope" in scope:
            surface = scope["inScope"]["surface"]
            _require("effectiveProofSteps" in surface, "missing effectiveProofSteps in generated corpus")
            selected = surface["effectiveProofSteps"]
            explicit = surface["header"]["proofSteps"]
            owner, method = surface["implementation"], surface["method"]
            if owner is not None and method is None:
                _require(selected is None and explicit is None, "superclass unit has a proof step limit")
            else:
                _require(owner is not None or method is None, "method body lacks implementation")
                _require((independent and selected is None) or (_nat(selected) and 0 < selected <= 2**64 - 1),
                         "generated body requires positive effectiveProofSteps")
                _require(explicit is None or (_nat(explicit) and explicit == selected),
                         "header.proofSteps differs from effectiveProofSteps")
                if owner is None:
                    bodies[(0, len(functions), 1)] = surface
                    functions.append(selected)
                elif stdlib is not None:
                    method = method_aliases.get(method, method)
                    _require(owner in owners and method in method_order, "invalid method body path")
                    position = owners[owner], method_order.index(method)
                    _require(position not in methods, "duplicate method body path")
                    methods[position] = selected
                    bodies[(1, position[0], 1, position[1])] = surface
    return functions, len(item["impls"]), methods, _constant_occurrences(constants, bodies) if stdlib is not None else {}


def _check_query_limits(rows, multiplier, body_limits, inherited):
    functions, implementations, methods, constants = body_limits
    for row in rows:
        path = row["path"]
        _require(isinstance(path, list) and all(_nat(i) and i <= 2**32 - 1 for i in path)
                 and ((len(path) >= 4 and path[0] == 0) or (len(path) >= 5 and path[0] == 1))
                 and path[2] == 1, "invalid proof body path")
        production, comparison = row["productionLimit"], row["comparisonLimit"]
        _require(_nat(production) and 0 < production <= 2**64 - 1 and _nat(comparison),
                 "invalid query step limit")
        if path[0] == 0 and path[1] < len(functions):
            root, selected = 3, functions[path[1]]
        elif path[0] == 1 and (path[1], path[3]) in methods:
            root, selected = 4, methods[path[1], path[3]]
        else:
            root, selected = None, None
        if root is not None:
            constant = _constant_limit_at(constants, path, root)
            expected = constant if constant is not None else inherited if selected is None else selected
            _require(production == expected, "query production limit differs from the limit at the proof path")
        # 固定本体は利用者の本体の後に加わる。応答器はカタログから正規化した
        # 鍵を引き、メソッドの所有者と固定本体の位置まで照合する
        # （設計書 07-04「Exchange format versions」）。
        standard = path[1] >= (len(functions) if path[0] == 0 else implementations)
        fixed = standard and production == comparison == 40960
        ordinary = comparison == min(production * multiplier, 2**64 - 1)
        _require(fixed or (ordinary and (path[0] == 1 or not standard)),
                 "query comparison limit differs")

def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _query_identity(row):
    return tuple(row["path"]), row["index"], _canonical(row["candidate"])


def _query_context(row):
    return _canonical({field: row[field] for field in
                       ("premises", "goal", "sorts", "productionLimit", "comparisonLimit")})


def _execute(directory, key, argv, timeout, children, *, phase=None, round_=None,
             cwd=None, env=None, memory=None, repos=None):
    from time import monotonic_ns

    repos = resolve_roots(environ=env) if repos is None else repos
    env = _child_environment(repos, environ=env)
    log = directory / f"command-{len(children):04d}.log"
    launcher, cwd = lake_launch(argv, cwd, env, repos.formal)
    # 上限の種類は起動の名前から決める。台本の段は _run_gate が memory="script" を渡す。
    kind = memory or _memory_kind(argv)
    limit = None if kind is None else _MEMORY_LIMITS[kind]["value"]
    started = monotonic_ns()
    peak, stop = None, None
    _RESOURCE_USE.child_exit = None
    with log.open("wb") as stream:
        try:
            (code, signal, timed_out), peak, stop = _run_child(launcher, cwd, env, stream, timeout, limit)
        except OSError as error:
            stream.write(str(error).encode())
            code, signal, timed_out = 2, None, False
        if stop is not None:
            # 止めた理由を子の記録（部分の資料の .log）に残す。.log は結果の比較から外れる（_compare_ignored）。
            stream.write(f"\nformal plan: {stop}\n".encode())
    # 子のstdout（成功時はJSONの場合もある）と失敗時の最終markerはそのまま保つ。
    # 副次の.logも全artifactのbytes/SHAへ含まれ、結果の意味比較からは既存規則で除かれる。
    _write(log.with_name(log.stem + ".outcome.log"),
           dict(version=1, osExit=_RESOURCE_USE.child_exit,
                monitorExit=dict(code=code, signal=signal, timedOut=timed_out), reason=stop))
    exit_status = _ExitStatus(code=code, signal=signal, timedOut=timed_out)
    label = " ".join(Path(str(arg)).name for arg in (argv[:3] if kind == "script" else argv[:1]))
    exit_status.memory_stop = None if stop is None else f"{label} {stop}"
    launches = getattr(_RESOURCE_USE, "launches", None)
    if launches is not None:
        launches.append(dict(limit=limit, peak=peak))
    children.append(dict(key=key, argv=list(map(str, argv)), exit=exit_status, wallNanos=monotonic_ns() - started,
                         artifact=_reference(directory, log),
                         proofExchange=None if phase is None else dict(round=round_, phase=phase)))
    return exit_status


class _ExitStatus(dict):
    """子の終了の形（{code, signal, timedOut}）。メモリの見張りか上限で止めた子は、理由を memory_stop に持つ。

    記録には dict として書くので形は変わらない。失敗の理由の文（f"{status}"）と _exit の報告に、止めた理由を
    添えるためだけに使う。
    """

    memory_stop = None

    def __str__(self):
        text = dict.__repr__(self)
        return text if self.memory_stop is None else f"{text} ({self.memory_stop})"


# 部分（_run_plan）が起動した子の上限と最大常駐量。run-worker は部分をスレッドで並行に走らせ、一つの部分は
# 一つのスレッドの中で子を順に起動するので、スレッドごとに持つ。
_RESOURCE_USE = threading.local()
# 名前で上限を選ぶ子は、応答器と Lean の比較の実行ファイル（_LEAN_EXECUTABLES の七つ）である。中で応答器と
# Lean を起動する Python の台本の段は、台本と子の全体に上限を付ける（_script_memory_stage）。Lake と Cargo、
# 応答器と Lean を起動しない台本には付けない。Lean のビルドと lake env lean は計画の leanArgs（-M）で抑える
# （設計書 07-03「Recording and citing results」）。
_MEMORY_KINDS = {"answer_proof_queries": "answerer",
                 **{name: "lean" for name in ("desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff",
                                              "surfaceCheck", "surfaceCheckAll", "intervalDiff")}}
# macOS の見張りが子と子孫の常駐量を読む間隔（秒）。
_WATCH_SECONDS = 0.25
# 上限の scope の中で起動した子に渡す印。中の実行器（台本が formal_plan を読んで起動する子）は、scope を
# 入れ子に作らず（systemd-run は scope の中から別の scope を作ると子を外の cgroup から出す）、外の cgroup に
# 残したまま自分の上限を見張りで守る。
_SCOPE_ENV = "BENITOITE_FORMAL_MEMORY_SCOPE"
# 打ち切り後に同じ利用者の別の実行を数えないよう、起動したプロセスごとの接頭辞を付ける
# （設計書 07-03「Recording and citing results」）。
_SCOPE_PREFIX = f"benitoite-formal-{os.getpid()}-{uuid.uuid4().hex}-"


def _memory_kind(argv):
    return _MEMORY_KINDS.get(Path(str(argv[0])).name)


def _script_memory_stage(stage, spec):
    """段が、中で応答器か Lean の比較の実行ファイルを起動する Python の台本か。段の道具の宣言から決める。"""
    return spec.argv[0] == "python3" and bool(_command_tools(stage, spec) & _MEMORY_KINDS.keys())


def _start_resource_use():
    """この部分の子の記録を始める。部分の始めに呼び、前の部分の記録を捨てる。"""
    _RESOURCE_USE.launches = []
    return _RESOURCE_USE.launches


def _memory_fields(launches):
    """部分の環境の memoryLimitBytes・peakRssBytes。測れた最大値と、その子に付けた上限を返す。

    部分 JSON v1 の形を変えずに一組で書くため、子ごとの値は持たない。同じ最大の子が複数あれば、大きい上限を採る。
    測れた子が無ければ、最大の上限だけを残す。上限も無ければ両方 null である。
    """
    measured = [row for row in launches if row["peak"] is not None]
    if not measured:
        return dict(memoryLimitBytes=max((row["limit"] for row in launches if row["limit"] is not None),
                                         default=None), peakRssBytes=None)
    top = max(measured, key=lambda row: (row["peak"], -1 if row["limit"] is None else row["limit"]))
    return dict(memoryLimitBytes=top["limit"], peakRssBytes=top["peak"])


_SYSTEMD_PROBE = {}


def _systemd_scope_error():
    """systemd-run --user --scope に MemoryMax を付けて起動できなければ、その理由。プロセスで一度だけ試す。"""
    import subprocess

    if "result" not in _SYSTEMD_PROBE:
        unit = f"{_SCOPE_PREFIX}probe-{uuid.uuid4().hex}.scope"
        try:
            probe = subprocess.run(["systemd-run", "--user", "--scope", "--quiet", f"--unit={unit}",
                                    "-p", f"MemoryMax={_MEMORY_LIMITS['answerer']['value']}",
                                    "-p", "MemorySwapMax=0", "-p", "OOMPolicy=stop", "--", "true"],
                                   capture_output=True, text=True)
            _SYSTEMD_PROBE["result"] = (None if probe.returncode == 0 else
                                        f"exit {probe.returncode}: {probe.stderr.strip()}")
        except OSError as error:
            _SYSTEMD_PROBE["result"] = str(error)
    return _SYSTEMD_PROBE["result"]


def _scope_result(unit):
    """終わった scope の Result（上限で止めたなら oom-kill）。

    失敗した scope は既定の CollectMode=inactive では残るので（systemd.unit(5)）、読んだ後に reset-failed で消す。
    """
    import subprocess

    shown = subprocess.run(["systemctl", "--user", "show", "--property=Result", "--value", unit],
                           capture_output=True, text=True)
    subprocess.run(["systemctl", "--user", "reset-failed", unit], capture_output=True)
    return shown.stdout.strip() if shown.returncode == 0 else None


def _read_memory_peak(path):
    try:
        text = path.read_text(encoding="ascii").strip()
        return int(text) if text.isdecimal() else None
    except (OSError, ValueError):
        return None


def _scope_group_peak(unit, group):
    path = PurePosixPath(group)
    if not path.is_absolute() or path.name != unit or ".." in path.parts:
        return None
    return _read_memory_peak(Path("/sys/fs/cgroup", *path.parts[1:], "memory.peak"))


def _scope_child(unit, evidence, argv):
    """scope 内で命令を待ち、scope が空になって消える前に最大使用量を書く。"""
    import signal
    import subprocess

    def record_peak():
        peak = None
        try:
            for line in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
                if line.startswith("0::"):
                    peak = _scope_group_peak(unit, line[3:])
                    break
            temporary = evidence.with_suffix(".tmp")
            temporary.write_text("" if peak is None else str(peak), encoding="ascii")
            temporary.replace(evidence)
        except (OSError, ValueError):
            pass

    def terminate(number):
        # 待っていた命令の signal 終了を終了番号に変えない（設計書 07-03「Recording and citing results」）。
        if number not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(number, signal.SIG_DFL)
        os.kill(os.getpid(), number)

    def on_stop(number, _frame):
        # OOMPolicy=stop で書き手も止まるときは、scope が消える前に読む（設計書 07-03「Recording and citing results」）。
        signal.signal(number, signal.SIG_IGN)
        record_peak()
        terminate(number)

    signal.signal(signal.SIGTERM, on_stop)
    try:
        code = subprocess.run(argv).returncode
    except OSError as error:
        print(error, file=sys.stderr)
        code = 1
    record_peak()
    if code < 0:
        terminate(-code)
    return code


def _scope_peak(unit, evidence):
    import subprocess

    if evidence.exists():
        return _read_memory_peak(evidence)
    # scope の OOM 等で記録するプロセスも止まった場合は、scope が残っている間だけ読める。
    # 読めなかったときは ru_maxrss や途中の値で穴を埋めない（設計書 07-03「Recording and citing results」）。
    try:
        shown = subprocess.run(["systemctl", "--user", "show", "--property=ControlGroup", "--value", unit],
                               capture_output=True, text=True)
    except OSError:
        return None
    return _scope_group_peak(unit, shown.stdout.strip()) if shown.returncode == 0 else None


def _process_tree(root):
    """root とその子孫の (PID, 常駐量のバイト数)。ps の rss は 1,024 バイト単位である（ps(1)）。

    台本が別のセッションで起動した子もグループの外に出るので、親子の関係で辿る。
    列挙の失敗を常駐量 0 として扱うと上限を検査できない（設計書 07-04「Connecting to full comparison including interval analysis」）。
    """
    import subprocess

    listed = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True, text=True)
    if listed.returncode != 0:
        raise OSError(f"ps exit {listed.returncode}: {listed.stderr.strip()}")
    rows = {}
    for line in listed.stdout.splitlines():
        fields = line.split()
        if len(fields) != 3 or not all(field.isascii() and field.isdecimal() for field in fields):
            raise OSError("invalid ps process row")
        rows[int(fields[0])] = (int(fields[1]), int(fields[2]) * 1024)
    tree, pending = {}, [root]
    while pending:
        pid = pending.pop()
        if pid in rows and pid not in tree:
            tree[pid] = rows[pid][1]
            pending.extend(child for child, (parent, _) in rows.items() if parent == pid)
    return tree


def _kill_tree(root):
    """起動時に作った子のグループと、その木から見つけたグループを止める。

    親を先に殺すと子孫が木から外れるので、新しく見つけたグループは SIGSTOP で止めてから木を読み直す。
    列挙できなくなっても、起動時に作ったグループと停止処理で止めたグループは回収する。見張り時の PID は
    再利用されているおそれがあるので使わない（設計書 07-04「Connecting to full comparison including interval analysis」）。
    """
    import signal as signals

    def signal_group(group, signal):
        try:
            os.killpg(group, signal)
            return True
        except (ProcessLookupError, PermissionError):
            # macOS はゾンビだけのグループへの送信を EPERM で断る。
            return False

    stopped = set()
    caller_group = os.getpgrp()
    for _ in range(16):
        try:
            tree = _process_tree(root)
        except (OSError, UnicodeError):
            break
        count = len(stopped)
        for pid in tree:
            try:
                group = os.getpgid(pid)
            except (ProcessLookupError, PermissionError):
                continue
            if group != caller_group and group not in stopped and signal_group(group, signals.SIGSTOP):
                stopped.add(group)
        if len(stopped) == count:
            break
    for group in stopped - {root}:
        signal_group(group, signals.SIGKILL)
    signal_group(root, signals.SIGKILL)


def _run_child(launcher, cwd, env, stream, timeout, limit, *, method=None):
    """子を起動して待ち、((code, signal, timedOut), メモリの最大値か None, 見張りで止めた理由か None) を返す。

    上限を付ける子は、Linux では systemd-run の scope の下で起動し、scope の memory.peak を読む。
    macOS と、外の scope の中（_SCOPE_ENV）では、子と子孫の常駐量の和を ps で見張る。記録には macOS だけ
    wait4 の ru_maxrss（バイト）を使う（設計書 07-03「Recording and citing results」）。
    method は自己検査が見張りを Linux でも試すためだけに渡す。
    """
    import tempfile

    if limit is not None and method is None:
        inside = (os.environ if env is None else env).get(_SCOPE_ENV)
        method = "cgroup" if sys.platform.startswith("linux") and not inside else "watch"
    if method != "cgroup":
        return _wait_child(launcher, cwd, env, stream, timeout, limit, method)
    error = _systemd_scope_error()
    _require(error is None, f"systemd-run --user --scope cannot apply the memory limit: {error}")
    unit = f"{_SCOPE_PREFIX}{uuid.uuid4().hex}.scope"
    with tempfile.TemporaryDirectory(prefix="formal-scope-") as temporary:
        evidence = Path(temporary).resolve() / "memory.peak"
        launcher = ["systemd-run", "--user", "--scope", "--quiet", f"--unit={unit}", "-p", f"MemoryMax={limit}",
                    "-p", "MemorySwapMax=0", "-p", "OOMPolicy=stop", "--",
                    sys.executable, "-B", Path(__file__).resolve(), "_scope-child", unit, evidence, *launcher]
        env = dict(os.environ if env is None else env, **{_SCOPE_ENV: "1"})
        return _wait_child(launcher, cwd, env, stream, timeout, limit, method, unit=unit, evidence=evidence)


class _ChildWaiter:
    """OS通知を使い、単独の所有者だけがwait4で回収する。通知APIがなければ短くpollする。"""

    def __init__(self, pid):
        self.pid, self.result, self.fd, self.queue = pid, None, None, None

    def open(self):
        import errno
        import select

        try:
            if sys.platform.startswith("linux") and hasattr(os, "pidfd_open"):
                self.fd = os.pidfd_open(self.pid)
            elif sys.platform == "darwin" and hasattr(select, "kqueue"):
                self.queue = select.kqueue()
                if not self._poll():
                    event = select.kevent(self.pid, filter=select.KQ_FILTER_PROC,
                                          flags=select.KQ_EV_ADD | select.KQ_EV_ONESHOT,
                                          fflags=select.KQ_NOTE_EXIT)
                    try:
                        self.queue.control([event], 0, 0)
                    except OSError as error:
                        if error.errno != errno.ESRCH:
                            raise
                        # 登録前に終了処理へ入った、自分の未reapの子だけを待つ。
                        self.result = os.wait4(self.pid, 0)
                    if self.result is None:
                        self._poll()
        except (OSError, AttributeError, NotImplementedError):
            # pidfdのないkernelや権限、kqueue不可を新しい必須条件にしない。
            self.close()

    def _poll(self):
        result = os.wait4(self.pid, os.WNOHANG)
        if result[0]:
            self.result = result
        return self.result is not None

    def ready(self, timeout):
        import select
        from math import ceil
        from time import monotonic, sleep

        if self.result is not None:
            return True
        try:
            if self.fd is not None:
                # select.selectのFD_SETSIZEを超えるpidfdも扱う。
                polling = select.poll()
                polling.register(self.fd, select.POLLIN)
                events = polling.poll(ceil(timeout * 1000))
                if any(flags & select.POLLNVAL for _, flags in events):
                    raise OSError("invalid pidfd while waiting for child exit")
                return bool(events)
            if self.queue is not None:
                if self._poll():
                    return True
                events = self.queue.control([], 1, timeout)
                if events:
                    if events[0].flags & select.KQ_EV_ERROR:
                        raise OSError(events[0].data, "kqueue child exit notification failed")
                    self.result = os.wait4(self.pid, 0)
                    return True
                return self._poll()
        except (OSError, AttributeError, NotImplementedError):
            self.close()
        # 公開のwait4(WNOHANG)によるfallback。短命子に250msの固定待機を足さない。
        deadline, delay = monotonic() + timeout, 0.001
        while not self._poll():
            remaining = deadline - monotonic()
            if remaining <= 0:
                return False
            sleep(min(remaining, delay))
            delay = min(delay * 2, 0.01)
        return True

    def reap(self):
        if self.result is None:
            self.result = os.wait4(self.pid, 0)
        return self.result

    def close(self):
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None
        if self.queue is not None:
            self.queue.close()
            self.queue = None


def _wait_child(launcher, cwd, env, stream, timeout, limit, method, *, unit=None, evidence=None):
    import subprocess
    from time import monotonic

    process = subprocess.Popen(launcher, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                               start_new_session=True)
    waiter = None
    deadline = monotonic() + timeout
    timed_out, watched = False, False
    watch_error, wait_error = None, None

    def kill():
        # Macの単独wait4が既に回収した根には、PID再利用後の信号を送らない。
        if waiter is not None and waiter.result is not None:
            return
        if unit is not None:
            subprocess.run(["systemctl", "--user", "kill", "--signal=SIGKILL", unit], capture_output=True)
        _kill_tree(process.pid)

    try:
        waiter = _ChildWaiter(process.pid)
        waiter.open()
        while not waiter.ready(0):
            remaining = deadline - monotonic()
            if remaining <= 0:
                timed_out = True
                kill()
                break
            if waiter.ready(min(remaining, _WATCH_SECONDS) if method == "watch" else remaining):
                break
            if method == "watch":
                try:
                    sample = _process_tree(process.pid)
                except (OSError, UnicodeError) as error:
                    # ps自体の故障は、直後に子が終了しても監視失敗として残す。
                    watch_error = str(error)
                    if not waiter.ready(0):
                        kill()
                    break
                if process.pid not in sample:
                    # 正常なpsから根が消えた場合だけ、OSで子の終了を確かめる。
                    if waiter.ready(0):
                        break
                    watch_error = "child is missing from the ps process list"
                    kill()
                    break
                if sum(sample.values()) > limit:
                    watched = True
                    kill()
                    break
    except (OSError, UnicodeError) as error:
        # 待機の初期化/回収の異常を、RSSの列挙失敗には分類しない。
        wait_error = str(error)
        kill()
    except BaseException:
        kill()
        raise
    finally:
        try:
            _, status, usage = waiter.reap() if waiter is not None else os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if waiter is not None:
                waiter.close()
    returncode = os.waitstatus_to_exitcode(status)
    # Popen が同じ子をもう一度待たないように、終了を写す。
    process.returncode = returncode
    peak = _scope_peak(unit, evidence) if unit is not None else usage.ru_maxrss if sys.platform == "darwin" else None
    code, signal = (None, -returncode) if returncode < 0 else (returncode, None)
    _RESOURCE_USE.child_exit = dict(code=code, signal=signal)
    if timed_out:
        # 打ち切った子の終了は、これまでどおり code・signal を持たない形にする（_exit・_budget_whole_row）。
        code, signal = None, None
    stopped = watched
    # 台本の段では OOM killer が子孫だけを止め、台本が失敗の番号で終わることもあるので、0 以外では必ず読む。
    # 打ち切りで止めた scope も失敗の状態で残るので、読んで reset-failed で消す（_scope_result）。
    if method == "cgroup" and (timed_out or code != 0):
        result = _scope_result(unit)
        stopped = not timed_out and result == "oom-kill"
    stop = None
    if wait_error is not None:
        if signal is None:
            code = 2
        stop = f"child exit wait failed: {wait_error}"
    elif watch_error is not None:
        # 使用量は分からないので、上限超過とも子の成功とも扱わない（設計書 07-04「Connecting to full comparison including interval analysis」）。
        if signal is None:
            code = 2
        stop = f"process-tree RSS watch failed: {watch_error}"
    elif stopped and not timed_out:
        how = "systemd-run MemoryMax" if method == "cgroup" else "process-tree RSS watch"
        measured = f"peak RSS {peak} bytes" if peak is not None else "peak unavailable"
        stop = f"stopped at the memory limit of {limit} bytes ({how}); {measured}"
    return (code, signal, timed_out), peak, stop


def _index(path):
    document = _read(path)
    _fields(document, "version runs", "proof index")
    _require(type(document["version"]) is int and document["version"] == 1,
             "proof index version differs")
    result = {}
    for run in document["runs"]:
        _fields(run, "basis rounds", "proof index run")
        tag = _canonical(run["basis"]["entry"])
        _require(tag not in result, "duplicate proof index entry")
        result[tag] = run["basis"], run["rounds"]
    return result


def _proof_reports(raw, key, batch):
    if not batch:
        _require((raw["group"], raw["input"]) == _input_key(key), "surfaceCheck report input differs")
        _require(raw["definition"] is None, "surfaceCheck report is for one definition")
        return {_canonical(_ORIGINAL): raw["proofExchange"]}
    _require(raw["version"] == 2 and raw["inputKeys"] == [key], "batch report version or keys differ")
    _require(len(raw["inputOutcomes"]) == 1 and raw["inputOutcomes"][0]["status"] == "checked",
             "batch did not check the input")
    _require(raw["preparationErrors"] == [] and raw["tailMatchAgrees"] is True,
             "batch preparation or tail-match comparison failed")
    _require(raw["outcomes"], "batch report has zero outcomes")
    exchanges = {}
    for row in raw["outcomes"]:
        if "proofExchange" in row:
            report = row["proofExchange"]
            tag = _canonical(report["basis"]["entry"])
            _require(tag not in exchanges, "duplicate batch proof entry")
            exchanges[tag] = report
    return exchanges


def _proof_assessment(history, answered, report, reason, *, p1):
    needed = set()
    variants = defaultdict(lambda: defaultdict(set))
    responses = report.get("responses", [])
    borrowed = [row["query"] for row in responses if row["round"] == 0]
    for query in [*history, *borrowed]:
        identity, context = _query_identity(query), _query_context(query)
        needed.add((identity, context))
        variants[identity[:2]][identity[2]].add(context)

    def identities(rows):
        return {(_query_identity(row["query"]), _query_context(row["query"])) for row in rows}

    states = {status: identities([r for r in responses if r["status"] == status])
              for status in ("used", "unused", "undetermined")}
    rejected = report["rejectedCertificates"] if "rejectedCertificates" in report else []
    above = report["aboveProductionLimit"] if "aboveProductionLimit" in report else []
    exceeded = report["comparisonLimitExceeded"] if "comparisonLimitExceeded" in report else []
    proved = {key for key, status, _, _ in answered if status == "proved"} | set().union(*states.values())
    unresolved = identities([r for r in report["observations"] if
                             "query" in r and r["status"] == "required" and r["obligation"] == "required"])
    above_limit = {key for key, _, used, limit in answered if used is not None and used > limit}
    exhausted = {key for key, status, _, _ in answered if status == "comparisonStepsExhausted"}
    return dict(status="complete" if reason is None else "failed", needed=len(needed),
                proved=len(proved), **{name: len(rows) for name, rows in states.items()},
                unresolved=len(unresolved) if reason is not None else 0,
                rejectedCertificates=len(identities(rejected)),
                candidateKeyVariants=sum(len(candidates) > 1 and len(set().union(*candidates.values())) > 1
                                         for candidates in variants.values()),
                aboveProductionLimit=len(identities(above) | above_limit),
                comparisonLimitExceeded=len(identities(exceeded) | exhausted),
                reason=reason, p1Candidate=p1 and reason is not None)


def _strict_result_status(result):
    if isinstance(result, dict) and result.get("ok") is True and result.keys() == {"ok"}:
        return "accepted"
    _require(isinstance(result, dict) and result.get("ok") is False, "invalid strict program verdict")
    if "cover" in result:
        _require(isinstance(result["cover"], dict), "invalid strict cover verdict")
        return "rejected"
    error = result["error"]
    _require(isinstance(error, dict) and error.keys() in ({"path", "reason"}, {"path", "reason", "kind"})
             and isinstance(error["path"], list) and all(map(_nat, error["path"])) and _string(error["reason"])
             and error.get("kind") in (None, "unknown"), "invalid strict typing verdict")
    return "unknown" if error.get("kind") == "unknown" else "rejected"


def _strict_terminal_rejection(result, reason, round_):
    # 再検査で確定した拒否を途中停止と区別する。停止理由だけでなく、型付けの判定も拒否でなければならない
    # （設計書 07-04「Connecting to full comparison including interval analysis」）。
    return _strict_result_status(result) == "rejected" and (
        ("cover" in result and _string(reason) and reason.startswith("required check failed at "))
        or (round_ == 0 and reason == "strict entry failed and the walk produced no external query")
        or (round_ > 0 and reason in ("no progress: no new or changed pending query",
                                     "repeated certificate query state", "rejectedCertificates")))


def _proof_cycle(directory, key, files, config, executable, solver, children, *,
                 batch=False, original=(), independent=False):
    """一入力の二つの入口で、同一の交換資料を使って各回を実行する。"""
    directory.mkdir()
    timeout = config["timeoutSeconds"]["namedPerInput"]["value"]
    proof = config["proofExchange"]
    multiplier = proof["proofMultiplier"]
    steps = config["proofSteps"]["value"]
    hashes = {f"{name}Sha256": digest(file)
              for name, file in zip(("corpus", "builtins", "stdlib"), files)}
    corpus = _exchange_version(files[0], "corpus", config)
    item, = (row for row in corpus["inputs"] if (row["group"], row["name"]) == _input_key(key))
    body_limits = _corpus_body_limits(item, independent=independent, stdlib=_query_stdlib(files[2], key))
    argv = [executable, *files]
    if not batch:
        argv += list(_input_key(key))
    flags = ["--proof-multiplier", str(multiplier), "--proof-steps", str(steps)]
    histories = defaultdict(list)
    answered = defaultdict(list)
    seen = defaultdict(set)
    answer_runs = {}
    rounds = defaultdict(list)
    exchanges = {}
    raw, final, failure = None, None, None
    original_contexts = set()
    for run in original:
        for r in run["rounds"]:
            for row in _read(r["queries"])["queryRows"]:
                original_contexts.add((_query_identity(row), _query_context(row)))

    def check_basis(basis):
        _require(basis["key"] == dict(key, kind="program", name=None), "proof basis input key differs")
        _require(all(basis[field] == expected for field, expected in hashes.items()), "proof basis SHA-256 differs")
        _require(basis["proofSteps"] == dict(value=steps, source="--proof-steps")
                 and basis["proofMultiplier"] == multiplier, "proof basis limit differs")

    def answer_index(path):
        runs = [*original, *answer_runs.values()]
        # 未変換入口への参照もバッチの索引を基準とする。
        index = []
        for run in runs:
            refs = []
            for row in run["rounds"]:
                refs.append(dict(round=row["round"], **{
                    role: _reference(path.parent, row[role]) for role in ("queries", "responses")}))
            index.append(dict(basis=run["basis"], rounds=refs))
        _write(path, dict(version=1, runs=index))

    # 二つの入口の資料を兄弟ディレクトリに置き、索引を共通の親に置く。
    for n in range(proof["maxRounds"] + 1):
        queries = directory / f"queries-{n}"
        certs = directory / f"certificates-{n}"
        report_path = directory / f"report-{n}.json"
        cmd = [*argv, report_path]
        if n or original:
            index = directory.parent / f"{directory.name}-answers-{n}.json"
            answer_index(index)
            cmd += ["--read-answers", index]
        cmd += ["--write-queries", queries]
        if n or original:
            cmd += ["--write-certificates", certs]
        status = _execute(directory.parent, key, [*cmd, *flags], timeout, children,
                          phase="queries" if n == 0 else "recheck", round_=n)
        final = _reference(directory.parent, report_path) if report_path.is_file() else None
        exchanges = {}
        raw = None
        try:
            raw = _read(report_path) if report_path.is_file() else None
            _require(status["code"] in (0, 1) and report_path.is_file(),
                     f"{executable.name} {status}; see {children[-1]['artifact']['path']}")
            exchanges = _proof_reports(raw, key, batch)
            terminal_rejection = False
            for entry in exchanges.values():
                check_basis(entry["basis"])
                _require(entry["stage"] in ("collected", "rechecked", "failed"), "invalid proof exchange stage")
                terminal_rejection = (not batch and status["code"] == 1 and entry["stage"] == "failed"
                                      and _strict_terminal_rejection(raw["result"], entry["reason"], n))
                if not terminal_rejection:
                    _require(entry["stage"] != "failed", str(entry["reason"]))
                    _require(entry["reason"] is None, f"unexpected proof exchange reason: {entry['reason']}")
                if "responses" in entry:
                    for response in entry["responses"]:
                        if response["round"] == 0:
                            query = response["query"]
                            _require(batch and (_query_identity(query), _query_context(query)) in original_contexts,
                                     "reused proof response has a different original context")
            query_index = _index(queries / "index.json")
            certificate_index = _index(certs / "index.json") if n or original else {}
            _require(query_index.keys() == exchanges.keys(), "proof report and query index entries differ")
            if n or original:
                _require(certificate_index.keys() == exchanges.keys(), "certificate index entries differ")

            pending = []
            for tag, (basis, requested) in query_index.items():
                report = exchanges[tag]
                _require(report["basis"] == basis, "proof report and query index bases differ")
                if tag in certificate_index:
                    certificate_basis, snapshots = certificate_index[tag]
                    _require(certificate_basis == basis and len(snapshots) == 1
                             and snapshots[0]["round"] == report["round"], "certificate index round differs")
                    _artifact(certs, snapshots[0]["certificates"])
                    recorded = _reference(directory.parent, certs / snapshots[0]["certificates"]["path"])
                    if rounds[tag]:
                        rounds[tag][-1].update(certificates=recorded, recheck=final)
                _require(len(requested) <= 1, "more than one pending round for one entry")
                next_round = requested[0]["round"] if requested else None
                # 初回の単独入口は nextRound を出さない契約である。
                if batch or n:
                    _require(report["nextRound"] == next_round, "nextRound and query index differ")
                elif "nextRound" in report:
                    _require(report["nextRound"] == next_round, "nextRound and query index differ")

                if requested:
                    request = requested[0]
                    _require(next_round == len(rounds[tag]) + 1
                             and (report["stage"] == "collected" or terminal_rejection),
                             "pending proof round or stage differs")
                    qref = request["queries"]
                    _artifact(queries, qref)
                    query = queries / qref["path"]
                    qdoc = _exchange_version(query, "proofQueries", config)
                    _require(qdoc["basis"] == basis and qdoc["round"] == next_round, "query basis or round differs")
                    rows = qdoc["queryRows"]
                    keys = _unique(rows, _query_identity, "proof queries")
                    states = {(identity, _query_context(row)) for identity, row in keys.items()}
                    _check_query_limits(rows, multiplier, body_limits, steps)
                    # 単独入口の初回は必須の判定で拒否しても照会を書き出すが、応答を待たずに交換を終える
                    # （設計書 07-04「Connecting to full comparison including interval analysis」）。
                    initial_cover_rejection = (terminal_rejection and n == 0 and "cover" in raw["result"]
                                               and "nextRound" not in report)
                    if states and not initial_cover_rejection:
                        _require(not terminal_rejection, str(report["reason"]))
                        _require(states - seen[tag], "proof exchange made no progress")
                        seen[tag].update(states)
                        histories[tag].extend(rows)
                        pending.append((tag, basis, next_round, query))
                    else:
                        _require(not batch and n == 0 and (terminal_rejection or raw["result"] == {"ok": True}),
                                 "requested empty proof round")
                        rounds[tag].append(dict(round=0, issued=None, queries=_reference(directory.parent, query),
                                                responses=None, certificates=None, recheck=final))
                else:
                    _require(report["stage"] == "rechecked" or (n == 0 and not original) or terminal_rejection,
                             "final proof exchange did not recheck")
                    if n == 0:
                        rounds[tag].append(dict(round=0, issued=None, queries=None, responses=None, certificates=None,
                                                recheck=final))
            if not pending:
                if terminal_rejection:
                    # 途中の判定を終端としないため、初回は照会文書、再検査では応答した回の証明書索引を要する
                    # （設計書 07-04「Connecting to full comparison including interval analysis」）。
                    if n == 0:
                        _require(any(row["queries"] is not None for row in rounds[_canonical(_ORIGINAL)]),
                                 "terminal rejection lacks the initial query document")
                    else:
                        _require(exchanges[_canonical(_ORIGINAL)]["round"] == n, "terminal recheck round differs")
                    break
                _require(status["code"] == 0, "surface entry exited unsuccessfully")
                if not batch:
                    _require(raw["result"] == {"ok": True}, f"strict entry: {raw['result']}")
                else:
                    _require(raw["counts"]["mismatched"] == 0,
                             f"batch mismatches: {raw['counts']['mismatched']}")
                break
            _require(status["code"] == 0, "pending proof requests with unsuccessful exit")

            for number, (tag, basis, round_, query) in enumerate(pending):
                response = directory / f"response-{n}-{number}.json"
                record = dict(round=round_, issued=final, queries=_reference(directory.parent, query), responses=None,
                              certificates=None, recheck=None)
                rounds[tag].append(record)
                if n < proof["maxRounds"]:
                    status = _execute(directory.parent, key, [solver, *files, query, response], timeout, children,
                                      phase="answer", round_=round_)
                    _require(status["code"] == 0 and response.is_file(),
                             f"{solver.name} {status}; see {children[-1]['artifact']['path']}")
                    record["responses"] = _reference(directory.parent, response)
                    answered[tag].extend(_validate_response(response, config, query, basis, round_))
                    run = answer_runs.setdefault(tag, dict(basis=basis, rounds=[]))
                    run["rounds"].append(dict(round=round_, queries=query, responses=response))
            _require(n < proof["maxRounds"], "proof response round limit reached")
        except (ValueError, KeyError, TypeError, OSError) as error:
            failure = str(error)
            break

    results = []
    entries = list(dict.fromkeys([*exchanges, *rounds]))
    if not entries and not batch:
        entries = [_canonical(_ORIGINAL)]
    for tag in entries:
        exchange = exchanges[tag] if tag in exchanges else {"observations": []}
        if tag in rounds and rounds[tag] and rounds[tag][-1]["recheck"] is None and n:
            rounds[tag][-1]["recheck"] = final
        results.append(dict(key=key, entry=json.loads(tag), rounds=rounds[tag], final=final,
                            assessment=_proof_assessment(histories[tag], answered[tag], exchange, failure, p1=not batch)))
    return results, list(answer_runs.values()), raw, failure


_COMPARISON_STOP_REASONS = ("comparisonStepsExhausted", "stepsExhausted", "the step limit was exhausted")
_OPTIONAL_PROOF_OBLIGATIONS = {"branchFact", "andSubtype", "andFalse", "join"}


def _valid_comparison_stop(answer, limit):
    # 後始末の予約が必要なため、上限の 1 手前も許す。証明書付きの超過は例外にしない（設計書 07-04「Properties proved」）。
    used = answer["usedOperations"]
    return (answer["status"] == "stopped" and answer["reason"] in _COMPARISON_STOP_REASONS
            and answer["certificate"] is None and answer["actions"] == []
            and _nat(used) and limit <= used + 1 and used <= limit)


def _validate_response(path, config, query, basis, round_, *, verify_stops=False):
    response = _exchange_version(path, "proofResponses", config)
    _fields(response, "version basis round queriesSha256 responses", "proof response")
    _require(response["basis"] == basis and response["round"] == round_ and
             response["queriesSha256"] == digest(query), "response basis, round or query SHA-256 differs")
    expected = _unique(_read(query)["queryRows"], _query_identity, "proof queries")
    actual = _unique(response["responses"], _query_identity, "proof responses")
    _require(expected.keys() == actual.keys(), "query and response keys differ")
    outcomes = []
    for identity, row in actual.items():
        query_row = expected[identity]
        status = row["status"]
        _require(status in ("proved", "unproved", "unsupported", "stopped"), "invalid proof response status")
        if status != "proved":
            _require(_string(row["reason"]) and row["certificate"] is None and row["actions"] == [],
                     "invalid unsuccessful proof response")
        if status == "stopped" and row["reason"] in _COMPARISON_STOP_REASONS:
            if verify_stops:
                _require(_valid_comparison_stop(row, query_row["comparisonLimit"]),
                         f"{path.name}: exhausted comparison limit")
            status = "comparisonStepsExhausted"
        used = row["usedOperations"]
        _require(used is None or (_nat(used) and used <= 2**64 - 1), "invalid proof response operation count")
        outcomes.append(((identity, _query_context(query_row)), status, used, query_row["productionLimit"]))
    return outcomes


def _exchange_inputs(files, config, *, independent=False):
    documents = [_exchange_version(path, role, config) for path, role in
                 zip(files, ("corpus", "table", "table"))]
    keys = [_unique(d["inputs"], lambda row: (row["group"], row["name"]), "exchange input")
            for d in documents]
    _require(keys[0] and list(keys[0]) == list(keys[1]) == list(keys[2]), "corpus and sidecar input order differs")
    for item in documents[0]["inputs"]:
        _corpus_body_limits(item, independent=independent)
    identity = documents[0]["standardTable"]
    _require(all(d["standardTable"] == identity for d in documents[1:]), "standard table identity differs")
    return documents, keys


def _selected_exchange(documents, indexes, key):
    return _exchange_row_documents(documents, [index[key] for index in indexes])


def _exchange_row_documents(documents, rows):
    annotations = {"tailMatch": [0, 0]}
    for definition in rows[0]["definitions"]:
        for kind, values in definition["annotations"].items():
            total = annotations.setdefault(kind, [0, 0])
            _require(len(values) == 2 and all(map(_nat, values)), "invalid input annotation counts")
            for i, value in enumerate(values):
                total[i] += value
    corpus, builtins, stdlib = (dict(document, inputs=[row]) for document, row in zip(documents, rows))
    return [dict(corpus, annotations=annotations), builtins, stdlib]


def _single_input(documents, indexes, key, dest):
    dest.mkdir()
    paths = [dest / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
    for path, document in zip(paths, _selected_exchange(documents, indexes, key)):
        _write(path, document)
    return paths


def _scope(documents):
    import runpy

    api = runpy.run_path(str(formal_root() / "tests/p1_scope.py"))
    catalog = api["read"](api["CATALOG"])
    identity = dict(revision=catalog["revision"], profile=catalog["profile"], digest=digest(api["CATALOG"]))
    _require(all(doc["standardTable"] == identity for doc in documents), "P1 catalog identity differs")
    outside = api["outside_names"](catalog)
    return lambda builtins, stdlib: api["outside_references"](outside, builtins, stdlib)


_PROGRAM_STAGES = ("program-desugar", "program-builtins", "program-coverage")
_PROGRAM_ROLES = ("corpus", "builtins", "stdlib", "coverage")


def _program_documents(desugar, config):
    """全プログラムの三段に渡す、P1 の対象外の入力を除いた文書と、除いた入力の一覧。"""
    import runpy

    paths = [desugar / f"named-programs-{role}.json" for role in _PROGRAM_ROLES]
    documents, indexes = _exchange_inputs(paths[:3], config)
    coverage = _exchange_version(paths[3], "coverage-program", config)
    api = runpy.run_path(str(formal_root() / "tests/p1_scope.py"))
    removed, kept = api["scoped_documents"]([*documents, coverage], api["outside_names"](api["read"](api["CATALOG"])))
    # 表層の部分（_surface_part）と同じ関数の判定である。カタログの同一性も _scope で確かめる。
    scope = _scope(documents)
    surface = {pair: found for pair, builtins, stdlib in zip(indexes[0], documents[1]["inputs"], documents[2]["inputs"])
               if (found := scope(builtins, stdlib))}
    _require(removed == surface, "P1 outside inputs differ from the surface judgment")
    rows = [dict(group=group, input=name, names=names, definitions=len(indexes[0][group, name]["definitions"]))
            for (group, name), names in removed.items()]
    return rows, kept


def _program_scope(desugar, config):
    rows, kept = _program_documents(desugar, config)
    target = desugar / "p1-scope"
    target.mkdir()
    for role, document in zip(_PROGRAM_ROLES, kept):
        _write(target / f"named-programs-{role}.json", document)
    _write(target / "outside-inputs.json", dict(version=1, inputs=rows))


def _approved_outside(plan):
    """表層の部分の承認済みの期待のうち、P1 の対象外（outOfScope）のプログラムの行の入力。"""
    return sorted((row["key"]["group"], row["key"]["input"]) for unit in plan["units"]
                  if unit["stage"] == "surface-all" for row in unit["expected"]
                  if row["key"]["kind"] == "program" and row["comparison"] == "notComparable"
                  and row["reason"] == "outOfScope")


def _check_program_scope(directory, plan, *, rebuild=True):
    """除いた入力が承認済みの対象外の集合と一致し、除いた文書が段の入力から作り直せることを確かめる。"""
    desugar = directory / "data/desugar"
    saved = _read(desugar / "p1-scope/outside-inputs.json")
    _fields(saved, "version inputs", "P1 outside inputs")
    _require(saved["version"] == 1, "P1 outside inputs: unsupported version")
    keys = [(row["group"], row["input"]) for row in saved["inputs"]]
    _require(sorted(keys) == _approved_outside(plan),
             "removed P1 inputs differ from the approved outOfScope expectations")
    if rebuild:
        rows, kept = _program_documents(desugar, plan["config"])
        _require(saved["inputs"] == rows, "removed P1 input list differs from its inputs")
        for role, document in zip(_PROGRAM_ROLES, kept):
            _require(_read(desugar / f"p1-scope/named-programs-{role}.json") == document,
                     f"P1-scoped {role} document differs from its inputs")
    return keys


def _draft_surface_expectations(repos=None):
    """書き出しを使わず、対象外名と先頭診断の承認前の案を作る。"""
    import runpy

    repos = resolve_roots() if repos is None else repos
    crate = repos.processor / "crates/benitoite-cli"
    manifests = crate / "tests/desugar_export"
    roster = repos.formal / "exchange/desugar_export/exchange-manifest.json"
    manifest = _read(roster)
    routing = manifests / manifest["routingManifest"]
    api = runpy.run_path(str(formal_root() / "tests/p1_scope.py"))
    expected_names = api["expected_inputs"](manifest["programs"], manifest["p1OutsideByGroup"])
    catalog = api["CATALOG"]
    allowed = api["outside_names"](_read(catalog))
    manual_file = Path(__file__).with_name("fixtures") / "formal-fragment-rejections.json"
    manual = _unique(_read(manual_file), lambda row: row["input"], "fixed fragment diagnostics")
    drafts, unexplained = [], []

    def judgment(status, code=None, location=None):
        return dict(status=status, code=code, location=location)

    for entry in _read(routing):
        pair = entry["group"], entry["name"]
        names = expected_names[pair]
        excluded = entry["excluded"]
        if not (names or excluded):
            continue
        key = dict(group=pair[0], input=pair[1], kind="program", name=None)
        _require(not (names and excluded) and set(names) <= allowed, f"{pair}: invalid fixed P1 exclusion")
        if names:
            comparison, reason = "notComparable", "outOfScope"
            rust, lean = judgment("accepted"), judgment("outOfScope")
            evidence = [roster, catalog]
        else:
            path = crate / _relative(pair[1])
            _require(path.exists() and path.resolve() == path, f"{pair}: missing or misplaced golden source")
            stem = path.with_suffix("") if path.suffix == ".bnt" else path
            mode = stem.with_name(stem.name + ".mode")
            sidecar = stem.with_name(stem.name + ".diag.json")
            comparison, lean = "excluded", judgment("notRun")
            if len(excluded) == 1 and excluded[0].startswith("entry: NoMainFile "):
                _require(path.is_dir() and not (path / "main.bnt").exists(), f"{pair}: NoMainFile evidence differs")
                reason, rust, evidence = "noMainFile", judgment("rejected"), [routing, mode]
            elif sidecar.is_file():
                diagnostics = [json.loads(line) for line in sidecar.read_text(encoding="utf-8").splitlines() if line]
                errors = [row for row in diagnostics if row["severity"] == "error"]
                _require([f"Some({row['code']})" for row in errors] == [item.split(":", 1)[0] for item in excluded],
                         f"{pair}: fixed diagnostic sequence differs from routing")
                first = errors[0]
                primary = first["primary"]
                location = None if primary is None else dict(source=primary["file"],
                    start=primary["start"]["offset"], end=primary["end"]["offset"], path=None, index=None)
                _location(location)
                reason, rust, evidence = "rustDiagnostic", judgment("rejected", first["code"], location), [sidecar, mode]
            elif (fixed := manual.pop(pair[1], None)) is not None:
                _fields(fixed, "input code location reason", "fixed fragment diagnostic")
                code, location = fixed["code"], fixed["location"]
                _rust_rejection(code, location, "rustDiagnostic")
                _require(pair[0] == "golden" and excluded[0].split(":", 1)[0] == f"Some({code})"
                         and _string(fixed["reason"]), f"{pair}: fixed fragment diagnostic differs from routing")
                evidence = [manual_file, routing, mode, path / "main.bnt" if path.is_dir() else path]
                if location is not None:
                    _require(location["source"] == evidence[-1].relative_to(crate).as_posix()
                             and location["end"] <= evidence[-1].stat().st_size,
                             f"{pair}: fixed fragment byte range is outside the source")
                reason, rust = "rustDiagnostic", judgment("rejected", code, location)
            else:
                unexplained.append(dict(key=key, reason="先頭エラーの独立した診断資料が必要",
                                        evidence=[_source_reference(repos, source) for source in (routing, mode)]))
                continue
        draft = dict(key=key, comparison=comparison, rust=rust, lean=lean, batch=None, reason=reason,
                     evidence=[_source_reference(repos, path) for path in evidence], approval=None)
        drafts.append(dict(key=key, draft=draft, outsideNames=names))
    _require(not manual, f"unused fixed fragment diagnostics: {sorted(manual)}")
    return dict(version=1, drafts=drafts, unexplained=unexplained)


def _solver_path():
    return _stage_cargo_output("proof-rust-build") / _BUILD_OUTPUTS["proof-rust-build"]


def _relocate(ref, parent):
    return None if ref is None else dict(ref, path=(parent / ref["path"]).as_posix())


# 証明の実行の各回が持つ資料の参照の欄。部分の中で入力の置き場を付ける _surface_part と、
# 全部分を named-final の段へ集める _publish_surface_reports が同じ欄を付け替えるよう、一か所で定める。
_ROUND_REFS = ("issued", "queries", "responses", "certificates", "recheck")


def _relocate_run(run, parent):
    """証明の実行の最終報告と各回の参照を、parent の下の道へ付け替える。"""
    run["final"] = _relocate(run["final"], parent)
    for round_ in run["rounds"]:
        for field in _ROUND_REFS:
            round_[field] = _relocate(round_[field], parent)


def _production_child(unit, config, child):
    # 証明交換の起動には必ず回と用途がある。
    return (unit["stage"] == "surface-all" and "productionProofMultiplier" in config
            and child["proofExchange"] is None)


def _production_result(directory, input_dir, key, files, config, child):
    report = input_dir / "production.json"
    argv = child["argv"]
    _require(len(argv) == 9 and Path(argv[0]).name == "surfaceCheck" and argv[4:6] == list(_input_key(key))
             and [Path(arg).name for arg in argv[1:4]] == [file.name for file in files]
             and Path(argv[6]).name == report.name and argv[7:] == [
                 "--proof-steps", str(config["proofSteps"]["value"])],
             f"{key}: production entry command differs")
    # 配布後に絶対パスが変わっても、三文書が同じ選択入力を指したことを照合する。
    original_paths = [Path(arg) for arg in argv[1:4]]
    _require(all(path.parent == Path(argv[6]).parent / "exchange" for path in original_paths)
             and Path(argv[6]).parent.name == input_dir.name, f"{key}: production input paths differ")
    _artifact(directory, child["artifact"])
    status = child["exit"]
    if status["code"] not in (0, 1) or status["timedOut"] or status["signal"] is not None:
        _exit(status)
    _compare(report.is_file(), f"{key}: missing production verdict")
    raw = _read(report)
    _require((raw["group"], raw["input"]) == _input_key(key)
             and raw["definition"] is None and "proofExchange" not in raw
             and raw["effectiveDefaultProofSteps"] == config["proofSteps"]["value"],
             f"{key}: production verdict input or limit differs")
    verdict = raw["result"]
    if verdict == {"ok": True}:
        _exit(status)
        return True
    _compare(verdict.get("ok") is False and bool({"error", "cover"} & verdict.keys()),
             f"{key}: invalid production verdict")
    _exit(status, expected=1)
    return False


def _external_round_entries(runs):
    return {"original" if run["entry"] == _ORIGINAL else "batch" for run in runs
            if any(row["round"] > 0 and row["responses"] is not None for row in run["rounds"])}


def _require_external_rounds(entries):
    _compare(entries == {"original", "batch"}, "nonempty proof exchange is required in both entries")


def _independent_batch(key, config):
    return "productionProofMultiplier" in config and _input_key(key) == _BATCH_WITHOUT_REUSE


def _surface_part(directory, documents, indexes, selected, config, adopt=None, *, independent=False):
    lean = formal_root() / ".lake/build/bin"
    scope_names = _scope(documents)
    outcomes, all_commands, all_runs = [], [], []
    batch_counts = defaultdict(int)
    for i, key in enumerate(selected):
        pair = _input_key(key)
        corpus, builtins, stdlib = [index[pair] for index in indexes]
        names = scope_names(builtins, stdlib)
        input_dir = directory / f"input-{i:04d}"
        adopted = None
        if adopt is not None and not corpus["excluded"] and not names:
            adopted = adopt(i, key, input_dir, _selected_exchange(documents, indexes, pair))
        if adopted is not None:
            # 鍵の一致した前回の証拠を写した。照合は合成で今の読者が行う。
            outcome, commands, runs = adopted
            for field, value in outcome["batch"]["counts"].items():
                batch_counts[field] += value
            all_commands.extend(commands)
            all_runs.extend(runs)
            outcomes.append(outcome)
            print(f"{pair[0]}/{pair[1]}: reused", flush=True)
            continue
        input_dir.mkdir()
        outcome = dict(key=key, outsideNames=names, rustExcluded=corpus["excluded"],
                       rustDiagnostic=corpus.get("rustDiagnostic"),
                       original=None, batch=None)
        if corpus["excluded"]:
            _require(not names, "Rust-excluded input has out-of-scope references")
        elif not names:
            files = _single_input(documents, indexes, pair, input_dir / "exchange")
            commands = []
            runs, original, raw, reason = _proof_cycle(input_dir / "program", key, files, config,
                                                       lean / "surfaceCheck", _solver_path(), commands,
                                                       independent=independent)
            outcome["original"] = dict(result=raw.get("result") if raw is not None else None, reason=reason)
            reuse = (reason is None and outcome["original"]["result"] == {"ok": True}
                     and not _independent_batch(key, config))
            batch_runs, _, raw_batch, batch_reason = _proof_cycle(
                input_dir / "batch", key, files, config, lean / "surfaceCheckAll",
                _solver_path(), commands, batch=True, original=original if reuse else (),
                independent=independent)
            runs.extend(batch_runs)
            outcome["batch"] = dict(reason=batch_reason, counts=None, reused=0, additionalQueries=0, report=None)
            if raw_batch is not None:
                report = sorted((input_dir / "batch").glob("report-*.json"))[-1]
                outcome["batch"]["report"] = _reference(directory, report)
            if raw_batch is not None and "counts" in raw_batch:
                for field, value in raw_batch["counts"].items():
                    batch_counts[field] += value
                outcome["batch"]["counts"] = raw_batch["counts"]
                for row in raw_batch["outcomes"] if "outcomes" in raw_batch else ():
                    if "proofExchange" in row and "responses" in row["proofExchange"]:
                        outcome["batch"]["reused"] += sum(r["round"] == 0
                                                          for r in row["proofExchange"]["responses"])
                for run in batch_runs:
                    for round_ in run["rounds"]:
                        if round_["round"] > 0:
                            query = input_dir / round_["queries"]["path"]
                            outcome["batch"]["additionalQueries"] += len(_read(query)["queryRows"])
            if "productionProofMultiplier" in config:
                # 引数なしの実入口では倍率が 1 になる。比較の証明書表は渡さない。
                argv = [lean / "surfaceCheck", *files, *pair, input_dir / "production.json",
                        "--proof-steps", str(config["proofSteps"]["value"])]
                _execute(input_dir, key, argv, config["timeoutSeconds"]["namedPerInput"]["value"], commands)
            for command in commands:
                command["artifact"] = _relocate(command["artifact"], Path(input_dir.name))
            all_commands.extend(commands)
            for run in runs:
                _relocate_run(run, Path(input_dir.name))
            all_runs.extend(runs)
        _write(input_dir / "scope.json", outcome)
        outcomes.append(outcome)
        print(f"{pair[0]}/{pair[1]}: {outcome}", flush=True)
    return dict(inputs=outcomes, counts=dict(batch_counts), proofRuns=all_runs, commandExits=all_commands)


def _surface_exports(source, directory, stem):
    files = [source / (stem + role + ".json") for role in ("corpus", "builtins", "stdlib")]
    result = _surface_exchange(files, directory, independent=stem.removesuffix("-") in _INDEPENDENT_NAMED)
    scopes = defaultdict(int)
    for row in result["inputs"]:
        if row["rustExcluded"]:
            scopes["rustExcluded"] += 1
        elif row["outsideNames"]:
            scopes["outside"] += 1
        elif row["original"]["reason"] is not None or row["original"]["result"] != {"ok": True}:
            scopes["failed"] += 1
        elif row["batch"]["reason"] is not None:
            scopes["failed"] += 1
        else:
            scopes["checked"] += 1
    print(f"surface proof inputs: {dict(scopes)}; batch counts: {result['counts']}")
    return 1 if scopes["failed"] or not scopes["checked"] else 0


def _surface_exchange(files, directory, *, independent=False):
    config = dict(exchangeVersions=_DOCUMENT_VERSIONS, proofSteps=dict(value=100000),
                  timeoutSeconds=_TIMEOUTS, proofExchange=dict(maxRounds=2, proofMultiplier=10))
    documents, indexes = _exchange_inputs(files, config, independent=independent)
    keys = [dict(group=group, input=key) for group, key in indexes[0]]
    directory.mkdir()
    result = _surface_part(directory, documents, indexes, keys, config, independent=independent)
    result["version"] = 1
    result["sourceArtifacts"] = [_reference(path.parent, path) for path in files]
    _write(directory / "proof-report.json", result)
    return result


def _selected_candidate(exchange):
    """受理で終わった交換の採った候補の正準形。受理で終わっていない交換は None。

    Lean の再検査は候補を優先度の順に検査して最初の受理で止め、受理した候補の後を tried が偽で
    accepted が null の行にする（設計書 07-04「Properties proved」）。受理した候補は tableTrials の中で
    ちょうど一つである。形が合わなければ None を返し、別の候補だったことを理由に必須の義務の打ち切りを許さない。
    """
    trials = exchange.get("tableTrials")
    if exchange.get("stage") != "rechecked" or exchange.get("reason") is not None or not isinstance(trials, list):
        return None
    accepted = [trial for trial in trials
                if isinstance(trial, dict) and trial.get("accepted") is True and trial.get("tried") is True]
    if len(accepted) != 1 or "candidate" not in accepted[0]:
        return None
    return _canonical(accepted[0]["candidate"])


def _verify_proof_run(directory, run, exchange, config, hashes, reused, body_limits):
    _fields(run, "key entry rounds final assessment", "proof run")
    key, entry = run["key"], run["entry"]
    basis = exchange["basis"]
    _require(basis["key"] == dict(key, kind="program", name=None) and basis["entry"] == entry,
             f"{key}: proof basis key or entry differs")
    _require(all(basis[field] == expected for field, expected in hashes.items()),
             f"{key}: proof input hashes differ")
    multiplier = config["proofExchange"]["proofMultiplier"]
    _require(basis["proofSteps"] == dict(value=config["proofSteps"]["value"], source="--proof-steps")
             and basis["proofMultiplier"] == multiplier, f"{key}: proof limits differ")
    rounds = run["rounds"]
    numbers = [row["round"] for row in rounds]
    _require(numbers == [0] or (numbers == list(range(1, len(rounds) + 1))
             and 0 < len(rounds) <= config["proofExchange"]["maxRounds"]), f"{key}: invalid proof rounds")
    history, answered, sources = [], [], dict(reused)
    exhausted = set()
    original = entry == _ORIGINAL
    previous_recheck = None
    selected = _selected_candidate(exchange)
    for row in rounds:
        _fields(row, "round issued queries responses certificates recheck", "proof round")
        n = row["round"]
        files_by_role = {role: directory / _artifact(directory, ref)
                         for role, ref in row.items() if role != "round" and ref is not None}
        _require("recheck" in files_by_role, f"{key}: missing proof recheck")
        recheck = exchange if row["recheck"] == run["final"] else _proof_reports(
            _read(files_by_role["recheck"]), key, not original)[_canonical(entry)]
        _require(recheck["basis"] == basis, f"{key}: recheck basis differs")
        if n == 0:
            _require("responses" not in files_by_role and "issued" not in files_by_role,
                     f"{key}: response or issuance in round zero")
            if "queries" in files_by_role:
                empty = _exchange_version(files_by_role["queries"], "proofQueries", config)
                _require(empty["basis"] == basis and empty["round"] == 1 and empty["queryRows"] == [],
                         f"{key}: invalid empty initial query")
        else:
            _require({"issued", "queries", "responses", "certificates"} <= files_by_role.keys(),
                     f"{key}: incomplete answered round")
            _require(recheck["round"] == n, f"{key}: recheck round differs")
            query = files_by_role["queries"]
            requested = _exchange_version(query, "proofQueries", config)
            _require(requested["basis"] == basis and requested["round"] == n and requested["queryRows"],
                     f"{key}: query basis, round or rows differ")
            rows = requested["queryRows"]
            _check_query_limits(rows, multiplier, body_limits, config["proofSteps"]["value"])
            history.extend(rows)
            responses = _validate_response(files_by_role["responses"], config, query, basis, n, verify_stops=True)
            answered.extend(responses)
            issued_path = files_by_role["issued"]
            _require(issued_path.parent == files_by_role["recheck"].parent
                     and issued_path != files_by_role["recheck"]
                     and (previous_recheck is None or row["issued"] == previous_recheck),
                     f"{key}: issuance is not the preceding report")
            issued = _proof_reports(_read(issued_path), key, not original)[_canonical(entry)]
            _require(issued["basis"] == basis and issued["stage"] == "collected"
                     and issued["reason"] is None and issued.get("nextRound", n) == n,
                     f"{key}: invalid issuance report")
            obligations = defaultdict(set)
            for observation in issued["observations"]:
                if "query" in observation:
                    obligations[_canonical(observation["query"])].add(observation.get("obligation"))
            query_rows = _unique(rows, _query_identity, "issued queries")
            for identity, status, used, _ in responses:
                source = n, identity
                sources[source] = status, used
                query_row = query_rows[identity[0]]
                over = used is not None and used > query_row["comparisonLimit"]
                if over or status == "comparisonStepsExhausted":
                    roles = obligations[_canonical(query_row)]
                    # 応答の形を照合してから例外を当てるため、証明書付きの上限超過はいずれの例外にも入らない
                    # （設計書 07-04「Properties proved」）。
                    optional = bool(roles) and roles <= _OPTIONAL_PROOF_OBLIGATIONS
                    other = selected is not None and _canonical(query_row["candidate"]) != selected
                    _require(status == "comparisonStepsExhausted" and (optional or other),
                             f"{key}: exhausted comparison limit")
                    exhausted.add(source)
            _require(isinstance(_read(files_by_role["certificates"])["logicCertificates"], list),
                     f"{key}: missing certificate snapshot")
        previous_recheck = row["recheck"]
    _require(run["final"] == rounds[-1]["recheck"], f"{key}: final report is not the terminal recheck")
    _require(exchange["stage"] in ("collected", "rechecked") and exchange["reason"] is None
             and exchange.get("nextRound") is None, f"{key}: unfinished proof exchange")
    if exchange["stage"] == "rechecked":
        _require(all(field in exchange for field in
                     ("responses", "rejectedCertificates", "aboveProductionLimit", "comparisonLimitExceeded")),
                 f"{key}: missing proof recheck outcomes")

    def response_source(row):
        query = row["query"]
        identity = _query_identity(query), _query_context(query)
        _require(_query_identity(row) == identity[0], f"{key}: proof disposition key differs")
        source = (row["round"], identity)
        _require(source in sources and sources[source][1] == row["usedOperations"],
                 f"{key}: proof disposition has no recorded answer")
        return source

    response_fields = ("responses", "rejectedCertificates", "aboveProductionLimit", "comparisonLimitExceeded")
    for field in response_fields:
        rows = exchange[field] if field in exchange else []
        dispositions = _unique(rows, response_source, field)
        if field == "responses":
            _require({source for source in dispositions if source[0] > 0} ==
                     {source for source in sources if source[0] > 0},
                     f"{key}: proof response history differs")
        for source, row in dispositions.items():
            used = row["usedOperations"]
            if field == "responses":
                supplied = sources[source][0]
                status = row["status"]
                _require(status != "rejectedCertificate", f"{key}: rejected certificate")
                if status in ("used", "unused", "undetermined"):
                    _require(supplied == "proved", f"{key}: invalid disposition of an unproved answer")
                else:
                    expected = "stopped" if supplied == "comparisonStepsExhausted" else supplied
                    _require(status == expected, f"{key}: proof response status differs")
            elif field == "aboveProductionLimit":
                _require(used is not None and used > row["query"]["productionLimit"],
                         f"{key}: response did not exceed the production limit")
            elif field == "comparisonLimitExceeded":
                _require(row["status"] == "stopped" and row["reason"] in _COMPARISON_STOP_REASONS,
                         f"{key}: invalid comparison stop disposition")
            else:
                _require(_string(row["reason"]), f"{key}: missing {field} reason")
        if field == "comparisonLimitExceeded":
            _require(dispositions.keys() == exhausted, f"{key}: comparison limit dispositions differ")
    assessment = _proof_assessment(history, answered, exchange, None, p1=original)
    _require(run["assessment"] == assessment, f"{key}: proof assessment differs from the raw exchange")
    _require(assessment["rejectedCertificates"] == 0, f"{key}: rejected certificate")
    return {(0, identity): answer for (round_, identity), answer in sources.items()
            if round_ > 0 and answer[0] == "proved"}


def _verify_surface_input(directory, outcome, traces, files, config, *, independent=False):
    key = outcome["key"]
    original_tag = _canonical(_ORIGINAL)
    _require(original_tag in traces, f"{key}: missing original proof run")
    original_run = traces[original_tag]
    program = _read(directory / _artifact(directory, original_run["final"]))
    strict = _proof_reports(program, key, False)[original_tag]
    batch = outcome["batch"]
    original = outcome["original"]
    _require(original["reason"] is None and batch["reason"] is None,
             f"{key}: proof comparison failed: original={original['reason']}, batch={batch['reason']}")
    _require(program["result"] == original["result"] == {"ok": True},
             f"{key}: strict program was not accepted")
    hashes = {f"{role}Sha256": digest(path) for role, path in zip(("corpus", "builtins", "stdlib"), files)}
    corpus = _exchange_version(files[0], "corpus", config)
    item, = (row for row in corpus["inputs"] if (row["group"], row["name"]) == _input_key(key))
    body_limits = _corpus_body_limits(item, independent=independent, stdlib=_query_stdlib(files[2], key))
    reused = _verify_proof_run(directory, original_run, strict, config, hashes, {}, body_limits)
    batch_report = _read(directory / _artifact(directory, batch["report"]))
    exchanges = _proof_reports(batch_report, key, True)
    _require(traces.keys() == {original_tag, *exchanges}, f"{key}: proof histories do not cover batch entries")
    new_queries, reused_count = 0, 0
    for tag, exchange in exchanges.items():
        run = traces[tag]
        _require(run["final"] == batch["report"], f"{key}: batch final report differs")
        _verify_proof_run(directory, run, exchange, config, hashes, reused, body_limits)
        reused_count += sum(row["round"] == 0 for row in exchange.get("responses", []))
        new_queries += sum(len(_read(directory / row["queries"]["path"])["queryRows"])
                           for row in run["rounds"] if row["round"] > 0)
    _require(batch["reused"] == reused_count and batch["additionalQueries"] == new_queries,
             f"{key}: reused or additional query count differs")
    if _independent_batch(key, config):
        _compare(reused_count == 0, f"{key}: independent batch reused an original response")
        _require_external_rounds(_external_round_entries(traces.values()))
    counts = dict(matched=0, mismatched=0, outOfScope=0, lazyRestriction=0,
                  tailMatchNormalized=0, preparationFailure=0)
    for row in batch_report["outcomes"]:
        category = row["category"]
        _require(category in counts or category == "unconverted", f"{key}: unknown batch category")
        _batch({field: row[field] for field in ("category", "unconvertiblePrims", "check")})
        if row.get("standardBody") is True:
            _require(category == "matched" and row["check"]["status"] == "accepted",
                     f"{key}: standard body comparison failed")
        else:
            counts["outOfScope" if category == "unconverted" else category] += 1
    _require(batch["counts"] == batch_report["counts"] == counts, f"{key}: batch counts differ")
    return program, batch_report


def _surface_documents(files):
    from interval_artifacts import InputDocument

    config = dict(exchangeVersions=_DOCUMENT_VERSIONS)
    documents = []
    for path, role in zip(files, ("corpus", "table", "table")):
        try:
            document = InputDocument(path, object_pairs_hook=_unique_members(path))
        except RecursionError:
            raise _json_nesting_error(path) from None
        _exchange_version(path, role, config, document.header)
        documents.append(document)
    for document in documents:
        _require(isinstance(document.header["inputs"], list), "exchange input: expected an array")
        _require(document.duplicate is None, f"exchange input: duplicate {document.duplicate}")
    orders = [list(document.offsets) for document in documents]
    _require(orders[0] and orders[0] == orders[1] == orders[2], "corpus and sidecar input order differs")
    headers = [document.header for document in documents]
    _require(all(d["standardTable"] == headers[0]["standardTable"] for d in headers[1:]),
             "standard table identity differs")
    return documents, headers


class _SurfacePrograms(Mapping):
    def __init__(self, directory, references):
        self.directory, self.references = directory, references

    def __len__(self):
        return len(self.references)

    def __iter__(self):
        return iter(self.references)

    def __getitem__(self, key):
        # 照合後に一件ずつ報告を返す際にも、照合した資料と同じ内容を読む
        # （設計書 07-03「Recording and citing results」）。
        return _read(self.directory / _artifact(self.directory, self.references[key]))


def read_surface_exchange(files, directory, *, compact=False, independent=False):
    """六入口の読者へ、照合済みの未変換報告とバッチの報告を渡す。"""
    if not directory.exists():
        _surface_exchange(files, directory, independent=independent)
    result = _read(directory / "proof-report.json")
    _version(result, "surface proof report")
    _require(result["sourceArtifacts"] == [_reference(path.parent, path) for path in files],
             "surface proof report source artifacts differ")
    documents, headers = _surface_documents(files)
    scope_names = _scope(headers)
    outcomes = _unique(result.pop("inputs"), lambda row: _input_key(row["key"]), "surface proof inputs")
    _require(list(outcomes) == list(documents[0].offsets), "surface proof input order differs")
    traces = defaultdict(dict)
    for (owner, entry), run in _unique(result.pop("proofRuns"),
                                      lambda run: (_input_key(run["key"]), _canonical(run["entry"])),
                                      "surface proof runs").items():
        traces[owner][entry] = run
    children = defaultdict(list)
    for child in result.pop("commandExits"):
        child_key = _input_key(child["key"])
        _require(child_key in outcomes, "unexpected surface proof child key")
        _artifact(directory, child["artifact"])
        _exit(child["exit"])
        children[child_key].append(child)
    programs = {}
    rows = []
    non_top = 0
    standard = dict(checked=0, tailNotCompared=0)
    outside = {}
    aggregates = defaultdict(int)
    for (pair, outcome), (corpus, builtins, stdlib) in zip(outcomes.items(), zip(*(doc.rows() for doc in documents))):
        _corpus_body_limits(corpus, independent=independent)
        names = scope_names(builtins, stdlib)
        _require(outcome["rustExcluded"] == corpus["excluded"] and outcome["outsideNames"] == names,
                 f"{pair}: surface proof scope differs")
        _require(outcome.get("rustDiagnostic") == corpus.get("rustDiagnostic"),
                 f"{pair}: surface proof Rust diagnostic differs")
        if corpus["excluded"] or names:
            _require(outcome["original"] is None and outcome["batch"] is None and pair not in children,
                     f"{pair}: excluded surface input executed")
            if names:
                outside[pair] = names
        else:
            _require(pair in children, f"{pair}: no comparison children")
            original = outcome["original"]
            batch = outcome["batch"]
            _require(original["reason"] is None and batch["reason"] is None,
                     f"{pair}: proof comparison failed: original={original['reason']}, batch={batch['reason']}")
            selected = traces.pop(pair, {})
            _require(_canonical(_ORIGINAL) in selected, f"{pair}: missing strict proof run")
            exchange = Path(selected[_canonical(_ORIGINAL)]["final"]["path"]).parent.parent / "exchange"
            selected_files = [directory / exchange / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
            _require([_read(file) for file in selected_files] == _exchange_row_documents(
                headers, (corpus, builtins, stdlib)),
                     f"{pair}: selected exchange differs from its source")
            limits = set()
            for child in children.pop(pair):
                argv = child["argv"]
                if Path(argv[0]).name in ("surfaceCheck", "surfaceCheckAll"):
                    _require(all(argv.count(flag) == 1 for flag in ("--proof-steps", "--proof-multiplier")),
                             f"{pair}: missing or repeated proof limit argument")
                    values = tuple(int(argv[argv.index(flag) + 1]) for flag in ("--proof-steps", "--proof-multiplier"))
                    _require(all(0 < value <= 2**64 - 1 for value in values), f"{pair}: invalid proof limits")
                    limits.add(values)
            _require(len(limits) == 1, f"{pair}: proof limits differ between entry commands")
            (steps, multiplier), = limits
            config = dict(exchangeVersions=_DOCUMENT_VERSIONS, proofSteps=dict(value=steps),
                          proofExchange=dict(maxRounds=2, proofMultiplier=multiplier))
            program, batch_report = _verify_surface_input(directory, outcome, selected, selected_files, config,
                                                          independent=independent)
            for field, count in batch_report["counts"].items():
                aggregates[field] += count
            if compact:
                # 全プログラムの集計には証明の本文は不要だが、一入力の照合は省かない
                # （設計書 07-04「Tools and locations」）。
                programs[pair] = selected[_canonical(_ORIGINAL)]["final"]
                fields = ("group", "input", "kind", "definition", "category", "standardBody")
                rows.extend({field: row[field] for field in fields if field in row}
                            for row in batch_report["outcomes"])
            else:
                programs[pair] = program
                rows.extend(batch_report["outcomes"])
            non_top += batch_report["nonTopRanges"]
            for field in standard:
                standard[field] += batch_report["standardBodies"][field]
    _require(not traces and dict(aggregates) == result["counts"], "surface proof runs or aggregate counts differ")
    _require(programs, "surface proof report has no checked inputs")
    _unique(rows, lambda row: (row["group"], row["input"], row["kind"], row["definition"]), "batch body keys")
    whole = dict(version=2, inputs=len(programs), excludedInputs=len(outcomes) - len(programs) - len(outside),
                 counts=dict(aggregates), outcomes=rows, preparationErrors=[], tailMatchAgrees=True,
                 nonTopRanges=non_top, standardBodies=standard)
    if compact:
        programs = _SurfacePrograms(directory, programs)
    return programs, whole, outside


def _outcome_exit(children):
    for child in children:
        status = child["exit"]
        if status != dict(code=0, signal=None, timedOut=False):
            return status
    return dict(code=0, signal=None, timedOut=False)


def _comparison_exit(unit, rows, inventory, status):
    try:
        counts = _rows(unit, rows, inventory)
        _compared_part(unit, counts)
        _exit(status)
    except ValueError as error:
        print(str(error), file=sys.stderr)
        if status["code"] == 0:
            return dict(code=1, signal=None, timedOut=False)
    return status


def _run_stages(stages, directory):
    """失敗した段の依存先を未到達にし、独立した後続の実行と終了を保存する。"""
    records = {}
    for stage, key, argv, dependencies, timeout in stages:
        _require(stage not in records and set(dependencies) <= records.keys(), f"{stage}: invalid stage dependencies")
        stopped_by = [name for name in dependencies if records[name]["outcome"] != "passed"]
        children = []
        if stopped_by:
            outcome = "notReached"
        else:
            target = directory / stage
            target.mkdir()
            status = _execute(target, key, argv, timeout, children)
            children[0]["artifact"] = _relocate(children[0]["artifact"], Path(stage))
            outcome = "passed" if status["code"] == 0 else "failed"
        records[stage] = dict(stage=stage, key=key, outcome=outcome, blockedBy=stopped_by,
                              commandExits=children)
        _write(directory / "report.json", list(records.values()))
    return list(records.values())


def _surface_rows(unit, result, directory):
    outcomes = {_input_key(row["key"]): row for row in result["inputs"]}
    expected = {_row_key(row["key"]): row for row in unit["expected"]}
    checks, proofs, preparation = {}, {}, {}
    strict_exits = {}
    for child in result.get("commandExits", []):
        if Path(child["argv"][0]).name == "surfaceCheck" and child["proofExchange"] is not None:
            strict_exits[_input_key(child["key"])] = child["exit"]
    for outcome in outcomes.values():
        batch = outcome["batch"]
        if batch is not None and batch["report"] is not None:
            report = _read(directory / batch["report"]["path"])
            if report["preparationErrors"]:
                preparation[_input_key(outcome["key"])] = report["preparationErrors"]
            if "outcomes" in report:
                for row in report["outcomes"]:
                    key = (row["group"], row["input"], row["kind"], row["definition"])
                    _require(key[:2] == _input_key(outcome["key"]), f"{key}: batch outcome for another input")
                    if row.get("standardBody") is not True:
                        _require(key not in checks, f"{key}: duplicate batch outcome")
                        checks[key] = row, batch["report"]["path"]
    for run in result["proofRuns"]:
        key, entry = _input_key(run["key"]), run["entry"]
        trace_key = (*key, entry["mode"], entry["target"])
        _require(trace_key not in proofs, f"{trace_key}: duplicate proof run")
        proofs[trace_key] = run

    def judgment(status, detail=None, code=None, location=None):
        return dict(status=status, code=code, location=location, detail=detail)

    wanted = set(map(_row_key, unit["rowKeys"]))
    unexpected = [dict(group=g, input=i, kind=kind, name=name)
                  for g, i, kind, name in checks.keys() - wanted]
    rows = []
    for row_key in [*unit["rowKeys"], *unexpected]:
        key = _row_key(row_key)
        pair, kind, name = key[:2], key[2], key[3]
        outcome = outcomes[pair]
        position = unit["keys"].index(outcome["key"])
        witness = [f"input-{position:04d}/scope.json"]
        proof_run = proofs.get(key)
        proof = None if proof_run is None else proof_run["assessment"]
        batch = None
        if outcome["rustExcluded"]:
            detail = outcome["rustExcluded"]
            diagnostic = outcome.get("rustDiagnostic")
            lean = judgment("notRun", "Rust exchange rejected input")
            if len(detail) == 1 and re.fullmatch(r'entry: NoMainFile \{ dir: ".*" \}', detail[0]):
                reason = "noMainFile"
            elif all(re.match(r"^Some\(E[0-9]{4}\)(?:$|:)", item) for item in detail):
                reason = "rustDiagnostic"
            else:
                reason = "unrecognized Rust exclusion"
            if reason == "unrecognized Rust exclusion":
                rust, comparison = judgment("unknown", detail), "mismatched"
            elif reason == "rustDiagnostic":
                _fields(diagnostic, "code location", f"{pair}: Rust rejection diagnostic")
                code = re.match(r"^Some\((E[0-9]{4})\)", detail[0])[1]
                _require(diagnostic["code"] == code, f"{pair}: Rust rejection diagnostic code differs")
                _rust_rejection(diagnostic["code"], diagnostic["location"], reason)
                rust, comparison = judgment("rejected", detail, **diagnostic), "excluded"
            else:
                _require(diagnostic is None, f"{pair}: unexpected diagnostic for NoMainFile")
                rust, comparison = judgment("rejected", detail), "excluded"
        elif outcome["outsideNames"]:
            reason = "outOfScope"
            rust, lean = judgment("accepted"), judgment("outOfScope", outcome["outsideNames"])
            comparison = "notComparable"
        elif kind == "program":
            observed = outcome["original"]
            reason = observed["reason"]
            rust = judgment("accepted")
            original = observed["result"]
            if original is None and pair in strict_exits and strict_exits[pair]["code"] == 2:
                lean = judgment("preparationFailed", reason)
            elif reason is not None or original is None or proof is None or proof["status"] != "complete":
                reason = reason or (None if proof is None else proof["reason"]) or "missing strict program verdict"
                lean = judgment("unknown", reason)
            elif _strict_result_status(original) == "accepted":
                lean = judgment("accepted")
            else:
                status = _strict_result_status(original)
                if "cover" in original:
                    cover = original["cover"]
                    location = dict(source=None, start=None, end=None, path=None,
                                    index=cover["key"]["surfacePreorder"])
                    lean = judgment("rejected", cover, code="E0519", location=location)
                else:
                    error = original["error"]
                    location = dict(source=None, start=None, end=None, path=error["path"], index=None)
                    lean = judgment(status, error, location=location)
                    if status == "unknown":
                        reason = error["reason"]
            comparison = "matched" if reason is None and lean["status"] == "accepted" else "mismatched"
        elif key in checks:
            raw, raw_path = checks[key]
            witness.append(raw_path)
            rust = judgment("accepted")
            try:
                batch = {field: raw[field] for field in ("category", "unconvertiblePrims", "check")}
                _batch(batch)
                check = batch["check"]
                if check is None:
                    _require(raw["reasons"], f"{key}: missing conversion reason")
                    lean = judgment("outOfScope", raw["reasons"])
                else:
                    lean = judgment(check["status"], check["reason"], check["code"], check["location"])
            except (ValueError, KeyError, TypeError) as error:
                batch = None
                lean = judgment("unknown", str(error))
                comparison, reason = "mismatched", "invalid or missing batch verdict"
            else:
                category = batch["category"]
                fixed = expected.get(key)
                reason = outcome["batch"]["reason"]
                if proof is not None and proof["status"] != "complete":
                    comparison, reason = "mismatched", proof["reason"]
                elif reason is not None:
                    comparison = "mismatched"
                elif category in ("matched", "tailMatchNormalized") and lean["status"] == "accepted" and fixed is None:
                    comparison, reason = "matched", None
                elif (category in ("lazyRestriction", "outOfScope", "unconverted") and fixed is not None
                      and fixed["comparison"] == "notComparable" and batch == fixed["batch"]
                      and lean["status"] != "unknown"):
                    comparison, reason = "notComparable", category
                else:
                    comparison, reason = "mismatched", f"unexpected batch verdict for {category}"
                if outcome["batch"]["reason"] is not None or (proof is not None and proof["status"] != "complete"):
                    lean = judgment("unknown", reason)
        else:
            rust = judgment("accepted")
            reason = outcome["batch"]["reason"] or "batch outcome missing"
            lean = (judgment("preparationFailed", preparation[pair]) if pair in preparation
                    else judgment("unknown", reason))
            comparison = "mismatched"
            if outcome["batch"]["report"] is not None:
                witness.append(outcome["batch"]["report"]["path"])
        if proof_run is not None and proof_run["final"] is not None:
            witness.append(proof_run["final"]["path"])
        if (proof is None and kind in ("program", "definition", "implementation")
                and not (outcome["rustExcluded"] or outcome["outsideNames"])):
            reason = reason or "missing proof run"
            proof = _proof_assessment([], [], {"observations": []}, reason, p1=kind == "program")
            comparison = "mismatched"
            if lean["status"] in {"accepted", "rejected"}:
                lean = judgment("unknown", reason)
        rows.append(dict(key=row_key, rust=rust, lean=lean, batch=batch, proof=proof, comparison=comparison,
                         reason=reason, witnesses=list(dict.fromkeys(witness))))
    return rows


def _read_surface_part(directory, unit, surface, config, surface_sources):
    runs = defaultdict(dict)
    production_children = _unique(
        [child for child in surface["commandExits"] if _production_child(unit, config, child)],
        lambda child: _input_key(child["key"]), "production entry inputs")
    production_counts = {}
    if "productionProofMultiplier" in config:
        production_counts = {phase: defaultdict(int) for phase in ("initial", "rechecked")}
    for run in surface["proofRuns"]:
        key = _input_key(run["key"])
        tag = _canonical(run["entry"])
        _require(tag not in runs[key], f"{key}: duplicate proof run")
        runs[key][tag] = run
    for position, outcome in enumerate(surface["inputs"]):
        key = _input_key(outcome["key"])
        input_dir = directory / f"input-{position:04d}"
        scope = _read(input_dir / "scope.json")
        _require(scope == outcome, f"{key}: raw scope row differs")
        if surface_sources is not None:
            documents, indexes, names = surface_sources
            corpus, builtins, stdlib = [index[key] for index in indexes]
            _require(scope["rustExcluded"] == corpus["excluded"]
                     and scope["outsideNames"] == names(builtins, stdlib),
                     f"{key}: raw scope differs from the planned inputs")
            _require(scope.get("rustDiagnostic") == corpus.get("rustDiagnostic"),
                     f"{key}: Rust diagnostic differs from the planned inputs")
        if not (scope["rustExcluded"] or scope["outsideNames"]):
            files = [input_dir / "exchange" / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
            if surface_sources is not None:
                _require([_read(file) for file in files] == _selected_exchange(documents, indexes, key),
                         f"{key}: selected exchange differs from the planned inputs")
            program, _ = _verify_surface_input(directory, scope, runs.pop(key, {}), files, config)
            if "productionProofMultiplier" in config:
                _compare(key in production_children, f"{key}: missing production entry command")
                production = _production_result(directory, input_dir, scope["key"], files, config,
                                                production_children.pop(key))
                initial = _read(input_dir / "program/report-0.json")
                _require((initial["group"], initial["input"]) == key
                         and initial["proofExchange"]["basis"]["proofMultiplier"] ==
                         config["proofExchange"]["proofMultiplier"], f"{key}: initial comparison verdict differs")
                first = initial["result"] == {"ok": True}
                final = program["result"] == {"ok": True}
                production_counts["initial"][_PRODUCTION_BUCKETS[first, production]] += 1
                production_counts["rechecked"][_PRODUCTION_BUCKETS[final, production]] += 1
    _require(not runs and not production_children, "unexpected proof run or production entry outside the checked inputs")
    return _surface_rows(unit, surface, directory), production_counts


def _processor_output(path, repos=None, *, interval=False):
    root = processor_root() if repos is None else repos.processor
    candidate = root / path
    _require(".." not in Path(path).parts and candidate == candidate.resolve()
             and root in candidate.parents, "output must be inside the processor repository without links or parent components")
    if interval:
        _require(root / "target/interval-diff" in candidate.parents,
                 "interval output must be inside the processor target/interval-diff")
    return candidate


def _fresh_output(path, repos=None):
    directory = _processor_output(path, repos)
    _require(not directory.exists() or directory.is_dir() and not any(directory.iterdir()), "output must be empty")
    directory.mkdir(parents=True, exist_ok=True)
    return directory


def _bundle_source(plan_path):
    bundle = plan_path.parent / "bundle"
    return bundle if bundle.is_dir() else plan_path.parent


def _copy_artifacts(source, destination, artifacts):
    import shutil

    for ref in artifacts.values():
        relative = _artifact(source, ref)
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / relative, target)
        _artifact(destination, ref)


def _preparation_diff(plan_path, plan, source, inventory):
    import hashlib

    def check_reference(ref):
        bundled = _bundled_repository_artifact(ref, ref["repo"])
        if source is not None:
            _artifact(source, bundled)
        return inventory.get(bundled["path"]) == bundled

    expected = [row for unit in plan["units"] for row in unit["expected"]]
    checksum = hashlib.sha256(_canonical(expected).encode()).hexdigest()
    path = plan_path.parent / "expected-diff.json"
    if not path.exists():
        _require(plan["profile"] == "local" and not expected, "missing reviewed expected-diff.json")
        return dict(version=1, baseSha256=checksum, expectedSha256=checksum, changes=[], unexplained=[])
    difference = _read(path)
    _fields(difference, "version baseSha256 expectedSha256 changes unexplained", "expected-diff")
    _version(difference, "expected-diff")
    _require(_sha(difference["baseSha256"]) and difference["expectedSha256"] == checksum,
             "expected-diff SHA-256 differs")
    _require(difference["unexplained"] == [], "unexplained expectation changes")
    changes = _unique(difference["changes"], lambda row: _row_key(row["key"]), "expectation changes")
    fixed = _unique(expected, lambda row: _row_key(row["key"]), "fixed expected rows")
    baseline = dict(fixed)
    for key, change in changes.items():
        _fields(change, "key before draft after reason evidence approval corrections", "expected change")
        _require(_string(change["reason"]) and change["evidence"], f"{key}: missing reason or evidence")
        _approval(change["approval"], inventory)
        version_change = key[0] == "manifest" and key[2:] == ("version", None)
        if version_change:
            versions = plan["config"]["exchangeVersions"]
            _require(key[1] in versions and change["after"] == versions[key[1]],
                     f"{key}: final exchange version differs")
        else:
            _require(change["after"] == fixed.get(key), f"{key}: final expectation differs")
            if change["before"] is None:
                baseline.pop(key, None)
            else:
                baseline[key] = change["before"]
        _require(change["before"] != change["after"] or change["corrections"],
                 f"{key}: expectation change records no difference")
        _require(isinstance(change["corrections"], list), f"{key}: expected an array of corrections")

        def check_value(value):
            if version_change:
                _require(type(value) is int and value > 0, f"{key}: invalid exchange version")
            elif value is not None:
                _fields(value, "key comparison rust lean batch reason evidence approval", "historical expectation")
                _require(_row_key(value["key"]) == key, f"{key}: expectation key changed")

        check_value(change["before"])
        check_value(change["draft"])
        check_value(change["after"])
        for ref in change["evidence"]:
            _require(check_reference(ref), f"{key}: unplanned change evidence")
        previous = change["draft"]
        approvals = {_approval_path(change["approval"]["decision"])}
        for correction in change["corrections"]:
            _fields(correction, "before after failure sourceBefore sourceAfter reason approval", "correction")
            _require(correction["before"] == previous and _string(correction["reason"]),
                     f"{key}: broken correction sequence")
            _approval(correction["approval"], inventory)
            decision = _approval_path(correction["approval"]["decision"])
            _require(decision not in approvals, f"{key}: correction requires a new approval")
            approvals.add(decision)
            check_value(correction["after"])
            _require(correction["before"] != correction["after"], f"{key}: correction records no difference")
            for field in ("failure", "sourceBefore", "sourceAfter"):
                ref = correction[field]
                _require(check_reference(ref), f"{key}: unplanned correction evidence")
            failure = correction["failure"]
            _require(failure["bytes"] > 0 and failure not in (correction["sourceBefore"], correction["sourceAfter"]),
                     f"{key}: correction needs a separate failure report")
            previous = correction["after"]
        _require(previous == change["after"], f"{key}: correction sequence misses final expectation")
    # 段をまたぐ追加・廃止でも、旧期待のハッシュは行のキー順で決まる。
    old_expected = sorted(baseline.values(), key=lambda row: _canonical(row["key"]))
    old_checksum = hashlib.sha256(_canonical(old_expected).encode()).hexdigest()
    _require(difference["baseSha256"] == old_checksum, "expected-diff baseline SHA-256 differs")
    return difference


def _prepared_input_keys(plan, units, source, inventory):
    stages = {unit["stage"] for unit in units.values()}
    config = plan["config"]

    def document(name, role, *, independent=False):
        _require(name in inventory, f"prepare: missing planned {name}")
        value = _exchange_version(_file(source, name), role, config)
        if role == "corpus":
            for item in value["inputs"]:
                _corpus_body_limits(item, independent=independent)
        return value

    for stage in stages & _NAMED_STAGES.keys():
        for name in _gate_inputs(stage):
            role = name.rsplit("-", 1)[-1].removesuffix(".json")
            exchange_role = {"corpus": "corpus", "builtins": "table", "stdlib": "table",
                             "coverage": "coverage-program"}
            document(name, exchange_role[role], independent=_NAMED_STAGES[stage] in _INDEPENDENT_NAMED)

    program_stages = {"surface-all", "desugar", "builtins", "coverage-program",
                      "program-desugar", "program-builtins", "program-coverage"}
    orders = {}
    if stages & program_stages:
        roles = ("corpus", "builtins", "stdlib")
        names = [f"named-programs-{role}.json" for role in roles]
        _require(set(names) <= inventory.keys(), "prepare: missing planned corpus or sidecar")
        documents, indexes = _exchange_inputs([_file(source, name) for name in names], config)
        order = list(indexes[0])
        orders.update({"surface-all": order, "desugar": order, "builtins": order})
        if stages & {"coverage-program", "program-coverage", "program-desugar", "program-builtins"}:
            coverage = document("named-programs-coverage.json", "coverage-program")
            keys = _unique(coverage["inputs"], lambda row: (row["group"], row["name"]), "program coverage")
            # 版 9 の書き手は Rust の拒否にも空の行を置く。
            _require(list(keys) == order, "prepare: program coverage sidecar order differs")
            for key, row in keys.items():
                if indexes[0][key]["excluded"]:
                    _require(row["matches"] == [] and row["bindings"] == [],
                             f"{key}: excluded input has coverage rows")
            orders["coverage-program"] = order
        if "surface-all" in stages:
            reference_names = _scope(documents)
            for unit in units.values():
                if unit["stage"] == "surface-all":
                    _prepared_surface_keys(unit, indexes, reference_names, full=plan["profile"] == "full")

    for stage, gate, stem in (("coverage", "coverage-total", "named-all"),
                              ("coverage-views", "coverage-view-total", "future")):
        if stages & {stage, gate}:
            basename = stem + "-corpus.json"
            name = "coverage-source/" + basename
            if gate not in stages and name not in inventory:
                name = basename
            coverage = document(name, "coverage")
            keys = _unique(coverage["cases"], lambda row: ("coverage", row["name"]), "coverage inputs")
            _require(keys, f"{stage}: empty coverage input")
            orders[stage] = list(keys)

    for stage in stages & {"surface-all", *_COMPARISON_TOOLS}:
        order = [dict(group=group, input=name) for group, name in orders[stage]]
        selected = [unit for unit in units.values() if unit["stage"] == stage]
        for unit in selected:
            _require(order[unit["first"]:unit["last"]] == unit["keys"],
                     f"{unit['id']}: prepared interval and input keys differ")
            if stage != "surface-all":
                _require(unit["rowKeys"] == [dict(key, kind="program", name=None) for key in unit["keys"]],
                         f"{unit['id']}: prepared comparison row keys differ")
        if plan["profile"] == "full":
            _require([key for unit in selected for key in unit["keys"]] == order,
                     f"{stage}: prepared parts do not cover the ordered inputs")


def _prepared_surface_keys(unit, indexes, reference_names, *, full):
    rows = []
    expected = {_row_key(row["key"]): row for row in unit["expected"]}
    for key in unit["keys"]:
        pair = _input_key(key)
        _require(pair in indexes[0], f"{pair}: missing prepared surface input")
        corpus, builtins, stdlib = [index[pair] for index in indexes]
        rows.append((*pair, "program", None))
        outside = reference_names(builtins, stdlib)
        if corpus["excluded"]:
            _require(not outside, f"{pair}: excluded input references an outside key")
        if full and (corpus["excluded"] or outside):
            fixed = expected.get(rows[-1])
            category = "excluded" if corpus["excluded"] else "notComparable"
            _require(fixed is not None and fixed["comparison"] == category,
                     f"{pair}: missing approved {category} program expectation")
            if corpus["excluded"]:
                detail = corpus["excluded"]
                no_main = len(detail) == 1 and detail[0].startswith("entry: NoMainFile {")
                diagnostic = corpus.get("rustDiagnostic")
                wanted = {field: fixed["rust"][field] for field in ("code", "location")}
                _require((no_main and fixed["reason"] == "noMainFile" and diagnostic is None)
                         or (not no_main and fixed["reason"] == "rustDiagnostic" and diagnostic == wanted
                             and detail[0].split(":", 1)[0] == f"Some({wanted['code']})"),
                         f"{pair}: prepared Rust rejection differs from the independent expectation")
        if not corpus["excluded"] and not outside:
            for definition in corpus["definitions"]:
                [scope] = definition["scope"]
                if scope == "inScope":
                    if definition["scope"][scope]["surface"]["implementation"] is None:
                        binding = re.search(r" \((fn:(?:0|[1-9][0-9]*))\)$", definition["name"])
                        _require(binding is not None, f"{pair}: invalid function key: {definition['name']}")
                        rows.append((*pair, "definition", binding[1]))
                elif scope == "outOfScope":
                    rows.append((*pair, "unconverted", definition["name"]))
                else:
                    _require(scope == "accessor", f"{pair}: unrecognized definition scope: {scope}")
            rows.extend((*pair, "implementation", item["name"]) for item in corpus["impls"])
    _require(len(rows) == len(set(rows)) and set(rows) == set(map(_row_key, unit["rowKeys"])),
             f"{unit['id']}: prepared surface row keys differ")


_EXPORT_STAGES = ("coverage-export", "standard-capture", "resource-trace-export", "resource-http-export",
                  "desugar-export", "desugar-export-programs",
                  *(f"interval-export-{kind}" for kind in ("identity", "manifest", "range", "vm")),
                  "budget-source", "budget-rust-export")


def _export_argv(spec, config):
    features = config["cargoFeatures"]
    if spec.argv[0] == "cargo" and features:
        return [*spec.argv[:2], "--features", ",".join(features), *spec.argv[2:]]
    return list(spec.argv)


def _verify_export_commands(config, path):
    commands = {spec.stage: spec for spec in _stage_commands()}
    records = _read(path)
    _require([_input_key(row["key"]) for row in records] == [("export", stage) for stage in _EXPORT_STAGES],
             "export command order differs")
    for record in records:
        stage = record["key"]["input"]
        argv = record["argv"]
        if commands[stage].argv[0] == "cargo":
            _require(argv == _export_argv(commands[stage], config), f"{stage}: export Cargo arguments differ")
        _exit(record["exit"])


def _generation_evidence(plan, difference, repos):
    refs = {}

    def pin(ref):
        repo = ref["repo"]
        path = _bundled_repository_artifact(ref, repo)["path"]
        _artifact(repos.path(repo), _repository_artifact(ref, repo))
        _require(path not in refs or refs[path] == ref, f"{path}: conflicting generation evidence")
        refs[path] = ref

    def approval(row):
        decision = row["approval"]["decision"]
        _approval_path(decision)
        repo = decision["repo"]
        root = repos.path(repo)
        pin(dict(repo=repo, **_reference(root, _file(root, decision["path"]))))

    for ref in plan["source"]["untracked"]:
        path = _artifact(repos.formal, ref)
        stored = dict(repo=FORMAL, **ref)
        _require(path not in refs or refs[path] == stored, f"{path}: conflicting generation evidence")
        refs[path] = stored
    for row in [*(row for unit in plan["units"] for row in unit["expected"]), *difference["changes"]]:
        approval(row)
        for ref in row["evidence"]:
            pin(ref)
        if "corrections" in row:
            for correction in row["corrections"]:
                approval(correction)
                for field in ("failure", "sourceBefore", "sourceAfter"):
                    pin(correction[field])
    return refs


def _require_independent_surface_expectations(plan, repos=None):
    units = [unit for unit in plan["units"] if unit["stage"] == "surface-all"]
    if not units:
        return
    draft = _draft_surface_expectations(repos)
    _require(not draft["unexplained"], "independent surface expectations are incomplete")
    fixed = _unique([row for unit in units for row in unit["expected"]], lambda row: _row_key(row["key"]),
                    "approved surface expectations")
    for item in draft["drafts"]:
        key = _row_key(item["key"])
        expected = item["draft"]
        _require(key in fixed and all(fixed[key][field] == value for field, value in expected.items()
                                     if field not in ("approval", "evidence")),
                 f"{key}: approved surface expectation differs from independent material")
        refs = {(ref["repo"], ref["path"]): ref for ref in fixed[key]["evidence"]}
        _require(all(refs.get((ref["repo"], ref["path"])) == ref for ref in expected["evidence"]),
                 f"{key}: approved surface expectation lacks its independent material")


def _generate_bundle(plan, plan_path, directory, repos=None):
    """既存の書き出し器を、同じ三出力先の隔離の下で一度ずつ起動する。"""
    import os
    import shutil
    import tempfile

    repos = resolve_roots() if repos is None else repos
    _require(plan["profile"] == "full" and plan["units"], "an exported bundle is required for a local plan")
    _worktree_source(plan, repos)
    difference = _read(plan_path.parent / "expected-diff.json")
    evidence = _generation_evidence(plan, difference, repos)
    refs = {path: dict(_repository_artifact(ref, ref["repo"]), path=path) for path, ref in evidence.items()}
    _preparation_diff(plan_path, plan, None, refs)
    _plan(dict(plan, artifacts=list(refs.values())), None)
    if _distributed(plan):
        _full_stages(plan)
    _require_independent_surface_expectations(plan, repos)
    execution = directory / "export"
    desugar, coverage, interval, standard, budget = (execution / name for name in
                                                   ("desugar", "coverage", "interval", "standard", "whole-budget"))
    for path in (desugar, coverage, interval, standard, budget, desugar / "resource-trace"):
        path.mkdir(parents=True)
    logs = execution / "logs"
    logs.mkdir()
    destinations = {"$D": desugar, "$B": budget,
                    **{f"$I/{kind}": interval / kind for kind in ("identity", "manifest", "range", "vm")}}
    commands = {spec.stage: spec for spec in _stage_commands()}
    records = []
    for stage in _EXPORT_STAGES:
        spec = commands[stage]
        _, cwd, child_env = _stage_launch(spec, execution, repos)
        env = dict(child_env, BENITOITE_DESUGAR_DIFF_DIR=str(destinations[spec.desugar_dir]),
                   BENITOITE_COVERAGE_DIFF_DIR=str(coverage), BENITOITE_INTERVAL_DIFF_DIR=str(interval),
                   BENITOITE_RESOURCE_TRACE_DIR=str(desugar / "resource-trace"))
        env.pop("BENITOITE_AT_ENTRY_SOURCES", None)
        if stage == "budget-rust-export":
            env["BENITOITE_AT_ENTRY_SOURCES"] = str(budget / "source")
        argv = [str(budget / "source") if arg == "$B/source" else arg
                for arg in _export_argv(spec, plan["config"])]
        with tempfile.TemporaryDirectory(prefix="source-", dir=execution) as temporary:
            if stage == "desugar-export":
                root = Path(temporary)
                _copy_worktree_sources(root, repos)
                env["BENITOITE_REPO"] = str(root)
                cwd = root / spec.cwd
                env["CARGO_TARGET_DIR"] = str(_cargo_output(repos))
                # Rust の書き出し先は、コンパイル時の作業木の内側に限られる。
                isolated = root / "target" / "formal-desugar-export"
                isolated.mkdir(parents=True)
                env["BENITOITE_DESUGAR_DIFF_DIR"] = str(isolated)
            if argv[0] == "cargo":
                env["CARGO_PROFILE_TEST_OPT_LEVEL"] = str(plan["config"]["exportTestOptLevel"])
            timeout = _stage_timeout(plan["config"], stage)
            child_repos = (RepositoryRoots(repos.formal, root) if stage == "desugar-export" else repos)
            status = _execute(logs, dict(group="export", input=stage), argv, timeout, records,
                              cwd=cwd, env=env, repos=child_repos)
            _write(logs / "exits.json", records)
            _exit(status)
            if stage == "desugar-export":
                shutil.copytree(isolated, desugar, dirs_exist_ok=True, symlinks=True)
                for name in _GROUPS:
                    source = root / "target" / f"formal-batch2-{name}"
                    _require(source.is_dir() and any(source.iterdir()), f"missing batch2 export: {name}")
                    shutil.copytree(source, desugar / "batch2" / name)
        _write(logs / "exits.json", records)
        _exit(status)
        text = (logs / records[-1]["artifact"]["path"]).read_text(encoding="utf-8")
        if stage == "budget-source":
            _budget_source_inventory(budget / "source")
        else:
            _require(re.search(r"^test result: ok\. [1-9][0-9]* passed;", text, re.MULTILINE) is not None,
                     f"{stage}: no export test passed")
        if stage == "standard-capture":
            captures = re.findall(r"^standard-bodies output: (target/standard-bodies/export-[0-9]+)$",
                                  text, re.MULTILINE)
            _require(len(captures) == 1, "standard export did not record one capture")
            for role in ("input", "builtins", "operators"):
                name = f"standard-bodies-{role}.json"
                shutil.copyfile(_file(repos.processor, f"{captures[0]}/{name}"), standard / name)

    bundle = directory / "bundle"
    bundle.mkdir()
    for path, ref in evidence.items():
        source = _file(repos.path(ref["repo"]), ref["path"])
        target = bundle / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        _artifact(bundle, refs[path])
    for source, target in ((desugar, bundle), (coverage, bundle / "coverage-source"),
                           (interval, bundle / "interval"), (standard, bundle / "standard-bodies"),
                           (budget, bundle / "whole-budget"),
                           (logs, bundle / "export-logs")):
        paths = sorted(source.rglob("*"))
        _require(not any(path.is_symlink() for path in paths), f"{source.name}: export contains a symbolic link")
        refs = [_reference(source, path) for path in paths if path.is_file()]
        _require(refs, f"{source.name}: export has no artifacts")
        _require(not any((target / ref["path"]).exists() for ref in refs), "export artifact path collision")
        _copy_artifacts(source, target, {ref["path"]: ref for ref in refs})
    for name in ("named-all-corpus.json", "future-corpus.json"):
        _require(not (bundle / name).exists(), f"{name}: export artifact path collision")
        shutil.copyfile(_file(bundle, f"coverage-source/{name}"), bundle / name)
    return bundle


def _copy_worktree_sources(target, repos):
    import shutil
    import subprocess

    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=repos.processor).decode().split("\0")[:-1]
    files = sorted(set(paths))
    for relative in files:
        source = repos.processor / _relative(relative)
        if not source.exists() and not source.is_symlink():
            # A deletion is part of the already checked worktree diff.
            continue
        destination = target / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination, follow_symlinks=False)


def _prepare_cli(plan_path, output, repos=None):
    import shutil

    plan = _read(plan_path)
    source = _bundle_source(plan_path)
    source_inventory = plan["artifacts"]
    generated = None
    if source_inventory == []:
        if source != plan_path.parent / "bundle":
            generated = _fresh_output(output, repos)
            source = _generate_bundle(plan, plan_path, generated, repos)
        _require(not source.is_symlink(), "exported bundle is a symbolic link")
        paths = sorted(source.rglob("*"))
        _require(not any(path.is_symlink() for path in paths), "exported bundle contains a symbolic link")
        plan["artifacts"] = [_reference(source, path) for path in paths if path.is_file()]
        _require(plan["artifacts"], "empty exported bundle")
    units, _ = _plan(plan, source)
    inventory = _inventory(plan)
    difference = _preparation_diff(plan_path, plan, source, inventory)
    if "export-logs/exits.json" in inventory:
        _verify_export_commands(plan["config"], _file(source, "export-logs/exits.json"))
    _prepared_input_keys(plan, units, source, inventory)
    if generated is None:
        directory = _fresh_output(output, repos)
        bundle = directory / "bundle"
        bundle.mkdir()
        _copy_artifacts(source, bundle, inventory)
    else:
        directory, bundle = generated, source
    _write(directory / "expected-diff.json", difference)
    if source_inventory == []:
        _write(directory / "execution-plan.json", plan)
    else:
        shutil.copyfile(plan_path, directory / "execution-plan.json")
    _plan(_read(directory / "execution-plan.json"), bundle)
    print(f"prepared {len(plan['units'])} parts; {len(inventory)} artifacts")


def _pack_worker(plan_path, bundle, output, parts, stages, reuse_dir=None, previous_results=None, *, repos=None):
    """選んだ部分と段が読む束の資料を詰める。資料は段ごとに決まるので、同じ段の部分は束を作り直さずに移せる。"""
    import shutil

    plan = _read(plan_path)
    units, _ = _plan(plan, bundle)
    _require(_distributed(plan), "pack-worker needs a version 2 plan")
    parts, stages = list(parts or ()), list(stages or ())
    _require(parts or stages, "pack-worker needs --part or --stage")
    _require(set(parts) <= units.keys(), f"unknown parts: {sorted(set(parts) - units.keys())}")
    known = {unit["stage"] for unit in units.values()}
    _require(set(stages) <= known, f"unknown stages: {sorted(set(stages) - known)}")
    _require(reuse_dir is not None or previous_results is None, "--previous-results needs --reuse")
    chosen = set(stages) | {units[identifier]["stage"] for identifier in parts}
    refs = {row["path"]: row for row in plan["artifacts"]}
    needed = set().union(*(_needed_artifacts(stage, refs) for stage in chosen))
    output = _fresh_output(output, repos)
    (output / "bundle").mkdir()
    _copy_artifacts(bundle, output / "bundle", {path: refs[path] for path in sorted(needed)})
    shutil.copyfile(plan_path, output / "execution-plan.json")
    print(f"packed {len(chosen)} stages: {len(needed)} verified input artifacts")
    if reuse_dir is not None:
        reuse = _load_reuse(reuse_dir, plan_path)
        target = output / "reuse"
        target.mkdir()
        for name in ("reuse.json", "previous-plan.json", "previous-source.diff"):
            if (reuse_dir / name).is_file():
                shutil.copyfile(reuse_dir / name, target / name)
        # 束の段の全部分の写しを詰める。どの機械で走らせても、同じ束から写せるようにするためである。
        mine = {identifier for identifier, unit in units.items() if unit["stage"] in chosen}
        inputs = [entry for entry in reuse["inputs"].values() if entry["unit"] in mine]
        for entry in inputs:
            part = _reused_part_file(reuse, entry)
            result = _relative(entry["source"]["result"])
            cited = target / "previous" / result
            if not cited.exists():
                cited.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(reuse_dir / "previous" / result, cited)
            if previous_results is not None:
                _copy_artifacts(previous_results / result.parent, target / "sources" / result.parent,
                                _input_files(part, entry["position"]))
        reused = [entry for entry in reuse["reused"].values() if entry["unit"] in mine]
        for entry in reused if previous_results is not None else ():
            result = _relative(entry["source"]["result"])
            path = previous_results / result
            _require(digest(path) == entry["source"]["partSha256"], f"{entry['unit']}: cited part differs")
            cited = {row["path"]: row for row in _read(path)["artifacts"]}
            cited["part.json"] = _reference(path.parent, path)
            _copy_artifacts(path.parent, target / "sources" / result.parent, cited)
        copied = "copied" if previous_results is not None else "cited; run-worker reads --reuse-sources"
        print(f"packed {len(inputs)} reused surface inputs and {len(reused)} reused parts ({copied})")


def _reuse_groups(plan, queue, reuse):
    """依存でつながる再利用の段の組。組の全員がこの実行の対象のときだけ写す。"""
    if reuse is None:
        return []
    units = {unit["id"]: unit for unit in plan["units"]}
    links = defaultdict(set)
    for identifier in reuse["reused"]:
        for dep in units[identifier]["dependsOn"]:
            if dep in reuse["reused"]:
                links[identifier].add(dep)
                links[dep].add(identifier)
    groups, seen = [], set()
    for identifier in reuse["reused"]:
        if identifier in seen:
            continue
        group, pending = [], [identifier]
        while pending:
            current = pending.pop()
            if current not in seen:
                seen.add(current)
                group.append(current)
                pending.extend(links[current])
        if all(member in queue for member in group):
            groups.append(sorted(group, key=list(units).index))
    return groups


def _existing_build(path, plan_sha, unit, plan, tools, machine):
    """この機械の出力先に済んだビルドがあれば読み直し、今の実行ファイルが記録と同じことを確かめる。

    同じ機械で run-worker を二度起動しても、Lean のビルドを繰り返さないためである。ビルドの後に
    実行ファイルが変わっていれば、記録のビルドと使う部分の実行ファイルが食い違うので断る。
    """
    import platform

    _require((path / "part.json").is_file(), f"{unit['id']}: incomplete build output; move {path} aside")
    try:
        _part(path / "part.json", plan_sha, unit, plan, tools)
    except (AssertionError, KeyError, OSError, TypeError, ValueError) as error:
        raise ValueError(f"{unit['id']}: existing build did not pass ({error}); move {path} aside") from error
    part = _read(path / "part.json")
    environment = part["environment"]
    _require(environment["worker"] == machine and environment["node"] == platform.node(),
             f"{unit['id']}: existing build belongs to another machine or node")
    for name in sorted(_build_outputs(unit["stage"])):
        recorded = [row["sha256"] for row in part["toolArtifacts"] if row["name"] == name]
        _require(recorded == [digest(_tool_file(name))],
                 f"{unit['id']}: {name} changed since its build part; move {path} aside")


# run-worker が出力先に置く錠。同じ出力先を二つの run-worker が同時に使うと、ビルドの記録と部分の
# 出力が混ざるためである。異常終了で残った錠は、中の PID とホスト名で走っていないことを確かめてから
# 操作者が消す（BenitoiteFormal/README.md「複数機での実行」）。
_WORKER_LOCK = "run-worker.lock"


def _run_worker(plan_path, bundle, machine, jobs, output, parts, reuse_dir=None, reuse_sources=None, *, repos=None):
    """出力先に排他の錠を作ってから _run_worker_locked を走らせ、終わったら錠を消す。"""
    import platform

    repos = resolve_roots() if repos is None else repos
    output = _processor_output(output, repos)
    output.mkdir(parents=True, exist_ok=True)
    lock = output / _WORKER_LOCK
    try:
        descriptor = os.open(lock, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    except FileExistsError:
        raise ValueError(f"{lock}: another run-worker uses this output, or a stopped one left the lock; "
                         "remove it after checking that the PID on the host in it is not running") from None
    with os.fdopen(descriptor, "w", encoding="utf-8") as stream:
        json.dump(dict(pid=os.getpid(), host=platform.node(), machine=machine), stream)
    try:
        return _run_worker_locked(plan_path, bundle, machine, jobs, output, parts, reuse_dir, reuse_sources, repos=repos)
    finally:
        lock.unlink(missing_ok=True)


def _run_worker_locked(plan_path, bundle, machine, jobs, output, parts, reuse_dir=None, reuse_sources=None, *, repos=None):
    """一台の機械で、選んだ部分と、それが要るこの機械のビルドを走らせる。

    ビルドは出力先の machines/<機械の名前>/ に置き、ビルド以外の部分は出力先の直下に置く。
    出力先に止めの印 stop を置くと、走っている部分の終わりを待ち、新しい部分を起動せずに終わる。
    """
    from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

    plan = _read(plan_path)
    units, tools = _plan(plan, None)
    _require(_distributed(plan), "run-worker needs a version 2 plan")
    machine = _machine_name(machine)
    _require(type(jobs) is int and jobs > 0, "--jobs must be a positive integer")
    parts = list(parts or ())
    _require(parts and len(set(parts)) == len(parts) and set(parts) <= units.keys(),
             "run-worker needs distinct planned --part IDs")
    repos = resolve_roots() if repos is None else repos
    output = _processor_output(output, repos)
    output.mkdir(parents=True, exist_ok=True)
    stop = output / "stop"
    _require(not stop.exists(), f"remove the stop marker before starting: {stop}")
    if os.environ.get("BENITOITE_FORMAL_LAKE_WRAPPER"):
        _require(jobs == 1, "a shared Lake lock requires one worker slot")
    # 持っていない段の部分は、起動する前に束の資料の照合で断る。そのときは段を足した束を作って送る。
    inventory = _inventory(plan)
    declared = {row["path"] for row in plan["artifacts"]}
    for path in sorted(set().union(*(_needed_artifacts(units[identifier]["stage"], declared) for identifier in parts))):
        _artifact(bundle, inventory[path])
    _require(reuse_dir is not None or reuse_sources is None, "--reuse-sources needs --reuse")
    reuse = _load_reuse(reuse_dir, plan_path, reuse_sources) if reuse_dir is not None else None
    builds_root = output / "machines" / machine

    def location(identifier):
        return (builds_root if _is_build_stage(units[identifier]["stage"]) else output) / identifier

    def requires(identifier):
        return {*units[identifier]["dependsOn"], *_build_dependencies(units[identifier], units, plan)}

    selected = set(parts)
    groups = _reuse_groups(plan, selected, reuse)
    keyed = {}
    for group in groups:
        # 鍵に入れた Lean の道具は、この機械の今のビルドが済んでから測る。
        names = {tool for member in group for tool in reuse["reused"][member]["components"]["tools"]}
        keyed[tuple(group)] = {identifier for identifier, unit in units.items() if unit["stage"].startswith("build-")
                               and unit["stage"].removeprefix("build-") in names}
    # 要るビルドを推移的に求める。ビルド以外の依存は、同じ出力先に先に置くか、同じ起動で選ぶ。
    work, pending = set(selected), [*selected, *(build for builds in keyed.values() for build in builds)]
    while pending:
        current = pending.pop()
        work.add(current)
        pending.extend(dep for dep in _build_dependencies(units[current], units, plan) if dep not in work)
    plan_sha = digest(plan_path)
    state = {}
    for identifier in sorted(work, key=list(units).index):
        if not location(identifier).exists():
            continue
        _require(_is_build_stage(units[identifier]["stage"]), f"{identifier}: worker part output already exists")
        _existing_build(location(identifier), plan_sha, units[identifier], plan, tools, machine)
        state[identifier] = dict(code=0, error=None, existing=True)
        print(f"{identifier}: using the existing build on {machine}", flush=True)
    queue = {identifier: units[identifier] for identifier in units if identifier in work and identifier not in state}
    exits = output / f"worker-{machine}-exits.json"
    # 同じ出力先で前に走らせた部分の記録を残す。
    prior = _read(exits) if exits.is_file() else {}
    environment = None
    fallbacks = []
    active = {}
    stopping = False

    def record():
        _write(exits, {**prior, **state})

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while queue or active:
            for group in list(groups):
                builds = {dep for member in group for dep in _build_dependencies(units[member], units, plan)}
                builds |= keyed[tuple(group)]
                if any(dep not in state for dep in builds):
                    continue
                groups.remove(group)
                if any(state[dep]["code"] for dep in builds):
                    continue
                if environment is None:
                    environment = _current_environment(plan, machine, repos)
                failure = _adopt_units(group, reuse, plan, output, environment)
                if failure is None:
                    for id_ in group:
                        del queue[id_]
                        state[id_] = dict(code=0, error=None, reused=True)
                    print(f"reused {', '.join(group)}", flush=True)
                else:
                    fallbacks.append(dict(parts=group, reason=failure))
                    _write(output / f"worker-{machine}-reuse-fallbacks.json", fallbacks)
                    print(f"rerun {', '.join(group)}: {failure}", file=sys.stderr, flush=True)
            if not queue and not active:
                break
            if not stopping and stop.exists():
                stopping = True
                print(f"stop requested; waiting for {len(active)} running parts", file=sys.stderr, flush=True)
            if stopping:
                launchable = []
                if not active:
                    for id_ in list(queue):
                        del queue[id_]
                        state[id_] = dict(code=1, error="not started: stop requested", notStarted=True)
                    print("not started: " + " ".join(sorted(identifier for identifier, row in state.items()
                                                            if row.get("notStarted"))), file=sys.stderr, flush=True)
                    break
            else:
                ready = [(id_, unit) for id_, unit in queue.items() if (work & requires(id_)) <= state.keys()]
                _require(not queue or active or ready, "worker dependencies are cyclic")
                # ビルドは同じ出力先を書き、比較はそこから実行するため重ねない。
                builds = [item for item in ready if _is_build_stage(item[1]["stage"])]
                active_build = any(_is_build_stage(stage) for _, stage in active.values())
                if active_build or (active and builds):
                    launchable = []
                else:
                    launchable = builds[:1] if builds else ready
            for id_, unit in launchable[:jobs - len(active)]:
                del queue[id_]
                # A failed dependency with a part report is read and recorded as notReached by run.
                absent = [dep for dep in sorted(requires(id_)) if not (location(dep) / "part.json").is_file()]
                if absent:
                    state[id_] = dict(code=1, error=f"missing dependency reports: {absent}")
                    print(f"{id_}: {state[id_]['error']}", file=sys.stderr)
                else:
                    future = pool.submit(_run_plan, plan_path, bundle, id_, location(id_), machine=machine, repos=repos,
                                         reuse=reuse)
                    active[future] = id_, unit["stage"]
            if active:
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for future in done:
                    id_, _ = active.pop(future)
                    try:
                        state[id_] = dict(code=future.result(), error=None)
                    except (AssertionError, CalledProcessError, KeyError, OSError, TypeError, ValueError) as error:
                        state[id_] = dict(code=1, error=str(error))
                        print(f"{id_}: {error}", file=sys.stderr)
            record()
    record()
    return int(any(status["code"] for status in state.values()))


def _attempt_selections(plan, root, plan_sha):
    """置き場の部分から採る部分と試行の連鎖を作る。複数機の計画は collect の置き場の形を読む。"""
    if not _distributed(plan):
        selections = []
        for path in sorted(root.rglob("part.json")):
            document = _read(path)
            ref = _reference(root, path)
            _exit(document["exit"])
            selections.append(dict(id=document["id"], resultPath=ref["path"], sha256=ref["sha256"], attempts=[
                dict(ref, outcome="passed", cause=None, fix=None, rerunOf=None, record="results.md")]))
        _require(len(selections) == len(plan["units"]), "missing, extra or repeated part attempts")
        return selections
    units = {unit["id"]: unit for unit in plan["units"]}
    chains = _collect_chains(root, plan_sha)
    attempt_paths = {attempt["path"] for chain in chains.values() for attempt in chain["attempts"]}
    selections, failed = [], set()
    for path in sorted(root.rglob("part.json")):
        relative = path.relative_to(root)
        parts = relative.parts
        if parts[0] == "failed":
            failed.add(relative.as_posix())
            continue
        if len(parts) == 2 and parts[0] in units and not _is_build_stage(units[parts[0]]["stage"]):
            identifier, machine = parts[0], None
        elif (len(parts) == 4 and parts[0] == "machines" and parts[2] in units
              and _is_build_stage(units[parts[2]]["stage"])):
            machine, identifier = _machine_name(parts[1]), parts[2]
        else:
            raise ValueError(f"misplaced part result: {relative}")
        document = _read(path)
        _require(document["id"] == identifier, f"{relative}: part ID differs from its directory")
        ref = _reference(root, path)
        _exit(document["exit"])
        key = identifier if machine is None else f"{machine}/{identifier}"
        chain = chains.pop(key, None)
        earlier = [] if chain is None else chain["attempts"]
        _require(chain is None or chain["adopted"] == ref["sha256"], f"{key}: adopted part differs from collect.json")
        attempts = [*earlier, dict(ref, outcome="passed", cause=None, fix=None,
                                   rerunOf=earlier[-1]["sha256"] if earlier else None, record="results.md")]
        selections.append(dict(id=identifier, machine=document["environment"]["worker"] if machine is None else machine,
                               resultPath=ref["path"], sha256=ref["sha256"], attempts=attempts))
    _require(not chains, f"attempt chains without an adopted part: {sorted(chains)}")
    _require(failed == attempt_paths, f"failed attempts not in collect.json: {sorted(failed - attempt_paths)}")
    return selections


def _collect_chains(root, plan_sha):
    """collect.json の試行の連鎖。鍵はビルド以外が部分の ID、ビルドが <機械の名前>/<部分の ID>。"""
    path = root / "collect.json"
    if not path.is_file():
        return {}
    document = _read(path)
    _fields(document, "version planSha256 chains", "collect record")
    _require(document["version"] == 1 and document["planSha256"] == plan_sha, "collect.json belongs to another plan")
    chains = {}
    for chain in document["chains"]:
        _fields(chain, "id machine adopted attempts", "attempt chain")
        key = chain["id"] if chain["machine"] is None else f"{_machine_name(chain['machine'])}/{chain['id']}"
        _require(key not in chains and _sha(chain["adopted"]) and chain["attempts"], f"{key}: invalid attempt chain")
        chains[key] = chain
    return chains


def _collect(plan_path, store, sources, reruns, causes, fixes, repos=None):
    """各機の run-worker の出力先を一つの置き場へ重ね、走らせ直した部分の試行の連鎖を collect.json に作る。

    同じ名前の部分のディレクトリは、中身がすべて同じなら一つにまとめ、違えば断る。上書きを見落とさない
    ためである。走らせ直す前の失敗した試行は --attempt で渡し、原因と修正を --cause と --fix で記す。
    機械を替えて走らせ直した場合も、資源の不足か判定の失敗かによらず、採用した試行だけでなく
    失敗した試行とその原因を残す（設計書 07-03「Recording and citing results」）。
    """
    import shutil

    plan = _read(plan_path)
    plan_sha = digest(plan_path)
    units, tools = _plan(plan, None)
    _require(_distributed(plan), "collect needs a version 2 plan")
    sources, reruns, causes, fixes = (list(values or ()) for values in (sources, reruns, causes, fixes))
    _require(sources or reruns, "collect needs --source or --attempt")
    _require(len(reruns) == len(causes) == len(fixes), "each --attempt needs one --cause and one --fix")
    store = _processor_output(store, repos)
    store = store.resolve()
    # 置き場の中で run-worker（named-final など）が走っている間に重ねないよう、置き場の錠も見る。
    _require(not (store / _WORKER_LOCK).exists(),
             f"{store}: run-worker is still running or left {_WORKER_LOCK}; see BenitoiteFormal/README.md")
    passed = dict(code=0, signal=None, timedOut=False)
    logs = re.compile(rf"worker-(?:{_MACHINE.pattern})-(?:exits|reuse-fallbacks)\.json")

    def files(directory):
        found = {}
        for path in sorted(directory.rglob("*")):
            _require(not path.is_symlink(), f"{path}: symbolic link in a part output")
            if path.is_file():
                found[path.relative_to(directory).as_posix()] = digest(path)
        return found

    def part_directories(source):
        found = {}
        for child in sorted(source.iterdir()):
            if child.is_file() and not child.is_symlink() and (child.name == "stop" or logs.fullmatch(child.name)):
                continue
            _require(child.is_dir() and not child.is_symlink(), f"{source}: unexpected entry {child.name}")
            if child.name == "machines":
                for machine in sorted(child.iterdir()):
                    _require(machine.is_dir() and not machine.is_symlink(), f"{machine}: unexpected entry")
                    _machine_name(machine.name)
                    for build in sorted(machine.iterdir()):
                        _require(build.is_dir() and not build.is_symlink() and build.name in units
                                 and _is_build_stage(units[build.name]["stage"]), f"{build}: unexpected build directory")
                        found[f"machines/{machine.name}/{build.name}"] = build
            else:
                _require(child.name in units and not _is_build_stage(units[child.name]["stage"]),
                         f"{source}: unexpected entry {child.name}")
                found[child.name] = child
        return found

    def report(directory, label):
        path = directory / "part.json"
        _require(path.is_file(), f"{label}: incomplete part output without part.json")
        document = _read(path)
        _require(document.get("planSha256") == plan_sha and document.get("id") == directory.name,
                 f"{label}: part belongs to another plan or ID")
        return document

    # 試行の連鎖を含め、先にすべてを元の場所で照合し、照合を通ってから写す。途中で断っても置き場を
    # 変えず、同じ引数を直してやり直せるようにするためである。
    copies = {}
    for source in sources:
        source = source.absolute()
        _require(source.is_dir() and source.resolve() != store, f"{source}: invalid collect source")
        _require(not (source / _WORKER_LOCK).exists(),
                 f"{source}: run-worker is still running or left {_WORKER_LOCK}; see BenitoiteFormal/README.md")
        for relative, directory in part_directories(source).items():
            document = report(directory, f"{source}/{relative}")
            _require(document["exit"] == passed, f"{source}/{relative}: failed part; move it out of the output "
                     "and pass it with --attempt after running it again")
            listing = files(directory)
            existing = store / relative
            if relative in copies:
                _require(copies[relative][1] == listing, f"{relative}: two sources hold different contents")
                continue
            if existing.exists():
                _require(files(existing) == listing, f"{relative}: the store holds different contents")
                continue
            copies[relative] = directory, listing
    record_path = store / "collect.json"
    chains = _collect_chains(store, plan_sha) if record_path.is_file() else {}
    added = defaultdict(list)
    for text, cause, fix in zip(reruns, causes, fixes):
        key, separator, directory = text.partition("=")
        _require(separator and directory, f"--attempt takes ID=DIRECTORY or MACHINE/ID=DIRECTORY: {text}")
        machine, _, identifier = key.rpartition("/")
        _require(identifier in units and bool(machine) == _is_build_stage(units[identifier]["stage"]),
                 f"{key}: a build attempt is MACHINE/ID and another attempt is ID")
        if machine:
            _machine_name(machine)
        _require(_string(cause) and _string(fix), f"{key}: the attempt needs a cause and a fix")
        _require(key not in chains, f"{key}: the store already records an attempt chain")
        failed = Path(directory).absolute()
        _require(failed.is_dir() and not failed.resolve().is_relative_to(store),
                 f"{failed}: invalid failed attempt directory")
        document = report(failed, str(failed))
        _require(document["exit"] != passed, f"{failed}: the attempt passed; collect it with --source")
        files(failed)
        outcome = _failed_attempt(failed / "part.json", plan_sha, units[identifier], plan, tools)
        added[key].append((failed, cause, fix, outcome, document))
    rows, targets = [], []
    for key, entries in added.items():
        relative = key if "/" not in key else "machines/" + key
        machine, _, identifier = key.rpartition("/")
        adopted_path = (copies[relative][0] if relative in copies else store / relative) / "part.json"
        _require(adopted_path.is_file(), f"{key}: the adopted passed part is missing from the sources and the store")
        adopted = _read(adopted_path)
        _require(adopted["exit"] == passed, f"{key}: the adopted part did not pass")
        attempts, previous = [], None
        for number, (failed, cause, fix, outcome, document) in enumerate(entries):
            if machine:
                # ビルドは機械ごとの結果なので、その機械（名前と node）の失敗の試行だけを連鎖に付ける。
                _require(document["environment"]["worker"] == machine
                         and document["environment"]["node"] == adopted["environment"]["node"],
                         f"{key}: the failed build attempt belongs to another machine or node")
            target = store / "failed" / relative / f"{number:04d}"
            _require(not target.exists(), f"{target}: failed attempt already exists")
            ref = dict(_reference(failed, failed / "part.json"),
                       path=target.relative_to(store).as_posix() + "/part.json")
            attempts.append(dict(ref, outcome=outcome, cause=cause, fix=fix, rerunOf=previous, record="results.md"))
            previous = ref["sha256"]
            targets.append((failed, target))
        rows.append(dict(id=identifier, machine=machine or None, adopted=digest(adopted_path), attempts=attempts))
    for relative, (directory, _) in copies.items():
        (store / relative).parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(directory, store / relative)
    for failed, target in targets:
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(failed, target)
    if rows or not record_path.is_file():
        store.mkdir(parents=True, exist_ok=True)
        previous_rows = _read(record_path)["chains"] if record_path.is_file() else []
        _write(record_path, dict(version=1, planSha256=plan_sha, chains=[*previous_rows, *rows]))
    print(f"collected {len(copies)} part directories into {store}; {len(rows)} attempt chains")


def _merge_cli(plan_path, bundle, attempts, output, reuse_dir=None, final=False, *, repos=None):
    import shutil

    _require(not (final and reuse_dir is not None), "the final relation state must rerun every part without --reuse")
    plan = _read(plan_path)
    reuse = _load_reuse(reuse_dir, plan_path) if reuse_dir is not None else None
    _plan(plan, bundle)
    if plan["profile"] == "full":
        _full_stages(plan)
    bundle_refs = _inventory(plan)
    difference = _preparation_diff(plan_path, plan, bundle, bundle_refs)
    if (attempts / "results.json").exists():
        approved = _read(attempts / "results.json")
        selections, judgment = approved["parts"], approved["judgment"]
    else:
        selections = _attempt_selections(plan, attempts, digest(plan_path))
        judgment = dict(date=date.today().isoformat(), reviewer="merge", base=plan["base"],
                        relatedChanges=[], rationale="照合した各部分の初回結果", reused=[])
    merged = _merge(plan_path, bundle, attempts, selections, judgment, reuse)
    directory = _fresh_output(output, repos)
    result_bundle = directory / "bundle"
    result_bundle.mkdir()
    _copy_artifacts(bundle, result_bundle, bundle_refs)
    refs = {ref["path"]: ref for ref in merged["artifacts"]}
    for part in selections:
        for attempt in part["attempts"]:
            ref = {field: attempt[field] for field in ("path", "bytes", "sha256")}
            refs[ref["path"]] = ref
            if attempt["outcome"] != "passed":
                path = Path(ref["path"])
                for child in _read(attempts / path)["artifacts"]:
                    artifact = _relocate(child, path.parent)
                    _require(artifact["path"] not in refs, "retry artifact path overlaps another attempt")
                    refs[artifact["path"]] = artifact
    _copy_artifacts(attempts, directory, refs)
    if reuse is not None:
        published = directory / "reuse"
        published.mkdir()
        for name in ("reuse.json", "previous-plan.json", "previous-source.diff"):
            if (reuse_dir / name).is_file():
                shutil.copyfile(reuse_dir / name, published / name)
        if (reuse_dir / "previous").is_dir():
            shutil.copytree(reuse_dir / "previous", published / "previous")
    shutil.copyfile(plan_path, directory / "execution-plan.json")
    _write(directory / "expected-diff.json", difference)
    _write(directory / "results.json", merged)
    _write_root_manifests(directory, plan, merged)
    (directory / "results.md").write_text("# 形式化の比較\n\n" +
                                          "\n".join(f"- {part['id']} [{part['resultPath']}]({part['resultPath']})"
                                                    for part in selections) + "\n", encoding="utf-8")
    _verify(plan_path, result_bundle, directory)
    print(f"merged {len(selections)} parts; {merged['counts']}")
    for row in merged["attemptP1Violations"]:
        print(f"P1 violation in a failed attempt of {row['part']} ({row['attempt']}): {len(row['rows'])} rows",
              file=sys.stderr)
    if "productionLimit" in merged:
        print(f"production limit: {merged['productionLimit']}")


def _verify_cli(plan_path, output, final=False, *, repos=None):
    output = _processor_output(output, repos)
    saved_plan = output / "execution-plan.json"
    _require(digest(saved_plan) == digest(plan_path), "published plan SHA-256 differs")
    plan = _read(saved_plan)
    bundle = output / "bundle"
    inventory = _inventory(plan)
    if "export-logs/exits.json" in inventory:
        _artifact(bundle, inventory["export-logs/exits.json"])
        _verify_export_commands(plan["config"], bundle / "export-logs/exits.json")
    _require((output / "expected-diff.json").is_file(), "missing published expected-diff.json")
    difference = _preparation_diff(saved_plan, plan, bundle, inventory)
    _require(difference == _preparation_diff(plan_path, plan, bundle, inventory),
             "published expected-diff differs from preparation")
    if plan["profile"] == "full":
        _full_stages(plan)
    merged = _verify(saved_plan, bundle, output)
    _require(not (final and "reuse" in merged), "the final relation state contains reused parts or inputs")
    manifests = _root_manifests(output, plan, merged)
    _require(set(path.name for path in (output / "manifests").iterdir()) == set(manifests),
             "published manifest set differs")
    for name, expected in manifests.items():
        _require(_read(output / "manifests" / name) == expected, f"{name}: manifest differs on read-back")


def _root_manifests(directory, plan, merged):
    refs = {name: [] for name in ("desugar", "coverage", "interval")}
    for row in plan["artifacts"]:
        name = _stage_destination(row["path"]).partition("/")[0]
        if name not in ("coverage", "interval"):
            name = "desugar"
        refs[name].append(dict(row, path=f"bundle/{row['path']}"))
    for row in merged["artifacts"]:
        _, sep, tail = row["path"].partition("/data/")
        name = tail.partition("/")[0] if sep else "desugar"
        if name not in ("coverage", "interval"):
            name = "desugar"
        refs[name].append(row)
    if plan["profile"] == "full":
        _require(all(refs.values()) and merged["counts"]["matched"] > 0,
                 "full result is missing artifacts or comparison rows")
        interval = next(row for row in merged["parts"] if row["id"].startswith("interval-manifest-"))
        _verify_interval_data(directory / Path(interval["resultPath"]).parent / "data")
    return {f"{name}.json": dict(version=1, root=name, planSha256=merged["planSha256"], artifacts=rows)
            for name, rows in refs.items()}


def _write_root_manifests(directory, plan, merged):
    (directory / "manifests").mkdir()
    for name, manifest in _root_manifests(directory, plan, merged).items():
        _write(directory / "manifests" / name, manifest)


def _whole_budget_diagnostic(observed):
    diagnostics = observed["diagnostics"]
    _require(observed["accepted"] is False and len(diagnostics) == 1 and observed["limits"] is None,
             "whole-budget input did not report one Rust diagnostic under default limits")
    [diagnostic] = diagnostics
    _require(diagnostic["code"] == "Some(E0519)", "whole-budget Rust diagnostic differs")
    # 打ち切りの範囲と資源は同じ予算超過の項目で照合する（設計書 02-10「Internal representation of diagnostics」）。
    budget = diagnostic["data"]["scope"]["budget"]
    _require(isinstance(budget, list)
             and any(item["scope"] == "whole" and item["resource"] == "operations" for item in budget),
             "whole-budget Rust diagnostic differs")


def _budget_source_inventory(root):
    reports = _unique(_read(root / "source-artifacts.json"), lambda row: row["file"], "budget sources")
    expected = {f"{name}.bnt" for name in ("budget-at-limit", "budget-past-limit", "budget-past-limit-counterpart",
                                           "budget-whole-inner", "budget-whole-inner-counterpart")}
    _require(reports.keys() == expected, "whole-budget source set differs")
    for name, row in reports.items():
        _fields(row, "file bytes sha256", "budget source")
        _artifact(root, dict(path=name, bytes=row["bytes"], sha256=row["sha256"]))


def _whole_budget_observed(exported):
    observed = _unique(_read(exported / "rust-observed.json"), lambda row: row["name"],
                       "Rust budget cases")["budget-whole-inner"]
    _whole_budget_diagnostic(observed)
    return observed


def _budget_whole_part(directory, bundle, unit, config):
    import runpy

    name = "budget-whole-inner"
    _budget_source_inventory(bundle / "whole-budget/source")
    key = dict(group="golden", input=name)
    row_key = dict(key, kind="program", name=None)
    _require(unit["keys"] == [key] and unit["rowKeys"] == [row_key], "invalid whole-budget part keys")
    exported = bundle / "whole-budget/at-entry"
    observed = _whole_budget_observed(exported)
    files = [exported / name / f"named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib")]
    documents, indexes = _exchange_inputs(files, config)
    _require(list(indexes[0]) == [_input_key(key)], "budget input key differs")
    _require(indexes[0][_input_key(key)]["scopeAcceptance"]["limits"] ==
             dict(body=dict(operations=16384, items=512), whole=dict(operations=65536, items=2048)),
             "whole-budget input has different analysis limits")
    mutation_file = formal_root() / "scripts/check/at_mutations.py"
    mutate = runpy.run_path(str(mutation_file))["mutate"]
    mutation = observed["mutation"]
    mutate(documents[0], mutation)
    corpus = directory / "corpus.json"
    _write(corpus, documents[0])
    actual = directory / "surface.json"
    argv = [formal_root() / ".lake/build/bin/surfaceCheck", corpus, *files[1:], "golden", name, actual]
    commands = []
    _execute(directory, key, argv, config["timeoutSeconds"]["budgetWholeInner"]["value"], commands)
    return [_budget_whole_row(directory, unit, commands[0], observed, config)], commands


def _scope_runs_match(report, observed, definition):
    """Lean の surfaceCheck の scopeRuns と、Rust の既定上限の観測の scopeRuns を比べる。

    Rust の観測は対象の本体一つであり、Lean の鍵は交換の定義の名前である。Lean の側で
    その定義の要素を一つだけ選び、legacy と at の stopped と wholeOperations を比べる。
    """
    rows = [row for row in report.get("scopeRuns", ()) if row["key"] == dict(definition=definition, surfacePreorder=0)]
    rust = [row for row in observed["budget"] if row.get("defaultLimits") is True]
    if len(rows) != 1 or len(rust) != 1 or len(rust[0]["scopeRuns"]) != 1:
        return False
    [lean], [mine] = rows, rust[0]["scopeRuns"]
    return all(lean[run] == mine[run] for run in ("legacy", "at"))


def _budget_whole_row(directory, unit, child, observed, config):
    _whole_budget_diagnostic(observed)
    process = child["exit"]
    actual = directory / "surface.json"
    rust = dict(status="rejected", code="E0519", location=None, detail=observed)
    lean = dict(status="unknown", code=None, location=None, detail=process)
    comparison, reason = "mismatched", "whole-budget comparison failed"
    witnesses = [child["artifact"]["path"]]
    if process["timedOut"]:
        reason = "budgetWholeInnerTimeout"
        if (_approved_budget_timeout(unit) and process == dict(code=None, signal=None, timedOut=True)
                and child["wallNanos"] >= config["timeoutSeconds"]["budgetWholeInner"]["value"] * 10**9):
            comparison = "notComparable"
    elif actual.is_file():
        verdict = _read(actual)["result"]
        witnesses.append(actual.name)
        if verdict["ok"] is True and process == dict(code=0, signal=None, timedOut=False):
            lean = dict(lean, status="accepted", detail=None)
        elif verdict["ok"] is False and process == dict(code=1, signal=None, timedOut=False):
            lean = dict(lean, status="rejected", detail=verdict)
            if "cover" in verdict and verdict["cover"]["reason"] == "budgetExceeded":
                lean["code"] = "E0519"
                # 旧の由来の解析と At の成功値の解析の最後の Run も、両側で同じであることを要求する。
                if _scope_runs_match(_read(actual), observed, verdict["cover"]["key"]["definition"]):
                    comparison, reason = "expectedRejection", "budgetExceeded"
                else:
                    reason = "scopeRunsDiffer"
    [row_key] = unit["rowKeys"]
    return dict(key=row_key, rust=rust, lean=lean, batch=None, proof=None, comparison=comparison,
                reason=reason, witnesses=witnesses)


def _budget_part_status(row, status):
    if row["comparison"] == "expectedRejection":
        _exit(status, expected=1)
    elif row["comparison"] != "notComparable":
        return status
    return dict(code=0, signal=None, timedOut=False)


_COMPARISON_TOOLS = {
    "coverage": "coverageDiff",
    "coverage-views": "coverageDiff",
    "coverage-program": "coverageProgramDiff",
    "desugar": "desugarDiff",
    "builtins": "builtinCheck",
}


def _comparison_sources(stage, bundle, declared, config):
    def read(name, version):
        _require(name in declared, f"{stage}: missing planned {name}")
        path = _file(bundle, name)
        return _exchange_version(path, version, config)

    if stage in ("coverage", "coverage-views"):
        stem = "named-all" if stage == "coverage" else "future"
        name = stem + "-corpus.json"
        exported = f"coverage-source/{name}"
        coverage = read(exported if exported in declared else name, "coverage")
        cases = _unique(coverage["cases"], lambda item: ("coverage", item["name"]), "coverage cases")
        return [(coverage, cases, "cases")]

    tables = []
    for name, role in (("corpus", "corpus"), ("builtins", "table"), ("stdlib", "table")):
        source = read(f"named-programs-{name}.json", role)
        index = _unique(source["inputs"], lambda row: (row["group"], row["name"]), f"{name} inputs")
        tables.append((source, index, "inputs"))
    order = list(tables[0][1])
    _require(all(list(table[1]) == order for table in tables), "program comparison sidecar order differs")
    if stage != "coverage-program":
        return tables
    coverage = read("named-programs-coverage.json", "coverage-program")
    cases = _unique(coverage["inputs"], lambda row: (row["group"], row["name"]), "program coverage")
    _require(list(cases) == order, "program coverage sidecar order differs")
    for key in order:
        if tables[0][1][key]["excluded"]:
            _require(cases[key]["matches"] == [] and cases[key]["bindings"] == [],
                     f"{key}: excluded input has coverage rows")
    return [(coverage, cases, "inputs"), tables[1]]


def _needed_artifacts(stage, declared):
    if stage in _gate_commands():
        prefixes = _gate_inputs(stage)
    elif stage in ("coverage", "coverage-views"):
        name = ("named-all" if stage == "coverage" else "future") + "-corpus.json"
        prefixes = ("coverage-source/" + name if "coverage-source/" + name in declared else name,)
    elif stage == "budget-whole-inner":
        prefixes = ("whole-budget",)
    else:
        roles = ["corpus", "builtins", "stdlib"]
        if stage == "coverage-program":
            roles.append("coverage")
        prefixes = tuple(f"named-programs-{role}.json" for role in roles)
    paths = set()
    for prefix in prefixes:
        matched = {path for path in declared if not prefix or path == prefix or path.startswith(prefix + "/")}
        _require(matched, f"{stage}: missing planned inputs for {prefix}")
        paths.update(matched)
    return paths


def _unit_tools(stage):
    gates = _gate_commands()
    if stage in gates:
        return _command_tools(stage, gates[stage])
    if stage == "surface-all":
        return {"surfaceCheck", "surfaceCheckAll", "answer_proof_queries"}
    if stage == "budget-whole-inner":
        return {"surfaceCheck"}
    return {_COMPARISON_TOOLS[stage]}


def _compare_shard(directory, unit, sources, executable, timeout):
    stage = unit["stage"]
    order = [dict(group=g, input=name) for g, name in sources[0][1]]
    _require(order[unit["first"]:unit["last"]] == unit["keys"], f"{stage}: interval and input order differ")
    _require(unit["rowKeys"] == [dict(key, kind="program", name=None) for key in unit["keys"]],
             f"{stage}: expected one program row per comparison process")
    rows, commands = [], []
    for number, (key, row_key) in enumerate(zip(unit["keys"], unit["rowKeys"])):
        pair = _input_key(key)
        dest = directory / f"input-{number:04d}"
        dest.mkdir()
        args = []
        for i, (document, index, member) in enumerate(sources):
            file = dest / f"source-{i}.json"
            selected = dict(document, **{member: [index[pair]]})
            if member == "cases":
                # coverageDiff validates these totals before comparing the selected case.
                prefix = "future/random/" if stage == "coverage-views" else "random/"
                random_case = pair[1].startswith(prefix)
                selected.update(randomCases=int(random_case), boundaryCases=int(not random_case))
            _write(file, selected)
            args.append(file)
        raw = dest / "report.json"
        process = _execute(directory, key, [executable, *args, raw], timeout, commands)
        status, detail, comparison = "unknown", process, "mismatched"
        witnesses = [commands[-1]["artifact"]["path"]]
        if raw.is_file():
            observed = _read(raw)
            witnesses.append(raw.relative_to(directory).as_posix())
            if stage == "desugar":
                definitions = observed[pair[0]]["definitions"]
                selected = sources[0][1][pair]["definitions"]
                owns_input = sum(observed[pair[0]]["programs"].values()) == 1
                matched = owns_input and len(selected) > 0 and definitions == dict(
                    matched=len(selected), mismatched=0, outside=0, excluded=0) and not observed["mismatches"]
            elif stage == "builtins":
                matched = observed["checkedInputs"] == 1 and observed["errors"] == [] and (
                    observed["summaryMismatchCount"] == observed["nonconvergedCount"] == 0 and
                    [(r["group"], r["name"]) for r in observed["inputs"]] == [pair])
            else:
                count = 1
                if stage == "coverage-program":
                    selected = sources[0][1][pair]
                    count = len(selected["matches"]) + len(selected["bindings"])
                matched = count > 0 and observed["cases"] == observed["matched"] == count and (
                    observed["mismatched"] == observed["fuelExhausted"] == 0)
                if stage == "coverage-program":
                    matched = matched and observed["outOfScope"] == 0 and observed["inputs"] == 1
            if matched and process["code"] == 0:
                status, detail, comparison = "accepted", None, "matched"
            else:
                detail = observed
        rows.append(dict(key=row_key, rust=dict(status="accepted", code=None, location=None, detail=None),
                         lean=dict(status=status, code=None, location=None, detail=detail), batch=None, proof=None,
                         comparison=comparison, reason=None if comparison == "matched" else "comparison failed",
                         witnesses=witnesses))
    return rows, commands


def _check_dependencies(unit, units, directory, plan_sha, plan, tools, locate):
    """依存の部分を読み直して dependencies.json に記す。locate は依存の part.json の場所を返す。"""
    found = []
    for name in _dependency_ids(unit, units, plan):
        path = locate(name)
        ref = None
        try:
            observed = _reference(directory.parent, path)
            _artifact(directory.parent, observed)
            ref = observed
            _part(path, plan_sha, units[name], plan, tools)
            found.append(dict(id=name, artifact=ref, failure=None))
        except (AssertionError, KeyError, OSError, TypeError, ValueError) as error:
            found.append(dict(id=name, artifact=ref, failure=str(error)))
    _write(directory / "dependencies.json", found)
    return found


def _unreached_rows(unit, blocked):
    reason = "dependency failed: " + ", ".join(blocked)
    judgment = dict(status="notRun", code=None, location=None, detail=reason)
    return [dict(key=key, rust=judgment, lean=judgment, batch=None, proof=None,
                 comparison="notReached", reason=reason,
                 witnesses=["dependencies.json"]) for key in unit["rowKeys"]]


def _stage_inputs(units, stage, indexed):
    order = [dict(group=group, input=name) for group, name in indexed]
    planned = [key for unit in units.values() if unit["stage"] == stage for key in unit["keys"]]
    _require(planned == order, f"{stage}: planned parts do not cover the ordered inputs")


# lean-build（既定の lake build）が作る Lean の実行ファイル。build-<名前> の段もそれぞれ一つを作る。
_LEAN_EXECUTABLES = ("desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck",
                     "surfaceCheckAll", "intervalDiff")
_BUILD_OUTPUTS = {
    **{f"build-{tool}": f".lake/build/bin/{tool}" for tool in
       ("desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff", "surfaceCheck",
        "surfaceCheckAll", "intervalDiff")},
    "proof-rust-build": "debug/examples/answer_proof_queries",
    "build-cli": "debug/benitoite",
}
_GROUPS = ("op", "failure", "character")
_COVERAGE_STAGES = {"coverage-total": "report.json", "coverage-view-total": "future-report.json"}


def _cargo_output(roots=None, *, environ=None):
    env = os.environ if environ is None else environ
    root = processor_root(environ=env) if roots is None else roots.processor
    return (root / env.get("CARGO_TARGET_DIR", "target")).resolve()


def _stage_cargo_output(stage, roots=None, *, environ=None):
    # Cargo のテストが debug/benitoite を張り替えても、比較用 CLI の SHA-256 を保つ
    # （設計書 07-03「Recording and citing results」）。書き出し等が読む作業木の target/ は変えない。
    root = _cargo_output(roots, environ=environ)
    if stage == "build-cli":
        return root / "formal-cli"
    if stage.startswith("proof-rust-") or stage == "formal-check-test":
        return root / "formal-exchange"
    return root


def _tool_file(name):
    import shutil

    if name == "benitoite":
        return _stage_cargo_output("build-cli") / _BUILD_OUTPUTS["build-cli"]
    if name == "answer_proof_queries":
        return _solver_path()
    if f"build-{name}" in _BUILD_OUTPUTS:
        return formal_root() / _BUILD_OUTPUTS[f"build-{name}"]
    path = shutil.which(name)
    _require(path is not None, f"missing tool: {name}")
    return Path(path).resolve()


def _build_name(stage):
    if stage == "build-cli":
        return "benitoite"
    if stage == "proof-rust-build":
        return "answer_proof_queries"
    return stage.removeprefix("build-")


def _build_outputs(stage):
    """ビルドの段が作る実行ファイルの名前。lean-build は既定のターゲット（lakefile.toml）の七つを作る。"""
    if stage == "lean-build":
        return set(_LEAN_EXECUTABLES)
    return {_build_name(stage)} if stage in _BUILD_OUTPUTS else set()


# 台本の中で .lake/build/bin/ の実行ファイルを名前の変数で選ぶ段（BIN / tool の形）。どれを起動するかを
# 台本の文字列から決められないので、七つすべてを宣言する。宣言と台本の参照は自己検査
# （_test_stage_scripts）が突き合わせる。
_DYNAMIC_LEAN_STAGES = frozenset({
    "named-final", "range-sources", "range-budget", "batch5", "interval-collect", "interval", "interval-manifest",
    "named-accessor-range", "refinement-plain", *_NAMED_STAGES})
# 台本が実行ファイルを名前で直接起動する段（check_at.py・test_certificate_scan.py・test_entry_acceptance.py・
# test_proof_recheck.py・formal_regex_nfa.py）。
_SCRIPT_TOOLS = {
    "at-entry": {"desugarDiff", "surfaceCheck"},
    "at-runtime": {"desugarDiff", "surfaceCheck"},
    "certificate-scan": {"surfaceCheck"},
    "entry-acceptance": {"desugarDiff", "surfaceCheck"},
    "proof-recheck": {"surfaceCheckAll", "answer_proof_queries"},
    "regex-nfa": {"cargo", "lake"},
}


_LOCAL_AXIOM_STAGES = {"certificate-scan-axioms", "record-projection-axioms"}


def _command_tools(stage, spec):
    names = {spec.argv[0].removeprefix("$L/")}
    if stage in _LOCAL_AXIOM_STAGES:
        names.add("awk")
    names |= _build_outputs(stage)
    if stage.endswith("-independent") or stage in _DYNAMIC_LEAN_STAGES or stage.startswith("batch-profile-"):
        names.update(_LEAN_EXECUTABLES)
    if stage.startswith("range-"):
        names.add("intervalDiff")
    names |= _SCRIPT_TOOLS.get(stage, set())
    for arg in spec.argv:
        if arg.startswith("$L/"):
            names.add(arg.removeprefix("$L/"))
        elif arg.endswith("/answer_proof_queries"):
            names.add("answer_proof_queries")
        elif arg.endswith("/benitoite"):
            names.add("benitoite")
    if stage == "named-final" or stage in _NAMED_STAGES or stage.startswith("batch-profile-"):
        names.add("answer_proof_queries")
    return names


def _gate_inputs(stage):
    if stage in _NAMED_STAGES:
        stem = _NAMED_STAGES[stage]
        roles = ("corpus", "builtins", "stdlib", "coverage") if _NAMED_INPUTS[stem] else ("corpus", "builtins", "stdlib")
        return tuple(f"{stem}-{role}.json" for role in roles)
    if stage in _COVERAGE_STAGES:
        file = "named-all-corpus.json" if stage == "coverage-total" else "future-corpus.json"
        return (f"coverage-source/{file}",)
    if stage in {"program-desugar", "program-builtins", "program-coverage"}:
        return tuple(f"named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib", "coverage"))
    if stage.startswith("standard-") and stage.split("-")[-1].isdigit():
        return ("standard-bodies",)
    if stage.startswith("batch-profile-"):
        return (f"batch3/{stage.removeprefix('batch-profile-')}",)
    if stage == "resource-compare":
        return ("resource-trace",)
    if stage == "interval-collect":
        return ("named-programs-corpus.json", "independent-program-corpus.json", "named-programs-interval",
                "independent-program-interval", "interval", "coverage-source")
    if stage == "interval":
        return ("interval", "named-programs-interval", "independent-program-interval")
    if stage == "interval-manifest":
        return _gate_inputs("interval-collect") + ("batch3/g2", "range-sources", "range-budget")
    if stage == "result-annotations":
        return tuple(f"annotation-rejections-{role}.json" for role in ("corpus", "builtins", "stdlib"))
    if stage == "named-accessor-range":
        return tuple(f"{stem}-{role}.json" for stem in ("request-in", "effects", "methods")
                     for role in ("corpus", "builtins", "stdlib"))
    if stage in {"named-final", "p1-scope"}:
        return ("",)
    paths = {"at-entry": "at-entry", "at-runtime": "at-runtime", "entry-acceptance": "entry-acceptance",
             "refinement-plain": "refinement-check-core", "range-sources": "range-sources",
             "range-budget": "range-budget", "batch5": "batch5"}
    return (paths[stage],) if stage in paths else ()


def _stage_destination(path):
    if path.startswith("coverage-source/"):
        return "coverage/" + path.removeprefix("coverage-source/")
    if path.startswith(("interval/", "standard-bodies/", "batch2/")):
        return path
    return "desugar/" + path


def _stage_inputs_copy(stage, data, bundle, plan):
    import shutil

    inventory = {row["path"]: row for row in plan["artifacts"]}
    for prefix in _gate_inputs(stage):
        paths = [path for path in inventory if not prefix or path == prefix or path.startswith(prefix + "/")]
        _require(paths, f"{stage}: missing planned input {prefix}")
        for path in paths:
            target = data / _stage_destination(path)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(_file(bundle, path), target)
            _artifact(data, dict(inventory[path], path=target.relative_to(data).as_posix()))
    if stage in _COVERAGE_STAGES:
        [path] = _gate_inputs(stage)
        _exchange_version(data / _stage_destination(path), "coverage", plan["config"])
    elif stage == "program-coverage":
        _exchange_version(data / "desugar/named-programs-coverage.json", "coverage-program", plan["config"])


def _overlay_stage_reports(data, reports, names):
    import shutil

    for stage, source in reports.items():
        if stage in names:
            for relative in names[stage]:
                path = source / "data" / relative
                target = data / relative
                _require(path.is_file() or path.is_dir(), f"{stage}: missing dependency artifact {relative}")
                if path.is_dir():
                    # Output directories have distinct owners.
                    _require(not target.exists(), f"duplicate stage output: {relative}")
                    shutil.copytree(path, target)
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    _require(not target.exists(), f"duplicate stage output: {relative}")
                    shutil.copyfile(path, target)


_REPORTS = {
    "coverage-total": ("coverage/report.json",),
    "coverage-view-total": ("coverage/future-report.json",),
    "program-desugar": ("desugar/p1-scope", "desugar/report.json"),
    "program-builtins": ("desugar/builtin-report.json",),
    "program-coverage": ("desugar/named-programs-coverage-report.json",),
    "refinement-axioms": ("desugar/refinement-type-audit.log",),
    "interval-collect": ("interval/programs", "interval/program-inputs.json", "interval/input-manifest.json"),
    "interval": ("interval/comparison",),
    "range-sources": ("desugar/range-source-comparison",),
    "range-budget": ("desugar/range-budget-comparison",),
    "range-known-differences": ("desugar/range-known-differences",),
    **{stage: (f"desugar/{stem}-surfaceCheck-report.json", f"desugar/p1-scope-{stem}.json")
       for stage, stem in _NAMED_STAGES.items()},
    **{f"batch-profile-{name}": (f"desugar/batch3/{name}-exchange-results.json",)
       for name in ("b3", "blocks", "g2", "g3", "k3", "k4", "m1", "t3")},
}


def _needs_reports(stage):
    if stage == "check-axioms":
        return {"refinement-axioms"}
    if stage == "interval":
        return {"interval-collect"}
    if stage == "interval-manifest":
        return {"interval-collect", "interval", "range-sources", "range-budget",
                "range-known-differences", "batch-profile-g2"}
    if stage == "named-final":
        return {"program-desugar", "program-builtins", "program-coverage", *_COVERAGE_STAGES,
                "at-entry", "at-runtime", *_NAMED_STAGES,
                *(f"batch-profile-{name}" for name in ("k3", "k4", "m1", "t3"))}
    return set()


# 段 regex-nfa の既定の大きさ（列挙の上限。パターンは葉と演算の数が 4 以下、直接作る木は 3 以下）。
_REGEX_NFA_SIZES = {"pattern": 4, "tree": 3}
_REGEX_NFA_COUNTS = ("cases", "patternCases", "treeCases", "parseOk", "parseFail", "runs", "stateLines",
                     "instLines", "clsLines", "derivLines", "structureErrors", "differences", "plannedCases")


def _check_regex_nfa_report(code, report):
    """段 regex-nfa の report.json を、比べる台本の生成の条件と照らす。期待する一致の結果は持たない。

    比べた組が無い、形の誤りか違いがある、件数の項目が欠けるか非負の整数でない、大きさが既定でない、
    報告の期待の件数と予定の組の数と実際の件数が生成の条件（既定の大きさ）から求めた数と違うときは失敗にする。
    """
    import runpy

    comparer = runpy.run_path(str(formal_root() / "tests/compare_regex_nfa.py"))
    expected = comparer["expected_counts"](_REGEX_NFA_SIZES["pattern"], _REGEX_NFA_SIZES["tree"])
    _require(isinstance(report, dict) and code == 0 and report.get("kind") == "regex-nfa-comparison"
             and report.get("version") == 1, "regex NFA comparison failed")
    _require(all(type(report.get(name)) is int and report[name] >= 0 for name in _REGEX_NFA_COUNTS),
             "regex NFA comparison counts are missing or not non-negative integers")
    observed = dict(pattern=report["patternCases"], tree=report["treeCases"], parseFail=report["parseFail"],
                    runs=report["runs"], derivLines=report["derivLines"])
    _require(report.get("sizes") == _REGEX_NFA_SIZES and report.get("expectedCounts") == expected
             and observed == expected and report.get("countMismatches") == []
             and report["plannedCases"] == report["cases"] == expected["pattern"] + expected["tree"],
             "regex NFA comparison does not match the generation of the default sizes")
    _require(report["cases"] > 0 and report["structureErrors"] == 0 and report["differences"] == 0
             and report["patternCases"] + report["treeCases"] == report["cases"]
             and report["parseOk"] + report["parseFail"] == report["patternCases"]
             and report["runs"] > 0 and report["derivLines"] > 0, "regex NFA comparison failed or is incomplete")


def _check_gate(stage, directory, child):
    data = directory / "data"
    log = (directory / child["artifact"]["path"]).read_text(encoding="utf-8")
    code = child["exit"]["code"]
    if stage == "lean-build" or (stage.startswith("build-") and stage != "build-cli"):
        _require(re.search(r"Build completed successfully \([1-9][0-9]* jobs\)", log)
                 and not re.search(r"declaration uses .sorry.|sorryAx", log), f"{stage}: build or sorry check failed")
    elif stage in _LOCAL_AXIOM_STAGES:
        import subprocess

        # この二段のログは別の Lean ファイルの出力なので、全定数の要約は求めない。
        result = subprocess.run(
            [str(_tool_file("awk")), "-v", "local_audit=1", "-f", str(formal_root() / "scripts/check/formal_axioms.awk")],
            input=log, text=True, capture_output=True,
        )
        _compare(result.returncode == 0, f"{stage}: {result.stderr.strip()}")
    elif stage in {"proof-rust-test", "formal-check-test"}:
        _compare(re.search(r"^test result: ok\. [1-9][0-9]* passed;", log, re.MULTILINE),
                 f"{stage}: no test passed")
    elif stage.endswith("-independent") or stage == "batch5":
        _require(re.search(r"^Ran [1-9][0-9]* tests? in ", log, re.MULTILINE), f"{stage}: no test ran")
    elif stage == "resource-compare":
        report = _read(data / "desugar/resource-trace/report.json")
        _require(report["version"] == "resource-trace-v1" and report["readerExit"] == 2
                 and sum(row["code"] == 0 for row in report["cases"]) == 3
                 and sum(row["code"] in (1, 2) for row in report["cases"]) > 0, "resource comparisons missing")
    elif stage == "regex-nfa":
        _check_regex_nfa_report(code, _read(data / "desugar/regex-nfa/report.json"))
    elif stage in _COVERAGE_STAGES or stage == "program-coverage":
        rel = _REPORTS[stage][0]
        report = _read(data / rel)
        _require(report["cases"] > 0 and report["fuelExhausted"] == 0 and report["mismatched"] == 0
                 and report["matched"] == report["cases"], f"{stage}: coverage is incomplete")
    elif stage == "program-builtins":
        report = _read(data / _REPORTS[stage][0])
        _require(report["checkedInputs"] > 0 and not report["errors"]
                 and len(report["inputs"]) == report["checkedInputs"]
                 and report["summaryMismatchCount"] == report["nonconvergedCount"] == 0,
                 "program builtins report is incomplete")
    elif stage == "program-desugar":
        import runpy

        reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
        raw = _read(data / "desugar/report.json")
        fixed = _read(reader["MANIFEST"])
        _require(code == 0, "program desugar command failed")
        removed = {(row["group"], row["input"]): row["names"]
                   for row in _read(data / "desugar/p1-scope/outside-inputs.json")["inputs"]}
        reader["check_program_desugar"](raw, fixed["programs"], removed, fixed["p1OutsideByGroup"])
    elif stage == "interval":
        report = _read(data / "interval/comparison/profile-manifest.json")
        _require(len(report["profiles"]) == 10 and "check_stopped_independent: 1" in log,
                 "interval profiles or stopped independent input missing")
    elif stage == "interval-collect":
        _require(_read(data / "interval/input-manifest.json")["artifacts"], "missing interval input inventory")
    elif stage == "interval-manifest":
        _verify_interval_data(data)
    elif stage in _NAMED_STAGES:
        stem = _NAMED_STAGES[stage]
        verdict = _read(data / _REPORTS[stage][0])
        scope = _read(data / _REPORTS[stage][1])
        _require(verdict["result"] == {"ok": True} and (verdict["group"], verdict["input"]) == ("golden", stem)
                 and scope["counts"] == {"accepted": 1}, f"{stage}: missing accepted named input")
        _require(not _external_replay_expected(stem) or _external_replay_logged(stem, log),
                 f"{stage}: missing external certificate replay checks")
    elif stage == "named-final":
        _require("match all six entries" in log and "agree with the fixed counts" in log and
                 (data / "desugar/surface-preparation-rejections.json").is_file(), "missing final named report")
    if stage.startswith("batch-profile-") or stage == "batch5":
        rel = (_REPORTS[stage][0] if stage != "batch5" else "desugar/batch5/exchange-results.json")
        report = _read(data / rel)
        _require(set(report["results"]) == {"coverageDiff", "coverageProgramDiff", "desugarDiff",
                 "builtinCheck", "surfaceCheck", "surfaceCheckAll"}
                 and report["inputs"] and all(report["results"].values()), f"{stage}: six-entry report missing")
    if stage in _REPORTS:
        for relative in _REPORTS[stage]:
            path = data / relative
            _require(path.is_file() or path.is_dir() and any(path.iterdir()), f"{stage}: missing output {relative}")


def _external_replay_expected(stem):
    import runpy

    reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
    [entry] = [entry for entry in _read(reader["MANIFEST"])["named"] if entry["stem"] == stem]
    return "externalReplay" in entry


def _external_replay_logged(stem, log):
    """外部の証明書の再生を固定した名前付きの入力では、照合の要約の行を段の記録に要求する。"""
    return (f"{stem}: " in log and " queries (candidates of one obligation) proved by Rust, " in log
            and "shifted premises rejected at both entries" in log
            and "rotated premises within range rejected at both entries" in log)


def _verify_interval_data(data):
    from formal_interval import counts, inventory, verify_inputs, verify_manifest_comparison

    roots = {name: data / name for name in ("interval", "desugar", "coverage")}
    manifest = _read(roots["interval"] / "manifest.json")
    _require(manifest["kind"] == "formal-interval-run" and manifest["version"] == 1,
             "interval manifest version differs")
    _require(manifest["directories"].keys() == roots.keys() and all(
        _relative(value).parts[-2:] == ("data", name) for name, value in manifest["directories"].items()),
        "interval manifest directory roles differ")
    _require(manifest["artifacts"] == inventory(roots), "interval manifest artifacts differ")
    verify_inputs(roots)
    verify_manifest_comparison(roots)
    _require(manifest["counts"] == counts(roots), "interval manifest counts differ")


def _stage_argv(spec, data, roots=None, *, environ=None):
    if roots is None:
        roots = resolve_roots(environ=environ)
    paths = {"$D": data / "desugar", "$C": data / "coverage", "$I": data / "interval",
             "$O": data, "$CAP": data / "standard-bodies", "$L": roots.formal / ".lake/build/bin",
             "$R": roots.processor}

    def expand(argument):
        if argument == "$R/target/debug/benitoite":
            return str(_stage_cargo_output("build-cli", roots, environ=environ) / _BUILD_OUTPUTS["build-cli"])
        if argument == "$R/target/debug/examples/answer_proof_queries":
            return str(_stage_cargo_output("proof-rust-build", roots, environ=environ)
                       / _BUILD_OUTPUTS["proof-rust-build"])
        prefix, _, tail = argument.partition("/")
        return str(paths[prefix] / tail) if prefix in paths else argument

    return [expand(arg) for arg in spec.argv]


def _child_environment(repos, *, stage="", environ=None):
    env = dict(os.environ if environ is None else environ)
    env.pop("PYTHONOPTIMIZE", None)
    env["BENITOITE_REPO"] = str(repos.processor)
    env["CARGO_TARGET_DIR"] = str(_stage_cargo_output(stage, repos, environ=env))
    return env


def _stage_launch(spec, data, roots, *, environ=None):
    """起動の引数・作業ディレクトリ・環境を組み立てる。子プロセスは起動しない。"""
    argv = _stage_argv(spec, data, roots, environ=environ)
    stage = spec.stage if spec.argv[0] == "cargo" else ""
    return argv, roots.path(spec.repo) / spec.cwd, _child_environment(roots, stage=stage, environ=environ)


def _publish_surface_reports(data, bundle, parts):
    import shutil

    destination = data / "desugar/surface-check"
    destination.mkdir()
    combined = dict(version=1, inputs=[], counts=defaultdict(int), proofRuns=[], commandExits=[],
                    sourceArtifacts=[_reference(bundle, bundle / f"named-programs-{role}.json")
                                     for role in ("corpus", "builtins", "stdlib")])
    for part in sorted(parts, key=lambda path: _read(path / "part.json")["first"]):
        report = _read(part / "surface-report.json")
        prefix = Path(part.name)
        target = destination / prefix
        target.mkdir()
        for path in part.glob("input-*"):
            shutil.copytree(path, target / path.name)
        for row in report["inputs"]:
            if row["batch"] is not None:
                row["batch"]["report"] = _relocate(row["batch"]["report"], prefix)
            combined["inputs"].append(row)
        for run in report["proofRuns"]:
            _relocate_run(run, prefix)
            combined["proofRuns"].append(run)
        for child in report["commandExits"]:
            if child["proofExchange"] is None:
                continue
            original = part / child["artifact"]["path"]
            output = target / child["artifact"]["path"]
            output.parent.mkdir(parents=True, exist_ok=True)
            if not output.exists():
                shutil.copyfile(original, output)
            child["artifact"] = _relocate(child["artifact"], prefix)
            combined["commandExits"].append(child)
        for name, count in report["counts"].items():
            combined["counts"][name] += count
    _require(combined["inputs"], "named final needs surface comparison parts")
    _write(destination / "proof-report.json", combined)


def _run_gate(unit, units, directory, bundle, plan, tools, dependencies, environment, locate, repos=None):
    repos = resolve_roots() if repos is None else repos
    import tempfile

    stage = unit["stage"]
    spec = _gate_commands()[stage]
    names = _command_tools(stage, spec)
    _require(names <= tools.keys(), f"{stage}: missing planned tools {sorted(names - tools.keys())}")
    if any(row["failure"] is not None for row in dependencies):
        return [], [], None
    outputs = _build_outputs(stage)
    actual = {name: digest(_tool_file(name)) for name in sorted(names) if name not in outputs}
    tool_artifacts = [dict(tools[name], sha256=actual[name]) for name in actual]
    sources = {name: locate(name).parent for name in unit["dependsOn"]}
    reports = _unique([(units[name]["stage"], path) for name, path in sources.items()
                       if units[name]["stage"] != "surface-all"], lambda item: item[0], "stage dependencies")
    reports = {name: path for name, (_, path) in reports.items()}
    _require(_needs_reports(stage) <= reports.keys(), f"{stage}: missing required report dependencies")
    _check_build_artifacts(unit, units, plan, actual, locate, environment=environment)
    data = directory / "data"
    data.mkdir()
    for name in ("desugar", "coverage", "interval"):
        (data / name).mkdir()
    _stage_inputs_copy(stage, data, bundle, plan)
    if stage in _PROGRAM_STAGES:
        try:
            _program_scope(data / "desugar", plan["config"])
        except (KeyError, OSError, TypeError, ValueError) as error:
            failure = f"P1 scope of the program stages: {error}"
            _write(directory / "stage-failure.json", {"reason": failure})
            return [], tool_artifacts, failure
    _overlay_stage_reports(data, reports, {name: _REPORTS[name] for name in _needs_reports(stage) if name in _REPORTS})
    if stage == "named-final":
        _publish_surface_reports(data, bundle, [p for key, p in sources.items() if units[key]["stage"] == "surface-all"])
    argv, cwd, env = _stage_launch(spec, data, repos)
    commands = []
    if stage == "refinement-axioms":
        env["BENITOITE_TYPE_AUDIT_AXIOMS_ONLY"] = "1"
    with tempfile.TemporaryDirectory(prefix="formal-command-", dir=directory.parent) as temporary:
        env["TMPDIR"] = temporary
        timeout = _stage_timeout(plan["config"], stage)
        status = _execute(directory, unit["keys"][0], argv, timeout, commands, cwd=cwd, env=env,
                          repos=repos, memory="script" if _script_memory_stage(stage, spec) else None)
    logfile = directory / commands[0]["artifact"]["path"]
    if stage == "refinement-axioms":
        (data / "desugar/refinement-type-audit.log").write_bytes(logfile.read_bytes())
    if stage == "interval":
        link = data / "interval/comparison/input-link.json"
        if link.is_symlink():
            _require(link.readlink() == Path("base-eval.json"), "unexpected interval probe link target")
            _write(link.with_suffix(".observed.json"), dict(link=link.name, target=link.readlink().as_posix()))
            link.unlink()
    failure = None
    try:
        _exit(status)
        _check_gate(stage, directory, commands[0])
        if stage in _PROGRAM_STAGES:
            _check_program_scope(directory, plan, rebuild=False)
        for name in sorted(outputs):
            tool_artifacts.append(dict(tools[name], sha256=digest(_tool_file(name))))
    except (AssertionError, KeyError, OSError, ValueError) as error:
        failure = str(error)
        _write(directory / "stage-failure.json", {"reason": failure})
    return commands, tool_artifacts, failure


def _interval_files(action, data):
    import formal_interval

    roots = {name: data / name for name in ("interval", "desugar", "coverage")}
    if action == "collect":
        formal_interval.collect(roots)
    else:
        _require(action == "manifest", "unknown interval file action")
        formal_interval.manifest(roots)


def _width_stage(output):
    import runpy
    import unittest

    test = runpy.run_path(str(formal_root() / "tests/test_width_exchange.py"))
    cases = [value for value in test.values() if isinstance(value, type) and issubclass(value, unittest.TestCase)]
    _require(len(cases) == 1, "missing width test case")
    cases[0].run_input.__globals__["OUTPUT"] = output
    tests = unittest.defaultTestLoader.loadTestsFromTestCase(cases[0])
    _require(tests.countTestCases() > 0, "no width tests to run")
    return 0 if unittest.TextTestRunner().run(tests).wasSuccessful() else 1


def _worktree_source(plan, repos=None):
    import hashlib
    import subprocess

    root = formal_root() if repos is None else repos.formal
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    _require(head == plan["head"], "worktree HEAD differs from plan")
    actual_paths = subprocess.check_output(["git", "diff", "--name-only", "-z", "HEAD"], cwd=root).split(b"\0")[:-1]
    _require(sorted(path.decode() for path in actual_paths) == sorted(plan["source"]["changedPaths"]),
             "worktree changed paths differ from plan")
    actual_diff = subprocess.check_output(["git", "diff", "--binary", "HEAD"], cwd=root)
    _require(hashlib.sha256(actual_diff).hexdigest() == plan["source"]["diffSha256"],
             "worktree diff SHA-256 differs from plan")
    for row in plan["source"]["untracked"]:
        _artifact(root, row)
    if _distributed(plan):
        untracked = subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard", "-z"], cwd=root)
        _require(set(untracked.decode().split("\0")[:-1]) == {row["path"] for row in plan["source"]["untracked"]},
                 "worktree untracked paths differ from plan")
    return head


def _current_environment(plan, machine, repos):
    import platform
    import subprocess

    head = _worktree_source(plan, repos)
    env = _child_environment(repos)
    lean_version = subprocess.check_output(["lean", "--version"], cwd=repos.formal, env=env, text=True).strip()
    lean_toolchain = (repos.formal / "lean-toolchain").read_text().strip()
    rust_version = (subprocess.check_output(["rustc", "--version"], cwd=repos.processor, env=env, text=True).strip()
                    if _distributed(plan) else None)
    # 機械の名前は操作者が渡し、node・OS・CPU は証拠として記録する。
    return dict(head=head, worker=machine, node=platform.node(),
                platform=platform.system(), architecture=platform.machine(), role="part",
                leanToolchain=lean_toolchain, leanVersion=lean_version, rustcVersion=rust_version,
                leanArgs=plan["config"]["leanArgs"], memoryLimitBytes=None, peakRssBytes=None)


def _run_plan(plan_path, bundle, part_id, output, *, machine=None, reuse=None, repos=None):
    from time import monotonic_ns

    started = monotonic_ns()
    repos = resolve_roots() if repos is None else repos
    output = _processor_output(output, repos)
    plan = _read(plan_path)
    distributed = _distributed(plan)
    units, tools = _plan(plan, bundle, part_id=part_id if distributed else None)
    _require(part_id in units, f"unknown part: {part_id}")
    unit = units[part_id]
    stage = unit["stage"]
    if distributed:
        machine = _machine_name(machine)
        # 合成は依存を置き場の相対パスで読むので、出力先の形を固定する（_selection_key）。
        _require(output.name == part_id and (not _is_build_stage(stage) or (
            output.parent.name == machine and output.parent.parent.name == "machines")),
                 f"{part_id}: output must be <root>/{part_id} or, for a build, <root>/machines/{machine}/{part_id}")
        build_root = output.parent if _is_build_stage(stage) else output.parent / "machines" / machine
    else:
        _require(machine is None, "a version 1 plan runs without a machine name")
        build_root = output.parent

    def locate(identifier):
        return (build_root if _is_build_stage(units[identifier]["stage"]) else output.parent) / identifier / "part.json"

    gate = stage in _gate_commands()
    _require(gate or stage in ("surface-all", "budget-whole-inner", *_COMPARISON_TOOLS), f"{stage}: stage has no part runner")
    config = plan["config"]
    environment = _current_environment(plan, machine, repos)
    _part_environment(dict(environment=environment), unit, plan, tools)
    launches = _start_resource_use()
    limited = not gate or (_memory_kind(_gate_commands()[stage].argv) is not None
                           or _script_memory_stage(stage, _gate_commands()[stage]))
    if sys.platform.startswith("linux") and limited and not os.environ.get(_SCOPE_ENV):
        # 上限を付ける子を起動する部分は、出力を作る前に、上限を付けて起動できることを確かめる。
        error = _systemd_scope_error()
        _require(error is None, f"{part_id}: systemd-run --user --scope cannot apply the memory limit: {error}")
    declared = set(row["path"] for row in plan["artifacts"])
    bin_dir = repos.formal / ".lake/build/bin"
    if gate:
        selected_tools = {}
    elif stage in _COMPARISON_TOOLS:
        tool = _COMPARISON_TOOLS[stage]
        selected_tools = {tool: bin_dir / tool}
        sources = _comparison_sources(stage, bundle, declared, config)
        if plan["profile"] == "full":
            _stage_inputs(units, stage, sources[0][1])
    elif stage == "surface-all":
        exchange = [f"named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib")]
        _require(set(exchange) <= declared, "missing planned corpus or sidecar")
        files = [_file(bundle, name) for name in exchange]
        documents, indexes = _exchange_inputs(files, config)
        if plan["profile"] == "full":
            _stage_inputs(units, stage, indexes[0])
        order = [dict(group=g, input=n) for g, n in indexes[0]]
        _require(order[unit["first"]:unit["last"]] == unit["keys"], "planned interval and corpus order differ")
        selected_tools = dict(surfaceCheck=bin_dir / "surfaceCheck", surfaceCheckAll=bin_dir / "surfaceCheckAll",
                              answer_proof_queries=_solver_path())
    else:
        _require(plan["profile"] == "full", "the whole-budget case requires a full plan")
        root = "whole-budget/at-entry/budget-whole-inner"
        exchange = {f"{root}/named-programs-{role}.json" for role in ("corpus", "builtins", "stdlib")}
        _require(exchange | {"whole-budget/at-entry/rust-observed.json", "whole-budget/source/source-artifacts.json"}
                 <= declared, "missing planned whole-budget inputs")
        selected_tools = {"surfaceCheck": bin_dir / "surfaceCheck"}
    _require(selected_tools.keys() <= tools.keys(), "part is missing a planned tool")
    directory = _fresh_output(output, repos)
    plan_sha = digest(plan_path)
    dependencies = (_check_dependencies(unit, units, directory, plan_sha, plan, tools, locate)
                    if _dependency_ids(unit, units, plan) else [])
    blocked = [dependency["id"] for dependency in dependencies if dependency["failure"] is not None]
    actual = {name: digest(path) for name, path in selected_tools.items()} if not blocked else {}
    if not (blocked or gate):
        _check_build_artifacts(unit, units, plan, actual, locate, environment=environment)
    tool_artifacts = [dict(tools[name], sha256=sha) for name, sha in actual.items()]
    gate_failure = None
    if gate:
        commands, tool_artifacts, gate_failure = _run_gate(
            unit, units, directory, bundle, plan, tools, dependencies, environment, locate, repos)
        rows, proof_runs = [], []
    elif blocked:
        rows, commands, proof_runs = _unreached_rows(unit, blocked), [], []
    elif stage == "surface-all":
        adopt, adopted, fallbacks = None, [], []
        if reuse is not None:
            adopt = _surface_adopter(directory, unit, reuse, actual, _solver_path(),
                                     config["timeoutSeconds"]["namedPerInput"]["value"], adopted, fallbacks)
        result = _surface_part(directory, documents, indexes, unit["keys"], config, adopt)
        if reuse is not None:
            result.update(reuseSha256=reuse["sha"], reused=adopted, reuseFallbacks=fallbacks, reuseVersion=_REUSE_VERSION,
                          reuseDefinitionSha256=_reuse_definition_digest(Path(__file__).read_text(encoding="utf-8")))
        _write(directory / "surface-report.json", result)
        rows = _surface_rows(unit, result, directory)
        commands, proof_runs = result["commandExits"], result["proofRuns"]
    elif stage == "budget-whole-inner":
        rows, commands = _budget_whole_part(directory, bundle, unit, config)
        proof_runs = []
    else:
        rows, commands = _compare_shard(directory, unit, sources, selected_tools[tool],
                                        config["timeoutSeconds"]["namedPerInput"]["value"])
        proof_runs = []
    # この部分が起動した子の最大常駐量と上限（写した入力の前回の子は含まない）。
    environment.update(_memory_fields(launches))
    status = _outcome_exit(child for child in commands if not _production_child(unit, config, child))
    if gate and (blocked or gate_failure is not None) and status["code"] == 0:
        status = dict(code=1, signal=None, timedOut=False)
    if stage == "budget-whole-inner" and not blocked:
        status = _budget_part_status(rows[0], status)
    inventory = [_reference(directory, path) for path in sorted(directory.rglob("*")) if path.is_file()]
    if not gate:
        status = _comparison_exit(unit, rows, {r["path"]: r for r in inventory}, status)
    if stage == "surface-all" and status["code"] == 0:
        try:
            source = documents, indexes, _scope(documents)
            _require(_read_surface_part(directory, unit, result, config, source)[0] == rows,
                     "surface comparison rows differ from the raw verdicts")
            written = dict(artifacts=inventory, commandExits=commands, proofRuns=proof_runs, rows=rows,
                           toolArtifacts=tool_artifacts, environment=environment)
            _check_reused_inputs(directory / "part.json", unit, written, result, reuse, plan, states=False)
        except (ValueError, KeyError, TypeError, OSError) as error:
            print(str(error), file=sys.stderr)
            status = dict(code=1, signal=None, timedOut=False)
    command = ["scripts/check-formal.sh", "run", "--plan", plan_path, "--part", part_id,
               "--input", bundle, "--output", output]
    part = dict({field: unit[field] for field in _UNIT_FIELDS}, version=1, planSha256=plan_sha,
                toolArtifacts=tool_artifacts, environment=environment, command=list(map(str, command)),
                exit=status, commandExits=commands,
                wallNanos=monotonic_ns() - started, counts=_counts(rows), rows=rows,
                artifacts=inventory, proofRuns=proof_runs)
    _write(directory / "part.json", part)
    return 0 if status["code"] == 0 else 1


def _named_stage(desugar, coverage, batch2):
    import runpy

    path = formal_root() / "exchange/desugar_export/check_named.py"
    reader = runpy.run_path(str(path))
    sys.argv = [str(path), str(desugar), str(coverage)]
    reader["main"](batch2_root=batch2)


def _named_input_stage(directory, stem):
    import runpy

    reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
    manifest = _read(reader["MANIFEST"])
    [entry] = [entry for entry in manifest["named"] if entry["stem"] == stem]
    scope_module = reader["P1_SCOPE"]
    scope = scope_module["ScopeReport"](directory / f"p1-scope-{stem}.json")
    scope_module["compare"](directory, stem + "-", {("golden", stem): entry.get("p1Outside", [])}, scope)
    scope.track()
    reader["check_named"](directory, entry, manifest["namedVersions"], scope)


def _full_stages(plan):
    gates = _gate_commands()
    units = {unit["id"]: unit for unit in plan["units"]}
    stages = {unit["stage"] for unit in units.values()}
    _require({*gates, "surface-all", "budget-whole-inner"} <= stages,
             f"full plan is missing stages: {sorted({*gates, 'surface-all', 'budget-whole-inner'} - stages)}")
    _require(any(_input_key(key) == _BATCH_WITHOUT_REUSE for unit in units.values()
                 if unit["stage"] == "surface-all" for key in unit["keys"]),
             "full plan is missing the independent batch proof input")
    for unit in units.values():
        stage = unit["stage"]
        required = _needs_reports(stage)
        if stage in gates:
            names = _command_tools(stage, gates[stage])
        elif stage == "surface-all":
            names = {"surfaceCheck", "surfaceCheckAll", "answer_proof_queries"}
        elif stage == "budget-whole-inner":
            names = {"surfaceCheck"}
        else:
            _require(stage in _COMPARISON_TOOLS, f"unknown full stage: {stage}")
            names = {_COMPARISON_TOOLS[stage]}
        if stage != "lean-build" and (not _distributed(plan) or _is_build_stage(stage)):
            # 複数機の計画のビルド以外の部分は、ビルドを dependsOn に書かずに段の道具から求める（_plan が確かめる）。
            # lean-build は七つの実行ファイルを自分で作るので、ほかのビルドを要しない。
            required |= {producer for producer in _BUILD_OUTPUTS
                         if producer != stage and _build_name(producer) in names}
        if stage.startswith("build-") and stage != "build-cli":
            required.add("lean-build")
        actual = {units[name]["stage"] for name in unit["dependsOn"]}
        _require(required <= actual, f"{unit['id']}: missing required stages {sorted(required - actual)}")
        if stage == "named-final":
            _require({key for key, row in units.items() if row["stage"] == "surface-all"} <= set(unit["dependsOn"]),
                     "named final must read all surface parts")


def _single(repos=None):
    import shutil

    repos = resolve_roots() if repos is None else repos
    location = repos.formal / os.environ.get("BENITOITE_FORMAL_PLAN", "scripts/check/formal-execution-plan.json")
    _require(location.is_file(), f"full execution plan is missing: {location}")
    plan = _read(location)
    _require(plan["profile"] == "full", "single-machine execution needs a full plan")
    _require(not _distributed(plan), "a multi-machine plan must use prepare, run-worker, collect, merge and verify")
    _full_stages(plan)
    labels = ("desugar", "coverage", "interval")
    roots = {name: _processor_output(
                 Path(os.environ.get(f"BENITOITE_{name.upper()}_DIFF_DIR", f"target/{name}-diff/run-{os.getpid()}")),
                 repos, interval=name == "interval")
             for name in labels}
    resolved = list(roots.values())
    _require(all(not a.is_relative_to(b) for i, a in enumerate(resolved) for j, b in enumerate(resolved) if i != j),
             "output directories must be disjoint")
    for path in roots.values():
        _require(not path.exists() or path.is_dir() and not any(path.iterdir()), "output directory must be fresh")
    root = _fresh_output(roots["desugar"], repos)
    prepared, attempts, merged = (root / name for name in ("prepared", "attempts", "merged"))
    _prepare_cli(location, prepared, repos)
    frozen = prepared / "execution-plan.json"
    bundle = prepared / "bundle"
    attempts.mkdir()
    statuses = []
    for unit in _read(frozen)["units"]:
        identifier = unit["id"]
        try:
            status = _run_plan(frozen, bundle, identifier, attempts / identifier, repos=repos)
            record = dict(id=identifier, code=status, error=None)
        except (AssertionError, KeyError, OSError, TypeError, ValueError) as error:
            record = dict(id=identifier, code=1, error=str(error))
        statuses.append(record)
        _write(root / "stage-exits.json", statuses)
    if any(record["code"] != 0 for record in statuses):
        return 1
    _merge_cli(frozen, bundle, attempts, merged, repos=repos)
    _verify_cli(frozen, merged, repos=repos)
    for name, path in roots.items():
        if name != "desugar":
            _fresh_output(path, repos)
        shutil.copyfile(merged / "manifests" / f"{name}.json", path / "manifest.json")
    return 0


def _run_interval(arguments):
    """区間の比較器で、停止した独立入力の専用検査が実行されたことを確認する。"""
    import runpy

    tests = formal_root() / "tests"
    sys.path.insert(0, str(tests))
    argv = sys.argv
    sys.argv = [str(tests / "test_interval_exchange.py"), *arguments]
    import interval_source_compare
    check = interval_source_compare.check_stopped_independent
    calls = 0

    def counted_check(*args):
        nonlocal calls
        check(*args)
        calls += 1

    interval_source_compare.check_stopped_independent = counted_check
    try:
        runpy.run_path(sys.argv[0], run_name="__main__")
    finally:
        interval_source_compare.check_stopped_independent = check
        sys.argv = argv
        sys.path.pop(0)
    _require(calls == 1, f"expected one stopped independent comparison, observed {calls}")
    print(f"check_stopped_independent: {calls}", flush=True)


def _test_generated_limit_exchange(root):
    root.mkdir()
    files = [root / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
    config = dict(exchangeVersions=_DOCUMENT_VERSIONS)
    key = dict(group="fixture", name="case")
    reference = lambda name: {"constName": {"name": name}}
    function = dict(header=dict(proofSteps=None), implementation=None, method=None, effectiveProofSteps=40960,
                    body={"last": {"expr": reference("outer")}})
    super_unit = dict(function, implementation="impl:1", effectiveProofSteps=None)
    method = dict(function, implementation="impl:1", method="meth:1", effectiveProofSteps=5,
                  body={"last": {"expr": {"and": {"lhs": "unit", "rhs": reference("outer")}}}})
    base = dict(package="dep", name="base", ty=None, body="unit", effectiveProofSteps=2**64 - 1)
    outer = dict(base, package="root", name="outer", body=reference("base"), effectiveProofSteps=700)

    def write(limit, version=29, constants=(base, outer)):
        definitions = [dict(scope=dict(inScope=dict(surface=surface))) for surface in (limit, super_unit, method)]
        _write(files[0], dict(version=version, standardTable={}, inputs=[dict(
            key, definitions=definitions, constants=constants, patternConstants=[], impls=[dict(name="impl:1")],
            classes=[dict(name="class:1", methods=[dict(name="meth:1")])])]))

    for path in files[1:]:
        _write(path, dict(version=10, standardTable={}, inputs=[key]))
    write(function)
    documents, _ = _exchange_inputs(files, config)
    body_limits = _corpus_body_limits(documents[0]["inputs"][0], stdlib=documents[2]["inputs"][0])
    query = dict(path=[0, 0, 1, 0], productionLimit=40960, comparisonLimit=409600)
    fixed = dict(query, path=[0, 1, 1, 0], comparisonLimit=40960)
    def queried(path, steps):
        return dict(path=path, productionLimit=steps, comparisonLimit=min(steps * 10, 2**64 - 1))

    nested = [
        queried([0, 0, 1, 0, 20], 40960),
        queried([0, 0, 1, 0, 0, 20], 700),
        queried([0, 0, 1, 0, 0, 0, 20], 2**64 - 1),
        queried([1, 0, 1, 0, 0, 26, 20], 5),
        queried([1, 0, 1, 0, 0, 26, 0, 20], 700),
    ]
    _check_query_limits([query, fixed, *nested], 10, body_limits, 73)

    def reject(action, reason):
        try:
            action()
        except ValueError as error:
            _require(reason in str(error), str(error))
        else:
            raise AssertionError(f"invalid corpus or query accepted: {reason}")

    args = [
        {"hole": {"label": None, "position": 0, "ty": None}},
        {"expr": {"label": None, "position": 1, "inner": "unit"}},
        {"expr": {"label": None, "position": 2, "inner": reference("outer")}},
    ]
    for tag, partial in (("partialCall", dict(callee={"funName": {}}, args=args)),
                         ("partialCon", dict(args=args))):
        write(dict(function, body={"last": {"expr": {tag: partial}}}))
        documents, _ = _exchange_inputs(files, config)
        partial_limits = _corpus_body_limits(documents[0]["inputs"][0], stdlib=documents[2]["inputs"][0])
        # 穴の残りは子 0、固定引数の残りは子 1。定数の子 0 からは宣言元の上限を使う。
        ref_path = [0, 0, 1, 0, 0, 0, 1, 0]
        init_path = ref_path + [0, 20]
        try:
            _check_query_limits([queried(ref_path + [20], 40960), queried(init_path, 700)],
                                10, partial_limits, 73)
        except ValueError as error:
            raise AssertionError(f"{tag}: {error}") from error
        reject(lambda: _check_query_limits([queried(init_path, 40960)], 10, partial_limits, 73),
               "query production limit differs")

    write(function, version=21)
    reject(lambda: _exchange_inputs(files, config), "corpus exchange version differs")
    write(function, constants=(base, dict(outer, effectiveProofSteps=None)))
    reject(lambda: _exchange_inputs(files, config), "invalid constant effectiveProofSteps")
    write(dict(function, effectiveProofSteps=None), constants=(base, outer))
    reject(lambda: _exchange_inputs(files, config), "generated body requires positive effectiveProofSteps")
    write(dict(function, effectiveProofSteps=None), constants=(base, dict(outer, effectiveProofSteps=None)))
    independent, _ = _exchange_inputs(files, config, independent=True)
    inherited = _corpus_body_limits(independent[0]["inputs"][0], independent=True,
                                    stdlib=independent[2]["inputs"][0])
    _check_query_limits([queried(nested[1]["path"], 73), nested[2], queried(nested[4]["path"], 5)],
                        10, inherited, 73)
    write({key: value for key, value in function.items() if key != "effectiveProofSteps"})
    reject(lambda: _exchange_inputs(files, config), "missing effectiveProofSteps")
    write(dict(function, header=dict(proofSteps=73)))
    reject(lambda: _exchange_inputs(files, config), "header.proofSteps differs")
    reject(lambda: _check_query_limits([dict(query, comparisonLimit=40960)], 10, body_limits, 73),
           "query comparison limit differs")
    reject(lambda: _check_query_limits([dict(query, productionLimit=40959, comparisonLimit=409590)],
                                       10, body_limits, 73), "query production limit differs")
    reject(lambda: _check_query_limits([dict(fixed, comparisonLimit=409600)], 10, body_limits, 73),
           "query comparison limit differs")
    for row, wrong in zip(nested, (700, 40960, 700, 700, 5)):
        reject(lambda: _check_query_limits([queried(row["path"], wrong)], 10, body_limits, 73),
               "query production limit differs")
    for wrong in (0, -1, 2**64, 1.0, "1", True):
        write(function, constants=(base, dict(outer, effectiveProofSteps=wrong)))
        reject(lambda: _exchange_inputs(files, config), "invalid constant effectiveProofSteps")
    write(function, constants=({k: v for k, v in base.items() if k != "effectiveProofSteps"}, outer))
    reject(lambda: _exchange_inputs(files, config, independent=True), "effectiveProofSteps is required")
    print("corpus 29 and query limits: functions, methods, nested constants, partial applications, "
          "inherited and fixed limits checked")


def _test_proof_driver(root, *, baseline=None):
    root.mkdir()
    key = dict(group="fixture", input="case")
    stop = dict(analysis="at", resource="operations", scope="whole", limit=65536)
    diagnostic = dict(code="Some(E0519)", data=dict(scope=dict(budget=[stop])))
    whole = dict(accepted=False, limits=None, diagnostics=[diagnostic])
    _whole_budget_diagnostic(whole)
    try:
        wrong_budget = [dict(stop, scope="body"), dict(stop, resource="items")]
        _whole_budget_diagnostic(dict(whole, diagnostics=[
            dict(diagnostic, data=dict(scope=dict(budget=wrong_budget)))]))
    except ValueError as error:
        _require(str(error) == "whole-budget Rust diagnostic differs", "unexpected whole-budget rejection")
    else:
        raise AssertionError("whole-budget check accepted scope and resource in separate stops")
    print("whole budget: 600-second configuration; Rust whole operations diagnostic checked")
    config = dict(exchangeVersions=dict(_DOCUMENT_VERSIONS), proofSteps=dict(value=7),
                  proofExchange=dict(maxRounds=2, proofMultiplier=10),
                  timeoutSeconds={"namedPerInput": {"value": 2}})
    files = [root / (name + ".json") for name in ("corpus", "builtins", "stdlib")]
    _write(files[0], dict(version=29, inputs=[
        dict(group=key["group"], name=key["input"], impls=[], constants=[], patternConstants=[], definitions=[
            dict(scope=dict(inScope=dict(surface=dict(
                header=dict(proofSteps=None), implementation=None, method=None,
                effectiveProofSteps=7))))])]))
    for path in files[1:]:
        _write(path, dict(inputs=[dict(group=key["group"], name=key["input"])]))
    # 子プロセスの固定出力。照会の判断・継続・上限・結果への対応付けは本番の台本で行う。
    scenario = root / "scenario.json"
    responder = root / "responder"
    responder.write_text(f"#!{sys.executable}\n" + '''
import hashlib
import json
from pathlib import Path
import sys
import time

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    Path(path).write_text(json.dumps(value))

def ref(path):
    data = path.read_bytes()
    return dict(path=path.name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest())

def query(close, value):
    return dict(path=[0, 0, 1, 0], index=0, candidate=dict(bindingMode="full", closeValues=close,
                operatorRelations=True), premises=[value], goal="g", sorts=["integer"],
                productionLimit=7, comparisonLimit=70)

mode = read(Path(sys.argv[0]).parent / "scenario.json")
args = sys.argv[1:]
if len(args) == 5:
    if mode == "answerer-stopped":
        sys.exit(7)
    q = read(args[3])
    response = dict(version=5, basis=q["basis"], round=q["round"],
                    queriesSha256=ref(Path(args[3]))["sha256"], responses=[
                    {field: row[field] for field in ("path", "index", "candidate")} |
                    dict(status="proved", reason=None, usedOperations=1, actions=[], certificate={})
                    for row in q["queryRows"]])
    if mode == "wrong-version":
        response["version"] = 8
    write(args[4], response)
    sys.exit(0)
if mode == "timeout":
    time.sleep(10)
if mode == "memory":
    # 上限（自己検査では 64 MiB）を超えて常駐させ、止められるまで待つ。
    held = bytearray(256 * 1024 * 1024)
    held[::4096] = b"x" * len(range(0, len(held), 4096))
    time.sleep(10)
corpus, builtins, stdlib, group, name, report = args[:6]
directory = Path(args[args.index("--write-queries") + 1])
directory.mkdir()
base = dict(key=dict(group=group, input=name, kind="program", name=None),
            entry=dict(mode="program", target=None, variant="original"),
            proofSteps=dict(value=7, source="--proof-steps"), proofMultiplier=10,
            **{f"{role}Sha256": ref(Path(path))["sha256"]
               for role, path in zip(("corpus", "builtins", "stdlib"), (corpus, builtins, stdlib))})
n = int(Path(report).stem.split("-")[-1])
needed = {"zero": 0, "two": 2, "sort-only": 2, "three": 3, "repeat": 2,
          "typing-unknown": 0, "terminal-rejection": 0, "unknownSource": 0, "pending-after-failure": 2}
limit = needed.get(mode, 1)
failure = {"unsupported": "required query was not proved", "bad-proof": "rejected certificate",
           "budget": "comparisonStepsExhausted", "premises": "recorded queries differ from recalculated queries",
           "selected-stop": "comparisonStepsExhausted", "unaccepted-stops": "comparisonStepsExhausted",
           "no-progress": "no progress: no new or changed pending query",
           "repeated-state": "repeated certificate query state", "rejected-certificate": "rejectedCertificates",
           "pending-after-failure": "repeated certificate query state",
           "lean-round-limit": "proof response round limit exceeded",
           "recheck-unknown": "no progress: no new or changed pending query"}
reason = failure.get(mode) if n else None
if mode in {"typing-unknown", "terminal-rejection"}:
    reason = "strict entry failed and the walk produced no external query"
cover_reason = {"unknownSource": "unknownSource", "budgetExceeded": "budgetExceeded",
                "initial-cover-with-queries": "unknownSource"}.get(mode)
if cover_reason and (mode != "budgetExceeded" or n):
    reason = f"required check failed at fixture: {cover_reason}"
pending = n < limit
rows = [query(False, 0 if mode == "repeat" else n), query(True, n + 10)] if pending else []
if mode == "repeat" and rows:
    rows[1]["premises"] = [10]
if mode == "sort-only" and rows:
    rows[0]["premises"], rows[1]["premises"] = [0], [10]
    if n:
        rows[0]["sorts"] = ["boolean"]
qrounds = []
if pending or n == 0:
    q = directory / "queries.json"
    write(q, dict(version=5, basis=base, round=n+1, queryRows=rows))
    qrounds.append(dict(round=n+1, queries=ref(q)))
write(directory / "index.json", dict(version=1, runs=[dict(basis=base, rounds=qrounds)]))
exchange = dict(basis=base, stage="failed" if reason else ("collected" if pending or not n else "rechecked"),
                reason=reason, round=n or 1, observations=[])
if n:
    certificates = Path(args[args.index("--write-certificates") + 1])
    certificates.mkdir()
    c = certificates / "certificates.json"
    write(c, dict(logicCertificates=[]))
    write(certificates / "index.json", dict(version=1, runs=[dict(basis=base,
          rounds=[dict(round=n, certificates=ref(c))])]))
    exchange.update(nextRound=n+1 if pending else None, responses=[],
                    rejectedCertificates=[], aboveProductionLimit=[], comparisonLimitExceeded=[])
    if mode == "rejected-certificate":
        index = Path(args[args.index("--read-answers") + 1])
        issued = read(index.parent / read(index)["runs"][0]["rounds"][0]["queries"]["path"])
        rejected = dict(round=1, status="rejectedCertificate", query=issued["queryRows"][0])
        exchange.update(responses=[rejected], rejectedCertificates=[rejected])
error = dict(path=[0, 0, 1], reason="type is not included in the expected type")
if mode in {"typing-unknown", "recheck-unknown"}:
    error.update(kind="unknown", reason="the step limit was exhausted")
ok = (not pending and not reason) or (mode == "selected-stop" and n != 0)
result = {"ok": True} if ok else dict(ok=False, error=error)
if reason and cover_reason:
    result = dict(ok=False, cover=dict(key=dict(definition="fixture", surfacePreorder="0"), reason=cover_reason))
write(report, dict(group=group, input=name, definition=None, proofExchange=exchange,
                   result=result))
sys.exit(1 if reason else 0)
''', encoding="utf-8")
    responder.chmod(0o755)
    executable, solver = root / "surfaceCheck", root / "answer_proof_queries"
    executable.symlink_to(responder)
    solver.symlink_to(responder)
    program = dict(key, kind="program", name=None)
    unit = dict(keys=[key], rowKeys=[program], expected=[])
    # 同じ子を基準の台本に渡して得た採否・受理件数・P1 件数と、処置後に求める値を並べる。
    # 配布した台本の検査にも使えるよう、基準の台本を読めない場所では記録した値と比べる。
    accepted = ("accepted", 1, 0)
    unknown = ("unknown", 0, 0)
    rejected = ("rejected", 0, 1)
    verdict_cases = {
        "zero": (True, accepted, accepted),
        "no-progress": (False, rejected, rejected),
        "repeated-state": (False, rejected, rejected),
        "rejected-certificate": (False, rejected, rejected),
        "selected-stop": (True, accepted, unknown),
        "unaccepted-stops": (False, rejected, unknown),
        "answerer-stopped": (False, rejected, unknown),
        "three": (False, rejected, unknown),
        "lean-round-limit": (False, rejected, unknown),
        "typing-unknown": (False, rejected, unknown),
        "recheck-unknown": (False, rejected, unknown),
        "terminal-rejection": (False, rejected, rejected),
        "pending-after-failure": (False, rejected, unknown),
        "unknownSource": (False, rejected, rejected),
        "budgetExceeded": (False, rejected, rejected),
        "initial-cover-with-queries": (False, rejected, rejected),
    }

    def verdict(module_rows, module_counts, module_p1, runs, raw, failure, children, directory):
        outcome = dict(key=key, rustExcluded=[], outsideNames=[], batch=None,
                       original=dict(result=raw["result"], reason=failure))
        rows = module_rows(unit, dict(inputs=[outcome], proofRuns=runs, commandExits=children), directory)
        [row] = rows
        counts, violations = module_counts(rows), module_p1(rows)
        _require(counts["rejected"] == 0 and violations in ([], [program]) and row["proof"]["reason"] == failure,
                 f"{mode}: wrong rejection count, P1 key or proof reason: {row}")
        return (row["lean"]["status"], counts["accepted"], len(violations)), row["comparison"]

    for mode, count, reason in (
        ("zero", 0, None), ("one", 1, None), ("two", 2, None), ("sort-only", 2, None),
        ("three", 2, "proof response round limit reached"), ("repeat", 1, "no progress"),
        ("unsupported", 1, "required query was not proved"), ("bad-proof", 1, "rejected certificate"),
        ("budget", 1, "comparisonStepsExhausted"), ("premises", 1, "recorded queries differ"),
        ("wrong-version", 1, "proofResponses exchange version differs"), ("timeout", 0, "timedOut"),
        ("selected-stop", 1, "comparisonStepsExhausted"), ("unaccepted-stops", 1, "comparisonStepsExhausted"),
        ("answerer-stopped", 1, "'code': 7"), ("lean-round-limit", 1, "proof response round limit exceeded"),
        ("typing-unknown", 0, "strict entry failed and the walk produced no external query"),
        ("recheck-unknown", 1, "no progress"), ("terminal-rejection", 0, None),
        ("no-progress", 1, None), ("repeated-state", 1, None), ("rejected-certificate", 1, None),
        ("pending-after-failure", 1, "repeated certificate query state"),
        ("unknownSource", 0, None), ("budgetExceeded", 1, None), ("initial-cover-with-queries", 0, None),
    ):
        _write(scenario, mode)
        directory = root / mode
        directory.mkdir()
        children = []
        runs, answers, raw, failure = _proof_cycle(directory / "program", key, files, config, executable, solver, children)
        _require((failure is None) if reason is None else (failure is not None and reason in failure),
                 f"{mode}: unexpected outcome {failure}")
        run, = runs
        _require(sum(c["proofExchange"]["phase"] == "answer" for c in children) == count,
                 f"{mode}: wrong number of answers")
        _require(run["assessment"]["p1Candidate"] == (reason is not None), f"{mode}: wrong P1 classification")
        if mode == "one":
            _require(run["assessment"]["candidateKeyVariants"] == 1 and run["assessment"]["needed"] == 2,
                     "same-key candidates lost")
        if mode == "three":
            _require(run["rounds"][-1]["round"] == 3 and run["rounds"][-1]["responses"] is None,
                     "unanswered third request lost")
        if mode == "timeout":
            _require(children[0]["exit"] == dict(code=None, signal=None, timedOut=True), "timeout exit lost")
        if mode == "answerer-stopped":
            _require([c["proofExchange"]["phase"] for c in children] == ["queries", "answer"]
                     and raw["proofExchange"]["stage"] == "collected" and run["rounds"][0]["recheck"] is None,
                     "answerer stopped after collection without completing the recheck")
        if mode == "rejected-certificate":
            _require(run["assessment"]["rejectedCertificates"] == 1, "rejected certificate was lost")
        if mode == "initial-cover-with-queries":
            [initial] = run["rounds"]
            _require([c["proofExchange"]["phase"] for c in children] == ["queries"] and not answers
                     and initial["round"] == 0 and initial["issued"] is None and initial["responses"] is None
                     and _read(directory / initial["queries"]["path"])["queryRows"],
                     "initial cover rejection did not retain unissued queries")
        if mode in verdict_cases:
            observed, previous, expected = verdict_cases[mode]
            actual, comparison = verdict(_surface_rows, _counts, _p1_violations, runs, raw, failure, children, directory)
            _require(raw["result"]["ok"] is observed and actual == expected
                     and comparison == ("matched" if mode == "zero" else "mismatched"),
                     f"{mode}: expected terminal verdict, accepted count and P1 {expected}, got {actual} ({comparison})")
            if baseline is not None:
                before = root / f"baseline-{mode}"
                before.mkdir()
                old_children = []
                old_runs, _, old_raw, old_failure = baseline._proof_cycle(
                    before / "program", key, files, config, executable, solver, old_children)
                old, _ = verdict(baseline._surface_rows, baseline._counts, baseline._p1_violations,
                                 old_runs, old_raw, old_failure, old_children, before)
                _require(old_raw == raw and old == previous, f"{mode}: baseline report or verdict differs: {old}")
            print(f"terminal verdict: {mode}: {previous} -> {actual}")
        print(f"proof exchange: {mode}: {count} Rust calls; {run['assessment']['status']}")

    # Lean の子がメモリの上限で止められた場合は、理由の分かる失敗になり、厳密な入口では P1 の候補に残る。
    _write(scenario, "memory")
    directory = root / "memory"
    directory.mkdir()
    children = []
    with _test_small_memory_limits(64 * 1024**2):
        runs, _, _, failure = _proof_cycle(directory / "program", key, files, config, executable, solver, children)
    [run] = runs
    _require(failure is not None and "stopped at the memory limit of 67108864 bytes" in failure,
             f"memory: unexpected outcome {failure}")
    _require(children[0]["exit"] == dict(code=None, signal=9, timedOut=False), "memory: SIGKILL exit lost")
    _require(run["assessment"]["status"] == "failed" and run["assessment"]["p1Candidate"] is True,
             "memory: wrong P1 classification")
    log = (directory / children[0]["artifact"]["path"]).read_text(encoding="utf-8")
    _require(log.rstrip().endswith(children[0]["exit"].memory_stop.split(" ", 1)[1]), "memory: log lacks the stop")
    print(f"proof exchange: memory: stopped; {run['assessment']['status']}; P1 candidate")

    stages = [(stage, dict(key, input=stage), [sys.executable, "-c", script], deps, 5)
              for stage, script, deps in (("first", "raise SystemExit(7)", ()),
                                          ("blocked", "raise SystemExit(99)", ("first",)),
                                          ("second", "raise SystemExit(9)", ()),
                                          ("last", "pass", ()))]
    outputs = _run_stages(stages, root)
    _require([row["outcome"] for row in outputs] == ["failed", "notReached", "failed", "passed"],
             "stage dependency outcomes differ")
    _require([c["exit"]["code"] for row in outputs for c in row["commandExits"]] == [7, 9, 0]
             and [row["key"] for row in outputs] == [stage[1] for stage in stages],
             "stage exits or input keys lost")
    print("stage exits: 7, notReached, 9, 0; 4 keys retained")

    bad = root / "wrong-corpus.json"
    _write(bad, dict(version=21, inputs=[]))
    try:
        _exchange_version(bad, "corpus", config)
    except ValueError as error:
        _require("corpus exchange version differs" in str(error), "wrong version rejection")
    else:
        raise AssertionError("document version accepted as exchange version")
    print("exchange version: corpus 21 rejected, corpus 29 required")


class _test_small_memory_limits:
    """自己検査の間だけ、応答器と Lean の上限を小さくする。"""

    def __init__(self, limit):
        self.limit = limit

    def __enter__(self):
        global _MEMORY_LIMITS
        self.saved = _MEMORY_LIMITS
        _MEMORY_LIMITS = {kind: dict(row, value=self.limit) for kind, row in self.saved.items()}

    def __exit__(self, *_):
        global _MEMORY_LIMITS
        _MEMORY_LIMITS = self.saved


def _test_comparison_stops(root):
    """必須の義務の打ち切りの照合を、手で作った交換の資料で確かめる。Lean と応答器は使わない。

    受け入れるのは、受理で終わった交換で、受理した候補と異なる候補の証明書を伴わない打ち切りだけである。
    採った候補の打ち切り、受理の無い交換、証明書を伴う上限超えは断る（設計書 07-04「Properties proved」）。
    """
    from copy import deepcopy

    root.mkdir()
    key = dict(group="fixture", input="case")
    entry = dict(_ORIGINAL)
    basis = dict(key=dict(key, kind="program", name=None), entry=entry,
                 proofSteps=dict(value=7, source="--proof-steps"), proofMultiplier=10)
    config = dict(exchangeVersions=dict(_DOCUMENT_VERSIONS), proofSteps=dict(value=7),
                  proofExchange=dict(maxRounds=2, proofMultiplier=10))
    related, ordinary = (dict(bindingMode=mode, closeValues=[], operatorRelations=[])
                         for mode in ("related", "ordinary"))

    def query(priority, candidate):
        return dict(path=[0, 0, 1, 0], index=0, candidate=candidate, priority=priority, dependsOn=[],
                    premises=["p"], goal="g", sorts=[], productionLimit=7, comparisonLimit=70)

    def response_row(row, status, used, reason=None):
        return dict(path=row["path"], index=row["index"], candidate=row["candidate"], query=row, round=1,
                    status=status, reason=reason, usedOperations=used)

    def trial(candidate, accepted, tried=True):
        return dict(candidate=candidate, certificates=1, accepted=accepted if tried else None, tried=tried)

    def scenario(name, stopped_candidate, trials, *, stage="rechecked", stop_used=70, proved_used=3,
                 obligation="required"):
        directory = root / name
        (directory / "program" / "queries-1").mkdir(parents=True)
        (directory / "program" / "certificates-1").mkdir(parents=True)
        proved_candidate = ordinary if stopped_candidate == related else related
        rows = [query(0, proved_candidate), query(1, stopped_candidate)]
        qfile = directory / "program" / "queries-1" / "queries.json"
        _write(qfile, dict(version=5, basis=basis, round=1, queryRows=rows))
        rfile = directory / "program" / "response-0-0.json"
        _write(rfile, dict(version=5, basis=basis, round=1, queriesSha256=digest(qfile), responses=[
            dict(path=[0, 0, 1, 0], index=0, candidate=proved_candidate, status="proved", reason=None,
                 usedOperations=proved_used, actions=[], certificate={}),
            dict(path=[0, 0, 1, 0], index=0, candidate=stopped_candidate, status="stopped",
                 reason="comparisonStepsExhausted", usedOperations=stop_used, actions=[], certificate=None)]))
        cfile = directory / "program" / "certificates-1" / "certificates.json"
        _write(cfile, dict(logicCertificates=[]))
        observations = [dict(query=rows[0], status="required", obligation="required"),
                        dict(query=rows[1], status="required", obligation=obligation)]
        issued = directory / "program" / "report-0.json"
        _write(issued, dict(group="fixture", input="case", definition=None, proofExchange=dict(
            basis=basis, stage="collected", reason=None, round=0, nextRound=1, observations=observations)))
        exceeded = [response_row(rows[1], "stopped", stop_used, "comparisonStepsExhausted")]
        if proved_used > 70:
            exceeded.insert(0, response_row(rows[0], "used", proved_used, "used operations exceed the limit"))
        exchange = dict(basis=basis, stage=stage, reason=None, round=1, nextRound=None,
                        observations=[dict(o, status="checked") for o in observations],
                        responses=[response_row(rows[0], "used", proved_used),
                                   response_row(rows[1], "stopped", stop_used, "comparisonStepsExhausted")],
                        rejectedCertificates=[], aboveProductionLimit=[], comparisonLimitExceeded=exceeded,
                        tableTrials=trials, selectedBodies=[])
        recheck = directory / "program" / "report-1.json"
        _write(recheck, dict(group="fixture", input="case", definition=None, proofExchange=exchange))
        ref = lambda path: _reference(directory, path)  # noqa: E731
        run = dict(key=key, entry=entry, final=ref(recheck), assessment=None, rounds=[dict(
            round=1, issued=ref(issued), queries=ref(qfile), responses=ref(rfile), certificates=ref(cfile),
            recheck=ref(recheck))])
        answered = _validate_response(rfile, config, qfile, basis, 1)
        run["assessment"] = _proof_assessment(rows, answered, exchange, None, p1=True)
        return directory, run, exchange

    accepted_first = [trial(related, True), trial(ordinary, None, tried=False)]
    directory, run, exchange = scenario("other-candidate", ordinary, accepted_first)
    _verify_proof_run(directory, run, exchange, config, {}, {}, ([7], 0, {}, {}))
    print("comparison stop: an uncertified stop on a candidate other than the accepted one passed")
    cases = [
        ("stop on the accepted candidate", ("selected-candidate", related,
                                           [trial(ordinary, False), trial(related, True)]), {}),
        ("no accepted candidate", ("unaccepted", ordinary,
                                   [trial(related, False), trial(ordinary, False)]), {}),
        ("two accepted candidates", ("two-accepted", ordinary,
                                     [trial(related, True), trial(ordinary, True)]), {}),
        ("unfinished exchange", ("collected", ordinary, accepted_first), dict(stage="collected")),
        ("certified answer beyond the limit", ("certified", ordinary, accepted_first), dict(proved_used=71)),
    ]
    for label, (name, stopped, trials), options in cases:
        directory, run, exchange = scenario(name, stopped, deepcopy(trials), **options)
        try:
            _verify_proof_run(directory, run, exchange, config, {}, {}, ([7], 0, {}, {}))
        except ValueError as error:
            _require("exhausted comparison limit" in str(error), f"{label}: wrong rejection: {error}")
        else:
            raise AssertionError(f"{label}: accepted a mandatory stop without meeting the other-candidate rule")
        print(f"comparison stop: rejected {label}")
    # 任意の義務の打ち切りは、採った候補の証明書を伴わない打ち切りでも受け入れる。
    directory, run, exchange = scenario("optional", related, [trial(ordinary, False), trial(related, True)],
                                        obligation="branchFact")
    _verify_proof_run(directory, run, exchange, config, {}, {}, ([7], 0, {}, {}))
    print("comparison stop: an optional-obligation stop on the accepted candidate passed")
    for used, valid in ((0, False), (None, False), (68, False), (69, True), (70, True), (71, False)):
        for label, candidate, role in (("D1", ordinary, "required"), ("optional", related, "branchFact")):
            directory, run, exchange = scenario(f"{label}-{used}", candidate, accepted_first,
                                                stop_used=used, obligation=role)
            try:
                _verify_proof_run(directory, run, exchange, config, {}, {}, ([7], 0, {}, {}))
            except ValueError as error:
                _require(not valid and "exhausted comparison limit" in str(error), str(error))
            else:
                _require(valid, f"{label}: accepted invalid stop with usedOperations={used}")
    print("comparison stop: D1 and optional boundaries 0, null, 68, 69, 70, 71 checked")
    # 深い入れ子の JSON は、再帰の上限の RecursionError でなく、理由つきの ValueError で断る。読める深さは
    # Python の版で違う（3.9 は約 1,000、3.13 は 5,000 を読み 100,000 を断る）ので、どの版でも断る深さにする。
    deep = root / "deep.json"
    deep.write_text("[" * 200_000 + "]" * 200_000, encoding="utf-8")
    try:
        _read(deep)
    except ValueError as error:
        _require("JSON nesting exceeds" in str(error), f"deep JSON: wrong rejection: {error}")
    else:
        raise AssertionError("deep JSON was read")
    print("deep JSON: rejected with a reason")


def _test_stopped_scopes():
    import subprocess

    leftover = subprocess.run(["systemctl", "--user", "list-units", "--all", "--no-legend",
                               f"{_SCOPE_PREFIX}*.scope"], capture_output=True, text=True)
    _require(leftover.returncode == 0, f"could not list stopped scopes: {leftover.stderr}")
    _require(leftover.stdout.strip() == "", f"stopped scopes were left: {leftover.stdout}")


def _test_scope_memory_peak(root):
    """短命の子でも scope の値を採り、読めない scope に wait4 の値を入れない。"""
    from signal import SIGKILL
    from unittest.mock import patch

    root.mkdir()
    runner = root / "systemd-run"
    runner.write_text(f"#!{sys.executable}\n" + '''
import os, runpy, sys
from pathlib import Path
unit = next(arg.removeprefix("--unit=") for arg in sys.argv[1:sys.argv.index("--")]
            if arg.startswith("--unit="))
with Path(os.environ["FORMAL_TEST_SCOPE_LAUNCHES"]).open("a") as stream:
    print(unit, file=stream)
command = sys.argv[sys.argv.index("--") + 1:]
if command[3:4] != ["_scope-child"]:
    os.execvp(command[0], command)
if os.environ.get("FORMAL_TEST_SCOPE_STOP"):
    command[6:] = [sys.executable, "-c", "import os, signal; os.kill(os.getppid(), signal.SIGTERM)"]
assert command[4] == unit
original = Path.read_text
def read(path, *args, **kwargs):
    if path == Path("/proc/self/cgroup"):
        return f"0::/test.slice/{unit}\\n"
    if path == Path("/sys/fs/cgroup/test.slice", unit, "memory.peak"):
        return Path(os.environ["FORMAL_TEST_MEMORY_FILE"]).read_text(*args, **kwargs)
    return original(path, *args, **kwargs)
Path.read_text = read
sys.argv = command[2:]
sys.path.insert(0, str(Path(sys.argv[0]).parent))
sys.dont_write_bytecode = True
runpy.run_path(sys.argv[0], run_name="__main__")
''', encoding="utf-8")
    runner.chmod(0o755)
    controller = root / "systemctl"
    controller.write_text(f"#!{sys.executable}\n" + '''
from fnmatch import fnmatchcase
import os, sys
from pathlib import Path
if sys.argv[2] == "list-units":
    for row in Path(os.environ["FORMAL_TEST_SCOPE_LIST"]).read_text().splitlines():
        if fnmatchcase(row.split()[0], sys.argv[-1]):
            print(row)
elif sys.argv[2] == "kill":
    if "FORMAL_TEST_SCOPE_KILLS" in os.environ:
        Path(os.environ["FORMAL_TEST_SCOPE_KILLS"]).write_text(" ".join(sys.argv[1:]) + "\\n")
    sys.exit(7)
elif "--property=Result" in sys.argv:
    print("oom-kill")
''', encoding="utf-8")
    controller.chmod(0o755)
    launches = root / "scope-launches"
    listed = root / "scope-list"
    environment = dict(PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
                       FORMAL_TEST_SCOPE_LAUNCHES=str(launches), FORMAL_TEST_SCOPE_LIST=str(listed))
    with patch.dict(os.environ, environment), patch.dict(_SYSTEMD_PROBE, clear=True):
        for name, payload, expected in (("small", "41943040\n", 41943040), ("large", "73400320\n", 73400320),
                                        ("unreadable", None, None), ("invalid", "-1\n", None)):
            fixture = root / name
            if payload is not None:
                fixture.write_text(payload, encoding="ascii")
            env = dict(os.environ, FORMAL_TEST_MEMORY_FILE=str(fixture))
            with (root / f"{name}.log").open("wb") as stream:
                status, peak, reason = _run_child([sys.executable, "-c", "pass"], None, env, stream,
                                                  20, 256 * 1024**2, method="cgroup")
            _require((status, peak, reason) == ((0, None, False), expected, None),
                     f"{name}: scope memory.peak expected {expected}, got {peak}; exit {status}")
            fields = _memory_fields([dict(limit=256 * 1024**2, peak=peak)])
            _require(fields == dict(memoryLimitBytes=256 * 1024**2, peakRssBytes=expected),
                     f"{name}: part did not record the scope peak and limit: {fields}")
        env = dict(os.environ, FORMAL_TEST_MEMORY_FILE=str(root / "large"), FORMAL_TEST_SCOPE_STOP="1")
        with (root / "stopped.log").open("wb") as stream:
            status, peak, reason = _run_child([sys.executable, "-c", "pass"], None, env, stream,
                                              20, 128 * 1024**2, method="cgroup")
        _require(status == (None, 15, False) and peak == 73400320 and reason is not None
                 and "stopped at the memory limit" in reason, f"scope stop lost its signal or peak: {status} {peak} {reason}")
        # 一覧には実際の起動命令から控えた名前を使う。起動時と照合時で接頭辞がずれても検出するためである
        # （設計書 07-03「Test design principles」）。
        foreign = "benitoite-formal-1-00000000000000000000000000000000-other.scope"
        foreign_row = f"{foreign} loaded active running Other scope\n"
        listed.write_text(foreign_row, encoding="ascii")
        _test_stopped_scopes()
        for unit in launches.read_text(encoding="ascii").splitlines():
            listed.write_text(f"{foreign_row}{unit} loaded failed failed Test scope\n", encoding="ascii")
            try:
                _test_stopped_scopes()
            except ValueError as error:
                _require("stopped scopes were left" in str(error) and unit in str(error) and foreign not in str(error),
                         f"scope cleanup check reported the wrong unit: {error}")
            else:
                raise AssertionError(f"scope cleanup check accepted leftover {unit}")
        kills = root / "scope-kills"
        with (root / "timeout.log").open("wb") as stream, \
                patch.dict(os.environ, FORMAL_TEST_SCOPE_KILLS=str(kills)), \
                patch(__name__ + "._process_tree", side_effect=OSError("ps denied")) as listed, \
                patch("os.kill") as individual, patch("os.killpg", wraps=os.killpg) as group:
            status, _, reason = _run_child([sys.executable, "-c", "import time; time.sleep(10)"], None, None, stream,
                                           1, 128 * 1024**2, method="cgroup")
        group.assert_called_once_with(listed.call_args.args[0], SIGKILL)
        _require(status == (None, None, True) and reason is None, f"scope timeout not preserved: {status} {reason}")
        _require(kills.read_text().startswith("--user kill --signal=SIGKILL benitoite-formal-")
                 and listed.call_count == 1 and not individual.called, "scope timeout bypassed the launch group")
    print("scope cleanup: another run's scope ignored; own leftover scopes rejected")
    print("scope memory.peak: distinct byte counts, null on unreadable input, SIGTERM with OOM peak")
    print("scope timeout: denied scope kill and unavailable process list stopped the launch group")


def _test_child_exit(root):
    """終了済みの子のOS終了を監視失敗へ変えず、stdoutと原終了・監視結果を別々に保管する。"""
    from signal import SIGTERM
    from time import sleep
    from unittest.mock import patch

    root.mkdir()
    real_wait4, real_killpg = os.wait4, os.killpg
    for label, child_code, expected_code, expected_signal in (
        ("success", "sys.exit(0)", 0, None),
        ("rejection", "sys.exit(7)", 7, None),
        ("signal", f"os.kill(os.getpid(), {int(SIGTERM)})", None, int(SIGTERM)),
    ):
        directory = root / label
        directory.mkdir()
        reaped, late_signals = set(), []

        def delayed_return(pid, options):
            result = real_wait4(pid, options)
            if result[0]:
                reaped.add(result[0])
                # 外部依存のwait4だけを遅らせる。カーネルでは既に終了・回収済みである。
                sleep(0.4)
            return result

        def own_group_only(group, signal):
            if group in reaped:
                # 未修正版のred確認でも、再利用されたPIDへ信号を送らない。
                late_signals.append((group, signal))
                return
            return real_killpg(group, signal)

        children = []
        script = "import json,os,sys,time; time.sleep(0.02); print(json.dumps({'value': 1}),flush=True); " + child_code
        env = dict(os.environ, **{_SCOPE_ENV: "1"})
        with patch("os.wait4", side_effect=delayed_return), patch("os.killpg", side_effect=own_group_only):
            status = _execute(directory, dict(group="fixture", input=label),
                              [sys.executable, "-c", script], 3, children, env=env, memory="script")
        expected = dict(code=expected_code, signal=expected_signal, timedOut=False)
        _require(status == expected and status.memory_stop is None,
                 f"{label}: the child's OS exit was replaced by a monitor error: {status}")
        _require(not late_signals, f"{label}: signal sent after reaping the launch PID")
        log = directory / children[0]["artifact"]["path"]
        _require(json.loads(log.read_text(encoding="utf-8")) == {"value": 1},
                 f"{label}: successful JSON stdout was changed")
        _require(_read(log.with_name(log.stem + ".outcome.log")) ==
                 dict(version=1, osExit=dict(code=expected_code, signal=expected_signal),
                      monitorExit=expected, reason=None), f"{label}: raw exit or monitor outcome was not saved")
    print("child exit: OS success, rejection and signal preserved after delayed wait4; JSON stdout unchanged")


def _test_rss_watch_failure(root):
    from signal import SIGKILL
    from unittest.mock import patch

    root.mkdir()
    for name, payload, message in (
        ("denied", "printf 'ps denied the process list\\n' >&2\nexit 7\n", "ps exit 7: ps denied the process list"),
        ("malformed", "printf '1 0 unreadable\\n'\n", "invalid ps process row"),
        ("missing", "printf '1 0 1024\\n'\n", "child is missing from the ps process list"),
    ):
        directory = root / name
        directory.mkdir()
        ps, pid_file, sampled = (directory / file for file in ("ps", "child.pid", "sampled"))
        # 一度測った後に列挙が失敗する場合も、前の一覧の PID に個別の信号を送らない。
        first_sample = '''
if [ ! -e "$FORMAL_TEST_SAMPLED" ] && [ -s "$FORMAL_TEST_CHILD_PID" ]; then
    read -r child < "$FORMAL_TEST_CHILD_PID"
    : > "$FORMAL_TEST_SAMPLED"
    printf '%s 1 1024\\n2147483647 %s 1024\\n' "$child" "$child"
    exit 0
fi
'''
        ps.write_text("#!/bin/sh\n" + (first_sample if name == "denied" else "") + payload, encoding="utf-8")
        ps.chmod(0o755)
        children = []
        env = dict(os.environ, PATH=str(directory) + os.pathsep + os.environ["PATH"], **{_SCOPE_ENV: "1"},
                   FORMAL_TEST_CHILD_PID=str(pid_file), FORMAL_TEST_SAMPLED=str(sampled))
        script = ("import os, pathlib, sys, time; "
                  "pathlib.Path(sys.argv[1]).write_text(str(os.getpid()) + chr(10)); time.sleep(10)")
        with patch.dict(os.environ, env), patch("os.kill") as individual, patch("os.killpg", wraps=os.killpg) as group:
            status = _execute(directory, dict(group="fixture", input=name), [sys.executable, "-c", script, pid_file],
                              2, children, memory="script")
        _require(status == dict(code=None, signal=SIGKILL, timedOut=False),
                 f"{name}: RSS observation failure not stopped: {status}")
        log = (directory / children[0]["artifact"]["path"]).read_text(encoding="utf-8")
        reason = f"process-tree RSS watch failed: {message}"
        _require(reason in str(status) and log.rstrip().endswith(f"formal plan: {reason}"),
                 f"{name}: observation failure not recorded as the final marker")
        outcome = _read((directory / children[0]["artifact"]["path"]).with_name("command-0000.outcome.log"))
        _require(outcome == dict(version=1, osExit=dict(code=None, signal=int(SIGKILL)),
                                monitorExit=dict(status), reason=reason),
                 f"{name}: raw OS termination and monitor failure were not separately saved")
        child = int(pid_file.read_text())
        group.assert_called_once_with(child, SIGKILL)
        _require((name != "denied" or sampled.is_file()) and not individual.called,
                 f"{name}: did not stop only the launch group")
        try:
            os.waitpid(child, os.WNOHANG)
        except ChildProcessError:
            pass
        else:
            raise AssertionError(f"{name}: child not reaped after RSS observation failure")
        print(f"memory watch: {name}: RSS observation failure, launch group stopped and child reaped")


def _test_memory_limits(root):
    """上限つきの起動・上限を超えた子の停止・最大常駐量の欄を、小さな入力と 64 MiB の上限で確かめる。"""
    root.mkdir()
    mib = 1024**2
    allocate = root / "allocate"
    allocate.write_text(f"#!{sys.executable}\n" + '''
import sys, time
from pathlib import Path
held = bytearray(int(sys.argv[1]) * 1024 * 1024)
held[::4096] = b"x" * len(range(0, len(held), 4096))
time.sleep(float(sys.argv[2]))
if sys.platform.startswith("linux"):
    try:
        group = next(row[3:] for row in Path("/proc/self/cgroup").read_text().splitlines() if row.startswith("0::"))
        if int((Path("/sys/fs/cgroup") / group.lstrip("/") / "memory.peak").read_bytes()) > 0:
            print("memory.peak readable")
    except (OSError, ValueError, StopIteration):
        pass
''', encoding="utf-8")
    allocate.chmod(0o755)
    linux = sys.platform.startswith("linux")
    methods = [None, "watch"]

    def under_peak(label, log, peak, limit):
        # 実機で scope のファイルを読める場合は、測れなかったことにして通さない
        # （設計書 07-03「Test design principles」）。
        if linux and (label != "cgroup" or "memory.peak readable" not in log.read_text(encoding="utf-8")):
            return peak is None
        return peak is not None and 32 * mib < peak < limit

    def stopped_peak(label, peak):
        if peak is None:
            return linux
        return not (linux and label == "watch") and peak > 0

    for method in methods:
        label = method or ("cgroup" if sys.platform.startswith("linux") else "watch")
        under = root / f"under-{label}.log"
        with under.open("wb") as stream:
            (code, signal, timed_out), peak, stop = _run_child([allocate, "32", "0.6"], None, None, stream, 20,
                                                               256 * mib, method=method)
        _require((code, signal, timed_out, stop) == (0, None, False, None)
                 and under_peak(label, under, peak, 256 * mib),
                 f"{label}: child under the limit was stopped or lost its peak: {code} {signal} {stop} {peak}")
        with (root / f"over-{label}.log").open("wb") as stream:
            (code, signal, timed_out), peak, stop = _run_child([allocate, "256", "10"], None, None, stream, 20,
                                                               64 * mib, method=method)
        _require(code is None and signal in ({9, 15} if label == "cgroup" else {9}) and not timed_out
                 and stop is not None and f"memory limit of {64 * mib} bytes" in stop
                 and stopped_peak(label, peak),
                 f"{label}: child over the limit was not stopped: {code} {signal} {stop}")
        print(f"memory limit ({label}): 32 MiB under 256 MiB passed; 256 MiB over 64 MiB stopped, "
              f"peak RSS {peak} bytes")
    with (root / "unlimited.log").open("wb") as stream:
        (code, signal, _), peak, stop = _run_child([allocate, "32", "0"], None, None, stream, 20, None)
    _require(code == 0 and stop is None and (peak is None if linux else peak > 32 * mib),
             "unlimited child peak differs")
    # 打ち切りは上限の停止と区別する。
    with (root / "timeout.log").open("wb") as stream:
        (code, signal, timed_out), _, stop = _run_child([allocate, "1", "10"], None, None, stream, 0.5, 64 * mib)
    _require((code, signal, timed_out, stop) == (None, None, True, None), "timeout was taken for a memory stop")

    # _execute は応答器と Lean の比較の実行ファイルの名前で上限を選び、止めた理由を終了と記録に残す。
    lean = root / "surfaceCheck"
    lean.symlink_to(allocate)
    children, launches = [], _start_resource_use()
    with _test_small_memory_limits(64 * mib):
        status = _execute(root, dict(group="fixture", input="memory"), [lean, "256", "10"], 20, children)
    _require(status["code"] is None and status["signal"] in ({9, 15} if linux else {9})
             and not status["timedOut"] and "memory limit" in str(status),
             f"stopped surfaceCheck lost its reason: {status}")
    _require(json.loads(json.dumps(children[0]["exit"])) == dict(code=None, signal=status["signal"], timedOut=False),
             "the stopped exit changed its recorded shape")
    try:
        _exit(status)
    except _ComparisonFailure as error:
        _require("stopped at the memory limit" in str(error), f"exit report lost the memory stop: {error}")
    else:
        raise AssertionError("a memory stop was accepted")
    text = (root / children[0]["artifact"]["path"]).read_text(encoding="utf-8")
    _require("formal plan: stopped at the memory limit of 67108864 bytes" in text, "log lacks the memory stop")
    _execute(root, dict(group="fixture", input="plain"), [sys.executable, "-c", "pass"], 20, children)
    _require(children[1]["exit"] == dict(code=0, signal=None, timedOut=False) and str(children[1]["exit"])
             == "{'code': 0, 'signal': None, 'timedOut': False}", "plain exit changed")
    _require([row["limit"] for row in launches] == [64 * mib, None]
             and (launches[1]["peak"] is None if linux else all(row["peak"] > 0 for row in launches)),
             f"launch limits or peaks lost: {launches}")
    fields = _memory_fields(launches)
    _require(fields == dict(memoryLimitBytes=64 * mib, peakRssBytes=launches[0]["peak"]),
             f"part memory fields differ: {fields}")
    _require(_memory_kind(["/x/answer_proof_queries"]) == "answerer" and _memory_kind(["lake", "build"]) is None
             and all(_memory_kind([name]) == "lean" for name in _LEAN_EXECUTABLES), "memory kinds differ")
    _require(_memory_fields([]) == dict(memoryLimitBytes=None, peakRssBytes=None)
             and _memory_fields([dict(limit=None, peak=9), dict(limit=5, peak=7)])
             == dict(memoryLimitBytes=None, peakRssBytes=9)
             and _memory_fields([dict(limit=2, peak=7), dict(limit=5, peak=7)])
             == dict(memoryLimitBytes=5, peakRssBytes=7), "memory field selection differs")
    # 台本の段: 中で応答器と Lean を起動する Python の台本は、台本と子孫の全体に上限を付ける。台本が別の
    # セッションで起動した子（formal_plan の _execute の子と同じ起動の仕方）も数え、上限を超えたら子孫ごと止める。
    gates = _gate_commands()
    scripts = {stage for stage, spec in gates.items() if _script_memory_stage(stage, spec)}
    _require({"record-projection", "entry-acceptance", "named-final", "proof-recheck", "at-entry"} <= scripts
             and not scripts & {"resource-compare", "p1-scope", "lean-build", "coverage-total", "check-axioms"}
             and all(gates[stage].argv[0] == "python3" for stage in scripts), f"script stages differ: {sorted(scripts)}")
    script = root / "script.py"
    script.write_text('''
import subprocess, sys, time
# 別のセッションで子を起動し、子の PID を書いてから待つ。
child = subprocess.Popen([sys.argv[1], sys.argv[3], sys.argv[4]], start_new_session=True)
open(sys.argv[2], "w").write(str(child.pid))
sys.exit(child.wait())
''', encoding="utf-8")
    for method in methods:
        label = method or ("cgroup" if sys.platform.startswith("linux") else "watch")
        pid_file = root / f"script-child-{label}.pid"
        under = root / f"script-under-{label}.log"
        with under.open("wb") as stream:
            (code, signal, _), peak, stop = _run_child([sys.executable, script, allocate, pid_file, "32", "0.6"],
                                                       None, None, stream, 20, 128 * mib, method=method)
        _require((code, signal, stop) == (0, None, None) and under_peak(label, under, peak, 128 * mib),
                 f"{label}: script under the limit was stopped or lost the child's peak: {code} {signal} {stop} {peak}")
        with (root / f"script-over-{label}.log").open("wb") as stream:
            (code, signal, _), peak, stop = _run_child([sys.executable, script, allocate, pid_file, "256", "10"],
                                                       None, None, stream, 20, 128 * mib, method=method)
        _require(code != 0 and stop is not None and f"memory limit of {128 * mib} bytes" in stop,
                 f"{label}: script over the limit was not stopped: {code} {signal} {stop}")
        grandchild = int(pid_file.read_text())
        for _ in range(40):
            try:
                os.kill(grandchild, 0)
            except ProcessLookupError:
                break
            __import__("time").sleep(0.05)
        else:
            raise AssertionError(f"{label}: the script's child outlived the memory stop")
        print(f"memory limit ({label}): script with a 32 MiB child passed; with a 256 MiB child stopped "
              f"({'signal ' + str(signal) if signal else 'exit ' + str(code)}), peak RSS {peak} bytes")
    children, launches = [], _start_resource_use()
    with _test_small_memory_limits(128 * mib):
        status = _execute(root, dict(group="stage", input="record-projection"),
                          [sys.executable, "-B", script, allocate, root / "script-execute.pid", "256", "10"], 20,
                          children, memory="script")
    _require(status["code"] != 0 and status.memory_stop is not None
             and status.memory_stop.startswith(f"{Path(sys.executable).name} -B script.py stopped at the memory limit")
             and launches == [dict(limit=128 * mib, peak=launches[0]["peak"])],
             f"script stage stop lost its reason or limit: {status} {launches}")
    # 打ち切り: 別のセッションの子を起動した台本を打ち切ると、子も止まり、scope も残らない。上限なし・
    # 上限つき（Linux は cgroup、どちらも見張り）の三通りで確かめる。
    for method, limit in ((None, None), (None, 128 * mib), ("watch", 128 * mib)):
        label = "unlimited" if limit is None else method or ("cgroup" if sys.platform.startswith("linux") else "watch")
        pid_file = root / f"script-timeout-{label}.pid"
        with (root / f"script-timeout-{label}.log").open("wb") as stream:
            (code, signal, timed_out), _, stop = _run_child(
                [sys.executable, script, allocate, pid_file, "1", "60"], None, None, stream, 2, limit, method=method)
        _require((code, signal, timed_out, stop) == (None, None, True, None),
                 f"{label}: timed-out script changed its exit: {code} {signal} {timed_out} {stop}")
        grandchild = int(pid_file.read_text())
        for _ in range(40):
            try:
                os.kill(grandchild, 0)
            except ProcessLookupError:
                break
            __import__("time").sleep(0.05)
        else:
            raise AssertionError(f"{label}: the script's child outlived the timeout")
        print(f"timeout ({label}): script and its child in another session stopped")
    if linux:
        _test_stopped_scopes()
    print("memory limit: surfaceCheck stopped with its reason; part fields from the largest child")


def _test_surface_verdicts(root):
    root.mkdir()
    key = dict(group="fixture", input="one")
    program = dict(key, kind="program", name=None)
    body = dict(key, kind="definition", name="fn:0")
    accepted = dict(status="accepted", code=None, location=None)
    at_body = dict(source=None, start=None, end=None, path=[0, 0, 1], index=None)
    rejected = dict(status="rejected", code=None, location=at_body)
    allowed = dict(accepted, phase="requiredCheck", reason=None)
    denied = dict(rejected, phase="typing", reason="type or certificate check failed")
    exit_ok = dict(code=0, signal=None, timedOut=False)
    scope = root / "input-0000/scope.json"
    scope.parent.mkdir()
    _write(scope, {"key": key})
    report = scope.parent / "batch.json"
    outcome = dict(key=key, rustExcluded=[], outsideNames=[], original=dict(result={"ok": True}, reason=None),
                   batch=dict(report=None, reason=None))
    proved = _proof_assessment([], [], {"observations": []}, None, p1=False)
    result = dict(inputs=[outcome], proofRuns=[
        dict(key=key, entry=_ORIGINAL, final=None, assessment=proved),
        dict(key=key, entry=dict(mode="definition", target=body["name"], variant="normalized"),
             final=None, assessment=proved),
    ])

    for category, fixed, mutations in (
        ("outOfScope", allowed, [("acceptance to rejection", denied)]),
        ("lazyRestriction", denied, [
            ("rejection to stopped", dict(denied, status="unknown", reason="budget")),
            ("code changed", dict(denied, code="E0519")),
            ("location changed", dict(denied, location=dict(at_body, path=[0, 1, 1]))),
            ("reason changed", dict(denied, reason="another type error")),
        ]),
    ):
        batch = dict(category=category, unconvertiblePrims=[], check=fixed)
        expected = dict(key=body, rust=accepted, lean={field: fixed[field] for field in accepted},
                        comparison="notComparable", batch=batch, reason=category)
        unit = dict(keys=[key], rowKeys=[program, body], expected=[expected])
        actual = dict(group=key["group"], input=key["input"], kind="definition", definition=body["name"], **batch)
        cases = [("fixed", [actual], "notComparable")]
        cases.extend((label, [dict(actual, check=check)], "mismatched") for label, check in mutations)
        cases.extend([
            ("check missing", [{field: value for field, value in actual.items() if field != "check"}], "mismatched"),
            ("result missing", [], "mismatched"),
        ])
        for label, observations, comparison in cases:
            _write(report, dict(outcomes=observations, preparationErrors=[]))
            outcome["batch"]["report"] = _reference(root, report)
            rows = _surface_rows(unit, result, root)
            inventory = {ref["path"]: ref for ref in [_reference(root, scope), outcome["batch"]["report"]]}
            _require([r["comparison"] for r in rows] == ["matched", comparison],
                     f"{category}/{label}: result classifications differ")
            status = _comparison_exit(unit, rows, inventory, exit_ok)
            _require(status["code"] == int(comparison == "mismatched"), f"{category}/{label}: wrong part exit")
            print(f"batch {category}: {label} -> {comparison}, exit={status['code']}")
    excluded = dict(key=key, rustExcluded=["external function"], outsideNames=[], original=None, batch=None)
    legacy = dict(inputs=[excluded], proofRuns=[])
    unit = dict(keys=[key], rowKeys=[program], expected=[])
    row, = _surface_rows(unit, legacy, root)
    _require(row["comparison"] == "mismatched" and row["reason"] == "unrecognized Rust exclusion",
             "former external exclusion counted as a Rust diagnosis")
    print("former external exclusion: mismatched")
    rust_location = dict(source="testdata/lexical/unterminated_string.bnt", start=67, end=78,
                         path=None, index=None)
    excluded.update(rustExcluded=["Some(E0108)"], rustDiagnostic=dict(code="E0108", location=rust_location))
    row, = _surface_rows(unit, legacy, root)
    _require(row["comparison"] == "excluded" and
             row["rust"] == dict(status="rejected", code="E0108", location=rust_location, detail=["Some(E0108)"]),
             "the per-input surface comparison lost the Rust rejection diagnostic")
    fixed = {**row, "rust": {field: row["rust"][field] for field in accepted},
             "lean": {field: row["lean"][field] for field in accepted}}
    witness = _reference(root, scope)
    _rows(dict(unit, expected=[fixed]), [row], {witness["path"]: witness})
    for bad in (dict(fixed["rust"], code="E0401"),
                dict(fixed["rust"], location=dict(rust_location, start=68))):
        try:
            _rows(dict(unit, expected=[dict(fixed, rust=bad)]), [row], {witness["path"]: witness})
        except _ComparisonFailure as error:
            _require("unexpected rust judgment" in str(error), str(error))
        else:
            raise AssertionError("the per-input surface comparison accepted a wrong approved Rust diagnostic")
    for diagnostic, message in ((None, "invalid fields"),
                                (dict(excluded["rustDiagnostic"], code="E0401"), "diagnostic code differs")):
        excluded["rustDiagnostic"] = diagnostic
        try:
            _surface_rows(unit, legacy, root)
        except ValueError as error:
            _require(message in str(error), str(error))
        else:
            raise AssertionError("the per-input surface comparison accepted a missing or different Rust diagnostic")


def _test_scope_runs_match():
    # 実測の値。拒否の形の budget-whole-inner は、Lean・Rust とも旧 49,159・At 65,536（全体で停止）。
    # 受理対照は At の検査の pattern が局所なので、旧が 49,160 になる。
    runs = dict(legacy=dict(stopped=None, wholeOperations=49159),
                at=dict(stopped=dict(scope="whole", resource="operations"), wholeOperations=65536))
    observed = dict(budget=[dict(defaultLimits=True, scopeRuns=[dict(key=dict(definition=".sample", surfacePreorder=0),
                                                                    **runs)])])
    report = dict(scopeRuns=[dict(key=dict(definition="fn:1", surfacePreorder=0), legacy=runs["legacy"],
                                  at=dict(stopped=None, wholeOperations=10)),
                             dict(key=dict(definition="fn:43", surfacePreorder=0), **runs)])
    _require(_scope_runs_match(report, observed, "fn:43"), "matching scope runs rejected")
    for label, changed in (
        ("counterpart legacy operations", dict(runs, legacy=dict(stopped=None, wholeOperations=49160))),
        ("at stop", dict(runs, at=dict(runs["at"], stopped=None))),
    ):
        other = dict(scopeRuns=[dict(key=dict(definition="fn:43", surfacePreorder=0), **changed)])
        _require(not _scope_runs_match(other, observed, "fn:43"), f"{label}: differing scope runs accepted")
    _require(not _scope_runs_match(dict(), observed, "fn:43"), "missing Lean scope runs accepted")
    _require(not _scope_runs_match(report, observed, "fn:2"), "missing Lean body accepted")
    print("whole budget: scope run states compared for both analyses")


def _test_budget_timeout(root):
    root.mkdir()
    stage = "budget-whole-inner"
    key = dict(group="golden", input=stage)
    row_key = dict(key, kind="program", name=None)
    observed = dict(accepted=False, limits=None, diagnostics=[
        dict(code="Some(E0519)", data=dict(scope=dict(budget=[
            dict(analysis="at", resource="operations", scope="whole", limit=65536)])))])
    fixed = dict(key=row_key, reason="budgetWholeInnerTimeout", comparison="notComparable", batch=None,
                 rust=dict(status="rejected", code="E0519", location=None),
                 lean=dict(status="unknown", code=None, location=None))
    config = dict(leanArgs=["-M", "12288"], timeoutSeconds=_TIMEOUTS, memoryLimits=_MEMORY_LIMITS)
    tool = dict(name="surfaceCheck", version="fixture", sha256="0" * 64)
    tools = {"lean-toolchain": dict(version="fixture"), "lean": dict(version="fixture"), tool["name"]: tool}
    logfile = root / "command-0000.log"
    logfile.write_text("stopped after 600 seconds\n", encoding="utf-8")
    ref = _reference(root, logfile)
    inventory = {ref["path"]: ref}
    timed_out = dict(code=None, signal=None, timedOut=True)
    directory = root / "part.json"
    for label, expectations, duration, exit_, comparison in (
        ("approved", [fixed], 600, timed_out, "notComparable"),
        ("unapproved", [], 600, timed_out, "mismatched"),
        ("short", [fixed], 60, timed_out, "mismatched"),
        ("signal", [fixed], 600, dict(code=None, signal=9, timedOut=False), "mismatched"),
    ):
        unit = dict(id=stage + "-0000", stage=stage, first=0, last=1, keys=[key], rowKeys=[row_key],
                    expected=expectations)
        child = dict(key=key, exit=exit_, artifact=ref, wallNanos=duration * 10**9,
                     argv=["surfaceCheck", "corpus.json", "builtins.json", "stdlib.json",
                           key["group"], key["input"], "surface.json"], proofExchange=None)
        row = _budget_whole_row(root, unit, child, observed, config)
        _require(row["comparison"] == comparison, f"{label}: whole-budget disposition differs")
        result = _comparison_exit(unit, [row], inventory, _budget_part_status(row, exit_))
        _require((result["code"] == 0) == (label == "approved"), f"{label}: whole-budget exit differs")
        if label == "approved":
            counts = dict(_counts([]), notComparable=1)
            _require(_counts([row]) == counts, "timeout counted as success")
            part = dict(unit, version=1, planSha256="0" * 64, toolArtifacts=[tool], wallNanos=child["wallNanos"],
                        environment=dict(head="1" * 40, worker=None, node="fixture", platform="fixture",
                                         architecture="fixture", role="part", leanToolchain="fixture",
                                         leanVersion="fixture", rustcVersion=None, leanArgs=config["leanArgs"],
                                         memoryLimitBytes=None, peakRssBytes=None),
                        command=["run"], exit=result, commandExits=[child], counts=counts, rows=[row],
                        artifacts=[ref], proofRuns=[])
            _write(directory, part)
            _require(_part(directory, part["planSha256"], unit, dict(head="1" * 40, config=config), tools)[0] == counts,
                     "approved timeout failed read-back without surface.json")
    print("whole budget: approved 600-second timeout re-read without verdict; other stops refused")


def _test_production_limit(root):
    root.mkdir()
    key = dict(group="golden", input="fixture")
    files = [root / "exchange" / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
    report = root / "production.json"
    logfile = root / "command.log"
    logfile.write_text("fixture\n", encoding="utf-8")
    argv = ["surfaceCheck", *map(str, files), key["group"], key["input"], str(report), "--proof-steps", "7"]
    config = dict(productionProofMultiplier=1, proofSteps=dict(value=7))

    for code, verdict, expected in (
        (0, {"ok": True}, "acceptedAtBoth"),
        (1, {"ok": False, "error": {"path": [0], "reason": "type or certificate check failed"}}, "comparisonOnly"),
        (2, {"ok": True}, None),
    ):
        status = dict(code=code, signal=None, timedOut=False)
        child = dict(argv=argv, exit=status, artifact=_reference(root, logfile))
        _write(report, dict(group=key["group"], input=key["input"], definition=None,
                            effectiveDefaultProofSteps=7, result=verdict))
        try:
            accepted = _production_result(root, root, key, files, config, child)
        except _ComparisonFailure:
            _require(expected is None, "actual production judgment was lost")
        else:
            _require(_PRODUCTION_BUCKETS[True, accepted] == expected, "production acceptance comparison differs")
    original = dict(entry=_ORIGINAL, rounds=[dict(round=1, responses={"path": "response.json"})])
    batch = dict(entry=dict(mode="definition"), rounds=[dict(round=0, responses=None)])
    try:
        _require_external_rounds(_external_round_entries([original, batch]))
    except _ComparisonFailure:
        batch["rounds"] = original["rounds"]
        _require_external_rounds(_external_round_entries([original, batch]))
    else:
        raise AssertionError("round zero counted as an external exchange")
    print("production limit: both/only-comparison accepted; preparation failure and empty batch round refused")


def _test_reuse(root):
    """表層の入力の再利用: 鍵の選び方、写し方、応答の出し直し、引用の照合、結果の比較。"""
    from copy import deepcopy
    import shutil
    from unittest.mock import patch

    root.mkdir()
    bundle = root / "bundle"
    bundle.mkdir()
    keys = [dict(group="fixture", input=name) for name in ("a.bnt", "b.bnt")]
    exchange = {"corpus": "corpus", "builtins": "table", "stdlib": "table"}

    approval_file = bundle / "sources/formal/approval.md"
    approval_file.parent.mkdir(parents=True)
    approval_file.write_text("The opaque definition has no Lean observation.\n", encoding="utf-8")
    approval_ref = _reference(bundle, approval_file)

    def write_bundle(definitions):
        for role in exchange:
            rows = [dict(group=key["group"], name=key["input"], excluded=[],
                         definitions=definitions.get(key["input"], []) if role == "corpus" else []) for key in keys]
            if role == "corpus":
                for row in rows:
                    row["impls"] = []
                    row["constants"] = []
            version = _DOCUMENT_VERSIONS[exchange[role]]
            _write(bundle / f"named-programs-{role}.json", dict(version=version, standardTable={}, inputs=rows))
        return [*(_reference(bundle, bundle / f"named-programs-{role}.json") for role in exchange), approval_ref]

    rows = [dict(key, kind="program", name=None) for key in keys]
    opaque = dict(keys[1], kind="unconverted", name="opaque")
    fixed = dict(key=opaque, comparison="notComparable", rust=dict(status="accepted", code=None, location=None),
                 lean=dict(status="outOfScope", code=None, location=None), batch=None, reason="fixture",
                 evidence=[dict(approval_ref, repo=FORMAL, path=approval_file.name)],
                 approval=dict(date="2026-11-25", reviewer="fixture", decision=dict(repo=FORMAL, path=approval_file.name)))
    unit = dict(id="surface-all-0000", stage="surface-all", first=0, last=2, dependsOn=[], keys=keys,
                rowKeys=[*rows, opaque], expected=[fixed])
    tools = [dict(name="lean-toolchain", version="fixture", sha256="b" * 64),
             dict(name="lean", version="fixture", sha256="c" * 64),
             *(dict(name=name, version="fixture", sha256="d" * 64)
               for name in ("surfaceCheck", "surfaceCheckAll", "answer_proof_queries"))]
    config = dict(cargoFeatures=[], leanArgs=["-M", "12288"], exchangeVersions=dict(_DOCUMENT_VERSIONS),
                  proofExchange=dict(maxRounds=2, proofMultiplier=10, source="fixture"), seed=0,
                  proofSteps=dict(value=7, source="fixture"), timeoutSeconds=_TIMEOUTS,
                  memoryLimits=_MEMORY_LIMITS)

    def save_plan(name, head, artifacts, change=None):
        plan = dict(version=1, profile="local", base="1" * 40, head=head,
                    source=dict(changedPaths=[], diffSha256="3" * 64, untracked=[]), tools=tools,
                    config=deepcopy(config), artifacts=artifacts, units=[deepcopy(unit)])
        if change is not None:
            change(plan)
        path = root / name
        _write(path, plan)
        return path, plan

    artifacts = write_bundle({})
    previous_path, previous = save_plan("previous-plan.json", "2" * 40, artifacts)
    documents, indexes = _exchange_inputs([bundle / f"named-programs-{role}.json" for role in exchange], config)
    solver = root / "answer_proof_queries"
    solver.write_text(f"#!{sys.executable}\n" + '''
import hashlib, json, os, sys
from pathlib import Path
query = Path(sys.argv[4])
q = json.loads(query.read_bytes())
response = dict(version=5, basis=q["basis"], round=q["round"],
                queriesSha256=hashlib.sha256(query.read_bytes()).hexdigest(),
                responses=[dict(row, status="proved", reason=None, usedOperations=1, actions=[], certificate={})
                           for row in q["queryRows"]])
if os.environ.get("REUSE_TEST_SOLVER") == "changed":
    response["responses"][0]["usedOperations"] = 2
Path(sys.argv[5]).write_text(json.dumps(response))
''', encoding="utf-8")
    solver.chmod(0o755)

    # 前回の成功した部分。入力ごとの交換資料・照会・応答・判定の生の資料を置く。
    results = root / "previous-results"
    part_dir = results / unit["id"]
    previous_part = dict({field: unit[field] for field in _UNIT_FIELDS}, version=1, planSha256=digest(previous_path),
                         toolArtifacts=[dict(tool, sha256=str(i) * 64) for i, tool in enumerate(tools[2:])],
                         environment=dict(head=previous["head"], worker=None, node="fixture", platform="Fixture",
                                          architecture="fixture", role="part", leanToolchain="fixture",
                                          leanVersion="fixture", rustcVersion=None, leanArgs=config["leanArgs"],
                                          memoryLimitBytes=None, peakRssBytes=None),
                         command=["run"], exit=dict(code=0, signal=None, timedOut=False), commandExits=[],
                         wallNanos=1, counts=_counts([]), rows=[], artifacts=[], proofRuns=[])
    for position, key in enumerate(keys):
        input_dir = part_dir / f"input-{position:04d}"
        input_dir.mkdir(parents=True)
        files = _single_input(documents, indexes, _input_key(key), input_dir / "exchange")
        queries = input_dir / "program/queries-1"
        queries.mkdir(parents=True)
        query = queries / "queries.json"
        _write(query, dict(version=5, basis=dict(key=dict(key, kind="program", name=None)), round=1,
                           queryRows=[dict(path=[0], index=position, candidate={})]))
        response = input_dir / "program/response-0-0.json"
        command = [str(solver), *map(str, files), str(query), str(response)]
        _require(__import__("subprocess").run(command).returncode == 0, "fixture solver failed")
        log = input_dir / "command-0000.log"
        log.write_text("fixture\n", encoding="utf-8")
        outcome = dict(key=key, outsideNames=[], rustExcluded=[], rustDiagnostic=None,
                       original=dict(result={"ok": True}, reason=None),
                       batch=dict(reason=None, counts=dict(matched=position + 1), reused=0, additionalQueries=1,
                                  report=None))
        _write(input_dir / "scope.json", outcome)
        relative = Path(input_dir.name)
        previous_part["commandExits"].append(dict(key=key, argv=command, exit=dict(code=0, signal=None, timedOut=False),
                                                  wallNanos=1, proofExchange=dict(round=0, phase="queries"),
                                                  artifact=_reference(part_dir, log)))
        previous_part["proofRuns"].append(dict(key=key, entry=_ORIGINAL, final=None, assessment={}, rounds=[
            dict(round=1, issued=None, queries=_reference(part_dir, query), responses=_reference(part_dir, response),
                 certificates=None, recheck=None)]))
        previous_part["rows"].append(dict(key=rows[position], rust=dict(status="accepted"), comparison="matched",
                                          witnesses=[(relative / "scope.json").as_posix()]))
    _write(part_dir / "surface-report.json", dict(reused=[]))
    previous_part["artifacts"] = [_reference(part_dir, path) for path in sorted(part_dir.rglob("*")) if path.is_file()]
    _write(part_dir / "part.json", previous_part)
    actual = {row["name"]: row["sha256"] for row in previous_part["toolArtifacts"]}
    environment = dict(previous_part["environment"])

    def drivers(plan, changed):
        return "driver-" + ("old" if plan["head"] == "4" * 40 else "same")

    definition = dict(value="definition-same")
    stubs = {"_worktree_source": lambda plan: plan["head"], "_plan_driver": drivers,
             "_driver_digest": lambda text: "driver-same", "_scope": lambda documents: (lambda builtins, stdlib: []),
             "_repository_fingerprint": lambda plan, changed: "repository",
             "_plan_definition": lambda plan, changed: definition["value"],
             "_reuse_definition_digest": lambda text: definition["value"]}

    def plan_reuse(label, plan_change=None, definitions=None, part=None, previous_file=previous_path):
        current_path, current = save_plan(f"plan-{label}.json", "5" * 40, write_bundle(definitions or {}), plan_change)
        output = root / f"reuse-{label}"
        checked = stubs if part is None else dict(stubs, _part=part)
        with patch.dict(globals(), checked):
            _reuse_plan_cli(current_path, bundle, previous_file, results, output, None)
        write_bundle({})
        document = _read(output / "reuse.json")
        return output, current_path, current, document

    def reasons(document):
        return [row["reason"] for row in document["rerun"]["inputs"]]

    valid = dict(_part=lambda *args, **kwargs: None)
    with patch.dict(globals(), {"processor_root": lambda: root}):
        reuse_dir, plan_path, plan, document = plan_reuse("same", part=valid["_part"])
        _require([row["key"] for row in document["inputs"]] == keys and not document["rerun"]["inputs"],
                 "equal keys were not reused")
        changed_definition = dict(name="changed", annotations={}, scope=dict(outOfScope=dict(elements=["fixture"])))
        _, _, _, changed = plan_reuse("one-input", definitions={"b.bnt": [changed_definition]}, part=valid["_part"])
        _require([row["key"] for row in changed["inputs"]] == keys[:1]
                 and reasons(changed) == ["key differs: exchange"], "one changed input was reused")
        _, _, _, other = plan_reuse("config", lambda p: p["config"]["proofSteps"].update(value=8), part=valid["_part"])
        _require(not other["inputs"] and reasons(other) == ["key differs: config"] * 2,
                 "a changed plan configuration was reused")
        # メモリの上限を持たない前回の計画（上限を入れる前の版）からは写さない。
        unlimited = _read(previous_path)
        del unlimited["config"]["memoryLimits"]
        unlimited_path = root / "previous-without-memory-limits.json"
        _write(unlimited_path, unlimited)
        try:
            plan_reuse("unlimited-previous", part=valid["_part"], previous_file=unlimited_path)
        except ValueError as error:
            _require("the previous plan has no memory limits" in str(error), f"wrong refusal: {error}")
        else:
            raise AssertionError("a previous plan without memory limits was used for reuse")
        _, _, _, other = plan_reuse(
            "rows", lambda p: p["units"][0]["rowKeys"].append(dict(keys[1], kind="definition", name="fn:0")),
            part=valid["_part"])
        _require([row["key"] for row in other["inputs"]] == keys[:1] and reasons(other) == ["key differs: rowKeys"],
                 "a changed row set was reused")
        _, _, _, other = plan_reuse(
            "expected", lambda p: p["units"][0]["expected"][0]["approval"].update(reviewer="another reviewer"),
            part=valid["_part"])
        _require([row["key"] for row in other["inputs"]] == keys[:1] and reasons(other) == ["key differs: expected"],
                 "a changed expectation was reused")
        _, _, _, other = plan_reuse("position", lambda p: p["units"][0].update(keys=list(reversed(keys))),
                                    part=valid["_part"])
        _require(not other["inputs"] and reasons(other) == ["input position differs"] * 2,
                 "an input at another position was reused")
        stale = root / "previous-plan-old-driver.json"
        _write(stale, dict(previous, head="4" * 40))
        shutil.copyfile(part_dir / "part.json", root / "part.json.saved")
        stale_part = dict(previous_part, planSha256=digest(stale), environment=dict(environment, head="4" * 40))
        _write(part_dir / "part.json", stale_part)
        _, _, _, other = plan_reuse("driver", part=valid["_part"], previous_file=stale)
        _require(not other["inputs"] and all("driver" in reason for reason in reasons(other)),
                 "a changed surface driver was reused")
        shutil.copyfile(root / "part.json.saved", part_dir / "part.json")

        def failed(*args, **kwargs):
            raise ValueError("fixture failure")

        _, _, _, other = plan_reuse("failed-part", part=failed)
        _require(not other["inputs"] and all("previous part failed" in reason for reason in reasons(other)),
                 "a failed previous part was reused")
        scope = part_dir / "input-0000/scope.json"
        saved_scope = scope.read_bytes()
        _write(scope, dict(_read(scope), original=dict(result=None, reason="timeout")))
        _, _, _, other = plan_reuse("failed-input", part=valid["_part"])
        _require([row["key"] for row in other["inputs"]] == keys[1:]
                 and reasons(other) == ["previous input did not complete its comparison"],
                 "a failed previous input was reused")
        scope.write_bytes(saved_scope)
        # 前回に写した入力は、写す判断の定義と版が今と同じときだけ続けて写す。自分で走らせた入力は定義に依らない。
        report_path = part_dir / "surface-report.json"
        saved_report = report_path.read_bytes()
        for label, value, taken in (("chained-other", "definition-old", keys[1:]), ("chained-same", "definition-same", keys)):
            _write(report_path, dict(reused=[dict(position=0)], reuseDefinitionSha256=value, reuseVersion=_REUSE_VERSION))
            _, _, _, other = plan_reuse(label, part=valid["_part"])
            _require([row["key"] for row in other["inputs"]] == taken
                     and reasons(other) == (["previous input was reused under another reuse definition"]
                                            if taken != keys else []), f"{label}: chained reuse differs")
        report_path.write_bytes(saved_report)
        definition["value"] = "definition-new"
        _, _, _, other = plan_reuse("own-input", part=valid["_part"])
        _require([row["key"] for row in other["inputs"]] == keys, "own inputs were refused after a definition change")
        definition["value"] = "definition-same"
        nested = results / "nested" / unit["id"]
        nested.mkdir(parents=True)
        shutil.copyfile(part_dir / "part.json", nested / "part.json")
        try:
            plan_reuse("nested", part=valid["_part"])
        except ValueError as error:
            _require("previous parts must be at" in str(error), str(error))
        else:
            raise AssertionError("a misplaced previous part was accepted")
        shutil.rmtree(results / "nested")
        timed = deepcopy(previous_part)
        timed["commandExits"][0]["exit"] = dict(code=None, signal=None, timedOut=True)
        _write(part_dir / "part.json", timed)
        _, _, _, other = plan_reuse("timed-input", part=valid["_part"])
        _require([row["key"] for row in other["inputs"]] == keys[1:]
                 and reasons(other) == ["previous input ended by a timeout"], "a timed-out input was reused")
        shutil.copyfile(root / "part.json.saved", part_dir / "part.json")

        # 承認された打切りで終わった段（budget-whole-inner）も写さない。
        budget_key = dict(group="golden", input="budget-whole-inner")
        budget = dict(id="budget-whole-inner-0000", stage="budget-whole-inner", first=0, last=1, dependsOn=[],
                      keys=[budget_key], rowKeys=[dict(budget_key, kind="program", name=None)], expected=[])

        def with_budget(plan):
            plan["units"].append(deepcopy(budget))

        budget_previous = root / "previous-plan-budget.json"
        _write(budget_previous, dict(previous, units=[*previous["units"], budget]))
        budget_dir = results / budget["id"]
        budget_dir.mkdir()
        for timed_out, reason in ((True, None), (False, "budgetWholeInnerTimeout")):
            exit_ = dict(code=None, signal=None, timedOut=timed_out) if timed_out else dict(code=0, signal=None,
                                                                                        timedOut=False)
            _write(budget_dir / "part.json", dict(
                {field: budget[field] for field in _UNIT_FIELDS}, planSha256=digest(budget_previous),
                environment=environment, toolArtifacts=[], commandExits=[dict(key=budget_key, exit=exit_)],
                rows=[dict(key=budget["rowKeys"][0], reason=reason)]))
            _, _, _, other = plan_reuse(f"budget-{timed_out}", with_budget, part=valid["_part"],
                                        previous_file=budget_previous)
            _require(not other["units"] and other["rerun"]["units"] == [
                dict(unit=budget["id"], reason="previous part ended by a timeout")], "a timed-out stage was reused")
        shutil.rmtree(budget_dir)
        print("reuse keys: equal reused; exchange, config, rows, expectation, position, driver, failed part, "
              "failed input, timeouts and chains under another definition rerun; own inputs and placement checked")

        # 写す側: 鍵・道具・資料・応答の出し直しが一致したときだけ写す。
        reuse = _load_reuse(reuse_dir, plan_path, results)

        def cited_copy(label, change):
            """引用元の部分を変えた再利用の一覧の写し。一覧と記録の SHA-256 も合わせて変える。"""
            context = deepcopy(reuse)
            context["root"] = root / f"reuse-{label}"
            shutil.copytree(reuse_dir, context["root"])
            cited = context["root"] / "previous" / unit["id"] / "part.json"
            changed = deepcopy(previous_part)
            change(context["root"] / "previous" / unit["id"], changed)
            _write(cited, changed)
            context["inputs"][(unit["id"], 0)]["source"]["partSha256"] = digest(cited)
            return context

        def timed_out(directory, part):
            part["commandExits"][0]["exit"] = dict(code=None, signal=None, timedOut=True)

        def adopt(label, tools=None, env=None, position=0, selected=None, context=None):
            directory = root / f"run-{label}"
            directory.mkdir()
            adopted, fallbacks = [], []
            adopter = _surface_adopter(directory, unit, context or reuse, tools or actual, solver, 5,
                                       adopted, fallbacks)
            pair = _input_key(keys[position])
            with patch.dict(os.environ, env or {}):
                taken = adopter(position, keys[position], directory / f"input-{position:04d}",
                                selected or _selected_exchange(documents, indexes, pair))
            return directory, taken, adopted, fallbacks

        directory, taken, adopted, _ = adopt("valid")
        _require(taken is not None and len(adopted) == 1 and adopted[0]["reanswers"][0]["response"]["sha256"]
                 == previous_part["proofRuns"][0]["rounds"][0]["responses"]["sha256"], "valid input was not adopted")
        outcome, commands, runs = taken
        for label, tools_, env, reason in (
            ("tool", dict(actual, surfaceCheck="f" * 64), None, "Lean executable differs"),
            ("solver", None, {"REUSE_TEST_SOLVER": "changed"}, "re-answered proof response differs"),
        ):
            other, taken_, _, fallbacks = adopt(label, tools_, env)
            _require(taken_ is None and reason in fallbacks[0]["reason"] and not (other / "input-0000").exists(),
                     f"{label}: input was adopted")
        log = part_dir / "input-0000/command-0000.log"
        log.write_text("changed\n", encoding="utf-8")
        _, taken_, _, fallbacks = adopt("source")
        _require(taken_ is None and "cited input is unusable" in fallbacks[0]["reason"], "changed source was adopted")
        log.write_text("fixture\n", encoding="utf-8")
        extra = part_dir / "input-0000/extra.json"
        extra.write_text("{}\n", encoding="utf-8")
        _, taken_, _, fallbacks = adopt("unrecorded")
        _require(taken_ is None and "unrecorded files" in fallbacks[0]["reason"], "unrecorded source file was adopted")
        extra.unlink()
        changed_exchange = deepcopy(_selected_exchange(documents, indexes, _input_key(keys[0])))
        changed_exchange[0]["annotations"]["fixture"] = [1, 1]
        _, taken_, _, fallbacks = adopt("exchange", selected=changed_exchange)
        _require(taken_ is None and fallbacks[0]["reason"] == "exchange input differs", "changed exchange was adopted")
        _, taken_, _, fallbacks = adopt("timed", context=cited_copy("timed-adopt", timed_out))
        _require(taken_ is None and "cited input ended by a timeout" in fallbacks[0]["reason"],
                 "a timed-out cited input was adopted")
        print("reuse adoption: valid input copied; Lean executable, re-answer, source, unrecorded file and "
              "exchange changes rerun")

        # 照合する側: 写した入力・引用元・鍵・応答の改ざんを断る。
        def written(directory):
            return dict(artifacts=[_reference(directory, path) for path in sorted(directory.rglob("*"))
                                   if path.is_file()],
                        commandExits=commands, proofRuns=runs, rows=previous_part["rows"][:1],
                        toolArtifacts=previous_part["toolArtifacts"], environment=environment)

        surface = dict(reuseSha256=reuse["sha"], reused=adopted, reuseFallbacks=[], reuseVersion=_REUSE_VERSION,
                       reuseDefinitionSha256="definition-same")
        path = directory / "part.json"
        with patch.dict(globals(), stubs):
            _require(_check_reused_inputs(path, unit, written(directory), surface, reuse, plan)
                     == [dict(unit=unit["id"], key=keys[0])], "valid reused input was refused")
            refused = 0

            def reject(label, reason, action):
                nonlocal refused
                try:
                    action()
                except ValueError as error:
                    _require(reason in str(error), f"{label}: wrong rejection: {error}")
                else:
                    raise AssertionError(f"{label}: accepted a tampered reuse")
                refused += 1

            copied = directory / "input-0000/scope.json"
            copied.write_text("{}\n", encoding="utf-8")
            reject("copied file", "reused input files differ from the cited part",
                   lambda: _check_reused_inputs(path, unit, written(directory), surface, reuse, plan))
            shutil.copyfile(part_dir / "input-0000/scope.json", copied)
            cited = reuse_dir / "previous" / unit["id"] / "part.json"
            original = cited.read_bytes()
            _write(cited, dict(previous_part, wallNanos=2))
            reject("cited part", "cited previous part differs from the reuse manifest",
                   lambda: _check_reused_inputs(path, unit, written(directory), surface, reuse, plan))
            cited.write_bytes(original)
            changed_record = deepcopy(surface)
            changed_record["reused"][0]["components"]["config"] = "0" * 64
            reject("record", "reuse record differs from the manifest",
                   lambda: _check_reused_inputs(path, unit, written(directory), changed_record, reuse, plan))
            tampered = deepcopy(reuse)
            tampered["inputs"][(unit["id"], 0)]["components"]["config"] = "0" * 64
            reject("manifest key", "reuse key differs: config",
                   lambda: _check_reused_inputs(path, unit, written(directory), changed_record, tampered, plan))
            response = directory / adopted[0]["reanswers"][0]["response"]["path"]
            response.write_text("{}\n", encoding="utf-8")
            changed_answer = deepcopy(surface)
            changed_answer["reused"][0]["reanswers"][0]["response"] = _reference(directory, response)
            reject("re-answer", "re-answered response differs",
                   lambda: _check_reused_inputs(path, unit, written(directory), changed_answer, reuse, plan))
            reject("missing manifest", "reuse manifest differs",
                   lambda: _check_reused_inputs(path, unit, written(directory), surface, None, plan))
            reject("another definition", "run under another reuse definition",
                   lambda: _check_reused_inputs(path, unit, written(directory),
                                                dict(surface, reuseDefinitionSha256="definition-old"), reuse, plan))

            def relabel(context):
                record = deepcopy(surface)
                record["reused"][0]["source"] = context["inputs"][(unit["id"], 0)]["source"]
                return record

            timed_context = cited_copy("timed-verify", timed_out)
            reject("timed-out cited input", "reused input ended by a timeout",
                   lambda: _check_reused_inputs(path, unit, written(directory), relabel(timed_context), timed_context,
                                                plan))

            def chained(directory_, part):
                report_ = directory_ / "surface-report.json"
                _write(report_, dict(reused=[dict(position=0)], reuseDefinitionSha256="definition-old",
                                     reuseVersion=_REUSE_VERSION))
                part["artifacts"] = [_reference(directory_, report_) if row["path"] == "surface-report.json" else row
                                     for row in part["artifacts"]]

            chain_context = cited_copy("chain-verify", chained)
            reject("chained cited input", "previous input was reused under another reuse definition",
                   lambda: _check_reused_inputs(path, unit, written(directory), relabel(chain_context), chain_context,
                                                plan))
            failed_part = dict(previous_part, exit=dict(code=1, signal=None, timedOut=False))
            _write(cited, failed_part)
            relabeled = deepcopy(reuse)
            relabeled["inputs"][(unit["id"], 0)]["source"]["partSha256"] = digest(cited)
            relabeled_record = deepcopy(surface)
            relabeled_record["reused"][0]["source"]["partSha256"] = digest(cited)
            reject("failed cited part", "not a passed part of the previous plan",
                   lambda: _check_reused_inputs(path, unit, written(directory), relabeled_record, relabeled, plan))
            cited.write_bytes(original)
        print(f"reuse verification: {refused} tampered citations refused")

    # 再利用した結果と全部やり直した結果の比較。時間と記録の違いは比べない。
    sides = []
    for label in ("left", "right"):
        merged = root / f"compare-{label}"
        part = merged / "p-0000"
        part.mkdir(parents=True)
        (part / "report.json").write_text('{"ok":true}\n', encoding="utf-8")
        (part / "command-0000.log").write_text(f"{label} took 1 second\n", encoding="utf-8")
        _write(part / "timed.json", dict(ok=True, checkNanos=len(label)))
        # 回ごとに変わる記録: 秒の欄・補助の最大常駐量・置き場の絶対パス・標準出力の中の時間・時間を含む
        # 資料の参照の SHA-256。判定は同じなので、時間だけの違いとして数える。
        root_dir = f"/runs/{label}/target/fconn-{label}/results"
        stdout = json.dumps(dict(result=dict(ok=True), checkNanos=[len(label)])) + "\n"
        _write(part / "recorded.json", dict(
            outerSeconds=len(label) / 10, elapsed_seconds=len(label), maxRssBytesAuxiliary=len(label),
            outcomes=[dict(ok=True, seconds=dict(surfaceCheck=len(label) / 10))],
            argv=["surfaceCheck", f"{root_dir}/p-0000/input/corpus.json"], stdout=stdout,
            calls=[dict(stdout="\n".join([stdout.strip(), json.dumps(dict(ok=True, preparationNanos=len(label)))]))],
            artifacts=[dict(root="desugar", **_reference(part, part / "command-0000.log"))],
            directories=dict(desugar=f"{root_dir}/p-0000/data/desugar",
                             interval=f"target/fconn-{label}/results/p-0000/data/interval"), timeoutSeconds=60))
        # 照会と証明書の資料と、それを大きさと SHA-256 で指す証明の記録。照会と証明書は左右で同じである。
        _write(part / "queries.json", dict(queries=[dict(eq=[dict(string=dict(value="/alpha/case-0000/data"))] * 2)]))
        _write(part / "certificates.json", dict(certificates=[dict(substitute=dict(
            term=dict(string=dict(value="/alpha/case-0000/data"))))]))
        _write(part / "proof-report.json", dict(proofRuns=[dict(rounds=[
            dict(queries=_reference(part, part / "queries.json"),
                 certificates=_reference(part, part / "certificates.json"))])],
            commandExits=[dict(argv=["surfaceCheck", f"{root_dir}/p-0000/queries.json"], checkNanos=len(label),
                               artifact=_reference(part, part / "command-0000.log")),
                          dict(argv=["surfaceCheck", f"/previous/{label}/results/p-0000/input-0000/corpus.json"])],
            inputs=[dict(path="corpus.json", bytes=1, sha256="0" * 64)],
            # 比べない資料の名前を持つが、部分の資料にない参照先。
            outside=[dict(path="../../outside.log", bytes=1, sha256="0" * 64),
                     dict(path="reuse/corpus.json", bytes=1, sha256="0" * 64)]))
        artifacts = [_reference(part, part / name)
                     for name in ("report.json", "command-0000.log", "timed.json", "recorded.json", "queries.json",
                                  "certificates.json", "proof-report.json")]
        _write(part / "part.json", dict(counts=dict(matched=1), rows=[dict(key=rows[0], comparison="matched")],
                                        artifacts=artifacts, command=["scripts/check-formal.sh", "run", "--output",
                                                                      f"{root_dir}/p-0000"],
                                        # 前の回から写した入力の子の起動は、前の回の置き場の記録を持つ。
                                        commandExits=[dict(argv=["surfaceCheck",
                                                                 f"/previous/{label}/results/p-0000/input-0000"])]))
        _write(merged / "results.json", dict(planSha256="p", head="h", counts=dict(matched=1),
                                             parts=[dict(id="p-0000", resultPath="p-0000/part.json")]))
        sides.append(merged)
    report = _compare_results(*sides)
    _require(not report["differences"] and not report["raw"] and report["rows"] == 1 and report["files"] == 6
             and report["timingOnly"] == 3 and report["excludedReferences"] == 2, "equal results differ")

    def replace_artifact(name, document):
        target = sides[1] / "p-0000" / name
        _write(target, document)
        part = _read(sides[1] / "p-0000/part.json")
        part["artifacts"] = [_reference(target.parent, target) if row["path"] == name else row
                             for row in part["artifacts"]]
        _write(sides[1] / "p-0000/part.json", part)

    def refresh_report():
        # 証明の記録の参照を、今の照会と証明書の大きさと SHA-256 に合わせる（参照は実際の値を持つ）。
        directory = sides[1] / "p-0000"
        report_ = _read(directory / "proof-report.json")
        report_["proofRuns"][0]["rounds"][0] = dict(queries=_reference(directory, directory / "queries.json"),
                                                    certificates=_reference(directory, directory / "certificates.json"))
        replace_artifact("proof-report.json", report_)

    # 言語の文字列は、置き場の形をしていても書き換えない。照会の Term.string の違い（"/alpha/…" と自身の等式、
    # "/beta/…" と "/alpha/…" の等式）と、同じ照会に対する substitute 証明書の文字列項の違いは、生の資料の差である。
    originals = {name: _read(sides[1] / "p-0000" / name) for name in ("queries.json", "certificates.json")}
    for name, document in (
            ("queries.json", dict(queries=[dict(eq=[dict(string=dict(value="/beta/case-0000/data")),
                                                    dict(string=dict(value="/alpha/case-0000/data"))])])),
            ("certificates.json", dict(certificates=[dict(substitute=dict(
                term=dict(string=dict(value="/beta/case-0000/data"))))]))):
        replace_artifact(name, document)
        refresh_report()
        report = _compare_results(*sides)
        _require([row["path"] for row in report["raw"]] == [name] and not report["differences"],
                 f"compare hid a changed string of {name}: {report['raw']}")
        replace_artifact(name, originals[name])
        refresh_report()
    # 置き場のパスの欄でも、実際の置き場でない接頭部は書き換えない。比べる資料にない参照先（入力の corpus）は、
    # 大きさと SHA-256 をそのまま比べる。
    proof = _read(sides[1] / "p-0000/proof-report.json")
    for changed in (dict(commandExits=[dict(proof["commandExits"][0], argv=[
                        "surfaceCheck", "/elsewhere/target/fconn-right/results/p-0000/queries.json"])]),
                    dict(inputs=[dict(path="corpus.json", bytes=1, sha256="1" * 64)]),
                    # 名前が .log で終わる・reuse/ で始まる参照でも、部分の資料にない参照先なら SHA-256 を比べる。
                    dict(outside=[dict(path="../../outside.log", bytes=1, sha256="1" * 64), proof["outside"][1]]),
                    dict(outside=[proof["outside"][0], dict(path="reuse/corpus.json", bytes=1, sha256="1" * 64)])):
        replace_artifact("proof-report.json", {**proof, **changed})
        report = _compare_results(*sides)
        _require([row["path"] for row in report["raw"]] == ["proof-report.json"],
                 f"compare hid a path or reference outside the result roots: {sorted(changed)}")
    replace_artifact("proof-report.json", proof)
    report = _compare_results(*sides)
    _require(not report["raw"] and not report["differences"], f"restored results differ: {report['raw']}")
    # 判定の条件（設定の timeoutSeconds）、別の部分の資料を読んだ引数、標準出力の中の判定の違いは除かない。
    recorded_path = sides[1] / "p-0000/recorded.json"
    recorded = _read(recorded_path)
    for change in (dict(timeoutSeconds=600),
                   dict(argv=["surfaceCheck", "/runs/right/target/fconn/results/q-0000/input/corpus.json"]),
                   dict(stdout=json.dumps(dict(result=dict(ok=False), checkNanos=[5])) + "\n"),
                   dict(calls=[dict(stdout=stdout + json.dumps(dict(ok=False)))])):
        _write(recorded_path, {**recorded, **change})
        part = _read(sides[1] / "p-0000/part.json")
        part["artifacts"][3] = _reference(recorded_path.parent, recorded_path)
        _write(sides[1] / "p-0000/part.json", part)
        report = _compare_results(*sides)
        _require([row["path"] for row in report["raw"]] == ["recorded.json"],
                 f"compare hid a verdict-bearing change: {sorted(change)}")
    _write(recorded_path, recorded)
    part = _read(sides[1] / "p-0000/part.json")
    part["artifacts"][3] = _reference(recorded_path.parent, recorded_path)
    _write(sides[1] / "p-0000/part.json", part)
    raw = sides[1] / "p-0000/report.json"
    raw.write_text('{"ok":false}\n', encoding="utf-8")
    part = _read(sides[1] / "p-0000/part.json")
    part["artifacts"][0] = _reference(raw.parent, raw)
    part["rows"][0]["comparison"] = "mismatched"
    _write(sides[1] / "p-0000/part.json", part)
    report = _compare_results(*sides)
    _require([row["kind"] for row in report["differences"]] == ["row"] and len(report["raw"]) == 1,
             "changed row or raw verdict was not reported")
    # 割り当てを変えた二つの結果では、片側の機械にしか無いビルドを差に数えず、両側の同じ機械のビルドは比べ、
    # ビルド以外の部分の欠けは差に数える。
    for side, machine in zip(sides, ("alpha", "beta")):
        merged = _read(side / "results.json")
        for name in (machine, "gamma"):
            build = side / "machines" / name / "lean-build-0000"
            build.mkdir(parents=True)
            _write(build / "part.json", dict(id="lean-build-0000", counts=dict(matched=0), rows=[], artifacts=[]))
            merged["parts"].append(dict(id="lean-build-0000", machine=name,
                                        resultPath=f"machines/{name}/lean-build-0000/part.json"))
        _write(side / "results.json", merged)
    before = report["parts"]
    report = _compare_results(*sides)
    _require(report["buildsOnly"] == dict(left=["alpha/lean-build-0000"], right=["beta/lean-build-0000"])
             and report["parts"] == before + 1 and [row["kind"] for row in report["differences"]] == ["row"],
             "builds on one side were counted or a build on both sides was not compared")
    merged = _read(sides[1] / "results.json")
    merged["parts"] = merged["parts"][1:]
    _write(sides[1] / "results.json", merged)
    _require([row["kind"] for row in _compare_results(*sides)["differences"]] == ["part"],
             "a missing part was not reported")
    print("compare results: equal results agree; changed row, raw verdict, strings, foreign roots and missing part "
          "reported; logs, timing and builds on one machine ignored")


def _test_reuse_units(root):
    """段の写し: 道具の SHA-256 か打切りが違えば写さず、機械の OS・CPU の違いでは写す。"""
    from copy import deepcopy

    root.mkdir()
    identifier = "refinement-axioms-0000"
    source = root / "previous" / identifier
    source.mkdir(parents=True)
    log = source / "command-0000.log"
    log.write_text("fixture\n", encoding="utf-8")
    environment = dict(platform="Fixture", architecture="fixture")
    python = digest(_tool_file("python3"))
    part = dict(environment=environment, artifacts=[_reference(source, log)], rows=[],
                commandExits=[dict(key=dict(group="stage", input="refinement-axioms"),
                                   exit=dict(code=0, signal=None, timedOut=False))])

    def adopt(label, change=None, tools=None, machine=None):
        changed = deepcopy(part)
        if change is not None:
            change(changed)
        _write(source / "part.json", changed)
        entry = dict(unit=identifier, source=dict(result=f"{identifier}/part.json",
                                                  partSha256=digest(source / "part.json"), worker="local"),
                     components=dict(tools=tools or {"python3": python}))
        reuse = dict(reused={identifier: entry}, sources=root / "previous", document=dict(planSha256="0" * 64),
                     sha="1" * 64)
        output = root / label
        output.mkdir()
        failure = _adopt_units([identifier], reuse, None, output, machine or environment)
        _require((failure is None) == (output / identifier).is_dir(), f"{label}: adoption and copy disagree")
        return failure

    _require(adopt("valid") is None, "a matching stage was not adopted")
    # 実行ファイルの SHA-256 が同じなら、前回と OS・CPU の違う機械でも写す。
    _require(adopt("machine", machine=dict(environment, platform="Other", architecture="other")) is None,
             "a stage with equal executables was refused on another machine")
    for label, kwargs, reason in (
        ("tool", dict(tools={"python3": "0" * 64}), "tool executables differ: python3"),
        ("timeout", dict(change=lambda p: p["commandExits"][0]["exit"].update(code=None, timedOut=True)),
         "cited part ended by a timeout"),
    ):
        failure = adopt(label, **kwargs)
        _require(failure is not None and reason in failure, f"{label}: stage was adopted: {failure}")
    print("reuse stages: matching stage copied on another OS and CPU; tool and timeout differences rerun")
    from unittest.mock import patch

    cited = root / "cited" / identifier
    cited.mkdir(parents=True)
    timed = deepcopy(part)
    timed["commandExits"][0]["exit"] = dict(code=None, signal=None, timedOut=True)
    _write(cited / "part.json", timed)
    context = dict(reused={identifier: dict(source=dict(partSha256=digest(cited / "part.json")))},
                   previousSha="0" * 64, units={identifier: {}}, previous={}, tools={})
    with patch.dict(globals(), {"_part": lambda *args, **kwargs: ({}, [], {})}):
        try:
            _cited_unit(cited / "part.json", dict(id=identifier), {}, None, {}, context, {})
        except ValueError as error:
            _require("cited part ended by a timeout" in str(error), str(error))
        else:
            raise AssertionError("a timed-out cited stage was accepted in merge")

    # 除いた関数は、表層の部分・証明の回・部分の実行から推移的に呼ばれない。例外は写す処理の入口だけである。
    import ast

    text = Path(__file__).read_text(encoding="utf-8")
    functions = {node.name: node for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)}
    entries = {"_surface_adopter", "_check_reused_inputs", "_reuse_definition_digest"}
    roots = ("_surface_part", "_proof_cycle", "_run_plan")

    def reached(excluded):
        seen, pending, hits = set(), list(roots), set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in excluded:
                hits.add(name)
                continue
            pending.extend(node.func.id for node in ast.walk(functions[name]) if isinstance(node, ast.Call)
                           and isinstance(node.func, ast.Name) and node.func.id in functions)
        return hits

    _require(reached(_REUSE_DRIVER_EXCLUDED) == entries, f"excluded functions on the run path: "
             f"{sorted(reached(_REUSE_DRIVER_EXCLUDED) - entries)}")
    for name in ("_run_plan", "_proof_cycle", "_execute", "_surface_rows"):
        _require(reached(_REUSE_DRIVER_EXCLUDED | {name}) != entries, f"{name}: excluding it was not detected")
    print("reuse structure: only the adoption and citation entries are excluded on the run path")

    # 起動の SHA-256 は、比較の起動を決める関数と定数の変更で変わり、除いた関数の変更では変わらない。
    text = Path(__file__).read_text(encoding="utf-8")
    base = _driver_digest(text)
    reuse_condition = 'and not _independent_batch(key, config))'
    for label, old, new, changes in (
        ("surface part", reuse_condition, "and False)", True),
        ("module constant", '_BATCH_WITHOUT_REUSE = ("golden", ', '_BATCH_WITHOUT_REUSE = ("other", ', True),
        ("decorator", "@dataclass(frozen=True)", "@dataclass(frozen=False)", True),
        ("comparison", '"""二つの合成結果を部分・行・生の資料ごとに比べる。', '"""二つの合成結果を比べる。', False),
        ("self-test", '"""段の写し: 道具の SHA-256 か打切りが違えば写さず、機械の OS・CPU の違いでは写す。"""',
         '"""段の写しの試験。"""', False),
    ):
        # 先に現れる本番の箇所だけを変える。この表の写しは自己検査の関数の中にある。
        _require(old in text, f"{label}: driver fixture text is missing")
        _require((_driver_digest(text.replace(old, new, 1)) != base) == changes,
                 f"{label}: driver SHA-256 {'did not change' if changes else 'changed'}")
    definition = _reuse_definition_digest(text)
    for label, old, new, changes in (
        ("reuse decision", "def _chained_reason(report, position, definition):",
         "def _chained_reason(report, position, definition, extra=None):", True),
        ("surface part", reuse_condition, "and False)", False),
    ):
        _require((_reuse_definition_digest(text.replace(old, new, 1)) != definition) == changes,
                 f"{label}: reuse definition SHA-256 {'did not change' if changes else 'changed'}")
    print("reuse driver: surface part, module constants and decorators included; comparison and self-tests "
          "excluded; the reuse definition covers the excluded side")


def _test_program_scope(root):
    """全プログラムの三段の文書: 表層の部分と同じ判定で P1 の対象外を除き、一覧と文書の改ざんを断る。"""
    from copy import deepcopy
    import runpy

    root.mkdir()
    api = runpy.run_path(str(formal_root() / "tests/p1_scope.py"))
    catalog = api["read"](api["CATALOG"])
    identity = dict(revision=catalog["revision"], profile=catalog["profile"], digest=digest(api["CATALOG"]))
    outside = sorted(api["outside_names"](catalog))
    name = "Task.all" if "Task.all" in outside else outside[0]
    keys = [("golden", "inside.bnt"), ("golden", "outside.bnt")]
    definition = dict(name="main", annotations={"tailMatch": [1, 0], "resultMatch": [2, 2]},
                      scope=dict(inScope=dict(surface=dict(header=dict(proofSteps=None),
                                                         implementation=None, method=None,
                                                         effectiveProofSteps=7))))
    documents = {
        "corpus": dict(version=29, standardTable=identity,
                       annotations={"tailMatch": [2, 0], "resultMatch": [4, 4]},
                       inputs=[dict(group=g, name=n, excluded=[], definitions=[definition], impls=[], constants=[], patternConstants=[])
                               for g, n in keys]),
        "builtins": dict(version=10, standardTable=identity, inputs=[
            dict(group=g, name=n, primitives=[dict(name=name, kind="primitive")] if n == "outside.bnt" else [])
            for g, n in keys]),
        "stdlib": dict(version=10, standardTable=identity,
                       inputs=[dict(group=g, name=n, functions=[], standardRefs=[], impls=[]) for g, n in keys]),
        "coverage": dict(version=9, inputs=[dict(group=g, name=n, matches=[], bindings=[]) for g, n in keys]),
    }
    desugar = root / "data/desugar"
    desugar.mkdir(parents=True)
    for role, document in documents.items():
        _write(desugar / f"named-programs-{role}.json", document)
    config = dict(exchangeVersions=dict(_DOCUMENT_VERSIONS))
    _program_scope(desugar, config)
    rows = _read(desugar / "p1-scope/outside-inputs.json")["inputs"]
    scope = _scope([documents[role] for role in ("corpus", "builtins", "stdlib")])
    surface = [key for key, b, s in zip(keys, documents["builtins"]["inputs"], documents["stdlib"]["inputs"])
               if scope(b, s)]
    _require([(row["group"], row["input"]) for row in rows] == surface == keys[1:] and rows[0]["names"] == [name],
             "P1-scoped inputs differ from the surface judgment")
    for role in _PROGRAM_ROLES:
        kept = _read(desugar / f"p1-scope/named-programs-{role}.json")
        _require([(row["group"], row["name"]) for row in kept["inputs"]] == keys[:1], f"P1-scoped {role} differs")
    scoped = _read(desugar / "p1-scope/named-programs-corpus.json")
    _require(scoped["annotations"] == {"tailMatch": [1, 0], "resultMatch": [2, 2]},
             "P1-scoped annotation totals differ")
    approval = dict(key=dict(group="golden", input="outside.bnt", kind="program", name=None),
                    comparison="notComparable", reason="outOfScope")
    plan = dict(config=config, units=[dict(stage="surface-all", expected=[approval])])
    _require(_check_program_scope(root, plan) == keys[1:], "approved P1 outside input was refused")
    refused = 0

    def reject(label, reason, action):
        nonlocal refused
        try:
            action()
        except (AssertionError, ValueError) as error:
            _require(reason in str(error), f"{label}: wrong rejection: {error}")
        else:
            raise AssertionError(f"{label}: accepted a changed P1 scope")
        refused += 1

    reject("unapproved", "approved outOfScope", lambda: _check_program_scope(root, dict(plan, units=[])))
    listing = desugar / "p1-scope/outside-inputs.json"
    saved = listing.read_bytes()
    _write(listing, dict(version=1, inputs=[dict(rows[0], names=["Other.name"])]))
    reject("changed list", "removed P1 input list differs", lambda: _check_program_scope(root, plan))
    listing.write_bytes(saved)
    corpus = desugar / "p1-scope/named-programs-corpus.json"
    _write(corpus, documents["corpus"])
    reject("unscoped corpus", "P1-scoped corpus document differs", lambda: _check_program_scope(root, plan))
    _write(corpus, scoped)

    # 固定入力表の集計は、除いた入力と定義を対象外として数える。
    reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
    programs = [dict(group=g, name=n, definitions=1, scopes={"inScope": 1}, **({"p1Outside": [name]}
                     if n == "outside.bnt" else {})) for g, n in keys]
    zero = dict(matched=0, mismatched=0, outside=0, excluded=0)
    report = dict(mismatches=[], golden=dict(programs=dict(zero, matched=1), definitions=dict(zero, matched=1)),
                  random=dict(programs=zero, definitions=zero))
    reader["check_program_desugar"](report, programs, {keys[1]: [name]})
    reject("unremoved input", "removed P1 inputs differ",
           lambda: reader["check_program_desugar"](report, programs, {}))
    counted = deepcopy(report)
    counted["golden"]["programs"]["matched"] = 2
    reject("removed input also compared", "desugar programs",
           lambda: reader["check_program_desugar"](counted, programs, {keys[1]: [name]}))
    print(f"P1 scope of the program stages: surface judgment shared; {refused} changes refused")


def _test_program_surface_counts():
    """全プログラムの表層の件数: 群と分類ごとの固定の集計と一致し、入れ替えや付け替えを断る。"""
    import contextlib
    import io
    import runpy

    reader = runpy.run_path(str(formal_root() / "exchange/desugar_export/check_named.py"))
    zero = dict.fromkeys(reader["SURFACE_CATEGORIES"], 0)
    fixed = dict(golden=dict(zero, matched=2), random=dict(zero, matched=1, outOfScope=1))
    rows = [dict(group="golden", category="matched"), dict(group="golden", category="matched"),
            dict(group="golden", category="matched", standardBody=True),
            dict(group="random", category="matched"), dict(group="random", category="unconverted")]
    batch = dict(outcomes=rows, counts=dict(zero, matched=3, outOfScope=1))
    with contextlib.redirect_stdout(io.StringIO()):
        reader["check_program_surface_counts"](batch, fixed)
    refused = 0
    for label, changed, reason in (
        ("moved between groups", dict(golden=dict(zero, matched=1), random=dict(zero, matched=2, outOfScope=1)),
         "program surface counts differ"),
        ("relabelled category", dict(golden=dict(zero, matched=2), random=dict(zero, matched=1, lazyRestriction=1)),
         "program surface counts differ"),
    ):
        try:
            reader["check_program_surface_counts"](batch, changed)
        except AssertionError as error:
            _require(reason in str(error), f"{label}: wrong rejection: {error}")
            refused += 1
        else:
            raise AssertionError(f"{label}: accepted changed program surface counts")
    try:
        reader["check_program_surface_counts"](dict(batch, counts=dict(zero, matched=4)), fixed)
    except AssertionError as error:
        _require("do not cover the aggregate counts" in str(error), f"aggregate: wrong rejection: {error}")
        refused += 1
    else:
        raise AssertionError("aggregate: accepted grouped counts that differ from the aggregate")
    print(f"program surface counts: fixed grouped counts compared; {refused} changes refused")


def _test_external_replay_gate():
    """名前付きの段の照合: 外部の証明書の再生を固定した入力だけが、再生の照合の要約の行を要求する。"""
    _require(_external_replay_expected("checked-index-replay") and not _external_replay_expected("named-types"),
             "external replay stems differ from the manifest")
    line = ("checked-index-replay: 6 Benitoite.Range.CheckedIndex queries (candidates of one obligation) proved by "
            "Rust, 1 certificate used at both entries (priority [0]); shifted premises rejected at both entries; "
            "rotated premises within range rejected at both entries\n")
    _require(_external_replay_logged("checked-index-replay", line), "external replay summary was refused")
    refused = 0
    for label, log in (("missing summary", ""), ("missing rotation", line.split("; rotated")[0]),
                       ("other stem", line.replace("checked-index-replay:", "named-types:"))):
        _require(not _external_replay_logged("checked-index-replay", log), f"{label}: accepted")
        refused += 1
    print(f"external replay gate: summary required for the fixed stems; {refused} logs refused")


def _test_publish_surface_reports(root):
    """named-final へ集めた表層の報告: 各部分の参照がすべて集めた置き場から開ける。"""
    root.mkdir()
    bundle = root / "bundle"
    bundle.mkdir()
    for role in ("corpus", "builtins", "stdlib"):
        _write(bundle / f"named-programs-{role}.json", dict(role=role))
    parts = []
    for first, name in enumerate(("surface-all-0000", "surface-all-0001")):
        part = root / "attempts" / name
        files = {}
        # 部分ごとに中身を変え、別の部分の同じ道を指す参照をハッシュで断る。
        for role, relative in (("initial", "program/report-0.json"), ("final", "program/report-1.json"),
                               ("queries", "program/queries-1/queries.json"),
                               ("responses", "program/queries-1/answers.json"),
                               ("certificates", "program/queries-1/certificates.json"),
                               ("batch", "batch/report.json"), ("log", "command-0000.log"),
                               ("production", "command-0001.log")):
            path = part / "input-0000" / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            _write(path, dict(part=name, role=role))
            files[role] = _reference(part, path)
        key = dict(group="golden", input=f"{name}.bnt")
        # 回 1 は照会を出した前回の報告（issued）を持つ。回 0 だけの実行は issued を持たない。
        run = dict(key=key, entry=_ORIGINAL, final=files["final"], assessment=None,
                   rounds=[dict(round=1, issued=files["initial"], queries=files["queries"],
                                responses=files["responses"], certificates=files["certificates"],
                                recheck=files["final"])])
        _require(set(_ROUND_REFS) == set(run["rounds"][0]) - {"round"}, "round fixture misses a reference field")
        children = [dict(key=key, argv=[], exit=dict(code=0, signal=None, timedOut=False), artifact=files["log"],
                         proofExchange=dict(round=1)),
                    dict(key=key, argv=[], exit=dict(code=0, signal=None, timedOut=False),
                         artifact=files["production"], proofExchange=None)]
        _write(part / "part.json", dict(first=first))
        _write(part / "surface-report.json", dict(
            inputs=[dict(key=key, batch=dict(report=files["batch"]))], proofRuns=[run],
            commandExits=children, counts=dict(matched=1)))
        parts.append(part)
    data = root / "data"
    (data / "desugar").mkdir(parents=True)
    _publish_surface_reports(data, bundle, reversed(parts))
    destination = data / "desugar/surface-check"
    published = _read(destination / "proof-report.json")

    def references(value):
        if isinstance(value, dict):
            if {"path", "bytes", "sha256"} <= value.keys():
                yield value
            for child in value.values():
                yield from references(child)
        elif isinstance(value, list):
            for child in value:
                yield from references(child)

    refs = list(references({field: published[field] for field in ("inputs", "proofRuns", "commandExits")}))
    for ref in refs:
        _artifact(destination, ref)
    # 部分ごとに、回の五つと最終報告・バッチ・証明の照会の子の八つ。本番の入口の子は集めない。
    _require(len(refs) == 2 * (len(_ROUND_REFS) + 3), f"unexpected published references: {len(refs)}")
    _require([run["key"]["input"] for run in published["proofRuns"]] == ["surface-all-0000.bnt", "surface-all-0001.bnt"]
             and published["counts"] == dict(matched=2), "published surface parts are out of order")
    issued = published["proofRuns"][1]["rounds"][0]["issued"]
    for wrong in (dict(issued, path=issued["path"].split("/", 1)[1]),
                  dict(issued, path=issued["path"].replace("surface-all-0001", "surface-all-0000"))):
        try:
            _artifact(destination, wrong)
        except (AssertionError, ValueError):
            continue
        raise AssertionError(f"misplaced issued reference was accepted: {wrong['path']}")
    print(f"published surface reports: {len(refs)} references open under the named-final directory")


def _main():
    import tempfile

    if sys.argv[1:3] == ["_interval", "--"]:
        try:
            _run_interval(sys.argv[3:])
        except ValueError as error:
            print(f"formal plan: {error}", file=sys.stderr)
            return 1
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    commands = parser.add_subparsers(dest="command")
    for name in ("prepare", "merge", "verify"):
        command = commands.add_parser(name)
        command.add_argument("--plan", required=True, type=Path)
        command.add_argument("--output", required=True, type=Path)
        if name == "merge":
            command.add_argument("--input", required=True, type=Path)
            command.add_argument("--results", required=True, type=Path)
            command.add_argument("--reuse", type=Path)
        if name in ("merge", "verify"):
            command.add_argument("--final", action="store_true")
    run = commands.add_parser("run")
    for name in ("plan", "input", "output"):
        run.add_argument(f"--{name}", required=True, type=Path)
    run.add_argument("--part", required=True)
    run.add_argument("--machine")
    run.add_argument("--reuse", type=Path)
    run.add_argument("--reuse-sources", type=Path)
    for name in ("pack-worker", "run-worker"):
        worker = commands.add_parser(name)
        for field in ("plan", "input", "output"):
            worker.add_argument(f"--{field}", required=True, type=Path)
        worker.add_argument("--reuse", type=Path)
        worker.add_argument("--part", action="append")
        if name == "run-worker":
            worker.add_argument("--machine", required=True)
            worker.add_argument("--jobs", required=True, type=int)
            worker.add_argument("--reuse-sources", type=Path)
        else:
            worker.add_argument("--stage", action="append")
            worker.add_argument("--previous-results", type=Path)
    collect = commands.add_parser("collect")
    collect.add_argument("--plan", required=True, type=Path)
    collect.add_argument("--output", required=True, type=Path)
    collect.add_argument("--source", action="append", type=Path)
    collect.add_argument("--attempt", action="append")
    collect.add_argument("--cause", action="append")
    collect.add_argument("--fix", action="append")
    reuse = commands.add_parser("reuse-plan")
    for name in ("plan", "input", "previous-plan", "previous-results", "output"):
        reuse.add_argument(f"--{name}", required=True, type=Path)
    reuse.add_argument("--previous-source-diff", type=Path)
    compare = commands.add_parser("compare-results")
    for name in ("left", "right"):
        compare.add_argument(f"--{name}", required=True, type=Path)
    compare.add_argument("--output", type=Path)
    compare.add_argument("--strict-raw", action="store_true")
    named = commands.add_parser("_named")
    for name in ("desugar", "coverage", "batch2"):
        named.add_argument(name, type=Path)
    named_input = commands.add_parser("_named-input")
    named_input.add_argument("directory", type=Path)
    named_input.add_argument("stem", choices=_NAMED_INPUTS)
    interval = commands.add_parser("_interval-files")
    interval.add_argument("action", choices=("collect", "manifest"))
    interval.add_argument("data", type=Path)
    width = commands.add_parser("_width")
    width.add_argument("output", type=Path)
    surface = commands.add_parser("_surface")
    surface.add_argument("source", type=Path)
    surface.add_argument("output", type=Path)
    surface.add_argument("stem")
    draft = commands.add_parser("draft-surface-expectations")
    draft.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    # 入力は現在の作業ディレクトリを基点に絶対パスにする。check-formal.sh では形式化の根が基点になる。
    # --output は処理系を基点とする入口があるので、その入口に相対指定を渡す。リンクは resolve で消さない。
    for name, value in vars(args).items():
        if isinstance(value, Path) and name != "output":
            setattr(args, name, value.absolute())
        elif isinstance(value, list) and value and all(isinstance(item, Path) for item in value):
            setattr(args, name, [item.absolute() for item in value])
    try:
        if len(sys.argv) == 1:
            return _single()
        if args.self_test and args.command is None:
            with tempfile.TemporaryDirectory(prefix="benitoite-formal-plan-") as temporary:
                root = Path(temporary).resolve()
                _test_stage_catalog()
                _test_stage_scripts()
                _test_lake_wrapper()
                _test_cargo_build_isolation(root / "cargo")
                _test_distributed_plan()
                _test_merge(root / "merge")
                _test_generated_limit_exchange(root / "corpus-limits")
                _test_proof_driver(root / "proof")
                _test_comparison_stops(root / "comparison-stops")
                _test_scope_memory_peak(root / "scope")
                _test_child_exit(root / "child-exit")
                _test_rss_watch_failure(root / "rss-unreadable")
                _test_memory_limits(root / "memory")
                _test_surface_verdicts(root / "surface")
                _test_budget_timeout(root / "budget")
                _test_scope_runs_match()
                _test_production_limit(root / "production")
                _test_reuse(root / "reuse")
                _test_reuse_units(root / "reuse-units")
                _test_program_scope(root / "program-scope")
                _test_program_surface_counts()
                _test_external_replay_gate()
                _test_publish_surface_reports(root / "publish-surface")
            return 0
        repos = resolve_roots() if args.command in {
            "run", "pack-worker", "run-worker", "collect", "reuse-plan", "prepare",
            "draft-surface-expectations", "merge", "verify"
        } else None
        if args.command == "run":
            reuse = None if args.reuse is None else _load_reuse(args.reuse, args.plan, args.reuse_sources)
            return _run_plan(args.plan, args.input, args.part, args.output, machine=args.machine, reuse=reuse, repos=repos)
        if args.command == "pack-worker":
            _pack_worker(args.plan, args.input, args.output, args.part, args.stage, args.reuse, args.previous_results, repos=repos)
            return 0
        if args.command == "run-worker":
            return _run_worker(args.plan, args.input, args.machine, args.jobs, args.output, args.part, args.reuse,
                               args.reuse_sources, repos=repos)
        if args.command == "collect":
            _collect(args.plan, args.output, args.source, args.attempt, args.cause, args.fix, repos)
            return 0
        if args.command == "reuse-plan":
            _reuse_plan_cli(args.plan, args.input, args.previous_plan, args.previous_results.resolve(),
                            args.output, args.previous_source_diff)
            return 0
        if args.command == "compare-results":
            report = _compare_results(args.left, args.right)
            if args.output is not None:
                _write(args.output, report)
            return _compare_summary(report, args.strict_raw)
        if args.command == "prepare":
            _prepare_cli(args.plan, args.output, repos)
            return 0
        if args.command == "draft-surface-expectations":
            output = _fresh_output(args.output, repos)
            draft = _draft_surface_expectations(repos)
            _write(output / "expected-diff.draft.json", draft)
            print(f"drafted {len(draft['drafts'])} surface expectations; "
                  f"{len(draft['unexplained'])} need independent diagnostics")
            return 0
        if args.command == "merge":
            _merge_cli(args.plan, args.input, args.results, args.output, args.reuse, args.final, repos=repos)
            return 0
        if args.command == "verify":
            _verify_cli(args.plan, args.output, args.final, repos=repos)
            print("verified formal comparison results")
            return 0
        if args.command == "_named":
            _named_stage(args.desugar, args.coverage, args.batch2)
            return 0
        if args.command == "_named-input":
            _named_input_stage(args.directory, args.stem)
            return 0
        if args.command == "_interval-files":
            _interval_files(args.action, args.data)
            return 0
        if args.command == "_width":
            return _width_stage(args.output)
        if args.command == "_surface":
            return _surface_exports(args.source, args.output, args.stem)
        parser.error("an action is required")
    except _ComparisonFailure as error:
        print(f"formal plan: {error}", file=sys.stderr)
        return 1
    except (AssertionError, CalledProcessError, KeyError, OSError, TypeError, ValueError) as error:
        print(f"formal plan: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    if sys.argv[1:2] == ["_scope-child"]:
        sys.exit(_scope_child(sys.argv[2], Path(sys.argv[3]), sys.argv[4:]))
    sys.exit(_main())
