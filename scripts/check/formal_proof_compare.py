#!/usr/bin/env python3
"""二つの全比較の合成の置き場の、表層の部分の証明の交換を突き合わせる（設計書 07-03「Recording and citing results」）。

使い方:
  python3 -B scripts/check/formal_proof_compare.py --left <前の合成> --right <今の合成> [--output <報告>]
  python3 -B scripts/check/formal_proof_compare.py --self-test

左を前の全比較（受け入れの基準）、右を今の全比較とする。合成の置き場は merge の出力先（results.json と
部分の part.json を持つ）である。表層の部分（surface-all）だけを読み、部分の ID ではなく入力・入口・照会の
鍵で突き合わせるので、計画の版（担当の割り当ての版 1 と複数機の版 2）や部分の分け方の違いは結果に現れない。
ビルドの部分・計画・HEAD・生の資料の違いは見ない（それらは compare-results が比べる）。

合格の条件（どれかが破れたら終了 1）:
  provedLost      左で証明した照会の行が、右で証明以外になった数が 0。右に無い行は、右のその入口の交換が
                  完了していれば数えない（右で先の回の照会が要らなくなった場合）。
  proofUsage      両側にある入口ごとに、used＋undetermined と unused が等しい。used と undetermined の分け方の
                  違いは既知の差とする。左にしか無い入口は不合格とする。
  rejected        右の拒否した証明書が 0。
  preparation     右の準備の失敗の行のうち、未変換の入口の打ち切りを理由とし、その入力の未変換の入口に
                  証明書を伴う上限超えの応答が無いもの（証明書を伴わない打ち切りだけを理由とするもの）が 0。
  stops           右の受理で終わった交換の打ち切りの行は、受理した候補と異なる候補のものか、任意の
                  義務のものに限る。
  rows            左で一致した行と、左で Lean が受理した行が、右でも同じである。右に P1 の違反の行が無い。
数えて示すだけの項目: 証明の増えた数、入口ごとの used・unused・undetermined の移り、拒否した証明書・
aboveProductionLimit・comparisonLimitExceeded の数と入口ごとの変化、応答の操作の数と使った手数の合計、
受理した候補とは別の候補のため許容した打ち切りの行と、その入口の左の交換の状態、左の準備の失敗の行の右での結果。
終了 0 は全ての条件を満たした、1 は条件が破れた、2 は置き場が読めない・形が違うことを表す。
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formal_plan import (_OPTIONAL_PROOF_OBLIGATIONS, _ORIGINAL, _artifact, _canonical, _input_key,  # noqa: E402
                         _p1_violations, _query_context, _query_identity, _read, _reference, _require,
                         _valid_comparison_stop, _write, digest)

# 一覧の欄ごとに、標準出力へ出す行の数。全ての行は --output の報告に入る。
_SHOWN = 10


def _surface_parts(root):
    """合成の表層の部分の (置き場, part.json) の並び。results.json の parts の順に読む。"""
    results = _read(root / "results.json")
    parts = []
    for selection in results["parts"]:
        if not selection["id"].startswith("surface-all-"):
            continue
        path = root / selection["resultPath"]
        part = _read(path)
        _require(part["stage"] == "surface-all", f"{selection['id']}: not a surface part")
        parts.append((path.parent, part))
    _require(parts, f"{root}: no surface parts")
    return parts


def _exchange(report, entry):
    """入口の最終の報告から、その入口の交換を取り出す。未変換の入口は report の proofExchange である。"""
    if entry == _ORIGINAL:
        return report["proofExchange"]
    for outcome in report["outcomes"]:
        exchange = outcome.get("proofExchange")
        if exchange is not None and exchange["basis"]["entry"] == entry:
            return exchange
    raise ValueError(f"no proof exchange for {entry}")


def _context_key(query):
    """照会の鍵。前提と目標の文字列は大きいので、文脈は SHA-256 で持つ。"""
    return _query_identity(query), hashlib.sha256(_query_context(query).encode()).hexdigest()


class _Side:
    """一方の合成の表層の部分から集めた、行・入口・照会の応答の記録。"""

    def __init__(self, root):
        self.rows = {}
        self.runs = {}
        self.answers = {}
        self.totals = Counter()
        self.preparation = []
        self.stops = []
        self.bad_stops = []
        self.over = defaultdict(bool)
        for directory, part in _surface_parts(root):
            for row in part["rows"]:
                key = _canonical(row["key"])
                _require(key not in self.rows, f"duplicate row {key}")
                self.rows[key] = row
                if row["lean"]["status"] == "preparationFailed":
                    self.preparation.append(row)
            reports = {}
            for run in part["proofRuns"]:
                self._run(directory, run, reports)

    def _run(self, directory, run, reports):
        entry_key = _canonical(dict(input=_input_key(run["key"]), entry=run["entry"]))
        _require(entry_key not in self.runs, f"duplicate proof run {entry_key}")
        assessment = run["assessment"]
        def report(ref):
            # 一入力の入口は同じ報告を引くので、その入力の報告を使い回す（大きさと SHA-256 の照合も一度）。
            reference = _canonical(ref)
            if reference not in reports:
                if len(reports) > 8:
                    reports.clear()
                reports[reference] = _read(directory / _artifact(directory, ref))
            return _exchange(reports[reference], run["entry"])

        exchange = None if run["final"] is None else report(run["final"])
        # 照会の義務は、照会を発行した回の報告の観測から読む（formal_plan の _verify_proof_run と同じ）。
        # 最後の再検査の報告の観測には、前の回に発行した照会が残らないことがある。
        obligations = defaultdict(set)
        stops_by_source = {}
        self.runs[entry_key] = dict(assessment=assessment, stage=None if exchange is None else exchange["stage"])
        for field in ("rejectedCertificates", "aboveProductionLimit", "comparisonLimitExceeded",
                      "used", "unused", "undetermined", "proved"):
            self.totals[field] += assessment[field]
        for round_ in run["rounds"]:
            if round_["responses"] is None or round_["queries"] is None:
                continue
            if round_["issued"] is not None:
                for observation in report(round_["issued"])["observations"]:
                    if "query" in observation:
                        obligations[_canonical(observation["query"])].add(observation.get("obligation"))
            queries = _read(directory / _artifact(directory, round_["queries"]))["queryRows"]
            responses = _read(directory / _artifact(directory, round_["responses"]))["responses"]
            by_identity = {_query_identity(query): query for query in queries}
            self.totals["responseDocuments"] += 1
            for response in responses:
                query = by_identity[_query_identity(response)]
                key = (entry_key, _context_key(query))
                actions, used = len(response["actions"]), response["usedOperations"] or 0
                self.totals["actions"] += actions
                self.totals["usedOperations"] += used
                self.totals[f"status:{response['status']}"] += 1
                previous = self.answers.get(key)
                # 同じ照会を後の回でも尋ねたときは、証明した回を採る。
                if previous != "proved":
                    self.answers[key] = response["status"]
                if response["status"] == "proved" and used > query["comparisonLimit"]:
                    self.over[_canonical(_input_key(run["key"]))] = True
                if response["status"] == "stopped":
                    stops_by_source[round_["round"], key[1]] = response
        if exchange is not None and exchange["stage"] == "rechecked":
            self._stops(entry_key, exchange, obligations, stops_by_source)

    def _stops(self, entry_key, exchange, obligations, stops_by_source):
        # 採った候補は、優先度の順の候補の検査の最初の受理である（Lean の summarize）。候補の検査を最初の受理で
        # 止める前（2026-11-26 まで）の報告は、全ての候補を検査し tried の欄を持たないので、欄の無い行は検査した
        # 行とみなす。
        accepted = [trial for trial in exchange.get("tableTrials", [])
                    if trial.get("accepted") is True and trial.get("tried", True) is True][:1]
        for row in exchange.get("comparisonLimitExceeded", []):
            candidate = _canonical(row["candidate"])
            roles = obligations[_canonical(row["query"])]
            optional = bool(roles) and roles <= _OPTIONAL_PROOF_OBLIGATIONS
            answer = stops_by_source.get((row["round"], _context_key(row["query"])))
            # 再検査の報告に証明書は載らないので、例外の条件は元の応答と照合する（設計書 07-04「Properties proved」）。
            valid = (answer is not None and _query_identity(row) == _query_identity(answer)
                     and all(row[field] == answer[field] for field in ("status", "reason", "usedOperations"))
                     and _valid_comparison_stop(answer, row["query"]["comparisonLimit"]))
            record = dict(entry=json.loads(entry_key), path=row["path"], index=row["index"], candidate=row["candidate"],
                          status=row["status"], reason=row["reason"], usedOperations=row["usedOperations"],
                          optional=optional)
            if valid and len(accepted) == 1 and candidate != _canonical(accepted[0]["candidate"]):
                self.stops.append(record)
            elif not (valid and optional):
                self.bad_stops.append(dict(record, accepted=[trial["candidate"] for trial in accepted]))


def compare(left, right):
    sides = [_Side(left), _Side(right)]
    before, after = sides
    report = dict(version=1, left=str(left), right=str(right), failures=[],
                  totals=dict(left=dict(before.totals), right=dict(after.totals)))

    def fail(name, rows):
        if rows:
            report["failures"].append(dict(condition=name, count=len(rows)))

    # 証明した照会の行。
    lost, missing, gained = [], [], 0
    for key, status in before.answers.items():
        entry_key, (identity, context) = key
        if status != "proved":
            gained += after.answers.get(key) == "proved"
            continue
        if key not in after.answers:
            run = after.runs.get(entry_key)
            row = dict(entry=json.loads(entry_key), query=list(identity), context=context)
            if run is None or run["assessment"]["status"] != "complete":
                lost.append(dict(row, right=None))
            else:
                missing.append(row)
        elif after.answers[key] != "proved":
            lost.append(dict(entry=json.loads(entry_key), query=list(identity), context=context,
                             right=after.answers[key]))
    gained += sum(status == "proved" for key, status in after.answers.items() if key not in before.answers)
    report["proved"] = dict(lost=lost, missingWithCompleteExchange=missing, gained=gained)
    fail("provedLost", lost)

    # 入口ごとの used・unused・undetermined。
    usage, only_left, moved, changes = [], [], Counter(), []
    for entry_key, run in before.runs.items():
        other = after.runs.get(entry_key)
        if other is None:
            only_left.append(json.loads(entry_key))
            continue
        a, b = run["assessment"], other["assessment"]
        if (a["used"] + a["undetermined"], a["unused"]) != (b["used"] + b["undetermined"], b["unused"]):
            usage.append(dict(entry=json.loads(entry_key), left={f: a[f] for f in ("used", "unused", "undetermined")},
                              right={f: b[f] for f in ("used", "unused", "undetermined")}))
        moved["usedToUndetermined"] += max(0, a["used"] - b["used"])
        moved["undeterminedToUsed"] += max(0, b["used"] - a["used"])
        changed = {f: [a[f], b[f]] for f in ("aboveProductionLimit", "comparisonLimitExceeded", "rejectedCertificates")
                   if a[f] != b[f]}
        if changed or run["stage"] != other["stage"]:
            changes.append(dict(entry=json.loads(entry_key), stage=[run["stage"], other["stage"]], **changed))
    report["proofUsage"] = dict(compared=len(before.runs) - len(only_left), differing=usage, onlyLeft=only_left,
                                onlyRight=[json.loads(k) for k in after.runs.keys() - before.runs.keys()],
                                moved=dict(moved))
    report["entryChanges"] = changes
    fail("proofUsage", usage + only_left)
    fail("rejected", [None] * after.totals["rejectedCertificates"])

    # 準備の失敗。未変換の入口の打ち切りだけを理由とするものを断る。
    preparation = []
    for row in after.preparation:
        detail = json.dumps(row["lean"]["detail"], ensure_ascii=False)
        pair = _canonical([row["key"]["group"], row["key"]["input"]])
        if "original comparisonStepsExhausted" in detail and not after.over[pair]:
            preparation.append(dict(key=row["key"], detail=row["lean"]["detail"]))
    report["preparation"] = dict(
        right=[dict(key=row["key"], detail=row["lean"]["detail"]) for row in after.preparation],
        uncertifiedOnly=preparation,
        leftOutcomes=[dict(key=row["key"], right=None if _canonical(row["key"]) not in after.rows else
                           {f: after.rows[_canonical(row["key"])][f] for f in ("lean", "comparison")})
                      for row in before.preparation])
    fail("preparation", preparation)

    # 受理した候補と異なる候補の打ち切りを、許容した行として記録する。
    for stop in after.stops:
        stop["leftStage"] = before.runs.get(_canonical(stop["entry"]), {}).get("stage")
    report["stops"] = dict(acceptedByD1=after.stops, invalid=after.bad_stops)
    fail("stops", after.bad_stops)

    # 行の判定。
    regressions, changed_rows = [], []
    for key, row in before.rows.items():
        other = after.rows.get(key)
        if other is None:
            regressions.append(dict(key=row["key"], right=None))
            continue
        old = (row["rust"]["status"], row["lean"]["status"], row["comparison"])
        new = (other["rust"]["status"], other["lean"]["status"], other["comparison"])
        if old == new:
            continue
        record = dict(key=row["key"], left=list(old), right=list(new))
        if (row["comparison"] == "matched" and other["comparison"] != "matched") or \
                (old[1] == "accepted" and new[1] != "accepted"):
            regressions.append(record)
        else:
            changed_rows.append(record)
    violations = [dict(key=key) for key in _p1_violations(after.rows.values())]
    report["rows"] = dict(left=len(before.rows), right=len(after.rows), regressions=regressions,
                          otherChanges=changed_rows, onlyRight=len(after.rows.keys() - before.rows.keys()),
                          p1Violations=violations)
    fail("rows", regressions + violations)
    return report


def _summary(report):
    left, right = report["totals"]["left"], report["totals"]["right"]
    print(f"left {report['left']}\nright {report['right']}")
    for field in ("proved", "used", "unused", "undetermined", "rejectedCertificates", "aboveProductionLimit",
                  "comparisonLimitExceeded", "responseDocuments", "actions", "usedOperations"):
        print(f"  {field}: {left.get(field, 0)} -> {right.get(field, 0)}")
    proved, usage, rows = report["proved"], report["proofUsage"], report["rows"]
    print(f"proved answer rows: lost {len(proved['lost'])}, gained {proved['gained']}, "
          f"missing with a complete exchange {len(proved['missingWithCompleteExchange'])}")
    print(f"proof usage: {usage['compared']} entries compared, {len(usage['differing'])} differ, "
          f"{len(usage['onlyLeft'])} only left, {len(usage['onlyRight'])} only right; moved {usage['moved']}")
    print(f"entries with changed stage or limit counts: {len(report['entryChanges'])}")
    print(f"preparation failures on the right: {len(report['preparation']['right'])}, "
          f"uncertified stops only {len(report['preparation']['uncertifiedOnly'])}; "
          f"left preparation failures {len(report['preparation']['leftOutcomes'])}")
    print(f"comparison stops allowed on another candidate: {len(report['stops']['acceptedByD1'])}, "
          f"invalid {len(report['stops']['invalid'])}")
    print(f"rows: {rows['left']} -> {rows['right']}, regressions {len(rows['regressions'])}, "
          f"other changes {len(rows['otherChanges'])}, P1 violations {len(rows['p1Violations'])}")
    for name, items in (("lost", proved["lost"]), ("usage", usage["differing"] + usage["onlyLeft"]),
                        ("other-candidate stop", report["stops"]["acceptedByD1"]), ("invalid stop", report["stops"]["invalid"]),
                        ("regression", rows["regressions"]), ("entry change", report["entryChanges"])):
        for item in items[:_SHOWN]:
            print(f"  {name}: {json.dumps(item, ensure_ascii=False)[:300]}", file=sys.stderr)
    for failure in report["failures"]:
        print(f"failed: {failure['condition']} ({failure['count']})")
    print("passed" if not report["failures"] else "not passed")


def _fixture(root, *, proved=True, used=1, undetermined=0, exchange_extra=None, lean="accepted",
             obligation="required", stop_used=70, stop_reason="comparisonStepsExhausted", stop_certificate=None):
    """一入力・未変換の入口だけの合成の置き場を作る。応答の行は二つ（証明と未証明）である。"""
    part = root / "surface-all-0000"
    (part / "input-0000" / "program" / "queries-0").mkdir(parents=True)
    key = dict(group="fixture", input="case.bnt")
    candidate = dict(bindingMode="related", closeValues=[], operatorRelations=[])
    other = dict(candidate, bindingMode="ordinary")
    queries = [dict(path=[0], index=0, candidate=c, priority=i, dependsOn=[], premises=["p"], goal="g", sorts=[],
                    productionLimit=7, comparisonLimit=70) for i, c in enumerate((candidate, other))]
    qfile = part / "input-0000/program/queries-0/queries.json"
    _write(qfile, dict(version=1, round=1, queryRows=queries))
    rfile = part / "input-0000/program/response-0-0.json"
    _write(rfile, dict(version=1, round=1, responses=[
        dict(path=[0], index=0, candidate=candidate, status="proved" if proved else "unproved",
             reason=None if proved else "counterexample", usedOperations=3, actions=[1, 2, 3] if proved else [],
             certificate={} if proved else None),
        dict(path=[0], index=0, candidate=other, status="stopped", reason=stop_reason,
             usedOperations=stop_used, actions=[], certificate=stop_certificate)]))
    issued = part / "input-0000/program/report-0.json"
    _write(issued, dict(group=key["group"], input=key["input"], definition=None, proofExchange=dict(
        stage="collected", reason=None, observations=[
            dict(query=queries[0], status="required", obligation="required"),
            dict(query=queries[1], status="required", obligation=obligation)])))
    # 最後の再検査の報告の観測は、発行した照会を残さないことがある（義務は発行の報告から読む）。
    exchange = dict(stage="rechecked", reason=None, observations=[],
        comparisonLimitExceeded=[dict(path=[0], index=0, candidate=other, query=queries[1], round=1,
                                      status="stopped", reason=stop_reason, usedOperations=stop_used)],
        tableTrials=[dict(candidate=candidate, certificates=1, accepted=True, tried=True),
                     dict(candidate=other, certificates=0, accepted=None, tried=False)])
    exchange.update(exchange_extra or {})
    final = part / "input-0000/program/report-1.json"
    _write(final, dict(group=key["group"], input=key["input"], definition=None, proofExchange=exchange))
    assessment = dict(status="complete", needed=2, proved=int(proved), used=used, unused=0,
                      undetermined=undetermined, unresolved=0, rejectedCertificates=0, candidateKeyVariants=1,
                      aboveProductionLimit=1, comparisonLimitExceeded=1, reason=None, p1Candidate=False)
    judgment = dict(status=lean, code=None, location=None, detail=None)
    row = dict(key=dict(key, kind="program", name=None), rust=dict(judgment, status="accepted"), lean=judgment,
               batch=None, proof=assessment, comparison="matched" if lean == "accepted" else "mismatched",
               reason=None, witnesses=[])
    _write(part / "part.json", dict(id="surface-all-0000", stage="surface-all", rows=[row], proofRuns=[dict(
        key=key, entry=_ORIGINAL, final=_reference(part, final), assessment=assessment, rounds=[dict(
            round=1, issued=_reference(part, issued), queries=_reference(part, qfile), responses=_reference(part, rfile),
            certificates=None, recheck=None)])]))
    _write(root / "results.json", dict(version=1, parts=[
        dict(id="build-cli-0000", resultPath="build-cli-0000/part.json"),
        dict(id="surface-all-0000", resultPath="surface-all-0000/part.json", sha256=digest(part / "part.json"))]))
    return root


def _self_test():
    with tempfile.TemporaryDirectory(prefix="benitoite-proof-compare-") as temporary:
        base = Path(temporary)
        left = _fixture(base / "left")
        report = compare(left, _fixture(base / "same"))
        _require(not report["failures"] and report["stops"]["acceptedByD1"] and report["totals"]["right"]["actions"] == 3,
                 f"equal stores were not passed: {report['failures']}")
        print("proof compare: equal stores passed; the stop on another candidate was allowed")
        cases = (
            ("a proved row became unproved", dict(proved=False, used=0), "provedLost"),
            ("used and undetermined differ in sum", dict(used=0, undetermined=0), "proofUsage"),
            ("Lean rejected a row it accepted", dict(lean="rejected"), "rows"),
            ("the stop is on the accepted candidate",
             dict(exchange_extra=dict(tableTrials=[dict(candidate=dict(bindingMode="ordinary", closeValues=[],
                                                                         operatorRelations=[]),
                                                        certificates=0, accepted=True, tried=True)])), "stops"),
        )
        for label, change, condition in cases:
            report = compare(left, _fixture(base / condition, **change))
            _require(condition in [row["condition"] for row in report["failures"]],
                     f"{label}: {condition} was not reported: {report['failures']}")
            print(f"proof compare: {label} -> {condition}")
        accepted_stop = dict(tableTrials=[dict(candidate=dict(bindingMode="ordinary", closeValues=[],
                                                              operatorRelations=[]),
                                             certificates=0, accepted=True)])
        optional = compare(left, _fixture(base / "optional", exchange_extra=accepted_stop, obligation="branchFact"))
        _require(not optional["failures"] and not optional["stops"]["acceptedByD1"],
                 f"an optional stop on the accepted candidate was not passed: {optional['failures']}")
        print("proof compare: an optional stop on the accepted candidate passed (table trials without tried)")
        for label, options in (("D1", {}), ("optional", dict(exchange_extra=accepted_stop, obligation="branchFact"))):
            for used, valid in ((0, False), (None, False), (68, False), (69, True), (70, True), (71, False)):
                report = compare(left, _fixture(base / f"{label}-{used}", stop_used=used, **options))
                _require([f["condition"] for f in report["failures"]] == ([] if valid else ["stops"])
                         and len(report["stops"]["acceptedByD1"]) == int(valid and label == "D1"),
                         f"{label}: wrong verdict for usedOperations={used}: {report['stops']}")
            for field, data in (("reason", dict(stop_reason="otherStop")), ("certificate", dict(stop_certificate={}))):
                report = compare(left, _fixture(base / f"{label}-{field}", **options, **data))
                _require([f["condition"] for f in report["failures"]] == ["stops"],
                         f"{label}: accepted a stop with invalid {field}")
        print("proof compare: D1 and optional boundaries 0, null, 68, 69, 70, 71 checked; wrong reason or certificate refused")
        moved = compare(left, _fixture(base / "moved", used=0, undetermined=1))
        _require(not moved["failures"] and moved["proofUsage"]["moved"] == dict(usedToUndetermined=1, undeterminedToUsed=0),
                 f"a used-to-undetermined move was not taken as a known difference: {moved['failures']}")
        print("proof compare: moving used to undetermined is a known difference")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--left", type=Path)
    parser.add_argument("--right", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        if args.self_test:
            return _self_test()
        if args.left is None or args.right is None:
            parser.error("--left and --right are required")
        report = compare(args.left.absolute(), args.right.absolute())
        if args.output is not None:
            _write(args.output, report)
        _summary(report)
        return int(bool(report["failures"]))
    except (KeyError, OSError, TypeError, ValueError) as error:
        print(f"formal proof compare: {error!r}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
