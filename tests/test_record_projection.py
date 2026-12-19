"""レコードを含む固定の照会と証明書の再検査を確認する。"""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from certificate_scan_inputs import GROUP, integer, rel, tag, var, write_inputs
from test_proof_recheck import KEY, WORK, artifact, bundle, fixtures, invoke, proved, read, write

CANDIDATES = [("related", 14), ("related", 14), ("ordinary", 12)] * 2
RECORD_RECEIVER = tag("dataValue", constructor="R", fields=[var(1), var(0)])


def positive_field(index, receiver):
    projection = tag("field", ref=dict(owner="R", constructor="R", position=index, result="integer"),
                     receiver=receiver)
    return rel("lt", integer(0), projection)


def record_goal(receiver):
    return rel("and", positive_field(0, receiver), rel("and", positive_field(1, receiver), "truth"))


def record_input(corpus):
    [record] = [p for p in corpus["inputs"] if p["group"] == GROUP and p["name"] == "record"]
    return record


def query_shape(q):
    return q["path"], q["index"], q["candidate"]["bindingMode"], len(q["premises"]), q["sorts"], q["goal"]


# 等号一つから二つの線形不等式を得る。関係付きでは正規化した前提が16個、係数幅は18である。
# 通常は前提が12個、係数幅は14である。各否定の枝では 0 < x と x ≤ 0 を足して 0 ≤ -1 を得る。
def conjunction_proof(related):
    n, width, positive_x = (16, 18, 7) if related else (12, 14, 5)

    def contradict(index):
        return tag("consume", next=tag("derive", step=tag("combine",
            terms=[[index, 1], [n, 1]], expected=dict(coefficients=[0] * width, bound=-1)),
            next=tag("closeLinear", index=n + 1)))

    proof = tag("cases", left=contradict(positive_x), right=tag("cases",
        left=contradict(2), right=tag("consume", next=tag("closeLinear", index=0))))
    for _ in range(2 * n):
        proof = tag("consume", next=proof)
    return tag("refute", proof=proof)


def check_rust_answers(exe, solver, root, query_path, queries):
    responses = root / "rust-responses.json"
    subprocess.run([solver, *(root / f"{name}.json" for name in ("corpus", "builtins", "stdlib")),
                    query_path, responses], check=True, timeout=60)
    index = root / "rust-index.json"
    write(index, dict(version=1, runs=[dict(basis=queries["basis"], rounds=[
        dict(round=queries["round"], queries=artifact(root, query_path),
             responses=artifact(root, responses))])]))
    exchange, result, _, _ = invoke(exe, root, "record", "record-rust-recheck", 0,
                                     mode="recheck", answer_index=index)
    assert result == {"ok": True} and exchange["stage"] == "rechecked"
    assert exchange["rejectedCertificates"] == []
    assert sorted(row["status"] for row in exchange["responses"]) == ["unused"] * 5 + ["used"]


def check_fixed_measure_answers(solver, root):
    # 既存の照会形式で、構成値の欄が元の変数に置き換わった後の形を固定する。
    root.mkdir()
    write_inputs(root)
    docs = [root / f"{kind}.json" for kind in ("corpus", "builtins", "stdlib")]
    basis = dict(
        key=dict(group=GROUP, input="record", kind="program", name=None),
        entry=dict(mode="program", target=None, variant="original"),
        proofSteps=dict(value=1000, source="--proof-steps"), proofMultiplier=10,
        **{f"{path.stem}Sha256": artifact(root, path)["sha256"] for path in docs},
    )
    measures = (
        ("stringCharacters", "string"), ("stringBytes", "string"), ("bytesLength", "bytes"),
        ("mapSize", "map"), ("setSize", "set"), ("characterCode", "character"),
        ("listLength", "list"),
    )
    rows = []
    for index, (operation, sort) in enumerate(measures):
        goal = rel("lt", integer(0), tag("measure", operation=operation, argument=var(0)))
        rows.append(dict(path=KEY[0], index=index, premises=[goal], goal=goal, sorts=[sort],
                         candidate=dict(bindingMode="related", closeValues=True, operatorRelations=True),
                         priority=0, dependsOn=[], productionLimit=1000, comparisonLimit=10000))
    request, response = root / "queries.json", root / "responses.json"
    write(request, dict(version=5, basis=basis, round=1, queryRows=rows))
    subprocess.run([solver, *docs, request, response], check=True, timeout=60)
    answered = read(response)
    assert (answered["version"], answered["round"]) == (5, 1)
    assert answered["basis"] == basis and answered["queriesSha256"] == artifact(root, request)["sha256"]
    assert len(answered["responses"]) == len(rows)
    for query, answer in zip(rows, answered["responses"]):
        assert all(answer[field] == query[field] for field in ("path", "index", "candidate"))
        assert answer["status"] == "proved" and answer["certificate"] is not None, answer
        assert 0 < answer["usedOperations"] == len(answer["actions"]) <= query["comparisonLimit"]
    print("seven field measures: Rust responder produced seven certificates")


def check(exe, root, solver=None):
    fixtures(root)
    _, initial, query_dir, _ = invoke(exe, root, "record", "record-initial", 0)
    assert initial["ok"] is False
    queries = read(query_dir / "queries.json")
    rows = queries["queryRows"]
    assert [query_shape(q) for q in rows] == [
        (*KEY, mode, count, ["integer"] * 4, record_goal(RECORD_RECEIVER))
        for mode, count in CANDIDATES]
    if solver is not None:
        check_rust_answers(exe, solver, root, query_dir / "queries.json", queries)
    answers = [proved(q, conjunction_proof(mode == "related"), [WORK])
               for q, (mode, _) in zip(rows, CANDIDATES)]
    index = bundle(root / "record-answer", [(queries, answers)])
    exchange, result, _, certs = invoke(exe, root, "record", "record-recheck", 0,
                                        mode="recheck", answer_index=index)
    assert result == {"ok": True} and exchange["stage"] == "rechecked"
    assert exchange["rejectedCertificates"] == []
    assert [row["status"] for row in exchange["responses"]].count("used") == 1
    [entry] = read(certs / "certificates.json")["logicCertificates"]
    assert (entry["path"], entry["index"]) == KEY and entry["actions"] == [WORK]
    assert entry["certificate"] == conjunction_proof(True)

    corpus_path = root / "corpus.json"
    corpus = read(corpus_path)
    record_input(corpus)["logicCertificates"] = [entry]
    write(corpus_path, corpus)
    _, result, _, _ = invoke(exe, root, "record", "record-strict", 0, mode="strict")
    assert result == {"ok": True}


def check_missing_field(exe, root):
    root.mkdir()
    fixtures(root)
    corpus_path = root / "corpus.json"
    corpus = read(corpus_path)
    record = record_input(corpus)
    [definition] = record["definitions"]
    scope = definition["scope"]["inScope"]
    missing_goal = positive_field(0, tag("dataValue", constructor="R", fields=[None, integer(1)]))
    for result_type in (scope["surface"]["header"]["ret"], scope["core"]["header"]["ret"],
                        scope["surface"]["body"]["last"]["expr"]["returnE"]["ret"]):
        result_type["refined"]["predicate"] = missing_goal
    write(corpus_path, corpus)

    failure = {"ok": False, "error": {"path": [0, 0, 1], "reason": "type or certificate check failed"}}
    exchange, result, query_dir, _ = invoke(exe, root, "record", "missing-field-initial", 0)
    assert result == failure and exchange["stage"] == "collected"
    queries = read(query_dir / "queries.json")
    rows = queries["queryRows"]
    # 欄が全て値の record の構成は脱糖が値として直接返し、slot に束縛しない（07-04「Scope of the
    # formalization with refinements」の `Expr.valueOf?`）。戻り値の型の述語へ値の項を代入した証明は、
    # record 自身の篩の証明（番号 0）と鍵がぶつからないよう同じ節の番号 1 に置く（`substitutedIndex`）。
    # そのため欠けた欄の照会の文脈は二つの引数だけで、戻り値の record の仮定を含まない。
    missing_key = (KEY[0], 1)
    expected = []
    for mode, count in CANDIDATES:
        expected.extend([
            (*KEY, mode, count, ["integer"] * 4, record_goal(RECORD_RECEIVER)),
            (*missing_key, mode, 6, ["integer"] * 2, missing_goal),
        ])
    assert [query_shape(q) for q in rows] == expected

    def bounds_and_positive(slot):
        return [rel("le", integer(-9223372036854775808), var(slot)),
                rel("le", var(slot), integer(9223372036854775807)),
                rel("lt", integer(0), var(slot))]

    assert [q["premises"] for q in rows[1::2]] == [bounds_and_positive(0) + bounds_and_positive(1)] * len(CANDIDATES)

    # 先行の反証は正例と同じ。次の証明書は、実際の引数の値についての仮定 0 < x（前提 2）を
    # 欠けた欄へ流用する。欄があれば射影を欄の項へ簡約して閉じる形であり、欠けた欄では断られる。
    wrong_proof = tag("use", index=2)
    answers = []
    for (mode, _), original, missing in zip(CANDIDATES, rows[::2], rows[1::2]):
        answers.extend([proved(original, conjunction_proof(mode == "related"), [WORK]),
                        proved(missing, wrong_proof, [WORK])])
    index = bundle(root / "missing-answer", [(queries, answers)])
    exchange, result, _, _ = invoke(exe, root, "record", "missing-field-recheck", 1,
                                     mode="recheck", answer_index=index)
    assert result == failure and exchange["stage"] == "failed" and exchange["reason"] == "rejectedCertificates"
    assert [(r["path"], r["index"], r["candidate"]["bindingMode"], r["status"], r["reason"])
            for r in exchange["rejectedCertificates"]] == [
        (*missing_key, mode, "rejectedCertificate", "malformed certificate or actions")
        for mode, _ in CANDIDATES]

    record["logicCertificates"] = [
        dict(path=KEY[0], index=KEY[1], certificate=conjunction_proof(True), actions=[WORK]),
        dict(path=missing_key[0], index=missing_key[1], certificate=wrong_proof, actions=[WORK]),
    ]
    write(corpus_path, corpus)
    _, result, _, _ = invoke(exe, root, "record", "missing-field-strict", 1, mode="strict")
    assert result == failure


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", nargs="?", type=Path)
    parser.add_argument("solver", nargs="?", type=Path)
    parser.add_argument("--measure-fixture", nargs=2, type=Path, metavar=("OUTPUT", "SOLVER"))
    args = parser.parse_args()
    if args.measure_fixture:
        if args.executable or args.solver:
            parser.error("--measure-fixture cannot be combined with positional arguments")
        output, solver = args.measure_fixture
        check_fixed_measure_answers(solver.resolve(), output)
    else:
        if args.executable is None:
            parser.error("the surfaceCheck executable is required")
        with TemporaryDirectory(prefix="record-projection-") as temp:
            executable = args.executable.resolve()
            solver = args.solver.resolve() if args.solver else None
            check(executable, Path(temp), solver)
            check_missing_field(executable, Path(temp) / "missing-field")
            if solver is not None:
                check_fixed_measure_answers(solver, Path(temp) / "measure-fixture")
