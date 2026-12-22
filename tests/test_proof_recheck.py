"""Independent proof-query and proof-response fixtures through the surfaceCheck executable."""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import subprocess
import sys
import time

from certificate_scan_inputs import (
    GROUP, base, escape, finish, fn, fname, fnref, header, int_ty, integer, join_case, last, local, nonneg,
    pos, ref, rel, ret, row, scalar_proof, tag, unit, unit_expr, unit_val, var, write_inputs,
)

KEY = ([0, 0, 1, 0, 0], 0)
JOIN = [0, 1, 1, 0, 0, 0, 3]
REVERSE = JOIN + [19]
ARGUMENT = [0, 1, 1, 0, 1]
DIRECT = [0, 1, 1, 0, 0]
PIPED = [0, 2, 1, 0, 22, 1]
WORK = tag("work", phase="input", op="node")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

ROOT = formal_root()
STOP_BOUNDARIES = ((0, False), (None, False), (71, False), (72, True), (73, True), (74, False))


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False) + "\n", encoding="utf-8")


def read(path):
    return json.loads(path.read_bytes())


def artifact(root, file):
    data = file.read_bytes()
    return dict(path=str(file.relative_to(root)), bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def proved(query, certificate=None, actions=()):
    return dict(path=query["path"], index=query["index"], candidate=query["candidate"],
                status="proved", reason=None, usedOperations=len(actions),
                certificate=scalar_proof() if certificate is None else certificate, actions=list(actions))


def unproved(query):
    return dict(path=query["path"], index=query["index"], candidate=query["candidate"],
                status="unproved", reason="handwritten unproved", usedOperations=0,
                certificate=None, actions=[])


def bundle(root, snapshots):
    rounds = []
    for queries, answers in snapshots:
        n = queries["round"]
        qfile, afile = root / f"queries-{n}.json", root / f"answers-{n}.json"
        write(qfile, queries)
        qref = artifact(root, qfile)
        write(afile, dict(version=5, basis=queries["basis"], round=n, queriesSha256=qref["sha256"],
                          responses=answers))
        rounds.append(dict(round=n, queries=qref, responses=artifact(root, afile)))
    index = root / "answer-index.json"
    write(index, dict(version=1, runs=[dict(basis=snapshots[0][0]["basis"], rounds=rounds)]))
    return index


def fixtures(root):
    write_inputs(root)
    reference = tag("reference", elem=int_ty)
    h = header(["x", "opaque"], [pos, reference], nonneg)
    sparse = row("sparse", [fn("probe (fn:0)", h, finish(nonneg, local(1)), escape(var(1)))])

    ordered = ref(int_ty, rel("lt", var(2), var(0)))
    weak_order = ref(int_ty, rel("le", var(3), var(0)))
    h = header(["x", "opaque", "y"], [int_ty, reference, ordered], weak_order)
    sparse_two = row("sparse-two", [
        fn("probe (fn:0)", h, finish(weak_order, local(0)), escape(var(0)))])

    need = fn("need (fn:0)", header(["n", "z"], [nonneg, int_ty], unit),
              finish(unit, unit_expr), escape(unit_val))
    direct = fn("direct (fn:1)", header(["x"], [pos], nonneg),
                finish(nonneg, local(0)), escape(var(0)))
    rhs = tag("call", callee=fname("fn:0"), labels=["z"], positions=[1],
              args=[tag("literal", value=integer(0))])
    pipe = tag("pipe", lhs=local(0), rhs=rhs)
    core = tag("letIn",
               bound=tag("app", callee=fnref("fn:0"), args=[var(0), tag("const", value=integer(0))]),
               body=escape(var(0)))
    piped = fn("piped (fn:2)", header(["x"], [pos], unit), last(pipe), core)
    mixed = row("mixed", [need, direct, piped])
    boolean = base("Boolean")
    def flag_eq(index, value):
        return tag("compare", sort="boolean", operation="eq", left=var(index),
                   right=tag("boolean", value=value))

    condition = ref(boolean, rel("or", flag_eq(0, False), flag_eq(1, True)))
    optional = row("optional-branch", [
        fn("probe (fn:0)", header(["x", "c"], [boolean, condition], unit, steps=1),
           last(tag("ite", cond=local(0), yes=last(unit_expr), no=last(unit_expr))),
           tag("ite", cond=var(0), yes=ret(unit_val), no=ret(unit_val)))])
    # 期待の型が篩なしなので、合流の照会（義務 join）を示せなくても受理する。
    optional_join = join_case("optional-join", pos, nonneg, int_ty)
    programs = [sparse, sparse_two, mixed, optional, optional_join]
    for file, extra in [
        ("corpus", programs),
        ("builtins", [dict(name=p["name"], primitives=[], effects=[], dataDecls=[]) for p in programs]),
        ("stdlib", [dict(name=p["name"], functions=[], impls=[], standardRefs=[]) for p in programs]),
    ]:
        path = root / (file + ".json")
        doc = read(path)
        doc["inputs"].extend(dict(p, group=GROUP) for p in extra)
        write(path, doc)


def linear_refutation(premises_count, terms, coefficient_count, split_key=None):
    def derive(terms, coefficients, bound, next_step):
        return tag("derive", step=tag("combine", terms=terms,
                                     expected=dict(coefficients=coefficients, bound=bound)),
                   next=next_step)

    def close(added_facts):
        return derive(terms, [0] * coefficient_count, -2,
                      tag("closeLinear", index=premises_count + 1 + added_facts))

    if split_key is None:
        node = close(0)
    else:
        positive = [0] * coefficient_count
        positive[split_key] = 1
        negative = [-value for value in positive]
        split_fact = [[premises_count + 1, 1]]
        node = tag("split", key=split_key, cut=0,
                   left=derive(split_fact, positive, 0, close(2)),
                   right=derive(split_fact, negative, -1, close(2)))
    for _ in range(2 * premises_count + 1):
        node = tag("consume", next=node)
    return tag("refute", proof=node)


def mixed_answers(queries):
    rows = queries["queryRows"]
    assert [(q["path"], q["index"], q["priority"], len(q["premises"])) for q in rows] == [
        *((DIRECT, 0, n, 3) for n in range(6)),
        *((PIPED, 0, n, count) for n, count in enumerate([10, 10, 8, 10, 10, 8])),
    ]
    # 普通束縛の pipe では 0 < var 1 は5番目。関係付きの候補には
    # 評価した定数と実引数の等式が入り、同じ証明書ではその文脈を再生できない。
    pipe_proof = linear_refutation(8, [[4, 1], [8, 1]], 9)
    return [proved(q, pipe_proof) if q["path"] == PIPED and q["priority"] == 2
            else proved(q) if q["path"] == DIRECT and q["priority"] == 0
            else unproved(q) for q in rows]


def invoke(exe, root, name, case, expected_exit, mode="queries", answer_index=None, multiplier=10,
           *, expected_stderr=None):
    run = root / case
    run.mkdir()
    report = run / "report.json"
    queries = run / "queries"
    certs = run / "certificates"
    args = [str(exe), *(str(root / (f + ".json")) for f in ("corpus", "builtins", "stdlib")),
            GROUP, name, str(report)]
    if mode == "recheck":
        args.extend(["--read-answers", str(answer_index)])
    if mode != "strict":
        args.extend(["--write-queries", str(queries)])
        if mode == "recheck":
            args.extend(["--write-certificates", str(certs)])
        args.extend(["--proof-multiplier", str(multiplier), "--proof-steps", "100000"])
    start = time.monotonic()
    proc = subprocess.run(args, capture_output=True, text=True, timeout=60)
    elapsed = time.monotonic() - start
    detail = read(report) if report.exists() else {"stderr": proc.stderr}
    exchange = detail.get("proofExchange", {})
    print(f"{case}: exit={proc.returncode} result={detail.get('result')} "
          f"stage={exchange.get('stage')} reason={exchange.get('reason')} real={elapsed:.2f}s", flush=True)
    assert proc.returncode == expected_exit, (proc.stderr, detail)
    if expected_stderr is not None:
        assert proc.stderr.strip() == expected_stderr, proc.stderr
    return exchange, detail.get("result"), queries, certs


def check_projection_declarations(exe, root, record_queries):
    # 欄の欠けの対照が守るのは、元の照会の発行と拒否を記録する鍵である。
    # 欄型を替える対照は形成の拒否を、構成子を替える対照は証明書の再検査を確かめる。
    from test_record_projection import CANDIDATES, conjunction_proof, record_input

    changed = root / "record-declared-sort"
    changed.mkdir()
    fixtures(changed)
    builtins_path = changed / "builtins.json"
    builtins = read(builtins_path)
    [record] = [p for p in builtins["inputs"] if p["group"] == GROUP and p["name"] == "record"]
    record["dataDecls"][0]["ctors"][0]["args"][1] = base("String")
    write(builtins_path, builtins)

    # ハッシュは変更後の宣言表に合わせ、照会と答えの結び付きだけを保つ。
    queries = deepcopy(record_queries)
    queries["basis"]["builtinsSha256"] = hashlib.sha256(builtins_path.read_bytes()).hexdigest()
    rows = queries["queryRows"]
    answers = [proved(q, conjunction_proof(mode == "related"), [WORK])
               for q, (mode, _) in zip(rows, CANDIDATES)]
    assert len(rows) == len(answers) == 6
    index = bundle(changed / "answers", [(queries, answers)])
    declaration_error = "surfaceCheck: invalid function declaration scope"
    ex, result, _, _ = invoke(exe, changed, "record", "changed-sort-recheck", 2,
                               mode="recheck", answer_index=index, expected_stderr=declaration_error)
    assert not ex and result is None
    corpus = read(changed / "corpus.json")
    record_input(corpus)["logicCertificates"] = [
        {key: answers[0][key] for key in ("path", "index", "certificate", "actions")}
    ]
    write(changed / "corpus.json", corpus)
    ex, result, _, _ = invoke(exe, changed, "record", "changed-sort-strict", 2,
                               mode="strict", expected_stderr=declaration_error)
    assert not ex and result is None

    # 同じ data の別構成子なら型形成と照会は通る。受け手だけを替えて同じ証明書を試す。
    proof = tag("use", index=2)
    for receiver, expected in [("A", 0), ("B", 1)]:
        folder = root / ("projection-" + receiver)
        folder.mkdir()
        fixtures(folder)
        projected = tag("field", ref=dict(owner="D", constructor="A", position=0, result="integer"),
                        receiver=tag("dataValue", constructor=receiver, fields=[var(1)]))
        ret = ref(int_ty, rel("lt", integer(0), projected))
        probe = fn("probe (fn:0)", header(["x"], [pos], ret), finish(ret, local(0)), escape(var(0)))
        data = dict(builtin="ordinary", package="root", name="D", typeName="D",
                    isRecord=False, extensible=False)
        ctors = [dict(name=n, constructorName=n, args=[int_ty], fields=None) for n in ("A", "B")]
        name = "projection"
        program = row(name, [probe], [dict(**data, constructors=[["A", "A"], ["B", "B"]])])
        for file, entry in [("corpus", program),
                            ("builtins", dict(name=name, primitives=[], effects=[], dataDecls=[
                                dict(**data, ntys=0, ctors=ctors, variances=[], requirements=[], publicBoundary=[])])),
                            ("stdlib", dict(name=name, functions=[], impls=[], standardRefs=[]))]:
            path = folder / (file + ".json")
            doc = read(path)
            doc["inputs"].append(dict(entry, group=GROUP))
            write(path, doc)
        _, initial, query_dir, _ = invoke(exe, folder, name, "initial", 0)
        assert initial["ok"] is False
        queries = read(query_dir / "queries.json")
        rows = queries["queryRows"]
        expected_goal = deepcopy(projected)
        expected_goal["field"]["receiver"]["dataValue"]["fields"] = [var(0)]
        assert [(q["path"], q["index"], q["sorts"], q["goal"]) for q in rows] == [
            (*KEY, ["integer"], rel("lt", integer(0), expected_goal))] * 6
        answers = [proved(q, proof, [WORK]) for q in rows]
        index = bundle(folder / "answers", [(queries, answers)])
        exchange, result, _, _ = invoke(exe, folder, name, "recheck", expected,
                                         mode="recheck", answer_index=index)
        assert result["ok"] == (expected == 0)
        if expected == 0:
            assert exchange["stage"] == "rechecked" and exchange["rejectedCertificates"] == []
        else:
            assert exchange["reason"] == "rejectedCertificates"
            assert [(r["path"], r["index"], r["reason"]) for r in exchange["rejectedCertificates"]] == [
                (*KEY, "malformed certificate or actions")] * 6
        corpus = read(folder / "corpus.json")
        [strict] = [p for p in corpus["inputs"] if p["group"] == GROUP and p["name"] == name]
        strict["logicCertificates"] = [dict(path=KEY[0], index=KEY[1], certificate=proof, actions=[WORK])]
        write(folder / "corpus.json", corpus)
        _, strict_result, _, _ = invoke(exe, folder, name, "strict", expected, mode="strict")
        assert strict_result == result


def check(exe, root):
    fixtures(root)

    def query(name, case=None, **opts):
        exchange, result, out, _ = invoke(exe, root, name, case or name + "-initial", 0, **opts)
        assert not result["ok"], result
        return read(out / "queries.json"), exchange

    def recheck(name, case, expected, queries, answers, prior=(), **opts):
        index = bundle(root / (case + "-exchange"), [*prior, (queries, answers)])
        return invoke(exe, root, name, case, expected, mode="recheck", answer_index=index, **opts)

    queries, _ = query("return")
    qrows = queries["queryRows"]
    assert len(qrows) == 6 and all((q["path"], q["index"]) == KEY for q in qrows)
    answers = [proved(q, actions=[WORK]) for q in qrows]
    ex, result, _, certs = recheck("return", "handwritten", 0, queries, list(reversed(answers)))
    assert result == {"ok": True} and ex["stage"] == "rechecked"
    assert [r["status"] for r in ex["responses"]].count("used") == 1
    assert [r["status"] for r in ex["responses"]].count("unused") == 5
    assert [r["status"] for r in ex["observations"]].count("used") == 1
    restored = read(certs / "certificates.json")["logicCertificates"]
    assert restored == [dict(path=KEY[0], index=KEY[1], certificate=scalar_proof(), actions=[WORK])]
    print("handwritten: used=1 unused=5, preserved certificate and action", flush=True)

    for field, replacement in [("path", [0, 0, 1, 0, 1]), ("index", 1)]:
        bad = deepcopy(answers)
        bad[0][field] = replacement
        ex, result, _, _ = recheck("return", "bad-" + field, 1, queries, bad)
        assert not result["ok"] and "missing or duplicate response" in ex["reason"]

    for field, change in [("premises", list(reversed(qrows[0]["premises"]))), ("sorts", ["boolean"]),
                          ("comparisonLimit", 999999), ("dependsOn", [
                              dict(path=[0, 99], index=0, candidate=qrows[0]["candidate"])])]:
        tampered = deepcopy(queries)
        tampered["queryRows"][0][field] = change
        ex, result, _, _ = recheck("return", "bad-" + field, 1, tampered, answers)
        assert "recorded queries differ" in ex["reason"] and not result["ok"]

    extra = dict(queries, round=2)
    ex, result, _, _ = recheck("return", "extra-response", 1, extra, answers, [(queries, answers)])
    assert result == {"ok": True} and ex["reason"] == "response supplied after the exchange ended"

    for name, actions, count, reason in [
        ("bad-ticket", [tag("destroy", ticket=[0, "body"])], 1, "malformed certificate or actions"),
        ("missing-work", [], 1, "usedOperations does not match the action count"),
    ]:
        bad = deepcopy(answers)
        bad[0].update(actions=actions, usedOperations=count)
        ex, result, _, _ = recheck("return", name, 1, queries, bad)
        assert result["ok"] and ex["reason"] == "rejectedCertificates"
        assert [r["reason"] for r in ex["rejectedCertificates"]] == [reason]
        assert [(r["accepted"], r["tried"]) for r in ex["tableTrials"]] == [(True, True)] + [(None, False)] * 5
    print("bad unselected answer: strict acceptance retained, exchange rejected", flush=True)

    opened, _ = query("return-open", multiplier=1)
    assert all(q["comparisonLimit"] == 73 for q in opened["queryRows"])
    bad = [proved(q) for q in opened["queryRows"]]
    bad[0] = proved(opened["queryRows"][0],
                    actions=[WORK] * 72 + [tag("create", cleanup="body")])
    bad[1] = dict(unproved(opened["queryRows"][1]), status="stopped",
                  reason="comparisonStepsExhausted", usedOperations=73)
    ex, result, _, _ = recheck("return-open", "budget-reservation", 1, opened, bad, multiplier=1)
    assert result["ok"] and ex["reason"] == "comparisonStepsExhausted"
    assert [(r["usedOperations"], r["reason"]) for r in ex["comparisonLimitExceeded"]] == [
        (73, "comparisonStepsExhausted"), (73, "comparisonStepsExhausted")]
    required = [proved(q) for q in opened["queryRows"]]
    required[1] = bad[1]
    # 別候補でも不正な使用数なら交換を完了できない（設計書 07-04「Properties proved」）。
    for used, valid in STOP_BOUNDARIES:
        required[1]["usedOperations"] = used
        ex, result, _, _ = recheck("return-open", f"required-stop-{used}", int(not valid), opened, required,
                                   multiplier=1)
        assert result == {"ok": True} and ex["stage"] == ("rechecked" if valid else "failed")
        assert ex["reason"] == (None if valid else "comparisonStepsExhausted")
        assert ex["tableTrials"][0]["accepted"] is True
        if valid:
            assert ex["rejectedCertificates"] == []
        [stopped] = ex["comparisonLimitExceeded"]
        assert stopped["candidate"] == required[1]["candidate"] and stopped["usedOperations"] == used
    # 採った候補の照会の打ち切りは、従来どおり失敗に数える。
    own = [proved(q) for q in opened["queryRows"]]
    own[0] = dict(unproved(opened["queryRows"][0]), status="stopped",
                  reason="comparisonStepsExhausted", usedOperations=73)
    ex, result, _, _ = recheck("return-open", "selected-stop", 1, opened, own, multiplier=1)
    assert result == {"ok": True} and ex["stage"] == "failed"
    assert ex["reason"] == "comparisonStepsExhausted" and ex["rejectedCertificates"] == []
    [stopped] = ex["comparisonLimitExceeded"]
    assert stopped["candidate"] == own[0]["candidate"]
    # 受理した候補がなければ、打ち切りは比較不能として失敗に数える。
    every = [dict(unproved(q), status="stopped", reason="comparisonStepsExhausted", usedOperations=73)
             for q in opened["queryRows"]]
    ex, result, _, _ = recheck("return-open", "unaccepted-stops", 1, opened, every, multiplier=1)
    assert not result["ok"] and ex["stage"] == "failed" and ex["reason"] == "comparisonStepsExhausted"
    assert len(ex["comparisonLimitExceeded"]) == 6
    assert all(r["tried"] for r in ex["tableTrials"])
    print("comparison stops: other candidate tolerated, selected candidate and unaccepted stops fail", flush=True)

    # 枝の事実は、条件の自己の事実と `v = value` だけを残す構造的な証明書で示すので、照会にならない
    # （設計書 01-12「Observation relations of value bindings and value-term substitution」）。
    # 条件の篩が選言でも、受理し、照会の行を作らない。
    name = "optional-branch"
    ex, result, path, _ = invoke(exe, root, name, "optional-initial", 0, multiplier=1)
    assert result == {"ok": True}
    queries_file = path / "queries.json"
    assert not queries_file.exists() or read(queries_file)["queryRows"] == []
    assert [o for o in ex.get("observations", []) if o["obligation"] == "branchFact"] == []
    print("optional branch: branch facts proved structurally without queries", flush=True)

    # 必須でない照会の比較の上限での打ち切りは保ち、不正な証明書は拒否する。義務 join の照会で確かめる
    # （設計書 07-04「Properties proved」）。合流の後の枝の照会（義務 required）は示さない答えにする。
    name = "optional-join"
    ex, result, path, _ = invoke(exe, root, name, "optional-join-initial", 0, multiplier=1)
    assert result == {"ok": True}
    optional_queries = read(path / "queries.json")
    optional_rows = optional_queries["queryRows"]
    assert len(optional_rows) == 12 and optional_rows[0]["path"] == JOIN
    assert [o["obligation"] for o in ex["observations"] if o["status"] == "required"] == ["join", "required"] * 6
    answers = [dict(unproved(q), status="stopped", reason="comparisonStepsExhausted",
                    usedOperations=q["comparisonLimit"]) if q["path"] == JOIN else unproved(q)
               for q in optional_rows]
    stops = [a for a in answers if a["status"] == "stopped"]
    assert len(stops) == 6
    ex, result, _, certs = recheck(name, "optional-join-stops", 0, optional_queries, answers, multiplier=1)
    assert result == {"ok": True} and ex["stage"] == "rechecked" and ex["nextRound"] is None
    # 採った本体は need と probe の二つである。
    assert len(ex["selectedBodies"]) == 2 and ex["rejectedCertificates"] == []
    assert read(certs / "certificates.json") == {"logicCertificates": []}
    fields = ("path", "index", "candidate", "status", "reason", "usedOperations")
    assert [{k: row[k] for k in fields} for row in ex["comparisonLimitExceeded"]] == [
        {k: row[k] for k in fields} for row in stops]
    bad = [proved(optional_rows[0], tag("use", index=999)), *answers[1:]]
    ex, result, _, _ = recheck(name, "optional-join-bad-proof", 1, optional_queries, bad, multiplier=1)
    assert result == {"ok": True} and ex["stage"] == "failed"
    assert ex["reason"] == "rejectedCertificates"
    [rejected] = ex["rejectedCertificates"]
    assert rejected["query"] == optional_rows[0] and rejected["reason"] == "malformed certificate or actions"
    print("optional join: 6 stops retained, invalid optional proof rejected", flush=True)

    opened, _ = query("return-open", "return-open-production-initial", multiplier=10)
    replies = [proved(q) for q in opened["queryRows"]]
    replies[0] = proved(opened["queryRows"][0], actions=[WORK] * 74)
    replies[1] = dict(unproved(opened["queryRows"][1]), status="unsupported",
                      reason="unsupported term", usedOperations=None)
    replies[2] = dict(unproved(opened["queryRows"][2]), status="stopped",
                      reason="coefficientRepresentation", usedOperations=5)
    ex, result, _, _ = recheck("return-open", "above-production", 0, opened, replies)
    assert result == {"ok": True} and ex["comparisonLimitExceeded"] == []
    assert [(r["usedOperations"], r["query"]["productionLimit"]) for r in ex["aboveProductionLimit"]] == [(74, 73)]
    assert [(r["status"], r["reason"], r["usedOperations"]) for r in ex["responses"][1:3]] == [
        ("unsupported", "unsupported term", None), ("stopped", "coefficientRepresentation", 5)]

    sparse, obs = query("sparse")
    assert all(o["omittedSortSlots"] == {"count": 1, "indices": [0]} for o in obs["observations"])
    sproof = tag("substitute", predicate=rel("le", integer(0), var(0)),
                 left=var(0), right=var(0), eq="refl", proof=scalar_proof(), mode="structural")
    ex, result, _, certs = recheck("sparse", "restored-slot", 0, sparse,
                                   [proved(q, sproof) for q in sparse["queryRows"]])
    assert result["ok"] and ex["stage"] == "rechecked"
    [entry] = read(certs / "certificates.json")["logicCertificates"]
    encoded = entry["certificate"]["substitute"]
    assert encoded["left"] == encoded["right"] == var(1) and encoded["predicate"] == sproof["substitute"]["predicate"]
    print("restored-slot: term slot 0 → 1, substitution binder slot 0 kept", flush=True)

    sparse_two, obs = query("sparse-two")
    assert len(sparse_two["queryRows"]) == len(obs["observations"]) == 6
    for q, o in zip(sparse_two["queryRows"], obs["observations"]):
        assert o["omittedSortSlots"] == {"count": 1, "indices": [1]}
        assert q["sorts"] == ["integer", "integer"]
        assert q["premises"][2] == rel("lt", var(1), var(0))
        assert q["goal"] == rel("le", var(1), var(0))
    proof = linear_refutation(5, [[2, 1], [5, 1]], 8, split_key=2)
    ex, result, _, certs = recheck("sparse-two", "restored-split", 0, sparse_two,
                                  [proved(q, proof) for q in sparse_two["queryRows"]])
    assert result == {"ok": True} and ex["stage"] == "rechecked"
    [entry] = read(certs / "certificates.json")["logicCertificates"]
    assert entry["certificate"] == proof
    print("restored-split: two integer variables across omitted slot 1, split key and coefficients verified", flush=True)

    mixed, _ = query("mixed")
    ex, mixed_result, _, certs = recheck("mixed", "mixed-recheck", 0, mixed, mixed_answers(mixed))
    assert mixed_result == {"ok": True} and ex["stage"] == "rechecked"
    assert [r["certificates"] for r in ex["tableTrials"]] == [1, 1, 2, 1, 1, 1]
    assert [r["accepted"] for r in ex["tableTrials"]] == [False, False, True, None, None, None]
    assert [r["tried"] for r in ex["tableTrials"]] == [True, True, True, False, False, False]
    assert [(r["path"], r["candidate"]["bindingMode"]) for r in ex["selectedBodies"]] == [
        ([0, 0, 1], "related"), ([0, 1, 1], "related"), ([0, 2, 1], "ordinary")]
    mixed_table = read(certs / "certificates.json")["logicCertificates"]
    assert [r["path"] for r in mixed_table] == [DIRECT, PIPED]
    print("mixed-recheck: shared direct answer plus ordinary pipe answer, two binding modes selected", flush=True)

    join, observed = query("join-pending")
    assert {o["obligation"] for o in observed["observations"] if o["query"]["path"] == JOIN} == {"join"}
    declines = [unproved(q) for q in join["queryRows"]]
    exchange, result, out, _ = recheck("join-pending", "join-round-1", 0, join, declines)
    assert not result["ok"] and exchange["nextRound"] == 2
    second = read(out / "queries.json")
    assert any(q["path"] == REVERSE for q in second["queryRows"])
    assert any(c["path"] == ARGUMENT and c["before"]["premises"] != c["after"]["premises"]
               for c in exchange["changes"])
    exchange, result, _, _ = recheck("join-pending", "join-round-2", 1, second,
                                    [unproved(q) for q in second["queryRows"]], [(join, declines)])
    assert not result["ok"] and exchange["reason"] == "proof response round limit exceeded"
    assert exchange["nextRound"] is None
    print("join: declining forward changes the argument context and opens reverse; two-round limit enforced", flush=True)

    record, _ = query("record")
    assert [(q["path"], q["index"], len(q["premises"])) for q in record["queryRows"]] == [
        (*KEY, count) for count in [14, 14, 12, 14, 14, 12]]
    ex, result, _, _ = recheck("record", "distinct-contexts-no-proof", 1, record,
                               [unproved(q) for q in record["queryRows"]])
    assert not result["ok"] and len(ex["responses"]) == 6
    assert not any(trial["accepted"] for trial in ex["tableTrials"])
    check_projection_declarations(exe, root, record)

    ex, result, _, _ = recheck("return", "no-progress", 1, queries, [unproved(q) for q in qrows])
    assert not result["ok"] and ex["reason"].startswith("no progress:")
    declined = [o for o in ex["observations"] if o.get("reason") == "required query was not proved"]
    assert len(declined) == 6, declined
    assert all(o["status"] == "required" and o["obligation"] == "required"
               and (o["query"]["path"], o["query"]["index"]) == KEY for o in declined), declined
    invalid_index = bundle(root / "bad-hash-exchange", [(queries, answers)])
    first_ref = read(invalid_index)["runs"][0]["rounds"][0]["queries"]
    query_file = invalid_index.parent / first_ref["path"]
    query_file.write_bytes(query_file.read_bytes().replace(b"version", b"Version", 1))
    ex, result, _, _ = invoke(exe, root, "return", "bad-hash", 2, mode="recheck", answer_index=invalid_index)
    assert not ex and result is None

    corpus_path = root / "corpus.json"
    corpus = read(corpus_path)
    [program] = [case for case in corpus["inputs"] if case["name"] == "mixed"]
    program["logicCertificates"] = mixed_table
    write(corpus_path, corpus)
    _, strict_result, _, _ = invoke(exe, root, "mixed", "strict-same-table", 0, mode="strict")
    assert strict_result == mixed_result
    program["logicCertificates"] = [r for r in mixed_table if r["path"] != PIPED]
    write(corpus_path, corpus)
    _, rejected, _, _ = invoke(exe, root, "mixed", "strict-missing-row", 1, mode="strict")
    assert rejected == {"ok": False, "error": {
        "path": [0, 2, 1], "reason": "type or certificate check failed"}}
    _, result, _, _ = invoke(exe, root, "return-proof", "strict-positive", 0, mode="strict")
    assert result == {"ok": True}
    _, result, _, _ = invoke(exe, root, "return-wrong-index", "strict-negative", 1, mode="strict")
    assert result["error"]["reason"] == "type or certificate check failed"


TYPE_ARGS_ERROR = "unsupported exchange field: typeArgs"


def int_div(type_args=None, receiver=None):
    """整数の除算の適用。type_args を与えると署名に欄 typeArgs を足す。"""
    sig = dict(arguments=[{"fixed": {"s": "integer"}}] * 2, result={"fixed": {"s": "integer"}}, resultData=None)
    if type_args is not None:
        sig["typeArgs"] = type_args
    return tag("app", symbol={"builtin": {"b": "intDiv"}}, sig=sig,
               arguments=[var(0) if receiver is None else receiver, integer(2)])


def check_type_args_rejection(exe, root):
    """証明書の応答（版 5）も署名の欄 typeArgs を断り、行の採否に回さず文書の全体を断る。"""
    root.mkdir()
    fixtures(root)
    _, initial, out, _ = invoke(exe, root, "sparse", "type-args-initial", 0)
    assert not initial["ok"]
    queries = read(out / "queries.json")
    rows = queries["queryRows"]
    assert len(rows) == 6

    def substitute(left, right, eq="refl", predicate=None):
        # 述語は束縛の変数 0 を使わないため、左右の項は結論に現れない。
        return tag("substitute", predicate=predicate or rel("le", integer(0), var(1)),
                   left=left, right=right, eq=eq, proof=scalar_proof(), mode="structural")

    def leaf(argument):
        return dict(predicate=rel("le", integer(0), argument), lemma="closed", arguments=[argument], references=[])

    def run(case, certificates, expected_exit, header=None, extra=None):
        answers = [proved(q, c) for q, c in zip(rows, certificates)]
        if extra is not None:
            answers[0].update(extra)
        index = bundle(root / (case + "-exchange"), [(queries, answers)])
        if header is not None:
            # 照合の欄を替えた応答の文書を書き直し、索引の長さとハッシュを合わせる。
            [run_] = read(index)["runs"]
            ref = run_["rounds"][0]["responses"]
            file = index.parent / ref["path"]
            write(file, dict(read(file), **header))
            run_["rounds"][0]["responses"] = artifact(index.parent, file)
            write(index, dict(version=1, runs=[run_]))
        return invoke(exe, root, "sparse", case, expected_exit, mode="recheck", answer_index=index)

    def rejected(case, certificates, header=None, extra=None, reason=TYPE_ARGS_ERROR):
        ex, result, _, certs = run(case, certificates, 1, header, extra)
        assert not result["ok"] and ex["stage"] == "failed" and ex["reason"] == reason, ex
        assert ex["nextRound"] is None and ex["rejectedCertificates"] == []
        assert not (certs / "certificates.json").exists() or \
            "typeArgs" not in (certs / "certificates.json").read_text(encoding="utf-8")

    def kept(case, certificates, accepted, header=None, extra=None, rows_rejected=False):
        ex, result, _, certs = run(case, certificates, 0 if accepted else 1, header, extra)
        assert ex["reason"] != TYPE_ARGS_ERROR, ex
        if accepted:
            assert result == {"ok": True} and ex["stage"] == "rechecked"
            assert "typeArgs" not in (certs / "certificates.json").read_text(encoding="utf-8")
        if rows_rejected:
            # 欄の無い対照は、前と同じく行ごとの不採用で落ちる（文書の全体の誤りではない）。
            assert ex["rejectedCertificates"] != [], ex
        return ex

    nonempty = [{"fixed": {"s": "integer"}}]
    # 対照: 欄の無い同じ証明書は、結論と関係しない位置の適用を持っても再検査を通る。
    plain = substitute(int_div(), int_div())
    kept("type-args-plain", [plain] * 6, True)
    # 1: substitute の左か右の適用の署名に空の列を書くと、文書の全体を断る（行の不採用ではない）。
    rejected("type-args-empty-left", [substitute(int_div([]), int_div())] * 6)
    rejected("type-args-empty-right", [substitute(int_div(), int_div([]))] * 6)
    # 2: 空でない列。拒否が無ければ、型引数の列を持つ適用が採った証明書に残る形である。
    rejected("type-args-nonempty", [substitute(int_div(nonempty), int_div(nonempty))] * 6)
    # 3: substitute 以外の位置（EqProof.trans の中間の項、Certificate.leaf と Refutation.builtin の葉）。
    trans = lambda middle: tag("trans", middle=middle, left="refl", right="refl")
    rejected("type-args-trans", [substitute(int_div(), int_div(), trans(int_div(nonempty)))] * 6)
    kept("type-args-trans-plain", [substitute(int_div(), int_div(), trans(int_div()))] * 6, True)
    builtin = lambda argument: tag("refute", proof=tag("builtin", leaf=leaf(argument),
                                                       next=scalar_proof()["refute"]["proof"]))
    for name, make in [("leaf", lambda a: tag("leaf", value=leaf(a))), ("builtin", builtin)]:
        rejected("type-args-" + name, [make(int_div([]))] * 6)
        rejected("type-args-" + name + "-nonempty", [make(int_div(nonempty))] * 6)
        kept("type-args-" + name + "-plain", [make(int_div())] * 6, False, rows_rejected=True)
    # 入れ子: 適用の引数の中の適用の署名だけに欄を書く。
    rejected("type-args-nested", [substitute(int_div(receiver=int_div(nonempty)), int_div())] * 6)
    # 4: 六行のうち一行（採らない候補の行）にだけ欄を混ぜても、文書の全体を断る。
    mixed = [plain] * 6
    mixed[3] = substitute(int_div(nonempty), int_div(nonempty))
    rejected("type-args-one-row", mixed)
    # 行の外の、読まない欄の中の欄も断る。照合の欄の誤りは、欄の拒否より先に返す。
    rejected("type-args-unread", [plain] * 6, extra=dict(note={"typeArgs": []}))
    kept("type-args-unread-plain", [plain] * 6, True, extra=dict(note={}))
    rejected("type-args-header", [plain] * 6, header=dict(note={"typeArgs": []}))
    kept("type-args-header-plain", [plain] * 6, True, header=dict(note={}))
    header_error = "response version, basis, round or query SHA-256 does not match"
    rejected("type-args-round", mixed, header=dict(round=2), reason=header_error)
    rejected("type-args-version", mixed, header=dict(version=4), reason=header_error)
    rejected("type-args-basis", mixed, header=dict(basis=dict(queries["basis"], builtinsSha256="0" * 64)),
             reason=header_error)
    rejected("type-args-digest", mixed, header=dict(queriesSha256="0" * 64), reason=header_error)
    # 頭部が正しく応答の列が読めない文書でも、欄の拒否を応答の列の復号より先に返す。
    rejected("type-args-bad-responses", [plain] * 6, header=dict(responses="bad", note={"typeArgs": []}))
    bad = kept("type-args-bad-responses-plain", [plain] * 6, False, header=dict(responses="bad"))
    assert bad["stage"] == "failed" and bad["rejectedCertificates"] == [], bad
    print("type arguments: whole proof response rejected in substitute, trans, leaf, builtin, "
          "nested, one of six rows and unread fields; header mismatch reported first and the field before "
          "the response rows", flush=True)


def check_batch_stop_boundaries(exe, root):
    """一括入口が発行した照会で、別候補の停止に許される使用数を確かめる。"""
    root.mkdir()
    write_inputs(root)
    files = [root / (role + ".json") for role in ("corpus", "builtins", "stdlib")]
    for file in files:
        data = read(file)
        selected, = [item for item in data["inputs"] if item["name"] == "return-open"]
        if file.name == "corpus.json":
            data["annotations"] = {"tailMatch": [0, 0]}
        write(file, dict(data, inputs=[selected]))

    def run(case, expected_exit, answers=None):
        directory = root / case
        directory.mkdir()
        report, queries = (directory / name for name in ("report.json", "queries"))
        cmd = [exe, *files, report]
        if answers is not None:
            cmd += ["--read-answers", answers]
        cmd += ["--write-queries", queries]
        if answers is not None:
            cmd += ["--write-certificates", directory / "certificates"]
        cmd += ["--proof-multiplier", "1", "--proof-steps", "100000"]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        assert proc.returncode == expected_exit, (case, proc.stderr, read(report))
        return read(report), queries

    initial, queries_dir = run("initial", 0)
    assert initial["preparationErrors"] == [] and initial["tailMatchAgrees"]
    [issued] = read(queries_dir / "index.json")["runs"]
    [round_] = issued["rounds"]
    queries = read(queries_dir / round_["queries"]["path"])
    rows = sorted(queries["queryRows"], key=lambda row: row["priority"])
    assert [q["priority"] for q in rows] == list(range(6))
    assert all(q["comparisonLimit"] == 73 for q in rows)
    answers = [proved(q) for q in rows]
    for used, valid in STOP_BOUNDARIES:
        answers[1] = dict(unproved(rows[1]), status="stopped", reason="comparisonStepsExhausted",
                          usedOperations=used)
        index = bundle(root / f"answers-{used}", [(queries, answers)])
        report, _ = run(f"stop-{used}", int(not valid), index)
        assert report["preparationErrors"] == [] and report["tailMatchAgrees"]
        [body] = [row for row in report["outcomes"] if row["definition"] == "fn:0"]
        exchange = body["proofExchange"]
        assert body["check"]["status"] == "accepted" and exchange["tableTrials"][0]["accepted"] is True
        assert exchange["stage"] == ("rechecked" if valid else "failed")
        assert exchange["reason"] == (None if valid else "comparisonStepsExhausted")
        [stopped] = exchange["comparisonLimitExceeded"]
        assert stopped["candidate"] == rows[1]["candidate"] and stopped["usedOperations"] == used
    print("batch comparison stops: 0, null, 71, 72, 73, 74 checked on another candidate", flush=True)


def check_batch_candidates(root):
    """The pipe obligation has one key and different premises for related and ordinary bindings."""
    sys.path.insert(0, str(ROOT / "scripts/check"))
    try:
        import formal_plan
    finally:
        sys.path.pop(0)
    root.mkdir()
    fixtures(root)
    files = [root / (role + ".json") for role in ("corpus", "builtins", "stdlib")]
    for file in files:
        data = read(file)
        mixed, = [item for item in data["inputs"] if item["name"] == "mixed"]
        if file.name == "corpus.json":
            data["annotations"] = {"tailMatch": [0, 0]}
        write(file, dict(data, inputs=[mixed]))
    work = root / "candidate-exchange"
    result = formal_plan._surface_exchange(files, work, independent=True)
    original, batch, outside = formal_plan.read_surface_exchange(files, work, independent=True)
    assert not outside and original[GROUP, "mixed"]["result"] == {"ok": True}
    assert batch["counts"] == dict(matched=3, mismatched=0, outOfScope=0, lazyRestriction=0,
                                   tailMatchNormalized=0, preparationFailure=0)
    piped, = [row["proofExchange"] for row in batch["outcomes"] if row["definition"] == "fn:2"]
    responses = piped["responses"]
    assert len(responses) == 6 and all(r["round"] == 0 and (r["path"], r["index"]) == (PIPED, 0)
                                      for r in responses)
    used, = [r for r in responses if r["status"] == "used"]
    assert used["candidate"] == dict(bindingMode="related", closeValues=True, operatorRelations=True)
    assert sum(r["status"] == "unused" for r in responses) == 5 and piped["rejectedCertificates"] == []
    assert {len(r["query"]["premises"]) for r in responses} == {8, 10}
    strict, = [run for run in result["proofRuns"] if run["entry"]["mode"] == "program"]
    assert strict["assessment"]["candidateKeyVariants"] == 1
    print("candidate replay: same key, two contexts, used=1 unused=5 rejected=0", flush=True)

    strict["assessment"]["candidateKeyVariants"] = 0
    write(work / "proof-report.json", result)
    try:
        formal_plan.read_surface_exchange(files, work, independent=True)
    except ValueError as error:
        assert "proof assessment differs from the raw exchange" in str(error), error
    else:
        raise AssertionError("read-back accepted a changed candidate count")
    print("candidate replay: read-back rejected the changed candidate count", flush=True)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with TemporaryDirectory(prefix="proof-recheck-") as tmp:
        check(exe, Path(tmp))
        check_type_args_rejection(exe, Path(tmp) / "type-args")
        check_batch_stop_boundaries(exe.with_name("surfaceCheckAll"), Path(tmp) / "batch-stop-boundaries")
        check_batch_candidates(Path(tmp) / "batch-candidates")
