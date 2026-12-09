"""実入口の判定と証明書の問い合わせを固定した期待で検査する。"""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from certificate_scan_inputs import GROUP, integer, rel, tag, var, write_inputs

FORMAL = Path(__file__).resolve().parents[1]
GENERATOR = FORMAL / "Benitoite/Release/Refinement/Surface/generate_certificate_scan.py"
EXECUTABLE = FORMAL / ".lake/build/bin/surfaceCheck"


def check_generation(root):
    command = [sys.executable, "-B"]
    subprocess.run([*command, str(GENERATOR), "--check"], check=True, timeout=60)
    print("certificate scan generation: matches both generated Lean files", flush=True)
    scratch = root / "generation"
    scratch.mkdir()
    for stem in ("CheckSubtyping", "CheckNoRangeClauses", "CheckOpen", "CheckInfer",
                 "CheckOpenInfer", "CheckInferCertificates", "CheckArguments", "CheckOpenArguments",
                 "CheckInterpolation", "CheckOpenInterpolation"):
        shutil.copyfile(GENERATOR.with_name(f"{stem}.lean"), scratch / f"{stem}.lean")
    generator = scratch / GENERATOR.name
    shutil.copyfile(GENERATOR, generator)
    infer = scratch / "CheckInfer.lean"
    source = infer.read_text()
    anchor = "if LeCertificate.checkAs q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab then .ok (b, [])"
    assert source.count(anchor) == 1
    infer.write_text(source.replace(anchor, anchor.replace("then .ok", "then  .ok")))
    stale = subprocess.run([*command, str(generator), "--check"], text=True, capture_output=True, timeout=60)
    assert stale.returncode == 1 and "expected 1 matches, found 0" in stale.stderr
    assert "a b ab then .ok" in stale.stderr
    print("certificate scan generation: changed join rule rejected by replacement count", flush=True)


def check(root):
    write_inputs(root)
    documents = [root / f"{name}.json" for name in ("corpus", "builtins", "stdlib")]
    hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in documents]
    order = [
        ("related", True, True), ("related", False, True), ("ordinary", True, True),
        ("related", True, False), ("related", False, False), ("ordinary", True, False),
    ]

    def run(name, *, comparison=True, exit_code=0, steps=100000, mult=10):
        report = root / f"final-{name}.json"
        query_dir = root / f"final-{name}"
        argv = [str(EXECUTABLE), *map(str, documents), GROUP, name, str(report)]
        if comparison:
            argv += ["--write-queries", str(query_dir),
                     "--proof-multiplier", str(mult)]
            if steps is not None:
                argv += ["--proof-steps", str(steps)]
        start = time.monotonic()
        p = subprocess.run(argv, text=True, capture_output=True, timeout=60)
        assert p.returncode == exit_code, (name, p.returncode, p.stderr, p.stdout[:2000])
        r = json.loads(report.read_text())
        verdict = r["result"]
        if not comparison:
            print(f"{name}: exit={p.returncode} strict={verdict} real={time.monotonic()-start:.2f}s", flush=True)
            return verdict
        exchange = r["proofExchange"]
        assert exchange["stage"] == ("failed" if exit_code else "collected"), exchange
        query = query_dir / "queries.json"
        payload = query.read_bytes()
        doc = json.loads(payload)
        assert set(doc) == {"version", "basis", "round", "queryRows"}
        assert (doc["version"], doc["round"]) == (1, 1)
        basis = doc["basis"]
        assert basis == exchange["basis"]
        assert basis["key"] == dict(group=GROUP, input=name, kind="program", name=None)
        assert basis["entry"] == dict(mode="program", target=None, variant="original")
        assert [basis[field] for field in ("corpusSha256", "builtinsSha256", "stdlibSha256")] == hashes
        expected_budget = dict(value=4096, source="leanDefault") if steps is None else dict(value=steps, source="--proof-steps")
        assert basis["proofSteps"] == expected_budget
        assert basis["proofMultiplier"] == mult
        index = json.loads((query_dir / "index.json").read_text())
        assert index == {"version": 1, "runs": [{"basis": basis, "rounds": [{"round": 1,
            "queries": {"path": "queries.json", "bytes": len(payload),
                        "sha256": hashlib.sha256(payload).hexdigest()}}]}]}
        rs = doc["queryRows"]
        for q in rs:
            assert set(q) == {"path", "index", "premises", "goal", "sorts", "candidate",
                "priority", "dependsOn", "productionLimit", "comparisonLimit"}
            assert list(q["candidate"][k] for k in ("bindingMode", "closeValues", "operatorRelations")) == list(
                order[q["priority"]])
            assert q["comparisonLimit"] == min(q["productionLimit"] * mult, 2**64-1)
        print(f"{name}: exit={p.returncode} strict={verdict} rows={len(rs)}"
              f" real={time.monotonic()-start:.2f}s", flush=True)
        return verdict, rs, exchange["observations"]

    return_goal = {"le":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}}
    return_premises = [
        {"le":{"left":{"integer":{"value":-9223372036854775808}},"right":{"var":{"index":0}}}},
        {"le":{"left":{"var":{"index":0}},"right":{"integer":{"value":9223372036854775807}}}},
        {"lt":{"left":{"integer":{"value":0}},"right":{"var":{"index":0}}}},
    ]
    keys = [[0,0,1,0], [0,0,1,1,0], [0,0,1,1,1,0,0],
            [0,1,1,0,0], [0,2,1,0,0], [1,0,1,0,0,0]]
    verdict, rows, observations = run("multi")
    assert not verdict["ok"] and len(rows) == 36 and len(observations) == 36
    for priority in range(6):
        cs = [q for q in rows if q["priority"] == priority]
        assert [q["path"] for q in cs] == keys
        assert len({(tuple(q["path"]),q["index"]) for q in cs}) == 6
        assert [q["productionLimit"] for q in cs] == [17,17,17,100000,100000,100000]
        assert [len(q["dependsOn"]) for q in cs] == [0,1,2,0,0,0]
        for i in range(1,3):
            assert [k["path"] for k in cs[i]["dependsOn"]] == keys[:i]
            assert all(k["index"] == 0 and k["candidate"] == cs[i]["candidate"] for k in cs[i]["dependsOn"])
    print("multi: first candidate 6 keys, dependencies 0/1/2, ordinary/open definitions and implementation verified", flush=True)

    for name, limit in [("return",100000),("return-open",73)]:
        verdict, rows, observations = run(name)
        assert not verdict["ok"] and len(rows) == 6 and len(observations) == 6
        for q in rows:
            assert (q["path"],q["index"]) == ([0,0,1,0,0],0)
            assert (q["premises"],q["goal"],q["sorts"]) == (return_premises,return_goal,["integer"])
            assert q["productionLimit"] == limit
        print(f"{name}: ordered premises=3 sort=integer explicit/inherited limit={limit}", flush=True)

    verdict, rows, observations = run("record")
    assert not verdict["ok"] and len(rows) == 6
    for q in rows:
        assert (q["path"],q["index"]) == ([0,0,1,0,0],0)
        assert q["sorts"] == ["integer"] * 4
        # Γ in a record has the two evaluated field values before the two arguments.
        # The related candidate adds equality for the two evaluated values.
        expected_premises = []
        for i in range(4):
            value = lambda n: {"var":{"index":n}}
            expected_premises.extend([
                {"le":{"left":{"integer":{"value":-9223372036854775808}},"right":value(i)}},
                {"le":{"left":value(i),"right":{"integer":{"value":9223372036854775807}}}},
                {"lt":{"left":{"integer":{"value":0}},"right":value(i)}},
            ])
            if i < 2 and q["candidate"]["bindingMode"] == "related":
                expected_premises.append({"eq":{"left":value(i),"right":value(i+2)}})
        assert q["premises"] == expected_premises
        goal = q["goal"]["and"]
        for field, index in [(goal["left"],0),(goal["right"]["and"]["left"],1)]:
            projection = field["lt"]["right"]["field"]
            assert projection["ref"] == dict(constructor="R",owner="R",position=index,result="integer")
            assert projection["receiver"]["dataValue"] == dict(constructor="R",fields=[
                {"var":{"index":1}},{"var":{"index":0}}])
        assert goal["right"]["and"]["right"] == "truth"
    print("record: same key, related=14 / ordinary=12 exact premises, four slots, both projections", flush=True)

    verdict, rows, observations = run("list")
    assert not verdict["ok"] and len(rows) == 6
    assert {o["status"] for o in observations} == {"required", "internal"}
    assert {(tuple(o["query"]["path"]),o["query"]["index"]) for o in observations} == {
       ((0,1,1,0,0,1,0,0),0),((0,1,1,0,0,1,0,2),1)}
    assert all(q["goal"] == return_goal and q["premises"] == return_premises for q in rows)
    print("list: value at slot 0 requires proof; type at slot 1 uses an internal proof", flush=True)

    verdict, rows, observations = run("spread")
    assert not verdict["ok"] and len(rows) == 6 and len(observations) == 18
    for o in observations:
        q = o["query"]
        # The two singleton pieces are evaluated around xs. The second call
        # additionally binds the first call's result at value slot 0.
        slots = {
            (22, 1): [0, 2, 3],
            (23, 1): [1, 3, 4],
            (23, 3): [2, 4, 5],
        }[tuple(q["path"][-2:])]
        facts = [
            p
            for i in slots
            for p in [rel("le", integer(-9223372036854775808), var(i)),
                      rel("le", var(i), integer(9223372036854775807))]
        ]
        if q["path"] == [0,1,1,0,22,1]:
            assert o["status"] == "required" and q["dependsOn"] == []
            assert q["goal"] == rel("eq", tag("measure", operation="listLength",
                argument=tag("listValue", elements=[var(2)])), integer(1))
            assert q["premises"] == facts
        else:
            assert q["path"] in ([0,1,1,0,23,1],[0,1,1,0,23,3]) and o["status"] == "internal"
            assert q["dependsOn"] == [{"path":[0,1,1,0,22,1],"index":0,"candidate":q["candidate"]}]
            def length_one(slot):
                return rel("eq", tag("measure", operation="listLength", argument=var(slot)), integer(1))
            # The inclusion rule adds self at slot 0, with the introduced
            # predicate and the source type's own predicate.
            assumptions = [length_one(0)] if q["path"][-1] == 1 else [
                length_one(0), length_one(0), length_one(1)]
            assert q["goal"] == length_one(0)
            assert q["premises"] == [*assumptions, *facts]
    print("spread: prefix is required, both suffix occurrences are internal and depend on prefix", flush=True)

    verdict, rows, observations = run("auto")
    assert verdict["ok"] and len(rows) == 0 and len(observations) == 6
    assert all(o["status"] == "internal" and o["query"]["sorts"] == [] for o in observations)
    verdict, rows, observations = run("formation",exit_code=1)
    assert not verdict["ok"] and len(rows) == 0 and len(observations) == 6
    assert all(o["stage"] == "formation" for o in observations)

    for name, accepted in [("return-proof", True), ("return-proof-open", True),
                           ("return-wrong-index", False), ("return-wrong-path", False),
                           ("return-wrong-index-open", False)]:
        verdict = run(name,comparison=False,exit_code=0 if accepted else 1)
        assert verdict["ok"] == accepted
        if not accepted:
            assert verdict["error"] == {"path":[0,0,1],"reason":"type or certificate check failed"}
    verdict, rows, observations = run("saturation", steps=2**64-1)
    assert not verdict["ok"] and len(rows) == len(observations) == 6
    for row in rows:
        assert row["productionLimit"] == row["comparisonLimit"] == 2**64-1
    for observation in observations:
        assert observation["comparisonLimitUnclamped"] == 184467440737095516150
        assert observation["comparisonLimit"] == 18446744073709551615
    print(f"saturation: product={observations[0]['comparisonLimitUnclamped']}, "
          f"comparisonLimit={observations[0]['comparisonLimit']}", flush=True)
    verdict, rows, observations = run("lean-default", steps=None)
    assert not verdict["ok"] and len(rows) == 6
    assert all((row["productionLimit"],row["comparisonLimit"]) == (4096,40960) for row in rows)
    assert all("comparisonLimitUnclamped" not in o for o in observations)

    join_key = [0, 1, 1, 0, 0, 0, 3]
    branch_key = [0, 1, 1, 0, 0, 0, 1, 0]
    argument_key = [0, 1, 1, 0, 1]
    verdict, rows, observations = run("join-reverse")
    assert verdict["ok"] and rows == [] and observations == []
    verdict, rows, observations = run("join-reverse-negative")
    assert not verdict["ok"] and len(rows) == len(observations) == 6
    for q in rows:
        assert (q["path"], q["index"], q["goal"], q["dependsOn"]) == (argument_key, 0, return_goal, [])
        # The chosen Integer has the declared bounds, while the positive
        # refinement belongs only to y at slot 1.
        assert q["premises"][:2] == return_premises[:2] and return_premises[2] not in q["premises"]
    verdict, rows, observations = run("join-pending")
    assert not verdict["ok"] and len(rows) == 18 and len(observations) == 24
    for priority in range(6):
        candidate_rows = [q for q in rows if q["priority"] == priority]
        assert [q["path"] for q in candidate_rows] == [join_key, branch_key, argument_key]
        join, branch, arg = candidate_rows
        assert (join["index"], join["goal"], join["dependsOn"]) == (0, return_goal, [])
        assert branch["goal"] == rel("le", integer(0), var(1))
        assert arg["goal"] == rel("le", integer(-1), var(0))
        dependency = [{"path": join_key, "index": 0, "candidate": arg["candidate"]}]
        assert branch["dependsOn"] == arg["dependsOn"] == dependency
    print("join: strict reversal accepted, open argument rejected, pending join precedes argument", flush=True)

    prefix = [str(EXECUTABLE), *map(str, documents), GROUP, "return", str(root/"bad-cli.json")]
    query_args = ["--write-queries", str(root/"bad-cli"), "--proof-multiplier"]
    invalid = [
        ["--write-queries"],
        query_args + ["0"],
        query_args + ["10","--proof-steps","18446744073709551616"],
        ["fn:0"] + query_args + ["10"],
    ]
    for suffix in invalid:
        p = subprocess.run(prefix+suffix, text=True, capture_output=True, timeout=60)
        assert p.returncode == 2 and not (root/"bad-cli.json").exists(), (suffix,p)
    print("query CLI: invalid argument forms rejected=4", flush=True)
    print("all expected query collection and strict-entry outcomes reached", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="benitoite-certificate-scan-") as directory:
        root = Path(directory)
        check_generation(root)
        check(root)
