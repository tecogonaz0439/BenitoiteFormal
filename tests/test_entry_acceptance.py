"""Replay Rust proof answers at the original source entry and check the fixed verdicts."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import sys
import runpy
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

ROOT = formal_root()
API = runpy.run_path(str(ROOT / "exchange/desugar_export/check_at.py"))
OPTIONS = ["--proof-multiplier", "10", "--proof-steps", "100000"]
EXTRA_ACCEPTED = ("mixed-lambda-bounds", "mixed-lambda-nonconstant", "mixed-lambda-list-parameter",
                  "contravariant-open-range-forward")

def read(path):
    return json.loads(path.read_bytes())

def write(path, value):
    path.write_text(json.dumps(value) + "\n")

def ref(path, parent):
    data = path.read_bytes()
    return {"path": str(path.relative_to(parent)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}

def run(args, outfile):
    p = subprocess.run(args, capture_output=True, timeout=60)
    outfile.write_bytes(p.stdout + p.stderr)
    return p.returncode

def execute(exe, solve, case, observed, inputs, dest):
    key = case["key"]
    name = key["input"]
    dest.mkdir(parents=True)
    if inputs is None:
        return API["compare_entry_acceptance"](case, observed, None, None)
    arg = [exe, *inputs, key["group"], name]
    report = dest / "original.json"
    if case["lean"]["status"] == "rejected":
        rc = run([*arg, report], dest / "original.log")
        data = read(report) if report.is_file() else None
        print(name, rc, data["result"] if data else "no report", flush=True)
        return API["compare_entry_acceptance"](case, observed, rc, data)
    qdir = dest / "queries-1"
    rc = run([*arg, report, "--write-queries", qdir, *OPTIONS], dest / "original.log")
    if not report.is_file():
        print(name, rc, "no report", flush=True)
        return API["compare_entry_acceptance"](case, observed, rc, None)
    data = read(report)
    print(name, "initial", rc, data["result"], flush=True)
    rounds = []
    for n in (1, 2):
        if rc != 0:
            break
        entry, = read(qdir / "index.json")["runs"]
        if not entry["rounds"]:
            break
        query_ref, = entry["rounds"]
        query = qdir / query_ref["queries"]["path"]
        q = read(query)
        assert q["round"] == n and q["basis"]["key"] == key
        assert ref(query, qdir) == query_ref["queries"]
        if not q["queryRows"]:
            break
        response = dest / f"responses-{n}.json"
        solver_rc = run([solve, *inputs, query, response], dest / f"answer-{n}.log")
        if solver_rc != 0:
            return "mismatched", f"solver returned {solver_rc}"
        a = read(response)
        assert q["basis"] == a["basis"] and n == a["round"]
        assert len(q["queryRows"]) == len(a["responses"])
        assert a["queriesSha256"] == query_ref["queries"]["sha256"]
        rounds.append({"round": n, "queries": ref(query, dest), "responses": ref(response, dest)})
        index = dest / f"answers-{n}.json"
        write(index, {"version": 1, "runs": [{"basis": q["basis"], "rounds": rounds}]})
        qdir = dest / f"queries-{n+1}"
        report = dest / f"recheck-{n}.json"
        rc = run([*arg, report, "--read-answers", index, "--write-queries", qdir,
                 "--write-certificates", dest / f"certificates-{n}", *OPTIONS],
                 dest / f"recheck-{n}.log")
        if not report.is_file():
            return API["compare_entry_acceptance"](case, observed, rc, None)
        data = read(report)
        print(name, f"round {n}", dict(collections.Counter(r["status"] for r in a["responses"])),
              rc, data["result"], data["proofExchange"]["stage"], data["proofExchange"]["reason"],
              dict(collections.Counter(r.get("status", "formation") for r in data["proofExchange"]["observations"])),
              flush=True)
    if rc == 0 and (qdir / "index.json").is_file() and len(rounds) == 2:
        emitted, = read(qdir / "index.json")["runs"]
        if emitted["rounds"]:
            return "mismatched", "two-round limit exceeded"
    return API["compare_entry_acceptance"](case, observed, rc, data)

def changed_premise(exe, inputs, captured, output):
    """照会の索引とハッシュが整っていても、再計算した前提との食い違いを拒む。"""
    output.mkdir()
    query = read(captured / "queries-1/queries.json")
    response = read(captured / "responses-1.json")
    proved, = [row for row in response["responses"] if row["status"] == "proved"]
    identity = lambda row: (row["path"], row["index"], row["candidate"])
    obligation, = [row for row in query["queryRows"] if identity(row) == identity(proved)]
    equality, = [premise["eq"] for premise in obligation["premises"] if "eq" in premise]
    argument = equality["right"]["add"]["right"]["neg"]["argument"]
    assert argument == {"integer": {"value": 1}}
    argument["integer"]["value"] = 2
    queries, responses, index = (output / name for name in ("query.json", "response.json", "index.json"))
    write(queries, query)
    qref = ref(queries, output)
    response["queriesSha256"] = qref["sha256"]
    write(responses, response)
    write(index, dict(version=1, runs=[dict(basis=query["basis"], rounds=[
        dict(round=1, queries=qref, responses=ref(responses, output))])]))
    report = output / "report.json"
    rc = run([exe, *inputs, "entry-acceptance", "argument-bare", report,
              "--read-answers", index, "--write-queries", output / "queries",
              "--write-certificates", output / "certificates", *OPTIONS],
             output / "report.log")
    proof = read(report)["proofExchange"]
    assert rc == 1 and proof["stage"] == "failed"
    assert proof["reason"] == "round 1: recorded queries differ from the recalculated query document"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--surface", type=Path, default=ROOT / ".lake/build/bin/surfaceCheck")
    args = parser.parse_args()
    args.output.mkdir(parents=True)
    cases = API["prepare_entry_acceptance"](args.exports, args.output / "materials")
    required, controls = API["entry_acceptance_cases"]()
    required_keys = {case["key"]["input"] for case in required}
    result = {}
    for case, observed, inputs in cases:
        name = case["key"]["input"]
        destination = args.output / name
        result[name] = execute(args.surface, args.solver, case, observed, inputs, destination)
        if name == "argument-bare" and result[name][0] == "matched":
            changed_premise(args.surface, inputs, destination, args.output / "changed-premise")
    assert len(required_keys) == 15 and len(result) == len(required) + len(controls)
    counts = collections.Counter(result[key][0] for key in required_keys)
    print(f"entry acceptance: {dict(counts)}, {len(controls)} controls", flush=True)
    for name in EXTRA_ACCEPTED:
        key = dict(group="entry-acceptance", input=name, kind="program", name=None)
        case = dict(key=key, lean=dict(status="accepted"), comparison="matched")
        inputs = [args.exports / name / f"named-programs-{role}.json"
                  for role in ("corpus", "builtins", "stdlib")]
        result[name] = execute(args.surface, args.solver, case, dict(key=key, exportFailure=None),
                               inputs, args.output / name)
    print(f"entry acceptance variants: {sum(result[name][0] == 'matched' for name in EXTRA_ACCEPTED)}"
          f" of {len(EXTRA_ACCEPTED)} accepted", flush=True)
    write(args.output / "result.json", result)
    assert all(outcome != "mismatched" for outcome, _ in result.values()), result


if __name__ == "__main__":
    main()
