"""Compare the resource-trace-v1 corpus and reject independent mutations."""

import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


CASES = {"file-reader": 4, "file-writer": 7, "http-exchange": 4}
# Expected refusal layer and row are fixed independently of the recorded data.
MUTATIONS = [
    ("version", "file-reader", ("version",), "resource-trace-v0", 2, "unsupported resource trace version"),
    ("empty", "file-reader", ("rows",), [], 1, "empty trace"),
    ("missing-event", "file-reader", ("rows", 0, "event"), None, 2, "expected precisely"),
    ("sequence", "file-reader", ("rows", 1, "seq"), 0, 1, "row 1:"),
    ("issued-id", "file-reader", ("rows", 0, "result", "detail"), 1, 1, "row 0:"),
    ("issued-again", "file-reader", ("rows", 1, "id"), 1, 1, "row 1: unknown resource ID"),
    ("before", "file-reader", ("rows", 2, "before", "closed"), False, 1, "row 2:"),
    ("kind", "file-reader", ("rows", 1, "kind"), "automatic", 1, "row 1:"),
    ("drop-explicit", "file-reader", ("rows", 2, "event"), "none", 1, "row 2:"),
    ("invent-automatic", "file-reader", ("rows", 3, "event"), "release", 1, "row 3:"),
    ("second-release", "file-reader", ("rows", 3, "releaseStarted"), True, 1, "row 3:"),
    ("target", "file-reader", ("rows", 0, "targets"), ["other.txt"], 1, "row 0:"),
    ("release-kind", "file-reader", ("rows", 3, "key"), "File.Handle", 1, "row 3:"),
    ("lost-writer-failure", "file-writer", ("rows", 0, "after", "failure"), None, 1, "row 0:"),
    ("changed-writer-failure", "file-writer", ("rows", 1, "result", "detail"), "new failure", 1, "row 1:"),
    ("close-lost-writer-failure", "file-writer", ("rows", 4, "result", "detail"), "new failure", 1, "row 4:"),
    ("flush-omitted-release", "file-writer", ("rows", 6, "releaseStarted"), False, 1, "row 6:"),
    ("writer-wrong-target", "file-writer", ("rows", 2, "targets"), ["readonly"], 1, "row 2:"),
    ("http-phase", "http-exchange", ("rows", 0, "after", "responded"), False, 1, "row 0:"),
    ("http-request", "http-exchange", ("rows", 0, "after", "request", "path"), "/other", 1, "row 0:"),
    ("wrong-second-response", "http-exchange", ("rows", 1, "result", "detail"), "releasedExchangeUsed", 1, "row 1:"),
    ("wrong-released-response", "http-exchange", ("rows", 3, "result", "detail"), "responseSentTwice", 1, "row 3:"),
]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--traces", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    parser.add_argument("reader", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.reader
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("supply the Lean reader command after --")

    traces = args.traces.resolve()
    with tempfile.TemporaryDirectory(prefix="resource-trace-") as directory:
        paths = {}
        inputs = {}
        expected = {}
        root = Path(directory)
        for name, rows in CASES.items():
            path = traces / f"{name}.json"
            paths[name] = path
            inputs[name] = json.loads(path.read_text(encoding="utf-8"))
            expected[path] = (0, name, rows)
        for name, source, components, value, code, message in MUTATIONS:
            altered = copy.deepcopy(inputs[source])
            parent = altered
            for component in components[:-1]:
                parent = parent[component]
            key = components[-1]
            if name == "missing-event":
                del parent[key]
            else:
                parent[key] = value
            path = root / f"{name}.json"
            path.write_text(json.dumps(altered), encoding="utf-8")
            expected[path] = (code, message, 0)
        duplicate = root / "duplicate-version.json"
        duplicate.write_text(
            '{"version":"resource-trace-v0",' + paths["file-reader"].read_text(encoding="utf-8")[1:],
            encoding="utf-8",
        )
        expected[duplicate] = (2, "duplicate JSON field: version", 0)

        proc = subprocess.run(
            [*command, *map(str, expected)], capture_output=True, text=True, check=False,
        )
        require(proc.returncode == 2, f"Lean reader exit {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
        observed = [json.loads(line) for line in proc.stdout.splitlines()]
        require(len(observed) == len(expected), f"wrong report count: {proc.stdout}")
        for (path, (code, message, rows)), report in zip(expected.items(), observed):
            require(report["path"] == str(path), f"misordered report for {path}")
            require(report["code"] == code, f"{path.name}: unexpected report {report}")
            require(report["rows"] == rows, f"{path.name}: unexpected row count {report}")
            if code == 0:
                require(report["message"] == message, f"{path.name}: unexpected case {report}")
            else:
                require(message in report["message"], f"{path.name}: unexpected rejection {report}")
        if args.report:
            evidence = [{
                **report,
                "path": path.name,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            } for path, report in zip(expected, observed)]
            args.report.write_text(json.dumps({
                "version": "resource-trace-v1", "readerExit": proc.returncode, "cases": evidence,
            }, indent=2) + "\n", encoding="utf-8")
        print(f"{len(CASES)} traces, {sum(CASES.values())} rows accepted; "
              f"{len(MUTATIONS) + 1} mutations rejected")
        if proc.stderr:
            print(proc.stderr, end="")


if __name__ == "__main__":
    main()
