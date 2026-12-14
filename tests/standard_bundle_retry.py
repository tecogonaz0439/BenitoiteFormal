"""束 1・3・4 の停止した 4 照会（束 1 が 4、束 3・4 は 0）から、元の上限で再検査する資料を作る。"""

import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

BUNDLE_COUNTS = {1: 4, 3: 0, 4: 0}
SEARCH_LIMIT = 250_000


def key(row):
    return tuple(row["path"]), row["index"], row["priority"]


def read_rows(rows):
    by_key = {key(row): row for row in rows}
    if len(by_key) != len(rows):
        raise ValueError("duplicate query or response key")
    return by_key


def check_actions(actions):
    """検査段の操作と、その段で作った ticket の処分を元の順で採る。"""
    started = False
    original_next = 0
    check_next = 0
    live = {}
    result = []
    for action in actions:
        [(tag, value)] = action.items()
        if tag == "work":
            if value["phase"] == "checkCertificate":
                started = True
                result.append(action)
            elif started:
                raise ValueError("a different work phase follows certificate checking")
        elif tag == "create":
            cleanup = value["cleanup"]
            if started:
                live[original_next] = (cleanup, check_next)
                check_next += 1
                result.append(action)
            else:
                live[original_next] = (cleanup, None)
            original_next += 1
        elif tag == "destroy":
            index, cleanup = value["ticket"]
            expected, local = live.pop(index)
            if cleanup != expected:
                raise ValueError("ticket cleanup differs from its creation")
            if local is not None:
                result.append({"destroy": {"ticket": [local, cleanup]}})
        else:
            raise ValueError(f"unknown action: {tag}")
    if not started or live:
        raise ValueError("missing check phase or tickets still live")
    return result


def solve(solver, path):
    proc = subprocess.run([solver, path], capture_output=True, check=True, timeout=560)
    return read_rows(json.loads(proc.stdout)["rows"])


def retry(bundle, solver, query_file, output):
    query = json.loads(query_file.read_bytes())
    queries = read_rows(query["queryRows"])
    original = solve(solver, query_file)
    if list(queries) != list(original):
        raise ValueError("Rust responses differ from the requested keys or order")
    for k, row in queries.items():
        if row["candidate"] != original[k]["candidate"]:
            raise ValueError("Rust response candidate differs from the query")
    selected = {k: {**row, "comparisonLimit": SEARCH_LIMIT} for k, row in queries.items()
                if row["priority"] == 0 and original[k]["status"] == "stopped"}
    if len(selected) != BUNDLE_COUNTS[bundle]:
        raise ValueError(f"bundle {bundle}: expected {BUNDLE_COUNTS[bundle]} stops, got {len(selected)}")
    if any(queries[k]["comparisonLimit"] != 40_960 for k in selected):
        raise ValueError("unexpected original comparison limit")
    with TemporaryDirectory(prefix="standard-bundle-retry-") as tmp:
        path = Path(tmp) / "query.json"
        path.write_text(json.dumps({**query, "queryRows": list(selected.values())}))
        retried = solve(solver, path)
    if list(selected) != list(retried):
        raise ValueError("separate search responses differ from the requested keys or order")
    for k, row in retried.items():
        if (row["candidate"] != selected[k]["candidate"] or row["status"] != "proved" or
                not 40_960 < row["usedOperations"] <= SEARCH_LIMIT or
                row["usedOperations"] != len(row["actions"]) or row["certificate"] is None):
            raise ValueError(f"unexpected separate search response for {k}")
        actions = check_actions(row["actions"])
        if not 0 < len(actions) <= queries[k]["comparisonLimit"]:
            raise ValueError(f"check trace exceeds the original comparison limit for {k}")
        old = original[k]
        old["boundedCheck"] = dict(certificate=row["certificate"], actions=actions,
                                   usedOperations=len(actions))
        print(bundle, query["deferred"][k[0][1]], k[0], k[1], row["usedOperations"], len(actions))
    output.write_text(json.dumps({"rows": list(original.values())}, separators=(",", ":")))


def self_test():
    search = {"work": {"phase": "search", "op": "node"}}
    check = {"work": {"phase": "checkCertificate", "op": "node"}}
    create = {"create": {"cleanup": "node"}}
    other_create = {"create": {"cleanup": "key"}}
    destroy_search = {"destroy": {"ticket": [0, "key"]}}
    destroy_check = {"destroy": {"ticket": [1, "node"]}}
    actions = [search, other_create, check, create, destroy_search, destroy_check]
    if check_actions(actions) != [check, create, {"destroy": {"ticket": [0, "node"]}}]:
        raise AssertionError("certificate check trace differs")
    for bad, message in (
        ([check, search], "different work phase"),
        (actions[:-1], "tickets still live"),
        (actions[:-1] + [{"destroy": {"ticket": [1, "key"]}}], "ticket cleanup differs"),
        ([search], "missing check phase"),
    ):
        try:
            check_actions(bad)
        except ValueError as error:
            if message not in str(error):
                raise
        else:
            raise AssertionError(f"accepted an invalid action trace: {message}")
    print("certificate action extraction: 1 positive and 4 negative cases passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("bundle", type=int, choices=BUNDLE_COUNTS, nargs="?")
    parser.add_argument("solver", type=Path, nargs="?")
    parser.add_argument("query", type=Path, nargs="?")
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    paths = (args.solver, args.query, args.output)
    if args.self_test and args.bundle is None:
        self_test()
    elif not args.self_test and args.bundle is not None and all(paths):
        retry(args.bundle, args.solver.resolve(), args.query, args.output)
    else:
        parser.error("supply either --self-test or bundle, solver, query and output")


if __name__ == "__main__":
    main()
