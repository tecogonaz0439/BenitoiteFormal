#!/usr/bin/env python3
"""形式化の証拠の指紋と、処理系に置いた共有入力の写しを照合する。"""

import argparse
import sys

from formal_interval import digest
from formal_plan import _file, _read, _repository_artifact
from repo_roots import resolve_roots


def evidence(roots):
    source = roots.formal / "scripts/check/fixtures/formal-surface-expectations.json"
    count, failures = 0, 0
    for row in _read(source):
        for ref in row["evidence"]:
            repo = ref["repo"]
            entry = _repository_artifact(ref, repo)
            name = entry["path"]
            count += 1
            try:
                path = _file(roots.path(repo), name)
                actual = f"{path.stat().st_size} bytes, SHA-256 {digest(path)}"
            except (OSError, ValueError) as error:
                actual = str(error)
            expected = f"{entry['bytes']} bytes, SHA-256 {entry['sha256']}"
            if expected != actual:
                print(f"{repo}:{name}: expected {expected}; actual {actual}", file=sys.stderr)
                failures += 1
    if not count:
        raise ValueError("no surface expectation evidence")
    print(f"surface expectation evidence: {count} references checked, {failures} mismatched")
    return int(bool(failures))


def shared(roots):
    source = roots.processor / "crates/benitoite-cli/formal-shared/manifest.json"
    entries = _read(source)["files"]
    if not isinstance(entries, list) or not entries:
        raise ValueError("no shared input copies in manifest")
    failures = 0
    for entry in entries:
        original = _file(roots.formal, entry["formal"])
        copy = _file(roots.processor, entry["processor"])
        if original.read_bytes() != copy.read_bytes():
            print(f"formal:{entry['formal']} and processor:{entry['processor']}: copies differ", file=sys.stderr)
            failures += 1
    print(f"shared inputs: {len(entries)} pairs checked, {failures} mismatched")
    return int(bool(failures))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=("evidence", "shared"))
    args = parser.parse_args()
    try:
        return {"evidence": evidence, "shared": shared}[args.check](resolve_roots())
    except (KeyError, OSError, TypeError, ValueError) as error:
        print(f"repository inputs: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
