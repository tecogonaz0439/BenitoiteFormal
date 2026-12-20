"""再検査が通った関数内の証明書表を、標準本体のカタログと対応付ける。"""

import argparse
import hashlib
import itertools
import json
from pathlib import Path

EXPECTED = {"fn:155": 1, "fn:175": 1, "fn:176": 3, "fn:177": 1, "fn:178": 5, "fn:202": 1,
            "fn:203": 1, "fn:217": 1, "fn:218": 1, "fn:931": 2, "fn:988": 9,
            "fn:995": 2, "fn:996": 1, "fn:997": 1, "fn:1143": 6, "fn:1164": 1,
            "fn:1177": 1, "fn:1180": 1, "fn:1181": 1, "fn:1188": 1, "fn:1189": 1,
            "fn:1199": 1, "fn:1202": 2, "fn:1203": 1}


def load(path):
    return json.loads(path.read_bytes())


def pack(catalog, capture, tables):
    original = catalog.read_bytes()
    canonical = json.loads(original)["definitions"]
    rows = load(capture)["definitions"]
    if len(rows) != len(canonical):
        raise ValueError("catalog and capture have different definition counts")
    keys = {}
    for row, definition in zip(rows, canonical):
        _, delimiter, local = row["name"].rpartition(" (")
        if not delimiter or not local.endswith(")") or local[:-1] in keys:
            raise ValueError(f"invalid capture key: {row['name']}")
        keys[local[:-1]] = definition["key"]

    bodies = {}
    for file in tables:
        for name, entries in load(file).items():
            if name in bodies:
                raise ValueError(f"duplicate certified definition: {name}")
            positions = {(tuple(e["path"]), e["index"]) for e in entries}
            if len(positions) != len(entries) or any(not path or path[0] != 1 for path, _ in positions):
                raise ValueError(f"invalid certificate position: {name}")
            bodies[name] = entries
    if {name: len(entries) for name, entries in bodies.items()} != EXPECTED:
        raise ValueError("certificate counts differ from the reviewed keys")

    dictionary = []
    codes = {}

    def pack_entry(row):
        actions = []
        for wire, group in itertools.groupby(row["actions"], key=lambda a: json.dumps(a, sort_keys=True)):
            if wire not in codes:
                codes[wire] = len(dictionary)
                dictionary.append(json.loads(wire))
            actions.append([codes[wire], sum(1 for _ in group)])
        return {**row, "actions": actions}

    packed = [dict(name=keys[key], capture=key, entries=[pack_entry(row) for row in bodies[key]])
              for key in keys if key in bodies]
    if len(packed) != len(EXPECTED):
        raise ValueError("certified definition missing from capture")
    return dict(catalogSha256=hashlib.sha256(original).hexdigest(), actions=dictionary, bodies=packed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("capture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("tables", type=Path, nargs="+")
    args = parser.parse_args()
    archive = pack(args.catalog, args.capture, args.tables)
    args.output.write_text(json.dumps(archive, ensure_ascii=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
