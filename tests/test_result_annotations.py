"""Rust の書き出しにある篩と矛盾する値または注釈を Lean の実入口で拒否する。"""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys


RETURNED = ("last", "expr", "returnE", "inner")
MATCH = (*RETURNED, "matchE")
CONSTRUCTOR = (*RETURNED, "conCall")
GENERATOR = ("lastDiscard", "expr", "record")
INTEGER = ("literal", "value", "integer", "value")
EQUAL_RIGHT = ("refined", "predicate", "eq", "right", "integer", "value")
STRING = {"base": {"name": "String"}}
WITH_MATCH = ("last", "expr", "withE", "body", *MATCH)
LAMBDA_WITH_MATCH = (*RETURNED, "call", "args", 1, "lam", "body", "last", "expr", "withE", "body",
                     "last", "expr", "matchE")
NESTED_LAMBDA_MATCH = (*RETURNED, "call", "args", 2, "lam", "body", "last", "expr", "withE", "body",
                       "last", "expr", "withE", "body", "bind", "rest", "last", "expr", "matchE")


def from_list_bound(size):
    def measure(operation, index):
        return {"measure": {"operation": operation, "argument": {"var": {"index": index}}}}

    return {"le": {"left": measure(size, 0), "right": measure("listLength", 1)}}

# 各行の最初の位置に篩が出たことを確かめ、次の位置だけを変更する。生成器の
# レコードと集合・辞書の束縛は直後に利用しないので、使う側の型から拒否することはない。
CASES = [
    ("match-result", (*MATCH, "ret"),
     (*MATCH, "arms", 1, "mk", "body", "last", "expr", *INTEGER), 1, 2),
    ("tail-match-result", None, ("last", "expr", "matchE", "ret"),
     STRING, {"refined": {"base": STRING, "predicate": "falsity"}}),
    ("shadow-binding", ("bind", "ty"),
     ("bind", "ty", "refined", "predicate", "eq", "right", "add", "right", "integer", "value"), 1, 2),
    ("result-constructor", (*CONSTRUCTOR, "tys", 0), (*CONSTRUCTOR, "args", 0, *INTEGER), 1, 2),
    ("pair-constructor", (*CONSTRUCTOR, "tys", 0), (*CONSTRUCTOR, "args", 0, *INTEGER), 1, 2),
    ("generator-record", (*GENERATOR, "tys", 0), (*GENERATOR, "tys", 0, *EQUAL_RIGHT), 1, 2),
    ("set-binding", ("lastBind", "ty"), ("lastBind", "ty", "refined", "predicate"),
     from_list_bound("setSize"), "falsity"),
    ("map-binding", ("lastBind", "ty"), ("lastBind", "ty", "refined", "predicate"),
     from_list_bound("mapSize"), "falsity"),
    ("with-result", (*WITH_MATCH, "ret"),
     (*WITH_MATCH, "ret", "refined", "predicate", "eq", "right", "var", "index"), 2, 1),
    ("with-exiting-match", None, ("last", "expr", "withE", "body", "last", "expr", "matchE", "ret"),
     {"base": {"name": "Integer"}}, {"base": {"name": "Unit"}}),
    # 結果型を書かないラムダの推論した結果型は引数 m を読む。with の局所 scoped の分だけずらした
    # 番号 2 を受理し、ずらさない番号 1（scoped を指す）を拒否する。
    ("lambda-dependent-with", (*LAMBDA_WITH_MATCH, "ret"),
     (*LAMBDA_WITH_MATCH, "arms", 0, "mk", "body", "last", "expr", "returnE", "ret",
      "refined", "predicate", "eq", "right", "var", "index"), 2, 1),
    # 推論のラムダの中に結果型を宣言したラムダを置く。外側の腕は with の局所 2 個と内側のラムダの束縛の分
    # だけずらした番号 4（m）を受理し、番号 3（scoped を指す）を拒否する。
    ("lambda-nested-declared", (*NESTED_LAMBDA_MATCH, "ret"),
     (*NESTED_LAMBDA_MATCH, "arms", 1, "mk", "body", "last", "expr", "returnE", "ret",
      "refined", "predicate", "eq", "right", "var", "index"), 4, 3),
]


def at(value, path):
    for field in path:
        value = value[field]
    return value


def body(document, name):
    [item] = [row for row in document["inputs"] if (row["group"], row["name"]) == ("golden", name)]
    [fixture] = [row for row in item["definitions"] if row["name"].startswith("fixture (")]
    assert item["excluded"] == []
    return fixture["scope"]["inScope"]["surface"]["body"]


def run(executable, corpus, tables, name, report, expected_exit):
    process = subprocess.run(
        [executable, corpus, *tables, "golden", name, report],
        capture_output=True, text=True, timeout=60,
    )
    assert process.returncode == expected_exit, (name, process.stderr, process.stdout)
    result = json.loads(report.read_bytes())["result"]
    if expected_exit == 0:
        assert result == {"ok": True}, (name, result)
    else:
        assert result == {"ok": False, "error": {
            "path": [0, 0, 1], "reason": "type or certificate check failed",
        }}, (name, result)


def check(executable, exports, work):
    corpus, *tables = [exports / f"annotation-rejections-{kind}.json"
                      for kind in ("corpus", "builtins", "stdlib")]
    document = json.loads(corpus.read_bytes())
    for name, annotation, path, original, bad in CASES:
        source = body(document, name)
        if annotation is not None:
            typed = at(source, annotation)
            assert "refined" in typed, (name, typed)
        run(executable, corpus, tables, name, work / f"{name}-original.json", 0)

        changed = deepcopy(document)
        dst = at(body(changed, name), path[:-1])
        assert dst[path[-1]] == original, (name, dst)
        dst[path[-1]] = bad
        modified = work / f"{name}-corpus.json"
        modified.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
        run(executable, modified, tables, name, work / f"{name}-rejected.json", 1)
        print(f"{name}: 書き出しの原本を受理、注釈と値が食い違う対照を拒否")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="result-annotations-") as temp:
        check(Path(sys.argv[1]), Path(sys.argv[2]), Path(temp))
