"""型検査済みの採取資料と Lean の正規鍵から新版の標準表を生成する。"""
import argparse
import hashlib
import json
from pathlib import Path


def index(rows, field):
    result = {row[field]: row for row in rows}
    if len(result) != len(rows):
        raise ValueError(f"duplicate catalog key in {field}")
    return result


def make_catalog(capture, bodies, keys, input_bodies=None):
    table = capture["table"]
    # この登録はカタログでは公開の名前を使い、正規名の準備で内部名へ写す。
    primitives = [[local, "Map.replaceValues" if name == "%Map.replaceValues" else name]
                  for local, name in keys["primitives"]]
    names = dict(primitives + keys["effects"])
    data = index(keys["data"], "source")
    by_local = index(table["dataDecls"], "name")
    declarations = []
    for row in capture["bindings"]:
        local, source, kind = (row[k] for k in ("local", "source", "kind"))
        public = source.removeprefix("Benitoite.")
        if kind == "data":
            key = data[source]["key"]
            actual = by_local[local]["ctors"]
            expected = data[source]["constructors"]
            if len(actual) != len(expected):
                raise ValueError(f"constructor count mismatch: {source}")
            for ctor, name in zip(actual, expected):
                names[ctor["name"]] = name
        elif kind == "constructor":
            continue  # 所有者の宣言から後で同じ鍵を読む。
        elif kind == "accessor":
            owner, _, ordinal = source.partition("#accessor/")
            slot, key = data[owner]["accessors"][int(ordinal)]
            if slot != int(ordinal):
                raise ValueError(f"accessor order mismatch: {source}")
        elif kind == "method":
            owner, _, _ = public.partition("#method/")
            key = f"{owner}.{row['label']}"
        elif local in names:
            key = names[local]
        elif kind == "function" and f"%{public}.refined" in keys["coreNames"]:
            key = f"%{public}.refined"
        elif kind == "function" and public in keys["coreNames"]:
            key = public
        else:
            if kind in ("class", "effect", "operation", "effectAlias"):
                key = public
            else:
                key = source if row["public"] else f"stdlib:{source}"
        names[local] = key
        declarations.append(dict(kind=kind, source=source, key=key))
    for row in capture["bindings"]:
        if row["kind"] == "constructor":
            declarations.append(dict(kind="constructor", source=row["source"], key=names[row["local"]]))
    implementations = []
    impl_names = set()
    for row in capture["implementations"]:
        cls = names[row["class"]]
        display = row["display"]
        _, token, target = display.partition("[")
        if token != "[" or not target.endswith("]"):
            raise ValueError(f"missing implementation target in {display}")
        old_show_targets = {"Integer", "Float", "Integer8", "Integer16", "Integer32",
                            "UnsignedInteger16", "UnsignedInteger32", "UnsignedInteger64",
                            "Float32", "Decimal", "Byte"}
        if (cls == "Trait.Show" and target[:-1] in old_show_targets
                or cls in ("Trait.Semigroup", "Trait.Monoid") and target == "String]"):
            key = f"{cls}.{target[:-1]}"
        else:
            key = f"stdlib:{row['module']}.{cls}[{target}"
        if key in impl_names:
            raise ValueError(f"duplicate implementation: {key}")
        impl_names.add(key)
        names[row["local"]] = key
        if len(row["methods"]) != len(row["members"]):
            raise ValueError(f"method count mismatch: {key}")
        methods = []
        for method, member in zip(row["methods"], row["members"]):
            declaration = names[method]
            member_key = f"{key}.{declaration.rsplit('.', 1)[1]}"
            names[member] = member_key
            methods.append([declaration, member_key])
        supers = [[names[parent], f"{key}.super.{names[parent].rsplit('.', 1)[1]}"]
                  for parent in row["supers"]]
        implementations.append(dict(key=key, source=display, module=row["module"],
                                    cls=cls, methods=methods, supers=supers))

    opaque_names = {
        "IO.File.Reader": "File.Reader",
        "IO.File.Writer": "File.Writer",
        "IO.Random.Generator": "Benitoite.IO.Random.Generator",
        "Network.Http.Listener": "Http.Listener",
        "Network.Http.Exchange": "Http.Exchange",
        "Network.Http.RequestIn": "Http.RequestIn",
    }
    opaque = {row["id"]: dict(row, name=opaque_names.get(row["name"], row["name"]))
              for row in capture["opaque"]}

    def canonical(value, field=""):
        if field in {"string", "literal", "annotations", "scopeAcceptance",
                     "constructorName", "typeName", "fields", "names"}:
            # literal のタグ値に宣言鍵がある場合は別の構成子で扱う。
            return value
        if isinstance(value, list):
            return [canonical(item) for item in value]
        if isinstance(value, dict):
            if set(value) == {"opaque"}:
                head, args = value["opaque"]["name"].split(":", 1)
                row = opaque[int(head)]
                args = json.loads(args)
                if len(args) != row["arity"]:
                    raise ValueError(f"wrong arity for {row['name']}")
                return {"opaqueApp": dict(name=row["name"], args=canonical(args),
                                          ix=canonical(value["opaque"]["ix"]))}
            return {k: canonical(v, k) for k, v in value.items()}
        if isinstance(value, str):
            if value in names:
                return names[value]
            head, separator, tail = value.partition(":")
            if separator and head.isdecimal() and tail == "[]":
                return opaque[int(head)]["name"]
        return value

    # 記録の宣言は、型検査済みの入力（standard-bodies-input.json）が持つ。古い採取では
    # standard-bodies.json が持っていたので、どちらからでも読めるようにする。
    records = bodies.get("records")
    if records is None:
        if input_bodies is None:
            raise KeyError("records")
        records = input_bodies["records"]

    normalized = canonical(table)
    normalized_by_key = index(normalized["dataDecls"], "name")
    expected_data = [row["key"] for row in keys["data"]]
    if set(expected_data) != normalized_by_key.keys():
        raise ValueError("Rust and Lean data keys differ")
    normalized_data = [normalized_by_key[key] for key in expected_data]
    captured = []
    for row in bodies["definitions"]:
        _, delimiter, local = row["name"].rpartition(" (")
        if not delimiter or not local.endswith(")"):
            raise ValueError(f"missing definition key: {row['name']}")
        key = names[local[:-1]]
        scope = canonical(row["scope"])
        if "inScope" in scope:
            surface = scope["inScope"]["surface"]
            surface["coverageView"] = [entry["name"] for entry in normalized_data
                                       if entry["extensible"] and entry["package"] != surface["package"]]
        captured.append(dict(key=key, scope=scope))
    return {
        "revision": 1, "profile": "default",
        "keys": sorted(declarations, key=lambda row: (row["kind"], row["source"])),
        "primitives": normalized["prims"], "primitiveKeys": primitives,
        "effects": normalized["effects"], "effectKeys": keys["effects"],
        "effectAliases": canonical(capture["effectAliases"]),
        "data": normalized_data, "opaque": list(opaque.values()),
        "operators": canonical(capture["operators"]), "outside": keys["outside"],
        "statePure": normalized["statePure"], "effKinds": normalized["effKinds"],
        "valKinds": normalized["valKinds"], "admitsR": normalized["admitsR"],
        "valContents": normalized["valContents"],
        "classes": canonical(bodies["classes"]), "implementations": implementations,
        "records": [dict(canonical(record), fields=[
            [name, canonical(ty)] for name, ty in record["fields"]])
            for record in records],
        "aliases": canonical(capture["aliases"]), "constants": canonical(bodies["constants"]),
        "implSignatures": canonical(bodies["impls"]), "definitions": captured,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("bodies", type=Path)
    parser.add_argument("keys", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("input_bodies", type=Path, nargs="?")
    args = parser.parse_args()
    input_bodies = args.input_bodies
    if input_bodies is None:
        sibling = args.bodies.with_name("standard-bodies-input.json")
        if sibling.is_file():
            input_bodies = sibling
    catalog = make_catalog(
        json.loads(args.capture.read_bytes()),
        json.loads(args.bodies.read_bytes()),
        json.loads(args.keys.read_bytes()),
        json.loads(input_bodies.read_bytes()) if input_bodies is not None else None,
    )
    data = json.dumps(catalog, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode() + b"\n"
    args.output.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    args.output.parent.parent.joinpath("StandardDigest.lean").write_text(
        "/-! standard/catalog.json の SHA-256。standard/generate.py が生成する。 -/\n"
        "namespace Benitoite.Exchange.V19\n"
        f'def standardCatalogDigest : String := "{digest}"\n'
        "end Benitoite.Exchange.V19\n",
        encoding="utf8",
    )


if __name__ == "__main__":
    main()
