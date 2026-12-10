"""Rust の新形式の出力を版・件数の manifest と独立した Lean の入口で検査する。"""
import copy
from collections import Counter
import hashlib
import json
import os
import re
import runpy
from pathlib import Path
import subprocess
import sys
import tempfile


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts/check"))
from repo_roots import formal_root, processor_root
sys.path.pop(0)

ROOT = formal_root()
BIN = ROOT / ".lake/build/bin"
MANIFEST = Path(__file__).with_name("exchange-manifest.json")
P1_SCOPE = runpy.run_path(str(ROOT / "tests/p1_scope.py"))


def read(path):
    return json.loads(path.read_text())


def read_array_header(path, field, visit, *, reset):
    sys.path.insert(0, str(ROOT / "scripts/check"))
    try:
        from interval_artifacts import array_header
    finally:
        sys.path.pop(0)
    return array_header(path, field, visit, reset=reset)


def memory_checkpoint(label):
    if os.environ.get("BENITOITE_NAMED_RSS") == "1":
        import resource

        # 上限を掛ける区画全体の値と区別するため、このプロセスの累積最大値だけを記録する
        # （設計書 07-03「Recording and citing results」）。
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        print(f"named RSS: {label}: {peak * (1 if sys.platform == 'darwin' else 1024)} bytes", file=sys.stderr,
              flush=True)


def proof_reports(files, directory, *, compact=False, named=None):
    """照会を実行した報告を、同じ交換資料のハッシュと照合して読む。"""
    sys.path.insert(0, str(ROOT / "scripts/check"))
    try:
        from formal_plan import _INDEPENDENT_NAMED, read_surface_exchange
    finally:
        sys.path.pop(0)
    return read_surface_exchange(files, directory, compact=compact, independent=named in _INDEPENDENT_NAMED)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def run(tool, args, report, status=0, timeout=60, observe=None):
    report.unlink(missing_ok=True)
    process = subprocess.run([str(BIN / tool), *map(str, args), str(report)],
                             text=True, capture_output=True, timeout=timeout)
    report.with_suffix(".log").write_text(process.stdout + process.stderr)
    if observe is not None:
        observe(process.returncode, report, process.stderr)
    # 終了状態は一つか、結果の中身で判定を続ける入口のための組で指定する。
    allowed = status if isinstance(status, tuple) else (status,)
    require(process.returncode in allowed,
            f"{tool}: expected {status}, got {process.returncode}: {process.stdout}{process.stderr}")
    return read(report) if report.exists() else None


# 標準表との差で準備の段が断った表層の検査。最初の準備の失敗で止めず、原因とともに残す。
# 分類の表と残りの入力の照合は tests/test_range_sources.py の preparation_gaps・classified_all を使う。
PREPARATION_REJECTED = []
_SOURCES = []


def sources():
    if not _SOURCES:
        _SOURCES.append(runpy.run_path(str(ROOT / "tests/test_range_sources.py")))
    return _SOURCES[0]


def run_surface(tool, args, report, status=0, expected_mismatches=(), *, direct=False, observe=None):
    """表層の検査の入口を実行する。準備の段が標準表との差（分類の表の原因）だけで断ったときは、その原因を
    PREPARATION_REJECTED に残す。単独の入口は None を返す。全件の入口は、不一致の内容、準備の失敗の件数、
    末尾の照合の件数も確かめ、報告に classified を付けて返す。ほかの失敗は run と同じく止める。"""
    try:
        return run(tool, args, report, status, observe=observe)
    except AssertionError as error:
        if f"got 2:" not in str(error):
            raise
        if tool == "surfaceCheck":
            gaps = sources()["preparation_gaps"](report.with_suffix(".log").read_text(), direct=direct)
            if gaps is None:
                raise
            PREPARATION_REJECTED.append({"tool": tool, "report": report.name, **gaps})
            return None
        if not report.exists():
            raise
        result = classify_all(tool, report, read(report), Path(args[0]), expected_mismatches, direct=direct)
        if result is None:
            raise
        return result


def classify_all(tool, report, result, corpus_path, expected_mismatches=(), *, direct=False):
    """全件の入口の報告の準備の拒否が全て分類の表の原因なら、残りの入力を照合し、分類（欄 classified）を付けて返す。
    分類できない拒否があれば None を返す。"""
    gaps = sources()["classified_all"](result, read(corpus_path), expected_mismatches, direct=direct)
    if gaps is None:
        return None
    PREPARATION_REJECTED.append({"tool": tool, "report": report.name, **gaps})
    result["classified"] = gaps
    return result


def remaining_counts(expected, outcomes, report, checks):
    """全件の入口の期待の件数から、分類した拒否で準備の段が断った入力の分を除く。outcomes は期待の一致以外の
    結果（欄 input と category）、checks は入力ごとの表層の検査の件数である。"""
    gaps = report.get("classified")
    if gaps is None:
        return expected, outcomes
    rejected = set(gaps["rejected"])
    kept = [o for o in outcomes if o["input"] not in rejected]
    counts = {k: 0 for k in expected}
    for o in kept:
        category = "outOfScope" if o["category"] == "unconverted" else o["category"]
        counts[category] = counts.get(category, 0) + 1
    counts["matched"] = expected["matched"] - sum(checks[n] - sum(o["input"] == n for o in outcomes)
                                                  for n in rejected)
    counts["preparationFailure"] = len(rejected)
    return counts, kept


def standard_body_checks(report, corpus, stdlib, rejected=(), *, outside=()):
    """stdlib の正規鍵とカタログから、各入力で検査する標準の関数・実装の集合を数える。"""
    inputs, refs = keyed(corpus["inputs"]), keyed(stdlib["inputs"])
    check_standard_body_rows(report, inputs, refs, refs.__getitem__,
                             {key for key, row in inputs.items() if row["excluded"]}, rejected, outside)


def check_standard_body_rows(report, inputs, refs, reference, excluded, rejected, outside):
    exchange = ROOT / "Benitoite/Exchange"
    catalog = read(exchange / "standard/catalog.json")
    bundles = exchange / "StandardBodyBundles"
    core = set(re.findall(r'\("fn:\d+", "([^"]+)"\)', (bundles / "CoreLinks.lean").read_text()))
    capture_keys = re.findall(r'"((?:fn|impl):\d+)"', (bundles / "CatalogKeys.lean").read_text())
    rows = catalog["definitions"]
    require(len(capture_keys) == len(set(capture_keys)) == len(rows), "standard body capture keys")
    inventory = (bundles / "Inventory.lean").read_text()
    deferred = [re.findall(r'"(fn:\d+)"', row)
                for row in re.findall(r'def deferred : List String := \[([^\]]*)\]', inventory)]
    require(len(deferred) == 8, "standard body bundles")
    waiting = {key for bundle in deferred for key in bundle}
    require(waiting <= set(capture_keys), "standard body deferred keys")
    ineligible = {row["key"] for local, row in zip(capture_keys, rows) if local in waiting}
    bodies = keyed_by_name(rows, "key")
    implementations = keyed_by_name(catalog["implementations"], "key")
    # 保持済みの実装は、明示の標準参照とその上位辞書を使う。束の実装は、所有者とメソッドの表層・核の参照を辿る。
    legacy = {"Trait.Semigroup.String", "Trait.Monoid.String"} | {
        f"Trait.Show.{name}" for name in (
            "Integer", "Float", "Integer8", "Integer16", "Integer32", "UnsignedInteger16",
            "UnsignedInteger32", "UnsignedInteger64", "Float32", "Decimal", "Byte")
    }
    require(legacy <= implementations.keys(), "retained standard implementation keys")
    rejected = set(rejected)
    outside = set(outside)
    failures = [(row["group"], row["input"]) for row in report["preparationErrors"]]
    require(set(failures) == rejected and len(failures) == len(rejected),
            "standard body expectation preparation rejections")
    require(refs.keys() == inputs.keys(), "standard body expectation input keys")
    expected = set()
    for key in inputs:
        if key in excluded or key in rejected or key in outside:
            continue
        row = reference(key)
        roots = {i["bodyKeys"]["implementation"] for i in row["impls"]}
        retained = roots & legacy
        if "Trait.Monoid.String" in retained:
            retained.add("Trait.Semigroup.String")
        pending = [("definition", f["bodyKey"]) for f in row["functions"]]
        pending.extend(("implementation", name) for name in roots | retained)
        visited = set()
        while pending:
            kind, name = pending.pop()
            if (kind, name) in visited:
                continue
            visited.add((kind, name))
            if kind == "definition":
                if name in core:
                    continue
                scope = bodies[name]["scope"]
                if "accessor" in scope:
                    continue
                require(scope["inScope"]["surface"]["implementation"] is None, name)
                members = [name]
            elif name in retained:
                members = []
            else:
                members = [name] + [body for _, body in implementations[name]["methods"]]
            expected.add((*key, kind, name))
            for member in members:
                require(member not in ineligible, f"standard body awaits a certificate: {member}")
                for node in nodes(bodies[member]["scope"]["inScope"]):
                    for tag in ("funName", "funDicts", "fnRef", "impl", "dict"):
                        ref = node.get(tag)
                        if isinstance(ref, dict) and "name" in ref:
                            target_kind = "implementation" if tag in ("impl", "dict") else "definition"
                            pending.append((target_kind, ref["name"]))

    standard = [row for row in report["outcomes"] if row.get("standardBody") is True]
    keys = {(row["group"], row["input"], row["kind"], row["definition"]) for row in standard}
    require(keys == expected and len(standard) == len(expected),
            f"standard body keys: missing {sorted(expected - keys)[:5]}, extra {sorted(keys - expected)[:5]}")
    count = len(expected)
    require(report["standardBodies"] == dict(checked=count, tailNotCompared=count), "standard body counts")
    require(all(row["category"] in ("matched", "mismatched") for row in standard), "standard body outcome")
    require(not any(row["category"] == "mismatched" for row in standard), "standard body check failed")
    if not rejected:
        require(report["tailMatchAgrees"] is True, "source tail matches disagree")


def keyed_by_name(items, field):
    table = {row[field]: row for row in items}
    require(len(table) == len(items), f"duplicate catalog key in {field}")
    return table


def preparation_summary():
    causes = Counter(c for entry in PREPARATION_REJECTED for c in entry["causes"])
    return {"rejected": len(PREPARATION_REJECTED), "causes": dict(sorted(causes.items())),
            "entries": PREPARATION_REJECTED}


def non_top_ranges(value):
    """候補の欄を除き、比較する型・項に現れる非Topの範囲を数える。"""
    if isinstance(value, list):
        return sum(non_top_ranges(v) for v in value)
    if not isinstance(value, dict):
        return 0
    total = 0
    for key, child in value.items():
        if key == "candidates":
            continue
        if key == "ix" and isinstance(child, dict) and child.get("fixed", "top") != "top":
            total += 1
        if key == "ranges":
            # 範囲の実引数は範囲の位置（`fixed`・`rvar`）で書く。
            total += sum(r != {"fixed": "top"} for r in child)
        total += non_top_ranges(child)
    return total


def without_candidates(value):
    # 版16の入力は candidates を必須の欄とするので、欄を除かず空にする。
    if isinstance(value, list):
        return [without_candidates(v) for v in value]
    if isinstance(value, dict):
        return {k: ([] if k == "candidates" else without_candidates(v)) for k, v in value.items()}
    return value


NAMED_RANGE_EXPECTATIONS = {
    # named-declarations.bnt の project と requestProject は各 5 箇所、readScoped は 7 箇所。
    # 本体の bind の型も、呼出しとコアが範囲を保持していることとは別に照合する。
    "named-declarations": (17, "project", {"fixed": {"path": {"tree": ["data"]}}}),
}


def check_named_ranges(corpus, stem):
    require(stem in NAMED_RANGE_EXPECTATIONS, f"{stem}: range comparison without fixed expectation")
    expected_count, name, expected_range = NAMED_RANGE_EXPECTATIONS[stem]
    [item] = corpus["inputs"]
    definitions = [d for d in item["definitions"] if d["name"].partition(" (")[0] == name]
    require(len(definitions) == 1, f"{stem}: missing or duplicate range definition {name}")
    [definition] = definitions
    bind_type = definition["scope"]["inScope"]["surface"]["body"]["bind"]["ty"]
    actual_range = bind_type["data"]["args"][0]["opaqueApp"]["ix"]
    count = non_top_ranges(corpus)
    require(actual_range == expected_range,
            f"{stem}: {name}: bind.ty range differs (non-Top occurrences {count}, expected {expected_count})")
    require(count == expected_count, f"{stem}: non-Top occurrences {count}, expected {expected_count}")
    return count


def keyed(items, name="name"):
    result = {(i["group"], i[name]): i for i in items}
    require(len(result) == len(items), f"duplicate input identifiers: {name}")
    return result


PROGRAM_ROLES = ("corpus", "builtins", "stdlib", "coverage")


def program_documents(directory):
    return [P1_SCOPE["named_program_document"](directory, role, binary_json=False) for role in PROGRAM_ROLES]


def document_keys(document):
    if not isinstance(document.header["inputs"], list):
        keyed(document.header["inputs"])
    require(document.duplicate is None, "duplicate input identifiers: name")
    return document.offsets.keys()


def routing_entries(directory, documents=None):
    entries = []
    stem = "named-programs-"
    corpus, builtins, stdlib, coverage = program_documents(directory) if documents is None else documents
    inputs = document_keys(corpus)
    document_keys(coverage)
    rejected = [key for key in inputs if corpus.projected[key]]
    # Rust が拒否した入力にも、元の順序で空の補助行を置く。
    sidecars = {
        "coverage": (coverage, ("matches", "bindings")),
        "builtins": (builtins, ("primitives", "effects", "dataDecls")),
        "stdlib": (stdlib, ("functions", "impls", "standardRefs")),
    }
    for role, (document, fields) in sidecars.items():
        require(list(document_keys(document)) == list(inputs), f"{stem}{role}: input keys or order differ")
        for key, row in zip(rejected, document.rows(rejected)):
            require(all(row[field] == [] for field in fields), f"{key}: rejected input has nonempty {role} sidecar")
    for key, item, cov in zip(inputs, corpus.rows(), coverage.rows()):
        scopes = Counter()
        for definition in item["definitions"]:
            require(len(definition["scope"]) == 1, f"{key}: ambiguous scope")
            scope, value = next(iter(definition["scope"].items()))
            # 対象外の理由も残し、件数だけを合わせた除外の付け替えを拒否する。
            reason = scope if scope in ("inScope", "accessor") else f"{scope}:{json.dumps(value, sort_keys=True)}"
            scopes[reason] += 1
        entries.append({"group": key[0], "name": key[1], "version": corpus.header["version"],
                        "excluded": item["excluded"], "scopes": dict(scopes),
                        "coverage": None if item["excluded"] else {k: len(cov[k]) for k in ("matches", "bindings")}})
    return entries


def repository_relative_routing(entry):
    """NoMainFileが指す場所は、同じ入力のリポジトリの根からの相対パスでなければならない。
    書き出した機械や作業木の場所で書き出しのバイト列が変わらないようにするためである。"""
    for reason in entry["excluded"]:
        found = re.fullmatch(r'entry: NoMainFile \{ dir: (".*") \}', reason)
        if found:
            directory = json.loads(found[1])
            suffix = (Path("crates/benitoite-cli") / entry["name"]).as_posix()
            require(directory == suffix,
                    f"{entry['name']}: NoMainFile does not refer to the repository-relative input directory")
    return entry


def compare_routing(actual, expected):
    actual = keyed([repository_relative_routing(entry) for entry in actual])
    expected = keyed([repository_relative_routing(entry) for entry in expected])
    require(actual.keys() == expected.keys(),
            f"routing identifiers: missing {sorted(expected.keys() - actual.keys())}, extra {sorted(actual.keys() - expected.keys())}")
    for key, entry in expected.items():
        require(actual[key] == entry, f"{key}: routing classification: {actual[key]} != {entry}")


def discover_golden():
    root = processor_root() / "crates/benitoite-cli"
    pending = [root / "testdata"]
    names = set()
    while pending:
        for path in pending.pop().iterdir():
            if path.is_dir():
                if path.name.endswith((".files", ".formatted")):
                    continue
                if Path(f"{path}.mode").is_file():
                    names.add(str(path.relative_to(root)))
                else:
                    pending.append(path)
            elif path.suffix == ".bnt":
                names.add(str(path.relative_to(root)))
    return names


def check_routing(directory, manifest, documents=None):
    actual = routing_entries(directory, documents)
    compare_routing(actual, read((processor_root() / "crates/benitoite-cli/tests/desugar_export") / manifest["routingManifest"]))
    require({i["name"] for i in actual if i["group"] == "golden"} == discover_golden(),
            "discovered golden input missing from final corpus")
    require({i["name"] for i in actual if i["group"] == "random"} ==
            {f"random-{seed}.bnt" for seed in range(1000)}, "generated input missing from final corpus")
    print(f"final input routing: {len(actual)} inputs, identifiers, exclusions, scopes and coverage agree")


def check_coverage_exports(directory, expected):
    for stem, entry in expected.items():
        names = []
        corpus = read_array_header(directory / f"{stem}corpus.json", "cases", lambda row: names.append(row["name"]),
                                   reset=names.clear)
        for key in ("version", "boundaryCases", "randomCases", "seedXor"):
            require(corpus[key] == entry[key], f"{stem}coverage export: {key}")
        if not isinstance(corpus["cases"], list):
            names = [case["name"] for case in corpus["cases"]]
        require(len(names) == len(set(names)), f"{stem}coverage export: duplicate cases")
        prefix = entry.get("randomPrefix", "random/")
        require(set(names) == set(entry["boundaryNames"]) |
                {f"{prefix}{seed}" for seed in range(entry["randomCases"])},
                f"{stem}coverage export: missing or unexpected cases")


def field_owners(value):
    """照会の項に現れる欄の射影（Term.field）の所属の data の名前を集める。"""
    owners, pending = set(), [value]
    while pending:
        item = pending.pop()
        if isinstance(item, dict):
            field = item.get("field")
            if isinstance(field, dict) and isinstance(field.get("ref"), dict):
                owners.add(field["ref"]["owner"])
            pending.extend(item.values())
        elif isinstance(item, list):
            pending.extend(item)
    return owners


def map_premises(certificate, change):
    """線形の組合せ（combine）の各項が引く事実の番号を change で替えた証明書を作る。
    change は項の番号とその組合せの項の番号の最大値を受け取り、新しい番号を返す。"""
    changed = copy.deepcopy(certificate)
    count, pending = 0, [changed]
    while pending:
        item = pending.pop()
        if isinstance(item, dict):
            combine = item.get("combine")
            if isinstance(combine, dict) and isinstance(combine.get("terms"), list):
                largest = max(term[0] for term in combine["terms"])
                for term in combine["terms"]:
                    term[0] = change(term[0], largest)
                    count += 1
            pending.extend(item.values())
        elif isinstance(item, list):
            pending.extend(item)
    require(count > 0, "external replay: certificate has no linear combination to change")
    return changed


def shift_premises(certificate):
    """各項の番号を一つずつ後ろへずらした証明書。最大の番号は事実の範囲の外を指しうる。"""
    return map_premises(certificate, lambda index, largest: index + 1)


def rotate_premises(certificate):
    """各項の番号を、同じ組合せの最大の番号までの範囲で一つ先の別の事実へ替えた証明書。
    番号はすべて元の組合せが引けた範囲に収まるので、拒否は範囲の確かめでなく内容の照合による。"""
    return map_premises(certificate, lambda index, largest: (index + 1) % (largest + 1))


def replay_reference(path, parent):
    data = path.read_bytes()
    return {"path": path.relative_to(parent).as_posix(), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}


def check_external_replay(directory, stem, expected):
    """外部の証明書の再生: 指定の data の欄の射影を含む照会が出て、Rust の応答器の証明書を両入口の再検査が採る。
    前提の番号をずらした同じ応答と、番号を範囲内の別の事実へ替えた同じ応答は、両入口の再検査が証明書の拒否として
    断る。照会が内部の探索で閉じる形では外部の証明書の再生を示せないので、照会の件数と所属を固定する
    （設計書 07-04「Scope of the formalization with refinements」）。"""
    report = read(directory / "proof-report.json")
    runs = {run["entry"]["variant"]: run for run in report["proofRuns"] if run["entry"]["mode"] == "program"}
    require(set(runs) == {"original"}, f"{stem}: external replay needs one strict program run")
    run = runs["original"]
    rounds = [row for row in run["rounds"] if row["round"] > 0]
    require(len(rounds) == 1, f"{stem}: external replay needs one answered round")
    [answered] = rounds
    queries = read(directory / answered["queries"]["path"])
    responses = read(directory / answered["responses"]["path"])
    rows = queries["queryRows"]
    require(len(rows) == expected["queries"] and all(expected["owner"] in field_owners(q) for q in rows),
            f"{stem}: external queries without the {expected['owner']} projection")
    require([r["status"] for r in responses["responses"]] == ["proved"] * len(rows),
            f"{stem}: Rust did not prove every external query")
    # 照会は一つの義務（同じ経路と添字）に対する候補で、優先度がそれぞれ異なる。
    require(len({(tuple(q["path"]), q["index"]) for q in rows}) == 1
            and sorted(q["priority"] for q in rows) == list(range(len(rows))),
            f"{stem}: external queries are not the candidates of one obligation")
    final = read(directory / run["final"]["path"])
    exchange = final["proofExchange"]
    require(final["result"] == {"ok": True} and exchange["stage"] == "rechecked"
            and exchange["rejectedCertificates"] == []
            and Counter(r["status"] for r in exchange["responses"])["used"] == expected["used"],
            f"{stem}: strict recheck did not use the external certificate")
    adopted = sorted(r["query"]["priority"] for r in exchange["responses"] if r["status"] == "used")
    batch = read(directory / Path(run["final"]["path"]).parent.parent / "batch" / "report-0.json")
    used = [r for row in batch["outcomes"] if "proofExchange" in row
            for r in row["proofExchange"].get("responses", []) if r["status"] == "used"]
    require(batch["counts"]["matched"] == sum(batch["counts"].values()) and len(used) == expected["used"]
            and all(r["round"] == 0 for r in used), f"{stem}: batch recheck did not use the reused certificate")
    exchange_dir = directory / Path(run["final"]["path"]).parent.parent / "exchange"
    files = [exchange_dir / f"{role}.json" for role in ("corpus", "builtins", "stdlib")]
    options = ["--proof-multiplier", "10", "--proof-steps", "100000"]
    for label, change in (("shifted", shift_premises), ("rotated", rotate_premises)):
        tampered = dict(responses, responses=[dict(r, certificate=change(r["certificate"]))
                                              for r in responses["responses"]])
        require(all(new["certificate"] != old["certificate"]
                    for new, old in zip(tampered["responses"], responses["responses"])),
                f"{stem}: {label} certificates did not change")
        refuse_tampered(directory, stem, label, files, queries, answered, tampered, len(rows), options)
    print(f"{stem}: {len(rows)} {expected['owner']} queries (candidates of one obligation) proved by Rust, "
          f"{expected['used']} certificate used at both entries (priority {adopted}); "
          "shifted premises rejected at both entries; rotated premises within range rejected at both entries",
          flush=True)


def refuse_tampered(directory, stem, label, files, queries, answered, tampered, count, options):
    """書き換えた応答を両入口の再検査に渡し、証明書の拒否として断ることを確かめる。"""
    with tempfile.TemporaryDirectory(prefix="external-replay-") as temporary:
        work = Path(temporary)
        query_path, response_path, index = (work / name for name in ("queries.json", "responses.json", "index.json"))
        query_path.write_bytes((directory / answered["queries"]["path"]).read_bytes())
        response_path.write_text(json.dumps(tampered) + "\n")
        index.write_text(json.dumps({"version": 1, "runs": [{"basis": queries["basis"], "rounds": [{
            "round": answered["round"], "queries": replay_reference(query_path, work),
            "responses": replay_reference(response_path, work)}]}]}) + "\n")
        for tool, arguments in (("surfaceCheck", ["golden", stem]), ("surfaceCheckAll", [])):
            output = work / tool
            output.mkdir()
            process = subprocess.run(
                [str(BIN / tool), *map(str, files), *arguments, str(output / "report.json"),
                 "--read-answers", str(index), "--write-queries", str(output / "queries"),
                 "--write-certificates", str(output / "certificates"), *options],
                text=True, capture_output=True, timeout=60)
            (directory / f"{label}-{tool}.log").write_text(process.stdout + process.stderr)
            result = read(output / "report.json")
            if tool == "surfaceCheck":
                # 未変換の入口は、照会の文脈と合わない証明書を拒否した証明書として報告し、終了 1 で断る。
                exchange = result["proofExchange"]
                rejected = exchange["rejectedCertificates"]
                refused = (process.returncode == 1 and exchange["stage"] == "failed"
                           and exchange["reason"] == "rejectedCertificates" and len(rejected) == count
                           and all(row["status"] == "rejectedCertificate" for row in rejected))
            else:
                # バッチの入口は、回 0 で再利用する前に未変換の入口の証明書を再検査し、入力の準備の失敗
                # として断る（終了 2）。比較の件数に受理を残さない。
                reasons = [reason for row in result["inputOutcomes"] if row["status"] == "preparationFailed"
                           for reason in row["reasons"]]
                refused = (process.returncode == 2 and result["counts"]["matched"] == 0
                           and result["counts"]["preparationFailure"] == 1 and len(reasons) == 1
                           and reasons[0].startswith(f"original rejected certificate in round {answered['round']} ")
                           and reasons[0].endswith(": malformed certificate or actions"))
            require(refused, f"{stem}: {tool} did not reject certificates with {label} premises: "
                    f"{process.returncode}")


def check_named(directory, entry, versions, scope):
    stem = entry["stem"]
    corpus_path = directory / f"{stem}-corpus.json"
    builtins = directory / f"{stem}-builtins.json"
    stdlib = directory / f"{stem}-stdlib.json"
    corpus = read(corpus_path)
    require(corpus["version"] == versions["corpus"], stem)
    require(len(corpus["inputs"]) == 1, stem)
    item = corpus["inputs"][0]
    require(item["name"] == stem and item["group"] == "golden" and not item["excluded"], stem)
    require(len(item["definitions"]) == entry["definitions"], f"{stem}: definition count")
    if "scopes" in entry:
        require(all(len(d["scope"]) == 1 for d in item["definitions"]), f"{stem}: ambiguous scope")
        scopes = Counter(next(iter(d["scope"])) for d in item["definitions"])
        require(dict(scopes) == entry["scopes"], f"{stem}: scopes")
    else:
        require(all("inScope" in d["scope"] for d in item["definitions"]), f"{stem}: outside")
    for path in (builtins, stdlib):
        table = read(path)
        require(table["version"] == versions["table"], str(path))
        require([(i["group"], i["name"]) for i in table["inputs"]] == [("golden", stem)], str(path))
    range_count = None
    if entry.get("rangeComparison"):
        # 両報告が同じ範囲を失っても通さない。候補を除いた入力を先に固定期待と照合する。
        range_corpus = without_candidates(corpus)
        range_count = check_named_ranges(range_corpus, stem)
        corpus_path = directory / f"{stem}-ranges-corpus.json"
        corpus_path.write_text(json.dumps(range_corpus) + "\n")
    tools = {
        "desugarDiff": [corpus_path, builtins, stdlib],
        "builtinCheck": [corpus_path, builtins, stdlib],
        "surfaceCheck": [corpus_path, builtins, stdlib, "golden", stem],
        "surfaceCheckAll": [corpus_path, builtins, stdlib],
    }
    reports = {}
    originals, batch, outside = proof_reports([corpus_path, builtins, stdlib], directory / f"{stem}-proof", named=stem)
    require(not outside, f"{stem}: individual named surface input out of scope")
    if "externalReplay" in entry:
        check_external_replay(directory / f"{stem}-proof", stem, entry["externalReplay"])
    for tool, args in tools.items():
        path = directory / f"{stem}-{tool}-report.json"
        if tool == "surfaceCheck":
            reports[tool] = originals["golden", stem]
            path.write_text(json.dumps(reports[tool]) + "\n")
            scope.observe(("golden", stem), 0, path, "")
        elif tool == "surfaceCheckAll":
            reports[tool] = batch
            path.write_text(json.dumps(batch) + "\n")
        else:
            reports[tool] = run(tool, args, path)
    require(reports["desugarDiff"]["mismatches"] == [], f"{stem}: desugar mismatches")
    require(reports["desugarDiff"]["golden"]["definitions"] == {
        "matched": entry["definitions"], "mismatched": 0, "outside": 0, "excluded": 0}, stem)
    require("preparationRejected" not in entry, f"{stem}: fixed preparation rejection differs from proof report")
    if range_count is not None:
        for tool in ("desugarDiff", "surfaceCheckAll"):
            require(reports[tool]["nonTopRanges"] == range_count > 0,
                    f"{stem}: {tool}: range count differs or all Top")
    require(reports["builtinCheck"]["errors"] == [], stem)
    require(reports["surfaceCheck"]["result"] == {"ok": True}, stem)
    # 実装のメソッドと上位辞書は表層では実装一件として検査するので、実装を含む例は surfaceChecks で数える。
    surface_checks = entry.get("surfaceChecks", entry.get("scopes", {}).get("inScope", entry["definitions"]))
    expected_counts, _ = remaining_counts({
        "matched": surface_checks, "tailMatchNormalized": 0, "outOfScope": 0, "lazyRestriction": 0,
        "mismatched": 0, "preparationFailure": 0}, [], reports["surfaceCheckAll"], {stem: surface_checks})
    require(reports["surfaceCheckAll"]["counts"] == expected_counts, stem)
    standard_body_checks(reports["surfaceCheckAll"], read(corpus_path), read(stdlib))
    if entry["coverage"] is not None:
        path = directory / f"{stem}-coverage.json"
        coverage = read(path)
        require(coverage["version"] == versions["coverage"], stem)
        require(len(coverage["inputs"]) == 1, stem)
        require(coverage["inputs"][0]["name"] == stem and coverage["inputs"][0]["group"] == "golden", stem)
        for key, count in entry["coverage"].items():
            require(len(coverage["inputs"][0][key]) == count, f"{stem}: {key}")
        if sum(entry["coverage"].values()) > 0:
            report = run("coverageProgramDiff", [path, builtins], directory / f"{stem}-coverage-report.json")
            require(report["matched"] == sum(entry["coverage"].values()) and report["mismatched"] == 0
                    and report["outOfScope"] == 0 and report["fuelExhausted"] == 0, stem)
    return corpus, builtins, stdlib


def check_width(directory, expected):
    # 幅付きの実際の型検査・脱糖の出力を、全件の書き出しによる上書きから分ける。
    directory = directory / "width-smoke"
    corpus_path = directory / "corpus.json"
    builtins = directory / "builtins.json"
    stdlib = directory / "stdlib-decls.json"
    corpus = read(corpus_path)
    require(corpus["version"] == 22, "width corpus version")
    for table_path in (builtins, stdlib):
        table = read(table_path)
        require(table["version"] == 10 and table["standardTable"] == corpus["standardTable"],
                f"{table_path}: width table version or identity")
    require([(i["name"], len(i["definitions"])) for i in corpus["inputs"]] ==
            [tuple(entry) for entry in expected["inputs"]], "width inputs and definitions")
    for item in corpus["inputs"]:
        require(item["excluded"] == [], item["name"])
        report = run("surfaceCheck", [corpus_path, builtins, stdlib, "golden", item["name"]],
                     directory / f"{item['name']}-surface-report.json")
        require(report["result"] == {"ok": True}, item["name"])
    report = run("desugarDiff", [corpus_path, builtins, stdlib], directory / "desugar-report.json")
    require(report["golden"]["definitions"] == expected["desugarDefinitions"], "width desugar")
    report = run("builtinCheck", [corpus_path, builtins, stdlib], directory / "builtin-report.json")
    require(report["errors"] == [] and report["checkedInputs"] == len(expected["inputs"]), "width builtin")
    report = run("surfaceCheckAll", [corpus_path, builtins, stdlib], directory / "surface-report.json")
    counts = dict(matched=sum(n for _, n in expected["inputs"]), tailMatchNormalized=0,
                  outOfScope=0, lazyRestriction=0, mismatched=0, preparationFailure=0)
    require(report["counts"] == counts and report["preparationErrors"] == [], "width surface")
    # この独立入力には照合・束縛がない。空の比較を成功として数えない入口の終了状態も保つ。
    report = run("coverageProgramDiff", [directory / "coverage.json", builtins], directory / "coverage-report.json", 1)
    require(report["matched"] == 0 and report["mismatched"] == 0 and report["outOfScope"] == 0
            and report["fuelExhausted"] == 0, "width coverage")
    print("width export: three inputs and all 30 definitions agree")


def write_selected_tables(directory, tables, key):
    paths = []
    for table in tables:
        path = directory / table.path.name
        path.write_text(json.dumps({**table.header, "inputs": [table.row(key)]}))
        paths.append(path)
    return paths


def check_scoped_document(path, header, input_rows):
    # 文書全体の等価性を確かめるため、末尾の欄と余分な行も読み、行の順序を保つ
    # （設計書 07-04「Tools and locations」）。
    end = object()
    rows = None
    matching = True

    def reset():
        nonlocal matching, rows
        matching = True
        rows = input_rows()

    def compare(row):
        nonlocal matching
        if row != next(rows, end):
            matching = False

    actual = read_array_header(path, "inputs", compare, reset=reset)
    return actual == header and matching and next(rows, end) is end


def write_scoped_document(path, header, rows):
    # 書き出しを一件ずつにしても、従来の欄順と JSON の空白は変えない
    # （設計書 07-04「Tools and locations」）。
    encode = json.JSONEncoder(ensure_ascii=False, separators=(",", ":")).encode
    with path.open("w") as stream:
        stream.write("{")
        for index, (key, value) in enumerate(header.items()):
            stream.write(("," if index else "") + encode(key) + ":")
            if key == "inputs":
                stream.write("[")
                for number, row in enumerate(rows):
                    stream.write(("," if number else "") + encode(row))
                stream.write("]")
            else:
                stream.write(encode(value))
        stream.write("}\n")


def scoped_program_documents(directory, documents, removed, definitions, annotations, *, prepared):
    scoped = directory / "p1-scope"
    paths = [scoped / doc.path.name for doc in documents]
    rows = [dict(group=group, input=name, names=names, definitions=definitions[group, name])
            for (group, name), names in removed.items()]
    headers = [doc.header for doc in documents]
    if "annotations" in headers[0]:
        headers[0] = dict(headers[0], annotations=annotations)
    kept = [key for key in documents[0].offsets if key not in removed]
    if prepared:
        agrees = [check_scoped_document(path, header, lambda: doc.rows(kept))
                  for path, header, doc in zip(paths, headers, documents)]
        require(all(agrees) and read(scoped / "outside-inputs.json") == dict(version=1, inputs=rows),
                "general programs: staged P1-scoped documents differ from the corpus")
    else:
        scoped.mkdir(exist_ok=True)
        for path, header, doc in zip(paths, headers, documents):
            write_scoped_document(path, header, doc.rows(kept))
        (scoped / "outside-inputs.json").write_text(json.dumps(dict(version=1, inputs=rows)) + "\n")
    return paths


def check_program_desugar(report, programs, removed, by_group=None):
    """現行の固定入力表から期待する件数を数え、脱糖の生報告と照合する。

    removed は全プログラムの三段に渡さなかった P1 の対象外の入力とその名前である。固定入力表の
    p1Outside（群の既定 by_group を含む）と一致することを求め、入力と定義を対象外として数える
    （設計書 07-04「Tools and locations」）。
    """
    fixed = {key: sorted(names) for key, names in P1_SCOPE["expected_inputs"](programs, by_group).items() if names}
    require(removed == fixed, f"program desugar: removed P1 inputs differ: missing "
            f"{sorted(fixed.keys() - removed.keys())}, extra {sorted(removed.keys() - fixed.keys())}")
    expected, dropped = {}, {}
    for group in ("golden", "random"):
        members = [entry for entry in programs if entry["group"] == group]
        definitions = dict(matched=0, mismatched=0, outside=0, excluded=0)
        inputs = dict(definitions)
        skipped = dict(programs=dict(definitions), definitions=dict(definitions))
        dropped[group] = skipped
        for entry in members:
            if (entry["group"], entry["name"]) in removed:
                require(not entry.get("excluded"), f"{entry['name']}: removed P1 input is a Rust rejection")
                for counts, value in ((inputs, 1), (skipped["programs"], 1),
                                      (definitions, entry["definitions"]),
                                      (skipped["definitions"], entry["definitions"])):
                    counts["outside"] += value
                continue
            counts = entry["scopes"]
            outside = counts.get("outOfScope", 0)
            require(sum(counts.values()) == entry["definitions"]
                    and counts.keys() <= {"inScope", "accessor", "outOfScope"},
                    f"{entry['name']}: invalid fixed desugar scopes")
            definitions["outside"] += outside
            definitions["matched"] += entry["definitions"] - outside
            if entry.get("excluded"):
                require(entry["definitions"] == 0, f"{entry['name']}: fixed excluded definitions")
                inputs["excluded"] += 1
            elif outside or not entry["definitions"]:
                inputs["outside"] += 1
            else:
                inputs["matched"] += 1
        expected[group] = dict(programs=inputs, definitions=definitions)
    require(any(group["definitions"]["matched"] > 0 for group in expected.values()),
            "program desugar: no comparable definitions in the fixed inventory")
    require(report["mismatches"] == [], f"program desugar mismatches: {str(report['mismatches'][:1])[:1500]}")
    for group, kinds in expected.items():
        for kind, counts in kinds.items():
            observed = {name: value + dropped[group][kind][name] for name, value in report[group][kind].items()}
            require(observed == counts, f"{group}: desugar {kind}: expected {counts}, got {observed} "
                    f"(including {dropped[group][kind]['outside']} removed P1 outside)")


def full_report(tool, args, shared, fallback, *, prepared):
    """Read a report from a completed comparison stage, or execute the standalone reader."""
    if prepared:
        require(shared.is_file(), f"{tool}: missing staged report: {shared.name}")
        stale = [path.name for path in args if path.stat().st_mtime_ns > shared.stat().st_mtime_ns]
        require(not stale, f"{tool}: staged report precedes inputs {stale}")
        return read(shared)
    return run(tool, args, fallback)


SURFACE_CATEGORIES = ("matched", "tailMatchNormalized", "outOfScope", "lazyRestriction", "mismatched",
                      "preparationFailure")


def check_program_surface_counts(batch, fixed):
    """全プログラムのバッチの比較の件数を、群と分類ごとに固定の集計と照合する。
    標準の本体の行は数えず、未変換は対象外に数える（formal_plan.py の _verify_surface_input と同じ数え方）。
    合計だけの一致では、群の間で件数が入れ替わる退行や、分類の付け替えを捕まえられない。"""
    observed = {group: dict.fromkeys(SURFACE_CATEGORIES, 0) for group in fixed}
    for row in batch["outcomes"]:
        if row.get("standardBody") is True:
            continue
        require(row["group"] in observed, f"general batch: unexpected group {row['group']}")
        category = "outOfScope" if row["category"] == "unconverted" else row["category"]
        require(category in SURFACE_CATEGORIES, f"general batch: unknown category {row['category']}")
        observed[row["group"]][category] += 1
    totals = {category: sum(counts[category] for counts in observed.values()) for category in SURFACE_CATEGORIES}
    require(totals == {category: batch["counts"].get(category, 0) for category in SURFACE_CATEGORIES},
            "general batch: grouped surface counts do not cover the aggregate counts")
    require(observed == fixed, f"program surface counts differ from the fixed counts: {observed} != {fixed}")
    summary = ", ".join(f"{group} {counts['matched']} matched" for group, counts in observed.items())
    print(f"program surface counts: {summary} agree with the fixed counts", flush=True)


def check_programs(directory, manifest, scope, *, prepared=False, documents=None):
    stem = "named-programs"
    documents = program_documents(directory) if documents is None else documents
    corpus, builtins, stdlib, coverage = documents
    corpus_path, builtins_path, stdlib_path, coverage_path = (doc.path for doc in documents)
    versions = manifest["namedVersions"]
    require(corpus.header["version"] == versions["corpus"], "general corpus version")
    expected = keyed(manifest["programs"])
    inputs = document_keys(corpus)
    require(inputs == expected.keys(),
            f"general program routing: missing {expected.keys() - inputs}, extra {inputs - expected.keys()}")
    independent = P1_SCOPE["input_document"](directory / "independent-program-corpus.json", binary_json=False)
    require(not inputs & document_keys(independent), "program in both general and independent inputs")
    tables = (builtins, stdlib)
    for table in tables:
        path = table.path
        require(table.header["version"] == versions["table"], str(path))
        require(table.header["standardTable"] == corpus.header["standardTable"], f"{path}: standard table identity")
        require(list(document_keys(table)) == list(inputs), f"{path.name}: input keys or order differ")

    require(coverage.header["version"] == versions["coverage"], "general coverage version")
    require(list(document_keys(coverage)) == list(inputs), "general coverage input keys or order differ")
    checked = []
    matches = 0
    surface_counts = {}
    definition_counts = {}
    for key, item, coverage_row in zip(inputs, corpus.rows(), coverage.rows()):
        entry = expected[key]
        fixed = repository_relative_routing({**entry, "excluded": entry.get("excluded", [])})
        actual = repository_relative_routing(item)
        require(actual["excluded"] == fixed["excluded"],
                f"{key}: Rust exclusion differs: expected {fixed['excluded']}, got {actual['excluded']}")
        require(len(item["definitions"]) == entry["definitions"], f"{key}: definition count")
        definition_counts[key] = len(item["definitions"])
        scopes = Counter()
        surfaces = []
        for definition in item["definitions"]:
            require(len(definition["scope"]) == 1, f"{key}: ambiguous scope")
            category, data = next(iter(definition["scope"].items()))
            scopes[category] += 1
            if category == "inScope":
                surfaces.append(data["surface"])
        require(scopes == entry["scopes"], f"{key}: definition scopes differ")
        implementations = {s["implementation"] for s in surfaces if s["implementation"] is not None}
        count = sum(s["implementation"] is None for s in surfaces) + len(implementations)
        require(len(implementations) == entry["implementations"] and count == entry["surfaceChecks"],
                f"{key}: implementation or surface case count")
        surface_counts[key] = entry["surfaceChecks"] + entry["scopes"].get("outOfScope", 0)
        cov = {kind: len(coverage_row[kind]) for kind in ("matches", "bindings")}
        if actual["excluded"]:
            require(not item["definitions"] and not any(cov.values()) and entry["coverage"] is None,
                    f"{key}: Rust rejection has definitions or coverage cases")
        else:
            checked.append(key)
            require(cov == entry["coverage"], f"{key}: coverage counts: expected {entry['coverage']}, got {cov}")
            matches += sum(entry["coverage"].values())

    memory_checkpoint("program inventory")
    arguments = [corpus_path, builtins_path, stdlib_path]
    # 全プログラムの三段も表層の部分と同じ参照から P1 の対象外を除く。段の写しは元文書から照合し直す
    # （設計書 07-04「Tools and locations」）。
    removed = {key: names for key, b, s in zip(inputs, builtins.rows(), stdlib.rows())
               if (names := P1_SCOPE["outside_references"](scope.names, b, s))}
    annotations = (P1_SCOPE["annotation_totals"](corpus.rows(key for key in inputs if key not in removed))
                   if "annotations" in corpus.header else None)
    scoped_paths = scoped_program_documents(directory, documents, removed, definition_counts,
                                           annotations, prepared=prepared)
    memory_checkpoint("program P1 documents")
    # 段の報告の新しさは、段より先に置いた全件の文書と比べる。
    tool_arguments = arguments if prepared else scoped_paths[:3]
    report = full_report("desugarDiff", tool_arguments, directory / "report.json",
                         directory / f"{stem}-desugar-report.json", prepared=prepared)
    check_program_desugar(report, manifest["programs"], removed, manifest["p1OutsideByGroup"])
    report = full_report("builtinCheck", tool_arguments, directory / "builtin-report.json",
                         directory / f"{stem}-builtin-report.json", prepared=prepared)
    require(report["errors"] == [] and report["summaryMismatchCount"] == report["nonconvergedCount"] == 0,
            "general builtins")
    compared = [key for key in checked if key not in removed]
    require([(i["group"], i["name"]) for i in report["inputs"]] == compared
            and report["checkedInputs"] == len(compared), "general builtins: report does not cover the corpus")
    report = full_report("coverageProgramDiff",
                         [coverage_path, builtins_path] if prepared else [scoped_paths[3], scoped_paths[1]],
                         directory / f"{stem}-coverage-report.json", directory / f"{stem}-coverage-report.json",
                         prepared=prepared)
    kept_matches = matches - sum(sum(expected[key]["coverage"].values()) for key in removed)
    require(kept_matches > 0 and report["inputs"] == len(expected) - len(removed)
            and report["cases"] == report["matched"] == kept_matches
            and report["mismatched"] == report["outOfScope"] == report["fuelExhausted"] == 0, "general coverage")

    proof_dir = directory / "surface-check"
    if prepared:
        require((proof_dir / "proof-report.json").is_file(), "general surface: missing staged reports")
    originals, batch, outside = proof_reports(arguments, proof_dir, compact=True)
    memory_checkpoint("program surface proof")
    require(outside == removed, "general programs: P1 outside inputs of the surface parts and the three stages differ")
    require(set(originals) | set(outside) == set(checked) and not originals.keys() & outside.keys(),
            "general surface: strict and filtered input keys do not cover the corpus")
    for key, names in outside.items():
        require(names == scope.rows[key]["outsideNames"], f"{key}: unplanned P1 exclusion")
    for index, (key, report) in enumerate(originals.items()):
        require(report["result"] == {"ok": True}, f"{key}: P1 difference: {report['result']}")
        path = directory / f"named-program-{index:04d}-surface-report.json"
        path.write_text(json.dumps(report) + "\n")
        scope.observe(key, 0, path, "")
    require(batch["inputs"] == len(originals) and batch["excludedInputs"] == len(inputs) - len(checked),
            "general batch: report does not cover the corpus")
    # 表層の部分を採るときに、判定を含む全観測を入力ごとの固定期待と照合済みである。
    require(batch["counts"]["preparationFailure"] == batch["counts"]["mismatched"] == 0,
            "general batch: preparation or comparison failed")
    require(sum(batch["counts"].values()) == sum(surface_counts[key] for key in originals),
            "general batch: counts do not cover the fixed surface cases")
    check_standard_body_rows(batch, corpus.offsets, stdlib.offsets, stdlib.row,
                             inputs - set(checked), (), outside)
    check_program_surface_counts(batch, manifest["programReports"]["surfaceCounts"])
    if not prepared:
        require(batch["counts"]["outOfScope"] == batch["counts"]["lazyRestriction"] == 0,
                "general batch: category requires a fixed per-input surface expectation")

    definitions = sum(entry["definitions"] for entry in expected.values())
    print(f"named programs: {len(inputs)} inputs, {definitions} definitions, {matches} coverage entries agree")
    check_special_rejections(directory, corpus, tables)
    check_program_rejections(directory, corpus, tables)
    memory_checkpoint("program mutations")


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


# 契約の欄を壊した入力の拒否の理由と経路。篩付きの検査器（Refinement/Surface）は、名前の契約の不一致を個別の文で
# 報告せず、再検査の失敗（CheckEntrypoints.lean の proofFailure）か実装の宣言の検査（CheckDeclarationBase.lean の
# checkImplWith）の一般の文で断る。理由の文だけでは原因を区別できないので、壊した定義を指す経路も合わせて照合する。
# 壊さない同じ入力が通ることは、check_programs の単独の検査と check_named の各 entry が確かめる。
MUTATION_REJECTIONS = {
    "hole-label": ("type or certificate check failed", [0, 4, 1]),
    "hole-position": ("type or certificate check failed", [0, 4, 1]),
    "hole-contract": ("type or certificate check failed", [0, 4, 1]),
    "pipe-label": ("type or certificate check failed", [0, 8, 1]),
    "pipe-position": ("type or certificate check failed", [0, 8, 1]),
    "method-user": ("implementation declaration or body is invalid", [1, 0]),
    "method-dictionary": ("implementation declaration or body is invalid", [1, 1]),
    "operation": ("type or certificate check failed", [0, 1, 1]),
    "label": ("type or certificate check failed", [0, 3, 1]),
    "position": ("type or certificate check failed", [0, 3, 1]),
    "hole": ("type or certificate check failed", [0, 0, 1]),
    "partial": ("type or certificate check failed", [0, 0, 1]),
    "inserted": ("type or certificate check failed", [0, 1, 1]),
}


def rejected_as_expected(report, mode):
    reason, path = MUTATION_REJECTIONS[mode]
    return report["result"] == {"ok": False, "error": {"reason": reason, "path": path}}


def check_program_rejections(directory, original, tables):
    # 静的な準備入力だけでなく、一般の解析・型検査を通った穴・挿入も壊す。
    results = []
    with tempfile.TemporaryDirectory(prefix="named-program-mutations-", dir=directory) as temp:
        temp = Path(temp)
        key = next(key for key in original.offsets if key[1].endswith("named_partials.bnt"))
        original_item = original.row(key)
        single_tables = write_selected_tables(temp, tables, key)
        for mode in ("hole-label", "hole-position", "hole-contract", "hole-order", "pipe-label", "pipe-position"):
            item = copy.deepcopy(original_item)
            corpus = {**original.header, "inputs": [item]}
            surfaces = [d["scope"]["inScope"]["surface"] for d in item["definitions"]]
            expressions = [n for surface in surfaces for n in nodes(surface["body"])]
            if mode.startswith("hole-"):
                partial = next(n["partialCall"] for n in expressions if "partialCall" in n
                               and n["partialCall"]["names"] == ["a", "b"]
                               and (mode != "hole-order" or all("hole" in a for a in n["partialCall"]["args"])))
                hole = next(a["hole"] for a in partial["args"] if "hole" in a)
                if mode == "hole-label":
                    hole["label"] = "fake"
                elif mode == "hole-position":
                    hole["position"] = 0
                elif mode == "hole-contract":
                    partial["names"].reverse()
                else:
                    partial["args"].reverse()
            else:
                call = next(n["pipe"]["rhs"]["call"] for n in expressions if "pipe" in n
                            and n["pipe"]["rhs"].get("call", {}).get("positions") == [1])
                if mode == "pipe-label":
                    call["labels"][0] = "a"
                else:
                    call["positions"][0] = 0
            path = temp / "corpus.json"
            path.write_text(json.dumps(corpus))
            if mode == "hole-order":
                report = run("desugarDiff", [path, *single_tables], temp / "report.json", 1)
                differences = report["mismatches"]
                require(len(differences) == 1
                        and (differences[0]["group"], differences[0]["input"]) == key
                        and report[key[0]]["definitions"]["mismatched"] == 1
                        and report[key[0]]["programs"]["mismatched"] == 1, mode)
                results.append({"mutation": mode, "tool": "desugarDiff", "mismatches": 1})
            else:
                report = run_surface("surfaceCheck", [path, *single_tables, item["group"], item["name"]],
                                     temp / "report.json", 1)
                # 壊さない入力は準備の段で断られない（manifest に preparationRejected がない）ので、壊した入力が
                # 分類した拒否になったら、変異の照合を飛ばさずに失敗にする。
                require(report is not None, f"{mode}: mutation rejected at preparation instead of the check")
                require(rejected_as_expected(report, mode), f"{mode}: {report['result']}")
                results.append({"mutation": mode, "tool": "surfaceCheck", "error": report["result"]["error"]})
    (directory / "named-program-mutations-report.json").write_text(json.dumps(results, indent=2) + "\n")
    print("named checked programs: six hole/pipe mutations rejected for the intended reason")


def check_special_rejections(directory, original, tables):
    # 宣言名・実装の実名・辞書の内部名を独立に壊し、名前の検査そのものを確かめる。
    with tempfile.TemporaryDirectory(prefix="named-special-", dir=directory) as temp:
        temp = Path(temp)
        for mode in ("method-user", "method-dictionary", "operation"):
            suffix = "named_operations.bnt" if mode == "operation" else "named_methods.bnt"
            key = next(key for key in original.offsets if key[1].endswith(suffix))
            item = original.row(key)
            corpus = {**original.header, "inputs": [item]}
            single_tables = write_selected_tables(temp, tables, (item["group"], item["name"]))
            if mode == "method-user":
                surface = next(d["scope"]["inScope"]["surface"] for d in item["definitions"]
                               if d["scope"]["inScope"]["surface"]["method"] is not None)
                surface["header"]["names"][0] = "wrong"
            elif mode == "method-dictionary":
                method = next(m for c in item["classes"] for m in c["methods"]
                              if m["header"]["names"][0] == "%dict1")
                method["header"]["names"][0] = "wrong"
            else:
                item["ops"][0]["header"]["names"][0] = "wrong"
            path = temp / "corpus.json"
            path.write_text(json.dumps(corpus))
            report = run_surface("surfaceCheck", [path, *single_tables, item["group"], item["name"]],
                                 temp / "report.json", 1)
            # 壊した入力が準備の段の分類した拒否になったら、変異の照合を飛ばさずに失敗にする。
            require(report is not None, f"{mode}: mutation rejected at preparation instead of the check")
            require(rejected_as_expected(report, mode), f"{mode}: {report['result']}")
    print("named special export: three contract mutations rejected for the intended reason")


def calls(corpus):
    return corpus["inputs"][0]["definitions"]


def expression(definition):
    return definition["scope"]["inScope"]["surface"]["body"]["last"]["expr"]["returnE"]["inner"]


def check_rejections(directory, ordinary, static):
    # Rust が書き出した正常入力を一欄ずつ壊す。別の型エラーでの拒否にはしない。
    with tempfile.TemporaryDirectory(prefix="named-export-", dir=directory) as temp:
        temp = Path(temp)
        for mode in ("label", "position", "source-order", "hole", "partial", "inserted"):
            original, builtins, stdlib = static if mode in ("hole", "partial", "inserted") else ordinary
            corpus = copy.deepcopy(original)
            if mode in ("hole", "partial"):
                c = expression(calls(corpus)[0])["partialCall"]
                if mode == "hole": c["args"][0]["hole"]["label"] = "fake"
                else: c["names"] = ["b", "a"]
            elif mode == "inserted":
                expression(calls(corpus)[1])["pipe"]["rhs"]["call"]["positions"] = [0]
            else:
                definition = next(d for d in calls(corpus) if d["name"].startswith("sample ("))
                c = expression(definition)["call"]
                if mode == "label": c["labels"][0] = "fake"
                elif mode == "position": c["positions"] = [0, 0]
                else: c["args"].reverse()
            path = temp / "corpus.json"
            path.write_text(json.dumps(corpus))
            if mode == "source-order":
                report = run("desugarDiff", [path, builtins, stdlib], temp / "report.json", 1)
                require(len(report["mismatches"]) == 1, mode)
            else:
                stem = corpus["inputs"][0]["name"]
                report = run_surface("surfaceCheck", [path, builtins, stdlib, "golden", stem], temp / "report.json", 1)
                # 壊した入力が準備の段の分類した拒否になったら、変異の照合を飛ばさずに失敗にする。
                require(report is not None, f"{mode}: mutation rejected at preparation instead of the check")
                require(rejected_as_expected(report, mode), f"{mode}: {report['result']}")
    print("named export: six mutations rejected for the intended reason")


def check_extensible_package(directory):
    stem = 'extensible-package'
    corpus = read(directory / f'{stem}-corpus.json')
    item, = corpus['inputs']
    refs, = read(directory / f'{stem}-stdlib.json')['inputs']
    require((refs['group'], refs['name']) == (item['group'], item['name']), 'external package stdlib input')
    data_keys = [tuple(ref['keys']) for ref in refs['standardRefs'] if ref['kind'] == 'data']
    names = dict(data_keys)
    require(len(names) == len(data_keys), 'duplicate data binding')
    catalog = read(ROOT / 'Benitoite/Exchange/standard/catalog.json')
    standard = [d for d in catalog['data'] if d['extensible']]
    info = next(d for d in standard if d['typeName'] == 'IOErrorKind')
    require(info['package'] == 'stdlib' and info['extensible'], 'external IO type metadata')
    require([(d['typeName'], d['isRecord']) for d in standard] ==
            [('IOErrorKind', False), ('NetworkErrorKind', False), ('ParseError', True), ('ParseError', True), ('ConversionError', True)],
            'five extensible standard failure types')
    body = next(d['scope']['inScope']['surface'] for d in item['definitions']
                if 'inspect (' in d['name'])
    view = body['coverageView']
    require(body['package'] == 'package:Dep' and [names[name] for name in view] == [d['name'] for d in standard],
            'dependency body must include external IOErrorKind')
    io_key, = (name for name in view if names[name] == info['name'])
    require(item['constants'][0]['package'] == 'package:Dep', 'constant declaration package')
    with tempfile.TemporaryDirectory(prefix='benitoite-export-view-') as temp:
        temp = Path(temp)
        for tool in ('desugarDiff', 'builtinCheck', 'surfaceCheck', 'surfaceCheckAll'):
            broken = copy.deepcopy(corpus)
            target = next(d['scope']['inScope']['surface'] for d in broken['inputs'][0]['definitions']
                          if 'inspect (' in d['name'])
            target['coverageView'].remove(io_key)
            path = temp / 'corpus.json'
            path.write_text(json.dumps(broken))
            args = [path, directory / f'{stem}-builtins.json', directory / f'{stem}-stdlib.json']
            if tool == 'surfaceCheck': args += ['golden', stem]
            report = temp / f'{tool}.json'
            result = run(tool, args, report, status=2)
            message = json.dumps(result['preparationErrors']) if tool == 'surfaceCheckAll' else report.with_suffix('.log').read_text()
            require('coverage view/package mismatch' in message,
                    f'{tool}: omitted external IOErrorKind rejection')
        broken = read(directory / f'{stem}-coverage.json')
        broken['inputs'][0]['matches'][0]['coverageView'].remove(info['name'])
        path = temp / 'coverage.json'
        path.write_text(json.dumps(broken))
        report = temp / 'coverageProgramDiff.json'
        run('coverageProgramDiff', [path, directory / f'{stem}-builtins.json'], report, status=2)
        require('coverage view/package mismatch' in report.with_suffix('.log').read_text(),
                'coverageProgramDiff: omitted external IOErrorKind rejection')
    print('external package export: IOErrorKind view and constant declaration package agree')


def check_remaining_batch3(directory):
    # シェルの既存4入口に加え、残る旧Scope/Range/辞書/解決の4群を最終読者で照合する。
    # 外側の失敗を握りつぶさず、同じcheck_batch3の六入口とmanifestを再利用する。
    batch3 = runpy.run_path(str(Path(__file__).with_name("check_batch3.py")))
    for profile in ("k3", "k4", "m1", "t3"):
        batch3["check"](directory / "batch3" / profile,
                        directory / "batch3" / f"{profile}-exchange-results.json")
    # check_batch3 は check_named を別の名前空間で読むので、そこで記録した分類した拒否を最後の集計へ移す。
    PREPARATION_REJECTED.extend(batch3["SHARED"]["PREPARATION_REJECTED"])


def main(*, batch2_root=None):
    directory, coverage_dir = map(Path, sys.argv[1:])
    manifest = read(MANIFEST)
    memory_checkpoint("start")
    documents = [P1_SCOPE["named_program_document"](directory, role) for role in PROGRAM_ROLES[:3]]
    memory_checkpoint("program document indexes")
    scope = P1_SCOPE["named_scope"](directory, manifest, documents)
    scope.track()
    memory_checkpoint("P1 scope")
    batch2 = runpy.run_path(str(ROOT / "tests/test_batch2_exchange.py"))
    def batch2_directory(feature):
        return processor_root() / f"target/formal-batch2-{feature}" if batch2_root is None else batch2_root / feature

    for feature in ("op", "failure", "character"):
        batch2["check_rust"](batch2_directory(feature))
    failure = runpy.run_path(str(Path(__file__).with_name("check_failure.py")))
    failure["check"](batch2_directory("failure"))
    character = read(batch2_directory("character") / "corpus.json")
    require({i["name"]: len(i["definitions"]) for i in character["inputs"]} == manifest["batch2Character"]["definitions"], "batch2 character definitions")
    del character
    memory_checkpoint("batch2")
    # AtDelta.core_agrees の対応も、全比較の既存の最終読者から実行する。
    at = runpy.run_path(str(Path(__file__).with_name("check_at.py")))
    if batch2_root is None:
        at["selftest"]()
        at["check_directory"](directory / "at-entry")
        at["check_directory"](directory / "at-runtime")
        check_remaining_batch3(directory)
    else:
        for name in ("k3", "k4", "m1", "t3"):
            report = read(directory / "batch3" / f"{name}-exchange-results.json")
            require(report["inputs"] and report["surface_checks"] > 0, f"{name}: empty stage report")
    # P1 のバイト読者だけが受け入れた符号化を、旧版の UTF-8 の照合にも通ったことにはしない
    # （設計書 07-04「Tools and locations」）。
    documents = [doc if doc.is_utf8_text else P1_SCOPE["named_program_document"](directory, role, binary_json=False)
                 for role, doc in zip(PROGRAM_ROLES, documents)]
    documents.append(P1_SCOPE["named_program_document"](directory, "coverage", binary_json=False))
    check_routing(directory, manifest, documents)
    check_coverage_exports(coverage_dir, manifest["coverageExports"])
    memory_checkpoint("routing and independent coverage exports")
    check_width(directory, manifest["width"])
    memory_checkpoint("width")
    check_programs(directory, manifest, scope, prepared=batch2_root is not None, documents=documents)
    if batch2_root is None:
        outputs = {entry["stem"]: check_named(directory, entry, manifest["namedVersions"], scope)
                   for entry in manifest["named"]}
    else:
        outputs = {}
        for entry in manifest["named"]:
            stem = entry["stem"]
            report = directory / f"{stem}-surfaceCheck-report.json"
            scope.observe(("golden", stem), 0, report, "")
            require(scope.rows["golden", stem]["outcome"] == "accepted", f"{stem}: named input was not accepted")
            outputs[stem] = (read(directory / f"{stem}-corpus.json"), directory / f"{stem}-builtins.json",
                             directory / f"{stem}-stdlib.json")
    coverage = coverage_dir / "named-corpus.json"
    data = read(coverage)
    # 独立の網羅性は版 8、プログラムの網羅性は版 9 を読む。
    require(data["version"] == manifest["coverageExports"]["named-"]["version"], "coverage version")
    require(len(data["cases"]) == manifest["namedCoverageCases"], "coverage cases")
    report = run("coverageDiff", [coverage], coverage_dir / "named-report.json")
    require(report["matched"] == manifest["namedCoverageCases"] and report["mismatched"] == 0
            and report["fuelExhausted"] == 0, "named coverage")
    check_extensible_package(directory)
    check_rejections(directory, outputs["named-calls"], outputs["named-static-calls"])
    print("final routing, per-program exports and rejection checks passed; checking all independent coverage", flush=True)
    # 独立した全件の網羅性に差があっても、先に他の六入口と固定記録を照合する。
    # 全件一致の条件と失敗の終了状態は維持する（設計書 07-04「Correspondence with 01-12」）。
    if batch2_root is None:
        report = run("coverageDiff", [coverage_dir / "named-all-corpus.json"], coverage_dir / "named-all-report.json")
    else:
        report = read(coverage_dir / "report.json")
    require({k: report[k] for k in manifest["allCoverageReport"]} == manifest["allCoverageReport"], "all independent coverage")
    # view付きの全件はcheck-formal.shが先に比較済みであり、その報告の件数も固定する。
    future = read(coverage_dir / "future-report.json")
    require({k: future[k] for k in manifest["futureCoverageReport"]} == manifest["futureCoverageReport"],
            "all independent coverage with views")
    # 準備の段で断った表層の検査は、原因ごとの件数とともに残す（後段の受け入れで0件にする）。
    summary = preparation_summary()
    (directory / "surface-preparation-rejections.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"surface checks rejected at preparation: {summary['rejected']} {summary['causes']}")
    print("named export: manifest agrees; corpus 22, tables 10, independent coverage 8 and program coverage 9 match all six entries")


if __name__ == "__main__":
    main()
