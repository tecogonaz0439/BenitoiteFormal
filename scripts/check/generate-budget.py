"""既定の解析上限を実ソースで検査する。大きな入力は target にだけ生成する。"""
import argparse
import hashlib
import json
from pathlib import Path

from repo_roots import processor_root


def padding(count):
    # AtScopeLower.lowerArms / AtScopeLower.rejoin: 枝ごとに状態だけを戻し、費用は累積する。
    # 連続した一万超の bind の代わりに32個ずつの平たい腕に置く。意味と費用は保つ。
    arms = []
    for arm, start in enumerate(range(0, count, 32)):
        arms.append(f" case {arm} ->\n" + "".join(f' bind padding{i} <- Scope.checkPathInAt(bases: bases, pattern: "{{root}}/a", path: input)\n' for i in range(min(32, count-start))) + " ()\n")
    return " match 0 with\n" + "".join(arms) + " case _ -> ()\n end match\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--probe", type=int)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    root = processor_root() / "crates/benitoite-cli/tests/desugar_export/at-entry"
    base = (root / "based-projection.bnt").read_text().replace("bind checked <-", 'bind checked: Result[Scope.PathIn["{root}/a"], Scope.ScopeError] <-')
    base = base.replace("input: String)", "input: String, pattern: String)")
    start, tail = base.split(" bind checked", 1)
    cases = []
    artifacts = []

    def add(name, source, accepted, operations):
        path = args.output / (name + ".bnt")
        path.write_text(source)
        row = {"name":name,"accepted":accepted,"lean":"AtScopeLower.lowerArms / AtScopeLower.Run.step / AtScopeLower.Run.enter", "sourceOperationCeiling":operations}
        if not accepted:
            # 同じ At を Top で選択した受理対照から、元の非 Top の添字だけを戻す。
            counterpart = source.replace('Scope.PathIn["{root}/a"]', "Scope.PathIn")
            counterpart = counterpart.replace('bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: "{root}/a",', 'bind checked: Result[Scope.PathIn, Scope.ScopeError] <- Scope.checkPathInAt(bases: bases, pattern: pattern,')
            cp = args.output / (name + "-counterpart.bnt")
            cp.write_text(counterpart)
            row.update(counterpart=cp.name, code="E0519", mutation={"atPattern":"{root}/a", "replaceTop":{"based":{"base":"root","pattern":{"exact":["a"]}}}})
        cases.append(row)

    if args.probe is not None:
        add("budget-probe", start + padding(args.probe) + " bind checked" + tail, True, args.probe * 4 + 6)
    else:
        # check は4操作、Ok は2操作。16,376+6が本体上限16,384の直前。
        add("budget-at-limit", start + padding(4094) + " bind checked" + tail, True, 16382)
        add("budget-past-limit", start + padding(4095) + " bind checked" + tail, False, 16384)
        # 各ラムダの本体は上限内、四つで whole=65,536。外側で超過させてから五つ目の内側へ入る。
        chunk = "lambda() -> String\n" + padding(4096) + ' return "padding"\n end lambda'
        inner = 'lambda() -> String\n bind checked' + tail.removesuffix("end function\n").rstrip() + "\n end lambda"
        whole = start + "".join(" bind _ <- invoke(action: " + chunk + ")\n" for _ in range(4))
        whole += ' bind exhausted <- Scope.checkPathInAt(bases: bases, pattern: "{root}/a", path: input)\n'
        whole += " return invoke(action: " + inner + ")\nend function\n"
        whole += "function invoke(action: function() -> String) -> String\n return action()\nend function\n"
        add("budget-whole-inner", whole, False, 65536)
    (args.output / "cases.json").write_text(json.dumps(cases, indent=2)+"\n")
    for path in sorted(args.output.glob("*.bnt")):
        raw = path.read_bytes()
        artifacts.append({"file":path.name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()})
    (args.output / "source-artifacts.json").write_text(json.dumps(artifacts, indent=2)+"\n")
    print(json.dumps(artifacts))


if __name__ == "__main__":
    main()
