"""形式化と処理系の作業ツリーの根を求める。"""

from dataclasses import dataclass
import os
from pathlib import Path


FORMAL = "formal"
PROCESSOR = "processor"
REPOSITORIES = (PROCESSOR, FORMAL)


def formal_root():
    return Path(__file__).resolve().parents[2]


def _processor_location(formal=None, *, environ=None):
    if formal is None:
        formal = formal_root()
    env = os.environ if environ is None else environ
    configured = env.get("BENITOITE_REPO")
    return (Path(configured) if configured else formal.parent / "Benitoite").resolve()


def processor_root(formal=None, *, environ=None):
    root = _processor_location(formal, environ=environ)
    manifest = root / "crates/benitoite-cli/Cargo.toml"
    if not manifest.is_file():
        raise ValueError(f"processor repository {root}: missing {manifest.relative_to(root)}")
    return root


def redact_repository_paths(text, *, processor_marker="<wt>"):
    # 既定の並べ方では処理系の根が形式化の根の文字列の接頭辞になる。
    # エラーの処理でも使うので、処理系の manifest の存在は要求しない。
    formal = formal_root()
    roots = ((formal, "<formal>"), (_processor_location(formal), processor_marker))
    for root, marker in sorted(roots, key=lambda pair: -len(str(pair[0]))):
        text = text.replace(str(root), marker)
    return text


@dataclass(frozen=True)
class RepositoryRoots:
    formal: Path
    processor: Path

    def path(self, repo):
        if repo == FORMAL:
            return self.formal
        if repo == PROCESSOR:
            return self.processor
        raise ValueError(f"unknown repository role: {repo}")


def resolve_roots(*, environ=None):
    formal = formal_root()
    return RepositoryRoots(formal, processor_root(formal, environ=environ))


# 全比較が共有の Lake のロックを使うときのラッパー（環境変数 BENITOITE_FORMAL_LAKE_WRAPPER）。lake と、
# Lean で作った比較の実行ファイルの起動を、その下に置く。
LAKE_WRAPPER = "BENITOITE_FORMAL_LAKE_WRAPPER"
_WRAPPED_LEAN_TOOLS = frozenset({"desugarDiff", "builtinCheck", "coverageDiff", "coverageProgramDiff",
                                 "surfaceCheck", "surfaceCheckAll", "intervalDiff"})


def lake_launch(argv, cwd, env, formal):
    """ラッパーがあれば、lake と Lean の比較の実行ファイルの起動の引数をその下に置く。

    返すのは起動の引数と作業ディレクトリである。ラッパーが無いか、ほかの道具なら、そのまま返す。全比較の
    段の起動（formal_plan._execute）と、段の台本の中の起動（formal_regex_nfa.py）が共に使う。
    """
    wrapper = env.get(LAKE_WRAPPER)
    if not wrapper:
        return argv, cwd
    if argv[0] == "lake":
        return [wrapper, "codex-r50", *argv[1:]], cwd
    if Path(argv[0]).name in _WRAPPED_LEAN_TOOLS:
        return [wrapper, "codex-r50", "env", str(Path(argv[0]).resolve()), *argv[1:]], formal
    return argv, cwd
