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
