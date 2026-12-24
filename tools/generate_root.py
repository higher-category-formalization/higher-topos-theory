"""Generate the Book root without changing the pre-migration public API."""

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PRELUDE = "module\n\npublic import Mathlib.AlgebraicTopology.SimplicialSet.Basic\n"


def render(repo: Path) -> str:
    tree = repo / "HigherToposTheory"
    sources = {p.relative_to(tree).with_suffix("").as_posix()
               for p in tree.rglob("*.lean") if p.is_file()}
    if not sources:
        raise ValueError(f"No Book modules under {tree}")
    # A fixed snapshot of 93779082, never appended to by workers.
    snapshot = (repo / "tools/root_legacy.txt").read_text(encoding="utf-8")
    direct, indirect = snapshot.split("\n---\n")
    ordered = [name for name in direct.splitlines() if name in sources]
    added = sources.difference(ordered, indirect.splitlines())
    for name in sorted(added):
        if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", part)
                   for part in name.split("/")):
            raise ValueError(f"Unsupported module path: {name}")
        ordered.append(name)
    return PRELUDE + "".join(
        f"public import HigherToposTheory.{name.replace('/', '.')}\n"
        for name in ordered
    )


def main(repo: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="update the working tree")
    mode.add_argument("--check", action="store_true", help="fail on a stale root")
    args = parser.parse_args()
    path = repo / "HigherToposTheory.lean"
    expected = render(repo)
    if path.exists() and path.read_text(encoding="utf-8") == expected:
        return 0
    if args.check:
        print("Stale Book root. Run python tools/generate_root.py --write", file=sys.stderr)
        return 1
    path.write_text(expected, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
