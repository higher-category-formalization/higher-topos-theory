"""Build a Book-only cache in a clean, disposable Linux checkout."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tomllib

from ci.join_upgrade import check_lock, check_resolved, check_tree


def warm_mathlib(root, lake):
    # Same scoped cache as the historical join replay, which has its own push trigger.
    imports = set()
    for folder in [root / "HigherToposTheory", root / ".lake/packages/lean-formalizations/LeanFormalizations"]:
        for file in folder.rglob("*.lean"):
            imports.update(re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?(Mathlib\.[\w.]+)\s*$",
                                      file.read_text(), re.MULTILINE))
    if not imports:
        raise ValueError("no Mathlib imports found")
    lake("exe", "cache", "get", *sorted(imports))


def pack(root, sha, destination):
    """Archive compiled Book modules only. Keep dependencies and tests local."""
    lib = root / ".lake/build/lib/lean"
    paths = sorted(p for p in lib.rglob("*") if p.is_file() and
                   (p.relative_to(lib).parts[0] == "HigherToposTheory" or
                    (p.parent == lib and p.name.startswith("HigherToposTheory."))))
    if lib / "HigherToposTheory.olean" not in paths:
        raise ValueError("Missing Book root")
    if any(p.is_symlink() or not p.resolve().is_relative_to(lib.resolve()) for p in paths):
        raise ValueError("Unexpected link in build output")
    archive = destination / f"htt-{sha}-linux-x64.tar.zst"
    subprocess.run(["tar", "--zstd", "--hard-dereference", "-cf", str(archive),
                    "--null", "--no-recursion", "-T", "-"], cwd=root, check=True,
                   input=b"".join(os.fsencode(p.relative_to(root)) + b"\0" for p in paths))
    with archive.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    metadata = {"book": sha, "archive": archive.name, "sha256": digest,
                "toolchain": (root / "lean-toolchain").read_text().strip(),
                "manifest_sha256": hashlib.sha256((root / "lake-manifest.json").read_bytes()).hexdigest()}
    (destination / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return digest


def main():
    root = Path.cwd()
    sha = os.environ["GITHUB_SHA"]
    check_tree(root, sha)
    if (root / ".lake").exists():
        raise ValueError("Expected a fresh checkout")
    requirements = tomllib.loads((root / "lakefile.toml").read_text())["require"]
    shared = next(r["rev"] for r in requirements if r["name"] == "lean-formalizations")
    packages = check_lock(root, shared)
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"

    def lake(*args):
        subprocess.run(["lake", *args], check=True)

    subprocess.run([sys.executable, "tools/generate_root.py", "--check"], check=True)
    lake("env", "lean", "--version")
    check_resolved(root, packages)
    warm_mathlib(root, lake)
    lake("--wfail", "build")
    lake("env", "lean", "tests/AxiomAudit.lean")
    check_tree(root, sha)
    check_resolved(root, packages)
    out = Path(os.environ["RUNNER_TEMP"]) / "htt-cache"
    out.mkdir()
    digest = pack(root, sha, out)
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print("digest=sha256:" + digest, file=f)


if __name__ == "__main__":
    main()
