"""Build a Book-only cache in a clean, disposable Linux checkout."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tarfile
import tomllib

from ci.join_upgrade import TOOLCHAIN, check_lock, check_resolved, check_tree, git

LIB = Path(".lake/build/lib/lean")
IR = Path(".lake/build/ir")
BOOK = Path("HigherToposTheory")


def check_environment(root):
    requirements = tomllib.loads((root / "lakefile.toml").read_text())["require"]
    shared = next(r["rev"] for r in requirements if r["name"] == "lean-formalizations")
    packages = check_lock(root, shared)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=root, text=True)
    print(version, flush=True)
    if f"version {TOOLCHAIN.split(':v')[1]}, x86_64-unknown-linux-gnu," not in version:
        raise ValueError("wrong resolved Lean version or architecture")
    check_resolved(root, packages)
    return packages


def payload(root, outputs, read_hash):
    """Derive file names from trusted source paths and Lake 4.36 output kinds."""
    sources = [root / BOOK.with_suffix(".lean"), *(root / BOOK).rglob("*.lean")]
    for src in sources:
        stem = src.relative_to(root).with_suffix("")
        trace = LIB / stem.with_suffix(".trace")
        yield trace
        out = outputs(trace)
        if not isinstance(out.get("m"), bool):
            raise ValueError(f"Missing module flag in {trace}")
        parts = ["olean", "olean.server", "olean.private"] if out["m"] else ["olean"]
        if len(out["o"]) != len(parts):
            raise ValueError(f"Incomplete olean outputs in {trace}")
        artifacts = dict(zip(parts, out["o"]))
        artifacts.update({"ilean": out["i"], "c": out["c"]})
        if out["m"]:
            artifacts.update({"ir": out["r"], "ir.sig": out["rs"]})
        if "b" in out:
            artifacts["bc"] = out["b"]
        for ext, descriptor in artifacts.items():
            path = (IR if ext in {"c", "bc"} else LIB) / stem.with_suffix("." + ext)
            sidecar = Path(str(path) + ".hash")
            value = read_hash(sidecar).strip()
            if not re.fullmatch(r"[0-9a-f]{16}", value) or descriptor != f"{value}.{ext}":
                raise ValueError(f"Inconsistent trace and hash for {path}")
            yield path
            yield sidecar


def pack_paths(root):
    def checked(path):
        file = root / path
        if not file.is_file() or file.resolve() != file.absolute():
            raise ValueError(f"Missing or linked Book output: {path}")
        return file

    paths = payload(root, lambda p: json.loads(checked(p).read_bytes())["outputs"],
                    lambda p: checked(p).read_text())
    return sorted(checked(p) for p in paths)


def check_archive(root, archive):
    """Check a previously attested download without extracting any member."""
    seen, traces, hashes = set(), {}, {}
    with subprocess.Popen(["zstd", "-dc", "--", archive], stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as tar:
            for entry in tar:
                path = Path(entry.name)
                if (not entry.isfile() or path in seen or path.is_absolute() or ".." in path.parts
                        or str(path) != entry.name):
                    raise ValueError(f"Unexpected archive member: {entry.name}")
                seen.add(path)
                if path.suffix == ".trace":
                    traces[path] = json.load(tar.extractfile(entry))["outputs"]
                elif path.suffix == ".hash":
                    if entry.size > 32:
                        raise ValueError(f"Invalid hash file: {path}")
                    hashes[path] = tar.extractfile(entry).read().decode("ascii")
        while block := proc.stdout.read(65536):
            if block.strip(b"\0"):
                raise ValueError("Unexpected data after archive")
        if proc.wait():
            raise ValueError("Invalid zstd stream")
    try:
        expected = set(payload(root, traces.__getitem__, hashes.__getitem__))
    except KeyError as e:
        raise ValueError(f"Missing Book output or trace field: {e}") from e
    if seen != expected:
        raise ValueError(f"Unexpected or missing archive members: {sorted(seen ^ expected)[:5]}")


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
    paths = pack_paths(root)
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-archive", type=Path, help="Inspect an attested archive before extraction")
    args = parser.parse_args()
    if args.check_archive:
        sha = git(root, "rev-parse", "HEAD")
        check_tree(root, sha)
        if args.check_archive.name != f"htt-{sha}-linux-x64.tar.zst":
            raise ValueError("Wrong archive for this revision")
        check_environment(root)
        check_archive(root, args.check_archive)
        print("Checked Book archive layout and trace inventory. Verify provenance separately.")
        return
    sha = os.environ["GITHUB_SHA"]
    check_tree(root, sha)
    if (root / ".lake").exists():
        raise ValueError("Expected a fresh checkout")
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"

    def lake(*args):
        subprocess.run(["lake", *args], check=True)

    subprocess.run([sys.executable, "tools/generate_root.py", "--check"], check=True)
    packages = check_environment(root)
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
