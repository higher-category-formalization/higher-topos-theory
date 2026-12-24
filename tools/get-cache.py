#!/usr/bin/env python3
"""Run python tools/get-cache.py in the Book checkout. Python 3.10-3.13 needs
the zstandard package. Stop Lean first. Only .lake/build is replaced.
Run lake exe cache get separately for Mathlib.
"""
import os
import argparse
import hashlib
import json
import re
import subprocess
import tarfile
import tempfile
import urllib.error
import urllib.request
import shutil
import time
from contextlib import contextmanager, nullcontext
from pathlib import Path

PUBLIC = "https://pub-61199f833e894b3a98ffa1e00018d306.r2.dev"
REPO = "higher-category-formalization/higher-topos-theory"
MAX_BYTES = 5 * 1024**3
MAX_EXPANDED = 20 * 1024**3
MAX_FILES = 300000


def manifest(base, version, head, args):
    prefix = f"{base.rstrip('/')}/higher-topos-theory/{version}/"
    choices = [args.commit] if args.commit else ["latest"] if args.latest else [head, "latest"]
    for rev in choices:
        if rev != "latest" and not re.fullmatch("[a-f0-9]{40}", rev):
            raise ValueError("Expected full commit SHA")
        url = prefix + ("latest.json" if rev == "latest" else rev + "/manifest.json")
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "HCFP-Cache/1.0"}), timeout=30) as response:
                m = json.loads(response.read(65536))
        except urllib.error.URLError as exc:
            if rev != choices[-1] and (getattr(exc, "code", None) == 404
                                      or isinstance(exc.reason, FileNotFoundError)):
                continue
            raise
        if not (m["repository"] == REPO and m["toolchain"] == "leanprover/lean4:" + version
                and re.fullmatch("[a-f0-9]{40}", m["commit"])
                and rev in ("latest", m["commit"])
                and re.fullmatch(r"htt-[a-f0-9-]+\.tar\.zst", m["archive"])
                and re.fullmatch("[a-f0-9]{64}", m["sha256"])
                and all(type(m.get(key)) is int and 0 < m[key] <= cap
                        for key, cap in (("bytes", MAX_BYTES), ("files", MAX_FILES),
                                         ("unpacked_file_bytes", MAX_EXPANDED)))):
            raise ValueError("Unexpected HTT manifest")
        return m, prefix + m["commit"] + "/" + m["archive"]


def check_space(lake, m, download_only):
    # No new allocation for the old build: the backup is a same-volume rename.
    required = m["bytes"] + 64 * 1024**2
    if not download_only:
        required += m["unpacked_file_bytes"] + m["files"] * 4096
    free = shutil.disk_usage(lake).free
    if free < required:
        raise SystemExit(f"Insufficient space on {lake.resolve()}: need about "
                         f"{required:,} bytes including margin, have {free:,}.")


@contextmanager
def restore_lock(lake):
    lock = lake / "htt-restore.lock"
    backup = lake / f"build.backup-{time.time_ns()}"
    try:
        handle = lock.open("x", encoding="utf-8")
    except FileExistsError:
        raise SystemExit(
            f"Restore active or interrupted. Inspect {lock} for PID and backup path. "
            "Stop Lean/Lake and confirm the restore has exited. If .lake/build is "
            "missing, rename the recorded backup back to build if present. "
            "Remove the lock only after checking recovery."
        ) from None
    try:
        with handle:
            handle.write(f"PID {os.getpid()}\nBackup: {backup.resolve()}\n")
            handle.flush()
            os.fsync(handle.fileno())
        yield backup
    finally:
        if backup.exists() and not (lake / "build").exists():
            print(f"Recovery required: restore {backup} to {lake / 'build'} before removing {lock}.")
        else:
            lock.unlink()


def download(path, url, m):
    digest = hashlib.sha256()
    with path.open("xb") as f, urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "HCFP-Cache/1.0"}), timeout=120) as response:
        while chunk := response.read(1024**2):
            if f.tell() + len(chunk) > m["bytes"]:
                raise ValueError("Oversized archive")
            digest.update(chunk)
            f.write(chunk)
    if path.stat().st_size != m["bytes"] or digest.hexdigest() != m["sha256"]:
        raise ValueError("Archive checksum or length mismatch")


def unpack(path, work, m):
    try:
        from compression import zstd
    except ImportError:
        import zstandard as zstd
    total = count = 0
    with zstd.open(path, "rb") as stream, tarfile.open(fileobj=stream, mode="r|") as tar:
        for entry in tar:
            parts = entry.name.split("/")
            total += entry.size
            count += 1
            if (not entry.isfile() or entry.size < 0 or total > m["unpacked_file_bytes"]
                    or count > m["files"]
                    or not entry.name.startswith((".lake/build/lib/lean/", ".lake/build/ir/"))
                    or not entry.name.endswith((".olean", ".ilean", ".private", ".server",
                                                ".trace", ".ir", ".sig", ".c", ".hash"))
                    or any(not p or p.endswith((".", " ")) or re.search(r"[:\\\x00-\x1f]", p)
                           or (os.name == 'nt' and (os.path.isreserved(p) if hasattr(os.path, "isreserved") else Path(p).is_reserved())) for p in parts)):
                raise ValueError(f"Invalid cache member {entry.name!r}")
            target = work.joinpath(*parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(entry) as src, target.open("xb") as dest:
                shutil.copyfileobj(src, dest)
    if not count or count != m["files"] or total != m["unpacked_file_bytes"]:
        raise ValueError("Incomplete cache")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--latest", action="store_true", help="Prefer newest same-toolchain cache")
    choice.add_argument("--commit", help="Require a specific full Book SHA")
    parser.add_argument("--base-url", default=PUBLIC, help="Trusted mirror root")
    parser.add_argument("--download-only", action="store_true")
    args = parser.parse_args()
    toolchain = Path("lean-toolchain").read_text().strip()
    if not re.fullmatch(r"leanprover/lean4:v[\w.-]+", toolchain) or not Path("HigherToposTheory.lean").exists():
        parser.error("Run from the HTT repository root")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    m, url = manifest(args.base_url, toolchain.split(":")[1], head, args)
    print("HTT", m["commit"], "exact HEAD" if head == m["commit"] else "warm start", m["bytes"], "bytes")
    lake = Path(".lake")
    lake.mkdir(exist_ok=True)
    guard = nullcontext() if args.download_only else restore_lock(lake)
    with guard as backup, tempfile.TemporaryDirectory(dir=lake) as tmp:
        check_space(lake, m, args.download_only)
        work = Path(tmp)
        path = work / m["archive"]
        download(path, url, m)
        if args.download_only:
            dest = lake / path.name
            path.replace(dest)
            print(dest, m["sha256"])
            return
        unpack(path, work, m)
        build = lake / "build"
        try:
            if build.exists():
                build.rename(backup)
                print("Previous build saved at", backup)
            (work / ".lake/build").rename(build)
        except BaseException:
            if backup.exists() and not build.exists():
                backup.rename(build)
            raise
        print("Installed", m["files"], "files. Lake will check freshness on your next build.")


if __name__ == "__main__":
    main()
