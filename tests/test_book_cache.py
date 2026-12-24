import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from ci.book_cache import check_archive, check_environment, pack


@unittest.skipUnless(shutil.which("zstd") and shutil.which("tar"), "tar and zstd required")
class CacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.lib = self.root / ".lake/build/lib/lean"
        self.ir = self.root / ".lake/build/ir"
        self.files = []
        for base in (self.root, self.lib, self.ir):
            (base / "HigherToposTheory").mkdir(parents=True)
        for name in ("HigherToposTheory", "HigherToposTheory/A"):
            (self.root / (name + ".lean")).write_text("module\n")
            self.module(name)
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")

    def module(self, name):
        def artifact(extension, directory=self.lib):
            path = directory / (name + "." + extension)
            path.write_bytes(b"artifact")
            sidecar = Path(str(path) + ".hash")
            sidecar.write_text("0123456789abcdef")
            self.files.extend([path, sidecar])
            return "0123456789abcdef." + extension

        outputs = {"m": True, "o": [artifact(ext) for ext in ("olean", "olean.server", "olean.private")],
                   "i": artifact("ilean"), "rs": artifact("ir.sig"), "r": artifact("ir"),
                   "c": artifact("c", self.ir)}
        if name.endswith("/A"):
            outputs["b"] = artifact("bc", self.ir)
        trace = self.lib / (name + ".trace")
        trace.write_text(json.dumps({"outputs": outputs}))
        self.files.append(trace)

    def test_narrow_archive(self):
        for name in ["Examples.olean", "tests.olean", "HigherToposTheoryTests.olean"]:
            (self.lib / name).write_text("sample")
        (self.ir / "HigherToposTheory/A.setup.json").write_text("{}")
        (self.ir / "tests.c").write_text("unrelated")
        digest = pack(self.root, "ab" * 20, self.root)
        meta = json.loads((self.root / "metadata.json").read_text())
        archive = self.root / meta["archive"]
        self.assertEqual(meta["book"], "ab" * 20)
        self.assertEqual(meta["sha256"], digest)
        self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(), digest)
        files = subprocess.check_output(["tar", "--zstd", "-tf", archive], text=True)
        self.assertCountEqual(files.splitlines(), [str(p.relative_to(self.root)) for p in self.files])
        check_archive(self.root, archive)

    def test_missing_or_linked_root(self):
        (self.lib / "HigherToposTheory.olean").unlink()
        with self.assertRaises(ValueError):
            pack(self.root, "test", self.root)
        (self.lib / "HigherToposTheory.olean").symlink_to(self.root / "lean-toolchain")
        with self.assertRaises(ValueError):
            pack(self.root, "test", self.root)

    def test_missing_c_or_inconsistent_hash(self):
        sidecar = self.ir / "HigherToposTheory/A.c.hash"
        sidecar.write_text("f" * 16)
        with self.assertRaisesRegex(ValueError, "Inconsistent"):
            pack(self.root, "test", self.root)
        sidecar.write_text("0123456789abcdef")
        (self.ir / "HigherToposTheory/A.c").unlink()
        with self.assertRaisesRegex(ValueError, "Missing"):
            pack(self.root, "test", self.root)

    def test_check_all_members_before_extracting(self):
        duplicate = str(self.files[0].relative_to(self.root))
        for name, kind in [("unexpected", tarfile.REGTYPE), (duplicate, tarfile.REGTYPE),
                           ("/absolute", tarfile.REGTYPE), ("../parent", tarfile.REGTYPE),
                           ("link", tarfile.SYMTYPE), ("link", tarfile.LNKTYPE)]:
            with self.subTest(name=name, kind=kind):
                data = io.BytesIO()
                with tarfile.open(fileobj=data, mode="w") as tar:
                    for file in self.files:
                        tar.add(file, arcname=str(file.relative_to(self.root)))
                    extra = tarfile.TarInfo(name)
                    extra.type = kind
                    tar.addfile(extra)
                archive = self.root / "test.tar.zst"
                archive.write_bytes(subprocess.check_output(["zstd", "-c"], input=data.getvalue()))
                with self.assertRaises(ValueError):
                    check_archive(self.root, archive)

    @patch("ci.book_cache.check_lock")
    @patch("ci.book_cache.subprocess.check_output")
    def test_wrong_version_or_platform(self, resolve, check_lock):
        (self.root / "lakefile.toml").write_text('[[require]]\nname="lean-formalizations"\nrev="test"')
        for version in ("4.35.0, x86_64-unknown-linux-gnu", "4.36.0, aarch64-unknown-linux-gnu"):
            resolve.return_value = f"Lean (version {version}, Release)"
            with self.assertRaisesRegex(ValueError, "version or architecture"):
                check_environment(self.root)
