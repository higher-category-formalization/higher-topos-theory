import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from ci.book_cache import pack


@unittest.skipUnless(shutil.which("zstd") and shutil.which("tar"), "tar and zstd required")
class CacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.lib = self.root / ".lake/build/lib/lean"
        (self.lib / "HigherToposTheory").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")

    def test_narrow_archive(self):
        for name in ["HigherToposTheory.olean", "HigherToposTheory/A.trace",
                     "Examples.olean", "tests.olean", "HigherToposTheoryTests.olean"]:
            (self.lib / name).write_text("sample")
        digest = pack(self.root, "ab" * 20, self.root)
        meta = json.loads((self.root / "metadata.json").read_text())
        archive = self.root / meta["archive"]
        self.assertEqual(meta["book"], "ab" * 20)
        self.assertEqual(meta["sha256"], digest)
        self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(), digest)
        files = subprocess.check_output(["tar", "--zstd", "-tf", archive], text=True)
        self.assertEqual(set(files.splitlines()), {".lake/build/lib/lean/HigherToposTheory.olean",
                                                  ".lake/build/lib/lean/HigherToposTheory/A.trace"})

    def test_missing_or_linked_root(self):
        with self.assertRaises(ValueError):
            pack(self.root, "test", self.root)
        (self.lib / "HigherToposTheory.olean").symlink_to(self.root / "lean-toolchain")
        with self.assertRaises(ValueError):
            pack(self.root, "test", self.root)
