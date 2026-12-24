import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools.generate_root import main, render, PRELUDE


class RootTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.tree = self.repo / "HigherToposTheory"
        self.tree.mkdir()
        (self.repo / "tools").mkdir()
        (self.repo / "tools/root_legacy.txt").write_text("Z\nB\n---\nIndirect\n")
        for name in ["B", "Z", "Indirect"]:
            (self.tree / f"{name}.lean").touch()

    def run_mode(self, mode):
        with patch("sys.argv", ["generate_root.py", mode]):
            return main(self.repo)

    def test_legacy_order_and_visibility(self):
        self.assertEqual(render(self.repo), PRELUDE +
                         "public import HigherToposTheory.Z\n"
                         "public import HigherToposTheory.B\n")

    def test_add_remove_check_and_repeat(self):
        root = self.repo / "HigherToposTheory.lean"
        self.assertEqual(self.run_mode("--write"), 0)
        original = root.read_bytes()
        (self.tree / "Z.lean").unlink()
        (self.tree / "Nested").mkdir()
        (self.tree / "Nested/New.lean").touch()
        (self.tree / "A.lean").touch()
        (self.tree / "Other.txt").touch()
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.run_mode("--check"), 1)
        self.assertEqual(root.read_bytes(), original)
        self.assertEqual(self.run_mode("--write"), 0)
        self.assertEqual(root.read_text(), PRELUDE +
                         "public import HigherToposTheory.B\n"
                         "public import HigherToposTheory.A\n"
                         "public import HigherToposTheory.Nested.New\n")
        self.assertEqual(self.run_mode("--check"), 0)
        before = root.stat().st_mtime_ns
        self.assertEqual(self.run_mode("--write"), 0)
        self.assertEqual(root.stat().st_mtime_ns, before)

    def test_malformed_module(self):
        (self.tree / "Bad.Name.lean").touch()
        with self.assertRaises(ValueError):
            render(self.repo)

    def test_empty_tree(self):
        for source in self.tree.glob("*.lean"):
            source.unlink()
        with self.assertRaises(ValueError):
            render(self.repo)
