import contextlib
import io
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools import batch_preflight as batch


class BatchTests(unittest.TestCase):
    def test_ancestry_not_pr_number(self):
        rows = [dict(number=n, headRefOid=sha) for n, sha in
                [(9, "parent"), (1, "child"), (12, "child"), (13, "missing")]]
        self.assertEqual(batch.stack_order(["parent", "mid", "child"], rows), [9, 1, 12])

    def test_annotations_and_private_names(self):
        diff = """+++ b/A.lean
+@[expose] def PresentableHasPullbacks : Prop :=
+private def prR := 0
+abbrev prR := 1
+noncomputable def X.catInfinityEdgeFunctor (e : E) :=
+-- def hidden := 1
+private theorem internal : True := trivial
"""
        self.assertEqual(batch.names(diff), {
            k: {"A.lean"} for k in ("PresentableHasPullbacks", "prR", "X.catInfinityEdgeFunctor")})

    @patch("tools.batch_preflight.diff")
    def test_qualified_rename_before_short_name_matching(self, diff):
        diff.side_effect = [
            "--- a/A.lean\n+++ b/A.lean\n-def Old.reusable := 1\n+def New.reusable := 1\n",
            "+++ b/B.lean\n+def New.reusable := 2\n",
        ]
        hits = batch.compare(batch.additions("base", "candidate"), batch.additions("base", "other"))
        self.assertEqual(list(hits), [("reusable", "A.lean", "B.lean")])

    @patch("tools.batch_preflight.diff")
    def test_namespace_change_with_no_new_headers(self, diff):
        diff.return_value = ("--- a/A.lean\n+++ b/A.lean\n-namespace Old\n+namespace New\n"
                             "diff --git a/B.lean b/B.lean\n--- /dev/null\n+++ b/B.lean\n+namespace N\n")
        edits = set()
        self.assertEqual(batch.additions("base", "head", edits), {})
        self.assertEqual(edits, {"A.lean"})

    @patch("tools.batch_preflight.diff")
    def test_ignore_shared_stack_and_header_edits(self, diff):
        diff.return_value = """--- a/A.lean
+++ b/A.lean
-def a := 1
+def a := 2
+def b := 3
"""
        new = batch.additions("base", "head")
        self.assertEqual(new, {"b": {"A.lean"}})
        self.assertEqual(list(batch.compare(new, new)), [])
        self.assertEqual(list(batch.compare(new, {"b": {"B.lean"}})), [("b", "A.lean", "B.lean")])

    def test_only_new_paths_on_both_sides(self):
        self.assertEqual(list(batch.compare({"t": {"Old", "A"}}, {"t": {"Old", "B"}})),
                         [("t", "A", "B")])

    def test_private_imports_live_header_only(self):
        source = """module
prelude
-- import all Fake.Line
/- outer
  /- nested
     import all Fake.Nested
  -/
  import all Fake.Outer
-/
public import Shared.Ordinary
meta import all Shared.Meta
public meta import all Shared.Both
/- lead -/ import /- mid -/ all Shared.Inline -- suffix
import
  all Shared.Multiline
import all Shared.Meta -- repeated edge
public section
def s := "import all Fake.String"
"""
        self.assertEqual(batch.private_imports(source), {
            "Shared.Meta": 11,
            "Shared.Both": 12,
            "Shared.Inline": 13,
            "Shared.Multiline": 14,
        })
        self.assertEqual(batch.private_imports("module\n/- open\nimport all Fake.Edge\n"), {})
        self.assertEqual(batch.private_imports("\n\nmodule\n-- /-\nimport all Shared.Blank\n"),
                         {"Shared.Blank": 5})
        self.assertEqual(batch.private_imports("module\nimport all Shared.«Quoted name»\n"),
                         {"Shared.«Quoted name»": 2})

    def test_private_import_names_with_bang_and_question_mark(self):
        self.assertEqual(batch.private_imports(
            "module\nimport all A!\nimport all B\nimport all Group?.Member!\n"),
            {"A!": 2, "B": 3, "Group?.Member!": 4})
        self.assertEqual(batch.private_imports("module\npublic import A?\nimport all B\n"),
                         {"B": 3})


class DeltaTests(unittest.TestCase):
    """Tiny real Git trees, including a change made inside a merge commit."""

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = patch.object(batch, "ROOT", Path(folder.name))
        root.start()
        self.addCleanup(root.stop)
        batch.git("init", "-q")
        self.path = "HigherToposTheory/Claim.lean"
        self.source = "private theorem claim : True := by\n  trivial\n"
        self.header = ",".join(batch.FIELDS) + "\n"
        self.row = '1.1.1.1,Lemma,1.1.1,1,1,proved,claim,"one,\ntwo"\n'
        self.other = "1.1.1.2,Lemma,1.1.1,2,2,planned,,pending\n"
        self.base = self.tree({batch.LEDGER: self.header + self.other})
        self.head = self.tree({self.path: self.source,
                               batch.LEDGER: self.header + self.row + self.other}, self.base)

    def tree(self, files, *parents):
        for name, content in files.items():
            path = batch.ROOT / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(content)
        batch.git("add", ".")
        args = [arg for parent in parents for arg in ("-p", parent)]
        return batch.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                         "commit-tree", batch.git("write-tree"), *args, "-m", "fixture")

    def report(self, candidate, points, reviewed=None):
        log = set(batch.git("rev-list", candidate, "^" + self.base).splitlines())
        return "\n".join(batch.review_deltas(self.base, candidate, log, points, reviewed or {}))

    def test_merge_resolution_and_unattributed_edits(self):
        candidate = self.tree({self.path: self.source.replace("trivial", "exact True.intro"),
                               "Other.lean": "def extra := 3\n",
                               batch.LEDGER: self.header + self.other.replace("planned", "proved")
                               + self.row}, self.base, self.head)
        report = self.report(candidate, {12: self.head})
        self.assertIn("Possible proof edit at L2", report)
        self.assertIn("Other.lean", report)
        self.assertIn("No matching comparison point", report)
        self.assertIn("final proved", report)
        self.assertNotIn("1.1.1.1", report)  # unchanged despite reordering

    def test_changed_ledger_scope_and_full_reversion(self):
        candidate = self.tree({batch.LEDGER: self.header + self.other
                               + self.row.replace("proved", "planned")}, self.head)
        self.assertIn("proved → planned", self.report(candidate, {1: self.head}))
        note = self.tree({batch.LEDGER: self.header + self.other
                          + self.row.replace("two", "three")}, candidate)
        self.assertIn("proved, row edited", self.report(note, {1: self.head}))
        restored = batch.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                             "commit-tree", self.base + "^{tree}", "-p", note, "-m", "restore")
        report = self.report(restored, {1: self.head})
        self.assertIn("proved → missing", report)
        self.assertIn("removed or mode changed", report)

    def test_stack_match_never_suppresses_explicit_review(self):
        child = self.tree({self.path: self.source.replace("True", "False")}, self.head)
        points = {12: self.head, 4: child}
        report = self.report(child, points)
        self.assertIn("1 overlapping", report)
        self.assertIn("| #12 | #4 |", report)
        report = self.report(child, points, {12: self.head})
        self.assertIn("Recheck statement", report)
        self.assertNotIn("<details>", report)

    def test_moved_and_absent_review_revisions(self):
        newer = self.tree({self.path: "def new := 1\n"}, self.head)
        pulls = [dict(number=17, isDraft=False, headRefOid=newer)]
        live = "\n".join(batch.preview(self.base, newer, pulls, {17: self.head}))
        self.assertIn("Hold #17", live)
        self.assertIn("Current head " + newer, live)
        self.assertIn("supplied review SHA", live)
        self.assertIn("absent", self.report(self.head, {17: newer}, {17: newer}))
        with self.assertRaises(SystemExit):
            batch.review_points(["17=" + self.head[:8]])
        with self.assertRaises(SystemExit):
            batch.review_points(["17=" + self.head, "17=" + newer])

    def test_ledger_ambiguity_stops_report(self):
        bad = self.tree({batch.LEDGER: self.header + self.row * 2}, self.head)
        with self.assertRaisesRegex(SystemExit, "duplicate ledger row"):
            self.report(bad, {1: self.head})

    def test_scoped_replay_skips_live_queue(self):
        candidate = self.tree({"OnlyInBatch.lean": "def x := 1\n"}, self.head)
        out = io.StringIO()
        argv = ["batch_preflight.py", candidate, "--replay-base", self.base,
                "--reviewed", "1=" + self.head]
        with patch("sys.argv", argv), contextlib.redirect_stdout(out):
            batch.main()
        self.assertIn("Scoped replay", out.getvalue())
        self.assertNotIn("OnlyInBatch", out.getvalue())
        self.assertIn(self.head, out.getvalue())

    def test_private_import_edges_are_file_local_production_changes(self):
        moved = "HigherToposTheory/Moving.lean"
        receiving = "HigherToposTheory/Received.lean"
        base = self.tree({
            self.path: ("module\nimport all Shared.Legacy\n"
                        "import Shared.Converted\nimport all Shared.Removed\n"),
            moved: "module\nimport all Shared.Moved\n",
        }, self.head)
        (batch.ROOT / moved).unlink()
        candidate = self.tree({
            self.path: ("module\n-- moved line numbers are not new edges\n"
                        "import all Shared.Legacy\nimport all Shared.Converted\n"
                        "import all Shared.New\npublic import Shared.Ordinary\n"),
            receiving: "module\nimport all Shared.Moved\n",
            "HigherToposTheory.lean": "module\nimport all Shared.Root\n",
            "Examples/NotProduction.lean": "module\nimport all Shared.Example\n",
            "tests/NotProduction.lean": "module\nimport all Shared.Test\n",
        }, base)
        self.assertEqual(list(batch.new_private_imports(base, candidate)), [
            ("HigherToposTheory.lean", "Shared.Root", 2),
            (self.path, "Shared.Converted", 4),
            (self.path, "Shared.New", 5),
            (receiving, "Shared.Moved", 2),
        ])
        report = "\n".join(batch.private_import_warnings(base, candidate))
        self.assertIn("| `HigherToposTheory.lean` | `Shared.Root` | L2 |", report)
        self.assertNotIn("Shared.Legacy", report)
        self.assertNotIn("Shared.Removed", report)
        self.assertNotIn("Shared.Example", report)
        self.assertNotIn("Shared.Test", report)
        self.assertIn("report only", report)
        self.assertIn("not defect", report)

    def test_new_line_in_existing_nested_comment_is_not_an_edge(self):
        source = "module\n/- outer\n/- inner\n-/\n-/\nimport all Shared.Legacy\n"
        base = self.tree({self.path: source}, self.head)
        candidate = self.tree({self.path: source.replace(
            "/- inner\n", "/- inner\nimport all Fake.NewCommentLine\n")}, base)
        self.assertEqual(list(batch.new_private_imports(base, candidate)), [])
        self.assertIn("No newly added", "\n".join(batch.private_import_warnings(base, candidate)))

    def test_a_fixed_edge_does_not_hide_other_intended_warnings(self):
        # Same two path/target pairs as the actual #6628 diagnosis. The tiny
        # fixture tests reporting, not Lean validity or the frozen batch itself.
        cardinal = "HigherToposTheory/Chapter3/EnrichedModel/CardinalSurjectivity.lean"
        factorization = "HigherToposTheory/Chapter5/FactorizationSystems.lean"
        provider = "HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity"
        arrow = "HigherToposTheory.Chapter6.ArrowPullbacks"
        original = self.tree({
            cardinal: "module\nimport " + provider + "\n",
            factorization: "module\nimport " + arrow + "\n",
        }, self.head)
        six = self.tree({cardinal: "module\nimport all " + provider + "\n"}, original)
        seven = self.tree({factorization: "module\nimport all " + arrow + "\n"}, six)
        repaired = self.tree({factorization: "module\nimport " + arrow + "\n"}, seven)
        self.assertEqual(list(batch.new_private_imports(original, seven)), [
            (cardinal, provider, 2), (factorization, arrow, 2),
        ])
        for candidate in (six, repaired):
            report = "\n".join(batch.private_import_warnings(original, candidate))
            self.assertEqual(list(batch.new_private_imports(original, candidate)),
                             [(cardinal, provider, 2)])
            self.assertIn(provider, report)
            self.assertNotIn(arrow, report)
            self.assertIn("Intended imports are still reported", report)

    def test_private_import_report_does_not_fail_on_unreadable_source(self):
        path = "HigherToposTheory/InvalidUtf8.lean"
        (batch.ROOT / path).write_bytes(b"\xff")
        candidate = self.tree({}, self.head)
        report = "\n".join(batch.private_import_warnings(self.head, candidate))
        self.assertIn("Could not read UTF-8 source", report)
        self.assertIn(path, report)

    @unittest.skipUnless(os.name == "posix", "requires byte-valued file names")
    def test_warning_listing_failure_preserves_scoped_review_hold(self):
        path = batch.ROOT / os.fsdecode(b"HigherToposTheory/Invalid\xff.lean")
        path.write_text("module\nimport all Shared.New\n")
        candidate = self.tree({}, self.base)
        # The existing all-file comparison must still reject an undecodable
        # path; only the new advisory production listing is allowed to skip.
        with self.assertRaises(UnicodeDecodeError):
            list(batch.changes(self.base, candidate))
        argv = ["batch_preflight.py", candidate, "--replay-base", self.base,
                "--reviewed", "1=" + self.head]
        out = io.StringIO()
        with patch("sys.argv", argv), contextlib.redirect_stdout(out):
            batch.main()
        report = out.getvalue()
        self.assertIn("Could not list changed production Lean files", report)
        self.assertIn("review private-scope imports manually", report)
        self.assertNotIn("No newly added import-all targets found", report)
        self.assertIn("Hold #1", report)
        self.assertIn("outside this review comparison", report)

    def test_warning_does_not_read_unrelated_ledger_in_scoped_replay(self):
        path = "HigherToposTheory/Unattributed.lean"
        # The supplied review is absent from this candidate's ancestry, so
        # the existing scoped replay reports Hold but does not read its ledger.
        candidate = self.tree({batch.LEDGER: self.header + self.row * 2,
                               path: "module\nimport all Shared.New\n"}, self.base)
        argv = ["batch_preflight.py", candidate, "--replay-base", self.base,
                "--reviewed", "1=" + self.head]
        out = io.StringIO()
        with patch("sys.argv", argv), contextlib.redirect_stdout(out):
            batch.main()
        self.assertIn("Hold #1", out.getvalue())
        self.assertIn("Shared.New", out.getvalue())

    def test_live_and_offline_replay_report_the_exact_production_delta(self):
        path = "HigherToposTheory/Unattributed.lean"
        candidate = self.tree({path: "module\nimport all Shared.New\n"}, self.head)
        expected = "| `HigherToposTheory/Unattributed.lean` | `Shared.New` | L2 |"
        live = "\n".join(batch.preview(self.base, candidate, [], {1: self.head}))
        self.assertIn(expected, live)
        out = io.StringIO()
        argv = ["batch_preflight.py", candidate, "--replay-base", self.base,
                "--reviewed", "1=" + self.head]
        with patch("sys.argv", argv), contextlib.redirect_stdout(out):
            batch.main()
        self.assertIn(expected, out.getvalue())
        self.assertIn(self.base, out.getvalue())
        self.assertIn(candidate, out.getvalue())
        self.assertIn("complete production Lean file delta", out.getvalue())

    def test_lexical_hints_are_narrow(self):
        imports = "import A\nimport A\n"
        self.assertIn("Repeated imports", batch.lean_hint(imports, "import A\n"))
        self.assertIn("Recheck", batch.lean_hint(imports, "import B\n"))
        old = "theorem t\n    (x : Nat) : x = x := by\n  rfl\n"
        self.assertIn("Recheck", batch.lean_hint(old, old.replace("Nat", "Int")))
        self.assertIn("Recheck", batch.lean_hint("def x := 1", "def x := 2"))
