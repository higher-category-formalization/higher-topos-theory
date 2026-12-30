import unittest

from tools.maintenance import metrics, report, scan


class MaintenanceTests(unittest.TestCase):
    def test_repeats_are_exact_and_direct_users_distinct(self):
        a = scan("HigherToposTheory/A.lean", "/-! ### First part -/")
        b = scan("HigherToposTheory/B.lean", "import HigherToposTheory.A\n" * 2 +
                 "public import HigherToposTheory.A\nimport all HigherToposTheory.A")
        self.assertEqual(b.repeated, [(2, 1, "HigherToposTheory.A")])
        self.assertEqual(a.sections, [(1, "First part")])
        text = "\n".join(report(("x", [a, b]), ("old", [a])))
        self.assertIn("A.lean) | 1 | 1 |", text)
        self.assertIn("Repeated import candidates | 1 | +1", text)

    def test_comment_matches_are_marked_before_results(self):
        m = scan("B.lean", "module\n/- heading\n/- nested\npublic import A\n-/\n-/\npublic import A")
        text = "\n".join(report(("x", [m])))
        self.assertLess(text.index("nested block comment"), text.index("matches line 4"))
        self.assertIn("Importing files (text matches)", text)
        self.assertIn("Only headings starting", text)

    def test_thresholds_include_boundary(self):
        m = metrics([scan("M.lean", "\n" * n) for n in (999, 1000, 2000, 3000)])
        self.assertEqual([m[f"At least {n:,} lines"] for n in (1000, 2000, 3000)], [3, 2, 1])
