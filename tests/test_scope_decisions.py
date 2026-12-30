"""Check sparse book exceptions independently of proof status."""
import csv
from pathlib import Path
import unittest


class ScopeDecisions(unittest.TestCase):
    def test_exceptions(self):
        base = Path(__file__).resolve().parents[1] / "docs"
        with (base / "ledger.csv").open(encoding="utf-8-sig", newline="") as f:
            refs = {row["ref"] for row in csv.DictReader(f)}
        seen = set()
        with (base / "scope-decisions.csv").open(encoding="utf-8", newline="") as f:
            rows = csv.reader(f, strict=True)
            self.assertEqual(next(rows), [
                "edition", "ref", "aspect", "decision", "reason", "decision_issue"
            ])
            for row in rows:
                with self.subTest(line=rows.line_num):
                    self.assertTrue(all(v.strip() and v == v.strip() for v in row))
                    edition, ref, aspect, decision, reason, url = row
                    self.assertIn(ref, refs)
                    key = edition, ref, aspect
                    self.assertNotIn(key, seen)
                    seen.add(key)
                    self.assertIn(decision, {"deferred", "external", "excluded"})
                    self.assertRegex(url, (
                        r"^https://github[.]com/higher-category-formalization/"
                        r"synthetic-and-analytic-higher-categories/issues/"
                        r"[1-9][0-9]*(?:#issuecomment-[0-9]+)?$"
                    ))
