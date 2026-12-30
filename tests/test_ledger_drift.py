import csv
import io
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from tools.check_ledger_drift import main, read_allowlist

SOURCE = """\
/-- **HTT Lemma 1.1.1.1.** A headline for a planned item. -/
theorem first : True := trivial

/-- **[HTT Proposition A.1.1.2](https://example.org).** A linked headline for a proved item. -/
theorem second : True := trivial

/-- **HTT Lemma 1.1.1.3.** A headline for an allowlisted item. -/
theorem third : True := trivial

/-- A step toward **HTT Theorem 1.1.1.4.** and HTT Lemma 1.1.1.4. -/
theorem fourth : True := trivial

/-- **HTT Lemma 1.1.1.4(1).** A headline for one part only. -/
theorem fifth : True := trivial
"""

LEDGER = """\
ref,status
1.1.1.1,planned
1.1.1.3,planned
1.1.1.4,planned
A.1.1.2,proved
"""


class ProofDeviationsTest(unittest.TestCase):
    def test_register(self):
        docs = Path(__file__).resolve().parents[1] / "docs"
        with (docs / "ledger.csv").open(encoding="utf-8", newline="") as f:
            refs = {row["ref"] for row in csv.DictReader(f)}
        seen = set()
        with (docs / "proof-deviations.csv").open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f):
                key = row["ref"], row["kind"], row["aspect"]
                with self.subTest(entry=key):
                    self.assertIn(row["ref"], refs)
                    self.assertIn(row["kind"], {"erratum", "alternative proof", "gap filled"})
                    self.assertNotIn(key, seen)
                    seen.add(key)


class LedgerDriftTest(unittest.TestCase):
    def run_check(self, allowlist):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("HigherToposTheory", "docs", "tools"):
                (root / name).mkdir()
            (root / "HigherToposTheory" / "Fixture.lean").write_text(SOURCE, encoding="utf-8")
            (root / "docs" / "ledger.csv").write_text(LEDGER, encoding="utf-8")
            (root / "tools" / "ledger_drift_allowlist.csv").write_text(
                "ref,reason\n" + allowlist, encoding="utf-8"
            )
            output = io.StringIO()
            with redirect_stdout(output):
                try:
                    main(root)
                    code = 0
                except SystemExit as error:
                    code = error.code
            return code, output.getvalue()

    def test_flags_planned_headline_but_not_allowlisted_or_cited_items(self):
        code, output = self.run_check("1.1.1.3,partial\n")
        self.assertIn("1 headlined items are not proved", code)
        self.assertEqual(
            output, "1.1.1.1 (planned): HigherToposTheory/Fixture.lean:1\n"
        )

    def test_allowlisted_items_pass(self):
        code, output = self.run_check("1.1.1.1,partial\n1.1.1.3,partial\n")
        self.assertEqual(code, 0)
        self.assertEqual(output, "Checked 3 headlined items against docs/ledger.csv.\n")

    def test_allowlist_requires_reasons_and_unique_references(self):
        for rows, message in [
            ("1.1.1.1, \n", "a reference and a reason"),
            ("1.1.1.1,partial\n1.1.1.1,partial\n", "listed twice"),
        ]:
            with self.subTest(rows=rows), self.assertRaisesRegex(SystemExit, message):
                read_allowlist(io.StringIO("ref,reason\n" + rows))


if __name__ == "__main__":
    unittest.main()
