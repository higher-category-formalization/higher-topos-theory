import unittest

from ci import fidelity as f


class ReviewTest(unittest.TestCase):
    def test_signals(self):
        prompts = f.diff_signals("--- a/File.lean\n+++ b/File.lean\n-theorem obsolete : True\n"
                                 "+@[expose] def New := True\n+set_option maxHeartbeats 0\n")
        self.assertEqual(len(prompts), 3)
        self.assertFalse(f.diff_signals("+  exact h\n+-- def x\n"))

    def test_bad_ledger(self):
        with self.assertRaises(ValueError):
            f.ledger("ref,status\n1,proved\n1,proved\n")
        with self.assertRaises(ValueError):
            f.ledger("ref,status\n1,proved,extra\n")

    def test_ledger_controls(self):
        def row(status, decl="Lemma", notes="Counterexample"):
            return {"1": dict(status=status, lean_declarations=decl, notes=notes)}
        for bad in [row("reused", " | "), row("refuted", notes=" "), row("other"), {}]:
            self.assertTrue(f.ledger_diff(row("planned"), bad)[0])
        for status in ("proved", "reused"):
            self.assertTrue(f.ledger_diff(row("refuted"), row(status))[0])
            errors, review = f.ledger_diff(row("planned"), row(status))
            self.assertFalse(errors)
            self.assertTrue(review)
