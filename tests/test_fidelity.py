from pathlib import Path
import re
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
            f.ledger("ref,status,lean_declarations,notes\n1,proved,T,\n1,proved,T,\n")
        with self.assertRaises(ValueError):
            f.ledger("ref,status,lean_declarations,notes\n1,proved,T,,extra\n")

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


class MutationTest(unittest.TestCase):
    """Public regression cases. Mutate strings in memory only."""

    def test_selectors_and_clean_controls(self):
        for module, entries in f.WATCH.items():
            source = Path(f"HigherToposTheory/{module}.lean").read_text()
            for _, kind, name in entries:
                with self.subTest(name=name):
                    self.assertIsNotNone(f.excerpt(source, kind, name))
            formatted = source.replace(" : ", "  :  ")
            self.assertEqual(list(f.changed_boundaries(module, source, formatted)), [])

    def test_mutations(self):
        # A single source change for each case. Check the specific reported boundary.
        cases = [
            ("Chapter2/SectionHomotopies", "isLeftAnodyne_of_section_fixedHomotopy",
             "(hfix : (s ▷ (Δ[1] : SSet.{u})) ≫ h = fst S (Δ[1] : SSet.{u}) ≫ s)", ""),
            ("Chapter5/FilteredInitialFiber", "isWeaklyContractible_initialFiber_of_isCartesianFibration",
             "IsWeaklyContractible (pullback", "SSet.KanComplex (pullback"),
            ("Chapter4/QuillenTheoremA", "isCofinal_iff_isWeaklyContractible_pullback",
             "IsCofinal f ↔", "IsCofinal f →"),
            ("Chapter4/QuillenTheoremA", "isCofinal_iff_isWeaklyContractible_pullback",
             "simplicialUndercategoryProjection", "simplicialOvercategoryProjection"),
            ("Chapter4/Cofinality", "IsCofinal", "IsRightFibration q", "IsLeftFibration q"),
            ("Chapter1/WeakContractibility", "IsWeaklyContractible",
             "simplicialGeometricWeakEquivalences", "trivialKanFibrations"),
            ("Chapter2/UndercategoryLeftFibration", "simplicialUndercategoryProjection",
             "simplicialJoinInr", "simplicialJoinInl"),
        ]
        for module, name, old, new in cases:
            with self.subTest(name=name, old=old):
                source = Path(f"HigherToposTheory/{module}.lean").read_text()
                ref, kind, _ = next(entry for entry in f.WATCH[module] if entry[2] == name)
                start = re.search(rf"^(?:@\[expose\] )?{kind} {name}\s", source, re.M).start()
                end = source.index("\n\n", start)
                block = source[start:end]
                self.assertIn(old, block)
                mutated = source[:start] + block.replace(old, new, 1) + source[end:]
                self.assertEqual(list(f.changed_boundaries(module, source, mutated)), [(ref, name)])
                # Changes confined to the proof should not trip the statement comparison.
                if kind == "theorem":
                    proof = source[:start] + block.replace(":=", ":= /- proof edit -/", 1) + source[end:]
                    self.assertFalse(list(f.changed_boundaries(module, source, proof)))

    def test_missing_and_ambiguous(self):
        module = "Chapter4/Cofinality"
        src = Path(f"HigherToposTheory/{module}.lean").read_text()
        for changed in ["", src + "\n" + src]:
            self.assertEqual(len(list(f.changed_boundaries(module, src, changed))), 3)
