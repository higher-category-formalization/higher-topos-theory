from pathlib import Path
import unittest

from ci import fidelity as f


class ReviewTest(unittest.TestCase):
    def test_signals(self):
        prompts = f.diff_signals("--- a/File.lean\n+++ b/File.lean\n-theorem obsolete : True\n"
                                 "+@[expose] def New := True\n+set_option maxHeartbeats 0\n")
        self.assertEqual(len(prompts), 3)
        self.assertFalse(f.diff_signals("+  exact h\n+-- def x\n"))

        self.assertTrue(f.diff_signals("-theorem x : True\n+theorem x : False"))

    def test_bad_ledger(self):
        header = "ref,kind,subsection,pdf_page,printed_page,status,lean_declarations,notes"
        row = "2.1.2.11,Lemma,2.1.2,83,65,refuted,,Counterexample"
        self.assertEqual(f.ledger(header + "\n" + row)["2.1.2.11"]["status"], "refuted")
        for bad in (header + ",status\n" + row.replace("refuted", "proved") + ",refuted",
                    header.replace("kind", "") + "\n" + row,
                    header.replace("kind", "status") + "\n" + row,
                    header + "\n" + row + "\n" + row, header + "\n" + row + ",extra"):
            with self.subTest(data=bad), self.assertRaises(ValueError):
                f.ledger(bad)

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
        # Fixed examples test the locator independently of current Book formatting.
        for kind, name in [("def", "IsCofinal"), ("theorem", "criterion")]:
            src = f"@[expose] {kind} {name} (x : X) : P x := by exact h"
            expected = f.excerpt(src, kind, name)
            self.assertIsNotNone(expected)
            for space in ("  ", "\t", "\n  "):
                formatted = src.replace("] ", "]" + space).replace(kind + " ", kind + space)
                formatted = formatted.replace(" : ", "  :  ")
                self.assertEqual(f.excerpt(formatted, kind, name), expected)
        self.assertIsNotNone(f.locate("@[simp]\n@[expose]  def x := True", "def", "x"))
        module = "Chapter4/QuillenTheoremA"
        name = f.WATCH[module][0][2]
        src = f"theorem {name} (x : X) : P x := by exact h"
        for separator in ("  ", "\n  "):
            edited = src.replace("theorem ", "theorem" + separator)
            self.assertEqual(list(f.changed_boundaries(module, src, edited)), [])
        self.assertIsNone(f.locate("def xy := True", "def", "x"))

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
                path = Path(f"HigherToposTheory/{module}.lean")
                if not path.exists():
                    self.skipTest(f"refresh missing fixture {module}")
                source = path.read_text()
                ref, kind, _ = next(entry for entry in f.WATCH[module] if entry[2] == name)
                span = f.locate(source, kind, name)
                if span is None:
                    self.skipTest(f"refresh selector for {name}")
                start, end = span
                block = source[start:end]
                if old not in block:
                    self.skipTest(f"refresh mutation for {name}")
                mutated = source[:start] + block.replace(old, new, 1) + source[end:]
                self.assertEqual(list(f.changed_boundaries(module, source, mutated)), [(ref, name)])
                # Changes confined to the proof should not trip the statement comparison.
                if kind == "theorem":
                    proof = source[:start] + block.replace(":=", ":= /- proof edit -/", 1) + source[end:]
                    self.assertFalse(list(f.changed_boundaries(module, source, proof)))

    def test_missing_and_ambiguous(self):
        module = "Chapter4/Cofinality"
        src = "\n\n".join(f"{kind} {name} : Prop := True" for _, kind, name in f.WATCH[module])
        self.assertEqual(list(f.changed_boundaries(module, src, src)), [])
        for changed in ["", src + "\n" + src]:
            self.assertEqual(len(list(f.changed_boundaries(module, src, changed))), 3)
