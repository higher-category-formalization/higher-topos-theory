module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.4.1.2, (3) ⇒ (5): reduction of κ-compactness in Cat∞ to strict cones
example : List Lean.Name := [
  ``CompactStrictRectification.StrictFilteredCompactTest,
  ``CompactStrictRectification.isKappaCompactObject_of_strictFilteredCompactTest]
