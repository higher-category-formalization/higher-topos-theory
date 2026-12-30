module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenEquivalence

/-!
Ported from Book PR #1343 (box A), adapted to `main`.
-/

open HigherToposTheory.EnrichedFunctorCategory

example : List Lean.Name :=
  [``restriction_mem_diagramWeakEquivalences, ``modelRestriction_inverts,
    ``modelLocalizedRestriction, ``modelLocalizedRestrictionComparison,
    ``modelLocalizedRestriction_isEquivalence_iff]
