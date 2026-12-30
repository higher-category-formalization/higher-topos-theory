module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- HTT Theorem 6.1.6.8: ∞-topoi characterized by object classifiers
example : List Lean.Name := [
  ``HigherToposTheory.exists_sharp_relativelyKappaCompact_rank,
  ``HigherToposTheory.isCartesianTransformation_of_sharpRelativelyCompactClassifiers,
  ``HigherToposTheory.hasColimitDescent_of_sharpRelativelyCompactClassifiers,
  ``HigherToposTheory.isInfinityTopos_of_sharpRelativelyCompactClassifiers,
  ``HigherToposTheory.isInfinityTopos_of_relativelyCompactClassifiers,
  ``HigherToposTheory.IsInfinityTopos.exists_sharpRelativelyCompactClassifiers,
  ``HigherToposTheory.isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers]
