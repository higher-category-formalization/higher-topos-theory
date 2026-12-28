module

import HigherToposTheory

open HigherToposTheory.DerivedHypercoverColimit

example : List Lean.Name :=
  [``boundedSplitProjection, ``boundedSplitProjection_comp, ``boundedSplitProjection_cofinal,
    ``exists_splitDisplayedComparison, ``fullToSplitColimitIso, ``exists_originalFullSplitComparison]
