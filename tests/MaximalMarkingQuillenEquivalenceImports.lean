module

import HigherToposTheory

open HigherToposTheory.MarkedSSet

example : List Lean.Name := [
  ``exists_maximalMarkingQuillenEquivalence,
  ``maximalMarkingEquivalences_iff_contravariant,
  ``maximalMarkingEquivalences_sharpOverAdjunction_unit]
