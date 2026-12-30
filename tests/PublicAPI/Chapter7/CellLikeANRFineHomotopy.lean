module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.CellLikeANRFineHomotopy`
-/

open HigherToposTheory.CellLikeANRFineHomotopy

example : List Lean.Name :=
  [``IsOpenCover,
   ``CoverStar,
   ``IsRefinement,
   ``IsBarycentricRefinement,
   ``IsStarRefinement,
   ``MapsClose,
   ``exists_isBarycentricRefinement_of_metrizable,
   ``exists_isStarRefinement_of_metrizable,
   ``IsUVInfinityStarRefinement,
   ``exists_isUVInfinityStarRefinement,
   ``exists_isUVInfinityStarRefinement_chain,
   ``exists_cover_homotopic_of_close_anr,
   ``LocallyFiniteComplex,
   ``LocallyFiniteComplex.Realization,
   ``LocallyFiniteComplex.closedSimplex,
   ``LocallyFiniteComplex.continuous_of_continuousOn_closedSimplex,
   ``LocallyFiniteComplex.maxDim,
   ``exists_locallyFinite_nerve_domination_anr]
