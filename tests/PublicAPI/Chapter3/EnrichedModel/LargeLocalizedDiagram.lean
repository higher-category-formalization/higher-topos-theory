module

import HigherToposTheory

/-!
# Public API check for `LargeLocalizedDiagram`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.largeFibrantDiagram
  , ``HigherToposTheory.EnrichedModel.largeRestriction
  , ``HigherToposTheory.EnrichedModel.LargeWeakEquivalence
  , ``HigherToposTheory.EnrichedModel.largeFamily
  , ``HigherToposTheory.EnrichedModel.largeFibrantFunctor
  , ``HigherToposTheory.EnrichedModel.largeLocalizedDiagram
  , ``HigherToposTheory.EnrichedModel.chunkToLarge
  , ``HigherToposTheory.EnrichedModel.chunkLocalizedToLarge
  , ``HigherToposTheory.EnrichedModel.isColimit_largeLocalizedDiagram_pointwise
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit
  ]
