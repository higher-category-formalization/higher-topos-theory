module

import HigherToposTheory

open HigherToposTheory

-- The comparison of Proposition 5.3.5.15 for the finite loop
example : List Lean.Name := [
  ``indShapeEmbedding,
  ``indShapeEmbedding_nerve,
  ``exists_isSmallKappaContinuous_extension_indShapeEmbedding,
  ``FiniteLoopIndObstruction.nonempty_decode_iso,
  ``FiniteLoopIndObstruction.module_finite_underlyingGroup_of_iso,
  ``FiniteLoopIndObstruction.decode_rationalLoopVertex,
  ``FiniteLoopIndObstruction.no_filteredColimit_of_iso,
  ``FiniteLoopIndObstruction.loopULiftIso,
  ``FiniteLoopIndObstruction.FG,
  ``FiniteLoopIndObstruction.fgInclusion,
  ``FiniteLoopIndObstruction.isOrdinaryIndCompletion_fgInclusion,
  ``FiniteLoopIndObstruction.exists_isCategoricalEquivalence_indObjects_nerve_fg,
  ``FiniteLoopIndObstruction.loopIndEmbedding,
  ``FiniteLoopIndObstruction.not_essSurj_loopIndComparison,
  ``FiniteLoopIndObstruction.not_categoricalEquivalences_loopIndComparison,
  ``FiniteLoopIndObstruction.exists_loopIndComparison_not_categoricalEquivalences]
