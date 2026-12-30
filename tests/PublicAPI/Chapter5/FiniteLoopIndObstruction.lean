module

import HigherToposTheory

open HigherToposTheory

-- The finite-loop obstruction for Ind-completion
example : List Lean.Name := [
  ``linearMap_eq_zero_of_intertwines_rationalDivision,
  ``FiniteLoopIndObstruction.loop,
  ``FiniteLoopIndObstruction.loopEdge,
  ``FiniteLoopIndObstruction.rationalDivision,
  ``FiniteLoopIndObstruction.loopDiagram,
  ``FiniteLoopIndObstruction.rationalLoop,
  ``FiniteLoopIndObstruction.rationalLoopVertex_eq,
  ``FiniteLoopIndObstruction.not_isColimit_of_finite,
  ``FiniteLoopIndObstruction.no_filteredColimit,
  ``FiniteLoopIndObstruction.rationalLoopInd,
  ``FiniteLoopIndObstruction.indYonedaLoop,
  ``FiniteLoopIndObstruction.rationalLoopModuleCoordinate_bijective,
  ``FiniteLoopIndObstruction.rationalLoopModuleCoordinate_map,
  ``FiniteLoopIndObstruction.not_isColimit_indYoneda,
  ``FiniteLoopIndObstruction.not_essSurj_of_preservesFilteredColimits]
