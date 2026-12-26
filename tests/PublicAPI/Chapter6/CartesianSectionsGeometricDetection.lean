module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter6.CartesianSectionsGeometricDetection`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.exists_geometricMorphism_of_cartesianSectionsEvaluation
  , ``HigherToposTheory.exists_geometricMorphism_iff_forall_cartesianSectionsEvaluation
  , ``HigherToposTheory.IsToposFibration.isLimitDiagram_cartesianSections_of_evaluation
  , ``HigherToposTheory.IsToposFibration.isColimitDiagram_cartesianSections_of_evaluation
  , ``HigherToposTheory.isFiltered_nerve_of_isDirected
  ]
