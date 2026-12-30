module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter6.FilteredToposEvaluationUnconditional`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.isIndAccessible_sectionSpace_of_isToposFibration
  , ``HigherToposTheory.isCartesianTransformation_sectionSpace_iff
  , ``HigherToposTheory.hasColimitDescent_sectionSpace
  , ``HigherToposTheory.isInfinityTopos_sectionSpace_of_isToposFibration
  , ``HigherToposTheory.isInfinityTopos_sectionSpace_diagram_of_isToposFibration
  , ``HigherToposTheory.isInfinityTopos_cartesianSections
  , ``HigherToposTheory.exists_geometricMorphism_cartesianSectionsEvaluation
  , ``HigherToposTheory.exists_accessibleLeftExactLocalization_cartesianSections_isAccessibleFunctor
  , ``HigherToposTheory.exists_accessibleLeftExactLocalization_cartesianSections_isAccessibleFunctor
  ]
