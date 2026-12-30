module

import HigherToposTheory

/-! Public import checks for the legs of limit cones in Pr^R as evaluation of Cartesian sections. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.preservesSmallLimits_iff_of_homotopic_equivalences,
   ``HigherToposTheory.isAccessibleFunctor_iff_of_homotopic_equivalences,
   ``HigherToposTheory.cartesianSectionsRestriction_comp_evaluation,
   ``HigherToposTheory.trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne,
   ``HigherToposTheory.categoricalEquivalences_cartesianSectionsRestriction_of_markedSectionRestriction,
   ``HigherToposTheory.areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight,
   ``HigherToposTheory.catInfinityEdgeFunctor_iff_cartesianSectionsEvaluation,
   ``HigherToposTheory.accessible_and_preservesSmallLimits_cartesianSectionsEvaluation,
   ``HigherToposTheory.accessible_and_preservesSmallLimits_of_cartesianSectionsEvaluation]
