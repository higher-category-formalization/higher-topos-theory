module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter5.LimitConeLegEvaluations`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.AreEquivalentFunctors.uliftFunctor_map
  , ``HigherToposTheory.areEquivalentFunctors_cartesianSectionsEvaluation_of_catInfinityEdgeOf
  , ``HigherToposTheory.areEquivalentFunctors_cartesianSectionsEvaluation_simplicialLeftConeLeg
  , ``HigherToposTheory.areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg
  ]
