module

import HigherToposTheory

open HigherToposTheory

-- The Cartesian-section model of limits in Pr^R_κ (HTT Proposition 5.5.7.6)
example : List Lean.Name := [
  ``kappaContinuous_and_preservesSmallLimits_iff_of_homotopic_equivalences,
  ``kappaContinuous_and_preservesSmallLimits_comp_left_iff,
  ``kappaContinuous_and_preservesSmallLimits_comp_right_iff,
  ``HasKappaCompactRepresentatives.of_categoricalEquivalences,
  ``HasKappaCompactRepresentatives.ulift,
  ``catInfinityEdgeFunctor_kappa_iff_cartesianSectionsEvaluation,
  ``limitOfPrRKappaIsKappaAccessible_of_closure,
  ``largePrRKappa_hasSmallLimits_and_preserves_of_closure]
