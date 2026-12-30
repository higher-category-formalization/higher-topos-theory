module

import HigherToposTheory

open HigherToposTheory

-- TopologicalLocalizationAccessibility (HTT 6.2.1.6 without universal colimits)
example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategory.isCartesianFibration_arrowTarget_forTopologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.exists_kappa_accessible_and_hasUniversalFilteredColimits,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_isPresentableQuasicategory,
    ``HigherToposTheory.IsTopologicalStronglySaturated.isSmallGeneratedStronglySaturated_of_isPresentableQuasicategory,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessible_topologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessible_and_isLeftExact_topologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_topologicalLocalization]
