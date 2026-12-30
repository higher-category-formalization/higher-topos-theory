module

import HigherToposTheory

open HigherToposTheory

-- TopologicalLocalizationsPresentable (HTT 6.2.1.6)
example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategory.exists_isInfinityLimit_of_finite,
    ``HigherToposTheory.IsPresentableQuasicategory.isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessible_of_isTopologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessible_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.IsInfinityTopos.isAccessible_and_isLeftExact_of_isTopologicalLocalization]
