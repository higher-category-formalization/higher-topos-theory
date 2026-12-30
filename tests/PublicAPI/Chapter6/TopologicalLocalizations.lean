module

import HigherToposTheory

open HigherToposTheory

-- TopologicalLocalizations (HTT 6.2.1.6)
example : List Lean.Name :=
  [``HigherToposTheory.isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessible_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessible_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isLocal_invertedArrows_iff_isIso_unit,
    ``HigherToposTheory.isLocal_invertedArrows_iff_mem_essImage,
    ``HigherToposTheory.isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated,
    ``HigherToposTheory.exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory,
    ``HigherToposTheory.exists_forall_isKappaCompactObject_of_small]
