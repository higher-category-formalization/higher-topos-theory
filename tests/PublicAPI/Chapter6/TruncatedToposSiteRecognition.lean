module

import HigherToposTheory

-- TruncatedToposSiteRecognition (HTT Theorem 6.4.1.5, (2) => (1))
example : List Lean.Name :=
  [``HigherToposTheory.hasSmallUniversalColimits_truncatedObjects,
    ``HigherToposTheory.isEffectiveGroupoid_iff_isNEfficientGroupoid_truncatedObjects,
    ``HigherToposTheory.grothendieckSheaves_eq_siteSheaves,
    ``HigherToposTheory.exists_categoricalEquivalences_truncatedSiteSheaves]
