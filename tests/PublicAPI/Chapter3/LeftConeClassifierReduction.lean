module

import HigherToposTheory

-- LeftConeClassifierReduction (HTT Proposition 3.3.4.2, reduction of (1) and (2) to nerves)
example : List Lean.Name :=
  [``HigherToposTheory.uliftLeftConeIso_naturality,
    ``HigherToposTheory.isLeftCofinal_ulift,
    ``HigherToposTheory.ClassifierLeftConeIsLimit,
    ``HigherToposTheory.classifierLeftConeIsLimit_comp_iff_of_isLeftCofinal,
    ``HigherToposTheory.exists_nerve_classifierLeftCone_reduction]
