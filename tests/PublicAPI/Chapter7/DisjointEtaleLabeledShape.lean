module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartPoint_corepresented,
    ``chartPointIsoShape,
    ``chartLabeledIsoShape_point,
    ``chartLabeledIsoShape_unique,
    ``chartDiscreteIsoShape_eq_labeled_iff,
    ``chartDiscreteComparisonCorrection,
    ``chartLabeledIsoBounded,
    ``chartLabeledPostnikovIsoDiscrete_eq]
