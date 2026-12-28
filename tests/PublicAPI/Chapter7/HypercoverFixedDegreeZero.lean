module

import HigherToposTheory

open HigherToposTheory.HoyoisDegreeZero

example : List Lean.Name :=
  [``liftedZeroTensorSourceIso, ``publicZeroSourceIso_stage,
    ``originalFullDegreeZero_publicComparison, ``originalFullDegreeZero_publicBijective,
    ``originalBoundedDegreeZero_publicComparison, ``exists_namedGlobalSections_degreeZero]
