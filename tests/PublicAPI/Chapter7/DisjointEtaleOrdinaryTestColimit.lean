module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``exists_chartGeneratedRefinement, ``chartGeneratedInclusion_initial,
    ``schemeToAffineColimit_isIso_of_chartGenerated, ``originalClassicalTestColimMap_isIso]
