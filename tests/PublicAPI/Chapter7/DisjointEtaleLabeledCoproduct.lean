module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartPointColimitCone,
    ``chartPointColimitCone_isColimit,
    ``chartPointLeg,
    ``chartLabeledCoproductIso_leg,
    ``chartLabeledCoproductIso_unique,
    ``chartPointLeg_labeledDiscreteIso]
