module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``GeometricMorphism.exists_leftAdjoint_iff_preservesSmallLimits,
    ``GeometricMorphism.isEtale_iff_preservesSmallLimits,
    ``GeometricMorphism.isEtale_iff]
