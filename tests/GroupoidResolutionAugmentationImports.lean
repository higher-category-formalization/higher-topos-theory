module

import HigherToposTheory

open HigherToposTheory.GroupoidResolution

example : List Lean.Name :=
  [``bijective_homMk_comp_of_isIso_precomposition,
   ``componentAt, ``hasZeroTruncationLimits_of_smallLimits,
   ``ExhibitsGroupoidResolution.isIso_augmentation_and_degreeZero]
