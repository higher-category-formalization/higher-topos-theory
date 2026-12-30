module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``pullbackSourceMap,
  ``pullbackSourceMap_fst,
  ``pullbackSourceMap_snd,
  ``mappingRightFibrationPre,
  ``mappingRightAdjunction_homEquiv_symm_comp_pre,
  ``mappingRightSectionHomEquiv_postcompose,
  ``mappingRightSectionIso_postcompose,
  ``mappingRightFibrationFiberIso_postcompose,
  ``hasSimplicialHomotopyInverse_pre_of_leftFibrations_of_fiberDiagonal,
  ``simplicialGeometricWeakEquivalences_pre_of_leftFibrations_of_fiberDiagonal,
  ``simplicialGeometricWeakEquivalences_pre_of_isLeftFibration_of_fiberDiagonal
]
