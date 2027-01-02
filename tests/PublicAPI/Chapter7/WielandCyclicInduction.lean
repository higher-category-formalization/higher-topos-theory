module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``cofiberedInGroupoids_singleObj_mapHom,
  ``isLeftFibration_nerveMap_singleObj_mapHom,
  ``leftFibrations_nerveMap_singleObj_mapHom,
  ``nerveSingleObjIsoOfMulEquiv,
  ``isPullback_nerveSingleObj_ker,
  ``nerveSingleObjVertexFiberIso,
  ``cyclicClassifyingNerve,
  ``cyclicReductionHom,
  ``cyclicReductionHom_apply,
  ``cyclicReductionHom_surjective,
  ``cyclicReductionMap,
  ``isLeftFibration_cyclicReductionMap,
  ``cyclicReductionKernelMulEquiv,
  ``cyclicReductionVertexFiberIso,
  ``cyclicClassifyingNerveOneIso,
  ``cyclicClassifyingNerveZeroIso,
  ``hasSimplicialHomotopyInverse_pre_of_surjective_of_kerEquiv,
  ``simplicialGeometricWeakEquivalences_pre_of_surjective_of_kerDiagonal,
  ``simplicialGeometricWeakEquivalences_pre_cyclicReductionMap,
  ``simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower,
  ``simplicialGeometricWeakEquivalences_constantDiagramMap_cyclicPrimePower_of_one
]
