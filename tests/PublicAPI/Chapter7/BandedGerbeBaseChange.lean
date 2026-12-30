module

import HigherToposTheory

open HigherToposTheory

-- Geometric-morphism base change of gerbes, groups, homotopy groups, bandings, and slice sections
example : List Lean.Name := [
  ``BandedGerbeBaseChange.isFinal_inverseImage,
  ``BandedGerbeBaseChange.isGerbe_inverseImage,
  ``BandedGerbeBaseChange.preservesFiniteProducts_inverseImage,
  ``BandedGerbeBaseChange.preservesFiniteProducts_pointSliceMap_inverseImage,
  ``BandedGerbeBaseChange.discreteInverseImageMap,
  ``BandedGerbeBaseChange.discreteInverseImageFunctor,
  ``BandedGerbeBaseChange.discreteInverseImageMap_comp_ι,
  ``BandedGerbeBaseChange.preservesFiniteProducts_discreteInverseImageFunctor,
  ``BandedGerbeBaseChange.commGrpInverseImage,
  ``BandedGerbeBaseChange.commGrpInverseImage_X,
  ``BandedGerbeBaseChange.discreteInverseImageMap_app_val,
  ``BandedGerbeBaseChange.isMonHom_grpObjOfDiscreteIso_inverseImage,
  ``BandedGerbeBaseChange.isIso_pullbackConstantSliceMap,
  ``BandedGerbeBaseChange.pullbackConstantSliceIso,
  ``BandedGerbeBaseChange.preservesFiniteProducts_slicePullback_functor,
  ``BandedGerbeBaseChange.isMonHom_pullbackConstantSliceIso,
  ``BandedGerbeBaseChange.sphereHomotopyGroupData_inverseImage,
  ``BandedGerbeBaseChange.gerbeBanding_inverseImage,
  ``BandedGerbeBaseChange.exists_pointIso_inverseImage,
  ``BandedGerbeBaseChange.grpObj_eq_of_isMonHom_id,
  ``BandedGerbeBaseChange.sliceInverseImageConstantIso,
  ``BandedGerbeBaseChange.sliceInverseImageConstantIso_hom_proj,
  ``BandedGerbeBaseChange.isMonHom_sliceInverseImageConstantIso,
  ``BandedGerbeBaseChange.isTruncatedObject_overcategoryVertex_constantSlice_of_adj,
  ``BandedGerbeBaseChange.constantSliceTruncatedVertex,
  ``BandedGerbeBaseChange.constantSliceTruncatedVertex_val,
  ``BandedGerbeBaseChange.constantSliceDiscreteIso,
  ``BandedGerbeBaseChange.grpObjOfDiscreteIso_constantSlice_eq,
  ``BandedGerbeBaseChange.exists_canonicalSliceSection_and_pointIso
]
