module

import HigherToposTheory

open HigherToposTheory

-- Slice pullback descent and slice-level EM naturality for HTT Lemma 7.2.2.24
example : List Lean.Name := [
  ``BandedGerbeSliceDescent.isCategoricalEquivalence_sliceProjection_of_isFinal,
  ``BandedGerbeSliceDescent.isEffectiveEpimorphism_point_of_isGerbe,
  ``BandedGerbeSliceDescent.isIso_of_slicePullback_effectiveEpimorphism,
  ``BandedGerbeSliceDescent.isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism,
  ``BandedGerbeSliceDescent.injective_map_slicePullback_of_isTruncatedObject_zero,
  ``BandedGerbeSliceDescent.injective_map_slicePullbackFibreFunctor_of_isTruncatedObject_zero,
  ``BandedGerbeSliceDescent.preservesFiniteProducts_slicePullbackFunctor,
  ``BandedGerbeSliceDescent.isMonHom_of_natIso_cartesian,
  ``BandedGerbeSliceDescent.isMonHom_comp_explicit,
  ``BandedGerbeSliceDescent.isMonHom_map_explicit,
  ``BandedGerbeSliceDescent.isMonHom_inv_explicit,
  ``BandedGerbeSliceDescent.isMonHom_id_of_idFunctor_cartesian,
  ``BandedGerbeSliceDescent.isMonHom_id_comp_ofChosenFiniteProducts,
  ``BandedGerbeSliceDescent.isMonHom_of_slicePullback_effectiveEpimorphism,
  ``BandedGerbeSliceDescent.compIso_naturality,
  ``BandedGerbeSliceDescent.compNatIso,
  ``BandedGerbeSliceDescent.idIso_naturality,
  ``BandedGerbeSliceDescent.idNatIso,
  ``BandedGerbeSliceDescent.isIso_edge_of_isIso,
  ``BandedGerbeSliceDescent.edgeNatIsoOfIsIso,
  ``BandedGerbeSliceDescent.idIso_projection_eq_edge,
  ``BandedGerbeSliceDescent.compIso_projection_comp_edge,
  ``BandedGerbeSliceDescent.pullbackAlongTerminalToConstantSliceIso,
  ``BandedGerbeSliceDescent.isTruncatedObject_overcategoryVertex_constantSlice,
  ``BandedGerbeSliceDescent.isMonHom_pullbackAlongTerminalToConstantSliceIso,
  ``BandedGerbeSliceDescent.slicePullbackFibreSquareNatIsoOfComp,
  ``BandedGerbeSliceDescent.slicePullbackFibreSquareNatIsoOfComp_hom_app,
  ``BandedGerbeSliceDescent.slicePullbackFibreSquareNatIso,
  ``BandedGerbeSliceDescent.EMSliceNaturalData,
  ``BandedGerbeSliceDescent.nonempty_emSliceNaturalData_grp,
  ``BandedGerbeSliceDescent.nonempty_emSliceNaturalData_commGrp
]
