module

import HigherToposTheory

-- SpectralValuativeCellLike (toward HTT Remark 7.3.6.13, Refs #4087, #3675)
example : List Lean.Name :=
  [``HigherToposTheory.SpectralValuativeCellLike.liftedOpensOrderIso,
    ``HigherToposTheory.SpectralValuativeCellLike.liftedOpensOrderIso_top,
    ``HigherToposTheory.SpectralValuativeCellLike.liftedOpensNerveIso,
    ``HigherToposTheory.SpectralValuativeCellLike.openIndexOpIso,
    ``HigherToposTheory.SpectralValuativeCellLike.isOpenSheaf_iff_isSheaf,
    ``HigherToposTheory.SpectralValuativeCellLike.openSheavesIsoStandard,
    ``HigherToposTheory.SpectralValuativeCellLike.openSheavesIsoStandard_hom_ι,
    ``HigherToposTheory.SpectralValuativeCellLike.openSheavesIsoStandard_inv_ι,
    ``HigherToposTheory.SpectralValuativeCellLike.openSheavesIsoStandard_hom_globalSections,
    ``HigherToposTheory.SpectralValuativeCellLike.hasTrivialSheafShape_ulift_of_irreducible,
    ``HigherToposTheory.SpectralValuativeCellLike.isProperGeometricMorphism_fst_coherent_small,
    ``HigherToposTheory.SpectralValuativeCellLike.isProperGeometricMorphism_snd_coherent_small,
    ``HigherToposTheory.SpectralValuativeCellLike.isProperGeometricMorphism_snd_coherent,
    ``HigherToposTheory.SpectralValuativeCellLike.isProperGeometricMorphism_of_coherent_to_locallyCompact_t2,
    ``HigherToposTheory.SpectralValuativeCellLike.genericExists_of_isOpen,
    ``HigherToposTheory.SpectralValuativeCellLike.generizationsChain_of_isOpen,
    ``HigherToposTheory.SpectralValuativeCellLike.val_center_open_eq,
    ``HigherToposTheory.SpectralValuativeCellLike.openChartQuotientMap,
    ``HigherToposTheory.SpectralValuativeCellLike.openChartQuotientMap_proj,
    ``HigherToposTheory.SpectralValuativeCellLike.openChartQuotientMap_injective,
    ``HigherToposTheory.SpectralValuativeCellLike.range_openChartQuotientMap,
    ``HigherToposTheory.SpectralValuativeCellLike.isClosedEmbedding_openChartQuotientMap,
    ``HigherToposTheory.SpectralValuativeCellLike.hasCoveringDimLE_of_finite_compact_charts,
    ``HigherToposTheory.SpectralValuativeCellLike.isProperGeometricMorphism_spectralValuativeQuotient,
    ``HigherToposTheory.SpectralValuativeCellLike.hasFiberwiseTrivialShape_spectralValuativeQuotient,
    ``HigherToposTheory.SpectralValuativeCellLike.isToposCellLike_spectralValuativeQuotient_of_hasCoveringDimLE,
    ``HigherToposTheory.SpectralValuativeCellLike.isToposCellLike_spectralValuativeQuotient_of_finite_open_charts,
    ``HigherToposTheory.SpectralValuativeCellLike.isToposCellLike_of_separating_surjective_t2]
