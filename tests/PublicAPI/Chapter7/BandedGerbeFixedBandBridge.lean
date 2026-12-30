module

import HigherToposTheory

open HigherToposTheory.BandedGerbeFixedBandBridge HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``isPullbackSquareComponent_of_isBandedPullbackSquareComponent,
    ``SliceBandPullbackData,
    ``sliceBandPullbackData,
    ``SliceBandPullbackData.cartesianMonoidal,
    ``exists_postcompCartSquare_of_arrowHom,
    ``isBandedPullbackSquareComponent_postcompCartSquare_iff_arrowIdentityBandPred,
    ``isBandedPullbackSquareComponent_iff_compositionSummandOfHomPred,
    ``exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25,
    ``exists_fixedBandMappingSpaceEquiv_relativeBand_lemma_7_2_2_25,
    ``inducedSliceEndOfBanding_coefficient_formula,
    ``projectedConstantMark_eq_iff,
    ``exists_relativeCircleMappingSpaceComparison,
    ``relativeCircleApexMap,
    ``relativeCircleMarkingClassifier,
    ``relativeCircleMarkingClassifier_map_edge,
    ``relativeCircleMarks,
    ``relativeCircleMarkOfVertex,
    ``isFixedBandComponent_relativeCircle_iff,
    ``relativeCircleDiagram_atVertex,
    ``exists_relativeCircleLimitCone_in_slice,
    ``exists_relativeCircleApex_in_slice,
    ``relativeCircleApex_eq_of_ambientCone,
    ``relativeCircleLimitCone_onEdge,
    ``relativeCircleLimitCone_onEdge_endpoints,
    ``relativeCircleLimitCone_onEdge_base_diagram,
    ``relativeCircleLimitCone_onEdge_isLimit,
    ``relativeCircleApexMap_edge_eq_coneApex]
