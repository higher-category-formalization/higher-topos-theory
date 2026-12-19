module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``coneFiberToFatPointSections_restriction,
    ``isColimitDiagram_iff_representableSectionRestriction,
    ``isColimitDiagram_iff_pointedMappingSectionRestriction,
    ``isColimitDiagram_of_geometric_pointedBaseInclusion,
    ``isColimitDiagram_strictKanCoconeNerve_of_geometric,
    ``small_pointedSpacesPullback_degree,
    ``geometric_pointedBaseInclusion_of_isColimitDiagram,
    ``isColimitDiagram_iff_geometric_pointedBaseInclusion,
    ``isColimitDiagram_strictKanCoconeNerve_iff_geometric,
    ``simplicialRelativeLeftConeFunctor_baseIso,
    ``simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration,
    ``covariantHEquivalences_rightConeBaseInclusion_iff_geometric,
    ``pointedColimitConditions_tfae,
    ``covariantHEquivalences_iff_geometric_vertexFibres,
    ``simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences,
    ``LeftFibrationCovariantZigzag.of_vertexFibres,
    ``classifiedLeftFibrationColimitConditions_tfae,
    ``rightConeApexBaseIso_naturality,
    ``pointedColimitApexTotalIso_hom_comp,
    ``classifiedColimitApexTotalIso_naturality,
    ``nonempty_classifiedColimitApexTotalIso,
    ``isColimitDiagram_restrict_iff,
    ``geometric_pointedBaseInclusion_iff_cofinal_restriction,
    ``classifiedLeftFibrationColimitConditions_tfae_of_small_cofinal,
    ``nonempty_classifiedColimitApexTotalIso_of_small_cofinal,
    ``classifiedApexTotalIso_of_geometric_naturality,
    ``exists_colimitDiagram_spaces_of_geometric_fibreMap,
    ``exists_colimitDiagram_spaces,
    ``leftFibrations_cotensor,
    ``leftFibrationCotensorSectionsIso_restriction,
    ``leftFibrationCotensorSectionsIso_cotensorMap,
    ``small_pointedSectionSpace,
    ``pointedSectionKanIso,
    ``pointedSectionKanHomEquiv_parameter]
