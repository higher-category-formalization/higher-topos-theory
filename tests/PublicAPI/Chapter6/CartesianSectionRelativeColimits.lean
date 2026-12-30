module

import HigherToposTheory

-- CartesianSectionRelativeColimits (toward HTT 6.3.3.6)
example : List Lean.Name :=
  [``HigherToposTheory.isPRelativeColimitDiagram_coneSection_iff,
    ``HigherToposTheory.isPRelativeColimitDiagram_of_isCartesianSection_of_comparison,
    ``HigherToposTheory.isPRelativeColimitDiagram_of_isCartesianSection_of_comparison_of_restriction,
    ``HigherToposTheory.CartesianSectionMappingComparison,
    ``HigherToposTheory.CartesianSectionMappingComparisonAt,
    ``HigherToposTheory.cartesianSectionMappingComparisonAt_of_comparison,
    ``HigherToposTheory.exists_cartesianConeSection_value,
    ``HigherToposTheory.coneVertexSection,
    ``HigherToposTheory.coneVertexSectionVertex,
    ``HigherToposTheory.coneSection_baseFibers,
    ``HigherToposTheory.trivialKanFibrations_coneIdentityFiberRestrict,
    ``HigherToposTheory.isEmpty_coneIdentityFiber,
    ``HigherToposTheory.simplicialJoin_hom_rightCone_ext]
