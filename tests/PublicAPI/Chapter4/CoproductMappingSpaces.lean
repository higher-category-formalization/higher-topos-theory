module

import HigherToposTheory

-- CoproductMappingSpaces (HTT §4.4.1, mapping space characterization of coproducts)
example : List Lean.Name :=
  [``HigherToposTheory.diagramMappingSpaceToConstantValue,
    ``HigherToposTheory.diagramMappingSpaceToConstantValue_val,
    ``HigherToposTheory.colimitConeNaturalTransformation_comp_evalAtVertex,
    ``HigherToposTheory.cylinderPrecomposition,
    ``HigherToposTheory.toKanHomotopyCategory_map_colimitMappingSpaceComposition_value,
    ``HigherToposTheory.toKanHomotopyCategory_map_piLift_congr,
    ``HigherToposTheory.isIso_piLift_diagramMappingSpaceToConstantValue,
    ``HigherToposTheory.coproductMappingSpaceComparison,
    ``HigherToposTheory.toKanHomotopyCategory_map_coproductMappingSpaceComparison_π,
    ``HigherToposTheory.isCoproductDiagram_iff_isIso_coproductMappingSpaceComparison,
    ``HigherToposTheory.isCoproductDiagram_iff_isIso_cylinderPrecomposition]
