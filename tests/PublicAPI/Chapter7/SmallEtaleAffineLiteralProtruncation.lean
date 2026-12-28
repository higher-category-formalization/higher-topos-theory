module

import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``literalAffineGeometricMorphism,
    ``literalAffineGeometricMorphism_pushforward,
    ``literalAffineGeometricMorphism_sections,
    ``literalAffineGeometricMorphism_homotopic_derived,
    ``literalAffineShapeMap,
    ``literalAffineShapeMap_eq_derived,
    ``isIso_literalAffineShapeMap,
    ``literalAffineInverseGeometricMorphism,
    ``literalAffineInverseGeometricMorphism_inverseImage,
    ``literalAffineInverseGeometricMorphism_shapeMap,
    ``literalAffineShapeIsoBounded,
    ``literalAffineShapeIsoBounded_hom,
    ``literalAffineShapeIsoBounded_eq_derived,
    ``literalAffineShapeToOrdinaryShape,
    ``literalAffineShapeToOrdinaryShape_eq_derived,
    ``literalAffineShapeMap_comp_toOrdinaryShape,
    ``isIso_restrict_literalAffineShapeToOrdinaryShape,
    ``boundedShapeProtruncationIsoLiteralAffineShape,
    ``boundedShapeProtruncationIsoLiteralAffineShape_eq_derived,
    ``boundedShapeProtruncationIsoLiteralAffineShape_comp_toOrdinaryShape]
