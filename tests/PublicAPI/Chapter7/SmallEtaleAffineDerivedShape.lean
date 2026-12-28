import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``derivedAffineGeometricMorphism, ``derivedAffineGeometricMorphism_models,
    ``hullHypersheafSections_eq_hypercompleteSections, ``derivedAffineGeometricMorphism_sections,
    ``derivedAffineGeometricMorphism_inverse, ``categoricalEquivalences_derivedAffineGeometricMorphism,
    ``derivedAffineInverseGeometricMorphism, ``derivedAffineShapeMap, ``isIso_derivedAffineShapeMap,
    ``derivedAffineInverseGeometricMorphism_shapeMap, ``derivedAffineShapeIsoBounded,
    ``derivedAffineShapeIsoBounded_hom, ``derivedAffineShapeMap_comp_isoBounded,
    ``derivedAffineShapeIsoBounded_inv_comp, ``derivedAffineShapeToOrdinaryShape,
    ``derivedAffineShapeMap_comp_toOrdinaryShape, ``isIso_restrict_derivedAffineShapeToOrdinaryShape,
    ``boundedShapeProtruncationIsoDerivedAffineShape,
    ``boundedShapeProtruncationIsoDerivedAffineShape_comp_toOrdinaryShape]
