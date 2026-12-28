module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``originalComponentSummand, ``originalComponentAugmentation,
    ``originalComponentAugmentation_label, ``originalComponentAugmentation_point,
    ``schemeComponentFamily_over_augmentation, ``originalComponentAugmentation_trivialKanFibration,
    ``chartAffineAugmentation, ``schemeToAffineColimit_comp_chartAffineAugmentation,
    ``ChartGeneratedStrict, ``chartComponentStages, ``chartAffineStages,
    ``chartComponentAffineIso, ``chartDiscreteStages, ``chartAffineStageAugmentation,
    ``chartAffineStageAugmentation_app, ``mappingKanDiagram, ``discreteMappingDiagram,
    ``chartAffineMappingDiagram, ``chartComponentMappingDiagram, ``chartDiscreteToAffineMapping,
    ``chartAffineToComponentMapping, ``chartMapping_composite, ``chartMapping_composite_naturality,
    ``chartAffineToComponentMapping_weakEquivalence, ``chartDiscreteToAffineMapping_weakEquivalence,
    ``mappingSpaceDiagram, ``chartMappingSpaceComparison, ``classicalSchemeAugmentation,
    ``classicalSchemeAugmentation_isIso, ``classicalSchemeDiscreteIso,
    ``classicalSchemeDiscreteIso_hom_app]
