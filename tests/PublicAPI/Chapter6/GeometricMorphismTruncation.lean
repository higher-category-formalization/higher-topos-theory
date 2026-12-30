module

import HigherToposTheory

-- GeometricMorphismTruncation
example : List Lean.Name :=
  [ ``HigherToposTheory.GeometricMorphism.isLeftExact_pushforward,
    ``HigherToposTheory.GeometricMorphism.isTruncatedObject_inverseImage,
    ``HigherToposTheory.GeometricMorphism.isTruncatedObject_pushforward,
    ``HigherToposTheory.GeometricMorphism.isTruncatedMorphism_inverseImage,
    ``HigherToposTheory.GeometricMorphism.isTruncatedMorphism_pushforward,
    ``HigherToposTheory.GeometricMorphism.areHomotopic_truncation_inverseImage,
    ``HigherToposTheory.GeometricMorphism.areHomotopic_truncation_inverseImage_ι,
    ``HigherToposTheory.GeometricMorphism.exists_truncation_inverseImage ]

-- Canonical unit-compatible truncation comparison (HTT 6.3.1.9)
example : List Lean.Name :=
  [ ``HigherToposTheory.GeometricMorphism.existsUnique_truncationComparison_inverseImage,
    ``HigherToposTheory.GeometricMorphism.exists_truncationComparison_inverseImage ]
