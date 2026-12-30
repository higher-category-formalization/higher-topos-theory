module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.ToposShape.isShapeEquivalence_iff_forall_hasSimplicialHomotopyInverse,
  ``HigherToposTheory.ToposShape.isShapeEquivalence_sheafGeometricMorphism_iff,
  ``HigherToposTheory.ToposShape.isShapeEquivalence_geometricMorphismOfContinuousMap_iff,
  ``HigherToposTheory.ToposShape.isShapeEquivalence_sheafGeometricMorphism_iff_weakEquivalences,
  ``HigherToposTheory.ToposShape.isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv,
  ``HigherToposTheory.ToposShape.bijective_mapπ₀_pre_of_isShapeEquivalence,
  ``HigherToposTheory.ToposShape.isIso_unit_sheafEvaluation_iff]
