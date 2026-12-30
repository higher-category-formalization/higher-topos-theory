module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.ToposShape.HasTrivialShape,
  ``HigherToposTheory.ToposShape.hasTrivialShape_iff_areHomotopic,
  ``HigherToposTheory.ToposShape.hasTrivialShape_iff_nonempty_toposShape_iso,
  ``HigherToposTheory.ToposShape.unitShapeMap,
  ``HigherToposTheory.ToposShape.nonempty_unique_hom_proVertex_id,
  ``HigherToposTheory.ToposShape.hasTrivialShape_tfae,
  ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isFullyFaithful,
  ``HigherToposTheory.ToposShape.hasTrivialShape_of_isCategoricalEquivalence,
  ``HigherToposTheory.ToposShape.hasTrivialShape_sheavesOfSpace_iff]
