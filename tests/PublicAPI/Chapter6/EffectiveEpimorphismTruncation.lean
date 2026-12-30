module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.nonempty_vertex_iff_of_iso_toSimplicialGeometricHomotopyCategory,
  ``HigherToposTheory.nonempty_edge_iff_of_isIso_homotopyHomPrecompose,
  ``HigherToposTheory.isLocalizationMorphism_truncatedObjectProperty_neg_one_iff,
  ``HigherToposTheory.isFinal_iff_isEffectiveEpimorphism_of_isLocalizationMorphism,
  ``HigherToposTheory.exists_isLocalizationMorphism_truncation_overcategoryVertex,
  ``HigherToposTheory.IsSemitopos.hasUniversalColimitsOfShape_simplexCategoryNerve_op,
  ``HigherToposTheory.IsSemitopos.exists_isInfinityColimit_simplexCategoryNerve_op,
  ``HigherToposTheory.IsSemitopos.isFinal_iff_isEffectiveEpimorphism,
  ``HigherToposTheory.IsSemitopos.exists_isLocalizationMorphism_truncation,
  ``HigherToposTheory.IsInfinityTopos.isFinal_truncation_iff_isEffectiveEpimorphism,
  ``HigherToposTheory.GeometricMorphism.isEffectiveEpimorphism_map_inverseImage
]
