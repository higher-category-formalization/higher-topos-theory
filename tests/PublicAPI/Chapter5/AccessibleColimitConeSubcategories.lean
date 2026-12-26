module

import HigherToposTheory

/-! Public import checks for the colimit-cocone clause of HTT Example 5.4.7.9
and its fixed-shape colimit completion entry points. -/

example : List Lean.Name := [
  ``HigherToposTheory.colimitConeObjects,
  ``HigherToposTheory.colimitConeRestriction,
  ``HigherToposTheory.exists_fixedShapeColimitCompletion,
  ``HigherToposTheory.small_simplicialRightCone,
  ``HigherToposTheory.IsIndAccessible.functorQuasicategory_simplicialRightCone,
  ``HigherToposTheory.IsIndAccessible.exists_commonRank_colimitConeObjects,
  ``HigherToposTheory.IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects,
  ``HigherToposTheory.IsAccessibleQuasicategory.isAccessibleFullSubcategory_colimitConeObjects,
  ``HigherToposTheory.IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects_of_admitsSmallColimits]
