module

import HigherToposTheory

open HigherToposTheory

-- Strongly reflective subcategories (HTT Lemmas 5.5.4.17–5.5.4.19)
example : List Lean.Name := [
  ``isClosedUnderIsomorphisms_localObjects,
  ``isStronglyReflectiveSubcategory_localObjects,
  ``isStronglyReflectiveSubcategory_of_eq_localObjects,
  ``PresentableSectionLocalization.IsStronglyReflectiveSubcategory.exists_small_isLocal,
  ``PresentableSectionLocalization.IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint,
  ``PresentableSectionLocalization.IsStronglyReflectiveSubcategory.iInf,
  ``isStronglyReflectiveSubcategory_limitConeObjects,
  ``isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex]
