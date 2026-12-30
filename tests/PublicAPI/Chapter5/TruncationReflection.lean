module

import HigherToposTheory

open HigherToposTheory.TruncationReflection

/-- The ordinary Book import exports the accessible reflector and its literal unit API. -/
example : List Lean.Name :=
  [``exists_small_spherical_fold_family, ``exists_accessibleTruncationReflection,
    ``exists_truncationLocalizationMorphism, ``nestedInclusion, ``restrictUnit,
    ``restrictUnit_isUnit, ``restrictUnit_along_diagram]
