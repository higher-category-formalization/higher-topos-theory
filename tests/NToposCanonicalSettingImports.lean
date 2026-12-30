module

import HigherToposTheory.Chapter6.NToposCanonicalSetting

/-! The module `HigherToposTheory.Chapter6.NToposCanonicalSetting` alone exposes its results. -/

open HigherToposTheory

example : List Lean.Name :=
  [``SiteSheaves.exists_canonicalSetting_of_isPresentable,
    ``SiteSheaves.exists_canonicalSetting_of_isPresentable_of_isTruncatedObject,
    ``SiteSheaves.exists_canonicalSetting_of_isEffectiveGroupoid_iff,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct,
    ``exists_regularCardinal_accessible_stable_subobjects_finiteLimits]
