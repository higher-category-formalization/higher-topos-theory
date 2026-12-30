module

import HigherToposTheory

open HigherToposTheory

-- The canonical setting of HTT Proposition 6.4.3.6 (first half of the printed proof)
example : List Lean.Name := [
  ``SiteSheaves.exists_canonicalSetting_of_isPresentable,
  ``SiteSheaves.exists_canonicalSetting_of_isPresentable_of_isTruncatedObject,
  ``SiteSheaves.exists_canonicalSetting_of_isEffectiveGroupoid_iff]
