module

import HigherToposTheory

open HigherToposTheory

-- The cover by values of `G` in HTT Proposition 6.4.3.6
example : List Lean.Name := [
  ``SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct,
  ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_coproduct]
