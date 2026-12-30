module

import HigherToposTheory

open HigherToposTheory

-- Truncated canonical sheaves in the essential image of `G` (HTT Proposition 6.4.3.6)
example : List Lean.Name := [
  ``SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex,
  ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct]
