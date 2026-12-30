module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- HTT Remark 5.5.2.10: right adjoint functor theorem for essentially locally small targets
example : List Lean.Name := [
  ``IsKappaCompactObject.of_isRightFibration,
  ``exists_isColimitDiagram_pullback_pointOvercategory,
  ``admitsSmallColimits_pullback_pointOvercategory,
  ``preservesSmallColimits_pullback_pointOvercategory_snd,
  ``exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall,
  ``exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible]
