module

import HigherToposTheory

open HigherToposTheory

-- Representability on a presentable quasicategory (HTT Proposition 5.5.2.2)
example : List Lean.Name := [
  ``PresentableRepresentability.representable_iff_preservesSmallLimits,
  ``PresentableRepresentability.representable_iff_preservesSmallLimits_inAmbient,
  ``PresentableRepresentability.IsRepresented,
  ``PresentableRepresentability.IsRepresented.preservesSmallLimits,
  ``PresentableRepresentability.IsRepresentedInAmbient,
  ``PresentableRepresentability.IsRepresentedInAmbient.preservesSmallLimits,
  ``PresentableRepresentability.ambientSmallSpacesInclusion]
