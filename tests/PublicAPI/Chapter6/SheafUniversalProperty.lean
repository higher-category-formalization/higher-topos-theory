module

import HigherToposTheory

open HigherToposTheory

-- SheafUniversalProperty (HTT Proposition 6.2.3.20)
example : List Lean.Name := [
  ``PresheafAmbient.leftExactColimitFunctors,
  ``PresheafAmbient.leftExactFunctors,
  ``PresheafAmbient.isLeftExact_yoneda,
  ``PresheafAmbient.leftExactYonedaRestriction,
  ``PresheafAmbient.isFullyFaithful_leftExactYonedaRestriction,
  ``PresheafAmbient.mem_essImage_leftExactYonedaRestriction_iff,
  ``PresheafAmbient.leftExactYonedaCorestriction,
  ``PresheafAmbient.isCategoricalEquivalence_leftExactYonedaCorestriction,
  ``PresheafAmbient.sheafYonedaRestriction,
  ``PresheafAmbient.isFullyFaithful_sheafYonedaRestriction,
  ``PresheafAmbient.mem_essImage_sheafYonedaRestriction_iff]
