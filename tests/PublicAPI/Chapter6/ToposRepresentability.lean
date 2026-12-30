module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Representing objects in an ∞-topos (HTT Proposition 5.5.2.2, (2) ⇒ (1))
example : List Lean.Name := [
  ``HigherToposTheory.exists_representingObject_printedPresheaves,
  ``HigherToposTheory.exists_representingObject_of_localization,
  ``HigherToposTheory.exists_representingObject_of_isInfinityTopos,
  ``HigherToposTheory.exists_representingObject_largeSpaceSheaf_of_essentiallySmall]
