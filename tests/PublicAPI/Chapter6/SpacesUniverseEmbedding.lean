module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Universe lift of spaces (HTT Remark 6.3.5.17, Step 2 of Lemma 6.3.5.25)
example : List Lean.Name := [
  ``HigherToposTheory.preservesSmallLimits_spacesValueUniverseLift,
  ``HigherToposTheory.exists_smallSpaceSheafFactorization_of_essentiallySmall]
