module

import HigherToposTheory

open HigherToposTheory.PresentableColimitPreservingFunctors

-- Unconditional presentability of Fun^L(C, D) and Fun^{L,L}(C × C', D) (HTT 5.5.3.8, 5.5.3.9)
example : List Lean.Name := [
  ``isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors,
  ``isPresentableQuasicategory_colimitPreservingFunctors,
  ``isIndAccessible_and_admitsSmallColimits_funLL,
  ``isPresentableQuasicategory_funL,
  ``isPresentableQuasicategory_funLL]
