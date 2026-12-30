module

import HigherToposTheory

open HigherToposTheory

-- Literal Ind_κ accessibility of small coproducts (HTT Lemma 5.4.7.1)
example : List Lean.Name := [
  ``isIndKappaAccessible_sigmaObj_iff,
  ``isIndAccessible_sigmaObj_iff,
  ``isIndKappaAccessible_empty,
  ``isIndAccessible_empty,
  ``isIndKappaAccessible_sigmaObj_of_smallIndex_iff,
  ``isIndAccessible_sigmaObj_of_smallIndex_iff,
  ``AccessibleFunctorsDefinition.isKappaAccessible_sigmaObj_iff,
  ``AccessibleFunctorsDefinition.isAccessible_sigmaObj_iff]
