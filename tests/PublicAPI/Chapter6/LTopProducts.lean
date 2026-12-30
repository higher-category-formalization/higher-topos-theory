module

import HigherToposTheory

-- LTopProducts (HTT Proposition 6.3.2.1)
example : List Lean.Name := [
  ``HigherToposTheory.isLTopMorphism_pi_proj,
  ``HigherToposTheory.isLTopMorphism_into_pi_iff,
  ``HigherToposTheory.exists_preserved_smallProduct_LTop,
  ``HigherToposTheory.admitsSmallProducts_LTop,
  ``HigherToposTheory.preservesSmallProducts_LTop_ι]
