module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.5.3.5
example : List Lean.Name := [
  ``exists_colimitDiagram_pi,
  ``exists_colimitDiagram_pi_of_smallIndex,
  ``exists_colimitDiagram_pi_of_smallIndex_ambient,
  ``admitsSmallColimits_pi,
  ``isPresentableQuasicategory_pi_of_small,
  ``isPresentableQuasicategory_pi_of_small_ambient,
  ``isPresentableQuasicategory_pi,
  ``isPresentableQuasicategory_pi_ambient,
  ``IsIndAccessible.pi_admitsSmallColimits]
