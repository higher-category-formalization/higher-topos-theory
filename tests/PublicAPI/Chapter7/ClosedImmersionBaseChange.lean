module

import HigherToposTheory

-- ClosedImmersionBaseChange (HTT Corollary 7.3.2.13)
example : List Lean.Name :=
  [``HigherToposTheory.ClosedImmersionBaseChange.isToposFiberProduct_swap,
    ``HigherToposTheory.ClosedImmersionBaseChange.isClosedImmersion_of_isToposFiberProduct,
    ``HigherToposTheory.ClosedImmersionBaseChange.isClosedImmersion_top_of_isToposFiberProduct]
