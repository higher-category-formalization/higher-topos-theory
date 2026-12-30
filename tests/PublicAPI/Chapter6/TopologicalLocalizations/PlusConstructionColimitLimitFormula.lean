module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Cofinality, filteredness and the colimit–limit formula (HTT Remarks 6.2.2.11 and 6.2.2.12)
example : List Lean.Name := [
  ``covUnderPullback,
  ``underIdentityPoint,
  ``underIdentityPoint_projection,
  ``isLeftCofinal_underIdentityPoint,
  ``covFiberToUnderPullback,
  ``covFiberToUnderPullback_fst,
  ``isLeftCofinal_covFiberToUnderPullback,
  ``isCofinal_op_covFiberToUnderPullback,
  ``isFiltered_op_fiber_covForget,
  ``exists_colimit_limit_plus]
