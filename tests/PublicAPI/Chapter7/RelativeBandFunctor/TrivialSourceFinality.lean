module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name := [
  ``exists_trivialProduct_isWeaklyContractible_leftMappingSpace,
  ``isWeaklyContractible_leftMappingSpace_of_pointedBanding,
  ``exists_trivialCircleProduct_isWeaklyContractible_leftMappingSpace,
  ``isWeaklyContractible_leftMappingSpace_of_pointedCircleBanding
]
