module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.InternalLeftFibration

example : List Lean.Name := [
  ``SimplicialMap.IsFullyFaithful.mem_essImage_pointSliceMap_of_mem_essImage_source,
  ``mem_essImage_map_of_pointwise,
  ``exists_lift_of_pointwise,
  ``exists_diagonal_of_pointwise_products
]
