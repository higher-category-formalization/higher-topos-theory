module

import HigherToposTheory

-- SmallLimitReduction
example : List Lean.Name := [
  ``HigherToposTheory.PreservesFiniteLimits,
  ``HigherToposTheory.AdmitsPullbacks,
  ``HigherToposTheory.PreservesPullbacks,
  ``HigherToposTheory.AdmitsSmallProducts,
  ``HigherToposTheory.PreservesSmallProducts,
  ``HigherToposTheory.AdmitsSmallLimitsOfSize,
  ``HigherToposTheory.PreservesSmallLimitsOfSize,
  ``HigherToposTheory.admitsSmallLimitsOfSize_of_admitsPullbacks_and_products,
  ``HigherToposTheory.preservesSmallLimitsOfSize_of_preservesPullbacks_and_products,
  ``HigherToposTheory.IsVertexEdgeDetermined,
  ``HigherToposTheory.isLimitDiagram_of_subcomplex_edgeDetection]
