module

import HigherToposTheory

-- The umbrella import alone must expose the grouplike topological monoid delooping API (HTT Remark 1.2.5.2).
example : List Lean.Name := [
  ``HigherToposTheory.deloopingTopologicalCategory,
  ``HigherToposTheory.deloopingHomotopyCategoryEquiv,
  ``HigherToposTheory.isGroupoid_deloopingHomotopyCategory_iff,
  ``HigherToposTheory.topologicalNerveHomotopyComparison,
  ``HigherToposTheory.isGroupoid_topologicalNerve_homotopyCategory_iff,
  ``HigherToposTheory.topologicalNerve_kanComplex_iff_isGroupoid,
  ``HigherToposTheory.deloopingTopologicalNerve_kanComplex_iff_grouplike,
  ``HigherToposTheory.cylinderMappingFiberToTopSingularIso,
  ``HigherToposTheory.classifyingSpace,
  ``HigherToposTheory.classifyingVertex,
  ``HigherToposTheory.classifyingBasepoint,
  ``HigherToposTheory.classifyingSpace_pathConnected,
  ``HigherToposTheory.deloopingSingularUnit,
  ``HigherToposTheory.deloopingSingularUnit_geometricWeakEquivalence,
  ``HigherToposTheory.deloopingRealizedUnit_isWeakHomotopyEquivalence,
  ``HigherToposTheory.deloopingTopologicalMonoid_weakEquivalence,
  ``HigherToposTheory.deloopingCounit_weakEquivalence]
