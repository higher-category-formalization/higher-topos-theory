module

import HigherToposTheory

-- ProductBoundaryRestriction: reduction to the boundary restriction (proof of HTT Lemma 7.3.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.range_preimage_ι_comp_le,
    ``HigherToposTheory.isPullback_preimage_lift,
    ``HigherToposTheory.isFinal_of_trivialKanFibrations,
    ``HigherToposTheory.isLeftExact_iff_comp_productSliceLeft,
    ``HigherToposTheory.isLeftExact_iff_comp_productSliceRight,
    ``HigherToposTheory.wedgeToBoundary,
    ``HigherToposTheory.boundaryLeftExactFunctors,
    ``HigherToposTheory.boundaryToWedgeRestriction,
    ``HigherToposTheory.trivialKanFibrations_boundaryToWedgeRestriction,
    ``HigherToposTheory.finalLeftToBoundary,
    ``HigherToposTheory.finalRightToBoundary,
    ``HigherToposTheory.wedgeInl_comp_wedgeToBoundary,
    ``HigherToposTheory.wedgeInr_comp_wedgeToBoundary,
    ``HigherToposTheory.mem_boundaryLeftExactFunctors_iff,
    ``HigherToposTheory.productBoundaryRestriction,
    ``HigherToposTheory.productBoundaryRestriction_comp_boundaryToWedgeRestriction,
    ``HigherToposTheory.categoricalEquivalences_productLeftExactRestriction_iff_boundary]
