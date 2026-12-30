module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PresentableFibrationClassifiers (HTT Proposition 5.5.3.3)
example : List Lean.Name :=
  [``HigherToposTheory.catInfinityOpposite,
    ``HigherToposTheory.catInfinityOpposite_equivalence,
    ``HigherToposTheory.catInfinityOpposite_unit,
    ``HigherToposTheory.areHomotopic_edge_catInfinityOpposite,
    ``HigherToposTheory.AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic,
    ``HigherToposTheory.AreEquivalentFunctors.of_opposite,
    ``HigherToposTheory.ClassifiesCocartesianFibration,
    ``HigherToposTheory.ClassifiesCocartesianFibration.areEquivalentFunctors,
    ``HigherToposTheory.ClassifiesCocartesianFibration.areHomotopic,
    ``HigherToposTheory.ClassifiesCocartesianFibration.of_areHomotopic,
    ``HigherToposTheory.ClassifiesCocartesianFibration.factorsThrough_prLAt_iff,
    ``HigherToposTheory.ClassifiesCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL,
    ``HigherToposTheory.exists_classifiesCocartesianFibration,
    ``HigherToposTheory.areHomotopic_of_comp_prLAt_ι,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.exists_classifier_prL,
    ``HigherToposTheory.ClassifiesCartesianFibration.factorsThrough_prRAt_iff,
    ``HigherToposTheory.ClassifiesCartesianFibration.isPresentableFibration_iff_of_adjointFunctorTheorem]
