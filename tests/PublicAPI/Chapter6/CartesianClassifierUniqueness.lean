module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CartesianClassifierUniqueness (HTT Remark 3.3.2.3)
example : List Lean.Name :=
  [``HigherToposTheory.areHomotopic_iff_pullbacks_equivalent,
    ``HigherToposTheory.areHomotopic_of_pullbacks_equivalent,
    ``HigherToposTheory.isCartesianFibration_ambientPullback,
    ``HigherToposTheory.ClassifiesCartesianFibration.areHomotopic,
    ``HigherToposTheory.ClassifiesCartesianFibration.of_areHomotopic,
    ``HigherToposTheory.ambientOppositeCatInfinityKappa,
    ``HigherToposTheory.IsEssentiallyKappaSmallQuasicategory,
    ``HigherToposTheory.exists_classifiesCartesianFibration_kappa_iff,
    ``HigherToposTheory.ClassifiesCartesianFibration.areHomotopic_kappa,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration,
    ``HigherToposTheory.classifiesCartesianFibration_iff,
    ``HigherToposTheory.exists_classifiesLargeCartesianFibration_iff,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.areHomotopic,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.of_areHomotopic,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.exists_fiber_equivalence,
    ``HigherToposTheory.isEssentiallySmallQuasicategory_iff_exists_ulift,
    ``HigherToposTheory.IsUniversalCartesianFibration,
    ``HigherToposTheory.isUniversalCartesianFibration_ambient,
    ``HigherToposTheory.IsUniversalCartesianFibration.exists_equivalence,
    ``HigherToposTheory.CartesianFibrationsEquivalent.pullback_snd,
    ``HigherToposTheory.CartesianFibrationsEquivalent.pullback_of_areHomotopic,
    ``HigherToposTheory.areHomotopic_nerve_of_enrichedTransformation,
    ``HigherToposTheory.exists_nerve_lift,
    ``HigherToposTheory.areHomotopic_of_comp_nerve,
    ``HigherToposTheory.exists_areHomotopic_of_vertices,
    ``HigherToposTheory.exists_common_diagram,
    ``HigherToposTheory.exists_unstraightening_fiber_equivalence]
