module

import HigherToposTheory

-- CatInfinityColimitTotalSpace (HTT Corollary 3.3.4.3, colimits in Cat∞ as classified total spaces)
example : List Lean.Name :=
  [``HigherToposTheory.innerFibration_of_uliftFunctor_map,
    ``HigherToposTheory.isCartesianFibration_of_uliftFunctor_map,
    ``HigherToposTheory.CartesianFibrationsEquivalent.of_uliftFunctor_map,
    ``HigherToposTheory.exists_small_classifiesCartesianFibration,
    ``HigherToposTheory.MarkedSSet.absoluteCartesianEquivalences_left_of_isCartesianEquivalence,
    ``HigherToposTheory.MarkedSSet.naturalMap,
    ``HigherToposTheory.isCartesianEdge_comp_pullbackLift,
    ``HigherToposTheory.MarkedSSet.naturalPullbackMap,
    ``HigherToposTheory.MarkedSSet.naturalPullbackMap_hom,
    ``HigherToposTheory.MarkedSSet.naturalPullbackMap_comp_naturalBaseChangeMap,
    ``HigherToposTheory.MarkedSSet.absoluteCartesianEquivalences_leftConeFiberInclusion,
    ``HigherToposTheory.leftConeApexBaseIso,
    ``HigherToposTheory.leftConeApexBaseIso_hom_comp,
    ``HigherToposTheory.leftConeApexBaseIso_naturality,
    ``HigherToposTheory.classifierLeftConeApex,
    ``HigherToposTheory.quasicategory_pullbackPoint,
    ``HigherToposTheory.classifierLeftConeApexToFiber,
    ``HigherToposTheory.absoluteCartesianEquivalences_classifierLeftConeApexToFiber,
    ``HigherToposTheory.classifiedColimitApexIso,
    ``HigherToposTheory.classifiedColimitApexIso_hom_comp,
    ``HigherToposTheory.classifiedColimitApexIso_naturality,
    ``HigherToposTheory.classifiedColimitApexIso_eq_of_map,
    ``HigherToposTheory.exists_classifiedColimitApexIso_data,
    ``HigherToposTheory.exists_cospan_classifiedColimitApex,
    ``HigherToposTheory.nonempty_iso_classifiedColimitApex]
