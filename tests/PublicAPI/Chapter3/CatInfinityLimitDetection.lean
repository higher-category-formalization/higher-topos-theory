module

import HigherToposTheory

-- CatInfinityLimitDetection (HTT Proposition 3.3.4.2, complete unconditional equivalence (1) ⇔ (2) ⇔ (3))
example : List Lean.Name :=
  [``HigherToposTheory.rightConeOpToLeftConeOp,
    ``HigherToposTheory.leftConeStrictNerve_eq_leftConeAmbientNerve,
    ``HigherToposTheory.discreteNaturalMarkedPresheafIsoFunctor,
    ``HigherToposTheory.cartesianFibrationsEquivalent_leftConeUnstraightening_models,
    ``HigherToposTheory.classifierLeftConeIsLimit_iff_isCartesianEquivalence_leftConeRestrictionInclusion,
    ``HigherToposTheory.classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_leftConeRestriction,
    ``HigherToposTheory.classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_of_isPullback,
    ``HigherToposTheory.classifiedCartesianFibrationLimitConditions_tfae]
