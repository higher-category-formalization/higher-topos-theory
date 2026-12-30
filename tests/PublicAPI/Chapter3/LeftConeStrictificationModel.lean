module

import HigherToposTheory

-- LeftConeStrictificationModel (HTT Proposition 3.3.4.2, strictification and unstraightening model)
example : List Lean.Name :=
  [``HigherToposTheory.discreteContravariantMarkedPresheaf,
    ``HigherToposTheory.discreteContravariantMarkedPresheaf_value,
    ``HigherToposTheory.discreteContravariantMarkedPresheaf_action_app,
    ``HigherToposTheory.discreteMarkedDiagramFunctor,
    ``HigherToposTheory.discreteContravariantMarkedPresheafIso,
    ``HigherToposTheory.discreteNaturalMarkedPresheaf,
    ``HigherToposTheory.discreteNaturalMarkedPresheaf_isNaturallyMarked,
    ``HigherToposTheory.discreteNaturalMarkedPresheafRestrictIso,
    ``HigherToposTheory.discreteNaturalMarkedPresheafIsoOfNaturallyMarked,
    ``HigherToposTheory.nerveDoubleOpIso,
    ``HigherToposTheory.strictContravariantNerve,
    ``HigherToposTheory.strictContravariantNerve_vertex,
    ``HigherToposTheory.strictContravariantNerve_restrict,
    ``HigherToposTheory.isCartesianEdge_of_uliftFunctor_map,
    ``HigherToposTheory.CartesianFibrationsEquivalent.uliftFunctor_map,
    ``HigherToposTheory.ClassifiesCartesianFibration.of_cartesianFibrationsEquivalent,
    ``HigherToposTheory.classifiesCartesianFibration_unstraightening_discreteNaturalMarkedPresheaf,
    ``HigherToposTheory.ClassifiesCartesianFibration.exists_fiber_equivalence_vertex,
    ``HigherToposTheory.exists_strictModel_over_nerve,
    ``HigherToposTheory.MarkedSSet.isCartesianEquivalence_overMap,
    ``HigherToposTheory.isCartesianEquivalence_leftConeRestrictionInclusion_iff_counit,
    ``HigherToposTheory.isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent,
    ``HigherToposTheory.leftConeOrdinaryAugmentation,
    ``HigherToposTheory.leftConeOrdinaryAugmentation_restrict_diagram,
    ``HigherToposTheory.leftConeUnstraighteningRestrictionIso,
    ``HigherToposTheory.leftConeStrictNerve,
    ``HigherToposTheory.leftConeStrictNerve_diagram,
    ``HigherToposTheory.leftConeStrictNerve_apex,
    ``HigherToposTheory.classifiesCartesianFibration_leftConeUnstraightening,
    ``HigherToposTheory.isCartesianEquivalence_leftConeUnstraightening_counit_iff,
    ``HigherToposTheory.exists_leftConeStrictificationModel,
    ``HigherToposTheory.exists_nerve_strictificationModel_reduction]
