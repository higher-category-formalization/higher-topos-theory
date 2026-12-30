module

import HigherToposTheory

-- ProductLeftExactInverse: binary-product inverse (proof of HTT Lemma 7.3.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.areHomotopic_apex_of_limitConeFamilies,
    ``HigherToposTheory.productSpanShape,
    ``HigherToposTheory.exists_edgeFamily_of_isFinal,
    ``HigherToposTheory.productApex,
    ``HigherToposTheory.areHomotopic_productApex_lift_final_right,
    ``HigherToposTheory.areHomotopic_productApex_lift_final_left,
    ``HigherToposTheory.areHomotopic_productApex_of_squareFamily,
    ``HigherToposTheory.areHomotopic_of_areHomotopic_uncurry,
    ``HigherToposTheory.AreHomotopic.lift,
    ``HigherToposTheory.exists_binaryProduct_of_admitsFiniteColimits_op,
    ``HigherToposTheory.const_app_zero_vertex,
    ``HigherToposTheory.squareFamily,
    ``HigherToposTheory.productFunctorFamily,
    ``HigherToposTheory.productFunctorFamily_vertex,
    ``HigherToposTheory.isLeftExact_lift_snd_fst,
    ``HigherToposTheory.productLeftExactInverse,
    ``HigherToposTheory.areHomotopic_productLeftExactInverse_comp,
    ``HigherToposTheory.areHomotopic_comp_productLeftExactInverse,
    ``HigherToposTheory.exists_leftConeBaseVertex_eq_binaryProductFoot,
    ``HigherToposTheory.isLeftExact_productApex,
    ``HigherToposTheory.categoricalEquivalences_productLeftExactRestriction,
    ``HigherToposTheory.categoricalEquivalences_productBoundaryRestriction]
