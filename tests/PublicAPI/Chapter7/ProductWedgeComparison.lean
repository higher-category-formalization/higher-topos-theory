module

import HigherToposTheory

-- ProductWedgeComparison: from the wedge to the product of left exact functor categories (proof of HTT Lemma 7.3.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.stdSimplex_zero_eq,
    ``HigherToposTheory.range_productSliceLeft,
    ``HigherToposTheory.range_productSliceRight,
    ``HigherToposTheory.wedgeInl,
    ``HigherToposTheory.wedgeInr,
    ``HigherToposTheory.isPushout_productWedge,
    ``HigherToposTheory.hasLiftingProperty_of_comp_mono,
    ``HigherToposTheory.quasicategoryIsofibrations_of_comp_mono,
    ``HigherToposTheory.isPullback_restrict,
    ``HigherToposTheory.pointCotensorNatIso_hom_app_vertex,
    ``HigherToposTheory.preF,
    ``HigherToposTheory.preF_comp,
    ``HigherToposTheory.functorSimplicialSetVertexEquiv_preF,
    ``HigherToposTheory.isPullback_preF_of_isPushout,
    ``HigherToposTheory.finalPointFunctors,
    ``HigherToposTheory.finalPointFunctorsIso,
    ``HigherToposTheory.categoricalEquivalences_finalPointFunctors_terminal,
    ``HigherToposTheory.categoricalFibrations_leftExactFunctors_ι,
    ``HigherToposTheory.isFinal_of_isLeftExact,
    ``HigherToposTheory.leftExactFunctorsEval,
    ``HigherToposTheory.quasicategoryIsofibrations_leftExactFunctorsEval,
    ``HigherToposTheory.wedgeLeftExactFunctors,
    ``HigherToposTheory.mem_wedgeLeftExactFunctors_iff,
    ``HigherToposTheory.wedgeLeftExactRestriction,
    ``HigherToposTheory.categoricalEquivalences_wedgeLeftExactRestriction,
    ``HigherToposTheory.productWedgeRestriction,
    ``HigherToposTheory.productWedgeRestriction_comp_wedgeLeftExactRestriction,
    ``HigherToposTheory.categoricalEquivalences_productLeftExactRestriction_iff]
