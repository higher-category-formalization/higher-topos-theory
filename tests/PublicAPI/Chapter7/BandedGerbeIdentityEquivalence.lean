module

import HigherToposTheory

open HigherToposTheory

-- Forward hmatch identity-band equivalence reflection for banded n-gerbes (Hub #4434, HTT 7.2.2.25)
example : List Lean.Name := [
  ``BandedGerbeIdentityEquivalence.exists_pointedLift_of_hom,
  ``BandedGerbeIdentityEquivalence.constantSliceHomEquiv_comp,
  ``BandedGerbeIdentityEquivalence.isIso_constantSliceHomEquiv_of_isIso,
  ``BandedGerbeIdentityEquivalence.map_eq_classifyingIso_of_homPred,
  ``BandedGerbeIdentityEquivalence.isIso_of_bandedGerbeEMInput_homPred,
  ``BandedGerbeIdentityEquivalence.isIso_of_isIso_bandedGerbeEMInput_inducedSliceEnd,
  ``BandedGerbeIdentityEquivalence.isIso_of_inducedSliceEndOfBanding_eq_id_grp,
  ``BandedGerbeIdentityEquivalence.isIso_of_inducedSliceEndOfBanding_eq_id_commGrp,
  ``BandedGerbeIdentityEquivalence.isIso_of_inducedSliceEndOfBanding_eq_id,
  ``BandedGerbeIdentityEquivalence.isIso_of_inducedSliceEndOfBanding_eq_id_canonical,
  ``BandedGerbeIdentityEquivalence.isIso_of_isIso_inducedSliceEndOfBanding,
  ``BandedGerbeIdentityEquivalence.isCartesianEdge_cartesianSquareEdge,
  ``BandedGerbeIdentityEquivalence.cartesianMorphisms_cartesianSquareEdge,
  ``BandedGerbeIdentityEquivalence.cartesianMorphisms_postcompCartSquare_of_isIso,
  ``BandedGerbeIdentityEquivalence.cartesianMorphisms_postcompCartSquare_iff_isIso,
  ``BandedGerbeIdentityEquivalence.isPullbackSquareComponent_postcompCartSquare_iff_isIso,
  ``BandedGerbeIdentityEquivalence.isIso_and_cartesianMorphisms_postcompCartSquare_of_inducedSliceEndOfBanding_eq_id,
  ``BandedGerbeIdentityEquivalence.existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso,
  ``BandedGerbeIdentityEquivalence.isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso
]
