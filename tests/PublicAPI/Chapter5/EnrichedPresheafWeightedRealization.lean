module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Weighted realization of enriched presheaves
example : List Lean.Name := [
  ``EnrichedPresheafWeightedRealization.EnrichedPresheaf,
  ``EnrichedPresheafWeightedRealization.act,
  ``EnrichedPresheafWeightedRealization.homOfActs,
  ``EnrichedPresheafWeightedRealization.act_component,
  ``EnrichedPresheafWeightedRealization.representable,
  ``EnrichedPresheafWeightedRealization.yonedaEquiv,
  ``EnrichedPresheafWeightedRealization.coefficientPresheaf,
  ``EnrichedPresheafWeightedRealization.coefficientFunctor,
  ``EnrichedPresheafWeightedRealization.actionLeg,
  ``EnrichedPresheafWeightedRealization.coefficientLeg,
  ``EnrichedPresheafWeightedRealization.realization,
  ``EnrichedPresheafWeightedRealization.summand,
  ``EnrichedPresheafWeightedRealization.balance,
  ``EnrichedPresheafWeightedRealization.homEquiv,
  ``EnrichedPresheafWeightedRealization.realizationFunctor,
  ``EnrichedPresheafWeightedRealization.realizationAdjunction,
  ``EnrichedPresheafWeightedRealization.summand_realizationFunctor_map,
  ``EnrichedPresheafWeightedRealization.realizationRepresentableIso,
  ``EnrichedPresheafWeightedRealization.summand_realizationRepresentableIso_hom,
  ``EnrichedPresheafWeightedRealization.realizationRepresentableIso_inv,
  ``EnrichedPresheafWeightedRealization.gradedNaturality_iff,
  ``EnrichedPresheafWeightedRealization.transpose,
  ``EnrichedPresheafWeightedRealization.transpose_injective,
  ``EnrichedPresheafWeightedRealization.transpose_surjective,
  ``EnrichedPresheafWeightedRealization.enrichedHomEquiv,
  ``EnrichedPresheafWeightedRealization.enrichedHomEquiv_comp,
  ``EnrichedPresheafWeightedRealization.enrichedHomIso,
  ``EnrichedPresheafWeightedRealization.eHomEquiv_homEquiv,
  ``EnrichedPresheafWeightedRealization.enrichedHomIso_hom_naturality_left,
  ``EnrichedPresheafWeightedRealization.enrichedHomIso_hom_naturality_right]
