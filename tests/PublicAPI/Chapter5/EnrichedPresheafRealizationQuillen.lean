module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Enriched and Quillen structure of the weighted realization of enriched presheaves
example : List Lean.Name := [
  ``EnrichedPresheafWeightedRealization.coefficientEnriched,
  ``EnrichedPresheafWeightedRealization.coefficientEnriched_map_projection,
  ``EnrichedPresheafWeightedRealization.realizationMap,
  ``EnrichedPresheafWeightedRealization.transposeComponent_realizationMap,
  ``EnrichedPresheafWeightedRealization.realizationEnriched,
  ``EnrichedPresheafWeightedRealization.eHomEquiv_realizationMap,
  ``EnrichedPresheafWeightedRealization.realization_eHom_ext,
  ``EnrichedPresheafWeightedRealization.enrichedHomIso_inv_naturality_source,
  ``EnrichedPresheafWeightedRealization.enrichedHomIso_inv_naturality_target,
  ``EnrichedPresheafWeightedRealization.yonedaMap,
  ``EnrichedPresheafWeightedRealization.realizationRepresentable_naturality,
  ``EnrichedPresheafWeightedRealization.realizationObjectAdjunction,
  ``EnrichedPresheafWeightedRealization.isQuillenAdjunction_realizationAdjunction,
  ``EnrichedPresheafWeightedRealization.exists_projectiveModel_isQuillenAdjunction_realizationAdjunction]
