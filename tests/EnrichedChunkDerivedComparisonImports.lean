module

import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

example : List Lean.Name :=
  [``SimplicialChunk.pathProductFactorization,
    ``localized_eq_iff_projective_diagrams_iso,
    ``chunkDiagramClassesEquivLocalizedHom, ``chunkDiagramClassesEquivLocalizedHom_apply,
    ``evaluate_curryEnrichedIn, ``curryEnrichedDiagrams_weakEquivalences_iff,
    ``localizedEvaluation_bijective_of_cofibrant_tests,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_localizedEvaluation,
    ``bifibrantRestriction_isCategoricalEquivalence_of_cover,
    ``bergnerCofibrantReplacementLiteralRestriction, ``bergnerCofibrantReplacement_diagramIso_iff,
    ``exists_projectiveDiagram_of_bergnerCofibrantReplacement,
    ``localized_eq_iff_projective_diagrams_iso_of_replacement,
    ``SimplicialChunk.exists_bifibrantFamily, ``uncurryEnriched_curryEnriched,
    ``curryEnriched_uncurryEnriched,
    ``smallChunkNerveIso, ``presentedRestriction_comm, ``presentedLocalizedEvaluation_comp_toOriginal,
    ``presentedLocalizedEvaluation_injective_of_replacement,
    ``presentedLocalizedEvaluation_surjective_of_descent,
    ``hasChunkRepresentativesAfterReplacement_of_surjective,
    ``hasChunkRepresentativesAfterReplacement_product,
    ``presentedLocalizedEvaluation_bijective_of_indexRepresentatives,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_indexRepresentatives,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_cofibrantIndex_chunkCover,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_saturatedChunk,
    ``projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient]
