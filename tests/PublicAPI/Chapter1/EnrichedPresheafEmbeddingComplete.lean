module

import HigherToposTheory

open HigherToposTheory.EnrichedPresheafEmbeddingComplete

example : List Lean.Name :=
  [ ``SimplicialPresheafCategory
  , ``enrichedYonedaEmbedding
  , ``isIso_enrichedYonedaEmbedding_map
  , ``isFullyFaithful_enrichedYonedaEmbedding
  , ``enrichedYonedaEmbedding_obj
  , ``enrichedYonedaEmbedding_map
  , ``enrichedYonedaEmbedding_map_projection
  , ``enrichedYonedaHomEquiv
  , ``enrichedYonedaHomEquiv_comp
  , ``projectiveCofibrations_initial_to_enrichedYonedaEmbedding
  , ``exists_simplicialModelCategory_simplicialPresheafCategory
  , ``isCofibrant_enrichedYonedaEmbedding_of_projective
  , ``isFibrant_enrichedYonedaEmbedding_iff_of_projective
  , ``isCofibrant_enrichedYonedaEmbedding_of_injective
  , ``exists_fullyFaithful_simplicialModelEmbedding
  , ``exists_simplicialModelEmbedding_and_strictCoherentDiagram
  ]
