module

import HigherToposTheory

-- ChunkEnlargement
example : List Lean.Name := [
  ``HigherToposTheory.EnrichedChunk.exists_small_closure,
  ``HigherToposTheory.EnrichedChunk.small_families,
  ``HigherToposTheory.EnrichedChunk.small_enrichedFunctors,
  ``HigherToposTheory.EnrichedChunk.FanFactorization.restrictOfMem,
  ``HigherToposTheory.EnrichedChunk.CofanFactorization.restrictOfMem,
  ``HigherToposTheory.EnrichedChunk.exists_simultaneousChunk,
  ``HigherToposTheory.EnrichedChunk.exists_smallChunk]
