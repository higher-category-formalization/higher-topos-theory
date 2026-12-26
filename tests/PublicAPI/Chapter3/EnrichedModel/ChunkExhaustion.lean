module

import HigherToposTheory

-- Step (3) of the proof of HTT Corollary A.3.6.18: the small simultaneous chunks form a
-- `κ`-filtered poset exhausting the model category
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.SimultaneousChunk,
    ``HigherToposTheory.EnrichedModel.SimultaneousChunk.isChunk,
    ``HigherToposTheory.EnrichedModel.SimultaneousChunk.isDiagramChunk,
    ``HigherToposTheory.EnrichedModel.SimultaneousChunk.le_iff,
    ``HigherToposTheory.EnrichedModel.SimultaneousChunk.exists_le,
    ``HigherToposTheory.EnrichedModel.SimultaneousChunk.exists_mem,
    ``HigherToposTheory.EnrichedModel.isCardinalFiltered_simultaneousChunk]
