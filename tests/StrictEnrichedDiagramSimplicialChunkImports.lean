import HigherToposTheory

open HigherToposTheory.StrictSimplicialDiagrams

example : List Lean.Name :=
  [``SimplicialChunk, ``diagramsIn, ``SimplicialChunk.factorProduct, ``SimplicialChunk.factorCoproduct,
    ``SimplicialChunk.factorProductFamily, ``SimplicialChunk.factorCoproductFamily,
    ``middleIn, ``exists_small_simultaneous_simplicial_chunks, ``small_simultaneous_chunk_cover]
