module

import HigherToposTheory

-- Locally finite simplicial complexes and geometric combinatorics (HTT Proposition 7.3.6.6)
example : List Lean.Name := [
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.SimplicialComplex,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.continuous_of_continuousOn_closedSimplex,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.extend_from_closedSimplexBoundary_of_nullHomotopic,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.exists_subdivision_with_small_mesh,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.prismComplex,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.prismToProd,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.prodToPrism,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.prismToProd_prodToPrism,
  ``HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization.mem_bridgeComplex_of_sameComponent
]
