module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality HigherToposTheory.ToposShape

example : List Lean.Name :=
  [``BoundedMappingIndex, ``HigherToposTheory.HypercoverInitiality.spacesCorepresentableFamily, ``boundedCorepresentables,
    ``boundedMappingDiagram, ``boundedMappingDiagram_stage, ``boundedMappingCone,
    ``isColimitDiagram_boundedMappingCone, ``boundedMappingFunctor,
    ``boundedMappingFunctor_eq_spaceColimitFunctor, ``boundedMappingCone_eval,
    ``isProSpace_boundedMappingFunctor, ``boundedProVertex, ``boundedProVertex_functor]
