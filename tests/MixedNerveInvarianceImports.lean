module

import HigherToposTheory.Chapter4.MixedNerveInvariance

/-! Names exported by the module for the nerve passages of HTT Remarks 1.2.10.2 and 1.2.12.2 with
independent universes, and their use for the simplicial category of Kan complexes. -/

open CategoryTheory EnrichedCategory HigherToposTheory

universe u

example : List Lean.Name := [
  ``SimplicialFunctor.isEssentiallySurjective_iff_simplicialNerve,
  ``SimplicialFunctor.isFullyFaithful_iff_weakEquivalence,
  ``mixedCoherentNerveAmbientMap,
  ``mixedCoherentNerveIso_naturality,
  ``mixedCoherentNerveAmbientMap_isFullyFaithful_iff,
  ``SimplicialFunctor.isFullyFaithful_iff_simplicialNerve,
  ``isHFinal_iff_isHFinal_simplicialNerve,
  ``isHInitial_iff_isHInitial_simplicialNerve,
  ``TopologicalCategory.isFullyFaithful_iff_mixedNerve,
  ``TopologicalCategory.isEssentiallySurjective_iff_mixedNerve,
  ``TopologicalCategory.isGeometricEquivalence_iff_mixedNerve,
  ``TopologicalCategory.isHFinal_iff_isHFinal_mixedNerve,
  ``TopologicalCategory.isHInitial_iff_isHInitial_mixedNerve]

-- The Kan hypothesis is found by instance search for `KanCat`, which has large objects and small
-- hom objects.
example (F : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u}) :
    SimplicialFunctor.IsGeometricEquivalence F ↔
      SimplicialMap.IsCategoricalEquivalence (SimplicialNerve.map F) :=
  SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve F
