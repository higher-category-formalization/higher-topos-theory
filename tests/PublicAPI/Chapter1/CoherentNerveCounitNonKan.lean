module

import HigherToposTheory

-- The umbrella import alone must expose the HTT Warning 1.2.3.3 non-Kan counit API.
example : List Lean.Name := [
  ``HigherToposTheory.coherentNerveCounitHomLift,
  ``HigherToposTheory.coherentNerveCounitHomLift_comp,
  ``HigherToposTheory.coherentNerveCounitHomLift_naturality,
  ``HigherToposTheory.coherentNerveCounitHomSection,
  ``HigherToposTheory.coherentNerveCounitHomSection_comp,
  ``HigherToposTheory.coherentNerveCounitHomSection_naturality,
  ``HigherToposTheory.coherentNerveCounitHom_hasSection_inKanHo,
  ``HigherToposTheory.coherentNerveCounitHom_splitEpi_inKanHo,
  ``HigherToposTheory.coherentNerveCounitHom_hasSection_inKanHo_ofObjects,
  ``HigherToposTheory.nonsingular_δ_eq_of_adjacent_vertices_eq,
  ``HigherToposTheory.nonsingular_homotopy_eq_of_vertex_eq,
  ``HigherToposTheory.subdivisionQuotientProjection_tensor_precomp_bijective,
  ``HigherToposTheory.coherentNerveCounit_walkingSimplicialArrow_geometricWeakEquivalence,
  ``HigherToposTheory.coherentNerveCounit_walkingSimplicialArrow_forward_geometricWeakEquivalence,
  ``HigherToposTheory.coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence]
