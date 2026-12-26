import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``exists_injective_orbit_factor,
  ``finiteOrbitLevel,
  ``finiteOrbitι,
  ``finiteOrbitι_injective,
  ``range_finiteOrbitι,
  ``finiteOrbitι_cover,
  ``empty_cover_of_distinct_finiteOrbitι,
  ``finiteOrbitCone_leg,
  ``finiteOrbitValueCone,
  ``isProductDiagram_finiteOrbitValueCone,
  ``finiteOrbitValueCone_apex,
  ``finiteOrbitValueCone_factor,
  ``finiteOrbitValueCone_projection,
  ``finiteSheafEvaluation,
  ``isIso_finiteSheafEvaluation_of_orbits,
  ``isIso_iff_forall_orbitEvaluation]
