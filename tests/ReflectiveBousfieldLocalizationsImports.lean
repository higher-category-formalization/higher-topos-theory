module

import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations

open HigherToposTheory

example : List Lean.Name := [
  ``isIso_homotopyHomPrecompose_iff_eHomWhiskerRight,
  ``bifibrantNerve,
  ``BifibrantNerve.object,
  ``BifibrantNerve.morphism,
  ``BifibrantNerve.quasicategory,
  ``BifibrantNerve.localized_map_eq_of_edge,
  ``BifibrantNerve.toLocalization,
  ``BifibrantNerve.toLocalization_obj_mk,
  ``BifibrantNerve.toLocalization_map_homMk,
  ``BifibrantNerve.isIso_homotopyHomPrecompose_iff_derived,
  ``BifibrantNerve.underlyingMaps,
  ``BifibrantNerve.isLocal_iff_isFibrantMappingLocal,
  ``BifibrantNerve.isFibrantMappingLocal_iff_inv,
  ``BifibrantNerve.isIso_map_reflection_iff,
  ``BifibrantNerve.isIso_map_reflection_inv_iff,
  ``exists_bousfieldLocalization_of_reflective]
