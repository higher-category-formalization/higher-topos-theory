module

import HigherToposTheory.Chapter6.NToposCechInduction

/-! The module `HigherToposTheory.Chapter6.NToposCechInduction` alone exposes its results, together
with the efficiency and canonical-topology API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isTruncatedMorphism_functorSpaces_iff_forall,
    ``IsGroupoidObject.exists_lift, ``IsNEfficientGroupoid.exists_lift,
    ``IsCechNerve.isNEfficientGroupoid_forget,
    ``SiteSheaves.isIso_homMk_of_isMonomorphism_of_comp_eq_map,
    ``SiteSheaves.essentialImageProperty_of_isEffectiveEpimorphism,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedMorphism,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject,
    ``isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors,
    ``SiteSheaves.isLocallySurjective_map_rightAdjoint, ``SiteSheaves.smallCanonicalTopology]
