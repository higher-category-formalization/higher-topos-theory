module

import HigherToposTheory

-- SpacesZeroTruncation (HTT 0-truncation of spaces and π₀ in degree 0)
example : List Lean.Name :=
  [``HigherToposTheory.spacesComponentsMap, ``HigherToposTheory.spacesComponentsEdge,
    ``HigherToposTheory.isLocalizationMorphism_spacesEdgeOfHom_iff,
    ``HigherToposTheory.exists_iso_of_isLocalizationMorphism_zero_spaces,
    ``HigherToposTheory.IsLocalizationMorphism.bijective_spacesπ₀_map,
    ``HigherToposTheory.IsInfinityTopos.exists_isSphereHomotopyGroup_zero,
    ``HigherToposTheory.isInfinityTopos_spaces]
