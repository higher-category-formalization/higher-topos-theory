module

import HigherToposTheory.Chapter6.SpacesZeroTruncation

/-!
The module on the `0`-truncation of spaces gives its public names. The map to the discrete space on
the path components unfolds to `toDiscreteKan id`, and a `0`-truncation of a Kan complex gives an
equivalence with this discrete space.
-/

open CategoryTheory HigherToposTheory SSet
open SSet.HomotopyCategory (homMk)

universe u

example : List Lean.Name :=
  [``spacesπ₀_map_homMk_spacesEdgeOfHom, ``exists_iso_discreteKan_of_isTruncatedObject,
    ``bijective_homMk_comp_of_bijective_spacesπ₀_map,
    ``isLocalizationMorphism_zero_spaces_of_bijective, ``spacesComponentsMap,
    ``spacesComponentsEdge, ``mapπ₀_spacesComponentsMap,
    ``bijective_spacesπ₀_map_spacesComponentsEdge, ``isLocalizationMorphism_spacesComponentsEdge,
    ``exists_iso_of_isLocalizationMorphism_zero_spaces, ``isLocalizationMorphism_zero_spaces_iff,
    ``IsLocalizationMorphism.bijective_spacesπ₀_map, ``isLocalizationMorphism_spacesEdgeOfHom_iff,
    ``isPointedZeroTruncation_spacesComponentsEdge]

example (X : KanCat.{u}) : spacesComponentsMap X = toDiscreteKan id :=
  rfl

/-- The discrete space on the components of a `0`-truncated Kan complex is equivalent to it. -/
example (X : KanCat.{u}) (h : IsHomotopyTruncated 0 X.obj) :
    IsIso (homMk (spacesComponentsEdge X)) := by
  let : X.obj.KanComplex := X.property
  exact isIso_homMk_of_isLocalizationMorphism_zero (isLocalizationMorphism_spacesComponentsEdge X)
    ((isTruncatedObject_spaces_iff 0 X.obj).2 h)
