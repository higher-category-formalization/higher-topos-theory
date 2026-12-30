module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Base change and uniqueness of left Kan extensions (HTT Definition 4.3.3.2)
example : List Lean.Name := [
  ``IsLeftKanExtensionAlong.precomp,
  ``LeftExtensionCylinder.map,
  ``LeftExtensionCylinder.prismIn_map,
  ``LeftExtensionCylinder.targetIn_map,
  ``LeftExtensionCylinder.sourceIn_map,
  ``LeftExtensionCylinder.map_projection,
  ``LeftExtensionCylinder.isIso_map,
  ``isLeftKanExtensionAlong_cylinderMap_of_isPullback,
  ``isIsomorphic_target_of_isLeftKanExtensionAlong
]
