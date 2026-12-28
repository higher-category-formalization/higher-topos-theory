module

import HigherToposTheory

open HigherToposTheory.RelativeFatJoin

example : List Lean.Name := [
  ``pairsRightIdentityIso_hom,
  ``leftExtensionCylinderIso,
  ``sourceIn_leftExtensionCylinderIso,
  ``targetIn_leftExtensionCylinderIso,
  ``prismIn_leftExtensionCylinderIso
]
