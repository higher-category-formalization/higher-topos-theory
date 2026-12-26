module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``VerdierRelativeLifting.strictLocalAcyclic_pathTarget,
  ``VerdierRelativeLifting.relativeCylinder,
  ``VerdierRelativeLifting.exists_split_refinement_relativeLift_of_strictPathTarget,
  ``VerdierRelativeLifting.exists_split_refinement_relativeLift]
